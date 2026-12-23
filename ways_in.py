"""Every way a user's request could change a credit or plan column.

It draws a map of what can set off what: functions, triggers, cascades, views, rules on rows. When it isn't sure, it adds the link.
Then it walks back from the credit columns. Anything a user can reach that isn't on that walk can't change them:
see `ways_in_is_complete` and `no_way_in_no_change` in tests/Proofs.lean.
"""
import collections, re

SUPABASE = {"auth", "storage", "realtime", "_realtime", "vault", "graphql", "graphql_public", "supabase_functions", "net", "extensions", "pgbouncer", "supabase_migrations", "cron", "pgsodium"}
SERVICES = {"auth", "storage", "realtime"}  # Supabase writes to these for users, with its own rights
ANY_SQL = re.compile(r"\b(execute|prepare|alter|drop|grant|revoke|reassign|cron|query_to_xml\w*|cursor_to_xml\w*|(table|schema|database)_to_xml\w*|ts_stat|ts_rewrite|crosstab\w*|connectby|xpath_table|dblink\w*)\b"
                     r"|\bcreate\b(?!\s+(local\s+)?temp(orary)?\s+table)|\bdo\s+(language\b|\$|')|u&\"", re.I)
WORDS = {"i": r"\b(insert|copy|merge)\b", "u": r"\b(update|merge)\b", "d": r"\b(delete|merge)\b", "t": r"\btruncate\b"}
VERB = {"i": "insert", "u": "update", "d": "delete", "t": "truncate", "n": "update", "m": "insert", "s": "read"}
ANY = ("any sql",)


def code(text):
    """The code without its comments, in lower case. None if the comments are too odd to be sure."""
    out, i, pat = [], 0, re.compile(r"'(?:[^']|'')*'|\"(?:[^\"]|\"\")*\"|--[^\n]*|/\*")
    if re.search(r"\be'", text, re.I):
        return None if re.search(r"--|/\*", text) else text.lower()  # these strings can hide a quote
    while m := pat.search(text, i):
        out.append(text[i:m.start()])
        if m[0] == "/*":
            end = text.find("*/", m.end())
            if end < 0 or "/*" in text[m.end():end]:
                return None
            out.append(" "); i = end + 2
        else:
            out.append(" " if m[0].startswith("--") else m[0]); i = m.end()
    return "".join([*out, text[i:]]).lower()


def closure(links, targets):
    """Everything that can lead to a target, and the next step on the way there."""
    back, step, todo = collections.defaultdict(list), {t: None for t in targets}, collections.deque(targets)
    for a, b in links:
        back[b].append(a)
    while todo:
        b = todo.popleft()
        for a in sorted(back[b], key=repr):  # so it always shows the same route
            if a not in step:
                step[a] = b
                todo.append(a)
    return step


def leaves_alone(body, cols):
    """Does this BEFORE trigger certainly keep these columns as they were?"""
    if body is None:
        return False
    for c in cols:
        c = re.escape(c.lower())
        body = re.sub(rf"\bnew\s*\.\s*\"?{c}\"?\s*:?=\s*old\s*\.\s*\"?{c}\"?\s*;", ";", body)  # putting the old value back is fine
        if re.search(rf"\bnew\s*\.\s*\"?{c}\"?\s*(\[[^\]]*\]\s*)*:?=", body):
            return False
    if re.search(r"\bnew\s*:?=|\"new\"|\balias\s+for\b|\binto\b[^;]*\bnew\b|\bfor(each)?\s+new\b|\bcall\b[^;]*\bnew\b", body):
        return False
    return all(re.match(r"\s*(new|old|null|coalesce\s*\(\s*new\s*,\s*old\s*\))\s*;", body[m.end():]) for m in re.finditer(r"\breturn\b", body))


def ways_in(rows, rels, owner, free):
    """rows(query, *values) runs a query. Returns [{name, how, path}]."""
    links = set()
    fns = {}
    for oid, s, name, body, args, lang, ext, secdef, kind, ret, own, hook in rows("""
        select p.oid::bigint, n.nspname, p.proname, coalesce(p.prosrc, '') || ' ' || coalesce(pg_get_function_sqlbody(p.oid), ''), case when p.prokind <> 'a' then coalesce(pg_get_function_arguments(p.oid), '') else '' end,
               l.lanname, exists (select 1 from pg_depend d where d.classid = 'pg_proc'::regclass and d.objid = p.oid and d.deptype = 'e'), p.prosecdef, p.prokind::text, format_type(p.prorettype, null), pg_get_userbyid(p.proowner),
               exists (select 1 from aclexplode(p.proacl) x where pg_get_userbyid(x.grantee) = 'supabase_auth_admin' and p.proowner <> x.grantee)
        from pg_proc p join pg_namespace n on n.oid = p.pronamespace join pg_language l on l.oid = p.prolang where n.nspname not in ('pg_catalog', 'information_schema')"""):
        fns[oid] = dict(name=f"{s}.{name}()", bare=name.lower(), body=code(body + " " + args), lang=lang, trusted=ext or s in SUPABASE and own != "postgres", secdef=secdef, kind=kind, ret=ret, hook=hook)
    tabs = {oid: dict(schema=s, bare=n.lower(), name=f"{s}.{n}", kind=k, rls=rls, invoker=inv, up=up) for oid, s, n, k, rls, inv, up in rows("""
        select t.oid::bigint, n.nspname, t.relname, t.relkind::text, t.relrowsecurity, coalesce(t.reloptions::text, '') ~* 'security_invoker=(true|on|1|yes)', case when t.relkind in ('v', 'f') then pg_relation_is_updatable(t.oid, true) else 0 end
        from pg_class t join pg_namespace n on n.oid = t.relnamespace where t.relkind in ('r', 'p', 'v', 'm', 'f') and n.nspname not in ('pg_catalog', 'information_schema') and n.nspname !~ '^pg_(toast|temp)'""")}

    # ---- the map: what can set off what
    for t in tabs:
        links |= {((t, e), (t, "s")) for e in "iudtnm"}  # writing also reads, so row rules run
    for a, b in rows("select objid::bigint, refobjid::bigint from pg_depend where classid = 'pg_proc'::regclass and refclassid = 'pg_proc'::regclass"):
        links.add((a, b))
    for t, f in rows("""select x.t::bigint, d.refobjid::bigint from pg_depend d join lateral (
            select polrelid t from pg_policy where d.classid = 'pg_policy'::regclass and oid = d.objid union all select adrelid from pg_attrdef where d.classid = 'pg_attrdef'::regclass and oid = d.objid
            union all select conrelid from pg_constraint where d.classid = 'pg_constraint'::regclass and oid = d.objid and conrelid <> 0 union all select ev_class from pg_rewrite where d.classid = 'pg_rewrite'::regclass and oid = d.objid
            union all select indrelid from pg_index where d.classid = 'pg_class'::regclass and indexrelid = d.objid) x on true where d.refclassid = 'pg_proc'::regclass"""):
        links.add(((t, "s"), f))
    for t, b, view in rows("""select x.t::bigint, d.refobjid::bigint, x.v from pg_depend d join lateral (select polrelid t, false v from pg_policy where d.classid = 'pg_policy'::regclass and oid = d.objid
            union all select ev_class, true from pg_rewrite where d.classid = 'pg_rewrite'::regclass and oid = d.objid) x on true where d.refclassid = 'pg_class'::regclass and d.refobjid <> x.t"""):
        links |= {((t, e), (b, e)) for e in ("iudts" if view else "s")}
        if view and tabs.get(t, {}).get("kind") != "v":  # a rewrite rule on a table can turn one kind of change into another
            links |= {((t, e), (b, g)) for e in "iudnm" for g in "iud"}
    for a, b in rows("select inhrelid::bigint, inhparent::bigint from pg_inherits"):
        links |= {l for e in "iudts" for l in (((a, e), (b, e)), ((b, e), (a, e)))}
    for child, parent, on_del, on_up in rows("select conrelid::bigint, confrelid::bigint, confdeltype::text, confupdtype::text from pg_constraint where contype = 'f'"):
        links.add(((parent, "t"), (child, "t")))
        if on_del in "cnd":
            links.add(((parent, "d"), (child, "d" if on_del == "c" else "u")))
        if on_up in "cnd":
            links.add(((parent, "u"), (child, "u")))
    triggers = rows("select tgrelid::bigint, tgfoid::bigint, tgtype::int, encode(tgargs, 'escape') from pg_trigger where not tgisinternal")
    for t, f, typ, _ in triggers:
        for bit, evs in ((4, "im"), (8, "d"), (16, "un"), (32, "t")):
            if typ & bit:
                links |= {((t, e), f) for e in evs}
    fn_words, tab_words = collections.defaultdict(list), collections.defaultdict(list)
    for k, f in fns.items():
        fn_words[f["bare"]].append(k)
    for k, t in tabs.items():
        tab_words[t["bare"]].append(k)
    odd = [n for n in (*fn_words, *tab_words) if not re.fullmatch(r"\w+", n)]
    for k, f in fns.items():
        if f["trusted"]:
            continue
        b = f["body"]
        if b is None or f["lang"] not in ("sql", "plpgsql", "internal") or ANY_SQL.search(b):
            links.add((k, ANY))
            if b is None:
                continue
        said = set(re.findall(r"\w+", b)) | {n for n in odd if n.replace('"', '""') in b}
        links |= {(k, g) for n in said if n in fn_words for g in fn_words[n] if g != k}
        does = ["s"] + [e for e, w in WORDS.items() if re.search(w, b)]
        links |= {(k, (t, e)) for n in said if n in tab_words for t in tab_words[n] for e in does}

    # ---- what we're protecting: the values, whose they are, and the rows themselves
    keys = collections.defaultdict(set)
    for t, c in rows("select i.indrelid::bigint, a.attname from pg_index i join pg_attribute a on a.attrelid = i.indrelid and a.attnum = any (i.indkey::int2[]) where i.indisunique "
                     "union select k.conrelid::bigint, a.attname from pg_constraint k join pg_attribute a on a.attrelid = k.conrelid and a.attnum = any (k.conkey) where k.contype = 'f'"):
        keys[t].add(c)
    guard, targets = {}, {ANY}
    for oid, r in rels.items():
        seen = [c for c in r["cols"] if c["kind"]]
        if not seen:
            continue
        targets |= {(oid, e) for e in "iudt"}
        value = {c["name"] for c in seen} | {n for c in seen for n in c["made_from"]}
        guard[oid] = dict(value=value, all=value | keys[oid] | {c["name"] for c in r["cols"] if c["typ"] == "uuid" or re.search(owner, c["name"], re.I)},
                          # a new row is harmless if the values it starts with are worth nothing
                          empty=all(c["gen"] or c["dflt"] is None or c["kind"] != "plan" and re.fullmatch(r"\(?'?-?0*(\.0*)?'?\)?(::[\w ]+)?|null(::[\w ]+)?", c["dflt"], re.I) and re.search(r"0|null", c["dflt"], re.I)
                                    or c["kind"] == "plan" and re.fullmatch(r"'?(" + "|".join(map(re.escape, filter(None, free))) + r")'?(::[\w .\"]+)?", c["dflt"], re.I) for c in seen))
        for t, f, typ, args in triggers:
            if t == oid and typ & 2 and typ & 1:
                fn = fns.get(f)
                ok = fn is None or (not any(c.lower() in (args or "").lower() for c in guard[oid]["all"]) if fn["trusted"] else fn["lang"] == "plpgsql" and leaves_alone(fn["body"], guard[oid]["all"]))
                if not ok:
                    links |= {((oid, e), ANY) for bit, e in ((4, "m"), (16, "n")) if typ & bit}
    for oid, r in rels.items():  # a watched view is only as safe as the tables under it
        if r["view"] and oid in guard:
            todo = [oid]
            while todo:
                for a, b in [l for l in links if l[0] == (todo[-1], "u") and isinstance(l[1], tuple) and l[1][1:] == ("u",)]:
                    if b not in targets:
                        targets |= {(b[0], e) for e in "iudt"}; todo.insert(0, b[0])
                todo.pop()
    step = closure(links, targets)

    # ---- where a user's request can start
    starts = collections.defaultdict(set)
    roles = {(x, who) for x, who in rows("select r.rolname, w from pg_roles r, unnest(array['anon', 'authenticated']) w where pg_has_role(w, r.oid, 'member')")}
    by_id = {f for (t, e), f in (l for l in links if isinstance(l[0], tuple) and len(l[0]) == 2) if isinstance(f, int)}  # called by a row rule or a default, which needs no access to its schema
    wipe, own = False, []
    for role, who in roles:
        for t, priv, col, allowed in rows("""select t.oid::bigint, v.p, a.attname, not t.relrowsecurity or t.relkind <> 'r' and t.relkind <> 'p' or (select rolbypassrls or rolsuper from pg_roles where rolname = %s) or exists (select 1 from pg_policy q where q.polrelid = t.oid and q.polpermissive
                  and q.polcmd::text in ('*', v.c) and (0 = any (q.polroles) or exists (select 1 from unnest(q.polroles) x where x <> 0 and pg_has_role(%s, x, 'member'))))
                from pg_class t join pg_namespace n on n.oid = t.relnamespace cross join (values ('insert', 'a'), ('update', 'w'), ('delete', 'd'), ('truncate', 't')) v(p, c) left join pg_attribute a on a.attrelid = t.oid and a.attnum > 0 and not a.attisdropped and v.p in ('insert', 'update')
                where t.relkind in ('r', 'p', 'v', 'f') and n.nspname not in ('pg_catalog', 'information_schema') and n.nspname !~ '^pg_(toast|temp)' and has_schema_privilege(%s, n.oid, 'usage')
                  and case when v.p in ('insert', 'update') then a.attnum is not null and has_column_privilege(%s, t.oid, a.attnum, v.p) else has_table_privilege(%s, t.oid, v.p) end""", *[role] * 5):
            tab, e = tabs[t], {"insert": "i", "update": "u", "delete": "d", "truncate": "t"}[priv]
            if e == "t":
                wipe = wipe or (t, "t") in step
                continue
            if tab["kind"] == "v" and not any(x[0] == t for x in triggers) and (tab["invoker"] or not tab["up"] & {"i": 8, "u": 4, "d": 16}[e]):
                continue  # it either can't be written to, or uses the user's own rights on the table under it
            if not allowed:
                continue
            if t in guard and not rels[t]["view"]:
                if e == "u" and col not in guard[t]["all"]:
                    e = "n"
                if e == "i" and col not in guard[t]["value"] and guard[t]["empty"]:
                    e = "m"
            starts[t, e].add(who)
        for f, by_name in rows("select p.oid::bigint, has_schema_privilege(%s, p.pronamespace, 'usage') from pg_proc p join pg_namespace n on n.oid = p.pronamespace where n.nspname not in ('pg_catalog', 'information_schema') and has_function_privilege(%s, p.oid, 'execute')", role, role):
            x = fns[f]
            if x["ret"] in ("trigger", "event_trigger") or not (by_name or f in by_id) or x["trusted"]:
                continue
            own.append((f, who))
            if x["secdef"] or x["kind"] == "a":
                starts[f].add(who)
            elif x["body"] is None or ANY_SQL.search(x["body"]) or re.search(WORDS["t"], x["body"]) or x["lang"] not in ("sql", "plpgsql"):
                starts["own", f].add(who)  # runs with the user's own rights, so it only adds what a web request can't ask for: truncate
    for f, who in own:  # with the user's own rights it adds nothing new, but if a table is open to them, name the functions that use it too
        if f in step and any(who in w and isinstance(n, tuple) and n in step for n, w in list(starts.items())):
            starts[f].add(who)
    for t, tab in tabs.items():
        if tab["schema"] in SERVICES:
            for e in "iud":
                starts[t, e].add("service")
    for f, x in fns.items():
        if x["hook"] and not x["trusted"]:
            starts[f].add("service")
    for f, in rows("""select distinct f::bigint from (select unnest(array[oprcode, oprrest, oprjoin]::oid[]) f from pg_operator union select castfunc from pg_cast union select unnest(array[typinput, typoutput, typreceive, typsend, typmodin, typmodout, typanalyze]::oid[]) from pg_type
            union select d.refobjid from pg_depend d join pg_constraint k on d.classid = 'pg_constraint'::regclass and k.oid = d.objid and k.contypid <> 0 where d.refclassid = 'pg_proc'::regclass) x where f >= 16384"""):
        if f in fns and not fns[f]["trusted"]:
            starts[f].add("custom")  # an operator, cast or type can run without being named

    def label(n):
        return "code that can run any SQL" if n == ANY else fns[n]["name"] if isinstance(n, int) else f"{VERB[n[1]]} on {tabs[n[0]]['name']}" if n[0] in tabs else "?"

    found = {}
    for n, who in starts.items():
        if n[0:1] == ("own",) if isinstance(n, tuple) else False:
            if not wipe:
                continue
            name, path = fns[n[1]]["name"], ["it can empty a whole table with the user's own rights"]
        elif n not in step:
            continue
        else:
            name = fns[n]["name"] if isinstance(n, int) else tabs[n[0]]["name"]
            path, at = [], n
            while at is not None and len(path) < 12:
                path.append(label(at)); at = step[at]
        d = found.setdefault(name, dict(name=name, who=set(), paths=[]))
        d["who"] |= who
        d["paths"].append(path)
    people = lambda w: "anyone, even signed out" if "anon" in w else "a signed-in user" if "authenticated" in w else "Supabase's own services, such as sign-up" if "service" in w else "any query, through a custom type or operator"
    return [dict(name=d["name"], who=people(d["who"]), path=" > ".join(min(d["paths"], key=len)), kinds=sorted({p[0].split(" on ")[0] for p in d["paths"] if " on " in p[0]})) for _, d in sorted(found.items())]
