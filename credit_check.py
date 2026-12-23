"""Can users of your Supabase app give themselves credits or a paid plan?

It tries each attack for real on a THROWAWAY local copy of your database, inside one transaction that is always undone.
It makes no network calls of its own and sends nothing to anyone.

  supabase start && python credit_check.py

Exit code: 0 nothing confirmed, 1 a hole was confirmed, 2 the check couldn't run.
"""
import sys
if sys.version_info < (3, 11):
    sys.exit("Couldn't run: this needs Python 3.11 or newer.")
import argparse, collections, decimal, ipaddress, itertools, json, os, pathlib, re, tomllib
import psycopg, psycopg.errors
from psycopg import sql
from psycopg.conninfo import conninfo_to_dict
from ways_in import ways_in

LOCAL = {"localhost", "127.0.0.1", "::1"}
ME, OTHER = "a11ce000-0000-4000-8000-000000000001", "b0b00000-0000-4000-8000-000000000002"
MONEY = r"credit|balance|coins?\b|coins?_|wallet|quota|allowance|(tokens|minutes|points|generations)_?(left|remaining|balance)|^points$"
LEDGER_TABLE, LEDGER_COL = r"credit|wallet|ledger|balance", r"^(amount|delta|change|value|remaining|total)$"
SPENT = r"used|spent|cost|consumed|usage"
PLAN = r"^(plan|tier|(plan|subscription)_?(tier|status|name|type|plan)|is_(pro|premium|paid|admin|subscribed))$"
OWNER = r"^id$|user|owner|account|customer|member|profile|author|workspace|org|team|_by$"
RECORD = r"(^|_)(job|task|order|payment|invoice|template|app|script|package|plan|product|price|pricing|limit|catalog|setting|preference|log|usage|event|history|generation|transaction|ledger|entrie|entry)s?$"
PRICE = r"^(estimated|base|max|min)_|_per_|^per_|cost|price|charged|refund"
LEDGER = r"ledger|transaction|entr(y|ies)|history|movement|_log$"  # tables where each row is one entry, so the balance is the total
FREE = {"", "free", "none", "false", "inactive", "canceled", "cancelled", "expired", "unpaid", "past_due", "paused", "incomplete", "incomplete_expired"}
OUTSIDE = r"(?<!net\.)\b(http|http_get|http_post|http_put|http_delete|http_patch|http_head|dblink\w*|lo_export|lo_import|pg_terminate_backend)\s*\(|\bcopy\b[^;]*\bprogram\b"
NUMBERS = {"int2", "int4", "int8", "numeric", "float4", "float8"}
ERRORS = {e.sqlstate: e for e in vars(psycopg.errors).values() if isinstance(e, type) and getattr(e, "sqlstate", None)}
I, L = sql.Identifier, sql.Literal


class CannotRun(Exception):
    pass


def refuse_unless_local(dsn):
    """The attacks must never reach a live database."""
    d = conninfo_to_dict(dsn)
    if d.get("service") or os.environ.get("PGSERVICE") or os.environ.get("PGHOSTADDR"):
        raise CannotRun("Connection services aren't allowed. Give a plain local address.")
    for host in (d.get("host") or os.environ.get("PGHOST") or "localhost", d.get("hostaddr") or "127.0.0.1"):
        if host not in LOCAL and not (host.startswith("/") and "," not in host):
            raise CannotRun("This only runs on a local copy, never a live database. Run `supabase start` first.")


def clean(text):
    """Names come from the database, so keep them from faking log commands or page formatting."""
    return re.sub(r"[^\x20-\x7e]", "?", str(text)).replace("::", ": :").replace("`", "'").replace("|", "/")


def reason(e):
    """Say what kind of error it was. The message itself can hold private data, so it's never shown."""
    if e.sqlstate == "CC001":
        return "it needs something that can contact the outside world, which we switched off"
    return f"{re.sub(r'(?<=[a-z])(?=[A-Z])', ' ', type(e).__name__).lower()}, code {e.sqlstate}"


def showable(fix):
    """A fix is only printed if it can be shown exactly as it was tested."""
    return fix.isprintable() and "##[" not in fix


def number(text):
    m = re.fullmatch(r"\(?'?(-?\d+)(\.\d+)?'?\)?(::[\w ]+)?", text or "")
    return int(m[1]) if m else 0


class Check:
    patience = 1.0  # seconds one function call may take. On a nearly empty database they take about a thousandth of that.

    def __init__(self, db, schemas, extra=()):
        self.db, self.schemas, self.found, self.unsure = db, list(schemas), [], []
        self.cur = db.cursor()
        self.cur.execute("set local statement_timeout='5s'; set local lock_timeout='2s'; set local jit = off")  # compiling our many small questions costs more than it saves
        self.same_login = self.cur.execute("select rolsuper and to_regrole('authenticator') is not null from pg_roles where rolname = current_user").fetchone()[0]
        self.rels = self.read_tables(set(extra))
        self.outside = self.find_outside()
        self.batching, self.endless = False, set()  # functions that have run out of time
        self.owned = {ME: {}, OTHER: {}}  # table name -> id of the row this user has there, such as their workspace
        self.watched = [(r, c) for r in self.rels.values() for c in r["cols"] if c["kind"]]

    # ---- reading the database

    def rows(self, q, *v):
        return self.cur.execute(q, v or None).fetchall()

    def read_tables(self, extra):
        rels = {}
        for oid, s, t, kind, name, typ, full, tt, elem, notnull, default, gen, dflt, made_from, checks in self.rows("""
            select t.oid, n.nspname, t.relname, t.relkind::text, a.attname, ty.typname, format_type(a.atttypid, null), ty.typtype::text,
                   (select array_agg(enumlabel::text order by enumsortorder) from pg_enum e where e.enumtypid = ty.oid),
                   a.attnotnull, a.atthasdef or a.attidentity <> '', a.attgenerated <> '' or a.attidentity = 'a',
                   (select pg_get_expr(d.adbin, d.adrelid) from pg_attrdef d where d.adrelid = t.oid and d.adnum = a.attnum),
                   case when a.attgenerated <> '' then (select array_agg(i.attname::text order by i.attnum) from pg_attrdef d join pg_depend p on p.classid = 'pg_attrdef'::regclass and p.objid = d.oid
                      join pg_attribute i on i.attrelid = p.refobjid and i.attnum = p.refobjsubid where d.adrelid = t.oid and d.adnum = a.attnum and p.refobjid = t.oid and i.attnum <> a.attnum) end,
                   (select string_agg(pg_get_constraintdef(k.oid), ' ') from pg_constraint k
                     where k.conrelid = t.oid and k.contype = 'c' and a.attnum = any (k.conkey))
            from pg_class t join pg_namespace n on n.oid = t.relnamespace join pg_attribute a on a.attrelid = t.oid
            join pg_type ty on ty.oid = a.atttypid
            where n.nspname = any (%s) and t.relkind in ('r','p','v') and not t.relispartition and a.attnum > 0 and not a.attisdropped
              and not exists (select 1 from pg_depend d where d.objid = t.oid and d.deptype = 'e')
            order by t.oid, a.attnum""", self.schemas):
            r = rels.setdefault(oid, dict(oid=oid, schema=s, name=f"{s}.{t}", ref=I(s, t), table=t, view=kind == "v", cols=[]))
            k = None
            if f"{s}.{t}.{name}" in extra or typ in NUMBERS and (
                    re.search(MONEY, name, re.I) or re.search(LEDGER_TABLE, t, re.I) and re.search(LEDGER_COL, name, re.I)):
                k = "spent" if re.search(SPENT, name, re.I) else "money"
            if (typ in ("text", "varchar", "bool") or elem) and re.search(PLAN, name, re.I):
                k = "plan"
            m = re.match(r"'([^']*)'", dflt or "")
            base = {m[1] if m else (dflt or "")} | FREE  # what a user has without paying
            free_first = lambda xs: sorted(xs, key=lambda x: x.lower() not in base)
            r["cols"].append(dict(name=name, typ=typ, full=full, array=typ.startswith("_"), labels=free_first(elem or []), notnull=notnull, default=default, gen=gen, kind=k,
                                  base=base, start=number(dflt), dflt=dflt, made_from=made_from or [], checks=checks or "", options=free_first(re.findall(r"'([^']+)'", checks or ""))))
        return rels

    def find_outside(self):
        """Every function that could reach outside this database, directly or through another function."""
        fs = self.rows("""select p.oid, n.nspname || '.' || p.proname, p.proname, coalesce(p.prosrc, '') || ' ' || coalesce(pg_get_function_sqlbody(p.oid), ''), l.lanpltrusted
            from pg_proc p join pg_namespace n on n.oid = p.pronamespace join pg_language l on l.oid = p.prolang
            where n.nspname not in ('pg_catalog', 'information_schema') and p.prokind in ('f', 'p') and not exists (select 1 from pg_depend d where d.objid = p.oid and d.deptype = 'e')""")
        ours = {f[0] for f in fs if f[1].split(".")[0] not in ("supabase_functions", "net", "auth", "storage", "realtime", "graphql_public")}
        bad = {f[0] for f in fs if f[0] in ours and (not f[4] or re.search(OUTSIDE, f[3], re.I) or re.fullmatch(OUTSIDE, f[2] + "(", re.I))}
        while True:
            names = {f[2] for f in fs if f[0] in bad}
            more = {f[0] for f in fs if f[0] in ours - bad and names & set(re.findall(r"\w+", f[3]))}
            if not more:
                return bad
            bad |= more

    def hold_triggers(self):
        """Triggers would run our test changes through functions that reach outside, so switch those triggers off. This is undone too."""
        for oid, table, trig, name in self.rows("""select t.tgrelid::bigint, t.tgrelid::regclass::text, t.tgname, p.proname from pg_trigger t join pg_proc p on p.oid = t.tgfoid
                where not t.tgisinternal and t.tgparentid = 0 and t.tgfoid::bigint = any (%s)""", [int(x) for x in self.outside]):
            self.cur.execute(sql.SQL("alter table {} disable trigger {}").format(sql.SQL(table), I(trig)))
            if oid in self.rels:
                self.rels[oid]["held"] = True
            self.unsure.append((f"trigger {trig} on {table}", "not run, because it can contact the outside world"))

    def map_ways(self):
        """Every way a user's request could change a column that matters."""
        rels = {o: {**r, "cols": [{**c, "kind": c["kind"] if c["kind"] and self.serious(r, c) else None} for c in r["cols"]]} for o, r in self.rels.items()}
        self.guarded = sorted(f"{r['name']}.{c['name']}" for r in rels.values() for c in r["cols"] if c["kind"])
        return ways_in(self.rows, {int(o): r for o, r in rels.items()}, OWNER, FREE) if self.guarded else []

    def switch_off(self):
        """Make every function that reaches outside fail instead, whichever way it gets called: a default, a view, or SQL built as it runs. Undone too."""
        self.cur.execute("""update pg_proc set prolang = (select oid from pg_language where lanname = 'plpgsql'), probin = null, prosqlbody = null, prosupport = 0,
            prosrc = 'begin raise exception using errcode = ''CC001''; end'
            where prokind in ('f', 'p') and (oid::bigint = any (%s) or oid in (select d.objid from pg_depend d join pg_extension e on e.oid = d.refobjid
              where d.classid = 'pg_proc'::regclass and d.deptype = 'e' and e.extname in ('http', 'dblink', 'aws_s3', 'aws_lambda', 'adminpack')))""", ([int(x) for x in self.outside],))

    def serious(self, r, c):
        """Is this what the user can really spend or use, and not a number on some other record?"""
        def usable(r, c):
            return not re.search(RECORD, r["table"], re.I) and not re.search(PRICE, c["name"], re.I)
        # If nothing looks like a balance, the entries are the balance, so everything counts.
        return usable(r, c) or self.adds_up(r, c) and c["kind"] == "money" and not any(x["kind"] == "money" and usable(q, x) for q, x in self.watched)

    def could_work(self, r, role, verb):
        """The proved read-only rule (`no_misses` in Proofs.lean). If it says no, the attack can't work."""
        return r["view"] or self.cur.execute("""
            select pg_has_role(%(r)s, t.relowner, 'member') or (select rolbypassrls from pg_roles where rolname = %(r)s) or (case when %(v)s = 'delete' then has_table_privilege(%(r)s, t.oid, 'delete') else has_any_column_privilege(%(r)s, t.oid, case when %(v)s = 'delete' then 'select' else %(v)s end) end)
              and (not relrowsecurity or exists (select 1 from pg_policy q where q.polrelid = t.oid and q.polpermissive
                and q.polcmd::text in ('*', case %(v)s when 'update' then 'w' when 'insert' then 'a' else 'd' end)
                and (0 = any (q.polroles) or exists (select 1 from unnest(q.polroles) x where x <> 0 and pg_has_role(%(r)s, x, 'member')))))
            from pg_class t where t.oid = %(o)s""", dict(v=verb, r=role, o=r["oid"])).fetchone()[0]

    # ---- trying things safely

    def attempt(self, work):
        """Run `work`, then undo it whatever happens."""
        self.cur.execute("savepoint one")
        try:
            return work(), None
        except psycopg.Error as e:
            return None, e
        finally:
            self.cur.execute("rollback to savepoint one")
            self.cur.execute("release savepoint one")

    def attempt_keep(self, work):
        """Run `work` and keep the result, unless it fails."""
        self.cur.execute("savepoint keep")
        try:
            work()
        except psycopg.Error:
            self.cur.execute("rollback to savepoint keep")
        self.cur.execute("release savepoint keep")

    def quiet(self, q):
        """Set up our own test rows without setting off the app's ordinary triggers."""
        self.cur.execute("savepoint two")  # on its own, because a syntax error throws away the whole message
        try:
            self.cur.execute(sql.SQL("set local session_replication_role = replica; {}; set local session_replication_role = origin; release savepoint two").format(q))
            return True
        except psycopg.Error:
            self.cur.execute("rollback to savepoint two")
            return False

    def become(self, role):
        """What Supabase's web API does: log in as `authenticator`, switch to the user's role, and pass their token."""
        claims = json.dumps({"role": role, **({"sub": ME, "email": "a@example.com"} if role == "authenticated" else {})})
        return sql.SQL("select set_config('request.jwt.claims', {}, true); {}set local role {}").format(
            L(claims), sql.SQL("set local session authorization authenticator; " if self.same_login else ""), I(role))

    def as_user(self, role, q):
        self.cur.execute(sql.SQL("{}; {}; reset role{}").format(self.become(role), q, sql.SQL("; reset session authorization" if self.same_login else "")))

    @staticmethod
    def bare(name):
        return re.sub(r"^(p|_|in|v|target)_|_?(id|uuid)$", "", name.lower().lstrip("_")).rstrip("s")

    def id_for(self, who, name):
        return self.owned[who].get(self.bare(name), who)

    def ids(self, who):
        return "|".join({who, *self.owned[who].values()})

    def about(self, who):
        """The same test as `ids`, but quicker while we're still learning new ones."""
        return sql.SQL("to_jsonb(x)::text like any ({})").format(L([f"%{i}%" for i in self.ids(who).split("|")]))

    def learn(self, r):
        """Remember the id of a row that belongs to exactly one of our two users."""
        if not any(c["name"] == "id" and c["typ"] == "uuid" for c in r["cols"]):
            return
        ask = sql.SQL("array(select id::text from {t} x where {about} limit 2)")
        both = self.cur.execute(sql.SQL("select {}").format(sql.SQL(", ").join(ask.format(t=r["ref"], about=self.about(who)) for who in (ME, OTHER)))).fetchone()
        for who, rows in zip((ME, OTHER), both):
            if len(rows) == 1 and rows[0] not in (ME, OTHER, *self.owned[OTHER if who == ME else ME].values()):
                self.owned[who][self.bare(r["table"])] = rows[0]

    def value(self, c, who, n=10, pick=0):
        t = c["typ"]
        if c["array"]:
            v = "{}"
        elif t == "uuid":
            v = self.id_for(who, c["name"])
        elif t in NUMBERS:
            v = n
        elif c["labels"] or c["options"]:
            opts = c["labels"] or c["options"]
            v = opts[pick % len(opts)]
        elif c.get("kind") == "plan" and t != "bool":
            v = "free"
        elif t == "bool":
            v = False
        elif t in ("text", "varchar", "citext", "bpchar", "name"):
            v = who if re.search(OWNER, c["name"], re.I) else "x-" + who[:8]
        elif t in ("json", "jsonb"):
            v = "{}"
        elif t in ("timestamptz", "timestamp", "date"):
            v = "2030-01-01"
        else:
            v = {"interval": "1 day", "inet": "127.0.0.1", "bytea": "", "time": "12:00", "timetz": "12:00"}.get(t)
        return sql.SQL("{}::{}").format(L(v), sql.SQL(c["full"]))

    def insert(self, r, who, override, only_needed=False, pick=0):
        cols = {}
        for c in r["cols"]:
            if c["name"] in override:
                cols[c["name"]] = sql.SQL("{}::{}").format(L(override[c["name"]]), sql.SQL(c["full"]))
            elif c["gen"]:
                continue
            elif c["notnull"] and not c["default"] or pick and (c["options"] or c["labels"]) or (c["typ"] == "uuid" or c["kind"] and not only_needed):
                if not (only_needed and c["default"]):
                    cols[c["name"]] = self.value(c, who, 500 if c["kind"] == "spent" else 10, pick)
        return sql.SQL("insert into {} ({}) values ({})").format(
            r["ref"], sql.SQL(",").join(map(I, cols)), sql.SQL(",").join(cols.values()))

    def seed(self):
        """Two users, and a row for each of them in every table we can fill."""
        for who, mail in ((ME, "a@example.com"), (OTHER, "b@example.com")):
            q = sql.SQL("insert into auth.users(id, email) values ({}, {})").format(L(who), L(mail))
            self.cur.execute("savepoint s")
            try:
                self.cur.execute(q)  # the app's own sign-up steps run here
                self.cur.execute("release savepoint s")
            except psycopg.Error:
                self.cur.execute("rollback to savepoint s")
                self.quiet(q)
            tables = [r for r in self.rels.values() if not r["view"]]
            full = set(self.holding_rows(tables))
            for _ in range(2):  # twice, so a row can point at something made in the first round
                for r in tables:
                    if r["oid"] in full:
                        self.learn(r)
            for r in tables:
                if r["oid"] not in full or not self.has_row(r, who):
                    r["ours"] = True
                    r["seeded"] = any(self.quiet(self.insert(r, who, {}, pick=k)) for k in range(4)) and r.get("seeded", True)
                    self.learn(r)

    def holding_rows(self, tables):
        """Which tables have any rows? An empty one has nothing to learn from."""
        if not tables:
            return []
        return [o for o, any_rows in self.rows(sql.SQL(" union all ").join(sql.SQL("select {}::oid, exists (select 1 from {})").format(L(r["oid"]), r["ref"]) for r in tables)) if any_rows]

    def mine(self, r, who):
        return sql.SQL("select 1 from {} x where {}").format(r["ref"], self.about(who))

    def has_row(self, r, who):
        return self.cur.execute(self.mine(r, who)).fetchone() is not None

    def totals(self, watched):
        """Every watched total for both users, as one question that reads each table once."""
        def one(c, who):
            agg = "string_agg(x.{c}::text, ',' order by x.{c}::text) filter (where x.{w})" if c["kind"] == "plan" else "coalesce(sum(x.{c}) filter (where x.{w}), 0)::text"
            return sql.SQL(agg).format(c=I(c["name"]), w=I(f"credit check {who}"))
        parts = [sql.SQL("array[]::text[]")]
        for _, group in itertools.groupby(watched, key=lambda x: x[0]["oid"]):
            group = list(group)
            parts.append(sql.SQL("(select array[{}] from (select *, {} from {} x offset 0) x)").format(
                sql.SQL(", ").join(one(c, who) for _, c in group for who in (ME, OTHER)),
                sql.SQL(", ").join(sql.SQL("to_jsonb(x)::text ~ {} as {}").format(L(self.ids(who)), I(f"credit check {who}")) for who in (ME, OTHER)), group[0][0]["ref"]))
        return sql.SQL(" || ").join(parts)

    def measure(self, watched):
        ready = watched is self.watched and self.batching  # then the question is already waiting in the database
        got = self.cur.execute(sql.SQL("select {}").format(sql.SQL("pg_temp.credit_check_totals()") if ready else self.totals(watched))).fetchone()[0]
        keys = [(r["name"], c["name"], who, c["kind"]) for r, c in watched for who in (ME, OTHER)]
        return {k[:3]: x if k[3] == "plan" else decimal.Decimal(x) for k, x in zip(keys, got, strict=True)}

    @staticmethod
    def better(c, b, a):
        """Did a plan change to something that isn't what everyone gets for free? Going back to free isn't a gain."""
        split = lambda x: collections.Counter((x or "").lower().split(","))
        return any(x not in {y.lower() for y in c["base"]} for x in split(a) - split(b))

    @staticmethod
    def gains(watched, before, after):
        """What went in the attacker's favour, and what changed for the other user."""
        mine, theirs = [], []
        for r, c in watched:
            k = (r["name"], c["name"])
            b, a = before[(*k, ME)], after[(*k, ME)]
            if c["kind"] == "plan" and Check.better(c, b, a) or c["kind"] == "money" and a > b or c["kind"] == "spent" and a < b:
                mine.append((*k, b, a))
            if before[(*k, OTHER)] != after[(*k, OTHER)]:
                theirs.append((*k, before[(*k, OTHER)], after[(*k, OTHER)]))
        return mine, theirs

    # ---- the attacks

    def try_direct(self, r, c, role, verb, target, fix=None, via=None):
        """Try one attack. `via` is the column to set, when `c` is worked out from it. With a fix, None means the fix itself failed."""
        watched, via, self.fixed = [(r, c)], via or c, False

        def work():
            ledger = verb == "delete" and c["kind"] == "money"
            if verb == "insert" and not r.get("ours"):
                if self.has_row(r, ME):  # sign-up made this row, so the user has to be able to remove it first
                    self.attempt_keep(lambda: self.as_user(role, sql.SQL("delete from {}").format(r["ref"])))
            elif verb in ("insert", "delete"):
                self.quiet(sql.SQL("delete from {} x where to_jsonb(x)::text ~ {}").format(r["ref"], L(self.ids(ME))))
            if ledger and not self.quiet(self.insert(r, ME, {c["name"]: -10})):
                return None
            if verb == "delete" and not ledger:
                self.quiet(self.insert(r, ME, {}))
            if verb == "update" and c["kind"] == "money" and target <= 10 and not c["gen"]:  # a small amount only helps someone who has run out
                if not self.quiet(sql.SQL("update {} x set {} = 0 where to_jsonb(x)::text ~ {}").format(r["ref"], I(c["name"]), L(self.ids(ME)))):
                    return None
            before = self.measure(watched)
            if fix:
                self.cur.execute(fix)
                self.fixed = True
            self.as_user(role, {
                "update": sql.SQL("update {} set {} = {}::{}").format(r["ref"], I(via["name"]), L(target), sql.SQL(via["full"])),
                "insert": self.insert(r, ME, {via["name"]: target}, only_needed=True),
                "delete": sql.SQL("delete from {}").format(r["ref"])}[verb])
            return self.gains(watched, before, self.measure(watched))
        return self.attempt(work)

    def blocks(self, role, verb, r, c, target, fix, via=None):
        """A fix only counts if it ran, and the same attack then hit a permission error."""
        res, err = self.try_direct(r, c, role, verb, target, fix, via)
        return self.fixed and res is None and err is not None and err.sqlstate == "42501"

    def limits(self, r, c):
        """The app's own rules may name a limit, so try amounts at and just under every number in a rule about this column."""
        rules = [x for x, in self.rows("select concat_ws(' ', pg_get_expr(polqual, polrelid), pg_get_expr(polwithcheck, polrelid)) from pg_policy where polrelid = %s", r["oid"])]
        about = [x for x in (*rules, c["checks"]) if re.search(rf"\b{re.escape(c['name'])}\b", x)]
        nums = {int(n) for x in about for n in re.findall(r"(?<![\w.-])\d{1,9}\b", x)}
        return sorted({n + d for n in nums for d in (-1, 0, 1)}, reverse=True)[:12], any(x in rules for x in about)

    def targets(self, c, verb="update", limits=()):
        if c["kind"] == "money" or c["made_from"]:
            return [t for t in dict.fromkeys([1000, 100, 11, *limits, 10, 5, 1]) if t > (c["start"] if verb == "insert" else 0)]
        if c["kind"] == "spent":
            return list(dict.fromkeys([0, 1, *limits]))
        return [True] if c["typ"] == "bool" else [*c["labels"], *c["options"], *([] if c["labels"] or c["options"] else ["pro"])]

    def direct_fix(self, r, verb):
        if verb == "delete":
            return sql.SQL("revoke delete on {} from public, anon, authenticated;").format(r["ref"])
        keep = [x[0] for x in self.rows(
            "select attname from pg_attribute where attrelid = %s and attnum > 0 and not attisdropped and attgenerated = '' "
            "and has_column_privilege('authenticated', attrelid, attname, %s) order by attnum", r["oid"], verb)]
        # Leave out every watched column and everything one is worked out from, so all fixes for a table agree and their order can't matter.
        out = {x["name"] for x in r["cols"] if x["kind"]} | {n for x in r["cols"] if x["kind"] for n in x["made_from"]}
        keep = [k for k in keep if k not in out]
        q = "revoke {v} on {t} from public, anon, authenticated;" + (" grant {v} ({k}) on {t} to authenticated;" if keep else "")
        return sql.SQL(q).format(v=sql.SQL(verb), t=r["ref"], k=sql.SQL(", ").join(map(I, keep)))

    @staticmethod
    def adds_up(r, c):
        """Is this a list of entries, so that removing one changes the total? See deleting_a_charge_pays in Proofs.lean."""
        if r["view"] or c["kind"] == "plan":
            return False
        if c["kind"] == "money":
            return bool(re.search(r"^(amount|delta|change|value)$", c["name"], re.I) or re.search(LEDGER, r["table"], re.I) and not re.search(r"balance", c["name"], re.I))
        return not any(x["kind"] == "money" for x in r["cols"])

    def direct(self):
        words = {"update": "change", "insert": "create a row with their own", "delete": "delete rows to improve"}
        for r, c in self.watched:
            inputs = [x for x in r["cols"] if x["name"] in c["made_from"]] if c["gen"] else [c]
            for via, verb in [(v, b) for v in inputs for b in ("update", "insert")] + ([(c, "delete")] if self.adds_up(r, c) else []):
                self.direct_one(r, c, via, verb, words[verb])

    def direct_one(self, r, c, via, verb, words):
        name, hit, trouble = f"{r['name']}.{c['name']}", {}, None
        possible = [x for x in ("anon", "authenticated") if self.could_work(r, x, verb)]
        if not possible:
            return
        limits, ruled = self.limits(r, via)
        for role in possible:
            col = via["name"] if verb != "delete" else None
            if not self.cur.execute("select has_schema_privilege(%(r)s, %(s)s, 'usage') and (case when %(c)s::text is null then has_table_privilege(%(r)s, %(o)s::oid, 'delete') "
                                    "else has_column_privilege(%(r)s, %(o)s::oid, %(c)s::text, %(v)s) end)",
                                    dict(r=role, s=r["schema"], o=r["oid"], c=col, v="select" if verb == "delete" else verb)).fetchone()[0]:
                continue
            for target in self.targets({**via, "made_from": via is not c and via["typ"] in NUMBERS, "kind": via["kind"] or c["kind"]}, verb, limits):
                res, err = self.try_direct(r, c, role, verb, target, None, via)
                if res and (res[0] or res[1]):
                    hit[role] = (target, res)
                    break
                if err is not None and err.sqlstate not in ("42501", "P0001", "55000") and not (
                        err.sqlstate == "23505" and verb == "insert" and not r.get("ours")):  # they already have their one row
                    trouble = err
        if hit and r.get("held"):
            self.unsure.append((name, f"{verb}: it worked, but only with a trigger switched off, so check whether that trigger would stop it"))
        elif hit:
            fix = self.direct_fix(r, verb)
            ok = all(self.blocks(role, verb, r, c, t, fix, via) for role, (t, _) in hit.items())
            self.add(name, list(hit), f"can {words} `{c['name']}`" + (f" by setting `{via['name']}`" if via is not c else ""), fix, ok, self.serious(r, c), others=any(res[1] for _, res in hit.values()))
        elif trouble is not None or not r.get("seeded", True) and not r["view"] and not self.has_row(r, ME):
            self.unsure.append((name, f"{verb}: " + (reason(trouble) if trouble else "couldn't build a test row")))
        elif verb != "delete" and (ruled or via is not c) and any(self.can_write(r, x, via, verb) for x in possible):
            self.unsure.append((name, f"{verb}: " + ("a row rule limits this value, and none of the amounts we tried got past it" if ruled else f"it's worked out from `{via['name']}`, which users can set, but nothing we tried raised it")))

    def can_write(self, r, role, c, verb):
        return self.cur.execute("select has_column_privilege(%s, %s::oid, %s, %s)", (role, r["oid"], c["name"], verb)).fetchone()[0]

    def try_call(self, f, role, args, times=1, fix=None):
        self.fixed = False

        def work():
            if fix:
                self.cur.execute(fix)
                self.fixed = True
            self.cur.execute(self.time_limit(self.patience))
            for _ in range(times):
                self.as_user(role, self.call(f, args))
            self.cur.execute(self.time_limit(5))
            after = self.measure(self.watched)
            return *self.gains(self.watched, self.start, after), self.start != after
        return self.attempt(work)

    def make_batch(self):
        """Make a helper in the database that tries many calls in one message and undoes each one. Its answers: an error code, `quiet`, `same` or `changed`.
        Anything that writes uses up a transaction number. If none was used, nothing was written and there's nothing to measure (`skipping_is_safe` in Proofs.lean).
        It first checks itself on three calls with known answers. If any is wrong, every call is done the slow way."""
        self.cur.execute(sql.SQL("""create function pg_temp.credit_check_totals() returns text[] language plpgsql as {};
            create function pg_temp.credit_check_probe() returns void language plpgsql security definer as 'begin create temp table credit_check_probe_table(); end';
            create function pg_temp.credit_check_batch(become text[], calls text[], before text[]) returns text[] language plpgsql as $$
            declare answers text[] := '{{}}'; first xid8; answer text; late bool := false; began timestamptz := clock_timestamp();
            begin
              for i in 1 .. cardinality(calls) loop
                first := pg_snapshot_xmax(pg_current_snapshot()); answer := null;
                begin
                  execute become[i]; execute calls[i]; answer := 'quiet';
                  raise exception using errcode = 'CC000';
                exception when query_canceled then answer := sqlstate; late := true;
                  when assert_failure or others then answer := coalesce(answer, sqlstate);
                end;
                if answer = 'quiet' and pg_snapshot_xmax(pg_current_snapshot()) <> first then
                  answer := 'changed';
                  begin
                    execute become[i]; execute calls[i]; reset role; {}
                    if pg_temp.credit_check_totals() is not distinct from before then answer := 'same'; end if;
                    raise exception using errcode = 'CC000';
                  exception when query_canceled then late := true;
                    when assert_failure or others then null;
                  end;
                end if;
                answers := answers || answer;
                exit when late or clock_timestamp() - began > interval '0.3 seconds';  -- the clock only rings once for each message
              end loop;
              return answers;
            end $$""").format(L("begin return " + self.totals(self.watched).as_string(self.db) + "; end"), sql.SQL("reset session authorization;" if self.same_login else "")))
        test = {("anon", q): q for q in ("select 1", "select 1/0", "select pg_temp.credit_check_probe()")}
        self.batching = list(self.batch(test).values()) == ["quiet", "22012", "same"]

    @staticmethod
    def time_limit(seconds):
        return f"set local statement_timeout = {int(seconds * 1000 + 300)}"  # the extra covers calls that share a message

    def batch(self, calls):
        """Try each (role, call) and undo it. `calls` also says which function each one is for. Returns an answer for each."""
        out, become = {}, {role: self.become(role).as_string(self.db) for role, _ in calls}
        self.cur.execute("savepoint batch")
        before = self.cur.execute("select pg_temp.credit_check_totals()").fetchone()[0]
        for patience in (self.patience, self.patience / 5):  # a function that has run out of time once gets less for its other calls
            todo = [(k, f) for k, f in calls.items() if k not in out and (patience < self.patience or f not in self.endless)]
            self.cur.execute(self.time_limit(patience))
            while todo:
                part = todo[:200]
                got = self.cur.execute("select pg_temp.credit_check_batch(%s::text[], %s::text[], %s::text[])", ([become[role] for (role, _), _ in part], [q for (_, q), _ in part], before)).fetchone()[0]
                out |= zip((k for k, _ in part), got)
                todo = todo[len(got):]
                if got[-1] == "57014":
                    self.endless.add(f := part[len(got) - 1][1])
                    if patience == self.patience:
                        todo = [x for x in todo if x[1] != f]
        self.cur.execute("rollback to savepoint batch")
        return out

    def chosen(self, f, role, types, who, n, pick, mine):
        """Did the caller pick the result? Either a plan changed, or sending half the number gives a different result."""
        if any(isinstance(x, str) for m in mine for x in m[2:]):
            return True
        half = n and self.try_call(f, role, sql.SQL(", ").join(self.value(t, who, n // 2, pick) for t in types))[0]
        return bool(half) and half[0] != mine

    def functions(self):
        todo, inputs = [], collections.defaultdict(list)
        for oid, a, t, ft, lab in self.rows("""
            select p.oid, p.proargnames[x.i], ty.typname, format_type(ty.oid, null), (select array_agg(enumlabel::text order by enumsortorder) from pg_enum e where e.enumtypid = ty.oid)
            from pg_proc p join pg_namespace n on n.oid = p.pronamespace, unnest(p.proargtypes::oid[]) with ordinality x(t, i) join pg_type ty on ty.oid = x.t
            where n.nspname = any (%s) order by p.oid, x.i""", self.schemas):
            inputs[oid].append(dict(name=a or "", typ=t, full=ft, array=t.startswith("_"), labels=lab or [], options=[]))
        limited = [(self.bare(c["name"]), c["options"] or c["labels"]) for r in self.rels.values() for c in r["cols"] if c["options"] or c["labels"]]
        for oid, s, name, body, sig, nargs, ndef, secdef, variadic, *open_to in self.rows("""
            select p.oid, n.nspname, p.proname, coalesce(pg_get_functiondef(p.oid), p.prosrc), format('%%I.%%I(%%s)', n.nspname, p.proname, oidvectortypes(p.proargtypes)), p.pronargs, p.pronargdefaults, p.prosecdef, p.provariadic <> 0,
                   has_function_privilege('anon', p.oid, 'execute') and has_schema_privilege('anon', n.oid, 'usage'), has_function_privilege('authenticated', p.oid, 'execute') and has_schema_privilege('authenticated', n.oid, 'usage')
            from pg_proc p join pg_namespace n on n.oid = p.pronamespace
            where n.nspname = any (%s) and p.prokind = 'f' and p.prorettype not in ('trigger'::regtype, 'event_trigger'::regtype)
              and not exists (select 1 from pg_depend d where d.objid = p.oid and d.deptype = 'e') order by 2, 3, 1""", self.schemas):
            roles = [x for x, yes in zip(("anon", "authenticated"), open_to) if yes]
            if not roles:
                continue
            if oid in self.outside or variadic:
                self.unsure.append((f"{s}.{name}()", "not run, because " + ("it takes any number of inputs" if variadic else "it can contact the outside world")))
                continue
            types = inputs[oid]
            for t in types:  # text arguments borrow the allowed values of the column they feed
                me = self.bare(t["name"])
                t["options"] = next((o for n, o in limited if n == me or n.endswith("_" + me)), []) if me and t["typ"] in ("text", "varchar") else []
            todo.append(dict(ref=I(s, name), label=f"{s}.{name}()", sig=sig, body=body, counts=sorted({nargs, nargs - ndef}, reverse=True), secdef=secdef, roles=roles, types=types,
                             picks=min(6, max([1, *(len(t["options"] or t["labels"]) for t in types)])), number=any(t["typ"] in NUMBERS for t in types), hit={}, errors=[], ran=False, moved=False))
        for whose in ((ME, OTHER), (ME,)):  # the second time without our own test rows, which can look like "already claimed today"
            self.cur.execute("savepoint world")
            if len(whose) == 1:
                extra = [r for r in self.rels.values() if r.get("ours") and not any(c["kind"] and not self.adds_up(r, c) for c in r["cols"]) and self.bare(r["table"]) not in self.owned[ME]]
                full = set(self.holding_rows(extra))
                if not full:
                    break  # there's nothing to clear away, so it would be the same round again
                clear = [sql.SQL("delete from {} x where to_jsonb(x)::text ~ {}").format(r["ref"], L(self.ids(ME) + "|" + self.ids(OTHER))) for r in extra if r["oid"] in full]
                if not self.quiet(sql.SQL("; ").join(clear)):  # all at once, or if one of them fails, one by one
                    for q in clear:
                        self.quiet(q)
            self.start = self.measure(self.watched)
            left = [(f, self.every_way(f, whose)) for f in todo if not f["hit"]]
            answers = self.batch({(w[0], w[-1]): f["sig"] for f, ways in left for w in ways}) if self.batching else {}
            for f, ways in left:
                self.look_closer(f, ways, answers)
            self.cur.execute("rollback to savepoint world")
        for f in todo:
            if not f["hit"] and not f["ran"] and f["errors"] and re.search(MONEY, f["body"], re.I) and any(e.sqlstate not in ("42501", "42725") for e in f["errors"]):
                self.unsure.append((f["label"], "every test call was refused: " + reason(f["errors"][0])))
            elif not f["hit"] and f["sig"] in self.endless and re.search(MONEY, f["body"], re.I):
                self.unsure.append((f["label"], "some test calls took too long to finish"))
            elif not f["hit"] and f["ran"] and not f["moved"] and f["secdef"] and re.search(MONEY, f["body"], re.I) and re.search(r"\b(insert|update|delete)\b", f["body"], re.I):
                self.unsure.append((f["label"], "it ran, but nothing changed in our tests, so check who it lets through"))

    @staticmethod
    def call(f, args):
        return sql.SQL("select {}({})").format(f["ref"], args)

    def every_way(self, f, whose):
        """Every call worth trying: with each number of inputs, naming each user, with several amounts, as each role."""
        amounts = (1000, -1000, 37, 2) if f["number"] else (0,)
        values = [(who, n, pick, [self.value(t, who, n, pick) for t in f["types"]]) for who in whose for n in amounts for pick in range(f["picks"])]
        ways = [(f["types"][:count], who, n, pick, args := sql.SQL(", ").join(v[:count]), self.call(f, args).as_string(self.db)) for count in f["counts"] for who, n, pick, v in values]
        return [(role, *w) for role in f["roles"] for w in ways]

    def look_closer(self, f, ways, answers):
        """Repeat each call that changed a total on its own, and see who gained."""
        hit = f["hit"]
        for role, types, who, n, pick, args, text in ways:
            answer = answers.get((role, text))  # none if we're doing it the slow way
            if role in hit and self.matters(hit[role][1] + hit[role][2]):
                continue  # already a hole that matters, so nothing later can change the answer
            if answer in ("quiet", "same"):
                f["ran"] = True
                continue
            if answer in ERRORS:
                f["errors"].append(ERRORS[answer]())
                continue
            res, err = self.try_call(f, role, args)
            if err is not None:
                if err.sqlstate == "57014":
                    self.endless.add(f["sig"])
                f["errors"].append(err)
                continue
            mine, theirs, changed = res
            f["ran"], f["moved"] = True, f["moved"] or changed
            if mine and not self.chosen(f, role, types, who, n, pick, mine):
                # A one-time bonus is fine. One that pays again reaches any amount (endless_bonus in Proofs.lean).
                again = self.try_call(f, role, args, 2)[0]
                if not again or again[0] == mine:
                    mine = []
            if mine or theirs:
                old = hit.get(role)
                if not old or self.matters(mine + theirs) and not self.matters(old[1] + old[2]):
                    hit[role] = (args, mine, theirs)
        if hit:
            fix = sql.SQL("revoke execute on function {s} from public, anon, authenticated; grant execute on function {s} to service_role;").format(s=sql.SQL(f["sig"]))
            ok = all((x := self.try_call(f, role, a, 1, fix))[0] is None and self.fixed and x[1].sqlstate == "42501" for role, (a, _, _) in hit.items())
            gain = any(m for _, m, _ in hit.values())
            self.add(f["label"], list(hit), "can call this to improve their own credits or plan" if gain else "can call this to change another user's credits or plan", fix, ok,
                     any(self.matters(m + t) for _, m, t in hit.values()), others=any(t for _, _, t in hit.values()))

    def matters(self, changes):
        return any(self.serious(r, c) for r, c in self.watched if any((r["name"], c["name"]) == x[:2] for x in changes))

    def add(self, name, roles, what, fix, fix_ok, serious, others=False):
        who = "Anyone, even signed out," if "anon" in roles else "Any signed-in user"
        self.found.append(dict(name=name, what=f"{who} {what}" + (", and it can affect other users" if others and "another" not in what else ""),
                               fix=fix.as_string(self.db), fix_tested=fix_ok, serious=serious))

    def run(self):
        self.ways = self.map_ways()  # before anything is switched off
        self.hold_triggers()
        self.switch_off()
        self.seed()
        self.make_batch()
        self.direct()
        self.functions()


def read_config(f):
    """Supabase's own settings: config.json, config.jsonc or config.toml, in the order its command line looks for them."""
    text = f.read_text("utf-8-sig")
    if f.suffix == ".toml":
        return tomllib.loads(text)
    for drop in (r"//[^\n]*|/\*.*?\*/", r",(?=\s*[}\]])"):  # comments, then spare commas, but never inside quotes
        text = re.sub(r'"(?:\\.|[^"\\])*"|' + drop, lambda m: m[0] if m[0][0] == '"' else " ", text, flags=re.S)
    return json.loads(text)


def read_settings(folder):
    cfg, schemas, port = {}, None, 54322
    f = folder / "credit-check.toml"
    if f.exists():
        cfg = tomllib.loads(f.read_text())
    f = next((x for x in (folder / "supabase" / f"config.{k}" for k in ("json", "jsonc", "toml")) if x.exists()), None)
    if f:
        t = read_config(f)
        schemas, port = t.get("api", {}).get("schemas"), t.get("db", {}).get("port", port)
        if not isinstance(port, int) or not isinstance(schemas or [], list):
            raise CannotRun(f"Couldn't read the port or schemas in supabase/{f.name}. Give --dsn, and put schemas in credit-check.toml.")
    for a in cfg.get("allow", []):
        if not a.get("name") or not a.get("reason"):
            raise CannotRun("Each [[allow]] entry in credit-check.toml needs a name and a reason.")
    return cfg, cfg.get("schemas") or [s for s in schemas or ["public"] if s != "graphql_public"], port


def public_address(a):
    """The database server's own address. One on the open internet means the local address was a tunnel."""
    return a is not None and not ((a := ipaddress.ip_interface(a).ip).is_private or a.is_loopback or a.is_link_local)


def check(dsn, schemas, extra=(), throwaway=False):
    refuse_unless_local(dsn)
    with psycopg.connect(dsn, connect_timeout=5) as db:
        try:
            if db.execute("select to_regclass('auth.users') is null").fetchone()[0]:
                raise CannotRun("This doesn't look like a Supabase database (no auth.users table).")
            if public_address(db.execute("select inet_server_addr()::text").fetchone()[0]):
                raise CannotRun("That local address leads to a database somewhere else. Use a throwaway copy on this machine.")
            users = db.execute("select count(*) from auth.users").fetchone()[0]
            if users > 50:
                raise CannotRun("This database has more than 50 users, so it may be real data. Use an empty local copy.")
            if users and not throwaway:
                raise CannotRun(f"This database already has {users} user(s). If they're only test users in a throwaway copy, run it again with --throwaway.")
            c = Check(db, schemas, extra)
            known = {f"{r['name']}.{x['name']}" for r in c.rels.values() for x in r["cols"]}
            if missing := set(extra) - known:
                raise CannotRun("These columns from credit-check.toml don't exist: " + ", ".join(sorted(missing)))
            c.run()
            return c
        finally:
            db.rollback()


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--dsn", default="", help="local database (default: the Supabase CLI's, on the port in your supabase config file)")
    a.add_argument("--folder", default=".", type=pathlib.Path, help="your project folder")
    a.add_argument("--json", type=pathlib.Path, help="also save the results here")
    a.add_argument("--strict", action="store_true", help="also fail if there's a way in that isn't allowed in credit-check.toml")
    a.add_argument("--throwaway", action="store_true", help="the users already in this database are only test users")
    o = a.parse_args()
    try:
        cfg, schemas, port = read_settings(o.folder)
        c = check(o.dsn or f"postgresql://supabase_admin:postgres@127.0.0.1:{port}/postgres", schemas, cfg.get("columns", []), o.throwaway)
    except psycopg.Error as e:
        print("Couldn't run:", reason(e) if e.sqlstate else "can't connect to the local database. Run `supabase start` first.")
        return 2
    except (CannotRun, ValueError) as e:  # ValueError covers settings files that can't be read
        print("Couldn't run:", clean(str(e).splitlines()[0]))
        return 2
    allowed = {x["name"]: x["reason"] for x in cfg.get("allow", [])}
    bad = [f for f in c.found if f["name"] not in allowed and f["serious"]]
    minor = [f for f in c.found if f["name"] not in allowed and not f["serious"]]
    ok = [f for f in c.found if f["name"] in allowed]
    todo = dict(c.unsure)
    groups = {}
    for f in bad:
        groups.setdefault(f["fix"], []).append(f)
    look = f", {len(todo)} couldn't be tested" if todo else ""
    out = [f"## Credit Check: {len(groups)} confirmed{look}" if bad else f"## Credit Check: no holes confirmed{look}{', but read the notes below' if minor else ''}", "",
           f"Schemas: {clean(', '.join(schemas))}. Watching {len(c.watched)} credit and plan columns."]
    if not c.watched:
        out += ["", "**No credit or plan columns were recognised, so this result means very little.** List yours in credit-check.toml."]
    for fix, fs in groups.items():
        out += [""] + [f"- **{clean(f['name'])}**: {clean(f['what'])}." for f in fs]
        out += ["", f"Fix ({'tested, it blocks this attack' if all(f['fix_tested'] for f in fs) else 'NOT enough on its own, look at this by hand'}):", "", "    " + fix if showable(fix) else "This name has unusual characters, so the exact fix is only in the file saved by `--json`."]
    if bad:
        out += ["", "A fix can also stop a page that writes these columns or calls these functions itself. Try your app after applying it."]
    if minor:
        out += ["", "Users can also do these. They may be fine, so check that your app doesn't trust the values:"] + [f"- {clean(f['name'])}: {clean(f['what'])}" for f in minor]
    if not c.same_login:
        out += ["", "Note: this login can't copy Supabase's web login exactly, so a rule that checks `session_user` may be judged wrongly. Use the default address."]
    ways = [w for w in c.ways if w["name"] not in allowed]
    hit = {f["name"] for f in c.found if f["serious"]}
    hit |= {n.rsplit(".", 1)[0] for n in hit if not n.endswith("()")}
    if not c.guarded:
        out += ["", "No list of ways in, because no column here looked like something a user spends or a plan they're on. Name yours in credit-check.toml."]
    else:
        out += ["", "### Every way in", "", f"Protecting: {clean(', '.join(c.guarded))}.", ""]
        if c.ways:
            out += [f"A user's request can only change these through the {len(c.ways)} places below. Some may be fine, or not really able to change them, so check each one. Approve it in credit-check.toml if you're happy with it.", ""]
            out += [f"- {clean(w['name'])} ({w['who']}): {clean(w['path'])}" + (" **An attack worked here.**" if w["name"] in hit else " Allowed." if w["name"] in allowed else "") for w in c.ways]
        else:
            out += ["**No way in.** No request from a user can change these, as long as Postgres works as documented and your secret key stays secret."]
        out += ["", "This doesn't cover your own server code, scheduled jobs, or a payment system that adds credits when it shouldn't."]
    if ok:
        out += ["", "Allowed by credit-check.toml: " + "; ".join(f"{clean(f['name'])} ({clean(allowed[f['name']])})" for f in ok)]
    if todo:
        out += ["", "Couldn't test these, so look at them by hand:"] + [f"- {clean(n)}: {clean(why)}" for n, why in todo.items()]
    out += ["", "Every confirmed hole was really carried out on this copy, then undone. " + ("Things it couldn't test may still be holes." if todo else "No confirmed holes doesn't prove the app is safe.")]
    print("\n".join(out))
    if p := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(p, "a") as s:
            s.write("\n".join(out) + "\n")
    if o.json:
        o.json.write_text(json.dumps(dict(confirmed=bad, may_be_fine=minor, allowed=ok, not_tested=[dict(name=n, why=w) for n, w in todo.items()], watched=[f"{r['name']}.{x['name']}" for r, x in c.watched], guarded=c.guarded, ways_in=c.ways), indent=1))
    return 1 if bad or o.strict and ways else 0


if __name__ == "__main__":
    sys.exit(main())
