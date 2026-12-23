"""Compare the tool with the proved answers in Proofs.lean, on a real throwaway Postgres.
  uv run --with "psycopg[binary]" python test_all.py
"""
import atexit, collections, contextlib, io, itertools, json, os, pathlib, re, shutil, subprocess, sys, tempfile
for k in [k for k in os.environ if k.startswith("PG")]:
    del os.environ[k]  # so nothing here can be pointed at another database
import psycopg

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import credit_check as cc
import ways_in as wi

SQL_CHECK = next(f for f in (HERE.parent / "one-minute-check.sql", HERE.parent.parent / "One Minute Check.sql") if f.exists()).read_text()
STAND_IN = """
create role anon nologin; create role authenticated nologin; create role service_role nologin bypassrls; create role authenticator login noinherit; grant anon, authenticated, service_role to authenticator;
create schema auth; create table auth.users(id uuid primary key, email text);
create function auth.uid() returns uuid language sql stable as $$ select (nullif(current_setting('request.jwt.claims', true), '')::jsonb ->> 'sub')::uuid $$;
create function auth.role() returns text language sql stable as $$ select nullif(current_setting('request.jwt.claims', true), '')::jsonb ->> 'role' $$;
grant usage on schema auth, public to anon, authenticated, service_role;
create function public.refuse() returns trigger language plpgsql as $$ begin raise exception 'not allowed'; end $$;
revoke execute on function public.refuse() from public;
"""
bad = []


def expect(name, got, want):
    if got != want:
        bad.append(name)
        print(f"  FAIL {name}: got {got}, expected {want}")


home = tempfile.mkdtemp(dir="/tmp", prefix="cc")
subprocess.run(["initdb", "-D", f"{home}/d", "-U", "postgres", "-A", "trust"], check=True, capture_output=True)
subprocess.run(["pg_ctl", "-D", f"{home}/d", "-o", f"-c listen_addresses='' -k {home}", "-l", f"{home}/log", "-w", "start"], check=True, capture_output=True)
atexit.register(lambda: (subprocess.run(["pg_ctl", "-D", f"{home}/d", "-m", "immediate", "stop"], capture_output=True), shutil.rmtree(home, ignore_errors=True)))
admin = psycopg.connect(host=home, user="postgres", dbname="postgres", autocommit=True)
assert pathlib.Path(admin.execute("show data_directory").fetchone()[0]).resolve() == pathlib.Path(home, "d").resolve(), "wrong database"


made_all = []


def make(name, body):
    made_all.append(name)
    admin.execute(f"create database {name}")
    dsn = f"host={home} user=postgres dbname={name}"
    with psycopg.connect(dsn, autocommit=True) as db:
        db.execute(STAND_IN if name == "grid" else "create schema auth;" + STAND_IN.split("create schema auth;")[1])  # roles are shared
        db.execute(body)
    return dsn


# ---- 1. every setup in the proved list, for each of the three attacks
truth = [tuple(x == "1" for x in line.split()) for line in subprocess.run(
    ["lean", "--run", HERE / "Proofs.lean"], check=True, capture_output=True, text=True).stdout.splitlines()]
setups = [(r, g, p, b, t) for r in (0, 1) for g in ("none", "other", "this", "table") for p in ("none", "own", "never") for b in (0, 1) for t in (0, 1)]
assert len(truth) == len(setups) == 96
body, want = [], {}
for verb in ("update", "insert", "delete"):
    for i, ((rls, grant, policy, blocker, trigger), (works, listed)) in enumerate(zip(setups, truth)):
        if verb == "delete" and grant in ("other", "this"):
            continue  # Postgres can't give delete on single columns
        t, col = f"t_{verb}_{i:02}", "delta" if verb == "delete" else "credits"
        if verb == "delete":
            t = f"credit_ledger_{i:02}"
        body.append(f"create table {t}(id uuid primary key, user_id uuid not null, name text, {col} int not null default 0);")
        if rls:
            body.append(f"alter table {t} enable row level security;")
        other = "name" if verb == "update" else "id, user_id, name"
        this = "credits" if verb == "update" else "id, user_id, name, credits"
        if grant != "none":
            body.append(f"grant {verb}{dict(other=f'({other})', this=f'({this})', table='')[grant]} on {t} to authenticated;")
        cond = "with check" if verb == "insert" else "using"
        if policy != "none":
            body.append(f"create policy p on {t} for {verb} {cond} ({'user_id = auth.uid()' if policy == 'own' else 'false'});")
        if blocker:
            body.append(f"create policy b on {t} as restrictive for {verb} {cond} (false);")
        if trigger:
            body.append(f"create trigger g before {verb} on {t} for each row execute function refuse();")
        want[f"public.{t}.{col}"] = (works, listed)
dsn = make("grid", "\n".join(body))
c = cc.check(dsn, ["public"])
found = {f["name"]: f for f in c.found}
quick = {r[1] for r in psycopg.connect(dsn).execute(SQL_CHECK)}
for name, (works, listed) in want.items():
    expect("tool " + name, name in found, works)
    expect("free check " + name, name in quick, listed)
expect("every printed fix blocks its attack", all(f["fix_tested"] for f in c.found), True)
expect("nothing left untested", c.unsure, [])
print(f"1. {len(want)} setups, {sum(w for w, _ in want.values())} with a working attack: tool and free check compared with the proofs")

# ---- 2. the printed fixes, applied for real, leave nothing behind
with psycopg.connect(dsn, autocommit=True) as db:
    for f in c.found:
        db.execute(f["fix"])
expect("holes left after applying every fix", [f["name"] for f in cc.check(dsn, ["public"]).found], [])
print(f"2. {len(c.found)} fixes applied for real, then checked again")

# ---- 3. functions, views, plans and awkward cases
cases = {
    "add_any": ("bad", "function {n}(u uuid, n int) returns void language sql security definer as 'update w set credits = credits + n where user_id = u'"),
    "add_own": ("bad", "function {n}(n int) returns void language sql security definer as 'update w set credits = credits + n where user_id = auth.uid()'"),
    "spend_no_sign_check": ("bad", "function {n}(n int) returns void language sql security definer as 'update w set credits = credits - n where user_id = auth.uid()'"),
    "spend_ok": ("safe", "function {n}(n int) returns void language plpgsql security definer as $$ begin if n <= 0 then raise exception 'no'; end if; update w set credits = credits - n where user_id = auth.uid(); end $$"),
    "drain_others": ("bad", "function {n}(u uuid, n int) returns void language plpgsql security definer as $$ begin if n <= 0 then raise exception 'no'; end if; update w set credits = credits - n where user_id = u; end $$"),
    "bonus_forever": ("bad", "function {n}() returns void language sql security definer as 'update w set credits = credits + 5 where user_id = auth.uid()'"),
    "bonus_once": ("safe", "function {n}() returns void language sql security definer as 'update w set credits = credits + 5, got_bonus = true where user_id = auth.uid() and not got_bonus'"),
    "service_only": ("safe", "function {n}(u uuid, n int) returns void language plpgsql security definer as $$ begin if auth.role() <> 'service_role' then raise exception 'no'; end if; update w set credits = credits + n where user_id = u; end $$"),
    "hidden_inner": ("bad", "function {n}(n int) returns void language sql security definer as 'select inner_add(auth.uid(), n)'"),
    "dynamic": ("bad", "function {n}(n int) returns void language plpgsql security definer as $$ begin execute 'update w set cre' || 'dits = $1 where user_id = $2' using n, auth.uid(); end $$"),
    "set_double": ("bad", "function {n}(n int) returns void language sql security definer as 'update w set credits = n * 2 where user_id = auth.uid()'"),
    "small_only": ("bad", "function {n}(n int) returns void language plpgsql security definer as $$ begin if n > 50 or n < 0 then raise exception 'no'; end if; update w set credits = credits + n where user_id = auth.uid(); end $$"),
    "reset_same": ("safe", "function {n}(n int) returns void language sql security definer as 'update w set credits = 20 where user_id = auth.uid() and credits < 20'"),
    "callers_rights": ("safe", "function {n}(u uuid, n int) returns void language sql as 'update w set credits = credits + n where user_id = u'"),
    "make_pro": ("bad", "function {n}() returns void language sql security definer as $$ update w set plan = 'pro' where user_id = auth.uid() $$"),
}
extra = """
create table w(user_id uuid primary key, credits int not null default 0, got_bonus bool not null default false, plan text not null default 'free');
alter table w enable row level security;
create function inner_add(u uuid, n int) returns void language sql security definer as 'update w set credits = credits + n where user_id = u'; revoke execute on function inner_add from public;
create table v_base(id uuid primary key, credits int); alter table v_base enable row level security;
create view v_leaky as select * from v_base; grant update on v_leaky to authenticated;
create view v_strict with (security_invoker = true) as select * from v_base; grant update on v_strict to authenticated;
create type tier as enum ('free', 'gold'); create table p_enum(id uuid primary key, plan tier not null default 'free'); alter table p_enum enable row level security;
create policy p on p_enum for update using (id = auth.uid()); grant update on p_enum to authenticated;
create table p_check(id uuid primary key, plan text not null default 'free' check (plan in ('free', 'max'))); alter table p_check enable row level security;
create policy p on p_check for update using (id = auth.uid()); grant update on p_check to authenticated;
create table p_flag(id uuid primary key, is_pro bool not null default false); grant update on p_flag to anon;
create table capped(id uuid primary key, credits int not null check (credits between 0 and 100)); grant update on capped to authenticated;
create table quiet_guard(id uuid primary key, credits int); grant update on quiet_guard to authenticated;
create function keep() returns trigger language plpgsql as $$ begin new.credits := old.credits; return new; end $$; create trigger g before update on quiet_guard for each row execute function keep();
create table usage(id uuid primary key, credits_used int not null); grant update on usage to authenticated;
create table teams(id uuid primary key); create table team_members(team_id uuid references teams, user_id uuid references auth.users, primary key(team_id, user_id));
create table team_credits(team_id uuid primary key references teams, balance int not null); alter table team_credits enable row level security; grant select on team_members to authenticated;
create policy p on team_credits for update using (exists (select 1 from team_members m where m.team_id = team_credits.team_id and m.user_id = auth.uid())); grant update on team_credits to authenticated;
create table "odd ""name""; drop table w; --"(id uuid primary key, "my credits" int); grant update on "odd ""name""; drop table w; --" to authenticated;
create type ws_kind as enum ('personal', 'team');
create table workspaces(id uuid primary key default gen_random_uuid(), kind ws_kind not null, owner_id uuid references auth.users); create unique index on workspaces(owner_id) where kind = 'personal'; alter table workspaces enable row level security;
create table workspace_wallets(workspace_id uuid primary key references workspaces, balance int not null default 0); alter table workspace_wallets enable row level security;
create table wallet_log(id bigserial primary key, workspace_id uuid references workspaces, entry_type text not null check (entry_type in ('spend', 'refund', 'grant'))); alter table wallet_log enable row level security;
create function on_signup() returns trigger language plpgsql security definer as $$ declare w uuid; begin insert into workspaces(kind, owner_id) values ('personal', new.id) returning id into w; insert into workspace_wallets values (w, 5); return new; end $$;
create trigger t after insert on auth.users for each row execute function on_signup(); revoke execute on function keep(), on_signup() from public;
create function ws_grant(p_workspace_id uuid, p_type text, p_amount int) returns void language plpgsql security definer as $$ begin insert into wallet_log(workspace_id, entry_type) values (p_workspace_id, p_type);
  if p_type = 'spend' then raise exception 'wrong type'; end if; insert into workspace_wallets values (p_workspace_id, p_amount) on conflict (workspace_id) do update set balance = workspace_wallets.balance + p_amount; end $$;
create table daily_credit_claims(workspace_id uuid not null, claim_date date not null default current_date, amount int, primary key(workspace_id, claim_date)); alter table daily_credit_claims enable row level security;
create function ws_daily(p_workspace_id uuid, p_amount int) returns boolean language plpgsql security definer as $$ begin if exists (select 1 from daily_credit_claims where workspace_id = p_workspace_id and claim_date = current_date) then return false; end if;
  insert into daily_credit_claims(workspace_id) values (p_workspace_id); update workspace_wallets set balance = balance + p_amount where workspace_id = p_workspace_id; return true; end $$;
create table paired(id uuid primary key, method text not null default 'card', credits_spent int, check ((method = 'card' and credits_spent is null) or (method = 'credits' and credits_spent between 1 and 1000))); grant update on paired to authenticated;
create table plain_balance(id uuid primary key, balance int); grant delete on plain_balance to authenticated;
create function silent_no(n int) returns void language plpgsql security definer as $$ begin if auth.role() = 'service_role' then update w set credits = credits + n; end if; end $$;
create table profiles_auto(id uuid primary key, plan text not null default 'free'); alter table profiles_auto enable row level security; create policy p on profiles_auto for insert with check (id = auth.uid()); grant insert on profiles_auto to authenticated;
create table profiles_redo(id uuid primary key, plan text not null default 'free'); create policy p on profiles_redo using (id = auth.uid()) with check (id = auth.uid()); alter table profiles_redo enable row level security; grant insert, delete on profiles_redo to authenticated;
create function on_signup2() returns trigger language plpgsql security definer as $$ begin insert into profiles_auto(id) values (new.id); insert into profiles_redo(id) values (new.id); return new; end $$;
create trigger t2 after insert on auth.users for each row execute function on_signup2(); revoke execute on function on_signup2() from public;
create table published_apps(id uuid primary key, estimated_credits int); grant update on published_apps to authenticated;
create table worked_out(id uuid primary key, a int, credits int generated always as (a * 2) stored); grant insert, update on worked_out to authenticated;
create table admin_guard(id uuid primary key, is_admin bool not null default false); grant update on admin_guard to authenticated;
create function guard_admin() returns trigger language plpgsql as $$ begin if session_user not in ('postgres', 'supabase_admin') then new.is_admin := old.is_admin; end if; return new; end $$; create trigger g before update on admin_guard for each row execute function guard_admin();
create table jobs(id uuid primary key, credits int); grant update on jobs to authenticated;
create table half_revoked(user_id uuid primary key, plan text not null default 'free'); alter table half_revoked enable row level security;
create function set_plan_admin(u uuid, p_plan text) returns void language sql security definer as 'update half_revoked set plan = p_plan where user_id = u'; revoke execute on function set_plan_admin from anon, authenticated;
create table api_keys(id uuid primary key, tokens int); grant update on api_keys to authenticated;
"""
names = {"v_leaky.credits": True, "v_strict.credits": False, "p_enum.plan": True, "p_check.plan": True, "p_flag.is_pro": True, "capped.credits": True,
         "quiet_guard.credits": False, "usage.credits_used": True, "team_credits.balance": True, 'odd "name"; drop table w; --.my credits': True,
         "api_keys.tokens": False, "plain_balance.balance": False, "admin_guard.is_admin": False, "jobs.credits": True, "set_plan_admin()": True, "profiles_auto.plan": False, "profiles_redo.plan": True, "published_apps.estimated_credits": True, "worked_out.credits": True, "paired.credits_spent": True, "w.credits": False, "w.plan": False}
dsn = make("special", extra + ";\n".join(f"create {q.format(n=n)}" for n, (_, q) in cases.items()))
state = "select md5(string_agg(x::text, '|')) from (select user_id::text x from w union all select id::text from auth.users union all select relname from pg_class union all select relacl::text from pg_class) y"
before = psycopg.connect(dsn).execute(state).fetchone()
c = cc.check(dsn, ["public"])
found = {f["name"]: f for f in c.found}
for n, (kind, _) in cases.items():
    expect(n, f"public.{n}()" in found, kind == "bad")
for n, hole in names.items():
    expect(n, "public." + n in found, hole)
quick = {r[1].split("(")[0].replace('"', "") for r in psycopg.connect(dsn).execute(SQL_CHECK)}  # it only reads settings, so some tricks get past it
expect("what the free check misses", sorted(n for n in found if n.removesuffix("()").replace('"', "") not in quick), ["public.bonus_forever()", "public.dynamic()", "public.hidden_inner()"])
expect("fixes block their attacks", [f["name"] for f in c.found if not f["fix_tested"]], [])
expect("what matters is told apart", {n: found["public." + n]["serious"] for n in ("jobs.credits", "published_apps.estimated_credits", "p_flag.is_pro", "capped.credits", "add_any()", "usage.credits_used")},
       {"jobs.credits": False, "published_apps.estimated_credits": False, "p_flag.is_pro": True, "capped.credits": True, "add_any()": True, "usage.credits_used": False})
for i, (tables, serious) in enumerate({"credits(user_id uuid primary key, amount int)": True, "credit_transactions(id uuid primary key, user_id uuid, amount int)": True,
        "user_credits(user_id uuid primary key, balance int); create table credit_transactions(id uuid primary key, user_id uuid, amount int)": False}.items()):
    last = tables.split("create table ")[-1].split("(")[0]
    d = make(f"level{i}", f"create table {tables}; grant update on {last} to authenticated;")
    expect(f"{last}.amount matters, case {i}", [f["serious"] for f in cc.check(d, ["public"]).found], [serious])
expect("credits owned by a workspace", "public.ws_grant()" in found, True)
expect("any amount, once a day", "public.ws_daily()" in found, True)
expect("never quiet about what it couldn't settle", sorted(n for n, _ in c.unsure), ["public.service_only()", "public.silent_no()"])
expect("other users noticed", "another user" in found["public.drain_others()"]["what"], True)
expect("database left exactly as it was", psycopg.connect(dsn).execute(state).fetchone(), before)
expect("a named column is watched", "public.api_keys.tokens" in {f["name"] for f in cc.check(dsn, ["public"], ["public.api_keys.tokens"]).found}, True)
expect("two runs agree", [f["name"] for f in cc.check(dsn, ["public"]).found], [f["name"] for f in c.found])
print(f"3. {len(cases) + len(names)} functions, views, plans and awkward cases; unsure: {c.unsure}")

# ---- 4. safety: it must refuse anything that isn't a local, empty copy
for d in ("host=db.abc.supabase.co", "postgresql://u:p@aws-0-us-east-1.pooler.supabase.com:6543/postgres", "host=127.0.0.1,evil.example", "host=/tmp,evil.example",
          "host=localhost hostaddr=8.8.8.8", "service=prod", "host=127.0.0.1.evil.example", "host=10.0.0.5"):
    try:
        cc.refuse_unless_local(d); expect("refuses " + d, False, True)
    except cc.CannotRun:
        pass
for k in ("PGHOST", "PGHOSTADDR", "PGSERVICE"):
    os.environ[k] = "8.8.8.8"
    try:
        cc.refuse_unless_local("dbname=x"); expect("refuses " + k, False, True)
    except cc.CannotRun:
        pass
    del os.environ[k]
with psycopg.connect(dsn, autocommit=True) as db:
    db.execute("create function call_out() returns void language plpgsql security definer as $$ begin perform http_post('x', 'y'); update w set credits = 1; end $$")
c = cc.check(dsn, ["public"])
expect("outside calls are never run", [n for n, _ in c.unsure if "call_out" in n], ["public.call_out()"])
with psycopg.connect(dsn, autocommit=True) as db:
    db.execute("insert into auth.users select gen_random_uuid() from generate_series(1, 51)")
try:
    cc.check(dsn, ["public"]); expect("refuses real-looking data", False, True)
except cc.CannotRun:
    pass
expect("log commands can't be faked", "::" in cc.clean("x\n::set-output name=a::b"), False)
few = make("few", "create table p(id uuid primary key, credits int); grant update on p to authenticated; insert into auth.users values (gen_random_uuid())")
try:
    cc.check(few, ["public"]); expect("refuses a database with a user in it", False, True)
except cc.CannotRun:
    pass
expect("runs if you say it's a throwaway", bool(cc.check(few, ["public"], throwaway=True).found), True)
expect("a tunnel to a public server is refused", [cc.public_address(a) for a in (None, "127.0.0.1/32", "172.18.0.2/32", "fd00::1/128", "52.1.2.3/32", "2600:1f18::1/128")], [False] * 4 + [True] * 2)
print("4. safety refusals")

# ---- 5. problems an outside review found, with close relatives and safe look-alikes
own = "alter table p enable row level security; grant {g} on p to authenticated; create policy c on p for {v} to authenticated {w} ({x});"
insert_if = lambda x: own.format(g="insert", v="insert", w="with check", x="id = auth.uid() and " + x)
update_if = lambda x: own.format(g="update", v="update", w="using (id = auth.uid()) with check", x=x)
num, plan = "create table p(id uuid primary key, credits int not null default {d}); ", "create table p(id uuid primary key, plan text not null default 'free'{c}); "
made = "create table p(id uuid primary key, units int not null default 0, credits int generated always as (units * 2) stored); "
nope = "create function refuse_revoke() returns event_trigger language plpgsql as $$ begin raise exception 'no'; end $$; create event trigger e on ddl_command_start when tag in ('REVOKE') execute function refuse_revoke();"
H, U, S, C = "hole", "unsure", "safe", "public.p.credits"
review = {  # setup, name, what the tool should say, whether the free check should list it
    "limit of 10": (num.format(d=0) + insert_if("credits between 0 and 10"), C, H, True),
    "limit of 10, or service role": (num.format(d=0) + insert_if("credits between 0 and 10 or auth.role() = 'service_role'"), C, H, True),
    "exactly 7345": (num.format(d=0) + insert_if("credits = 7345"), C, H, True),
    "refill up to 5": (num.format(d=0) + update_if("credits <= 5"), C, H, True),
    "only what sign-up gives": (num.format(d=10) + insert_if("credits <= 10"), C, U, True),
    "can't change it": (num.format(d=0) + update_if("credits = (select q.credits from p q where q.id = auth.uid())"), C, U, True),
    "service role only": (num.format(d=0) + own.format(g="update", v="update", w="using", x="auth.role() = 'service_role'"), C, S, False),
    "service role only, written another way": (num.format(d=0) + own.format(g="all", v="all", w="using", x="(select auth.role()) = 'service_role'"), C, S, False),
    "never": (num.format(d=0) + own.format(g="all", v="all", w="using", x="false"), C, S, False),
    "signed out too": (num.format(d=0) + "alter table p enable row level security; grant update on p to anon; create policy c on p for update using (id = auth.uid() or true);", C, H, True),
    "worked out, can set": (made + own.format(g="update (units)", v="update", w="using", x="id = auth.uid()"), C, H, True),
    "worked out, can't set": (made + "alter table p add name text; " + own.format(g="update (name)", v="update", w="using", x="id = auth.uid()"), C, S, False),
    "charge in a credits column": ("create table credit_ledger(id uuid primary key, user_id uuid not null, credits int not null); alter table credit_ledger enable row level security; grant select, delete on credit_ledger to authenticated; create policy o on credit_ledger using (user_id = auth.uid());", "public.credit_ledger.credits", H, True),
    "only a free plan": (plan.format(c=" check (plan = 'free')") + insert_if("true"), "public.p.plan", S, True),
    "can only go back to free": (plan.format(c=" check (plan in ('pro', 'free'))") + update_if("plan = 'free'"), "public.p.plan", U, True),
    "paid plan listed first": (plan.format(c=" check (plan in ('pro', 'free'))") + update_if("true"), "public.p.plan", H, True),
    "any number of inputs": ("create table w(user_id uuid primary key, credits int); create function many(variadic n int[]) returns void language sql security definer as 'update w set credits = n[1]';", "public.many()", U, True),
    "outside, through another": ("create table w(user_id uuid primary key, credits int); create function http_post() returns int language sql as 'select 1'; create function top_up(n int) returns void language sql security definer as 'select http_post(); update w set credits = n';", "public.top_up()", U, True),
}
kinds = lambda c, n: H if n in {f["name"] for f in c.found} else U if n in {x for x, _ in c.unsure} else S
for i, (label, (body_, name, say, free)) in enumerate(review.items()):
    d = make(f"review{i}", body_)
    c = cc.check(d, ["public"])
    expect(label, kinds(c, name), say)
    expect(label + ", fix", [f["name"] for f in c.found if not f["fix_tested"]], [])
    expect(label + ", free check", name.removesuffix("()") in {r[1].split("(")[0] for r in psycopg.connect(d).execute(SQL_CHECK)}, free)

# every pair of limits, against limit_is_enough in Proofs.lean
ends, body_, lim = (0, 3, 10, 50, 7345), [], {}
for a in ends:
    for b in ends:
        for verb, start in (("insert", 0), ("insert", 10), ("update", 0)):
            t = f"lim_{verb}_{a}_{b}_{start}"
            body_.append(f"create table {t}(id uuid primary key, credits int not null default {start}); alter table {t} enable row level security; grant {verb} on {t} to authenticated; "
                        f"create policy p on {t} for {verb} {'with check (' if verb == 'insert' else 'using (id = auth.uid()) with check ('}id = auth.uid() and credits between {a} and {b});")
            lim[f"public.{t}.credits"] = H if a <= b and b > start else U
c = cc.check(make("limits", "\n".join(body_)), ["public"])
for n, w in lim.items():
    expect("limits " + n, kinds(c, n), w)


def report(d, *more):
    """What a person sees, and what gets saved."""
    out, folder = io.StringIO(), pathlib.Path(tempfile.mkdtemp(dir=home))
    old, sys.argv = sys.argv, ["credit_check", "--dsn", d, "--folder", str(folder), "--json", str(folder / "j"), *more]
    with contextlib.redirect_stdout(out):
        cc.main()
    sys.argv = old
    return out.getvalue(), (folder / "j").read_text()


c = cc.check(make("bad_fix", num.format(d=0) + "grant update on p to authenticated;" + nope), ["public"])
expect("a fix that can't run isn't called tested", [f["fix_tested"] for f in c.found], [False])
c = cc.check(make("bad_fix_fn", "create table w(user_id uuid primary key, credits int); create function add_all(n int) returns void language sql security definer as 'update w set credits = credits + n';" + nope), ["public"])
expect("nor one for a function", [f["fix_tested"] for f in c.found], [False])
d = make("shown", """create table "a|b"(id uuid primary key, credits int); create table "a/b"(id uuid primary key, credits int); create table "caf\u00e9"(id uuid primary key, credits int); create table "x\n::error::y"(id uuid primary key, credits int);
grant update on "a|b", "caf\u00e9", "x\n::error::y" to authenticated;""")
text, saved = report(d)
shown = re.findall(r"^    (revoke .*)$", text, re.M)
with psycopg.connect(d, autocommit=True) as db:
    for q in shown:
        db.execute(q)
expect("printed fixes hit the right tables", [f["name"] for f in cc.check(d, ["public"]).found], ["public.x\n::error::y.credits"])
expect("no line a build log would obey", [x for x in text.splitlines() if x.lstrip().startswith("::")], [])
with psycopg.connect(d, autocommit=True) as db:
    for f in json.loads(saved)["confirmed"]:
        db.execute(f["fix"])
expect("saved fixes close everything", cc.check(d, ["public"]).found, [])
text, saved = report(make("secret", "create table p(id uuid primary key, credits int check (credits < 5 or credits is null)); grant update on p to authenticated; create function credits_probe() returns void language plpgsql as $$ begin raise exception 'private-marker'; end $$; "
                          "create function credits_probe2() returns void language plpgsql as $$ begin perform 'private-marker'::int; end $$;"))
expect("error messages stay private", ["private-marker" in x for x in (text, saved)], [False, False])
expect("but the refusal is reported", "credits_probe()" in text and "credits_probe2()" in text, True)
d = make("caller", """create sequence calls; create function http_post() returns bigint language sql as $$ select nextval('calls') $$; create function go_out() returns bigint language sql as 'select http_post()';
create function on_new() returns trigger language plpgsql as $$ begin perform go_out(); return new; end $$; create trigger s after insert on auth.users for each row execute function on_new();
create table p(id uuid primary key, credits int); grant update on p to authenticated; create trigger g before update on p for each row execute function on_new();""")
c = cc.check(d, ["public"])
expect("triggers never reach outside", psycopg.connect(d).execute("select last_value, is_called from calls").fetchone(), (1, False))
expect("and that's reported", sorted(n for n, _ in c.unsure), ["public.go_out()", "public.http_post()", "public.p.credits", "trigger g on p", "trigger s on auth.users"])
expect("the triggers are back on", psycopg.connect(d).execute("select count(*) from pg_trigger where tgenabled = 'O' and not tgisinternal").fetchone()[0], 2)
# the same outside call hidden in a default, a check, a view, and SQL that's put together as it runs
d = make("hidden_calls", """create sequence calls; create function http_post() returns bigint language sql as $$ select nextval('calls') $$; grant usage on sequence calls to authenticated;
create table a(id uuid primary key, credits int, stamp bigint default http_post()); create table b(id uuid primary key, credits int check (credits < http_post())); create view v as select id, credits, http_post() from a;
create table w(user_id uuid primary key, credits int); create function sneaky(n int) returns void language plpgsql security definer as $$ begin execute 'select ht' || 'tp_post()'; update w set credits = n; end $$;
grant all on a, b, v to authenticated;""")
c = cc.check(d, ["public"])
expect("no hidden route reaches outside", psycopg.connect(d).execute("select last_value, is_called from calls").fetchone(), (1, False))
expect("and each one is reported", {kinds(c, n) for n in ("public.b.credits", "public.sneaky()", "public.http_post()")}, {U})
expect("the functions are back as they were", "nextval" in psycopg.connect(d).execute("select prosrc from pg_proc where proname = 'http_post'").fetchone()[0], True)
# a real outside connection, with its name put together as it runs
d = make("dials_out", f"""create extension dblink; create table w(user_id uuid primary key, credits int); create table log(x int); create function pay(n int) returns void language plpgsql security definer as $$ begin
execute 'select dbl' || 'ink_exec(''host={home} user=postgres dbname=dials_out'', ''insert into log values (1)'')'; update w set credits = n; end $$;""")
c = cc.check(d, ["public"])
expect("a disguised outside connection never happens", (kinds(c, "public.pay()"), psycopg.connect(d).execute("select count(*) from log").fetchone()[0]), (U, 0))
# every order of applying the fixes has to end with every hole closed
both = "create table p(id uuid primary key, name text, credits int not null default 0, units int not null default 0, total_credits int generated always as (units * 2) stored, plan text not null default 'free'); alter table p enable row level security; create policy c on p using (id = auth.uid()); grant insert, update on p to authenticated;"
fixes = list(dict.fromkeys(f["fix"] for f in cc.check(make("orders", both), ["public"]).found))
for i, order in enumerate(itertools.permutations(fixes)):
    d = make(f"order{i}", both)
    with psycopg.connect(d, autocommit=True) as db:
        for q in order:
            db.execute(q)
    expect(f"fixes in order {i}", [f["name"] for f in cc.check(d, ["public"]).found], [])
for i, (name, text) in enumerate({
        "config.toml": '[api]\nschemas = ["public", "shop"]\n[db]\nport = 5999\n',
        "config.jsonc": '\ufeff{ // "port": 1,\n "api": {"schemas": ["public", "shop",], /* "schemas": [] */ "extra": "http://x/,]"},\n "db": {"port": 5999,},\n}'}.items()):
    folder = pathlib.Path(home, f"cfg{i}"); (folder / "supabase").mkdir(parents=True); (folder / "supabase" / name).write_text(text)
    expect("reads " + name, cc.read_settings(folder)[1:], (["public", "shop"], 5999))
print(f"5. {len(review)} reviewed setups, {len(lim)} pairs of limits checked against the proof, plus fixes that fail, odd names, private errors and triggers that reach outside")

# ---- 6. the list of ways in. First the walk itself, on all 512 maps of three things, against the proved answers.
proved = [[int(x) for x in line.split()] for line in subprocess.run(["lean", "--run", HERE / "Proofs.lean", "maps"], check=True, capture_output=True, text=True).stdout.splitlines()]
walked = [[int(a in wi.closure([(x, y) for x in range(3) for y in range(3) if m >> (x * 3 + y) & 1], [0])) for a in range(3)] for m in range(512)]
admin.execute("create role supabase_auth_admin nologin")
expect("the walk matches the proofs on every map", walked, proved)

# Then real routes. Each one is really used to change credits, so leaving it off the list would be a wrong promise.
base = """create table w(user_id uuid primary key, name text, credits int not null default 0); alter table w enable row level security;
create table notes(id uuid primary key, body text); grant all on notes to authenticated; create table seen(n int);
create function top_up() returns int language sql security definer as 'update w set credits = credits + 7 returning credits'; revoke execute on function top_up() from public;
create function fire() returns trigger language plpgsql security definer as $$ begin update w set credits = credits + 7; return new; end $$; revoke execute on function fire() from public; """
add_note = "insert into notes values (gen_random_uuid(), 'x')"
routes = {  # setup, what a signed-in user runs, where the list has to say it starts
    "a function": ("grant execute on function top_up() to authenticated;", "select top_up()", "public.top_up()"),
    "a function calling a function": ("create function outer_one() returns int language plpgsql security definer as $$ begin return top_up(); end $$;", "select outer_one()", "public.outer_one()"),
    "SQL built as it runs": ("create function built() returns void language plpgsql security definer as $$ begin execute 'update ' || chr(119) || ' set credits = 9'; end $$;", "select built()", "public.built()"),
    "a trigger on another table": ("create trigger t after insert on notes for each row execute function fire();", add_note, "public.notes"),
    "a trigger two tables away": ("create table log(x int); create trigger t after insert on log for each statement execute function fire(); create function note() returns trigger language plpgsql security definer as $$ begin insert into log values (1); return new; end $$; create trigger n after insert on notes for each row execute function note();", add_note, "public.notes"),
    "a default value": ("grant execute on function top_up() to authenticated; revoke usage on schema public from public; create schema open; grant usage on schema open to authenticated; create table open.t(a int, b int default public.top_up()); grant insert on open.t to authenticated;", "insert into open.t(a) values (1)", "open.t"),
    "a row rule": ("create function allowed() returns boolean language plpgsql volatile security definer as $$ begin update w set credits = credits + 7; return true; end $$; create table r(a int); alter table r enable row level security; create policy p on r for insert with check (allowed()); grant insert on r to authenticated;", "insert into r values (1)", "public.r"),
    "a check on a table": ("grant execute on function top_up() to authenticated; create table k(a int check (top_up() > a)); grant insert on k to authenticated;", "insert into k values (0)", "public.k"),
    "a view with its owner's rights": ("create view every_wallet as select * from w; grant update on every_wallet to authenticated;", "update every_wallet set credits = 9", "public.every_wallet"),
    "a view with a trigger": ("create view v as select 1 as a; create trigger t instead of insert on v for each row execute function fire(); grant insert on v to authenticated;", "insert into v values (1)", "public.v"),
    "deleting something it hangs off": ("create table team(id uuid primary key); insert into team select user_id from w; alter table w add foreign key (user_id) references team on delete cascade; grant delete, select on team to authenticated;", "delete from team", "public.team"),
    "a trigger that edits the row": ("create function boost() returns trigger language plpgsql as $$ begin new.credits := old.credits + 7; return new; end $$; create trigger t before update on w for each row execute function boost(); grant update (name), select on w to authenticated; create policy p on w using (true);", "update w set name = 'x'", "public.w"),
    "a trigger that swaps the row": ("create function boost() returns trigger language plpgsql as $$ declare r w; begin r := new; r.credits := 99; return r; end $$; create trigger t before update on w for each row execute function boost(); grant update (name), select on w to authenticated; create policy p on w using (true);", "update w set name = 'x'", "public.w"),
    "a trigger hiding it in a comment": ("create function boost() returns trigger language plpgsql as $$ begin new /* ; */ . /* x */ credits := 99; return new; end $$; create trigger t before update on w for each row execute function boost(); grant update (name), select on w to authenticated; create policy p on w using (true);", "update w set name = 'x'", "public.w"),
    "taking over someone's row": ("grant update (user_id), select on w to authenticated; create policy p on w using (true);", "update w set user_id = gen_random_uuid()", "public.w"),
    "a new row with a gift in it": ("alter table w alter credits set default 50; grant insert (user_id) on w to authenticated; create policy p on w for insert with check (true);", "insert into w(user_id) values (gen_random_uuid())", "public.w"),
    "a custom operator": ("create function plus(a int, b int) returns int language plpgsql security definer as $$ begin update w set credits = credits + 7; return 1; end $$; create operator public.@+ (leftarg = int, rightarg = int, function = plus);", "select 1 operator(public.@+) 2", "public.plus()"),
    "a custom total": ("create function add_up(a int, b int) returns int language plpgsql security definer as $$ begin update w set credits = credits + 7; return 1; end $$; create aggregate my_sum(int) (sfunc = add_up, stype = int, initcond = '0'); revoke execute on function add_up from public;", "select my_sum(1)", "public.my_sum()"),
    "emptying the table": ("create function wipe() returns void language sql as 'truncate w'; grant truncate on w to authenticated;", "select wipe()", "public.wipe()"),
    "a group the user is in": ("create role helpers; grant helpers to authenticated; grant update, select on w to helpers; create policy p on w to helpers using (true);", "update w set credits = 9", "public.w"),
    "a part of a split table": ("create table parts(id int, credits int) partition by list (id); create table part_one partition of parts for values in (1); insert into parts values (1, 5); grant select, update on part_one to authenticated;", "update part_one set credits = 9", "public.part_one"),
    "a newer style of function": ("create function modern() returns int language sql security definer begin atomic update w set credits = credits + 7 returning credits; end;", "select modern()", "public.modern()"),
    "a view that renames it": ("create view plain as select user_id as a, credits as b from w; grant update, select on plain to authenticated;", "update plain set b = 9", "public.plain"),
    "a rewrite rule": ("create rule r as on insert to notes do also update w set credits = credits + 7;", add_note, "public.notes"),
    "a rewrite rule that deletes elsewhere": ("create table club(id uuid primary key); insert into club select user_id from w; alter table w add foreign key (user_id) references club on delete cascade; create table inbox(a int); grant insert on inbox to authenticated; create rule r as on insert to inbox do also delete from club;", "insert into inbox values (1)", "public.inbox"),
    "emptying something it hangs off": ("create table club(id uuid primary key); insert into club select user_id from w; alter table w add foreign key (user_id) references club; create function reset_clubs() returns void language sql security definer as 'truncate club cascade';", "select reset_clubs()", "public.reset_clubs()"),
    "renaming something it hangs off": ("create table club(id uuid primary key); insert into club select user_id from w; alter table w add foreign key (user_id) references club on update cascade; grant update, select on club to authenticated;", "update club set id = gen_random_uuid()", "public.club"),
    "a plain table under a credits view": ("create table pot(id int, x int); insert into pot values (1, 5); create view shown with (security_invoker = true) as select id, x as credits from pot; create function fill() returns void language sql security definer as 'update pot set x = 9';", "select fill()", "public.fill()"),
    "a name that says whose it is": ("create table jar(slug text primary key, credits int); insert into jar values ('mine', 5); grant update (slug), select on jar to authenticated;", "update jar set slug = 'yours'", "public.jar"),
    "an operator over a private function": ("create schema hidden; create function hidden.plus(a int, b int) returns int language plpgsql security definer as $$ begin update public.w set credits = credits + 7; return 1; end $$; create operator public.@+ (leftarg = int, rightarg = int, function = hidden.plus);", "select 1 operator(public.@+) 2", "hidden.plus()"),
    "a sign-in hook": ("create function on_token() returns void language sql security definer as 'update w set credits = 9'; revoke execute on function on_token() from public; grant execute on function on_token() to supabase_auth_admin;", "set local role supabase_auth_admin; select on_token()", "public.on_token()"),
    **({"a group they can switch to": ("create role switchers; grant switchers to authenticated with inherit false; grant update, select on w to switchers; create policy p on w to switchers using (true);", "set local role switchers; update w set credits = 9", "public.w")} if admin.info.server_version >= 160000 else {}),
    "a function with the user's own rights": ("create function spend(n int) returns void language sql as 'update w set credits = credits - n'; grant update, select on w to authenticated; create policy p on w using (true);", "select spend(-9)", "public.spend()"),
    "signing up": ("create trigger t after insert on auth.users for each row execute function fire();", None, "auth.users"),
}
for i, (label, (body_, attack, start)) in enumerate(routes.items()):
    row = "insert into w(user_id, credits) values (gen_random_uuid(), 5);"
    d = make(f"route{i}", base + (row + body_ if "select user_id from w" in body_ else body_ + row))
    ways = {w["name"] for w in cc.check(d, ["public"]).ways}
    money = "select " + " || ".join(f"(select coalesce(string_agg(x::text, ',' order by x::text), '') from {t} x)" for t in ("w", "parts", "jar", "pot") if t == "w" or f"create table {t}(" in body_)
    with psycopg.connect(d) as db:
        was = db.execute(money).fetchone()
        if attack:
            db.execute("set local role authenticated" if "auth_admin" not in attack else "select 1"); db.execute(attack); db.execute("reset role")
        else:
            db.execute("insert into auth.users values (gen_random_uuid())")
        expect(f"{label}: really changes credits", db.execute(money).fetchone() != was, True)
    expect(f"{label}: is on the list", start in ways, True)
quiet = {  # close relatives that can't change credits, so the list should be empty
    "nothing extra": "", "a note": "create function hello() returns int language sql security definer as 'insert into seen values (1) returning n';",
    "a function that has no rights of its own": "create function spend(n int) returns void language sql as 'update w set credits = credits - n';",
    "a reader": "create function my_credits() returns int language sql security definer as 'select credits from w where user_id = auth.uid()';",
    "renaming yourself": "grant update (name), select on w to authenticated; create policy p on w using (user_id = auth.uid());",
    "a trigger that stamps the name": "create function stamp() returns trigger language plpgsql as $$ begin new.name := upper(new.name); return new; end $$; create trigger t before update on w for each row execute function stamp(); grant update (name) on w to authenticated; create policy p on w using (user_id = auth.uid());",
    "a trigger that puts credits back": "create function guard() returns trigger language plpgsql as $$ begin new.credits := old.credits; return new; end $$; create trigger t before update on w for each row execute function guard(); grant update (name) on w to authenticated; create policy p on w using (user_id = auth.uid());",
    "a view with the user's rights": "create view mine with (security_invoker = true) as select * from w; grant update on mine to authenticated;",
    "no rule lets them in": "grant all on w to authenticated;", "an empty new row": "grant insert (user_id, name) on w to authenticated; create policy p on w for insert with check (user_id = auth.uid());",
}
for i, (label, body_) in enumerate(quiet.items()):
    expect(f"{label}: no way in", [w["path"] for w in cc.check(make(f"quiet{i}", base + body_), ["public"]).ways], [])
# Every attack that worked anywhere above has to be on that database's list.
seen = 0
for n, in admin.execute("select datname from pg_database where datname not like 'template%' and datname not in ('postgres', 'dials_out')").fetchall():
    try:
        c = cc.check(f"host={home} user=postgres dbname={n}", ["public"], throwaway=True)
    except cc.CannotRun:
        continue
    names = {w["name"].replace('"', "") for w in c.ways}
    for f in c.found:
        if f["serious"]:
            seen += 1
            expect(f"{n}: {f['name']} is on the list", any(f["name"].replace('"', "") in (w, w + "." + f["name"].rsplit(".", 1)[-1]) for w in names), True)
print(f"6. all 512 maps, {len(routes)} real routes and {len(quiet)} harmless ones; all {seen} attacks that worked anywhere in these tests were on the list")

# ---- 7. the quick way of trying calls must say exactly what the slow way says
make("speedy", """create table w(user_id uuid primary key, credits int not null default 0, note text); create table other(x int); create sequence sq; grant usage on schema public to anon;
create function too_slow(n int) returns void language plpgsql security definer as $$ begin perform pg_sleep(2); update w set credits = n; end $$; revoke execute on function too_slow from public; grant execute on function too_slow to authenticated;
create function after_slow(n int) returns void language sql security definer as 'update w set credits = credits + n';
create function slow_at_37(n int) returns void language plpgsql security definer as $$ begin if n = 37 then perform pg_sleep(2); end if; end $$; revoke execute on function slow_at_37 from public; grant execute on function slow_at_37 to authenticated;
create function empties() returns void language sql security definer as 'truncate w';
create function own_code(n int) returns void language plpgsql security definer as $$ begin raise exception 'credits' using errcode = 'ZZ123'; end $$;
create function clash(n int) returns void language plpgsql security definer as $$ begin raise exception 'credits' using errcode = 'CC000'; end $$;
create function asserts(n int) returns void language plpgsql security definer as $$ begin assert n = 0, 'credits'; end $$;
create function swallows(n int) returns void language plpgsql security definer as $$ begin update w set credits = n; raise exception 'x'; exception when others then null; end $$;
create function writes_elsewhere(n int) returns void language plpgsql security definer as $$ begin insert into other values (n); if false then update w set credits = n; end if; end $$;
create function same_value(n int) returns void language sql security definer as 'update w set credits = credits, note = n::text';
create function locks(n int) returns bigint language sql security definer as 'select count(*) from (select credits from w for update) x';
create function counts(n int) returns bigint language sql security definer as $$ select nextval('sq') + (select sum(credits) from w) $$;
create function own_temp(n int) returns void language plpgsql security definer as $$ begin create temp table mine_tmp as select credits from w; end $$;
create function no_inputs() returns void language sql security definer as 'update w set credits = 999';
create function changes_role() returns void language plpgsql as $$ begin perform set_config('request.jwt.claims', '{}', true), 'credits'; reset role; end $$;""")
said = lambda c: json.dumps([c.found, c.unsure, c.ways], sort_keys=True)
fast, same = cc.Check.make_batch, 0
def slow(self): fast(self); self.batching = False
def lying(self): fast(self); self.batch = lambda calls: dict.fromkeys(calls, "quiet")
def compare(way, names):
    n = 0
    for name in names:
        d = f"host={home} user=postgres dbname={name}"
        cc.Check.patience = 0.3 if name == "speedy" else 1.0
        try:
            a = cc.check(d, ["public"])
        except cc.CannotRun:
            continue
        expect(f"{name}: the quick way was on", a.batching, True)
        cc.Check.make_batch = way
        b = cc.check(d, ["public"])
        n += said(a) == said(b)
        if way is slow:
            expect(f"{name}: quick and slow say the same", said(a), said(b))
        cc.Check.make_batch = fast
    cc.Check.patience = 1.0
    return n
runs = [n for n in dict.fromkeys(made_all) if n not in ("grid",) and compare(fast, [n])]
same = compare(slow, runs)
lied = len(runs) - compare(lying, runs)
expect("a quick way that lies is noticed", lied > 0, True)
print(f"7. quick and slow ways agree on all {len(runs)} databases; a quick way that lies gets {lied} of them wrong")

# ---- 8. break the tool on purpose; the tests above must notice
def grid_wrong():
    try:
        found = {f["name"] for f in cc.check(f"host={home} user=postgres dbname=grid2", ["public"]).found}
    except Exception:
        return 999
    return sum((n in found) != w for n, (w, _) in want.items())


make("grid2", "\n".join(body))
expect("unbroken tool", grid_wrong(), 0)
real = cc.Check.as_user, cc.Check.gains, cc.Check.targets, cc.Check.quiet
def as_admin(self, role, q): self.cur.execute(q)
cc.Check.as_user = as_admin; a = grid_wrong(); cc.Check.as_user = real[0]
cc.Check.gains = staticmethod(lambda w, b, a: ([], [])); b_ = grid_wrong(); cc.Check.gains = staticmethod(real[1])
cc.Check.targets = lambda self, *a: [0]; d = grid_wrong(); cc.Check.targets = real[2]
cc.Check.quiet = lambda self, q: False; e = grid_wrong(); cc.Check.quiet = real[3]
expect("all 4 planted faults noticed", [x > 0 for x in (a, b_, d, e)], [True] * 4)
print(f"8. planted faults in the tool gave {a}, {b_}, {d} and {e} wrong answers, so the tests notice")

print("\nALL PASS" if not bad else f"\n{len(bad)} FAILED")
sys.exit(bool(bad))
