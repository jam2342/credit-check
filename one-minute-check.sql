-- Can your customers give themselves credits or a paid plan?
-- Paste into the Supabase SQL editor and run. It only reads settings and changes nothing.
-- Each row is worth a look: a way a signed-in user, or anyone with your public key, may be able to change credits or a plan.
-- Some rows can be harmless. No rows is a good sign, but it can miss some functions, and it doesn't cover double charges or refunds.
with who(r) as (values ('anon'), ('authenticated')),
words(money, plan, never) as (values (
  'credit|balance|coins?(_|$)|wallet|quota|allowance|(tokens|minutes|points|generations)_?(left|remaining|balance)|^points$',
  '(plan|tier|(plan|subscription)_?(tier|status|name|type|plan)|is_(pro|premium|paid|admin|subscribed))',
  '^\(*(false|(\( *select )?auth\.role\(\)( as role\))? = ''service_role''(::text)?)\)*$')),
f as (
  select n.nspname, p.proname, p.oid,
         p.prosrc ~* 'auth\.(uid|role|jwt)|request\.jwt' as knows_caller, sets_plan
  from words, pg_proc p join pg_namespace n on n.oid = p.pronamespace,
    lateral (select p.prosrc ~* ('\mset\M[^;]*\m' || plan || '\M"?\s*=') as sets_plan) s
  where p.prosecdef and p.prokind = 'f' and p.prorettype <> 'trigger'::regtype
    and n.nspname not in ('pg_catalog','information_schema','auth','storage','extensions','graphql','vault','realtime')
    and (sets_plan or (p.proname || ' ' || p.prosrc) ~* 'credit|balance|wallet|token|quota|allowance')
    and p.prosrc ~* '\m(insert|update|delete)\M'
    and (p.prosrc !~* 'auth\.(uid|role|jwt)|request\.jwt'
         or sets_plan or oidvectortypes(p.proargtypes) ~ 'integer|bigint|smallint|numeric|real|double')
),
a(priv, cmd, verb) as (values ('update', 'w', 'edit'), ('insert', 'a', 'add'), ('delete', 'd', 'delete rows with')),
c as (
  select n.nspname, t.relname, t.oid, a.attname, i.input, i.input <> a.attnum as made, t.relkind = 'v' as is_view,
         t.relrowsecurity or (t.relkind = 'v' and coalesce(t.reloptions::text, '') ~* 'security_invoker=(true|on|1)') as relrowsecurity
  from words, pg_class t join pg_namespace n on n.oid = t.relnamespace
  join pg_attribute a on a.attrelid = t.oid and a.attnum > 0 and not a.attisdropped,
    lateral (select a.attnum::int as input where a.attgenerated = ''  -- a value the database works out is only as safe as the columns it's made from
             union select p.refobjsubid from pg_attrdef d join pg_depend p on p.classid = 'pg_attrdef'::regclass and p.objid = d.oid
             where a.attgenerated <> '' and d.adrelid = t.oid and d.adnum = a.attnum and p.refobjid = t.oid and p.refobjsubid not in (0, a.attnum)) i,
    pg_type y
  where y.oid = a.atttypid and t.relkind in ('r','p','v')
    and n.nspname not in ('pg_catalog','information_schema','auth','storage','extensions','graphql','vault','realtime')
    and (y.typname in ('int2','int4','int8','numeric','float4','float8')
           and (a.attname ~* money or (t.relname ~* 'credit|wallet|ledger|balance' and a.attname ~* '^(amount|delta|change|value|remaining|total)$'))
         or (y.typname in ('text','varchar','bool') or y.typtype = 'e') and a.attname ~* ('^' || plan || '$'))
)
select 'function' as what, format('%I.%I(%s)', nspname, proname, pg_get_function_identity_arguments(oid)) as name,
       string_agg(r, ', ' order by r) as who_can_use_it, case when knows_caller and sets_plan then 'looks up who is calling, but can change a plan: make sure they can''t choose it for free'
            when knows_caller then 'looks up who is calling, but takes a number: make sure they can''t choose the amount'
            else 'runs with full rights and never checks who is calling' end as why
from f, who
where has_function_privilege(r, oid, 'execute') and has_schema_privilege(r, nspname, 'usage')
group by nspname, proname, oid, knows_caller, sets_plan
union all
select 'column', format('%I.%I.%I', nspname, relname, attname), string_agg(distinct r, ', ' order by r),
       'users can ' || string_agg(distinct verb, ' and ' order by verb) || case when made then ' a column this value is worked out from: ' else ' this value: ' end
       || case when is_view then 'the view skips row security' when relrowsecurity then 'a row security rule allows it' else 'row security is off' end
from words, c, who, a
where (case when priv = 'delete' then has_table_privilege(r, oid, 'delete') else has_column_privilege(r, oid, input::smallint, priv) end) and has_schema_privilege(r, nspname, 'usage')
  and (priv <> 'delete' or attname ~* '^(amount|delta|change|value)$|used|spent|cost|consumed' or relname ~* 'ledger|transaction|entr(y|ies)|history|movement|_log$' and attname !~* 'balance')
  and (not is_view or not relrowsecurity and pg_relation_is_updatable(oid, false) & (case priv when 'update' then 4 when 'insert' then 8 else 16 end) <> 0)
  and (not relrowsecurity or exists (
        select 1 from pg_policy q,
          lateral (select pg_get_expr(q.polqual, q.polrelid) as u, coalesce(pg_get_expr(q.polwithcheck, q.polrelid), pg_get_expr(q.polqual, q.polrelid)) as k) e,
          lateral (select concat_ws(' AND ', case when a.cmd <> 'a' then u end, case when a.cmd <> 'd' then k end) as rule) f
        where q.polrelid = c.oid and q.polcmd in (a.cmd, '*') and q.polpermissive
          and (0 = any (q.polroles) or exists (select 1 from unnest(q.polroles) x where x <> 0 and pg_has_role(r, x, 'member')))
          -- skip a rule only when all of it says "never" or "service role only"
          and (a.cmd = 'a' or u !~* never) and (a.cmd = 'd' or k !~* never)
          and not (r = 'anon' and rule ~* 'auth\.uid' and rule !~ '\mOR\M|\mNOT\M|\mCASE\M|COALESCE|IS NULL|IS DISTINCT')))
group by nspname, relname, attname, relrowsecurity, is_view, made
order by 1 desc, 2;
