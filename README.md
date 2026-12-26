# Credit Check

[![test](https://github.com/jam2342/credit-check/actions/workflows/test.yml/badge.svg)](https://github.com/jam2342/credit-check/actions/workflows/test.yml)

Can a user of your Supabase app give themselves free credits or a paid plan? This tries it for real on a local copy and fails your build if it works.

## Add it to your project
For a quick look, paste [`one-minute-check.sql`](one-minute-check.sql) into the Supabase SQL editor. It only reads settings. A row means there's something to review. It can list harmless rows and miss some functions.

For the full check, copy [`workflow.example.yml`](workflow.example.yml) to `.github/workflows/credit-check.yml`. It then runs on every pull request. It works on GitHub's free runners and needs no keys. Use a throwaway local database with test data only.

On your own computer, run `supabase db start` in your project (or `supabase start`, if you want the rest of Supabase too), then get this repo somewhere else and point it at your project:

    git clone https://github.com/jam2342/credit-check
    cd credit-check
    python3 -m venv v
    v/bin/pip install --require-hashes -r requirements.txt
    v/bin/python credit_check.py --folder ~/path/to/your-project

It needs Python 3.11 or newer. It reads the database port and schemas from your `supabase/config.toml` or `config.jsonc`. If your seed file adds test users, add `--throwaway`. Other build services work the same way, because it only needs a local Supabase. `--json FILE` saves the results for other tools. Exit code 0 means nothing was confirmed, 1 means a hole was confirmed, 2 means it couldn't run.

`credit-check.toml` is optional. Use it to name columns the tool wouldn't recognise, or to accept something on purpose, with a reason.

## Want me to check your billing code?

The free checks above don't cover billing retries. I test what happens when a payment arrives twice, a job gets charged twice or a refund runs twice. You get the steps to reproduce each problem, a fix and a retest.

It's **$399 total**, with **$100 to start**. If I find nothing, I refund the $100.

DM me on the platform where you saw my post and tell me how your app handles credits. I only need the relevant database code once we agree on scope. Never send keys, customer data or access to your live database. GitHub issues are public, so keep code and results out of them.

## What it does
1. Makes two pretend users in a local copy of your database.
2. Logs in the same way Supabase's web API does, as a signed-in user and then a signed-out one, and tries to change, create or delete anything that holds credits or a plan. It also calls the functions they can reach.
3. Works out every way a user's request could reach those values, whether or not an attack worked. More on that below.
4. For each hole, writes a fix, applies it, and tries the same attack again.
5. Undoes everything.

"Confirmed" means the attack really worked on something that looks like a balance or a plan. Changes to other numbers, such as a job's price, are listed separately and don't fail your build. Anything it couldn't settle is listed so you can look by hand.

## Every way in
Testing can't promise there are no holes. `tests_can_miss` proves it: whatever amounts you try, some function gives nothing for all of them and still pays out for another. No checker can be right about every app either.

So the tool also makes a list that leans the other way. It maps what can set off what in your database: functions, triggers, row rules, views, cascades. If it isn't sure whether something could change your credits, it puts it on the list. `ways_in_is_complete` and `no_way_in_no_change` prove what that gives you:

**If the map has every link, and a request doesn't start somewhere on the list, no number of those requests in any order can change your credits.**

An empty list says "No way in". Otherwise, check each place on it. Many will turn out fine, such as the step that sets up a new user. Approve those in `credit-check.toml`, then run with `--strict` (or `strict: true` in the action), and your build fails whenever a new way in appears.

This relies on a few things being true:
- Postgres, its extensions and Supabase's own code work as documented.
- Your secret key stays secret.
- The map has every link. The proof can't check that. The tests use 34 routes that really change credits, and taking any one of the map's 30 rules out makes a test fail.
- It protects the columns it lists as "Protecting". Add any it missed to `credit-check.toml`.

It doesn't cover your own server code, scheduled jobs, or a payment system that adds credits when it shouldn't.

## How long it takes
On GitHub, a whole run usually takes 40 to 65 seconds. Nearly all of that is downloading and starting Supabase's database. The check itself takes under a second on most projects. The biggest we've tried has about 800 tables and 570 functions that users can call, and takes about 15.

It gets there by trying up to 200 calls in one message, and only measuring the ones that changed something. `skipping_is_safe` proves that can't change the result, as long as "nothing changed" is never wrong. The tests check that by running everything both ways.

A function call gets one second. If one runs out of time, it's listed so you can look by hand.

## Keeping you safe
- **Only point it at a throwaway copy, such as the one `supabase start` makes.** It creates users, runs your functions and tries to change and delete rows.
- It refuses any address that isn't on the same machine, any server that reports a public address, and any database with more than 50 users. If there are any users at all, you have to say they're test users. It can't spot every tunnel to a database somewhere else, so don't use it through one.
- Your code and data stay with you. The tool sends nothing to anyone.
- Everything happens in one transaction that is always undone. Postgres doesn't rewind ID counters, so the next new row may skip some numbers.
- Before it starts, it switches off functions that contact the outside world, so they fail however they're called. That's undone too. It knows Postgres's usual extensions for this and reads your code for the rest, so something unusual could get past it. Requests queued with `pg_net` are undone before they're sent.
- Error messages from your database can hold private data, so it only shows the type of error.
- The action only needs permission to read your code. Everything it installs is pinned to an exact version and fingerprint.

## The maths
`tests/Proofs.lean` proves these about a simple model of Postgres's permission rules. In the model they hold for every case. They don't prove the code is right, so the tests compare the two on a real Postgres.

| Proof | What it means | Where the tool uses it |
|---|---|---|
| `fix_works` | Once users lose permission on the column, the attack fails in all 96 combinations of settings | The idea behind each column fix. The tool still applies each fix and attacks again |
| `fix_keeps_rules` | Taking away that permission doesn't change your row rules or triggers | Same |
| `no_misses` | In the model, the read-only check never stays quiet about a working attack | `one-minute-check.sql`, and settling cases the full tool would otherwise call unsure |
| `false_alarm_reason` | In the model, when that check is wrong, a blocking rule or a trigger is why. On a real app it can also misjudge what a column means | Why the full tool tries the attack |
| `all_complete` | The list of 96 leaves nothing out | The tests |
| `ends_are_enough` | If a function's effect is `a × n + b`, trying 1000 and -1000 covers everything between them | How functions are tested |
| `limit_is_enough` | If a rule allows amounts from `a` to `b`, trying `b` settles whether any of them helps | Why it tries the numbers written in your rules |
| `tests_can_miss`, `no_perfect_checker` | Testing alone can't prove an app is safe, and no checker is right about every app | Why there's a list of ways in |
| `ways_in_is_complete`, `no_way_in_no_change` | If the map has every link, requests that start off the list can't change the values | The list of ways in |
| `skipping_is_safe` | Leaving out calls that changed nothing gives the same list of calls that changed something | Why it can be quick |
| `must_look_everywhere`, `time_floor`, `speed_limit` | A checker that skips a place is wrong about some app, so there's a limit to how fast an honest one can be | Why it still tries every function users can call |
| `endless_bonus` | A bonus that pays every time reaches any amount | Why it calls a bonus twice. One that stops after two or more would be flagged too |
| `deleting_a_charge_pays` | Deleting a charge raises a balance that is added up from entries | Why it tries deleting |

`tests/test_all.py` then compares the proved answers with a real Postgres: 240 setups, 35 of them with a working attack, and all must match. It also runs 37 awkward cases, 18 setups based on an outside review, 75 pairs of limits, 34 routes that really change credits, runs every one of those databases the quick way and the slow way, and breaks the tool on purpose in 5 ways to make sure the tests notice. Another test starts real Supabase, attacks an app over the web API, applies the printed fixes and attacks again.

## What it can't do
- The proofs cover our model of Postgres's rules. They don't prove your app is safe.
- It recognises credits and plans by column name, so an unusual name has to go in `credit-check.toml`. It also guesses from names which numbers matter.
- It tries a set of inputs for each function and column, not every possible one.
- A fix can stop a page that writes those columns or calls those functions itself, so try your app after applying one.
- It doesn't look at your website or server code, or at how you handle payments.
- It doesn't test double charges or double refunds. That's the paid test.

## How it did on real projects
On December 22, 2026 we ran it on local copies of 23 public Supabase projects that keep credits or plans. In 11 of them a user could raise their own credits or plan. The quick query listed a real hole in all 11, and also listed something in 8 of the 12 where the attacks failed. We don't name the projects.

## Run the tests
You need [Lean 4](https://lean-lang.org), [uv](https://docs.astral.sh/uv/) and Postgres 15 or newer, with `initdb` and `pg_ctl` on your path.

    lean tests/Proofs.lean
    uv run --with "psycopg[binary]" python tests/test_all.py
