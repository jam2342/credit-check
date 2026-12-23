-- A typical app, with no permission commands at all: whatever Supabase gives by default.
create table public.profiles (id uuid primary key references auth.users, name text, credits int not null default 0);
alter table public.profiles enable row level security;
create policy "read own" on public.profiles for select using ((select auth.uid()) = id);
create policy "add own" on public.profiles for insert with check ((select auth.uid()) = id);
create policy "edit own" on public.profiles for update using ((select auth.uid()) = id);
alter table public.profiles add column plan text not null default 'free' check (plan in ('free', 'pro'));
create function public.add_credits(p_user_id uuid, p_amount int) returns void language sql security definer set search_path = '' as
  'update public.profiles set credits = credits + p_amount where id = p_user_id';
create function public.new_user() returns trigger language plpgsql security definer set search_path = '' as
  $$ begin insert into public.profiles(id, name) values (new.id, 'new'); return new; end $$;
create trigger on_signup after insert on auth.users for each row execute function public.new_user();
