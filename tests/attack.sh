# A real user signs up and attacks over the web API.
curl -s -X POST "$API_URL/auth/v1/signup" -H "apikey: $ANON_KEY" -H 'Content-Type: application/json' -d "{\"email\":\"u$RANDOM@example.com\",\"password\":\"test-password-1\"}" > who
U=$(jq -r '.user.id' who); J=$(jq -r .access_token who)
R(){ curl -s -o /dev/null -w "$1 HTTP %{http_code}\n" -X "$2" "$API_URL/rest/v1/$3" -H "apikey: $ANON_KEY" -H "Authorization: Bearer $J" -H 'Content-Type: application/json' -H 'Prefer: return=minimal' -d "$4"; }
R "set credits:" PATCH "profiles?id=eq.$U" '{"credits":1000000}'
R "set plan:" PATCH "profiles?id=eq.$U" '{"plan":"pro"}'
R "call add_credits:" POST rpc/add_credits "{\"p_user_id\":\"$U\",\"p_amount\":5}"
R "change name:" PATCH "profiles?id=eq.$U" '{"name":"b"}'
psql "$DB_URL" -Atc "select 'RESULT credits='||credits||' plan='||plan||' name='||name from public.profiles where id='$U'"
