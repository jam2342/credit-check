/-! The maths behind the tool. `lean Proofs.lean` checks every proof.
`lean --run Proofs.lean` prints the proved answer for each case; test_all.py compares those with a real database. -/

/-! ## 1. When can a user change a value? Postgres's rules as logic. -/

inductive Grant | none | otherCols | thisCol | wholeTable deriving Repr, DecidableEq
inductive Policy | none | own | never deriving Repr, DecidableEq

structure Cfg where
  rls : Bool             -- row security is on
  grant : Grant          -- what users were given
  policy : Policy        -- the rule that lets rows through
  blocker : Bool         -- an extra rule that always says no
  trigger : Bool         -- a trigger that refuses the change
  deriving Repr, DecidableEq

def granted : Grant → Bool | .thisCol | .wholeTable => true | _ => false

/-- The attack works. -/
def works (c : Cfg) : Bool :=
  granted c.grant && (!c.rls || (c.policy == .own && !c.blocker)) && !c.trigger

/-- What the read-only SQL check reports. It can't see blockers or triggers. -/
def listed (c : Cfg) : Bool := granted c.grant && (!c.rls || c.policy == .own)

/-- Our suggested fix: users keep only the other columns. -/
def fix (c : Cfg) : Cfg := { c with grant := .otherCols }

/-- After the fix, the attack fails in every possible setup. -/
theorem fix_works (c : Cfg) : works (fix c) = false := by simp [works, fix, granted]

/-- The fix only touches permissions: row rules and triggers stay as they were. -/
theorem fix_keeps_rules (c : Cfg) :
    (fix c).rls = c.rls ∧ (fix c).policy = c.policy ∧ (fix c).blocker = c.blocker ∧ (fix c).trigger = c.trigger := by
  simp [fix]

/-- The read-only check never stays quiet about an attack that works. -/
theorem no_misses (c : Cfg) : works c = true → listed c = true := by
  obtain ⟨r, g, p, b, t⟩ := c
  cases r <;> cases g <;> cases p <;> cases b <;> cases t <;> decide

/-- When the read-only check is wrong, a blocker or a trigger is the reason. -/
theorem false_alarm_reason (c : Cfg) :
    listed c = true → works c = false → c.blocker = true ∨ c.trigger = true := by
  obtain ⟨r, g, p, b, t⟩ := c
  cases r <;> cases g <;> cases p <;> cases b <;> cases t <;> decide

def all : List Cfg :=
  [false, true].flatMap fun r => [Grant.none, .otherCols, .thisCol, .wholeTable].flatMap fun g =>
  [Policy.none, .own, .never].flatMap fun p => [false, true].flatMap fun b => [false, true].map fun t => ⟨r, g, p, b, t⟩

/-- The test list has every setup in it, so testing the list tests them all. -/
theorem all_complete (c : Cfg) : c ∈ all := by
  obtain ⟨r, g, p, b, t⟩ := c
  cases r <;> cases g <;> cases p <;> cases b <;> cases t <;> decide

theorem all_length : all.length = 96 := by decide

/-! ## 2. Why trying 1000 and -1000 is enough for a function whose effect is `a * n + b`. -/

/-- If neither end gains anything, no amount in between does. -/
theorem ends_are_enough (a b n : Int) (hi : a * 1000 + b ≤ 0) (lo : a * (-1000) + b ≤ 0)
    (h1 : -1000 ≤ n) (h2 : n ≤ 1000) : a * n + b ≤ 0 := by
  rcases Int.le_total 0 a with h | h
  · have := Int.mul_le_mul_of_nonneg_left h2 h; omega
  · have := Int.mul_le_mul_of_nonpos_left h h1; omega

/-- When a rule only allows amounts from `a` to `b`, trying `b` settles it: if any allowed amount beats `d`, then `b` does. -/
theorem limit_is_enough (a b d : Int) : (∃ v, a ≤ v ∧ v ≤ b ∧ d < v) ↔ (a ≤ b ∧ d < b) := by
  constructor
  · rintro ⟨v, h1, h2, h3⟩; omega
  · intro h; exact ⟨b, h.1, Int.le_refl b, h.2⟩

/-! ## 3. Why a free bonus that works twice is a hole. -/

/-- A bonus of `b` on every call reaches any amount you like. -/
theorem endless_bonus (b target : Nat) (h : 0 < b) : ∃ calls, target ≤ calls * b :=
  ⟨target, Nat.le_mul_of_pos_right target h⟩

/-! ## 4. Why deleting your own charge is a hole when the balance is the sum of the ledger. -/

def balance (ledger : List Int) : Int := ledger.foldr (· + ·) 0

theorem balance_cut (before after : List Int) (x : Int) :
    balance (before ++ after) = balance (before ++ x :: after) - x := by
  induction before with
  | nil => simp only [balance, List.nil_append, List.foldr_cons]; omega
  | cons y ys ih => simp only [balance, List.cons_append, List.foldr_cons] at *; omega

/-- Remove any charge and the balance goes up. -/
theorem deleting_a_charge_pays (before after : List Int) (charge : Int) (h : charge < 0) :
    balance (before ++ charge :: after) < balance (before ++ after) := by
  rw [balance_cut before after charge]; omega

/-! ## 5. Why no amount of testing can promise there are no holes. -/

theorem mem_le_sum (l : List Int) (x : Int) (h : x ∈ l) : x.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Whatever amounts you try, some function gives nothing for all of them and still pays out for another. -/
theorem tests_can_miss (tried : List Int) : ∃ gain : Int → Int, (∀ n ∈ tried, gain n = 0) ∧ ∃ n, 0 < gain n := by
  have ⟨m, fresh⟩ : ∃ m : Int, m ∉ tried :=
    ⟨((tried.map Int.natAbs).sum + 1 : Nat), fun h => by have := mem_le_sum _ _ h; omega⟩
  exact ⟨fun n => if n ∈ tried then 0 else 1, fun n h => by simp [h], m, by simp [fresh]⟩

/-- No checker is right about every app, if one app can run the checker on itself and do the opposite. Real languages allow that. -/
theorem no_perfect_checker {App : Type} (hole : App → Prop) (check : App → Bool)
    (contrary : ∃ app, hole app ↔ check app = false) : ¬ ∀ app, check app = true ↔ hole app := by
  intro perfect; obtain ⟨app, h⟩ := contrary
  have := perfect app
  cases hc : check app <;> simp_all

/-! ## 6. What can be promised: a complete list of the ways in. -/

/-- `a` can set off `c`, through any number of steps. -/
inductive Leads {Node : Type} (link : Node → Node → Prop) : Node → Node → Prop
  | here (a) : Leads link a a
  | step {a b c} : link a b → Leads link b c → Leads link a c

/-- If a list holds the target, and everything that links to something on the list, then everything that can reach the target is on it. -/
theorem ways_in_is_complete {Node : Type} (link : Node → Node → Prop) (onList : Node → Prop) (target : Node)
    (has : onList target) (closed : ∀ a b, link a b → onList b → onList a) {a : Node} (h : Leads link a target) : onList a := by
  induction h with
  | here => exact has
  | step l _ ih => exact closed _ _ l (ih has)

/-- If no request starts on the list, then no number of requests, in any order, changes the value. -/
theorem no_way_in_no_change {Node Db Request : Type} (link : Node → Node → Prop) (onList : Node → Prop) (target : Node)
    (has : onList target) (closed : ∀ a b, link a b → onList b → onList a)
    (start : Request → Node) (run : Db → Request → Db) (value : Db → Int)
    (honest : ∀ db r, value (run db r) ≠ value db → Leads link (start r) target)
    (requests : List Request) (safe : ∀ r ∈ requests, ¬ onList (start r)) (db : Db) :
    value (requests.foldl run db) = value db := by
  induction requests generalizing db with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ih (fun x hx => safe x (List.mem_cons_of_mem _ hx))]
    apply Classical.byContradiction
    intro changed
    exact safe r List.mem_cons_self (ways_in_is_complete link onList target has closed (honest db r changed))

/-! ## 7. What makes the tool fast, and why it can't get much faster. -/

/-- The tool first runs every call quickly, and only measures the ones that changed a total. If "nothing changed" is never said wrongly,
leaving those calls out gives exactly the same list of calls that changed something. -/
theorem skipping_is_safe {Db Call Total : Type} [DecidableEq Total] (run : Db → Call → Db) (total : Db → Total) (db : Db)
    (nothing : Call → Bool) (honest : ∀ c, nothing c = true → total (run db c) = total db) (calls : List Call) :
    (calls.filter fun c => !nothing c).filter (fun c => total (run db c) ≠ total db) = calls.filter (fun c => total (run db c) ≠ total db) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  cases h : nothing c
  · simp
  · simp [honest c h]

/-- A checker has to look at every place a hole could be. Say `looked` is where it looks when everything is fine.
If it leaves out even one place, and goes by what it saw, it's wrong about some app. -/
theorem must_look_everywhere {Place : Type} [DecidableEq Place] (check : (Place → Bool) → Bool) (looked : List Place)
    (goesBy : ∀ hole : Place → Bool, (∀ q ∈ looked, hole q = false) → check hole = check fun _ => false)
    (missed : Place) (h : missed ∉ looked) : ¬ ∀ hole, check hole = true ↔ ∃ q, hole q = true := by
  intro right
  have fine : check (fun _ => false) = false := by
    cases hc : check (fun _ => false)
    · rfl
    · have ⟨_, hq⟩ := (right _).mp hc; cases hq
  have same := goesBy (fun q => decide (q = missed)) (fun q hq => by
    simp only [decide_eq_false_iff_not]; intro e; exact h (e ▸ hq))
  have found := (right fun q => decide (q = missed)).mpr ⟨missed, by simp⟩
  rw [same, fine] at found; cases found

/-- So if every look takes at least `each`, the whole check takes at least that long for every place. -/
theorem time_floor (looks : List Nat) (each : Nat) (h : ∀ t ∈ looks, each ≤ t) : looks.length * each ≤ looks.sum := by
  induction looks with
  | nil => simp
  | cons t ts ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h t List.mem_cons_self
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]; omega

/-- If `fixed` is time the tool has no say in, then being `k` times faster is impossible once the old total is under `k * fixed`,
whatever the tool does with its own share. -/
theorem speed_limit (old fixed k : Nat) (h : old < k * fixed) (ours : Nat) : ¬ k * (fixed + ours) ≤ old := by
  rw [Nat.mul_add]; omega

/-! Three measurements from December 23, 2026, in milliseconds. A different machine would give different numbers. -/

/-- A whole check on GitHub used to take 71,700. Downloading Supabase's database takes 29,532 of any run, so 3 times faster can't be done. -/
theorem not_3x_on_github (ours : Nat) : ¬ 3 * (29532 + ours) ≤ 71700 := speed_limit _ _ _ (by decide) ours

/-- The biggest of 40 real apps used to take 118,833. Calling each of its functions just once takes 1,690, and `must_look_everywhere` says none can be left out. -/
theorem not_100x_on_the_biggest_app (ours : Nat) : ¬ 100 * (1690 + ours) ≤ 118833 := speed_limit _ _ _ (by decide) ours

/-! ## 8. The list from section 6, worked out for all 512 maps of three things, to compare with the tool. Thing 0 is the target. -/

abbrev Map3 := Fin 512
def linked (m : Map3) (a b : Fin 3) : Bool := m.val.testBit (a.val * 3 + b.val)
def grow (m : Map3) (s : Fin 3 → Bool) (a : Fin 3) : Bool := s a || (linked m a 0 && s 0) || (linked m a 1 && s 1) || (linked m a 2 && s 2)
def onList (m : Map3) : Fin 3 → Bool := grow m (grow m (fun a => a == 0))

set_option maxRecDepth 100000 in
/-- Each worked-out list really is closed, so `ways_in_is_complete` applies to it. -/
theorem onList_closed : ∀ (m : Map3) (a b : Fin 3), linked m a b = true → onList m b = true → onList m a = true := by decide

def bit (b : Bool) : Nat := if b then 1 else 0

def main (args : List String) : IO Unit :=
  if args = ["maps"] then for m in List.finRange 512 do IO.println s!"{bit (onList m 0)} {bit (onList m 1)} {bit (onList m 2)}"
  else for c in all do IO.println s!"{bit (works c)} {bit (listed c)}"
