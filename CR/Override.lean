/-!
# GAP 3: 101.1 "the card takes precedence ... only the rule that applies to that situation"
Our reading: a "situation" = one named rule hook (a decision point the engine asks: can X attack?,
max hand size?, land drops this turn?, ...). An override replaces ONE hook's answer; every other
hook still uses the base rules. 101.2: "can't" overrides "can" at the same hook.
-/
namespace CR.Ovr

/-- rules = a function from hook to answer; overrides = (hook, new answer) list, latest wins -/
def ask {H A} [DecidableEq H] (base : H → A) (ovr : List (H × A)) (h : H) : A :=
  match ovr.find? (·.1 = h) with
  | some (_, a) => a
  | none => base h

/-- the narrow scope: an override on hook h changes nothing at any other hook -/
theorem other_hooks {H A} [DecidableEq H] (base : H → A) (ovr : List (H × A)) (h : H) (a : A) (k : H) (hk : k ≠ h) :
    ask base ((h, a) :: ovr) k = ask base ovr k := by
  simp [ask, Ne.symm hk]

theorem overrides_here {H A} [DecidableEq H] (base : H → A) (ovr : List (H × A)) (h : H) (a : A) :
    ask base ((h, a) :: ovr) h = a := by simp [ask]

/-- 101.2 for permission hooks (Bool = "may"): any "can't" at a hook beats every "can" -/
def may {H} [DecidableEq H] (base : H → Bool) (cans cants : List H) (h : H) : Bool :=
  !(cants.contains h) && (base h || cans.contains h)

theorem cant_wins {H} [DecidableEq H] (base : H → Bool) (cans cants : List H) (h : H) (hc : h ∈ cants) :
    may base cans cants h = false := by simp [may, hc]
end CR.Ovr
