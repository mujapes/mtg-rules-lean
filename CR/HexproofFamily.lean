/-!
# GAP 141 (702.11e): "hexproof from X" is a variant of hexproof: anything that asks "has hexproof"
(lose hexproof, ignore hexproof, search for it) matches every variant. Keywords carry family + param.
# GAP 142 (702.11b): "can't be the target of spells or abilities your opponents control" — "your"
is the PERMANENT's controller, read at targeting time, not the keyword's source or granter.
-/
namespace CR.HexproofFamily

inductive Kw | hexproof (fromQ : Option String) | shroud | other (name : String)
  deriving DecidableEq

def family : Kw → String
  | .hexproof _ => "hexproof" | .shroud => "shroud" | .other n => n

/-- family query: "has hexproof" -/
def hasFamily (ks : List Kw) (f : String) : Bool := ks.any (fun k => family k == f)

/-- "loses hexproof" removes every variant -/
def loseFamily (ks : List Kw) (f : String) : List Kw := ks.filter (fun k => family k != f)

theorem variant_is_hexproof (q : String) (ks : List Kw) : hasFamily (.hexproof (some q) :: ks) "hexproof" = true := by
  simp [hasFamily, family]

theorem lose_removes_all (ks : List Kw) (f : String) : hasFamily (loseFamily ks f) f = false := by
  simp [hasFamily, loseFamily, List.any_eq_false]

/-- can source (controlled by `who`, with qualities `sq`) target a permanent controlled by `owner`? -/
def targetable (ks : List Kw) (owner who : Nat) (sq : List String) : Bool :=
  ks.all fun
    | .shroud => false
    | .hexproof none => who == owner
    | .hexproof (some q) => who == owner || !sq.contains q
    | .other _ => true

/-- 702.11b general: the controller of the permanent can always target it through hexproof -/
theorem own_controller_ok (ks : List Kw) (p : Nat) (sq) (h : .shroud ∉ ks) : targetable ks p p sq = true := by
  simp only [targetable, List.all_eq_true]
  intro k hk; cases k with
  | hexproof q => cases q <;> simp
  | shroud => exact absurd hk h
  | other _ => rfl

/-- control change flips it: same keyword, new controller -/
example : targetable [.hexproof none] 1 2 [] = false ∧ targetable [.hexproof none] 2 2 [] = true := ⟨rfl, rfl⟩

end CR.HexproofFamily
