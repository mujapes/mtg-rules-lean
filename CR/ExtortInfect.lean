import CR.Replace
/-!
# GAP 208 (702.101a): extort gains the life ACTUALLY lost: sum over opponents of the event that
CR.replace lets happen (prevented -> 0).
# GAP 201 (702.90b-c): infect damage = a replacement-free result kind: player -> poison, creature ->
minus counters; no life loss event exists, so "lose life" triggers see nothing.
-/
namespace CR.ExtortInfect

inductive Ev | loseLife (p n : Nat) | gainLife (p n : Nat) deriving DecidableEq

def lost : Option Ev → Nat | some (.loseLife _ n) => n | _ => 0

def extortGain (pick : List (Rep Ev) → Ev → Nat) (rs : List (Rep Ev)) (opps : List Nat) : Nat :=
  (opps.map fun o => lost (replace pick rs (.loseLife o 1)).1).foldr (· + ·) 0

theorem extort_no_effects (pick) (opps : List Nat) : extortGain pick [] opps = opps.length := by
  induction opps with
  | nil => rfl
  | cons o os ih => simp [extortGain, replace, replaceF, lost] at *; omega

/-- a prevention for one opponent removes exactly their share -/
def preventFor (o : Nat) : Rep Ev := ⟨9, 0, (· == .loseLife o 1), fun _ => none⟩
example : extortGain (fun _ _ => 0) [preventFor 2] [1, 2, 3] = 2 := by decide

-- 201
inductive Res | lifeLoss (n : Nat) | poison (n : Nat) | marked (n : Nat) | minus (n : Nat)
def dmg (infect toPlayer : Bool) (n : Nat) : Res :=
  match infect, toPlayer with
  | true, true => .poison n | true, false => .minus n
  | false, true => .lifeLoss n | false, false => .marked n
def isLifeLoss : Res → Bool | .lifeLoss _ => true | _ => false
theorem infect_never_life_loss (tp : Bool) (n : Nat) : isLifeLoss (dmg true tp n) = false := by
  cases tp <;> rfl

end CR.ExtortInfect
