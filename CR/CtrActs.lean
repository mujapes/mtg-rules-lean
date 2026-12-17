import CR.UNowPT
import CR.ReplGame
import CR.PlayerControl

/-!
# 701.37 monstrosity / 701.46 adapt / 701.39 bolster: "put N +1/+1 counters, if ..."
* monstrosity N: if not monstrous, put N counters and it becomes monstrous (701.37a,b)
* adapt N: if it has no +1/+1 counters, put N (701.46a)
* bolster N: choose a creature you control with the LEAST toughness, put N on it (701.39a)
-/
namespace CR.CtrA

structure C where
  plus : Nat
  monstrous : Bool := false

def monstrosity (n : Nat) (c : C) : C := if c.monstrous then c else { plus := c.plus + n, monstrous := true }
def adapt (n : Nat) (c : C) : C := if c.plus = 0 then { c with plus := n } else c

/-- a second monstrosity does nothing -/
theorem monstrosity_once (n m : Nat) (c : C) : monstrosity m (monstrosity n c) = monstrosity n c := by
  unfold monstrosity; split <;> simp_all

/-- adapt again does nothing while it still has counters -/
theorem adapt_once (n m : Nat) (c : C) (hn : 0 < n) : adapt m (adapt n c) = adapt n c := by
  unfold adapt; split <;> (try split) <;> simp_all <;> omega

/-- adapt after the counters are gone (e.g. counter annihilation 704.5q) works again -/
theorem adapt_again (n : Nat) (c : C) (h : c.plus = 0) : (adapt n c).plus = n := by simp [adapt, h]

/-- bolster target: a creature of least toughness among yours (choice among ties) -/
def bolsterOK (tough : Nat → Int) (yours : List Nat) (t : Nat) : Bool :=
  yours.contains t && yours.all fun x => tough t ≤ tough x

theorem bolster_least (tough : Nat → Int) (yours : List Nat) (t x : Nat) (h : bolsterOK tough yours t = true)
    (hx : x ∈ yours) : tough t ≤ tough x := by
  simp [bolsterOK] at h; exact h.2 x hx

/-- bolster with no creatures: no legal choice, nothing happens -/
theorem bolster_none (tough : Nat → Int) (t : Nat) : bolsterOK tough [] t = false := by simp [bolsterOK]
end CR.CtrA

namespace CR.CtrA
open CR CR.Gm CR.GameValid

/-- Bolster examines the current battlefield, including type, control and
toughness changes that took effect earlier in the same resolving effect. -/
def bolsterCreatures (g : Game) (player : Nat) : List GO :=
  g.objs.filter fun o =>
    if onBf o && !g.out.any (·.1 == o.p.id) then
      let live := UNow.uNow g.tbase g o o.p.id
      live.ctrl == player && live.ty.cre
    else false

def bolsterToughness (pt : Game → GO → Nat × Int) (g : Game) (id : Nat) : Int :=
  ((objById g id).map fun o => (pt g o).2).getD 0

def bolsterChoices (pt : Game → GO → Nat × Int) (g : Game) (player : Nat) : List Nat :=
  let creatures := (bolsterCreatures g player).map (·.p.id)
  creatures.filter (bolsterOK (bolsterToughness pt g) creatures)

def bolsterPick (pt : Game → GO → Nat × Int) (player key : Nat) (g : Game) : Option Nat :=
  let choices := bolsterChoices pt g player
  let chosen := g.picks (PlayerControl.choiceController g player, key)
  if choices.contains chosen then some chosen else choices.head?

/-- 701.39a: the choice is made during resolution, without targeting.
A missing or invalid input defaults to the first legal choice. -/
def bolsterE (base : Nat → Int × Int) (ptab : Nat → List UNowPT.PAb) (player key n : Nat) : EffI :=
  ReplGame.lookL (fun g => (bolsterPick (UNowPT.ptA base ptab) player key g).toList) fun
    | id :: _ => .prims 0 [.plus id n]
    | [] => .prims 0 []

theorem bolsterE_spec (base : Nat → Int × Int) (ptab : Nat → List UNowPT.PAb) (player key n : Nat)
    (g : Game) :
    (bolsterE base ptab player key n).run g =
      match bolsterPick (UNowPT.ptA base ptab) player key g with
      | some id => prim 0 g (.plus id n)
      | none => g := by
  unfold bolsterE
  rw [ReplGame.lookL_run]
  cases bolsterPick (UNowPT.ptA base ptab) player key g <;> rfl

theorem bolsterPick_legal (pt : Game → GO → Nat × Int) (player key chosen : Nat) (g : Game)
    (selection : bolsterPick pt player key g = some chosen) :
    chosen ∈ (bolsterCreatures g player).map (·.p.id) ∧
    ∀ other ∈ (bolsterCreatures g player).map (·.p.id),
      bolsterToughness pt g chosen ≤ bolsterToughness pt g other := by
  have selected : chosen ∈ bolsterChoices pt g player := by
    simp only [bolsterPick] at selection
    split at selection
    · rename_i allowed
      have listed := List.contains_iff_mem.mp allowed
      exact Option.some.inj selection ▸ listed
    · generalize bolsterChoices pt g player = eligible at selection ⊢
      cases eligible with
      | nil => simp at selection
      | cons first rest =>
        simp only [List.head?_cons, Option.some.injEq] at selection
        subst chosen
        exact List.mem_cons_self
  have details := List.mem_filter.mp selected
  exact ⟨details.1, fun other belongs => bolster_least _ _ _ _ details.2 belongs⟩

end CR.CtrA
