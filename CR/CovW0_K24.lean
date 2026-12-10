import CR.GameSpell
/-!
# W0 K24: entry modifications through the machine's resolving-permanent hook (finishSpell ent)
-/
namespace CR.CovW0_K24
open CR CR.Gm

/-- 702.136a riot on the entering object: an additional +1/+1 counter (choice true) or haste -/
def riotU (ch : Bool) (x : GO) : GO :=
  if ch then { x with p := { x.p with plus := x.p.plus + 1 } } else { x with p := { x.p with kw := x.p.kw ||| 2 ^ SB.Flag.haste } }

/-- the riot entry hook (choice ch made as it enters) -/
def riotEnt (ch : Bool) : Game → Nat → Nat → Game → Game :=
  fun g0 _ _ g => { g with objs := g.objs.map (fun x => if x.p.id = g0.fresh then riotU ch x else x) }

theorem riotEnt_only (ch : Bool) : EntOnly (riotEnt ch) :=
  fun _ _ _ g => ⟨riotU ch, g.ext, g.joinAtk, fun x => by unfold riotU; split <;> exact ⟨rfl, rfl, rfl⟩, rfl⟩

/-- THEOREM (702.136a): a resolving permanent spell with riot enters with an additional +1/+1
counter or, if its controller declines, with haste; every other object is as without riot -/
theorem riot_enters (perm : Nat → Bool) (g : Game) (i : Nat) (ch : Bool) (o : GO) (hf : findStack g i = some o) :
    (finishSpell perm g i (riotEnt ch)).objs =
      (finishSpell perm g i).objs.map (fun x => if x.p.id = g.fresh then riotU ch x else x) ∧
    (∀ x, (riotU ch x).p.plus = x.p.plus + (if ch then 1 else 0)) ∧
    (∀ x, ch = false → (riotU ch x).p.has SB.Flag.haste = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finish_ent perm g i o _ hf]; rfl
  · intro x; cases ch <;> simp [riotU]
  · intro x hc; subst hc; simp [riotU, SB.Perm.has, Nat.testBit_or, SB.Flag.haste]; right; decide
end CR.CovW0_K24
