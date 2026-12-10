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

/-- the entering object gets d more +1/+1 counters (the general "enters with counters" edit) -/
def plusU (d : Nat) (x : GO) : GO := { x with p := { x.p with plus := x.p.plus + d } }

def onNew (g0 : Game) (u : GO → GO) (g : Game) : Game :=
  { g with objs := g.objs.map (fun x => if x.p.id = g0.fresh then u x else x) }

/-- two entry hooks applied one after the other (two instances of the keyword) -/
def both (e1 e2 : Game → Nat → Nat → Game → Game) : Game → Nat → Nat → Game → Game :=
  fun g0 i nm g => e2 g0 i nm (e1 g0 i nm g)

theorem onNew_onNew (g0 : Game) (u v : GO → GO) (g : Game) (hu : ∀ x, (u x).p.id = x.p.id) :
    onNew g0 v (onNew g0 u g) = onNew g0 (v ∘ u) g := by
  simp only [onNew, List.map_map]; congr 1; apply List.map_congr_left; intro x _
  by_cases h : x.p.id = g0.fresh <;> simp [h, hu]

/-- THEOREM (702.136b): two instances of riot work separately: the entering permanent gets one
+1/+1 counter for each instance whose choice was the counter, and haste if any chose haste -/
theorem riot_twice (perm : Nat → Bool) (g : Game) (i : Nat) (c1 c2 : Bool) (o : GO) (hf : findStack g i = some o) :
    (finishSpell perm g i (both (riotEnt c1) (riotEnt c2))).objs =
      (finishSpell perm g i).objs.map (fun x => if x.p.id = g.fresh then riotU c2 (riotU c1 x) else x) ∧
    ∀ x, (riotU c2 (riotU c1 x)).p.plus = x.p.plus + (if c1 then 1 else 0) + (if c2 then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · rw [finish_ent perm g i o _ hf]
    have := onNew_onNew g (riotU c1) (riotU c2) (finishSpell perm g i) (fun x => by unfold riotU; split <;> rfl)
    exact congrArg Game.objs this
  · intro x; cases c1 <;> cases c2 <;> simp [riotU] <;> omega

/-- 702.104a tribute N: the chosen opponent pays (true) or not; paying puts n counters on it as it
enters; whether it was paid is recorded in Game.ext (tag 104) for 702.104b -/
def tributeEnt (n : Nat) (paid : Bool) : Game → Nat → Nat → Game → Game :=
  fun g0 _ _ g => { onNew g0 (plusU (if paid then n else 0)) g with
    ext := fun t => if t = 104 then g.ext t ++ [[(g0.fresh : Int), if paid then 1 else 0]] else g.ext t }

theorem tributeEnt_only (n : Nat) (paid : Bool) : EntOnly (tributeEnt n paid) :=
  fun _ _ _ g => ⟨plusU (if paid then n else 0), _, g.joinAtk, fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩

/-- THEOREM (702.104a, 702.104b): the creature enters with n more +1/+1 counters exactly when the
chosen opponent paid tribute, and the game records for it whether tribute was paid -/
theorem tribute_enters (perm : Nat → Bool) (g : Game) (i : Nat) (n : Nat) (paid : Bool) (o : GO) (hf : findStack g i = some o) :
    (finishSpell perm g i (tributeEnt n paid)).objs =
      (finishSpell perm g i).objs.map (fun x => if x.p.id = g.fresh then { x with p := { x.p with plus := x.p.plus + (if paid then n else 0) } } else x) ∧
    (finishSpell perm g i (tributeEnt n paid)).ext 104 = (finishSpell perm g i).ext 104 ++ [[(g.fresh : Int), if paid then 1 else 0]] := by
  rw [finish_ent perm g i o _ hf]; exact ⟨rfl, by simp [tributeEnt]⟩

/-- THEOREM (702.104b): "if tribute wasn't paid" reads the record: it holds for this creature
exactly when the chosen opponent did not pay (the last entry for its id says 0) -/
theorem tribute_unpaid (perm : Nat → Bool) (g : Game) (i : Nat) (n : Nat) (paid : Bool) (o : GO) (hf : findStack g i = some o) :
    ((finishSpell perm g i (tributeEnt n paid)).ext 104).getLast? = some [(g.fresh : Int), if paid then 1 else 0] := by
  rw [(tribute_enters perm g i n paid o hf).2]; simp
end CR.CovW0_K24
