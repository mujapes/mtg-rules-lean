import CR.ActEv
import CR.FaceDownLoop
import CR.GameToken
/-!
# 701.53 incubate, 701.40a manifest, 701.62 manifest dread on the loop's effects (R24)

* 701.53a incubate N: create an Incubator token that ENTERS with N +1/+1 counters (614.1c: the
          counters are part of the entering, so one `created` event and no separate counter event):
          `incubateE inc n` = `EffI.token` with the profile's plus-one count raised by n.
          701.53b the Incubator profile (`inc`, colorless artifact; its back face is token data) is
          card data, not fixed here; the theorems hold for every profile.
* 701.40a/701.58a manifest/cloak: the card goes to the battlefield and the new object is face down
          (2/2, FaceDownLoop.prof22; cloak adds ward); 701.40f/701.58f no new object: nothing face down;
          701.40e/701.58e several cards one at a time (manyE)
          on the new object (400.7): `manifestE t`
* 701.62a manifest dread: of the two cards looked at, manifest the chosen one `m`, put the other `r`
          into the graveyard: `dreadCore m r`. Which two cards are the top two and which one is chosen
          are the player's look/choice (608.2d, card data of the instruction).
-/
namespace CR.KwIncubate
open CR CR.Gm CR.GameValid CR.FaceDownLoop

/-- 701.53a -/
def incubateE (inc : SB.Perm) (n : Nat) : EffI := .token { inc with plus := inc.plus + n }

theorem incubate_run (g : Game) (inc : SB.Perm) (n : Nat) :
    (incubateE inc n).run g = create g { inc with plus := inc.plus + n } := rfl

/-- 701.53a: one new token, on the battlefield, with exactly n more plus-one counters than the
profile, owned by its creator (111.2), with the next object id -/
theorem incubate_token (g : Game) (inc : SB.Perm) (n : Nat) :
    ∃ x ∈ ((incubateE inc n).run g).objs, x.token = true ∧ x.zone = .battlefield ∧ x.p.id = g.fresh ∧
      x.p.plus = inc.plus + n + g.entP1 (tokO g { inc with plus := inc.plus + n }) ∧ x.owner = inc.ctrl := by
  refine ⟨_, (create_new g _).2.2, rfl, rfl, by simp, ?_, rfl⟩
  rw [tokE_p]; simp [tokO, SB.Perm.setF]

/-- 614.1c: entering with counters is one event: the token's creation, no counter event -/
theorem incubate_evs (g : Game) (inc : SB.Perm) (n : Nat) :
    ((incubateE inc n).run g).evs = g.evs ++ [.created g.fresh] := (create_new g _).2.1

/-- incubate never touches an existing object -/
theorem incubate_keeps (g : Game) (inc : SB.Perm) (n : Nat) : ∀ o ∈ g.objs, o ∈ ((incubateE inc n).run g).objs :=
  create_keeps g _

/-- incubate 0 still creates the Incubator (with the profile's own counters) -/
theorem incubate_zero (g : Game) (inc : SB.Perm) : (incubateE inc 0).run g = create g inc := by
  simp [incubate_run]

/-- 701.40a/701.58a (R24): put card t onto the battlefield and turn the NEW object face down with
profile prof; 701.40f/701.58f: if the card did not get onto the battlefield (no new object: the
object counter did not move), nothing is turned face down -/
def downOnto (t : Nat) (prof : (Int × Int) × Nat) : EffI :=
  .bind (.move t .battlefield) (fun j => .look (fun g => if j < g.fresh then 1 else 0)
    (fun b => if b = 1 then faceDownE j prof else .prims 0 []))

/-- 701.40a: manifest = face down with the 2/2 profile -/
def manifestE (t : Nat) : EffI := downOnto t prof22

theorem downOnto_moved (g : Game) (t : Nat) (prof) (h : g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOnto t prof).run g = turnDown ((EffI.move t .battlefield).run g) g.fresh prof := by
  have e : (downOnto t prof).run g = ((fun b => if b = 1 then faceDownE g.fresh prof else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_pos h]; rfl

/-- 701.40f/701.58f: the card stayed where it was: nothing is turned face down -/
theorem downOnto_blocked (g : Game) (t : Nat) (prof) (h : ¬ g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOnto t prof).run g = (EffI.move t .battlefield).run g := by
  have e : (downOnto t prof).run g = ((fun b => if b = 1 then faceDownE g.fresh prof else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_neg h]; rfl

/-- 701.40a/708.2a: the manifested object is face down with the 2/2 profile -/
theorem manifest_down (g : Game) (t : Nat) (hm : g.fresh < ((EffI.move t .battlefield).run g).fresh)
    (h : downOf ((EffI.move t .battlefield).run g) g.fresh = none) :
    downOf ((manifestE t).run g) g.fresh = some prof22 := by
  unfold manifestE; rw [downOnto_moved g t _ hm, turnDown_new _ _ _ h]; simp [downOf]

/-- 708.3: turning it face down adds no object and no event beyond the move -/
theorem manifest_objs (g : Game) (t : Nat) :
    ((manifestE t).run g).objs = ((EffI.move t .battlefield).run g).objs ∧
    ((manifestE t).run g).evs = ((EffI.move t .battlefield).run g).evs := by
  unfold manifestE
  by_cases hm : g.fresh < ((EffI.move t .battlefield).run g).fresh
  · rw [downOnto_moved g t _ hm]; exact ⟨run_objs _ _ _, run_evs _ _ _⟩
  · rw [downOnto_blocked g t _ hm]; exact ⟨rfl, rfl⟩

/-- 701.62a: manifest the chosen card m, then the other card r goes to the graveyard -/
def dreadCore (m r : Nat) : EffI := .seq (manifestE m) (.move r .graveyard)

theorem dread_run (g : Game) (m r : Nat) :
    (dreadCore m r).run g = (EffI.move r .graveyard).run ((manifestE m).run g) := rfl

/-- 701.62a: the manifested card is face down after the whole instruction: putting the other card
into the graveyard does not touch the face-down record -/
theorem dread_down (g : Game) (m r : Nat) (hm : g.fresh < ((EffI.move m .battlefield).run g).fresh)
    (h : downOf ((EffI.move m .battlefield).run g) g.fresh = none) :
    downOf ((dreadCore m r).run g) g.fresh = some prof22 := by
  rw [dread_run]
  have e : ((EffI.move r .graveyard).run ((manifestE m).run g)).down = ((manifestE m).run g).down := by
    simp only [EffI.run]; split
    · rfl
    · simp [moveFirst]; split <;> rfl
  have e2 : downOf ((EffI.move r .graveyard).run ((manifestE m).run g)) g.fresh = downOf ((manifestE m).run g) g.fresh := by
    simp only [downOf, e]
  rw [e2]; exact manifest_down g m hm h

/-- 701.58a cloak: face down with the 2/2 profile carrying ward (keyword bit Flag.ward) and, R27
(GAPS 330a), the ward cost {2} as the profile's keyword parameter (Game.dkwp) -/
def profCloak : (Int × Int) × Nat := ((2, 2), 2 ^ SB.Flag.ward)

def cloakKps : List (Nat × Nat) := [(SB.Flag.ward, 2)]

/-- downOnto with profile keyword parameters -/
def downOntoK (t : Nat) (prof : (Int × Int) × Nat) (kps : List (Nat × Nat)) : EffI :=
  .bind (.move t .battlefield) (fun j => .look (fun g => if j < g.fresh then 1 else 0)
    (fun b => if b = 1 then faceDownKE j prof kps else .prims 0 []))

theorem downOntoK_moved (g : Game) (t : Nat) (prof kps) (h : g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOntoK t prof kps).run g = turnDownK ((EffI.move t .battlefield).run g) g.fresh prof kps := by
  have e : (downOntoK t prof kps).run g = ((fun b => if b = 1 then faceDownKE g.fresh prof kps else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_pos h]; rfl

/-- 701.58f: nothing got onto the battlefield: nothing face down, no parameters recorded -/
theorem downOntoK_blocked (g : Game) (t : Nat) (prof kps) (h : ¬ g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOntoK t prof kps).run g = (EffI.move t .battlefield).run g := by
  have e : (downOntoK t prof kps).run g = ((fun b => if b = 1 then faceDownKE g.fresh prof kps else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_neg h]; rfl

def cloakE (t : Nat) : EffI := downOntoK t profCloak cloakKps

theorem cloak_down (g : Game) (t : Nat) (hm : g.fresh < ((EffI.move t .battlefield).run g).fresh)
    (h : downOf ((EffI.move t .battlefield).run g) g.fresh = none) :
    downOf ((cloakE t).run g) g.fresh = some profCloak := by
  unfold cloakE; rw [downOntoK_moved g t _ _ hm]; exact (turnDownK_reads _ _ _ _ h).1

/-- THEOREM (701.58a + 702.21a, GAPS 330a): the cloaked object (the new object, id = the old
object counter), with no layer-6 effects on it, has exactly one ward instance and it costs {2},
whatever the card's printed ward costs; so GameTrig.wardFires asks {2} for it -/
theorem cloak_ward (g : Game) (t : Nat) (o : GO) (hm : g.fresh < ((EffI.move t .battlefield).run g).fresh)
    (h : downOf ((EffI.move t .battlefield).run g) g.fresh = none) (hid : o.p.id = g.fresh)
    (hk : kwPEffsOf ((cloakE t).run g) o = []) (hP : lsAllP ((cloakE t).run g) = []) (hX : (((cloakE t).run g).ext lsTag).filterMap (UNow.uX ((cloakE t).run g)) = [])
    (hT : ((cloakE t).run g).txt.filter (·.1 == o.p.id) = []) :
    wardCosts ((cloakE t).run g) o = [2] := by
  have e : (cloakE t).run g = turnDownK ((EffI.move t .battlefield).run g) g.fresh profCloak cloakKps := by
    unfold cloakE; exact downOntoK_moved g t _ _ hm
  have r := turnDownK_reads _ g.fresh profCloak cloakKps h
  have hd : downNow ((cloakE t).run g) o.p.id = true := by rw [e, hid]; exact r.2.1
  unfold wardCosts; rw [kwP6_down _ o hd hk hP hX hT, hid, e, r.2.2]; rfl

/-- 701.40e/701.58e: several cards, one at a time, in the listed order -/
def manyE (f : Nat → EffI) (ts : List Nat) : EffI := ts.foldr (fun t e => .seq (f t) e) (.prims 0 [])

theorem manyE_cons (f : Nat → EffI) (t : Nat) (ts : List Nat) (g : Game) :
    (manyE f (t :: ts)).run g = (manyE f ts).run ((f t).run g) := rfl

/-- W3 (701.62a/b): manifest dread = the process above (dreadCore), then the manifest-dread event
[16, player, 1] (ActEv) -/
def dreadE (pl m r : Nat) : EffI := .seq (dreadCore m r) (ActEv.actEv 16 pl 1)

/-- THEOREM (701.62b): an ability that triggers whenever a player manifests dread triggers after the
whole process: its event is the last one logged, whatever was possible; the objects are the process's -/
theorem dread_event (pl m r : Nat) (g : Game) :
    ((dreadE pl m r).run g).evs = ((dreadCore m r).run g).evs ++ [.ext ActEv.evTag [16, (pl : Int), 1]] ∧
    ((dreadE pl m r).run g).objs = ((dreadCore m r).run g).objs :=
  ⟨ActEv.actEv_last 16 pl 1 _ (by decide), (ActEv.actEv_objs 16 pl 1 _).1⟩

end CR.KwIncubate
