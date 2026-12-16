import CR.DelsRun
import CR.TargetEvents
import CR.AnnRunP1
import CR.AnnRunP2
set_option linter.deprecated false
-- part 3 of CR.AnnRun (lines 328-490 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.AnnRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents

instance (cc : CC) : Decidable (annDone cc) := inferInstanceAs (Decidable (_ ≤ _))

section loop
variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat)

theorem annLoop_succ (k : Nat) (cc : CC) : annLoop R ctr cpy dest tgt legal X ap (k + 1) cc =
    if cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann then cc
    else annLoop R ctr cpy dest tgt legal X ap k (fcAgain R ctr cpy dest tgt legal X ap cc) := rfl

theorem annLoop_done (k : Nat) (cc : CC) (h : annDone cc) : annLoop R ctr cpy dest tgt legal X ap k cc = cc := by
  cases k with
  | zero => rfl
  | succ k => rw [annLoop_succ, if_pos (show cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann from h)]

/-- THEOREM (fuel is enough): once a round logs nothing new, more fuel changes nothing -/
theorem annLoop_stable : ∀ (k : Nat) (cc : CC), annDone (annLoop R ctr cpy dest tgt legal X ap k cc) →
    ∀ j, annLoop R ctr cpy dest tgt legal X ap (k + j) cc = annLoop R ctr cpy dest tgt legal X ap k cc
  | 0, cc, h, j => by
    have h' : annDone cc := h
    rw [Nat.zero_add, annLoop_done R ctr cpy dest tgt legal X ap j cc h']; rfl
  | k + 1, cc, h, j => by
    by_cases hd : annDone cc
    · rw [annLoop_done R ctr cpy dest tgt legal X ap _ cc hd, annLoop_done R ctr cpy dest tgt legal X ap _ cc hd]
    · rw [annLoop_succ] at h ⊢
      have hd' : ¬ cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann := hd
      rw [if_neg hd'] at h ⊢
      rw [show k + 1 + j = (k + j) + 1 by omega, annLoop_succ, if_neg hd']
      exact annLoop_stable k _ h j

/-- THEOREM (the fuel cuts only endless chains): if the loop stops with something unannounced,
then after every round up to the fuel something was still unannounced: each announcement
triggered new targeted triggers, a mandatory chain as long as the fuel (104.4b) -/
theorem annLoop_cut (k : Nat) (cc : CC) (h : ¬ annDone (annLoop R ctr cpy dest tgt legal X ap k cc)) :
    ∀ j ≤ k, ¬ annDone (annLoop R ctr cpy dest tgt legal X ap j cc) := by
  intro j hj hd
  apply h
  have := annLoop_stable R ctr cpy dest tgt legal X ap j cc hd (k - j)
  rw [show j + (k - j) = k by omega] at this
  rw [this]; exact hd

/-- the loop keeps what is on the stack -/
theorem annLoop_keeps (k : Nat) (cc : CC) (y : Nat × Nat) (hy : y ∈ cc.c.ps.s.stack) (hw : isWard y = true) :
    y ∈ (annLoop R ctr cpy dest tgt legal X ap k cc).c.ps.s.stack :=
  annLoop_ind R ctr cpy dest tgt legal X ap (fun c => y ∈ c.c.ps.s.stack)
    (fun c h => fcAgain_keeps R ctr cpy dest tgt legal X ap c y h (ward_not_bad _ _ _ _ hw)) k cc hy

/-- THEOREM (603.3d + 115.10 + 702.21a, any round): a triggered ability w logged but not yet
announced (offset j), targeting a permanent o with ward k controlled by an opponent of w's
controller: the announce round puts the ward trigger naming w's OWN entry (id efresh + j) on the stack -/
theorem ward_on_announce (cc : CC) (w : Waiting (Nat × Nat)) (j : Nat) (o : GO) (k : Nat)
    (hl : (w, j) ∈ newW cc.c.ps.s) (ht : Tgt.obj o.p.id ∈ wch tgt (tchPrune R.trinst cc).c.ps.s (cc.c.ps.s.ann + j) w)
    (ho : o ∈ cc.c.ps.s.g.objs) (hb : onBf o = true) (within : combatSeatInRange cc.c.ps.s.g o.p.ctrl w.ctrl = true)
    (hc : w.ctrl ≠ o.p.ctrl) (hno : ∀ e, R.tonce (o.p.id, wardKey e k) = false)
    (hk : k ∈ wardCosts (GameValidAll.phEnd cc.c.ps.s.g) o) (hok : trigOK (wtg tgt (tchPrune R.trinst cc).c.ps.s (cc.c.ps.s.ann + j) w) legal cc.c.ps.s.g w = true)
    (present : waitingControllerPresent (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.g o.p.ctrl = true)
    (hwl : ∀ g e, cc.c.ps.s.wlegal g (o.p.id, wardKey e k) = true)
    (hwi : ∀ g e, cc.c.ps.s.wif (o.p.id, wardKey e k) g = true) :
    (o.p.id, wardKey (ecode (w.ab.1, cc.c.ps.s.efresh + j + 1)) k) ∈ (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.stack :=
  ward_on_trigger R ctr cpy dest tgt legal X ap cc w j o k hl ht ho hb within hc hno hk hok present hwl hwi

/-- THEOREM: the same at the end of the whole announce loop (any fuel ≥ 1), whichever round or
window logged w: ward from triggers is never late -/
theorem ward_in_annLoop (n : Nat) (cc : CC) (w : Waiting (Nat × Nat)) (j : Nat) (o : GO) (k : Nat)
    (hl : (w, j) ∈ newW cc.c.ps.s) (ht : Tgt.obj o.p.id ∈ wch tgt (tchPrune R.trinst cc).c.ps.s (cc.c.ps.s.ann + j) w)
    (ho : o ∈ cc.c.ps.s.g.objs) (hb : onBf o = true) (within : combatSeatInRange cc.c.ps.s.g o.p.ctrl w.ctrl = true)
    (hc : w.ctrl ≠ o.p.ctrl) (hno : ∀ e, R.tonce (o.p.id, wardKey e k) = false)
    (hk : k ∈ wardCosts (GameValidAll.phEnd cc.c.ps.s.g) o) (hok : trigOK (wtg tgt (tchPrune R.trinst cc).c.ps.s (cc.c.ps.s.ann + j) w) legal cc.c.ps.s.g w = true)
    (present : waitingControllerPresent (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.g o.p.ctrl = true)
    (hwl : ∀ g e, cc.c.ps.s.wlegal g (o.p.id, wardKey e k) = true)
    (hwi : ∀ g e, cc.c.ps.s.wif (o.p.id, wardKey e k) g = true) :
    (o.p.id, wardKey (ecode (w.ab.1, cc.c.ps.s.efresh + j + 1)) k) ∈ (annLoop R ctr cpy dest tgt legal X ap (n + 1) cc).c.ps.s.stack := by
  have hnd : ¬ cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann := by
    intro h; simp only [newW, List.drop_eq_nil_of_le h] at hl; cases hl
  rw [annLoop_succ, if_neg hnd]
  exact annLoop_keeps R ctr cpy dest tgt legal X ap n _ _
    (ward_on_announce R ctr cpy dest tgt legal X ap cc w j o k hl ht ho hb within hc hno hk hok present hwl hwi)
    (by simp [isWard, wardKey, wardRaw]; omega)
end loop

/-- THEOREM (annW_done for the whole log): when everything logged has announced, nothing is
left to announce -/
theorem annDone_nil (tgt legal) (cc : CC) (h : annDone cc) : annEvs tgt legal cc.c.ps.s = [] := by
  simp [annEvs, newW, List.drop_eq_nil_of_le h]

/-- THEOREM (after every input and step entry): when the full game's step ends with a player
about to get priority, either every logged trigger has announced its targets, or the announce
chain ran through all the fuel, every round logging new targeted triggers (a mandatory loop) -/
theorem annFC_announced (R ctr cpy dest tgt legal X) (s : FC)
    (hd : (annFC R ctr cpy dest tgt legal X s).cc.c.ps.stepDone = false) :
    annDone (annFC R ctr cpy dest tgt legal X s).cc ∨
      ∀ j ≤ annFuel, ¬ annDone (annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active j s.cc) := by
  by_cases h0 : s.cc.c.ps.stepDone = true
  · simp [annFC, h0] at hd
  · have e : (annFC R ctr cpy dest tgt legal X s).cc =
        annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc := by
      simp [annFC, h0]
    rw [e]
    by_cases h : annDone (annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc)
    · exact .inl h
    · exact .inr (annLoop_cut _ _ _ _ _ _ _ _ _ _ h)

/-- announce chains end within the fuel (no mandatory announce loop) for these rules and choices -/
def ChainsEnd (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) : Prop :=
  ∀ s : FC, annDone (annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc)

/-- a player about to get priority sees every logged trigger announced -/
def AnnOK (s : FC) : Prop := s.cc.c.ps.stepDone = false → annDone s.cc

theorem lstep_announced (R ctr cpy dest tgt legal X a) (hE : ChainsEnd R ctr cpy dest tgt legal X)
    (s : FC) (i : FIn) (h : AnnOK s) : AnnOK (lstep R ctr cpy dest tgt legal X a s i) := by
  have key : ∀ s1 : FC, AnnOK (annFC R ctr cpy dest tgt legal X s1) := by
    intro s1 hd
    by_cases h0 : s1.cc.c.ps.stepDone = true
    · simp [annFC, h0] at hd
    · have e : (annFC R ctr cpy dest tgt legal X s1).cc =
          annLoop (rulesC s1 R) ctr cpy dest (tgtC s1 tgt) legal X s1.pos.active annFuel s1.cc := by
        simp [annFC, h0]
      rw [e]; exact hE s1
  unfold lstep; split
  · exact h
  · split
    · exact key _
    · exact key _

/-- MAIN THEOREM (603.3d, whole games): with announce chains that end, after every input and
every step entry where a player is about to get priority, every triggered ability ever put on
the stack has announced its targets (nothing is left for annW); with `announced_stays` each
announces exactly once -/
theorem lrun_all_announced (R ctr cpy dest tgt legal X a) (hE : ChainsEnd R ctr cpy dest tgt legal X) :
    ∀ (is : List FIn) (s : FC), AnnOK s → AnnOK (lrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => lrun_all_announced R ctr cpy dest tgt legal X a hE is _
      (lstep_announced R ctr cpy dest tgt legal X a hE s i h)

theorem lrun_annW_done (R ctr cpy dest tgt legal X a) (hE : ChainsEnd R ctr cpy dest tgt legal X)
    (is : List FIn) (s : FC) (h : AnnOK s)
    (hd : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    annEvs tgt legal (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s = [] :=
  annDone_nil tgt legal _ (lrun_all_announced R ctr cpy dest tgt legal X a hE is s h hd)

/-- MAIN THEOREM (603.3d, whole games with players leaving, any inputs, any cards): the trigger
log at the start is a prefix of the log at the end; the announcement count only goes up and stays
within the log -/
theorem lrun_ar (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), AR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ar_rfl
  | i :: is, s => (lrun_ar R ctr cpy dest tgt legal X a is _).after (lstep_ar R X ctr cpy dest tgt legal a s i)

/-- THEOREM (603.3d, exactly once): an entry announced by some point of a game stays at the same
place in the log and stays announced whatever happens afterwards; every later announcement batch
(`annEvs` = the log after the count) lies wholly after it -/
theorem announced_stays (R ctr cpy dest tgt legal X a) (is js : List FIn) (s : FC)
    (h0 : s.cc.c.ps.s.ann ≤ s.cc.c.ps.s.plog.length) (i : Nat)
    (hi : i < (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.ann) :
    let t := lrun R ctr cpy dest tgt legal X a (is ++ js) s
    i < t.cc.c.ps.s.ann ∧
      t.cc.c.ps.s.plog[i]? = (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.plog[i]? := by
  intro t
  have e : t = lrun R ctr cpy dest tgt legal X a js (lrun R ctr cpy dest tgt legal X a is s) := by
    simp [t, lrun, List.foldl_append]
  have r1 := lrun_ar R ctr cpy dest tgt legal X a is s
  have r2 := lrun_ar R ctr cpy dest tgt legal X a js (lrun R ctr cpy dest tgt legal X a is s)
  rw [e]
  have b1 := r1.2 h0
  have b2 := r2.2 b1.2
  refine ⟨Nat.lt_of_lt_of_le hi b2.1, ?_⟩
  obtain ⟨l, hl⟩ := r2.1
  rw [← hl, List.getElem?_append_left (Nat.lt_of_lt_of_le hi b1.2)]

end CR.AnnRun
