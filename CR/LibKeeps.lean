import CR.GameValidAll
import CR.LibGFrame
set_option linter.deprecated false
/-!
# Proof library: frames of the player moves (R7, kernel/notes/proof-patterns.md)

Casting, activating, mana abilities, land drops and copies change the board and the stack but no
bookkeeping field (`Lib.Keeps`); tapping changes no outside list (`Lib.GKeeps`). Proved once here;
every run relation (AR, ER, DR, the P/T rule, OutsideRun's and CtlRun's OR) follows from its
`.same` lemma on the projections.
-/
namespace CR.Lib
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem cast_keeps (cost sorc mp) (c : CS) (pl i : Nat) : Keeps c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · keeps_rfl
  split; · keeps_rfl
  split; · keeps_rfl
  split <;> keeps_rfl

theorem activate_keeps (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    Keeps c.ps.s (activate abil m c pl src k cs).ps.s :=
by
  unfold activate actBf
  by_cases h1 : seatAllowed c.ps.s.g c.ps.holder pl = false
  · rw [if_pos h1]; exact Keeps.refl _
  rw [if_neg h1]
  cases findBf c.ps.s.g src with
  | none =>
    rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
    · exact Keeps.refl _
    · keeps_g (selfCost_ind (GKeeps c.ps.s.g) _ _ _ _ (GKeeps.refl _) (fun z => by
          rcases moveActivationSource_cases c.ps.s.g (selfQ a pl src) z with same | moved | ⟨o, _, _, entered⟩
          · change GKeeps _ (recordDiscard _ (moveActivationSource _ _ _) _ _)
            rw [same]
            exact ⟨rfl, rfl, rfl⟩
          · change GKeeps _ (recordDiscard _ (moveActivationSource _ _ _) _ _)
            rw [moved]
            have keep := moveFirst_gkeeps (selfQ a pl src) z c.ps.s.g
            exact ⟨keep.outside, keep.ctleffs, keep.fcast⟩
          · change GKeeps _ (recordDiscard _ (moveActivationSource _ _ _) _ _)
            rw [entered]
            exact ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩)
  | some o =>
    dsimp only
    by_cases h2 : o.p.ctrl ≠ pl
    · rw [if_pos h2]; exact Keeps.refl _
    rw [if_neg h2]
    cases (abil o)[k]? with
    | none => exact Keeps.refl _
    | some a =>
      dsimp only
      split; · exact Keeps.refl _
      split; · exact Keeps.refl _
      cases payS c pl (battlefieldActivationCost c.ps.s pl src k a) with
      | none => exact Keeps.refl _
      | some p' =>
        dsimp only
        cases hq : payCtrs c.ps.s.g pl a.ctrC with
        | none => exact Keeps.refl _
        | some g0 =>
          obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
          have h0 : GKeeps c.ps.s.g { c.ps.s.g with pctr := f } := ⟨rfl, rfl, rfl⟩
          have h1 : GKeeps { c.ps.s.g with pctr := f } (if a.tapC = true then setTap { c.ps.s.g with pctr := f } src true
              else if a.untapC = true then setTap { c.ps.s.g with pctr := f } src false else { c.ps.s.g with pctr := f }) := by
            split; exact setTap_gkeeps _ _ _; exact ite_gkeeps _ (setTap_gkeeps _ _ _)
          keeps_g (((((h0.trans h1).trans (tapAll_gkeeps _ _)).trans (loyG_gkeeps _ _ _)).trans (sacSelf_gkeeps _ _ _) |>.trans (sacAll_gkeeps _ _)).trans (exhMark_gkeeps _ _ _ _ _)).trans (crewRec_gkeeps _ _ _ _) |>.trans (xPay_gkeeps _ _ _ _ _)

theorem activateMana_keeps (mab paying) (c : CS) (pl src k : Nat) :
    Keeps c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · keeps_rfl
  split; · keeps_rfl
  split; · keeps_rfl
  split; · keeps_rfl
  split; · keeps_rfl
  keeps_g ite_gkeeps _ (setTap_gkeeps _ _ _)

theorem landC_keeps (R : Rules) (c : CS) (pl i : Nat) : Keeps c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · keeps_rfl
  · rename_i o ho
    by_cases h1 : R.isLand o.p.name = true
    · by_cases h2 : landDest c.ps.s.g o.p.id o.zone = .battlefield
      · simp only [h1, h2, ne_eq, not_true_eq_false, ite_true, ite_false]; keeps_rfl
      · simp only [h1, h2, ne_eq, not_false_eq_true, ite_true]
        rw [first_run_other _ _ _ h2 (landDest_ns _ _ _).1 (landDest_ns _ _ _).2]
        keeps_g (moveFirst_gkeeps _ _ _)
    · simp only [h1, Bool.false_eq_true, ite_false]; keeps_rfl

theorem copyWG_keeps (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) :
    Keeps s (copyWG s t c lastKnown) := by
  unfold copyWG; split <;> first | keeps_rfl | (split <;> keeps_rfl)

end CR.Lib
