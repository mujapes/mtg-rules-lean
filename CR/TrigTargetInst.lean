import CR.GameValidAllP2
/-!
# 115.3 + 603.3d for triggered abilities: "target" groups checked at announcement (R22, GAPS 313)

R22 hub edit: a trigger's target choice (WG.tch, chosen ahead by log index) is checked when the
trigger is announced: fcAct / fcAgain first drop every choice whose trigger (now logged, so its key
is known) has "target" groups (Rules.trinst) the choice breaks (`tchPrune`); such a trigger then
takes the default choice (wch).

* 115.3/603.3d  the targets announced for a logged trigger are the default or obey its groups
                (wch_groups); a choice naming the same object twice inside one "target" is dropped
                (dup_dropped)
* no groups (the default Rules.trinst) = the pre-R22 loop (prune_default)
* the prune changes nothing but the choice list (prune_g, prune_stack, prune_plog)
-/
namespace CR.TrigTargetInst
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem prune_g (gr) (cc : CC) : (tchPrune gr cc).c.ps.s.g = cc.c.ps.s.g := rfl
theorem prune_stack (gr) (cc : CC) : (tchPrune gr cc).c.ps.s.stack = cc.c.ps.s.stack := rfl
theorem prune_plog (gr) (cc : CC) : (tchPrune gr cc).c.ps.s.plog = cc.c.ps.s.plog := rfl

theorem prune_default (cc : CC) : tchPrune (fun _ => []) cc = cc := by
  have : cc.c.ps.s.tch.filter (tchOK (fun _ => []) cc.c.ps.s) = cc.c.ps.s.tch :=
    List.filter_eq_self.mpr (fun c _ => by unfold tchOK; split <;> rfl)
  simp only [tchPrune, this]

/-- 115.3: a choice for logged trigger w that repeats a target inside one group is dropped -/
theorem dup_dropped (gr) (cc : CC) (i ctl : Nat) (ts : List Tgt) (w : Waiting (Nat × Nat))
    (hw : cc.c.ps.s.plog[i]? = some w) (hb : tgroupsOK (gr w.ab) ts = false) :
    (i, ctl, ts) ∉ (tchPrune gr cc).c.ps.s.tch := by
  intro hm
  simp only [tchPrune, List.mem_filter] at hm
  have := hm.2; simp [tchOK, hw, hb] at this

/-- 603.3d + 115.3: after the prune, the targets of logged trigger w (log index i) are its
default targets or a choice obeying its "target" groups -/
theorem wch_groups (gr tgt) (cc : CC) (i : Nat) (w : Waiting (Nat × Nat))
    (hw : cc.c.ps.s.plog[i]? = some w) :
    wch tgt (tchPrune gr cc).c.ps.s i w = tgt w.ab ∨
      tgroupsOK (gr w.ab) (wch tgt (tchPrune gr cc).c.ps.s i w) = true := by
  unfold wch; split
  · rename_i c hc
    right
    have hm := List.mem_of_find?_eq_some hc
    have hp := List.find?_some hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [tchPrune, List.mem_filter] at hm
    have h2 := hm.2; simp only [tchOK, hp.1, hw] at h2; exact h2
  · left; rfl

end CR.TrigTargetInst
