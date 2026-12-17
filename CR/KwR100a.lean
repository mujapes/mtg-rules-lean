import CR.GameValidAllP4
set_option linter.deprecated false
/-!
# R100: blocked status through the damage step; cost keywords through the cast input

R100 hub, part 1 (GameValidStackP7, GAPS 371 FIXED): the damage the `.fight` move deals
(`fightAsg`) checks each attacker's split with `blkFlag` = blockers remain, or the attacker was
recorded blocked at the declaration (`wasBlk`, Game.blkd, 509.1h) and has no trample. Before R100
a blocked attacker whose blockers had all been removed from combat counted as unblocked.

R100 hub, part 2 (GameValidAllP4, GAPS 372): the cast input `castC` reads the object's cost
keywords (Perm.kwp) through ONE record per cost kind (`CostKw`, table `ckTable`, rules `ckR`):
optional additional (opt), alternative (alt), generic reduction (red).
-/
namespace CR.KwR100a
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem le_sum_filter {α} (f : α → Nat) (p : α → Bool) : ∀ (l : List α) (e : α), e ∈ l → p e = true →
    f e ≤ ((l.filter p).map f).sum
  | [], _, h, _ => by simp at h
  | x :: l, e, h, hp => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.filter_cons, hp]
    · have := le_sum_filter f p l e h hp
      by_cases hx : p x = true <;> simp [List.filter_cons, hx] <;> omega

/-- the legality of the attacker's split, out of a nonempty fight assignment -/
theorem fight_split (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt)
    (asg : List (Nat × Tgt × Nat)) (hne : fightAsg g ds atk blk dfd asg ≠ []) (a : Nat)
    (ha : a ∈ atk) (hd : ds.contains a = true) :
    fightAsg g ds atk blk dfd asg = asg ∧
    CR.legal (atkOf g a) (blkListC g blk a) (blkFlag g blk a) (assignOfC g blk dfd asg a) = true := by
  unfold fightAsg at *
  split at hne
  · rename_i hc
    refine ⟨if_pos hc, ?_⟩
    simp only [Bool.and_eq_true, amountsOKC, List.all_eq_true] at hc
    have := hc.2.1 a ha
    simp only [hd, Bool.not_true, Bool.false_or] at this
    exact this
  · exact absurd rfl hne

theorem blkList_nil (g : Game) (blk : List (Nat × Nat)) (a : Nat) (h : blockersOfA blk a = []) :
    blkListC g blk a = [] := by simp [blkListC, h]

/-- THEOREM (510.1c, through the damage step; the R100 fix): an attacker that was blocked
(509.1h: recorded at the declaration) and has no trample, all of whose blockers have been removed
from combat, assigns no combat damage beyond its blockers: every entry of the fight move's
damage from it to the player, planeswalker or battle it attacks is 0 -/
theorem blocked_gone_no_damage (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt)
    (asg : List (Nat × Tgt × Nat)) (e : Nat × Tgt × Nat) (he : e ∈ fightAsg g ds atk blk dfd asg)
    (ha : e.1 ∈ atk) (hd : ds.contains e.1 = true) (hb : blockersOfA blk e.1 = [])
    (hw : wasBlk g e.1 = true) (ht : (atkOf g e.1).trample = false) (hx : toExcessC dfd e = true) :
    e.2.2 = 0 := by
  have hne : fightAsg g ds atk blk dfd asg ≠ [] := by intro h; simp [h] at he
  obtain ⟨heq, hl⟩ := fight_split g ds atk blk dfd asg hne e.1 ha hd
  rw [heq] at he
  have hf : blkFlag g blk e.1 = true := by simp [blkFlag, hb, hw, ht]
  rw [blkList_nil g blk e.1 hb, hf] at hl
  have h0 := blocked_none_left _ _ hl
  have hle := le_sum_filter (fun e : Nat × Tgt × Nat => e.2.2) (fun x => x.1 == e.1 && excessAssignment blk dfd x) asg e he
    (by simp [excessAssignment_no_blocker blk dfd e hb, hx])
  simp only [Assign.total, assignOfC] at h0
  omega

/-- THEOREM (509.1h with 510.1c, through the damage step): such an attacker deals no combat
damage to the player it attacks, although no creature blocks it any more -/
theorem blocked_gone_no_player (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt)
    (asg : List (Nat × Tgt × Nat)) (a p n : Nat) (he : (a, .pl p, n) ∈ fightAsg g ds atk blk dfd asg)
    (ha : a ∈ atk) (hd : ds.contains a = true) (hb : blockersOfA blk a = [])
    (hw : wasBlk g a = true) (ht : (atkOf g a).trample = false) : n = 0 := by
  have hne : fightAsg g ds atk blk dfd asg ≠ [] := by intro h; simp [h] at he
  have hc : combatLegal atk blk dfd (a, .pl p, n) = true := by
    have h1 := he; unfold fightAsg at h1 hne; split at h1
    · rename_i hc; simp only [Bool.and_eq_true, List.all_eq_true] at hc; exact (hc.1 _ h1).2
    · simp at h1
  have hx : toExcessC dfd (a, .pl p, n) = true := by
    simp only [combatLegal, Bool.and_eq_true, beq_iff_eq] at hc; simp [toExcessC, hc.2]
  exact blocked_gone_no_damage g ds atk blk dfd asg (a, .pl p, n) he ha hd hb hw ht hx

/-- THEOREM (702.19d): a blocked attacker with trample with no creatures blocking it when damage
is assigned assigns ALL its damage to what it attacks (player, planeswalker or battle) -/
theorem trample_gone_all (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt)
    (asg : List (Nat × Tgt × Nat)) (hne : fightAsg g ds atk blk dfd asg ≠ []) (a : Nat)
    (ha : a ∈ atk) (hd : ds.contains a = true) (hb : blockersOfA blk a = [])
    (ht : (atkOf g a).trample = true) :
    ((asg.filter fun e => e.1 == a && toExcessC dfd e).map (·.2.2)).sum = (atkOf g a).power := by
  obtain ⟨_, hl⟩ := fight_split g ds atk blk dfd asg hne a ha hd
  have hf : blkFlag g blk a = false := by simp [blkFlag, hb, ht]
  rw [blkList_nil g blk a hb, hf] at hl
  have same : (fun e : Nat × Tgt × Nat => e.1 == a && excessAssignment blk dfd e) =
      (fun e => e.1 == a && toExcessC dfd e) := by
    funext e
    by_cases he : e.1 = a
    · have h := excessAssignment_no_blocker blk dfd e (by simpa [he] using hb)
      simp [h]
    · have no : (e.1 == a) = false := by simpa using he
      simp only [no, Bool.false_and]
  simpa only [assignOfC, same] using unblocked_all_to_player _ _ _ hl

/-! ## cost keywords: one record per kind -/

theorem ckCosts_mem (o : GO) (f p : Nat) (r : CostKw) (hm : (f, p) ∈ o.p.kwp) (ht : ckTable f = some r) :
    r.cost p ∈ ckCosts o r.kind := by
  unfold ckCosts; rw [List.mem_filterMap]; exact ⟨(f, p), hm, by simp [ht]⟩

/-- THEOREM (601.2b/601.2f, optional additional cost kind): for every rules record and object, a
cost keyword of kind opt on the object is offered by the cast input as an additional cost of
that card, after the card's own additional costs: some index j names exactly the keyword's cost -/
theorem opt_offered (R : Rules) (o : GO) (f p : Nat) (r : CostKw) (hm : (f, p) ∈ o.p.kwp)
    (ht : ckTable f = some r) (hk : r.kind = .opt) :
    ∃ j, (R.adds o.p.name).length ≤ j ∧ ((ckR R o).adds o.p.name)[j]? = some (r.cost p) ∧
      costChoiceOK (ckR R o) o.p.name none [j] = true := by
  have hmem := ckCosts_mem o f p r hm ht
  rw [hk] at hmem
  obtain ⟨k, hk', hkv⟩ := List.getElem_of_mem hmem
  refine ⟨(R.adds o.p.name).length + k, by omega, ?_, ?_⟩
  · simp [ckR, List.getElem?_append_right, hk', hkv]
  · let j := (R.adds o.p.name).length + k
    have offered : j < ((ckR R o).adds o.p.name).length := by
      simp [j, ckR, hk']
    have unique : ([j].filter fun index => !(ckR R o).repeatAdd o.p.name index).Nodup := by
      cases repeatable : (ckR R o).repeatAdd o.p.name j <;> simp [repeatable]
    change costChoiceOK (ckR R o) o.p.name none [j] = true
    simp [costChoiceOK, offered, unique]

/-- THEOREM (118.9/601.2b, alternative cost kind): an alt keyword is offered as an alternative cost
of the card, after its own alternative costs, and choosing it alone is a legal cost choice -/
theorem alt_offered (R : Rules) (o : GO) (f p : Nat) (r : CostKw) (hm : (f, p) ∈ o.p.kwp)
    (ht : ckTable f = some r) (hk : r.kind = .alt) :
    ∃ j, (R.alts o.p.name).length ≤ j ∧ ((ckR R o).alts o.p.name)[j]? = some (r.cost p) ∧
      costChoiceOK (ckR R o) o.p.name (some j) [] = true := by
  have hmem := ckCosts_mem o f p r hm ht
  rw [hk] at hmem
  obtain ⟨k, hk', hkv⟩ := List.getElem_of_mem hmem
  refine ⟨(R.alts o.p.name).length + k, by omega, ?_, ?_⟩
  · simp [ckR, List.getElem?_append_right, List.getElem?_append_left hk', hk', hkv]
  · simp [costChoiceOK, ckR]; omega

/-- THEOREM (601.2f, reduction kind): the reduction the cast input applies to a card (credFD, not
face down) is the card data's plus the object's reduction keywords' -/
theorem red_applied (R : Rules) (o : GO) (g : Game) (pl : Nat) :
    credFD (ckR R o) false g pl o.p.name = R.cred g pl o.p.name + ckRed g o pl := by
  simp [credFD, ckR]

/-- the reduction one kwp entry gives (the summand of ckRed) -/
def redOne (g : Game) (pl : Nat) (v : Nat × Nat) : Nat :=
  match ckTable v.1 with
  | some r => if r.kind = .red then r.red g pl v.2 else 0
  | none => 0

theorem ckRed_eq (g : Game) (o : GO) (pl : Nat) : ckRed g o pl = (o.p.kwp.map (redOne g pl)).sum := rfl

theorem redOne_und (g : Game) (pl p : Nat) : redOne g pl (ckUndaunted, p) = oppsIn g pl := by
  simp [redOne, ckTable, ckUndaunted, ckKicker, ckBuyback, ckEntwine, ckSquad, ckOffspring, ckReplicate,
    ckDash, ckEvoke, ckBlitz, ckOverload, ckBestow, ckEmerge, ckCleave, ckImpending, ckAwaken]

/-- THEOREM (702.125a): undaunted, through the cast input's reduction: for an object whose only
reduction keyword instances are k undaunted instances, the reduction the cast input applies
(credFD, see red_applied) gains {1} for each opponent per instance -/
theorem undaunted_red (g : Game) (pl : Nat) : ∀ (l : List (Nat × Nat)) (o : GO), o.p.kwp = l →
    (∀ v ∈ l, (∃ r, ckTable v.1 = some r ∧ r.kind = .red) → v.1 = ckUndaunted) →
    ckRed g o pl = (l.filter (·.1 == ckUndaunted)).length * oppsIn g pl := by
  intro l o ho h
  rw [ckRed_eq, ho]; clear ho
  induction l with
  | nil => simp
  | cons v l ih =>
    have ih := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases hv : v.1 = ckUndaunted
    · obtain ⟨f, p⟩ := v; simp only at hv; subst hv
      simp only [redOne_und, beq_self_eq_true, ite_true, List.length_cons, Nat.succ_mul]; omega
    · have hz : redOne g pl v = 0 := by
        unfold redOne
        cases hc : ckTable v.1 with
        | none => rfl
        | some r =>
          simp only
          by_cases hr : r.kind = .red
          · exact absurd (h v List.mem_cons_self ⟨r, hc, hr⟩) hv
          · simp [hr]
      have hv' : (v.1 == ckUndaunted) = false := by simp [hv]
      simp only [hv', Bool.false_eq_true, ite_false, hz]; omega

end CR.KwR100a
