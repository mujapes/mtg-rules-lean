import CR.GameValidStackP7
/-!
# W1c K16: the battle's protector on the machine (GameValidStackP7.protNow, currentBattleProtector, read by defOf)

The loop reads a battle's protector through `defOf` (attack legality 508.1b, the defending player of an
attack on a battle, blocking 310.9c): `protNow` = the designated protector (CC.prot) while that player
can be its protector, else the player its controller chooses now (704.5x/704.5y; first appropriate
player in seat order). Quantified over every game, protector store and battle.
-/
namespace CR.CovW1c_K16
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem pick_ok (g : Game) (b p : Nat) (h : protPick g b = some p) : protOK g b p = true := by
  unfold protPick chooseBattleProtector at h
  split at h
  · cases h
  · rename_i c cs hl
    cases h
    have hm : (c :: cs).getD (g.picks (((permOf g b).map (·.ctrl)).getD 0, pKey + b)) c ∈ c :: cs := by
      rw [List.getD_eq_getElem?_getD]
      cases he : (c :: cs)[g.picks (((permOf g b).map (·.ctrl)).getD 0, pKey + b)]? with
      | none => simp
      | some x => simpa using List.mem_of_getElem? he
    change protOK g b ((c :: cs).getD (g.picks (((permOf g b).map (·.ctrl)).getD 0, pKey + b)) c) = true
    generalize (c :: cs).getD (g.picks (((permOf g b).map (·.ctrl)).getD 0, pKey + b)) c = x at hm ⊢
    rw [← hl] at hm
    exact (List.mem_filter.mp hm).2

/-- SCHEMA (704.5x, 704.5y, 310.12a): whenever the battle has a protector as the loop reads it, that
player can be its protector: in the game, an opponent of a Siege's controller, the controller of a
battle with no battle type -/
theorem protNow_ok (g : Game) (prot : Nat → Option Nat) (b p : Nat) (h : protNow g prot b = some p) :
    protOK g b p = true := by
  unfold protNow currentBattleProtector at h
  split at h
  · split at h
    · cases h; assumption
    · split at h
      · cases h
      · exact pick_ok g b p h
  · split at h
    · cases h
    · exact pick_ok g b p h

/-- SCHEMA (310.9f, 704.5y): a designated protector who can still be the protector stays the protector -/
theorem protNow_keep (g : Game) (prot : Nat → Option Nat) (b p : Nat) (hd : prot b = some p)
    (hok : protOK g b p = true) : protNow g prot b = some p := by
  simp [protNow, currentBattleProtector, hd, hok]

/-- 310.9e: the attack-target reader retrieves the player who
actually received the battle's protector designation. -/
theorem recorded_protector_defends (g : Game) (battle player : Nat)
    (allowed : protOK (setBattleProtector g battle player) battle player = true) :
    let recorded := setBattleProtector g battle player
    defOf recorded (recordedBattleProtector recorded) (.battle battle) = some player := by
  exact protNow_keep _ _ _ _ (recordedBattleProtector_set g battle player) allowed

theorem find_range_some (n : Nat) (f : Nat → Bool) (p : Nat) (hp : p < n) (hf : f p = true) :
    ((List.range n).find? f).isSome = true := by
  rw [Option.isSome_iff_exists]
  cases h : (List.range n).find? f with
  | some x => exact ⟨x, rfl⟩
  | none => rw [List.find?_eq_none] at h; exact absurd hf (h p (List.mem_range.mpr hp))

/-- SCHEMA (310.9, 704.5x/704.5y): a battle for which some player in the game can be the protector
always has a protector (none designated, or one who can't be: the controller chooses one) -/
theorem protNow_exists (g : Game) (prot : Nat → Option Nat) (b p : Nat) (hp : p < g.pls.length)
    (hok : protOK g b p = true) (hna : (allAttackedBattleIds g).contains b = false) : (protNow g prot b).isSome = true := by
  unfold protNow currentBattleProtector
  have hpick : (protPick g b).isSome = true := by
    have hm : p ∈ (List.range g.pls.length).filter (protOK g b) := List.mem_filter.mpr ⟨List.mem_range.mpr hp, hok⟩
    unfold protPick chooseBattleProtector; split
    · rename_i hl; rw [hl] at hm; simp at hm
    · rfl
  split
  · split
    · rfl
    · rw [if_neg (by simpa using hna)]; exact hpick
  · rw [if_neg (by simpa using hna)]; exact hpick

/-- 310.9: an unattacked battle with an eligible player has a single
protector in the live combat reader, and that player is eligible. -/
theorem eligible_protector (g : Game) (prot : Nat → Option Nat) (battle candidate : Nat)
    (seated : candidate < g.pls.length) (allowed : protOK g battle candidate = true)
    (unattacked : (allAttackedBattleIds g).contains battle = false) :
    ∃ player, defOf g prot (.battle battle) = some player ∧ protOK g battle player = true := by
  obtain ⟨player, found⟩ := Option.isSome_iff_exists.mp
    (protNow_exists g prot battle candidate seated allowed unattacked)
  exact ⟨player, found, protNow_ok g prot battle player found⟩

/-- SCHEMA (310.12a, 704.5y): the protector of a Siege is an opponent of its controller, in the game -/
theorem siege_opponent (g : Game) (prot : Nat → Option Nat) (b p : Nat) (q : SB.Perm)
    (hq : permOf g b = some q) (hs : q.siege = true) (h : protNow g prot b = some p) :
    opposingTeam g q.ctrl p = true ∧ liveP g p = true := by
  have := protNow_ok g prot b p h
  simp only [protOK_spec, hq, Option.all_some, hs, if_true, Bool.and_eq_true] at this
  exact ⟨this.2, this.1⟩

/-- SCHEMA (704.5x, no battle type): the protector of a battle with no battle type is its controller -/
theorem untyped_controller (g : Game) (prot : Nat → Option Nat) (b p : Nat) (q : SB.Perm)
    (hq : permOf g b = some q) (hs : q.siege = false) (hn : q.battleNS = true) (h : protNow g prot b = some p) :
    p = q.ctrl := by
  have := protNow_ok g prot b p h
  simp only [protOK_spec, hq, Option.all_some, hs, hn, Bool.false_eq_true, if_false, if_true, Bool.and_eq_true, beq_iff_eq] at this
  exact this.2.symm

/-- SCHEMA (310.9g): a protector does not change when the permanent stops being a battle (or it is no
longer on the battlefield), as long as that player is in the game -/
theorem not_battle_keeps (g : Game) (prot : Nat → Option Nat) (b p : Nat) (hd : prot b = some p)
    (hl : liveP g p = true) (hnb : ∀ q, permOf g b = some q → q.siege = false ∧ q.battleNS = false) :
    protNow g prot b = some p := by
  apply protNow_keep g prot b p hd
  simp only [protOK_spec, hl, Bool.true_and]
  cases hq : permOf g b with
  | none => rfl
  | some q => obtain ⟨h1, h2⟩ := hnb q hq; simp [h1, h2]

/-- SCHEMA (508.1b, 310.9e/310.9d): a battle can be attacked exactly when its protector
(as of now) is a live opponent in a seat at the table -/
theorem attack_battle_iff (g : Game) (prot : Nat → Option Nat) (n ap i : Nat) :
    atkTgtOK g prot n ap (.battle i) = true ↔
      (permOf g i).any (·.hasType SB.CT.battle) = true ∧ ∃ d, protNow g prot i = some d ∧ opposingTeam g ap d = true ∧ liveP g d = true ∧ d < n := by
  simp only [atkTgtOK, defOf, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, and_assoc]

end CR.CovW1c_K16

/-! ## R12 (310.11): the protector waits while the battle is being attacked -/
namespace CR.CovW1c_K16
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (310.11, 704.5x/y): while a battle is being attacked, a protector who can no longer be its protector
is not replaced: the battle has no protector until combat ends -/
theorem protNow_waits (g : Game) (prot : Nat → Option Nat) (b p : Nat) (hd : prot b = some p)
    (hn : protOK g b p = false) (ha : (allAttackedBattleIds g).contains b = true) : protNow g prot b = none := by
  have ha2 : b ∈ allAttackedBattleIds g := by simpa using ha
  simp [protNow, currentBattleProtector, hd, hn, ha2]

/-- THEOREM (310.11): a Siege that is being attacked is not put into the graveyard for lack of a protector -/
theorem attacked_siege_waits (V : SB.G) (o : SB.Perm) (ha : V.atkB.contains o.id = true) :
    (o.siege && !SB.hasOpp V o.ctrl && !V.atkB.contains o.id) = false := by
  have ha2 : o.id ∈ V.atkB := by simpa using ha
  simp [ha2]

/-- 310.9a/704.5x: the live controller is the unique appropriate protector
of an unattacked battle with no battle subtype. -/
theorem repair_untyped_battle (g : Game) (prot : Nat → Option Nat) (b : Nat) (p : SB.Perm)
    (ho : permOf g b = some p) (hs : p.siege = false) (hb : p.battleNS = true)
    (hl : liveP g p.ctrl = true) (hn : p.ctrl < g.pls.length)
    (ha : (allAttackedBattleIds g).contains b = false) :
    repairProtector g prot b = some p.ctrl := by
  have htype : p.hasType SB.CT.battle = true := by
    simp [SB.Perm.hasType, SB.CT.battle, SB.CT.creature, SB.CT.planeswalker, hs, hb]
  have hc : protOK g b p.ctrl = true := by simp [protOK_spec, ho, hs, hb, hl]
  have hsome := protNow_exists g prot b p.ctrl hn hc ha
  have hnot : b ∉ allAttackedBattleIds g := by simpa using ha
  rw [show repairProtector g prot b = protNow g prot b by simp [repairProtector, ho, htype, hs, hnot]]
  cases he : protNow g prot b with
  | none => simp [he] at hsome
  | some player =>
    have hok := protNow_ok g prot b player he
    have hctrl : p.ctrl = player := by
      simp only [protOK_spec, ho, Option.all_some, hs, Bool.false_eq_true, ite_false, hb, ite_true, Bool.and_eq_true,
        beq_iff_eq] at hok
      exact hok.2
    rw [hctrl]

end CR.CovW1c_K16

namespace CR.CovW1c_K16
open CR CR.Gm CR.GameValidStack

private theorem tvl_live (g : Game) (k i : Nat) (ps : List SB.Pl) :
    ((tvl g k ps)[i]?).any (!·.lost) = (ps[i]?).any (!·.lost) := by
  induction ps generalizing k i with
  | nil => simp [tvl]
  | cons p ps ih =>
    cases i with
    | zero => simp [tvl, tv]
    | succ i => simpa only [tvl, List.getElem?_cons_succ] using ih (k + 1) i

private theorem evl_live (g : Game) (k i : Nat) (ps : List SB.Pl) :
    ((evl g k ps)[i]?).any (!·.lost) = (ps[i]?).any (!·.lost) := by
  induction ps generalizing k i with
  | nil => simp [evl]
  | cons p ps ih =>
    cases i with
    | zero => simp [evl, ev]
    | succ i => simpa only [evl, List.getElem?_cons_succ] using ih (k + 1) i

/-- 310.11, 310.12a and 704.5x: the SBA check and the protector selector
agree on whether a live Siege protector exists. -/
theorem siege_has_protector (g : Game) (b : Nat) (p : SB.Perm)
    (hp : permOf g b = some p) (hs : p.siege = true) :
    SB.hasOpp (bfView g) p.ctrl = (List.range g.pls.length).any (protOK g b) := by
  have empLength (k : Nat) (ps : List SB.Pl) : (evl g k ps).length = ps.length := by
    induction ps generalizing k with
    | nil => rfl
    | cons p ps ih => simp [evl, ih]
  have len : (plView g).length = g.pls.length := by
    unfold plView
    split <;> (try split) <;> simp [tvl_length, empLength]
  have live (i : Nat) : ((plView g)[i]?).any (!·.lost) = liveP g i := by
    unfold plView liveP
    split <;> (try split) <;> simp [tvl_live, evl_live]
  change ((List.range (plView g).length).any
    (fun i => opposingTeam g p.ctrl i && ((plView g)[i]?).any (!·.lost))) = _
  simp only [len, live]
  congr 1
  funext i
  simp [protOK_spec, hp, hs, Bool.and_comm]

end CR.CovW1c_K16
