import CR.GameDamage
import CR.AttackTgt
/-!
# 510.1a with per-attacker targets (802.3 multiplayer)
An unblocked attacker's player damage goes to the player IT attacks (`tgtOf`), not one shared
defending player. With every attacker on the same player dp this is exactly `entryOK fb dp`.
-/
namespace CR.Gm
open CR

def entryOKT (fb : FB) (d : List (Nat × ATgt)) : Nat × Tgt × Nat → Bool
  | (s, .pl p, _) => fb.fa.attackers.contains s && CR.tgtOf d s == some (ATgt.pl p)
  | (s, .obj t, _) =>
    (fb.fa.attackers.contains s && (blockersFor fb s).contains t) || fb.blocks.contains (s, t)

/-- two-player case: everyone attacks dp => the multiplayer check is the old one -/
theorem entryOKT_single (fb : FB) (dp : Nat) (d : List (Nat × ATgt))
    (hd : ∀ s, s ∈ fb.fa.attackers → CR.tgtOf d s = some (ATgt.pl dp)) (e : Nat × Tgt × Nat) :
    entryOKT fb d e = entryOK fb dp e := by
  obtain ⟨s, t, n⟩ := e
  cases t with
  | obj _ => rfl
  | pl p =>
    simp only [entryOKT, entryOK]
    by_cases hs : fb.fa.attackers.contains s = true
    · have := hd s (by simpa using hs)
      simp only [hs, this, Bool.true_and]; by_cases e : p = dp; · subst e; simp
      · have e2 : dp ≠ p := fun h => e h.symm; rw [beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr (fun h => e2 (ATgt.pl.inj (Option.some.inj h)))]
    · simp only [hs, Bool.false_and]

/-- player damage only ever goes to the attacker's declared target -/
theorem entryOKT_pl (fb : FB) (d : List (Nat × ATgt)) (s p n : Nat)
    (h : entryOKT fb d (s, .pl p, n) = true) : CR.tgtOf d s = some (ATgt.pl p) := by
  simp [entryOKT] at h; exact h.2

/-- 510.1a: an unblocked attacker attacking a planeswalker or battle deals its damage to it -/
def hitsObj (d : List (Nat × ATgt)) (s t : Nat) : Bool :=
  CR.tgtOf d s == some (ATgt.pw t) || CR.tgtOf d s == some (ATgt.battle t)

def entryOKP (fb : FB) (d : List (Nat × ATgt)) (e : Nat × Tgt × Nat) : Bool :=
  entryOKT fb d e || match e with
    | (s, .obj t, _) => fb.fa.attackers.contains s && (blockersFor fb s).isEmpty && hitsObj d s t
    | _ => false

/-- only players attacked => nothing new allowed -/
theorem entryOKP_players (fb : FB) (d : List (Nat × ATgt)) (hp : ∀ s t, hitsObj d s t = false) (e : Nat × Tgt × Nat) :
    entryOKP fb d e = entryOKT fb d e := by
  obtain ⟨s, t, n⟩ := e; cases t <;> simp [entryOKP, hp]

/-- a blocked attacker never hits the planeswalker/battle it attacked (no trample here) -/
theorem blocked_no_obj (fb : FB) (d : List (Nat × ATgt)) (s t n : Nat) (hb : (blockersFor fb s).isEmpty = false)
    (ht : ¬ (blockersFor fb s).contains t) (hn : fb.blocks.contains (s, t) = false) :
    entryOKP fb d (s, .obj t, n) = false := by
  simp [entryOKP, entryOKT, hb] at *; exact ⟨fun _ => ht, hn⟩

/-- 702.19c: a blocked trampler attacking a planeswalker/battle assigns its excess to that
permanent (the excess slot of Combat.Assign); `tr s` = attacker s has trample -/
def entryOKX (fb : FB) (d : List (Nat × ATgt)) (tr : Nat → Bool) (e : Nat × Tgt × Nat) : Bool :=
  entryOKP fb d e || match e with
    | (s, .obj t, _) => fb.fa.attackers.contains s && tr s && hitsObj d s t
    | _ => false

/-- without trample nothing new is allowed (702.19c needs trample) -/
theorem entryOKX_no_trample (fb : FB) (d : List (Nat × ATgt)) (tr : Nat → Bool) (s : Nat) (t : Tgt) (n : Nat)
    (h : tr s = false) : entryOKX fb d tr (s, t, n) = entryOKP fb d (s, t, n) := by
  cases t <;> simp [entryOKX, h]

/-- excess never goes to a player when the trampler attacked a planeswalker/battle -/
theorem trample_pw_not_player (fb : FB) (d : List (Nat × ATgt)) (tr : Nat → Bool) (s t p n : Nat)
    (hw : CR.tgtOf d s = some (ATgt.pw t)) : entryOKX fb d tr (s, .pl p, n) = false := by
  simp [entryOKX, entryOKP, entryOKT, hw]

/-- the excess slot of an assignment: damage to the attacked player OR attacked planeswalker/battle -/
def toExcess (d : List (Nat × ATgt)) (e : Nat × Tgt × Nat) : Bool :=
  match e.2.1 with | .pl _ => true | .obj t => hitsObj d e.1 t

def assignOfX (g : Game) (fb : FB) (d : List (Nat × ATgt)) (asg : List (Nat × Tgt × Nat)) (a : Nat) : CR.Assign :=
  ⟨(assignOf g fb asg a).toBlockers,
   ((asg.filter fun e => e.1 == a && toExcess d e).map (·.2.2)).sum⟩

/-- only players attacked => the excess slot is the old player slot -/
theorem assignOfX_players (g : Game) (fb : FB) (d : List (Nat × ATgt)) (asg : List (Nat × Tgt × Nat)) (a : Nat)
    (hp : ∀ s t, hitsObj d s t = false) : assignOfX g fb d asg a = assignOf g fb asg a := by
  have : ∀ e : Nat × Tgt × Nat, toExcess d e = toPl e := by
    intro ⟨s, t, n⟩; cases t <;> simp [toExcess, toPl, hp]
  simp only [assignOfX, assignOf, this]

def amountsOKX (g : Game) (fb : FB) (d : List (Nat × ATgt)) (asg : List (Nat × Tgt × Nat)) : Bool :=
  fb.fa.attackers.all fun a => CR.legal (atkOf g a) (blkList g fb a) (!(blockersFor fb a).isEmpty) (assignOfX g fb d asg a)

/-- 510.1 multiplayer: each entry goes where its attacker attacks, amounts by Combat.legal -/
def asgOKX (g : Game) (fb : FB) (d : List (Nat × ATgt)) (asg : List (Nat × Tgt × Nat)) : Bool :=
  asg.all (entryOKX fb d fun a => (atkOf g a).trample) && amountsOKX g fb d asg

/-- two-player game (every attacker on dp, no planeswalker/battle attacked): same as asgOK -/
theorem asgOKX_single (g : Game) (fb : FB) (dp : Nat) (d : List (Nat × ATgt)) (asg : List (Nat × Tgt × Nat))
    (hd : ∀ s, s ∈ fb.fa.attackers → CR.tgtOf d s = some (ATgt.pl dp)) (hp : ∀ s t, hitsObj d s t = false) :
    asgOKX g fb d asg = asgOK g fb dp asg := by
  have he : ∀ e, entryOKX fb d (fun a => (atkOf g a).trample) e = entryOK fb dp e := by
    intro ⟨s, t, n⟩
    have : entryOKX fb d (fun a => (atkOf g a).trample) (s, t, n) = entryOKT fb d (s, t, n) := by
      cases t <;> simp [entryOKX, entryOKP, hp]
    rw [this, entryOKT_single fb dp d hd]
  have hf := funext he
  simp only [asgOKX, asgOK, amountsOKX, amountsOK, hf, assignOfX_players g fb d asg _ hp]

/-- 510.2 multiplayer damage step: same dealing, gated by the per-target check -/
def dealX (d : List (Nat × ATgt)) (fd : FD) (asg : List (Nat × Tgt × Nat)) : FD :=
  if canDeal fd && asgOKX fd.fb.fa.fs.ps.s.g fd.fb d asg then { setG fd (damageStep fd.fb.fa.fs.ps.s.g (dealers fd.fb) asg) with dealt := true }
  else fd

theorem dealX_single (dp : Nat) (d : List (Nat × ATgt)) (fd : FD) (asg : List (Nat × Tgt × Nat))
    (hd : ∀ s, s ∈ fd.fb.fa.attackers → CR.tgtOf d s = some (ATgt.pl dp)) (hp : ∀ s t, hitsObj d s t = false) :
    dealX d fd asg = deal dp fd asg := by
  simp only [dealX, deal, asgOKX_single _ fd.fb dp d asg hd hp]

/-- 510.1a multiplayer: player damage only to the player that attacker attacked -/
theorem dealX_player_target (g : Game) (fb : FB) (d : List (Nat × ATgt)) (asg : List (Nat × Tgt × Nat))
    (h : asgOKX g fb d asg = true) (s p n : Nat) (hm : (s, Tgt.pl p, n) ∈ asg) :
    CR.tgtOf d s = some (ATgt.pl p) := by
  simp only [asgOKX, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 _ hm
  simp only [entryOKX, entryOKP, Bool.or_false] at this
  exact entryOKT_pl fb d s p n (by simpa using this)
end CR.Gm
