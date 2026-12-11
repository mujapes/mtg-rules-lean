import CR.Keywords
import CR.SeatOK
/-!
# 702.46 soulshift on the loop (R27)

702.46a "Soulshift N" = "When this permanent is put into a graveyard from the battlefield, you may
return target Spirit card with mana value N or less from your graveyard to your hand."
* the trigger is the general dies-pattern (a zone event battlefield -> graveyard of this object),
  so the loop's SBA round collects it (GameWin.death_trigger_waits): `pat`, soulshift_waits;
  603.10a look-back: it fires from the state before the move (pat_dies)
* the target rule: a Spirit card (card data `spirit`), mana value (card data `mv`) at most N, in
  the graveyard of the ability's controller (owner = controller, 404.1): `legalSS`; every other
  object, any player target: illegal (legalSS_sound, legalSS_of, legalSS_player)
* 702.46b several instances trigger separately (one pattern per instance in `abil o`, the k-th
  instance gives stack key 2k+2, as every triggered ability)
* the effect returns the target to its owner's hand: `eff t = EffI.move t .hand`; "you may"
  is the controller's 608.2d choice of the effect (card data)
-/
namespace CR.SoulshiftLoop
open CR CR.SB CR.Gm CR.GameValid CR.GameValidStack

def pat : GPat := fun o ev => match ev with
  | .zone old _ .battlefield .graveyard => old == o.p.id
  | _ => false

theorem pat_dies (o : GO) (n : Nat) : pat o (.zone o.p.id n .battlefield .graveyard) = true := by
  simp [pat]

theorem pat_other (o : GO) (a n : Nat) (h : a ≠ o.p.id) : pat o (.zone a n .battlefield .graveyard) = false := by
  simp [pat, h]

/-- leaving for exile (or any other zone) is no soulshift trigger -/
theorem pat_exile (o : GO) (n : Nat) : pat o (.zone o.p.id n .battlefield .exile) = false := rfl

/-- THEOREM (702.46a + 704.5g/603.10a): a creature with soulshift (instance k) that dies in an SBA
round has its soulshift trigger waiting after that round -/
theorem soulshift_waits (abil : GO → List GPat) (s : WG) (o : GO) (k : Nat)
    (ho : o ∈ s.g.objs) (hb : onBf o = true) (hd : dies (bfView s.g) o.p = true)
    (hk : (abil o)[k]? = some pat) (hdz : dieZ o = .graveyard) (hfd : s.g.down.any (·.1 == o.p.id) = false)
    (h1 : s.wonce (o.p.id, 2 * k + 2) = false) (hif : s.wif (o.p.id, 2 * k + 2) (step s.g) = true) (hrg : o.rgn = []) (hla : lostAll s.g o.p.id = false) :
    ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ (wstep abil s).pend :=
  death_trigger_waits abil s o k pat ho hb hd hk (pat_dies o) hdz hfd h1 hif hrg hla

/-- 702.46a target: a Spirit card with mana value ≤ n in player pl's graveyard -/
def legalSS (spirit : GO → Bool) (mv : GO → Nat) (n pl : Nat) : Game → Tgt → Bool := fun g t =>
  match t with
  | .obj i => g.objs.any fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl && spirit o && decide (mv o ≤ n)
  | .pl _ => false

theorem legalSS_player (spirit mv n pl) (g : Game) (q : Nat) : legalSS spirit mv n pl g (.pl q) = false := rfl

/-- every legal target is a Spirit card of mana value ≤ n in pl's graveyard -/
theorem legalSS_sound (spirit mv n pl) (g : Game) (i : Nat) (h : legalSS spirit mv n pl g (.obj i) = true) :
    ∃ o ∈ g.objs, o.p.id = i ∧ o.zone = .graveyard ∧ o.owner = pl ∧ spirit o = true ∧ mv o ≤ n := by
  simp only [legalSS, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨o, ho, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h
  exact ⟨o, ho, h1, h2, h3, h4, h5⟩

/-- such a card is a legal target -/
theorem legalSS_of (spirit mv n pl) (g : Game) (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .graveyard)
    (hw : o.owner = pl) (hs : spirit o = true) (hm : mv o ≤ n) : legalSS spirit mv n pl g (.obj o.p.id) = true := by
  simp only [legalSS, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨o, ho, ⟨⟨⟨⟨rfl, hz⟩, hw⟩, hs⟩, hm⟩⟩

/-- the effect: return the target card to its owner's hand -/
def eff (t : Nat) : EffI := .move t .hand

end CR.SoulshiftLoop
