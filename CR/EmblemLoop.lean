import CR.Emblem
import CR.TargetMask
import CR.SeatOKP1
/-!
# 114.1 "[player] gets an emblem" as an effect of the loop (R19)

R19 hub edit: the effect language `EffI` has a constructor `emblem pl`, run by `emblemG`. Before
R19 an emblem could only be made beside the loop (`Gm.getEmblem`, CR/Emblem); now a spell or
ability resolving in the loop can create one, and every whole-game invariant (validity, stack,
seats, frames, 608.2b masking, 614.6 replacement) was re-proved with the new case.

* 114.1/114.2/408.2  the loop's effect is exactly `Gm.getEmblem`: one new object in the command
         zone, owned and controlled by that player, fresh id (run_eq_getEmblem, run_new)
* 114.5  it is neither a card nor a permanent (run_not_card, run_not_on_bf)
* 114.3  no characteristics (Emblem.emblem_blank applies to it)
* nothing else changes: every old object stays, no event (HOLES-FILLED 63), players untouched
         (run_keeps)
* 115.1/608.2b  "you get an emblem" has no target: masking illegal targets never removes it
         (mask_keeps, not_acts)
* 110.2a/114.2  the player who gets it must be seated (seatOK_iff)
-/
namespace CR.EmblemLoop
open CR CR.Gm CR.GameValid

/-- 114.1: the loop's effect is the emblem creation of CR/Emblem -/
theorem run_eq_getEmblem (g : Game) (pl : Nat) : (EffI.emblem pl).run g = getEmblem g pl := rfl

theorem new_eq (pl id : Nat) : emblemNew pl id = emblemO pl id := rfl

/-- 114.2/408.2: the new object is in the command zone, owned and controlled by pl, with the next id -/
theorem run_new (g : Game) (pl : Nat) :
    emblemNew pl g.fresh ∈ ((EffI.emblem pl).run g).objs ∧ ((EffI.emblem pl).run g).fresh = g.fresh + 1 ∧
    (emblemNew pl g.fresh).zone = .command ∧ (emblemNew pl g.fresh).owner = pl ∧
    (emblemNew pl g.fresh).p.ctrl = pl ∧ (emblemNew pl g.fresh).p.id = g.fresh := by
  simp [EffI.run, emblemG, emblemNew]

/-- 114.5: not a card -/
theorem run_not_card (pl id : Nat) : CardWords.isCard (emblemNew pl id) = false := rfl

/-- 114.5/403.3: not a permanent (never on the battlefield) -/
theorem run_not_on_bf (pl id : Nat) : onBf (emblemNew pl id) = false := emblem_not_on_bf pl id

/-- nothing else changes: old objects kept, players and events untouched, one more object -/
theorem run_keeps (g : Game) (pl : Nat) :
    (∀ o ∈ g.objs, o ∈ ((EffI.emblem pl).run g).objs) ∧ ((EffI.emblem pl).run g).pls = g.pls ∧
    ((EffI.emblem pl).run g).evs = g.evs ∧
    ((EffI.emblem pl).run g).objs.length = g.objs.length + 1 :=
  getEmblem_keeps g pl

/-- the only new object is the emblem -/
theorem run_objs (g : Game) (pl : Nat) :
    ((EffI.emblem pl).run g).objs = g.objs ++ [emblemNew pl g.fresh] := rfl

/-- 608.2b: masking illegal targets never removes an emblem instruction (it has no target) -/
theorem mask_keeps (ok okP : Nat → Bool) (pl : Nat) : (EffI.emblem pl).mask ok okP = .emblem pl := rfl

/-- 115.1: it acts on no object or player as a target -/
theorem not_acts (pl : Nat) (t : Tgt) : ¬ (EffI.emblem pl).Acts t := by
  simp [EffI.Acts]

/-- 614.6: no zone replacement rewrites it -/
theorem replZ_keeps (f : Nat → Zone → Zone) (pl : Nat) : (EffI.emblem pl).replZ f = .emblem pl := rfl

/-- the effect is seat-correct exactly when the player is seated -/
theorem seatOK_iff (n pl : Nat) : (EffI.emblem pl).seatOK n ↔ pl < n := Iff.rfl

/-- n emblems by a sequence of n instructions = n new objects (a player may have any number) -/
def many (pl : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | n + 1 => .seq (.emblem pl) (many pl n)

theorem many_count (pl : Nat) : ∀ n (g : Game),
    ((many pl n).run g).objs.length = g.objs.length + n ∧ ((many pl n).run g).fresh = g.fresh + n
  | 0, g => ⟨rfl, rfl⟩
  | n + 1, g => by
    obtain ⟨h1, h2⟩ := many_count pl n (emblemG g pl)
    refine ⟨?_, ?_⟩
    · show ((many pl n).run (emblemG g pl)).objs.length = _
      rw [h1]; simp [emblemG]; omega
    · show ((many pl n).run (emblemG g pl)).fresh = _
      rw [h2]; simp [emblemG]; omega

end CR.EmblemLoop
