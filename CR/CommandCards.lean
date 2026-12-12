import CR.GameCast
/-!
# 311.2/312.2/313.2/314.2/315.3 nontraditional cards stay in the command zone, not permanents,
# not cast; on the real Game (R20)

What the Game can say today (command-zone objects exist: emblems, R19 EmblemLoop):
* a command-zone object is no permanent: it is not on the battlefield and the SBA view of the
  battlefield (bfView) never contains it (cmd_not_bf, bfView_from_bf)
* the loop's casting (findCast, 601.3) never picks a command-zone object unless an effect has
  given that player permission to cast exactly that object (cast_cmd_needs_permission); with no
  permission naming it, a vanguard/scheme/plane/conspiracy card is never cast (cmd_never_cast).
NOT expressible (GAPS 312): "can't be cast even with a permission" and "if it would leave the
command zone, it remains" (313.2/315.3) need the card type (plane/phenomenon/vanguard/scheme/
conspiracy) on GO; planar controller / planar deck (901), scheme deck (904) have no Game fields.
-/
namespace CR.CommandCards
open CR CR.Gm

theorem cmd_not_bf (o : GO) (h : o.zone = .command) : onBf o = false := by
  simp [onBf, h]

/-- every permanent the SBA view sees comes from a battlefield object -/
theorem bfView_from_bf (g : Game) (p : SB.Perm) (h : p ∈ (bfView g).bf) :
    ∃ o ∈ g.objs, onBf o = true ∧ o.p = p := by
  simp only [bfView, bfViewB, List.mem_map, List.mem_filter] at h
  obtain ⟨o, ⟨ho, hb⟩, rfl⟩ := h; exact ⟨o, ho, hb, rfl⟩

/-- 313.2/314.2/315.3 (no permanents): a command-zone object is not in the battlefield view -/
theorem cmd_not_in_view (g : Game) (o : GO) (hz : o.zone = .command) (hu : ∀ x ∈ g.objs, x.p.id = o.p.id → x = o) :
    o.p ∉ (bfView g).bf := by
  intro h; obtain ⟨x, hx, hb, he⟩ := bfView_from_bf g o.p h
  have := hu x hx (by rw [he]); subst this; rw [cmd_not_bf x hz] at hb; cases hb

/-- 601.3: casting reaches a command-zone object only through a permission naming it -/
theorem cast_cmd_needs_permission (g : Game) (pl i : Nat) (o : GO) (h : findCast g pl i = some o)
    (hz : o.zone = .command) : freeFor g pl i = true := by
  unfold findCast at h; split at h
  · rename_i ho; cases h
    have hp := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hp; rw [hp.1.2] at hz; cases hz
  · split at h
    · rename_i hf; cases h
      unfold findFree at hf; split at hf
      · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1
      · cases hf
    · split at h
      · rename_i hl; cases h
        have := (findLast_spec g pl i o hl).2.2; rw [this] at hz; cases hz
      · have := (findGyc_spec g pl i o h).2.2.1; rw [this] at hz; cases hz

/-- with no cast permission for it, a command-zone card is never cast by the loop -/
theorem cmd_never_cast (g : Game) (pl i : Nat) (o : GO) (hf : freeFor g pl i = false) (hz : o.zone = .command) :
    findCast g pl i ≠ some o := by
  intro h; rw [cast_cmd_needs_permission g pl i o h hz] at hf; cases hf

end CR.CommandCards
