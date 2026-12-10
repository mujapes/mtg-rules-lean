import CR.GameValidP3
/-!
# 701.4 behold (R23)

* 701.4a "behold a [quality]": reveal a card with the quality from your hand, or choose a
  permanent with it you control. `beholdable g pl q i` checks a choice i; `beholdOK` = some choice
  exists (an instruction the player can follow).
* 701.4b "if a [quality] was beheld" reads the quality AT THE TIME of the action: `beheld` records
  the answer as a Bool when the player beholds; later changes of the object or the game do not
  change the record (it is stored as a value by the caller).
The quality is any predicate on objects (card data); no card names.
-/
namespace CR.Behold
open CR CR.Gm

/-- 701.4a: object i is a legal thing for pl to behold -/
def beholdable (g : Game) (pl : Nat) (q : GO → Bool) (i : Nat) : Bool :=
  g.objs.any fun o => o.p.id == i && q o &&
    ((o.zone == .hand && o.owner == pl) || (o.zone == .battlefield && o.p.ctrl == pl))

def beholdOK (g : Game) (pl : Nat) (q : GO → Bool) : Bool :=
  g.objs.any fun o => q o && ((o.zone == .hand && o.owner == pl) || (o.zone == .battlefield && o.p.ctrl == pl))

/-- 701.4b: the record made when pl beholds object i -/
def beheld (g : Game) (pl : Nat) (q : GO → Bool) (i : Nat) : Bool := beholdable g pl q i

/-- 701.4a: a card in another player's hand, or a permanent pl doesn't control, can't be beheld -/
theorem not_others (g : Game) (pl : Nat) (q : GO → Bool) (i : Nat)
    (h : ∀ o ∈ g.objs, o.p.id = i → (o.zone = .hand → o.owner ≠ pl) ∧ (o.zone = .battlefield → o.p.ctrl ≠ pl)) :
    beholdable g pl q i = false := by
  unfold beholdable; rw [List.any_eq_false]; intro o ho hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨hi, _⟩, hz⟩ := hx
  have := h o ho hi
  rcases hz with ⟨hz, ho'⟩ | ⟨hz, hc⟩
  · exact this.1 hz ho'
  · exact this.2 hz hc

/-- 701.4a: a legal choice means the instruction can be followed -/
theorem ok_of_beholdable (g : Game) (pl : Nat) (q : GO → Bool) (i : Nat) (h : beholdable g pl q i = true) :
    beholdOK g pl q = true := by
  unfold beholdable at h; unfold beholdOK
  obtain ⟨o, ho, hx⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hx
  exact List.any_eq_true.mpr ⟨o, ho, by simp only [Bool.and_eq_true]; exact ⟨hx.1.2, hx.2⟩⟩

/-- 701.4b: nothing with the quality, nothing beheld -/
theorem none_quality (g : Game) (pl : Nat) (q : GO → Bool) (i : Nat) (h : ∀ o ∈ g.objs, q o = false) :
    beheld g pl q i = false := by
  unfold beheld beholdable; rw [List.any_eq_false]; intro o ho hx
  simp [h o ho] at hx

end CR.Behold
