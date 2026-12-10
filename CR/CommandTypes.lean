import CR.Emblem
import CR.CommandCards
/-!
# Emblems are not cards; nontraditional cards are never cast (R86, GAPS 306/312/351b)

* 114.5/108.2: an emblem is not a card: the object `getEmblem` creates has kind `.emblem` and
  `isCard` false (emblemO_not_card, getEmblem_not_card), on the real Game (GO.emblem).
* 313.2/314.2/315.3 (and 311.2/312.2 for planes/phenomena): a plane, phenomenon, scheme, vanguard or
  conspiracy (Perm.nontrad, card-type bits CT.plane..CT.conspiracy) is never cast from the command
  zone, even when an effect gives a permission naming it (nontrad_never_cast; the loop's findFree
  refuses a permission whose id names a nontraditional object).
* 613.7m (GAPS 351b): the 303.7 Role rule's timestamp tie (ts, id) only ever compares two Roles with
  the same controller, so the APNAP key would be equal there (role_tie_same_ctrl).
-/
namespace CR.CommandTypes
open CR CR.Gm CR.SB

/-- 114.5/108.2: an emblem is not a card -/
theorem emblemO_not_card (pl id : Nat) :
    CardWords.isCard (emblemO pl id) = false ∧ CardWords.kind (emblemO pl id) = .emblem := by
  simp [CardWords.isCard, CardWords.kind, emblemO]

/-- 114.5/108.2: the object a player gets as an emblem is in the command zone and is not a card -/
theorem getEmblem_not_card (g : Game) (pl : Nat) :
    ∃ o ∈ (getEmblem g pl).objs, o.p.id = g.fresh ∧ o.zone = .command ∧ CardWords.isCard o = false :=
  ⟨emblemO pl g.fresh, by simp [getEmblem], by simp [emblemO, emblemP], rfl, (emblemO_not_card _ _).1⟩

/-- 313.2/314.2/315.3: a nontraditional card in the command zone is never cast, with or without
a permission naming it -/
theorem nontrad_never_cast (g : Game) (pl i : Nat) (o : GO) (hn : o.p.nontrad = true)
    (hz : o.zone = .command) : findCast g pl i ≠ some o := by
  intro h
  unfold findCast at h; split at h
  · rename_i ho; cases h
    have hp := List.find?_some ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hp; rw [hp.1.2] at hz; cases hz
  · split at h
    · rename_i hf; cases h
      unfold findFree at hf; split at hf
      · rename_i hc
        have hm := List.mem_of_find?_eq_some hf; have hp := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hc
        have := hc.2 o hm; simp [hp.1.1, hn] at this
      · cases hf
    · split at h
      · rename_i hl; cases h
        have := (findLast_spec g pl i o hl).2.2; rw [this] at hz; cases hz
      · have := (findGyc_spec g pl i o h).2.2.1; rw [this] at hz; cases hz

/-- a concrete model: a Perm with the plane bit is nontraditional -/
theorem plane_nontrad (h : Perm) (hb : h.ctype = 2 ^ CT.plane) : h.nontrad = true := by
  simp only [Perm.nontrad, hb, CT.plane]; decide

/-- 613.7m/303.7 (GAPS 351b): the Role rule's (ts, id) tie-break only compares Roles with o's
controller -/
theorem role_tie_same_ctrl (g : G) (o : Perm) (t : Nat)
    (h : (g.bf.any fun x => x.id != o.id && x.role && x.aura && x.attached == some t && x.ctrl == o.ctrl &&
      (decide (o.ts < x.ts) || (o.ts == x.ts && decide (o.id < x.id)))) = true) :
    ∃ x ∈ g.bf, x.ctrl = o.ctrl ∧ x.role = true := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨x, hx, hc⟩ := h
  exact ⟨x, hx, hc.1.2, hc.1.1.1.1.2⟩

end CR.CommandTypes
