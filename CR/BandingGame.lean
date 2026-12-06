import CR.GameMain
set_option linter.deprecated false
/-!
# 702.22 banding in the whole game

`FIn.band bs` (declare attackers step) declares bands. `addBand` accepts a band only if it has
2+ distinct attacking members, none already banded, at most one without banding (22c), and
all attack the same player/planeswalker/battle (22d). A block on one member of a band
blocks every member (22h). Who assigns damage (22j/k) is not modelled: inputs are not
attributed to players, and the legal assignments are the same (BandDmg, BandTrample).
-/
namespace CR.BandingGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 702.22c/d, as held by the combat state -/
def BandsOK (s : CC) : Prop :=
  ∀ band ∈ s.bands, (∀ a ∈ band, a ∈ s.atk) ∧ (∀ a ∈ band, ∀ a' ∈ band, s.dfd a = s.dfd a') ∧
    Band.bandOK (fun a => (permOf s.c.ps.s.g a).any (·.has SB.Flag.banding)) band = true

theorem addBand_ok (g : Game) (atk : List Nat) (dfd : Nat → ATgt) (P : List Nat → Prop)
    (hP : ∀ b, b.all atk.contains = true → b.all (fun a => dfd a == dfd (b.headD 0)) = true →
      Band.bandOK (fun a => (permOf g a).any (·.has SB.Flag.banding)) b = true → P b) :
    ∀ (bs : List (List Nat)) (acc : List (List Nat)), (∀ b ∈ acc, P b) →
      ∀ b ∈ bs.foldl (addBand g atk dfd) acc, P b
  | [], acc, h => h
  | x :: xs, acc, h => by
    simp only [List.foldl_cons]
    apply addBand_ok g atk dfd P hP xs
    intro b hb
    unfold addBand at hb; split at hb
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rcases List.mem_append.mp hb with hb | hb
      · exact h b hb
      · rw [List.mem_singleton.mp hb]
        exact hP x hc.1.1.1.2 hc.2 hc.1.2
    · exact h b hb

/-- THEOREM (702.22c/d): every band the attacking player declares consists of attackers, has
at most one creature without banding, and all of it attacks the same thing -/
theorem bands_ok (R ctr cpy dest tgt legal X) (ap : Nat) (bs : List (List Nat)) (s : CC) :
    BandsOK (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s) := by
  simp only [BandsOK, CMove.apply0]
  refine addBand_ok _ _ _ (fun band => (∀ a ∈ band, a ∈ s.atk) ∧ (∀ a ∈ band, ∀ a' ∈ band, s.dfd a = s.dfd a') ∧
    Band.bandOK (fun a => (permOf s.c.ps.s.g a).any (·.has SB.Flag.banding)) band = true) ?_ bs []
    (fun _ h => absurd h List.not_mem_nil)
  intro b ha hd hb
  refine ⟨fun a h => by simpa using List.all_eq_true.mp ha a h, ?_, hb⟩
  intro a h a' h'
  have e1 := List.all_eq_true.mp hd a h
  have e2 := List.all_eq_true.mp hd a' h'
  simp only [beq_iff_eq] at e1 e2
  rw [e1, e2]

/-- THEOREM (702.22h): a legal block (509.1a and evOK: landwalk, protection) on one member of a band blocks every member still
attacking -/
theorem block_whole_band (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC)
    (hs : BandsOK s) (b a a' : Nat) (band : List Nat)
    (hB : (b, a) ∈ B) (hev : evOK s.c.ps.s.g b a = true)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hf : s.bands.find? (·.contains a) = some band) (ha' : a' ∈ band) (hat : a' ∈ s.atk) :
    (b, a') ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk := by
  have hband := List.mem_of_find?_eq_some hf
  have hin : a ∈ band := by simpa using List.find?_some hf
  obtain ⟨_, hdfd, _⟩ := hs band hband
  simp only [CMove.apply0] at hl ⊢
  have hP := (List.mem_filter.mp hl).2
  refine List.mem_filter.mpr ⟨Band.extend_band _ _ b a a' band ?_ hf ha', ?_⟩
  · exact List.mem_filter.mpr ⟨hB, by rw [hP, hev]; rfl⟩
  · simp only [Option.any_eq_true] at hP ⊢
    obtain ⟨d, hd, h2⟩ := hP
    refine ⟨d, by unfold blkDef at hd ⊢; rw [← hdfd a hin a' ha']; exact hd, ?_⟩
    simp only [eligibleB, List.contains_iff_mem, List.mem_flatMap, List.mem_map] at h2 ⊢
    obtain ⟨b0, hb0, a0, _, e⟩ := h2
    simp only [Prod.mk.injEq] at e
    exact ⟨b0, hb0, a', hat, by rw [e.1]⟩

end CR.BandingGame
