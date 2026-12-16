import CR.GameValid
/-!
# 702.163 For Mirrodin!, 702.182 job select, 702.181 mobilize (token part) on the loop (R28)

All three are triggered abilities whose effects are ordinary loop effects (`EffI`), so the token
is made by the loop's `Gm.create` (111.1, 701.7a; with R28's 614.12 entry replacements, tokE) and
the attachment by the loop's `attachG` (701.3a, 303.4/301.5 legality, protection 702.16).
* 702.163a For Mirrodin! = "when this Equipment enters, create a 2/2 red Rebel creature token, then
  attach this Equipment to it"; 702.182a job select = the same with a 1/1 colorless Hero token.
  One general effect `tokAttachE src prof` (profile = card data): tokAttach_run (the token is the
  next object, the Equipment is attached to exactly that object, 610.3 "it" = the new id),
  tokAttach_legal (attached when 301.5 legality and protection allow), tokAttach_cases (otherwise
  the token stays and the Equipment is unattached: 701.3b an illegal attach does nothing).
* 702.181a mobilize N = "whenever this creature attacks, create N 1/1 red Warrior creature tokens.
  Those tokens enter tapped and attacking": `mobE` creates N tapped tokens and puts each into combat
  attacking (EffI.joinAtk, 508.4: never declared as attackers, so no attack triggers): mob_fresh
  (exactly N new objects), mob_join (N attacking entries). The delayed "sacrifice them at the
  beginning of the next end step" is GAPS 335.
-/
namespace CR.KwTokenLoop
open CR CR.Gm CR.GameValid

/-- create a token with profile prof, then attach src to it (610.3: the new id) -/
def tokAttachE (src : Nat) (prof : SB.Perm) : EffI := .bind (.token prof) (fun x => .attach src x)

theorem tokAttach_run (src : Nat) (prof : SB.Perm) (g : Game) :
    (tokAttachE src prof).run g = attachG (create g prof) src g.fresh := rfl

/-- THEOREM (702.163a/702.182a, 701.3a): the Equipment ends attached to the new token when the
attachment is legal and not stopped by protection -/
theorem tokAttach_legal (src : Nat) (prof : SB.Perm) (g : Game) (o h : GO)
    (ho : findBf (create g prof) src = some o) (hh : findBf (create g prof) g.fresh = some h)
    (hl : (attachLegal o h && !protFrom (create g prof) h o.p && o.p.attached != some g.fresh) = true)
    (within : attachmentHostInRange (create g prof) o.p h.p = true) :
    (tokAttachE src prof).run g = attachStamped (create g prof) src (attachF (create g prof) g.fresh) := by
  rw [tokAttach_run]; unfold attachG; rw [ho, hh]; simp only [hl, within, Bool.and_self, if_true]

/-- 701.3b: otherwise only the token is created -/
theorem tokAttach_cases (src : Nat) (prof : SB.Perm) (g : Game) :
    (tokAttachE src prof).run g = create g prof ∨
      (tokAttachE src prof).run g = attachStamped (create g prof) src (attachF (create g prof) g.fresh) := by
  rw [tokAttach_run]; exact attachG_cases _ _ _

/-- the created token is the next object, on the battlefield, a token -/
theorem tokAttach_token (src : Nat) (prof : SB.Perm) (g : Game) :
    ∃ x ∈ (create g prof).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧ x.token = true :=
  ⟨tokE g prof, (create_new g prof).2.2, tokE_id g prof, rfl, rfl⟩

/-- one mobilize token: created tapped, then attacking target (k, n) (508.4) -/
def mobOne (prof : SB.Perm) (k n : Nat) : EffI := .bind (.token { prof with tapped := true }) (fun x => .joinAtk x k n)

/-- 702.181a mobilize N -/
def mobE (prof : SB.Perm) (k n : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | m + 1 => .seq (mobOne prof k n) (mobE prof k n m)

theorem mobOne_run (prof : SB.Perm) (k n : Nat) (g : Game) :
    (mobOne prof k n).run g =
      { create g { prof with tapped := true } with joinAtk := (create g { prof with tapped := true }).joinAtk ++ [(g.fresh, k, n)] } := rfl

/-- THEOREM (702.181a): mobilize N makes exactly N new objects -/
theorem mob_fresh (prof : SB.Perm) (k n : Nat) : ∀ N (g : Game), ((mobE prof k n N).run g).fresh = g.fresh + N
  | 0, g => rfl
  | m + 1, g => by
    simp only [mobE, EffI.run]
    rw [mob_fresh prof k n m, mobOne_run]; simp [create]; omega

/-- THEOREM (702.181a, 508.4): each of them is put into combat attacking (N joinAtk entries) -/
theorem mob_join (prof : SB.Perm) (k n : Nat) : ∀ N (g : Game), ((mobE prof k n N).run g).joinAtk.length = g.joinAtk.length + N
  | 0, g => rfl
  | m + 1, g => by
    simp only [mobE, EffI.run]
    rw [mob_join prof k n m, mobOne_run]; simp [create]; omega

/-- 702.181a "enter tapped": each mobilize token is created tapped (tapped profile, and an
"enters tapped" replacement can only add to it, 614.12) -/
theorem mob_tapped (prof : SB.Perm) (g : Game) : (tokE g { prof with tapped := true }).p.tapped = true := by
  rw [tokE_p]; simp [tokO, SB.Perm.setF]

end CR.KwTokenLoop
