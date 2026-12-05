import CR.GameTrig
import CR.GameActivate
import CR.CastKw
/-!
# 702 keyword abilities as ONE general layer (not keyword-by-keyword machinery)

Every keyword expands to ordinary abilities the engine already has:
* static keywords (flying, deathtouch, lifelink, infect, ...) = a flag bit read by the rules that
  mention them (evasion, 120.3 damage results, 704.5 SBA ...);  702.xf-style "multiple instances
  are redundant" is then automatic: setting a bit twice = once  (kwBits_dup)
* triggered keywords (prowess, exalted, afflict, ...) = a trigger pattern; each instance triggers
  separately (702.108b prowess, 702.83b exalted ...): n instances = n patterns  (kwPats_replicate)
* other kinds (activated: equip/cycling..., cast permissions: flashback/escape..., costs: kicker...)
  attach to GameActivate / CastKw / GameCosts the same way (data, not new rules).
A card's abilities = printed patterns ++ patterns from its keyword instances (allPats).
-/
namespace CR.Gm
open CR

inductive Kw where
  | flag (bit : Nat)
  | trig (p : GPat)
  | act (a : Ab)          -- 602 activated keyword (equip, cycling, ninjutsu ...)
  | cast (c : CastKw)     -- 601.3 cast permission / alternative cost (flashback, escape ...)

def kwBits : List Kw → Nat
  | [] => 0
  | .flag b :: ks => 2 ^ b ||| kwBits ks
  | .trig _ :: ks => kwBits ks
  | .act _ :: ks => kwBits ks
  | .cast _ :: ks => kwBits ks

def kwPats : List Kw → List GPat
  | [] => []
  | .flag _ :: ks => kwPats ks
  | .trig p :: ks => p :: kwPats ks
  | .act _ :: ks => kwPats ks
  | .cast _ :: ks => kwPats ks

def kwAbs : List Kw → List Ab
  | [] => []
  | .act a :: ks => a :: kwAbs ks
  | _ :: ks => kwAbs ks

def kwCasts : List Kw → List CastKw
  | [] => []
  | .cast c :: ks => c :: kwCasts ks
  | _ :: ks => kwCasts ks

/-- a card's activated abilities: printed then keyword ones (index k addresses both) -/
def allAbs (printed : Nat → List Ab) (kws : Nat → List Kw) (name : Nat) : List Ab :=
  printed name ++ kwAbs (kws name)

/-- a card's cast permissions come only from its cast keywords (fed to CastKw.permKw) -/
def allCasts (kws : Nat → List Kw) (name : Nat) : List CastKw := kwCasts (kws name)

/-- printed abilities followed by keyword-generated triggers -/
def allPats (printed : Nat → List GPat) (kws : Nat → List Kw) (name : Nat) : List GPat :=
  printed name ++ kwPats (kws name)

/-- static keyword: having it is exactly having its bit -/
theorem kwBits_has (ks : List Kw) (b : Nat) (h : Kw.flag b ∈ ks) : (kwBits ks).testBit b = true := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [kwBits, Nat.testBit_or, Nat.testBit_two_pow_self]
    · have := ih hm; cases k <;> simp [kwBits, Nat.testBit_or, this]

/-- 702.xf: a second instance of a static keyword changes nothing -/
theorem kwBits_dup (b : Nat) (ks : List Kw) : kwBits (.flag b :: .flag b :: ks) = kwBits (.flag b :: ks) := by
  simp only [kwBits]; rw [← Nat.or_assoc, Nat.or_self]

/-- order of keyword instances never matters for static keywords -/
theorem kwBits_swap (a b : Kw) (ks : List Kw) : kwBits (a :: b :: ks) = kwBits (b :: a :: ks) := by
  cases a <;> cases b <;> simp only [kwBits] <;> (try rw [← Nat.or_assoc, Nat.or_comm (2 ^ _) (2 ^ _), Nat.or_assoc])

/-- each instance of a triggered keyword is its own trigger: n instances, n patterns -/
theorem kwPats_replicate (p : GPat) (n : Nat) : (kwPats (List.replicate n (.trig p))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, kwPats, ih]

/-- static keywords add no triggers -/
theorem kwPats_flags (ks : List Kw) (h : ∀ k ∈ ks, ∃ b, k = .flag b) : kwPats ks = [] := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨b, rfl⟩ := h k (by simp)
    simp [kwPats, ih (fun k hk => h k (by simp [hk]))]

/-- each instance of an activated keyword is its own ability (e.g. two equip costs) -/
theorem kwAbs_replicate (a : Ab) (n : Nat) : (kwAbs (List.replicate n (.act a))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, kwAbs, ih]

/-- printed abilities keep their indices when keywords are added -/
theorem allAbs_printed (printed kws) (name k : Nat) (h : k < (printed name).length) :
    (allAbs printed kws name)[k]? = (printed name)[k]? := by
  simp [allAbs, List.getElem?_append_left h]

/-- static/triggered keywords add no activated abilities and no cast permissions -/
theorem kw_kinds_apart (ks : List Kw) (h : ∀ k ∈ ks, (∃ b, k = .flag b) ∨ (∃ p, k = .trig p)) :
    kwAbs ks = [] ∧ kwCasts ks = [] := by
  induction ks with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih =>
    have ih' := ih (fun k hk => h k (by simp [hk]))
    rcases h k (by simp) with ⟨b, rfl⟩ | ⟨p, rfl⟩ <;> simp [kwAbs, kwCasts, ih']

end CR.Gm
