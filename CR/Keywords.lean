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

/-! ## Keyword triggers reach the trigger machinery (603.2) -/

/-- any ability pattern at index k of an object on the battlefield that matches the event
produces a waiting trigger for that object's controller -/
theorem fires_at (abil : GO → List GPat) (pre post : Game) (e : Event) (o : GO)
    (ho : o ∈ (lookIn pre post e).objs) (hb : onBf o = true) (k : Nat) (p : GPat)
    (hk : (abil o)[k]? = some p) (hp : p o e = true) (hth : trigHas (lookIn pre post e) o k = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e := by
  unfold fires sourceFires
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, ?_⟩)
  simp only [hasAbil, hb, Bool.true_or, Bool.true_and, within, if_true]
  have hlt : k < (abil o).length := by
    rcases Nat.lt_or_ge k (abil o).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hlt, by simp [hk, hp, hth]⟩)

/-- 603.2 + 702: a triggered KEYWORD instance on a permanent triggers like a printed ability
(its index is after the printed ones) -/
theorem kw_trigger_fires (printed : Nat → List GPat) (kws : Nat → List Kw) (pre post : Game) (e : Event)
    (o : GO) (ho : o ∈ (lookIn pre post e).objs) (hb : onBf o = true) (j : Nat) (p : GPat)
    (hj : (kwPats (kws o.p.name))[j]? = some p) (hp : p o e = true)
    (hth : trigHas (lookIn pre post e) o ((printed o.p.name).length + j) = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * ((printed o.p.name).length + j) + 2)⟩ : Waiting (Nat × Nat)) ∈
      fires (fun o => allPats printed kws o.p.name) pre post e :=
  fires_at _ pre post e o ho hb _ p (by simp [allPats, List.getElem?_append_right, hj]) hp hth within

/-! ## Activated keywords reach activation (602) -/

/-- keyword instance j is ability index printed+j -/
theorem allAbs_kw (printed kws) (name j : Nat) :
    (allAbs printed kws name)[(printed name).length + j]? = (kwAbs (kws name))[j]? := by
  simp [allAbs, List.getElem?_append_right]

/-- adding keywords never changes what activating a printed ability does -/
theorem activate_printed (printed : Nat → List Ab) (kws) (m) (c : CS) (pl src k : Nat)
    (hk : ∀ n, k < (printed n).length) :
    activate (fun o => allAbs printed kws o.p.name) m c pl src k = activate (fun o => printed o.p.name) m c pl src k := by
  unfold activate actBf handAct
  have : ∀ o : GO, (allAbs printed kws o.p.name)[k]? = (printed o.p.name)[k]? :=
    fun o => allAbs_printed printed kws o.p.name k (hk o.p.name)
  simp only [this]

end CR.Gm
