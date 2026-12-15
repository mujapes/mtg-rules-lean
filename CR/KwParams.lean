import CR.UNowTie
import CR.DesigGrants
set_option linter.deprecated false
/-!
# GAPS 137 (702.1c): parameterised keyword instances

A permanent's keywords are flag bits (SB.Flag, `Perm.kw`) plus, for keywords with a parameter
(landwalk type, protection quality, ward cost, ...), a list of instances `Perm.kwp : List (bit,
parameter)`. Every layer-6 effect (`KE`) acts on both: `KE.e` on the bits, `KE.p` on the
instance list, with the same layer, timestamp and text position, so `kw6` and `kwP6` are
computed in the same 613.7 order from the same effects.

`grantFrom o s ts d k`: "o has all k abilities s has" / "the same is true for" (702.1c): o gains
EVERY variant of keyword k that s has now (a snapshot when the effect starts, 611.2c), and the
flag bit if there is at least one. Book-keeping only (EffI.book), so every whole-game theorem
(no_invalid_game_state_ever, never_in_outside, ...) covers it unchanged.
-/
namespace CR.KwParams
open CR CR.Gm CR.GameValid CR.DesG

abbrev KP := Nat × Nat

/-- the variants of keyword k in a list of instances -/
def variants (k : Nat) (l : List KP) : List KP := l.filter (fun v => v.1 == k)

/-- the parameter part of a grant: add each given variant -/
def grantP (vs : List KP) (l : List KP) : List KP := l ++ vs

/-- the current parameterised keywords of the object with id s (none if it is gone) -/
def kwPOf (g : Game) (s : Nat) : List KP :=
  match g.objs.find? (fun x => x.p.id == s) with
  | some x => kwP6 g x
  | none => []

def grantKE (g : Game) (o s ts : Nat) (d : DDur) (k : Nat) : KE :=
  let vs := variants k (kwPOf g s)
  ⟨o, ⟨.ability, ts, 0, 0, fun x => if vs = [] then x else x ||| 2 ^ k⟩, d, g.cleanups, grantP vs⟩

/-- 702.1c: o has every variant of keyword k that s has (timestamp ts, duration d) -/
def grantFrom (o s ts : Nat) (d : DDur) (k : Nat) : EffI :=
  .book (fun g => { g with kweffs := g.kweffs ++ [grantKE g o s ts d k] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem grantFrom_adds (o s ts : Nat) (d : DDur) (k : Nat) (g : Game) :
    grantKE g o s ts d k ∈ ((grantFrom o s ts d k).run g).kweffs := by
  simp [grantFrom, EffI.run]

/-- the grant is pure bookkeeping: objects, players, counter and outside zone untouched, so it is
one more effect-language instruction for every whole-game theorem -/
theorem grantFrom_book (o s ts : Nat) (d : DDur) (k : Nat) (g : Game) :
    ((grantFrom o s ts d k).run g).objs = g.objs ∧ ((grantFrom o s ts d k).run g).outside = g.outside :=
  ⟨rfl, rfl⟩

theorem grantP_has (vs l : List KP) (v : KP) (h : v ∈ vs) : v ∈ grantP vs l := by
  simp [grantP, h]

theorem variants_all (k : Nat) (l : List KP) (v : KP) (hv : v ∈ l) (hk : v.1 = k) : v ∈ variants k l := by
  simp [variants, hv, hk]

theorem pEff_mem (g : Game) (o : GO) (k : KE) (hk : k ∈ g.kweffs) (hi : k.id = o.p.id) (ha : k.alive g = true) :
    k.pEff ∈ kwPEffsOf g o := by
  simp only [kwPEffsOf, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨k, ⟨hk, hi⟩, rfl⟩

/-- THEOREM (702.1c): a live grant of keyword k, later than every other layer-6 effect on o,
gives o EVERY variant of k in the granted list (each landwalk type / protection quality) -/
theorem grant_all_variants (g : Game) (o : GO) (K : KE) (vs : List KP) (hK : K ∈ g.kweffs)
    (hi : K.id = o.p.id) (ha : K.alive g = true) (hp : K.p = grantP vs)
    (hlast : ∀ e ∈ kwPEffsOf g o, e ≠ K.pEff → before K.pEff e = false)
    (hP : lsAllP g = []) (unbanned : ∀ v ∈ vs, (keywordBanMask g o.p.id).testBit v.1 = false) :
    ∀ v ∈ vs, v ∈ kwP6 g o := by
  rw [UNowTie.kwP6_text _ _ hP]
  have granted := last_prop (UNowTie.st5 g o o.p.id).kwp _ K.pEff (fun l => ∀ v ∈ vs, v ∈ l) (pEff_mem g o K hK hi ha)
    (fun x v hv => by show v ∈ K.p x; rw [hp]; exact grantP_has vs x v hv) hlast
  intro v hv
  exact List.mem_filter.mpr ⟨granted v hv, by simp [unbanned v hv]⟩

/-- the grant made by grantFrom carries every variant of k that the source had when it started -/
theorem grantKE_variants (g : Game) (o s ts : Nat) (d : DDur) (k : Nat) (v : KP)
    (hv : v ∈ kwPOf g s) (hk : v.1 = k) :
    (grantKE g o s ts d k).p = grantP (variants k (kwPOf g s)) ∧ v ∈ variants k (kwPOf g s) :=
  ⟨rfl, variants_all k _ v hv hk⟩

/-- THEOREM (613.1f + 702.1c): a live "loses all abilities" later than every other layer-6
effect on o removes every parameterised keyword too (granted variants included) -/
theorem loses_all_params (g : Game) (o : GO) (K : KE) (hK : K ∈ g.kweffs) (hi : K.id = o.p.id)
    (ha : K.alive g = true) (h0 : ∀ x, K.p x = [])
    (hlast : ∀ e ∈ kwPEffsOf g o, e ≠ K.pEff → before K.pEff e = false)
    (hP : lsAllP g = []) : kwP6 g o = [] := by
  rw [UNowTie.kwP6_text _ _ hP, last_const _ _ K.pEff [] (pEff_mem g o K hK hi ha) h0 hlast]; rfl

/-- loseAll's entry clears both parts: bits (kw6) and instances (kwP6) -/
theorem loseAll_clears (o ts : Nat) (d : DDur) (g : Game) :
    ∃ K ∈ ((loseAll o ts d).run g).kweffs, K.id = o ∧ (∀ x, K.e.f x = 0) ∧ ∀ x, K.p x = [] :=
  ⟨_, loseAll_adds o ts d g, rfl, fun _ => rfl, fun _ => rfl⟩

/-- with no layer-6 effects on o, its instances are the stored (printed/copied) ones as layer 1 leaves them (l1) -/
theorem kwP6_base (g : Game) (o : GO) (hu : downNow g o.p.id = false) (h : kwPEffsOf g o = []) (hP : lsAllP g = []) (hX : (g.ext lsTag).filterMap (UNow.uX g) = []) (hT : g.txt.filter (·.1 == o.p.id) = []) : kwP6 g o = ((l1 g o.p).kwp.filter fun k => !(keywordBanMask g o.p.id).testBit k.1) := by
  rw [kwP6_eq _ _ hP hX hT]; simp [kwpBase, hu, h, chars_nil]

end CR.KwParams
