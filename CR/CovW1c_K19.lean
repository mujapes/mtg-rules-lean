import CR.EffDmg
/-!
# W1c K19/K09: keyword results and replacement on EFFECT damage (EffDmg composites)

Quantified over every game, source, target, amount and replacement family: an effect dealing damage
through `EffDmg.dmgKE`/`dmgPlKE`/`dmgRE` gets the source's deathtouch, wither, infect and lifelink
results (DmgLoop.primD, the combat path's function) with the source read wherever it is (702.2d,
702.15d, 702.80c, 702.90e) or, if it is gone, from its last known information on the battlefield
(702.2e, 702.15c, 702.80b, 702.90d); replacement and prevention effects modify the event before it is
dealt (120.4b, 615.1), and a damage-doubling replacement deals twice the amount (701.10g).
-/
namespace CR.CovW1c_K19
open CR CR.Gm CR.GameValid CR.EffDmg

theorem srcK_found (g : Game) (src : Nat) (o : GO) (h : g.objs.find? (·.p.id == src) = some o) :
    srcK g src = o.p := by simp [srcK, h]

theorem findBf_none (g : Game) (src : Nat) (h : g.objs.find? (·.p.id == src) = none) : findBf g src = none := by
  unfold findBf; rw [List.find?_eq_none] at h ⊢
  intro x hx; have := h x hx; simp only [Bool.and_eq_true, not_and]; intro e; exact absurd e this

theorem srcK_gone (g : Game) (src : Nat) (h : g.objs.find? (·.p.id == src) = none) :
    srcK g src = (g.lki.reverse.find? (·.id == src)).getD
      { id := src, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 0 } := by
  simp only [srcK, h, srcOf, findBf_none g src h]

/-- SCHEMA (702.2d, 702.15d, 702.80c, 702.90e): the keyword rules of a damage source function in every
zone: effect damage from a source in ANY zone (battlefield, hand, graveyard, stack, exile, ...) has
exactly the results the source's own deathtouch / lifelink / wither / infect give (primD with the
source as it is in that zone), to a permanent and to a player -/
theorem any_zone (g : Game) (src : Nat) (o : GO) (h : g.objs.find? (·.p.id == src) = some o) (t pl n : Nat) :
    (dmgKE src t n).run g = primD o.p src g (.dmg t n) ∧
    (dmgPlKE src pl n).run g = primD o.p src g (.dmgPl pl n false) := by
  rw [dmgKE_eq, dmgPlKE_eq, srcK_found g src o h]; exact ⟨rfl, rfl⟩

/-- SCHEMA (702.2e, 702.15c, 702.80b, 702.90d): if the source is no longer there as the effect deals
damage, its last known information decides whether it had deathtouch / lifelink / wither / infect:
the newest record of it on the battlefield (Game.lki) -/
theorem gone_lki (g : Game) (src : Nat) (h : g.objs.find? (·.p.id == src) = none) (p : SB.Perm)
    (hl : g.lki.reverse.find? (·.id == src) = some p) (t pl n : Nat) :
    (dmgKE src t n).run g = primD p src g (.dmg t n) ∧
    (dmgPlKE src pl n).run g = primD p src g (.dmgPl pl n false) := by
  rw [dmgKE_eq, dmgPlKE_eq, srcK_gone g src h, hl]; exact ⟨rfl, rfl⟩

/-- 702.2b/702.80a/702.90b via the schema: the damaged permanent's record afterwards is the
keyword-aware hit (deathtouch mark, minus-one counters for wither/infect, shield counter first),
for every permanent with that id on the battlefield; lifelink (702.15b) adds the life gain after -/
theorem target_hit (src t n : Nat) (g : Game) (hn : n ≠ 0) (hd : dmgAt g t = true) :
    ∃ g1 : Game, g1.objs = g.objs.map (fun o => if o.p.id == t && o.zone == .battlefield then
        { o with p := hitR (witherish (srcK g src)) ((srcK g src).has SB.Flag.deathtouch) n o.p } else o) ∧
      ((dmgKE src t n).run g = g1 ∨ (dmgKE src t n).run g = gainFromDamage src g1 (srcK g src).ctrl n) := by
  rw [dmgKE_eq]; simp only [primD]
  have hn' : ¬ (n = 0 ∨ !dmgAt g t) := by simp [hn, hd]
  rw [if_neg hn']
  refine ⟨{ onObj g t (fun o => { o with p := hitR (witherish (srcK g src)) ((srcK g src).has SB.Flag.deathtouch) n o.p }) with evs := if shieldedAt g t then g.evs else g.evs ++ [.dmgObj src t n] }, rfl, ?_⟩
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## replacement and prevention on effect damage -/

/-- SCHEMA (120.4b, 615.1, 616.1 for effect damage): the replacement and prevention effects alive in the
game modify the event first (applied as the event happens, not locked in ahead), then the modified
event is dealt with its results: exactly the combat path's primRD -/
theorem replaced_then_dealt (src : Nat) (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim))
    (q : Prim) (g : Game) (hq : ∀ pl n, res pick rs q g ≠ some (.dmgPl pl n true)) :
    (dmgRE src pick rs q).run g = primRD (srcK g src) pick (rs g) src g q :=
  dmgRE_eq src pick rs q g hq

/-- 615.1/615.6-style: an event every remaining effect prevents entirely is not dealt: only the
write-back of the effects that applied happens -/
theorem prevented (src : Nat) (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim))
    (q : Prim) (g : Game) (hn : nullP q = false) (hp : res pick rs q g = none) :
    (dmgRE src pick rs q).run g = wbG (replTrace pick (rs g) q) g := by
  rw [dmgRE_eq src pick rs q g (by intro pl n; rw [hp]; simp)]
  unfold primRD; rw [if_neg (by simp [hn])]; unfold res at hp; rw [hp]

theorem getD_one {α : Type} (r : α) (i : Nat) : [r].getD i r = r := by cases i <;> rfl
theorem getD_one' {α : Type} (r : α) (i : Nat) : ([r][i]?).getD r = r := by cases i <;> rfl

/-- 701.10g: doubling the damage a source would deal is a replacement effect -/
def dblRep (tag tier src : Nat) : Rep Prim :=
  { tag := tag, tier := tier, applies := fun _ => true,
    rewrite := fun e => match e with | .dmg t n => some (.dmg t (2 * n)) | e => some e }

/-- SCHEMA (701.10g): with a damage-doubling replacement alive, effect damage n to a permanent from the
source is dealt as 2n (with every keyword result of the source on the doubled amount) -/
theorem doubled (src t n : Nat) (pick : List (Rep Prim) → Prim → Nat) (tag tier : Nat) (g : Game) (hn : n ≠ 0) :
    (dmgRE src pick (fun _ => [dblRep tag tier src]) (.dmg t n)).run g =
      primD (srcK g src) src (wbG (replTrace pick [dblRep tag tier src] (.dmg t n)) g) (.dmg t (2 * n)) := by
  have hr : res pick (fun _ => [dblRep tag tier src]) (.dmg t n) g = some (.dmg t (2 * n)) := by
    simp [res, replace, replaceF, cands, dblRep, getD_one, getD_one']
  rw [dmgRE_eq src pick _ _ g (by intro pl k; rw [hr]; simp)]
  unfold primRD
  have hn' : nullP (.dmg t n) = false := by simp [nullP, hn]
  rw [if_neg (by simp [hn'])]
  unfold res at hr; rw [hr]


/-! ## each keyword, from any zone and from last known information -/

theorem hitR_dt (w : Bool) (n : Nat) (p : SB.Perm) (hs : shielded p = false) (hm : marks p = true) :
    (hitR w true n p).dt = true := by simp [hitR, hs, hm]

theorem hitR_wither (d : Bool) (n : Nat) (p : SB.Perm) (hs : shielded p = false) (hm : marks p = true) :
    (hitR true d n p).minus = p.minus + n := by
  unfold hitR hurtR; simp only [hs, hm, Bool.false_eq_true, if_false, Bool.true_and, if_true]
  split <;> rfl

theorem prim_life_objs (src : Nat) (g : Game) (pl : Nat) (d : Int) : (prim src g (.life pl d)).objs = g.objs := by
  simp only [prim]; split <;> rfl

/-- the damaged permanent's new record, for a source record sp -/
theorem hit_record (src t n : Nat) (g : Game) (sp : SB.Perm) (hk : srcK g src = sp) (hn : n ≠ 0) (hd : dmgAt g t = true)
    (x : GO) (hx : x ∈ g.objs) (hxt : x.p.id = t) (hxz : x.zone = .battlefield) :
    ∃ y ∈ ((dmgKE src t n).run g).objs, y.p.id = t ∧ y.p = hitR (witherish sp) (sp.has SB.Flag.deathtouch) n x.p := by
  obtain ⟨g1, ho, hr⟩ := target_hit src t n g hn hd
  have hy : { x with p := hitR (witherish (srcK g src)) ((srcK g src).has SB.Flag.deathtouch) n x.p } ∈ g1.objs := by
    rw [ho]; exact List.mem_map.mpr ⟨x, hx, by simp [hxt, hxz]⟩
  have hobj : ((dmgKE src t n).run g).objs = g1.objs := by
    rcases hr with e | e <;> rw [e]; exact gainFromDamage_objs _ _ _ _
  rw [hobj]; refine ⟨_, hy, ?_, ?_⟩
  · show (hitR _ _ n x.p).id = t; rw [(EffDmg.hitR_id _ _ _ _).1, hxt]
  · rw [hk]

/-- SCHEMA (702.2d): deathtouch works from any zone: damage from a source with deathtouch, wherever the
source is, marks the damaged creature for destruction (704.5h) -/
theorem deathtouch_any_zone (g : Game) (src : Nat) (o : GO) (h : g.objs.find? (·.p.id == src) = some o)
    (hdt : o.p.has SB.Flag.deathtouch = true) (t n : Nat) (hn : n ≠ 0) (hd : dmgAt g t = true)
    (x : GO) (hx : x ∈ g.objs) (hxt : x.p.id = t) (hxz : x.zone = .battlefield) (hs : shielded x.p = false) (hm : marks x.p = true) :
    ∃ y ∈ ((dmgKE src t n).run g).objs, y.p.id = t ∧ y.p.dt = true := by
  obtain ⟨y, hy, h1, h2⟩ := hit_record src t n g o.p (srcK_found g src o h) hn hd x hx hxt hxz
  exact ⟨y, hy, h1, by rw [h2, hdt]; exact hitR_dt _ _ _ hs hm⟩

/-- SCHEMA (702.2e): a source gone from where it was: its last known information decides deathtouch -/
theorem deathtouch_lki (g : Game) (src : Nat) (hg : g.objs.find? (·.p.id == src) = none) (p : SB.Perm)
    (hl : g.lki.reverse.find? (·.id == src) = some p) (hdt : p.has SB.Flag.deathtouch = true) (t n : Nat) (hn : n ≠ 0)
    (hd : dmgAt g t = true) (x : GO) (hx : x ∈ g.objs) (hxt : x.p.id = t) (hxz : x.zone = .battlefield)
    (hs : shielded x.p = false) (hm : marks x.p = true) :
    ∃ y ∈ ((dmgKE src t n).run g).objs, y.p.id = t ∧ y.p.dt = true := by
  obtain ⟨y, hy, h1, h2⟩ := hit_record src t n g p (by rw [srcK_gone g src hg, hl]; rfl) hn hd x hx hxt hxz
  exact ⟨y, hy, h1, by rw [h2, hdt]; exact hitR_dt _ _ _ hs hm⟩

/-- SCHEMA (702.80c): wither works from any zone: the damage becomes minus-one counters -/
theorem wither_any_zone (g : Game) (src : Nat) (o : GO) (h : g.objs.find? (·.p.id == src) = some o)
    (hw : o.p.has SB.Flag.wither = true) (t n : Nat) (hn : n ≠ 0) (hd : dmgAt g t = true)
    (x : GO) (hx : x ∈ g.objs) (hxt : x.p.id = t) (hxz : x.zone = .battlefield) (hs : shielded x.p = false) (hm : marks x.p = true) :
    ∃ y ∈ ((dmgKE src t n).run g).objs, y.p.id = t ∧ y.p.minus = x.p.minus + n := by
  obtain ⟨y, hy, h1, h2⟩ := hit_record src t n g o.p (srcK_found g src o h) hn hd x hx hxt hxz
  have : witherish o.p = true := by unfold witherish; rw [hw]; rfl
  exact ⟨y, hy, h1, by rw [h2, this]; exact hitR_wither _ _ _ hs hm⟩

/-- SCHEMA (702.80b): a gone source: its last known information decides wither -/
theorem wither_lki (g : Game) (src : Nat) (hg : g.objs.find? (·.p.id == src) = none) (p : SB.Perm)
    (hl : g.lki.reverse.find? (·.id == src) = some p) (hw : p.has SB.Flag.wither = true) (t n : Nat) (hn : n ≠ 0)
    (hd : dmgAt g t = true) (x : GO) (hx : x ∈ g.objs) (hxt : x.p.id = t) (hxz : x.zone = .battlefield)
    (hs : shielded x.p = false) (hm : marks x.p = true) :
    ∃ y ∈ ((dmgKE src t n).run g).objs, y.p.id = t ∧ y.p.minus = x.p.minus + n := by
  obtain ⟨y, hy, h1, h2⟩ := hit_record src t n g p (by rw [srcK_gone g src hg, hl]; rfl) hn hd x hx hxt hxz
  have : witherish p = true := by unfold witherish; rw [hw]; rfl
  exact ⟨y, hy, h1, by rw [h2, this]; exact hitR_wither _ _ _ hs hm⟩

/-- lifelink: the source controller’s life-gain proposal follows the damage -/
theorem lifelink_of (src t n : Nat) (g : Game) (sp : SB.Perm) (hk : srcK g src = sp) (hn : n ≠ 0) (hd : dmgAt g t = true)
    (hsh : shieldedAt g t = false) (hll : sp.has SB.Flag.lifelink = true) :
    ∃ g1 : Game, (dmgKE src t n).run g = gainFromDamage src g1 sp.ctrl n := by
  rw [dmgKE_eq]; unfold primD
  have hn' : ¬ (n = 0 ∨ !dmgAt g t) := by simp [hn, hd]
  simp only [hn', if_false, hk, hsh, hll, Bool.not_false, Bool.true_and, if_true]
  exact ⟨_, rfl⟩

/-- SCHEMA (702.15d): lifelink works from any zone: its controller gains that much life -/
theorem lifelink_any_zone (g : Game) (src : Nat) (o : GO) (h : g.objs.find? (·.p.id == src) = some o)
    (hll : o.p.has SB.Flag.lifelink = true) (t n : Nat) (hn : n ≠ 0) (hd : dmgAt g t = true) (hsh : shieldedAt g t = false) :
    ∃ g1 : Game, (dmgKE src t n).run g = gainFromDamage src g1 o.p.ctrl n :=
  lifelink_of src t n g o.p (srcK_found g src o h) hn hd hsh hll

/-- SCHEMA (702.15c): a gone source: its last known information decides lifelink (and whose life) -/
theorem lifelink_lki (g : Game) (src : Nat) (hg : g.objs.find? (·.p.id == src) = none) (p : SB.Perm)
    (hl : g.lki.reverse.find? (·.id == src) = some p) (hll : p.has SB.Flag.lifelink = true) (t n : Nat) (hn : n ≠ 0)
    (hd : dmgAt g t = true) (hsh : shieldedAt g t = false) :
    ∃ g1 : Game, (dmgKE src t n).run g = gainFromDamage src g1 p.ctrl n :=
  lifelink_of src t n g p (by rw [srcK_gone g src hg, hl]; rfl) hn hd hsh hll

/-- infect to a player: poison counters instead of life loss (no lifelink) -/
theorem infect_of (src pl n : Nat) (g : Game) (sp : SB.Perm) (hk : srcK g src = sp) (hn : n ≠ 0) (hl : liveP g pl = true)
    (hi : sp.has SB.Flag.infect = true) (hll : sp.has SB.Flag.lifelink = false) :
    (dmgPlKE src pl n).run g =
      { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + n }), evs := g.evs ++ [.dmgPl src pl n false] } := by
  rw [dmgPlKE_eq]; unfold primD
  have hn' : ¬ (n = 0 ∨ !liveP g pl) := by simp [hn, hl]
  simp only [hn', if_false, hk, hi, hll, if_true, Bool.false_eq_true, tox_false, cdm_false]

/-- SCHEMA (702.90e): infect works from any zone -/
theorem infect_any_zone (g : Game) (src : Nat) (o : GO) (h : g.objs.find? (·.p.id == src) = some o)
    (hi : o.p.has SB.Flag.infect = true) (hll : o.p.has SB.Flag.lifelink = false) (pl n : Nat) (hn : n ≠ 0) (hl : liveP g pl = true) :
    (dmgPlKE src pl n).run g =
      { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + n }), evs := g.evs ++ [.dmgPl src pl n false] } :=
  infect_of src pl n g o.p (srcK_found g src o h) hn hl hi hll

/-- SCHEMA (702.90d): a gone source: its last known information decides infect -/
theorem infect_lki (g : Game) (src : Nat) (hg : g.objs.find? (·.p.id == src) = none) (p : SB.Perm)
    (hlk : g.lki.reverse.find? (·.id == src) = some p) (hi : p.has SB.Flag.infect = true) (hll : p.has SB.Flag.lifelink = false)
    (pl n : Nat) (hn : n ≠ 0) (hl : liveP g pl = true) :
    (dmgPlKE src pl n).run g =
      { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + n }), evs := g.evs ++ [.dmgPl src pl n false] } :=
  infect_of src pl n g p (by rw [srcK_gone g src hg, hlk]; rfl) hn hl hi hll

end CR.CovW1c_K19
