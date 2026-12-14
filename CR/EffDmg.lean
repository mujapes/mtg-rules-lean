import CR.DmgLoop
import CR.GameValidP3
import CR.ReplGame
/-!
# W1c B2: effect damage through the keyword-aware path (120.3, 120.4, 614-616, 702.2, 702.15, 702.80, 702.90)

`EffI.prims` deals effect damage with `GameEff.prim` (no source keywords, no replacement). The combat
path deals it with `DmgLoop.primRD` (the 616.1 replacement loop, the write-back of the effects that
applied, then `primD`: deathtouch, wither, infect, lifelink, toxic). Here every effect gets the same
path WITHOUT a new EffI constructor: `primE` / `dmgRE` are composites of existing constructors
(`look`, `seq`, `gen`, `prims`), so every loop invariant already proved for those constructors
holds for them (no invariant lemma needed a new version). The source's keywords are read with
`srcK`: the source wherever it is (702.2d/702.15d/702.80c/702.90e: any zone), else its last known
information on the battlefield (Game.lki through DmgResult.srcOf; 702.2e/702.15c/702.80b/702.90d).

THEOREMS: `primE_eq` (each primitive run by the composite IS `primD` with the source read as it is
dealt), `dmgRE_eq` (with replacement effects `rs` read from the game: IS `primRD`).
-/
namespace CR.EffDmg
open CR CR.Gm CR.GameValid

/-- the damage source's characteristics as the damage is dealt: the object wherever it is, else its
last known information -/
def srcK (g : Game) (i : Nat) : SB.Perm :=
  match g.objs.find? (·.p.id == i) with
  | some o => o.p
  | none => srcOf g i

/-- the target's change: damage with its results (hitR: shield counter, wither/infect, deathtouch) -/
def hK (src t n : Nat) (g : Game) (o : GO) : GO :=
  if (n != 0 && dmgAt g t) = true then
    (if o.p.id == t && o.zone == .battlefield then
      { o with p := hitR (witherish (srcK g src)) ((srcK g src).has SB.Flag.deathtouch) n o.p } else o)
  else o

theorem hitR_id (w d : Bool) (n : Nat) (p : SB.Perm) : (hitR w d n p).id = p.id ∧ (hitR w d n p).ctrl = p.ctrl := by
  unfold hitR hurtR hurt; constructor <;> (repeat' split) <;> simp

theorem hK_kept (src t n : Nat) (g : Game) : Kept (hK src t n g) := fun o => by
  unfold hK; split
  · split
    · exact ⟨(hitR_id _ _ _ _).1, rfl, rfl, rfl, (hitR_id _ _ _ _).2⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- the damage event (603.2/120.4d) unless a shield counter prevented it -/
def bK (src t n : Nat) (g : Game) : Game :=
  if (n != 0 && dmgAt g t && !shieldedAt g t) = true then { g with evs := g.evs ++ [.dmgObj src t n] } else g

theorem bK_book (src t n : Nat) : BookOnly (bK src t n) := fun g => by
  unfold bK; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def gainKE (src pl n : Nat) : EffI :=
  .look (fun g => if ReplGame.costProhibited g (.prim src (.life pl n)) then 1 else 0) fun blocked =>
    if blocked = 1 then
      .book (fun g => ReplGame.wbG (ReplGame.traceG g (.prim src (.life pl n))) g)
        (fun g => ReplGame.wbG_book _ g)
    else .prims src [.life pl n]

theorem gainKE_run (src pl n : Nat) (g : Game) : (gainKE src pl n).run g = gainFromDamage src g pl n := by
  cases h : ReplGame.costProhibited g (.prim src (.life pl n)) <;>
    simp [gainKE, gainFromDamage, EffI.run, runPrims, h]

/-- effect damage n from src to permanent t with the source's keyword results -/
def dmgKE (src t n : Nat) : EffI :=
  .look (fun g => if (n != 0 && dmgAt g t && !shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = true then 1 else 0) fun ll =>
  .look (fun g => (srcK g src).ctrl) fun c =>
  .seq (.gen (hK src t n) (bK src t n) (hK_kept src t n) (bK_book src t n))
       (if ll = 1 then gainKE src c n else .prims src [])

/-- the noncombat damage event to a player -/
def bP (src pl n : Nat) (g : Game) : Game := { g with evs := g.evs ++ [.dmgPl src pl n false] }

theorem bP_book (src pl n : Nat) : BookOnly (bP src pl n) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem kept_id' : Kept (fun o : GO => o) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem damageWithoutLifeLoss_book (src pl n : Nat) :
    BookOnly (fun g => damageWithoutLifeLoss src g pl n false) := by
  intro g
  have h := ReplGame.wbG_book (ReplGame.traceG g (.prim src (.life pl (-(n : Int))))) g
  simpa only [damageWithoutLifeLoss, cdmRec, cdmPls, Bool.false_eq_true, ite_false] using h

def damagePlayerE (src pl n : Nat) : EffI :=
  .look (fun g => if damageLifeLossBlocked src g pl n then 1 else 0) fun blocked =>
    if blocked = 1 then .book (fun g => damageWithoutLifeLoss src g pl n false)
      (damageWithoutLifeLoss_book src pl n)
    else .prims src [.dmgPl pl n false]

theorem damagePlayerE_run (src pl n : Nat) (g : Game) :
    (damagePlayerE src pl n).run g = damagePlayer src g pl n false := by
  cases h : damageLifeLossBlocked src g pl n <;> simp [damagePlayerE, damagePlayer, EffI.run, runPrims, h]

/-- effect (noncombat) damage n from src to player pl: infect gives poison counters instead of life
loss (702.90b/120.3b), lifelink gains its controller that much life (702.15b) -/
def dmgPlKE (src pl n : Nat) : EffI :=
  .look (fun g => if (n != 0 && liveP g pl) = true then 1 else 0) fun ok =>
  .look (fun g => if (srcK g src).has SB.Flag.infect then 1 else 0) fun inf =>
  .look (fun g => if (srcK g src).has SB.Flag.lifelink then 1 else 0) fun ll =>
  .look (fun g => (srcK g src).ctrl) fun c =>
  if ok = 0 then .prims src [] else
  .seq (if inf = 1 then .seq (.prims src [.poison pl n]) (.gen (fun _ o => o) (bP src pl n) (fun _ => kept_id') (bP_book src pl n))
        else damagePlayerE src pl n)
       (if ll = 1 then gainKE src c n else .prims src [])

/-- every primitive through the keyword-aware path (combat damage to a player keeps the plain
primitive: commander and toxic bookkeeping are combat-only, 903.10a/702.164c) -/
def primE (src : Nat) : Prim → EffI
  | .dmg t n => dmgKE src t n
  | .dmgPl pl n false => dmgPlKE src pl n
  | q => .prims src [q]

theorem map_id' (l : List GO) : l.map (fun o => o) = l := by induction l <;> simp_all

/-- the damage part of the composite is exactly the damage part of primD -/
theorem gen_dmg (src t n : Nat) (g : Game) :
    (EffI.gen (hK src t n) (bK src t n) (hK_kept src t n) (bK_book src t n)).run g =
      (if n = 0 ∨ !dmgAt g t then g else
        { onObj g t (fun o => { o with p := hitR (witherish (srcK g src)) ((srcK g src).has SB.Flag.deathtouch) n o.p }) with
          evs := if shieldedAt g t then g.evs else g.evs ++ [.dmgObj src t n] }) := by
  show genRun _ _ g = _
  by_cases h : (n != 0 && dmgAt g t) = true
  · have hn : ¬ (n = 0 ∨ !dmgAt g t) := by simp only [Bool.and_eq_true, bne_iff_ne] at h; simp [h.1, h.2]
    rw [if_neg hn]
    have ho : g.objs.map (hK src t n g) = (onObj g t (fun o => { o with p := hitR (witherish (srcK g src)) ((srcK g src).has SB.Flag.deathtouch) n o.p })).objs := by
      simp only [onObj]; apply List.map_congr_left; intro o _; simp only [hK, h, if_true]
    by_cases hs : shieldedAt g t = true
    · have hb : bK src t n g = g := by simp [bK, hs]
      simp only [genRun, hb, ho, hs, if_true]; rfl
    · have hb : bK src t n g = { g with evs := g.evs ++ [.dmgObj src t n] } := by
        simp only [Bool.not_eq_true] at hs; simp [bK, hs, h]
      simp only [Bool.not_eq_true] at hs
      simp only [genRun, hb, ho, hs]; rfl
  · have hn : (n = 0 ∨ !dmgAt g t) := by
      simp only [Bool.and_eq_true, bne_iff_ne, not_and] at h
      by_cases h0 : n = 0
      · exact Or.inl h0
      · exact Or.inr (by simp [h h0])
    rw [if_pos hn]
    have hb : bK src t n g = g := by
      have : (n != 0 && dmgAt g t && !shieldedAt g t) = false := by
        cases e : (n != 0 && dmgAt g t) <;> simp_all
      simp [bK, this]
    have ho : g.objs.map (hK src t n g) = g.objs := by
      have : g.objs.map (hK src t n g) = g.objs.map (fun o => o) := List.map_congr_left (fun o _ => by simp [hK, h])
      rw [this, map_id']
    simp only [genRun, hb, ho]

theorem prims_one (src : Nat) (q : Prim) (g : Game) : (EffI.prims src [q]).run g = prim src g q := rfl
theorem prims_nil (src : Nat) (g : Game) : (EffI.prims src []).run g = g := rfl

/-- THEOREM (120.3, 702.2b, 702.15b, 702.80a, 702.90b on effect damage): effect damage to a permanent
through the composite is exactly the keyword-aware primitive primD with the source read as it is dealt -/
theorem dmgKE_eq (src t n : Nat) (g : Game) :
    (dmgKE src t n).run g = primD (srcK g src) src g (.dmg t n) := by
  show (if (if (n != 0 && dmgAt g t && !shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = true then 1 else 0) = 1
        then gainKE src (srcK g src).ctrl n else EffI.prims src []).run
        ((EffI.gen (hK src t n) (bK src t n) (hK_kept src t n) (bK_book src t n)).run g) = _
  rw [gen_dmg]; unfold primD
  by_cases hn : (n = 0 ∨ !dmgAt g t)
  · have h1 : (n != 0 && dmgAt g t && !shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = false := by
      rcases hn with h | h
      · simp [h]
      · simp at h; simp [h]
    simp only [hn, if_true, h1, Bool.false_eq_true, if_false]; rfl
  · simp only [hn, if_false]
    have hd : (n != 0 && dmgAt g t) = true := by simp only [not_or] at hn; simp at hn; simp [hn.1, hn.2]
    by_cases hl : (!shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = true
    · have h1 : (n != 0 && dmgAt g t && !shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = true := by
        simp only [Bool.and_eq_true] at hd hl ⊢; exact ⟨⟨hd, hl.1⟩, hl.2⟩
      simp only [h1, hl, if_true, gainKE_run]
    · have hl' : (!shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = false := by simpa using hl
      have h1 : (n != 0 && dmgAt g t && !shieldedAt g t && (srcK g src).has SB.Flag.lifelink) = false := by
        rw [Bool.and_assoc, hl']; simp
      simp only [h1, hl', Bool.false_eq_true, if_false]; rfl


theorem cdm_false (g : Game) (src pl n : Nat) (ps : List SB.Pl) : cdmPls g src pl n false ps = ps := rfl
theorem tox_false (sp : SB.Perm) (pl : Nat) (g : Game) : toxG sp pl false g = g := by simp [toxG]

theorem seq_run (a b : EffI) (g : Game) : (EffI.seq a b).run g = b.run (a.run g) := rfl
theorem gen_run' (h : Game → GO → GO) (b : Game → Game) (hh hb) (g : Game) : (EffI.gen h b hh hb).run g = genRun h b g := rfl

theorem poison_run (src pl n : Nat) (g : Game) (h : liveP g pl = true) (hn : n ≠ 0) :
    (EffI.prims src [.poison pl n]).run g =
      stampSpecialCounter { g with pls := g.pls.modify pl fun p => { p with poison := p.poison + n } }
        pl .poison := by
  show prim src g (.poison pl n) = _
  simp [prim, h, hn]

/-- THEOREM (120.3a/b, 702.90b, 702.15b on effect damage to a player): the composite is exactly primD -/
theorem dmgPlKE_eq (src pl n : Nat) (g : Game) :
    (dmgPlKE src pl n).run g = primD (srcK g src) src g (.dmgPl pl n false) := by
  unfold primD
  simp only [tox_false, cdm_false]
  by_cases hn : (n = 0 ∨ !liveP g pl)
  · have h1 : (n != 0 && liveP g pl) = false := by
      rcases hn with h | h
      · simp [h]
      · simp at h; simp [h]
    simp only [hn, if_true]
    show (if (if (n != 0 && liveP g pl) = true then 1 else 0) = 0 then EffI.prims src [] else _).run g = g
    simp only [h1, Bool.false_eq_true, if_false, if_true]; rfl
  · simp only [hn, if_false]
    have hd : (n != 0 && liveP g pl) = true := by simp only [not_or] at hn; simp at hn; simp [hn.1, hn.2]
    have hp := hd
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hp, hlv⟩ := hp
    have hn0 : n ≠ 0 := by simpa using hp
    show (if (if (n != 0 && liveP g pl) = true then 1 else 0) = 0 then EffI.prims src [] else
          EffI.seq (if (if (srcK g src).has SB.Flag.infect then 1 else 0) = 1 then
              EffI.seq (EffI.prims src [.poison pl n]) (.gen (fun _ o => o) (bP src pl n) (fun _ => kept_id') (bP_book src pl n))
            else damagePlayerE src pl n)
          (if (if (srcK g src).has SB.Flag.lifelink then 1 else 0) = 1 then gainKE src (srcK g src).ctrl n else EffI.prims src [])).run g = _
    simp only [hd, if_true, show ¬ ((1 : Nat) = 0) from by decide, if_false]
    have hA : (if (if (srcK g src).has SB.Flag.infect then 1 else 0) = 1 then
              EffI.seq (EffI.prims src [.poison pl n]) (.gen (fun _ o => o) (bP src pl n) (fun _ => kept_id') (bP_book src pl n))
            else damagePlayerE src pl n).run g =
          (if (srcK g src).has SB.Flag.infect then
            stampSpecialCounter
              { g with pls := g.pls.modify pl (fun q => { q with poison := q.poison + n }), evs := g.evs ++ [.dmgPl src pl n false] } pl .poison
          else damagePlayer src g pl n false) := by
      cases (srcK g src).has SB.Flag.infect
      · simp [damagePlayerE_run]
      · simp only [↓reduceIte]
        rw [seq_run, gen_run', poison_run src pl n g hlv hn0]
        simp only [genRun, bP, map_id', stampSpecialCounter_objs]
        rfl
    rw [seq_run, hA]
    simp only [infectDamagePlayer, cdm_false]
    by_cases hl : (srcK g src).has SB.Flag.lifelink = true
    · rw [if_pos (by rw [if_pos hl]), if_pos hl, gainKE_run]
    · rw [if_neg (by rw [if_neg hl]; decide), if_neg hl]; rfl


/-- THEOREM: every primitive (except combat damage to a player) run through `primE` is primD with the
source read as it is dealt -/
theorem primE_eq (src : Nat) (q : Prim) (g : Game) (hq : ∀ pl n, q ≠ .dmgPl pl n true) :
    (primE src q).run g = primD (srcK g src) src g q := by
  cases q with
  | dmg t n => exact dmgKE_eq src t n g
  | dmgPl pl n cmb =>
    cases cmb
    · exact dmgPlKE_eq src pl n g
    · exact absurd rfl (hq pl n)
  | _ => rfl

/-! ## with replacement and prevention effects (614-616) read from the game -/

/-- a primitive (or nothing) as six numbers, so that `EffI.look` can carry it -/
def enc : Option Prim → Nat × Nat × Nat × Nat × Nat × Nat
  | none => (0, 0, 0, 0, 0, 0)
  | some (.dmg t n) => (1, t, n, 0, 0, 0)
  | some (.dmgPl pl n cmb) => (2, pl, n, if cmb then 1 else 0, 0, 0)
  | some (.plus t n) => (3, t, n, 0, 0, 0)
  | some (.minus t n) => (4, t, n, 0, 0, 0)
  | some (.life pl d) => (5, pl, 0, 0, d.toNat, (-d).toNat)
  | some (.poison pl n) => (6, pl, n, 0, 0, 0)
  | some (.ctr t k n) => (7, t, k, n, 0, 0)
  | some (.unctr t k n) => (8, t, k, n, 0, 0)
  | some (.loy t n) => (9, t, n, 0, 0, 0)
  | some (.heal t n) => (10, t, n, 0, 0, 0)

def dec (k a b c dp dn : Nat) : Option Prim :=
  if k = 1 then some (.dmg a b) else if k = 2 then some (.dmgPl a b (c == 1)) else if k = 3 then some (.plus a b)
  else if k = 4 then some (.minus a b) else if k = 5 then some (.life a ((dp : Int) - dn)) else if k = 6 then some (.poison a b)
  else if k = 7 then some (.ctr a b c) else if k = 8 then some (.unctr a b c) else if k = 9 then some (.loy a b)
  else if k = 10 then some (.heal a b) else none

theorem dec_enc (x : Option Prim) :
    dec (enc x).1 (enc x).2.1 (enc x).2.2.1 (enc x).2.2.2.1 (enc x).2.2.2.2.1 (enc x).2.2.2.2.2 = x := by
  rcases x with _ | q
  · rfl
  · cases q with
    | dmgPl pl n cmb => cases cmb <;> rfl
    | life pl d => simp only [enc, dec]; simp; omega
    | _ => rfl

/-- the event that comes out of the replacement loop -/
def res (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim)) (q : Prim) (g : Game) : Option Prim :=
  (replace pick (rs g) q).1

theorem wbG_frame (tr : List (Nat × Nat × Nat)) (g : Game) :
    (wbG tr g).objs = g.objs ∧ (wbG tr g).fresh = g.fresh ∧ (wbG tr g).pls = g.pls ∧ (wbG tr g).outside = g.outside ∧
    ((wbG tr g).ctleffs, (wbG tr g).team, (wbG tr g).tshare, (wbG tr g).emp) = (g.ctleffs, g.team, g.tshare, g.emp) := by
  unfold wbG; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wb_book (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim)) (q : Prim) :
    BookOnly (fun g => wbG (replTrace pick (rs g) q) g) := fun g =>
  let h := wbG_frame (replTrace pick (rs g) q) g
  ⟨h.1, Nat.le_of_eq h.2.1.symm, h.2.2⟩


/-- the write-back of the effects that applied (Game.repW, W1) as an effect -/
def wbE (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim)) (q : Prim) : EffI :=
  .gen (fun _ o => o) (fun g => wbG (replTrace pick (rs g) q) g) (fun _ => kept_id') (wb_book pick rs q)

/-- 614-616 + 120.3 for one event of an effect: the replacement/prevention effects `rs` (read from the
game, e.g. shields in the extension store) modify the event first (616.1), the effects that applied
write back, and the resulting event is dealt through the keyword-aware path -/
def dmgRE (src : Nat) (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim)) (q : Prim) : EffI :=
  if nullP q then .prims src [] else
  .look (fun g => (enc (res pick rs q g)).1) fun k => .look (fun g => (enc (res pick rs q g)).2.1) fun a =>
  .look (fun g => (enc (res pick rs q g)).2.2.1) fun b => .look (fun g => (enc (res pick rs q g)).2.2.2.1) fun c =>
  .look (fun g => (enc (res pick rs q g)).2.2.2.2.1) fun dp => .look (fun g => (enc (res pick rs q g)).2.2.2.2.2) fun dn =>
  .seq (wbE pick rs q) (match dec k a b c dp dn with | none => .prims src [] | some q' => primE src q')

theorem wbE_run (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim)) (q : Prim) (g : Game) :
    (wbE pick rs q).run g = wbG (replTrace pick (rs g) q) g := by
  show genRun _ _ g = _
  unfold genRun; rw [map_id', ← (wbG_frame (replTrace pick (rs g) q) g).1]

theorem srcK_wbG (tr : List (Nat × Nat × Nat)) (g : Game) (i : Nat) : srcK (wbG tr g) i = srcK g i := by
  unfold wbG; split <;> rfl

/-- THEOREM (614.1, 615.1, 616.1, 120.4b/d on effect damage): the effect IS the combat path's
`primRD` with the source read as the event happens, for every game, replacement family and event
(unless the replacements turn it into combat damage to a player) -/
theorem dmgRE_eq (src : Nat) (pick : List (Rep Prim) → Prim → Nat) (rs : Game → List (Rep Prim)) (q : Prim) (g : Game)
    (hq : ∀ pl n, res pick rs q g ≠ some (.dmgPl pl n true)) :
    (dmgRE src pick rs q).run g = primRD (srcK g src) pick (rs g) src g q := by
  unfold dmgRE primRD
  by_cases hn : nullP q = true
  · rw [if_pos hn, if_pos hn]; rfl
  · rw [if_neg hn, if_neg hn]
    show (match dec (enc (res pick rs q g)).1 (enc (res pick rs q g)).2.1 (enc (res pick rs q g)).2.2.1
          (enc (res pick rs q g)).2.2.2.1 (enc (res pick rs q g)).2.2.2.2.1 (enc (res pick rs q g)).2.2.2.2.2 with
          | none => EffI.prims src [] | some q' => primE src q').run ((wbE pick rs q).run g) = _
    rw [dec_enc, wbE_run]
    unfold res at hq ⊢
    cases h : (replace pick (rs g) q).1 with
    | none => rfl
    | some q' =>
      simp only
      rw [primE_eq src q' _ (fun pl n e => hq pl n (by rw [h, e])), srcK_wbG]

end CR.EffDmg
