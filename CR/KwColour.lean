import CR.KwLoop
set_option linter.deprecated false
/-!
# GAPS 137 rest: colour (105, 202.2, 613.1e), 704.5m/n protection re-check, ward in the stack
loop (702.21a), player protection (702.16)

* colour: `Perm.color` (printed: `printedColor` = mana symbols + colour indicator), changed in
  layer 5 by `Game.ceffs` (sets / adds, eot ends at cleanup); `colNow` reads it live and
  `Qual.hits` case 5 (a colour) / 6 (colourless) uses it, so "protection from red" works
  everywhere protection is checked (block, damage, attach, target, SBA)
* 704.5m/n: `bfView` gives the SBA view `shield` = host has protection (live) from the
  attachment; an Aura then goes to the graveyard, an Equipment/Fortification falls off
* ward: `wardFires` (in GameTrig.fires) triggers from live kwP6 on a 115.10 target event; on
  the completed pass `wardPay` lets the targeting controller pay {k} from their pool (R.wpay =
  their choice), else `effT` counters the spell/ability
* players: `Pl.prot` quality codes; combat damage to a protected player is not dealt
-/
namespace CR.KwColour
open CR CR.Gm CR.GameValid CR.GameValidStack CR.KwLoop

/-! ## colour, layer 5 -/

/-- 613.1e: a colour-changing effect on object t: "becomes" (st) or "is also" the colours `bits`,
until end of turn if `eot`. Bookkeeping only: every whole-game theorem covers it -/
def colorC (t : Nat) (st : Bool) (bits : Nat) (eot : Bool) : EffI :=
  .book (fun g => { g with ceffs := g.ceffs ++ [(t, st, bits, eot)] }) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem colorC_book (t st bits eot) (g : Game) :
    ((colorC t st bits eot).run g).objs = g.objs ∧ ((colorC t st bits eot).run g).ceffs = g.ceffs ++ [(t, st, bits, eot)] :=
  ⟨rfl, rfl⟩

/-- THEOREM (613.1e, 613.7): the latest "becomes [colours]" effect on s decides its colour -/
theorem becomes_latest (g : Game) (s : SB.Perm) (bits : Nat) (eot : Bool) :
    colNow { g with ceffs := g.ceffs ++ [(s.id, true, bits, eot)] } s = bits := by
  simp [colNow, List.foldl_append]

/-- THEOREM (613.1e): "is also [colour]" keeps every colour it had and adds the new ones -/
theorem also_adds (g : Game) (s : SB.Perm) (bits : Nat) (eot : Bool) :
    colNow { g with ceffs := g.ceffs ++ [(s.id, false, bits, eot)] } s = colNow g s ||| bits := by
  simp [colNow, List.foldl_append]

/-- effects on other objects never change s's colour -/
theorem other_keeps (g : Game) (s : SB.Perm) (t st bits eot) (h : t ≠ s.id) :
    colNow { g with ceffs := g.ceffs ++ [(t, st, bits, eot)] } s = colNow g s := by
  simp [colNow, List.foldl_append, h]

/-- no colour effects: the printed (or copied) colour -/
theorem colNow_base (g : Game) (s : SB.Perm) (h : g.ceffs = []) : colNow g s = s.color := by
  simp [colNow, h]

/-- 202.2: a mana symbol's colour is part of the printed colour -/
theorem printed_has_symbol (syms : List Nat) (ind : Option Nat) (c : Nat) (hc : c ∈ syms) (i : Nat)
    (hi : c.testBit i = true) : (SB.printedColor syms ind).testBit i = true := by
  unfold SB.printedColor
  suffices ∀ (l : List Nat) (a : Nat), (c ∈ l ∨ a.testBit i = true) → (l.foldl (· ||| ·) a).testBit i = true from
    this syms _ (Or.inl hc)
  intro l
  induction l with
  | nil =>
    intro a h
    rcases h with h | h
    · cases h
    · exact h
  | cons x xs ih =>
    intro a h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (by simp [Nat.testBit_or, hi])
      · exact Or.inl h
    · exact Or.inr (by simp [Nat.testBit_or, h])

/-- THEOREM (514.2): cleanup ends every "until end of turn" colour effect and keeps the others -/
theorem cleanup_colour (g : Game) :
    (cleanupG g).ceffs = g.ceffs.filter (fun c => !c.2.2.2) := rfl

/-- the quality "colour c" matches exactly the sources that have colour c NOW -/
theorem hits_colour (g : Game) (c : Nat) (s : SB.Perm) :
    Qual.hits g (5 + 8 * c) s = (colNow g s).testBit c := by
  have h1 : (5 + 8 * c) % 8 = 5 := by omega
  have h2 : (5 + 8 * c) / 8 = c := by omega
  simp [Qual.hits, h1, h2]

/-- THEOREM (702.16 + 613.1e): protection from colour c shields from a source exactly when the
source has colour c after every colour effect, e.g. one that turned it red this turn -/
theorem prot_colour (g : Game) (o : GO) (s : SB.Perm) (c : Nat)
    (hv : (SB.Flag.protection, 5 + 8 * c) ∈ kwP6 g o) (hs : (colNow g s).testBit c = true) :
    protFrom g o s = true :=
  (protFrom_iff g o s).2 ⟨_, hv, rfl, by rw [hits_colour]; exact hs⟩

/-! ## 704.5m/n: attachments whose host has protection from them -/

/-- THEOREM (704.5m + 702.16c): an Aura attached to a permanent that has protection from it is
put into its owner's graveyard by the next SBA check -/
theorem prot_aura_dies (g : Game) (o : SB.Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hs : shieldAtt g t o.id = true) : SB.dies (bfView g) o = true := by
  have : (bfView g).shield t o.id = true := hs
  simp [SB.dies, ha, hat, this]

/-- THEOREM (704.5n + 702.16c): an Equipment/Fortification attached to a permanent that has
protection from it becomes unattached (stays on the battlefield) -/
theorem prot_equip_falls (g : Game) (o : SB.Perm) (t : Nat) (ha : o.aura = false) (hat : o.attached = some t)
    (hs : shieldAtt g t o.id = true) : SB.unatt (bfView g) o = true := by
  have : (bfView g).shield t o.id = true := hs
  simp [SB.unatt, ha, hat, this]

/-- the SBA shield is the live protection check -/
theorem shield_live (g : Game) (t a : Nat) (h o : GO) (hh : objById g t = some h) (ho : objById g a = some o) :
    (bfView g).shield t a = protFrom g h o.p := by
  simp [bfView, shieldAtt, hh, ho]

/-! ## players -/

/-- THEOREM (702.16d for players): combat damage from a source a player has protection from is
not dealt -/
theorem player_prot_no_damage (g : Game) (dealers : List Nat) (src p n : Nat) (asg : List (Nat × Tgt × Nat))
    (h : protDmgPl g src p = true) :
    damageStep g dealers ((src, .pl p, n) :: asg) = damageStep g dealers asg := by
  simp [damageStep, List.filter_cons, dealsNow, h]

theorem player_prot_no_damageR (X : RCtx) (g : Game) (dealers : List Nat) (src p n : Nat) (asg : List (Nat × Tgt × Nat))
    (h : protDmgPl g src p = true) :
    damageStepR X g dealers ((src, .pl p, n) :: asg) = damageStepR X g dealers asg := by
  simp [damageStepR, List.filter_cons, dealsNow, h]

/-! ## ward in the stack loop -/

theorem wardKey_isWard (sid k a : Nat) : isWard (a, wardKey sid k) = true := by
  simp [isWard, wardKey, wardRaw, wardN]; omega

theorem wardKey_sid (sid k a : Nat) : wardSid (a, wardKey sid k) = sid := by
  simp only [wardSid, wardKey, wardRaw, wardN]; omega

theorem wardKey_cost (sid k a : Nat) : wardCostOf (a, wardKey sid k) = min k (wardN - 2) := by
  simp only [wardCostOf, wardKey, wardRaw, wardN]; omega

theorem wardKey_unpaid (sid k a : Nat) : wardCostOf (a, wardKey sid k) ≠ wardN - 1 := by
  rw [wardKey_cost]; simp [wardN]; omega

theorem paid_cost (sid a : Nat) : wardCostOf (a, wardRaw sid (wardN - 1)) = wardN - 1 := by
  simp only [wardCostOf, wardRaw, wardN]; omega

theorem paid_isWard (sid a : Nat) : isWard (a, wardRaw sid (wardN - 1)) = true := by
  simp [isWard, wardRaw, wardN]; omega

theorem paid_sid (sid a : Nat) : wardSid (a, wardRaw sid (wardN - 1)) = sid := by
  simp only [wardSid, wardRaw, wardN]; omega

/-- the entry code names the entry: ability indices below wardM decode exactly -/
theorem ecode_tgt (y : Nat × Nat) (hy : y.2 < wardM) (k a : Nat) : wardTgt (a, wardKey (ecode y) k) = y := by
  unfold wardTgt; rw [wardKey_sid]
  have hm : min y.2 (wardM - 1) = y.2 := Nat.min_eq_left (by omega)
  have hpos : 0 < wardM := by simp [wardM, wardN]
  unfold ecode; rw [hm]
  ext
  · show (y.1 * wardM + y.2) / wardM = y.1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
  · show (y.1 * wardM + y.2) % wardM = y.2
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-- THEOREM (702.21a): when a permanent with ward k (live kwP6) becomes the target of stack entry
(sid, ix) controlled by an opponent, a ward trigger naming that entry with cost k is collected -/
theorem ward_fires (abil) (pre post : Game) (sid c ix : Nat) (o : GO) (k : Nat)
    (ho : o ∈ post.objs) (hb : onBf o = true) (hc : c ≠ o.p.ctrl) (hk : k ∈ wardCosts post o) :
    ⟨o.p.ctrl, (o.p.id, wardKey (ecode (sid, ix)) k)⟩ ∈ fires abil pre post (.target sid o.p.id c ix) := by
  unfold fires
  refine List.mem_append_right _ ?_
  simp only [lookIn, looksBack, Bool.false_eq_true, ite_false, wardFires]
  refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
  have : (c != o.p.ctrl) = true := by simpa using hc
  simp only [hb, beq_self_eq_true, this, Bool.and_self, ite_true]
  exact List.mem_map.mpr ⟨k, hk, rfl⟩

/-- THEOREM (701.6a + 702.21a): an unpaid ward trigger naming a spell counters it (card to graveyard) -/
theorem ward_unpaid_counters (tbl dest tgt legal) (s : WG) (a sid k : Nat) :
    effT tbl dest tgt legal (a, wardKey (ecode (sid, 0)) k) s = counterWG s sid := by
  have h1 := wardKey_isWard (ecode (sid, 0)) k a
  have h2 : (wardCostOf (a, wardKey (ecode (sid, 0)) k) == wardN - 1) = false := by simpa using wardKey_unpaid _ k a
  have h3 := ecode_tgt (sid, 0) (by simp [wardM, wardN]) k a
  simp only [effT, h1, h2, ite_true, Bool.false_eq_true, ite_false, h3, isSpell, beq_self_eq_true]

/-- THEOREM (701.6a + 702.21a): an unpaid ward trigger naming an ability (index ix > 0, below
wardM) counters it: exactly one copy of that entry leaves the stack, everything else stays -/
theorem ward_unpaid_counters_ability (tbl dest tgt legal) (s : WG) (a src ix k : Nat) (h0 : ix ≠ 0) (hix : ix < wardM) :
    effT tbl dest tgt legal (a, wardKey (ecode (src, ix)) k) s = { s with stack := s.stack.erase (src, ix) } := by
  have h1 := wardKey_isWard (ecode (src, ix)) k a
  have h2 : (wardCostOf (a, wardKey (ecode (src, ix)) k) == wardN - 1) = false := by simpa using wardKey_unpaid _ k a
  have h3 := ecode_tgt (src, ix) hix k a
  have h4 : isSpell (src, ix) = false := by simp [isSpell, h0]
  simp only [effT, h1, h2, ite_true, Bool.false_eq_true, ite_false, h3, h4]

/-- the countered ability's entry is removed once (identical entries are interchangeable) -/
theorem ward_ability_count (tbl dest tgt legal) (s : WG) (a src ix k : Nat) (h0 : ix ≠ 0) (hix : ix < wardM)
    (hin : (src, ix) ∈ s.stack) :
    (effT tbl dest tgt legal (a, wardKey (ecode (src, ix)) k) s).stack.count (src, ix) + 1 = s.stack.count (src, ix) := by
  rw [ward_unpaid_counters_ability tbl dest tgt legal s a src ix k h0 hix]
  simp only [List.count_erase_self]
  have := List.count_pos_iff.mpr hin
  omega

/-- THEOREM (702.21a): a paid ward trigger resolves doing nothing -/
theorem ward_paid_nothing (tbl dest tgt legal) (s : WG) (a sid : Nat) :
    effT tbl dest tgt legal (a, wardRaw sid (wardN - 1)) s = s := by
  simp [effT, paid_isWard, paid_cost]

/-- THEOREM (702.21a, 601.2h, 119.4): on the completed round of passes with an unpaid ward trigger
on top, if the targeting controller chooses to pay, has the life and their pool covers the mana
part, exactly that mana and that life are paid and the trigger becomes paid; objects unchanged -/
theorem ward_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (pm : Mana)
    (hst : c.ps.s.stack = x :: rest) (hround : ¬ c.ps.passes + 1 < R.table.n) (hw : isWard x = true)
    (hu : wardCostOf x ≠ wardN - 1) (hc : R.wpay x = true)
    (hl : ((wardCostML x).2 : Int) ≤ lifeAt c.ps.s.g ((ctlOf c.ps.s.g (wardTgt x).1).getD 0))
    (hp : pay (c.pools.getD ((ctlOf c.ps.s.g (wardTgt x).1).getD 0) {}) ⟨{}, (wardCostML x).1⟩ = some pm) :
    (wardPay R c).pools = c.pools.set ((ctlOf c.ps.s.g (wardTgt x).1).getD 0) pm ∧
      (wardPay R c).ps.s.stack = (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest ∧
      (wardPay R c).ps.s.g = lifeG c.ps.s.g ((ctlOf c.ps.s.g (wardTgt x).1).getD 0) (wardCostML x).2 := by
  have hu' : (wardCostOf x != wardN - 1) = true := by simpa using hu
  unfold wardPay
  simp only [hst, hround, decide_false, Bool.not_false, hw, hu', hc, Bool.and_self, ite_true, hl, decide_true, hp]
  simp

/-- THEOREM (702.21a): if the controller doesn't pay (or can't: the pool doesn't cover it), the
pass goes on with the trigger unpaid, and its resolution counters the spell/ability -/
theorem ward_no_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest) (hc : R.wpay x = false) : wardPay R c = c := by
  unfold wardPay; simp [hst, hc]

theorem ward_cant_pay (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest)
    (hp : pay (c.pools.getD ((ctlOf c.ps.s.g (wardTgt x).1).getD 0) {}) ⟨{}, (wardCostML x).1⟩ = none) :
    wardPay R c = c := by
  unfold wardPay; simp only [hst]; split
  · split
    · simp only [hp]
    · rfl
  · rfl

/-- THEOREM (119.4 + 702.21a "Ward—Pay N life"): with less life than N the ward cost can't be paid -/
theorem ward_life_short (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest)
    (hl : lifeAt c.ps.s.g ((ctlOf c.ps.s.g (wardTgt x).1).getD 0) < ((wardCostML x).2 : Int)) :
    wardPay R c = c := by
  unfold wardPay; simp only [hst]; split
  · rw [if_neg (by simp only [decide_eq_true_eq]; omega)]
  · rfl

/-- a ward parameter wardLife + N (N < wardLife - 1) is "Pay N life": no mana, N life -/
theorem ward_life_param (sid N a : Nat) (h : N + 2 < wardLife) :
    wardCostML (a, wardKey sid (wardLife + N)) = (0, N) := by
  simp only [wardCostML, wardKey_cost]
  rw [Nat.min_eq_left (by simp only [wardLife, wardN] at *; omega)]
  simp

/-- a ward parameter k < wardLife is generic mana {k}, no life -/
theorem ward_mana_param (sid k a : Nat) (h : k < wardLife) :
    wardCostML (a, wardKey sid k) = (k, 0) := by
  simp only [wardCostML, wardKey_cost]
  rw [Nat.min_eq_left (by simp only [wardLife, wardN] at *; omega)]
  simp [Nat.not_le.mpr h]

/-- paying life changes only life totals and events: objects, ids, zones are untouched -/
theorem lifeG_objs (g : Game) (pl n : Nat) : (lifeG g pl n).objs = g.objs ∧ (lifeG g pl n).fresh = g.fresh := ⟨rfl, rfl⟩

/-- THEOREM (613.1f + 702.21): after a latest "loses all abilities" a permanent has no ward, so
targeting it triggers nothing (no ward instances in kwP6) -/
theorem lost_ward_no_trigger (g : Game) (sid c : Nat) (o : GO) (h : wardCosts g o = []) :
    ∀ w ∈ (if onBf o && o.p.id == o.p.id && c != o.p.ctrl then (wardCosts g o).map
      (fun k => (⟨o.p.ctrl, (o.p.id, wardKey sid k)⟩ : Waiting (Nat × Nat))) else []), False := by
  intro w hw; rw [h] at hw; split at hw <;> cases hw

end CR.KwColour
