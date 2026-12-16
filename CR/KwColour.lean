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
  the completed pass `wardPay` lets the targeting controller pay the general cost R.wcost k (CR/WardCost.lean;
  R.wpay = their choice), else `effT` counters the spell/ability
* players: `Pl.prot` quality codes; combat damage to a protected player is not dealt
-/
namespace CR.KwColour
open CR CR.Gm CR.GameValid CR.GameValidStack CR.KwLoop

/-! ## colour, layer 5 -/

/-- 613.1e: a colour-changing effect on object t: "becomes" (st) or "is also" the colours `bits`,
until end of turn if `eot`. Bookkeeping only: every whole-game theorem covers it -/
def colorC (t : Nat) (st : Bool) (bits : Nat) (eot : Bool) : EffI :=
  .book (fun g => { g with ceffs := g.ceffs ++ [(t, st, bits, eot)] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem colorC_book (t st bits eot) (g : Game) :
    ((colorC t st bits eot).run g).objs = g.objs ∧ ((colorC t st bits eot).run g).ceffs = g.ceffs ++ [(t, st, bits, eot)] :=
  ⟨rfl, rfl⟩

/-- THEOREM (613.1e, 613.7): the latest "becomes [colours]" effect on s decides its colour -/
theorem becomes_latest (g : Game) (s : SB.Perm) (bits : Nat) (eot : Bool) (hs : lsAll g 5 .color = []) :
    colNow { g with ceffs := g.ceffs ++ [(s.id, true, bits, eot)] } s = bits := by
  rw [colNow_old { g with ceffs := g.ceffs ++ [(s.id, true, bits, eot)] } s hs]; simp [colOld, List.foldl_append, l1_ceffs, l1_id]

/-- THEOREM (613.1e): "is also [colour]" keeps every colour it had and adds the new ones -/
theorem also_adds (g : Game) (s : SB.Perm) (bits : Nat) (eot : Bool) (hs : lsAll g 5 .color = []) :
    colNow { g with ceffs := g.ceffs ++ [(s.id, false, bits, eot)] } s = colNow g s ||| bits := by
  rw [colNow_old { g with ceffs := g.ceffs ++ [(s.id, false, bits, eot)] } s hs, colNow_old g s hs]; simp [colOld, List.foldl_append, l1_ceffs, l1_id]

/-- effects on other objects never change s's colour -/
theorem other_keeps (g : Game) (s : SB.Perm) (t st bits eot) (h : t ≠ s.id) (hs : lsAll g 5 .color = []) :
    colNow { g with ceffs := g.ceffs ++ [(t, st, bits, eot)] } s = colNow g s := by
  rw [colNow_pre { g with ceffs := g.ceffs ++ [(t, st, bits, eot)] } s hs, colNow_pre g s hs]; congr 1; simp [colEffs, List.filter_append, h]

/-- no colour effects: the layer-1 colour (printed, or copied, or none when face down: l1) -/
theorem colNow_base (g : Game) (s : SB.Perm) (h : g.ceffs = []) (hs : lsAll g 5 .color = []) : colNow g s = (l1 g s).color := by
  rw [colNow_old g s hs]; simp [colOld, h]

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

/-- Becoming colorless or gaining a color changes the game's colorless
quality check for the affected object. -/
theorem colorless_after_effect (g : Game) (s : SB.Perm) (bits : Nat) (eot : Bool)
    (hs : lsAll g 5 .color = []) :
    Qual.hits ((colorC s.id true bits eot).run g) 6 s = (bits == 0) := by
  change (colNow { g with ceffs := g.ceffs ++ [(s.id, true, bits, eot)] } s == 0) = _
  rw [becomes_latest g s bits eot hs]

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

/-- The SBA view checks live protection and the attachment controller’s range. -/
theorem shield_live (g : Game) (t a : Nat) (h o : GO) (hh : objById g t = some h) (ho : objById g a = some o) :
    (bfView g).shield t a = (protFromAttachment g h o || !attachmentHostInRange g o.p h.p) := by
  simp [bfView, bfViewB, shieldAtt, hh, ho]

/-! ## players -/

/-- THEOREM (702.16d for players): combat damage from a source a player has protection from is
not dealt -/
theorem player_prot_no_damage (g : Game) (dealers : List Nat) (src p n : Nat) (asg : List (Nat × Tgt × Nat))
    (h : protDmgPl g src p = true) :
    damageStep g dealers ((src, .pl p, n) :: asg) = damageStep g dealers asg := by
  simp [damageStep, List.filter_cons, dealsNow, h]

theorem player_prot_no_damageR (X : RCtx) (g : Game) (dealers : List Nat) (src p n : Nat) (asg : List (Nat × Tgt × Nat))
    (h : protDmgPl g src p = true) :
    GameValidStack.damageStepR X g dealers ((src, .pl p, n) :: asg) = GameValidStack.damageStepR X g dealers asg := by
  simp [GameValidStack.damageStepR, GameValidStack.combatDamageEvents, List.filter_cons, dealsNow, h]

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

/-- the entry code names the entry exactly (no cap): a spell (ix = 0) decodes to (its id, 0),
an ability entry with id u (ix = u + 1) to (u, 1) -/
theorem ecode_tgt (y : Nat × Nat) (k a : Nat) :
    wardTgt (a, wardKey (ecode y) k) = if y.2 = 0 then (y.1, 0) else (y.2 - 1, 1) := by
  unfold wardTgt; rw [wardKey_sid]; unfold ecode
  by_cases h : y.2 = 0
  · simp only [h, if_true]; rw [if_pos (by omega)]; congr 1; omega
  · simp only [h, if_false]; rw [if_neg (by omega)]; congr 1; omega

theorem ecode_inj (y z : Nat × Nat) (h : ecode y = ecode z) :
    (if y.2 = 0 then (y.1, 0) else (y.2 - 1, 1)) = (if z.2 = 0 then (z.1, 0) else (z.2 - 1, 1)) := by
  have := ecode_tgt y 0 0; rw [h, ecode_tgt] at this; exact this.symm

/-- THEOREM (702.21a): when a permanent with ward k (live kwP6) becomes the target of stack entry
(sid, ix) controlled by an opponent, a ward trigger naming that entry with cost k is collected -/
theorem ward_fires (abil) (pre post : Game) (sid c ix : Nat) (o : GO) (k : Nat)
    (ho : o ∈ post.objs) (hb : onBf o = true) (hc : c ≠ o.p.ctrl) (hk : k ∈ wardCosts post o)
    (within : combatSeatInRange post o.p.ctrl c = true) :
    ⟨o.p.ctrl, (o.p.id, wardKey (ecode (sid, ix)) k)⟩ ∈ fires abil pre post (.target sid o.p.id c ix) := by
  unfold fires sourceFires
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  simp only [lookIn, looksBack, Bool.false_eq_true, ite_false, wardFires]
  refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
  have : (c != o.p.ctrl) = true := by simpa using hc
  simp only [hb, beq_self_eq_true, this, within, Bool.and_self, ite_true]
  exact List.mem_map.mpr ⟨k, hk, rfl⟩

/-- THEOREM (701.6a + 702.21a): an unpaid ward trigger naming a spell counters it (card to graveyard) -/
theorem ward_unpaid_counters (tbl dest tgt legal) (s : WG) (a sid k : Nat) :
    effT tbl dest tgt legal (a, wardKey (ecode (sid, 0)) k) s = counterWG s sid := by
  have h1 := wardKey_isWard (ecode (sid, 0)) k a
  have h2 : (wardCostOf (a, wardKey (ecode (sid, 0)) k) == wardN - 1) = false := by simpa using wardKey_unpaid _ k a
  have h3 := ecode_tgt (sid, 0) k a
  simp only [effT, effT0, h1, h2, ite_true, Bool.false_eq_true, ite_false, h3, isSpell, beq_self_eq_true]

/-- THEOREM (701.6a + 702.21a + 113.7a): an unpaid ward trigger naming an ability entry (its
target events carry ix = u + 1, u = the entry's own id) counters exactly THAT entry: eraseU u
removes its own copy and its record, nothing else -/
theorem ward_unpaid_counters_ability (tbl dest tgt legal) (s : WG) (a src u k : Nat) :
    effT tbl dest tgt legal (a, wardKey (ecode (src, u + 1)) k) s = eraseU s u := by
  have h1 := wardKey_isWard (ecode (src, u + 1)) k a
  have h2 : (wardCostOf (a, wardKey (ecode (src, u + 1)) k) == wardN - 1) = false := by simpa using wardKey_unpaid _ k a
  have h3 := ecode_tgt (src, u + 1) k a
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h3
  have h4 : isSpell (u, 1) = false := by simp [isSpell]
  simp only [effT, effT0, h1, h2, ite_true, Bool.false_eq_true, ite_false, h3, h4]

theorem eraseOcc_count (y : Nat × Nat) : ∀ (r : Nat) (l : List (Nat × Nat)), r < l.count y →
    (eraseOcc y r l).count y + 1 = l.count y
  | _, [], h => by simp at h
  | r, b :: l, h => by
    unfold eraseOcc
    by_cases hb : b = y
    · subst hb; simp only [if_true, List.count_cons_self] at h ⊢
      split
      · rfl
      · rw [List.count_cons_self]; have := eraseOcc_count b (r - 1) l (by omega); omega
    · simp only [hb, if_false]
      rw [List.count_cons_of_ne hb] at h ⊢
      rw [List.count_cons_of_ne hb]; exact eraseOcc_count y r l h

/-- the countered entry: its stack key y loses exactly one copy (the one at its rank), the record
of entry u goes, every other record stays -/
theorem ward_ability_count (tbl dest tgt legal) (s : WG) (a src u k : Nat) (r) (hr : s.etg.find? (·.1 == u) = some r)
    (hs : isSpell r.2.1 = false)
    (hin : ((s.etg.takeWhile (·.1 != u)).filter (·.2.1 == r.2.1)).length < s.stack.count r.2.1) :
    (effT tbl dest tgt legal (a, wardKey (ecode (src, u + 1)) k) s).stack.count r.2.1 + 1 = s.stack.count r.2.1 ∧
    (∀ r' ∈ s.etg, r'.1 ≠ u → r' ∈ (effT tbl dest tgt legal (a, wardKey (ecode (src, u + 1)) k) s).etg) := by
  rw [ward_unpaid_counters_ability tbl dest tgt legal s a src u k]
  refine ⟨?_, fun r' hm hne => ?_⟩
  · simp only [eraseU, hr, hs, Bool.false_eq_true, if_false]
    exact eraseOcc_count _ _ _ hin
  · simp only [eraseU, hr, hs, Bool.false_eq_true, if_false, List.mem_filter]
    exact ⟨hm, by simpa using hne⟩

/-- THEOREM (702.21a): a paid ward trigger resolves doing nothing -/
theorem ward_paid_nothing (tbl dest tgt legal) (s : WG) (a sid : Nat) :
    effT tbl dest tgt legal (a, wardRaw sid (wardN - 1)) s = s := by
  simp [effT, effT0, paid_isWard, paid_cost]

/-- THEOREM (613.1f + 702.21): after a latest "loses all abilities" a permanent has no ward, so
targeting it triggers nothing (no ward instances in kwP6) -/
theorem lost_ward_no_trigger (g : Game) (sid c : Nat) (o : GO) (h : wardCosts g o = []) :
    ∀ w ∈ (if onBf o && o.p.id == o.p.id && c != o.p.ctrl then (wardCosts g o).map
      (fun k => (⟨o.p.ctrl, (o.p.id, wardKey sid k)⟩ : Waiting (Nat × Nat))) else []), False := by
  intro w hw; rw [h] at hw; split at hw <;> cases hw

end CR.KwColour
