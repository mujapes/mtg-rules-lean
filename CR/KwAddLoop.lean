import CR.ActLimit
import CR.CardTypesP3
import CR.EffDraw
/-!
# Additional-cost and crew-shaped keywords on the loop: 702.172 spree, 702.174 gift, 702.171 saddle (R29)

* 702.172a spree: "choose one or more modes; as an additional cost, pay the costs of those modes".
  The loop's cast input chooses additional costs (`adds`, 601.2b, each at most once: costChoiceOK)
  and hands them to the resolving effect (`Rules.effMX k md x adds`). A spree card is card data whose
  i-th additional cost is mode i's cost and whose effect runs the chosen modes' parts in printed order
  (700.2: modes are performed in the order written): `spreeE`, spree_run (exactly the chosen parts,
  printed order), spree_cost (total = base plus the chosen modes' costs), spreeOK (one or more).
  702.172b: symbols only, no separate statement.
* 702.174a/b/j/k gift: the promise is a zero-cost additional cost (index gi); on an instant or sorcery
  the gift effect happens before any other part of the spell (702.174j): `giftE`, gift_first,
  gift_not_promised. 702.174d-i: the gift kinds are ordinary loop effects for the chosen player
  (`giftCard` = EffI.draw, 121.1; Food/Treasure/Fish/Octopus = EffI.token with the profile as card
  data under that player, `giftTok`); "an extra turn" (702.174g) and the permanent form's ETB
  trigger "if its gift cost was paid" (702.174b) are GAPS 337; 702.174c "gives a gift" triggers: GAPS 337.
  702.174m targets only if promised: covered by the general 601.2c rule (ntg per mode/adds is card
  data), no separate statement.
* 702.171a saddle N: the crew-shaped cost (Ab.crew: tap other untapped creatures you control with
  total power N or greater; crewOK) at sorcery speed (Ab.sorc): saddleAb; saddle_short (refused
  below N), saddle_not_self (the permanent can't saddle itself, "other"), saddle_sorcery (only as a
  sorcery, 307.1), saddle_taps (702.171c: the creatures that saddle it are exactly the tapped list).
  The "saddled" designation (702.171b) is GAPS 337 (SBAP1.Desig has no saddled).
-/
namespace CR.KwAddLoop
open CR CR.Gm CR.GameValid CR.GameValidAll

/-! ## 702.172 spree -/

/-- the parts of the modes chosen (by additional-cost index), in printed order -/
def spreeParts (parts : List EffI) (adds : List Nat) : List EffI :=
  ((List.range parts.length).filter (fun i => adds.contains i)).filterMap (fun i => parts[i]?)

/-- run a list of effects in order -/
def seqAll : List EffI → EffI
  | [] => .prims 0 []
  | e :: es => .seq e (seqAll es)

/-- 702.172a: the resolving effect of a spree spell given the chosen modes -/
def spreeE (parts : List EffI) (adds : List Nat) : EffI := seqAll (spreeParts parts adds)

theorem seqAll_run : ∀ (l : List EffI) (g : Game), (seqAll l).run g = l.foldl (fun g e => e.run g) g
  | [], g => by simp [seqAll, EffI.run, runPrims]
  | e :: es, g => by simp only [seqAll, EffI.run, List.foldl_cons]; exact seqAll_run es _

/-- THEOREM (702.172a, 700.2): the spree spell does exactly the chosen modes, in printed order -/
theorem spree_run (parts : List EffI) (adds : List Nat) (g : Game) :
    (spreeE parts adds).run g = (spreeParts parts adds).foldl (fun g e => e.run g) g := seqAll_run _ _

/-- a mode not chosen is not done; a chosen one is -/
theorem spree_mem (parts : List EffI) (adds : List Nat) (i : Nat) (e : EffI) (hi : parts[i]? = some e) :
    i ∈ adds → e ∈ spreeParts parts adds := by
  intro ha
  have hl : i < parts.length := by
    rcases Nat.lt_or_ge i parts.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi
  simp only [spreeParts, List.mem_filterMap, List.mem_filter, List.mem_range]
  exact ⟨i, ⟨hl, by simp [ha]⟩, hi⟩

/-- 702.172a "one or more": a legal spree choice picks at least one mode -/
def spreeOK (adds : List Nat) : Bool := !adds.isEmpty

/-- no mode chosen: nothing would be done (why the rule demands one or more) -/
theorem spree_none (parts : List EffI) : spreeParts parts [] = [] := by
  simp [spreeParts]

/-- THEOREM (702.172a, 601.2f): the total cost is the base cost plus each chosen mode's cost -/
theorem spree_cost (R : Rules) (nm : Nat) (adds : List Nat) :
    costA R nm none adds nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j { colored := {}, generic := 0 })) (R.cost nm) := by
  simp [costA]

/-! ## 702.174 gift -/

/-- 702.174j: if the gift was promised (additional cost gi chosen), the gift effect first -/
def giftE (gi : Nat) (gift rest : EffI) (adds : List Nat) : EffI :=
  if adds.contains gi then .seq gift rest else rest

/-- THEOREM (702.174j): a promised gift happens before the rest of the spell -/
theorem gift_first (gi : Nat) (gift rest : EffI) (adds : List Nat) (h : gi ∈ adds) (g : Game) :
    (giftE gi gift rest adds).run g = rest.run (gift.run g) := by
  simp [giftE, h, EffI.run]

/-- THEOREM (702.174a/b): no promise, no gift -/
theorem gift_not_promised (gi : Nat) (gift rest : EffI) (adds : List Nat) (h : gi ∉ adds) (g : Game) :
    (giftE gi gift rest adds).run g = rest.run g := by
  simp [giftE, h]

/-- 702.174e "gift a card": the chosen player draws a card -/
def giftCard (pl : Nat) : EffI := .draw pl

/-- With an available card, a promised card gift gives the recipient their
top card before the rest of the spell's instructions. -/
theorem giftCard_promised (gi pl : Nat) (rest : EffI) (adds : List Nat) (g : Game)
    (promise : gi ∈ adds) (hasCard : g.objs.any (isZ .library pl) = true)
    (living : liveP g pl = true) :
    (giftE gi (giftCard pl) rest adds).run g =
      rest.run (drawEvG pl ((EffI.first (isZ .library pl) .hand).run g)) := by
  rw [gift_first _ _ _ _ promise]
  exact congrArg rest.run (EffDraw.draw_some pl g hasCard living)

/-- The gift attempts the draw even if the chosen player's library is empty. -/
theorem giftCard_empty (pl : Nat) (g : Game)
    (empty : g.objs.any (isZ .library pl) = false) (p : SB.Pl)
    (found : g.pls[pl]? = some p) (living : p.lost = false) :
    ((giftCard pl).run g).pls[pl]? = some { p with drewEmpty := true } :=
  EffDraw.draw_none_flag pl g empty p found living

/-- 702.174d/f/h/i: the chosen player creates the token (profile = card data: Food, tapped Fish,
Treasure, 8/8 Octopus) -/
def giftTok (pl : Nat) (prof : SB.Perm) : EffI := .under (.token prof) pl

/-- the gift token is the next object -/
theorem giftTok_fresh (pl : Nat) (prof : SB.Perm) (g : Game) (hl : liveP g pl = true) :
    ((giftTok pl prof).run g).fresh = g.fresh + 1 := by
  simp [giftTok, EffI.run, onObj, create, hl]

/-! ## 702.171 saddle -/

/-- 702.171a saddle N: tap other untapped creatures you control with total power N or more,
activate only as a sorcery (mana part: none) -/
def saddleAb (n : Nat) : Ab := { mana := { colored := {}, generic := 0 }, crew := some n, sorc := true }

/-- THEOREM (702.171a): saddling with total power under N does nothing -/
theorem saddle_short (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some (saddleAb n))
    (hs : (cs.map (powOf c.ps.s.g)).sum < n) : activate abil m c pl src k cs = c :=
  CardTypes.crew_short abil m c pl src k cs o _ n hf hc ha rfl hs

/-- THEOREM (702.171a "other"): a permanent can't saddle itself -/
theorem saddle_not_self (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some (saddleAb n))
    (hs : src ∈ cs) : activate abil m c pl src k cs = c :=
  CardTypes.crew_not_self abil m c pl src k cs o _ n hf hc ha rfl hs

/-- THEOREM (702.171a): only as a sorcery (307.1: own main phase, empty stack) -/
theorem saddle_sorcery (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (n : Nat)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some (saddleAb n))
    (ht : (m && (seatAllowed c.ps.s.g c.ps.active pl) && c.ps.s.stack.isEmpty) = false) : activate abil m c pl src k cs = c := by
  have hb : mayCast ((saddleAb n).sorc || (saddleAb n).loy.isSome) m (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false := by
    simp only [saddleAb, mayCast, Bool.true_or, Bool.not_true, Bool.false_or]; exact ht
  unfold activate actBf
  split
  · rfl
  · rw [hf]; dsimp only; rw [if_neg (show ¬ (o.p.ctrl ≠ pl) from fun h => h hc)]; rw [ha]; dsimp only; rw [if_pos (by simp [hb])]

/-- THEOREM (702.171c): the creatures that saddle it are exactly the ones tapped for the cost -/
theorem saddle_taps (n : Nat) (cs : List Nat) : crewCs (saddleAb n) cs = cs := CardTypes.crew_taps cs _ rfl

end CR.KwAddLoop
