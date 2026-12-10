import CR.Game
/-!
# 109.2-109.5 on the real Game: what a description means, characteristics, controller, "you"

* 109.2/109.2a-c: a description's zone scope from its words (type word alone = permanent on the
  battlefield; "card" + zone = that zone; "spell" = stack; "source" = any zone)
* 109.3: characteristics are a fixed projection of the object; tapped status, controller,
  attachment, damage, counters are not characteristics
* 109.4: only objects on the stack or battlefield have a controller (108.4)
* 109.5: "you" = the controller, or the owner if it has none (= holderOf, 108.4a)
-/
namespace CR.Gm
open CR

/-- the words of an object description that 109.2 reads -/
structure Desc where
  card : Bool := false
  spell : Bool := false
  source : Bool := false
  zone : Option Zone := none

/-- 109.2: may an object in zone z match the description? Precedence: "source" (109.2c, any zone),
then "spell" (109.2b, stack), then a named zone (109.2a), then the default (109.2: battlefield).
"card" with no zone named is not settled by 109.2: OWN CALL (HOLES-FILLED R15-1) any zone. -/
def inScope (d : Desc) (z : Zone) : Bool :=
  if d.source then true
  else if d.spell then z == .stack
  else match d.zone with
    | some z' => z == z'
    | none => if d.card then true else z == .battlefield

/-- the objects of the game a description can mean -/
def described (g : Game) (d : Desc) : List GO := g.objs.filter fun o => inScope d o.zone

/-- 109.2: a bare type word only ever means permanents on the battlefield -/
theorem bare_bf (g : Game) (o : GO) (h : o ∈ described g {}) : o.zone = .battlefield := by
  simp [described, inScope] at h; exact h.2

/-- 109.2b: "spell" only means objects on the stack -/
theorem spell_stack (g : Game) (d : Desc) (hs : d.source = false) (hp : d.spell = true) (o : GO)
    (h : o ∈ described g d) : o.zone = .stack := by
  simp [described, inScope, hs, hp] at h; exact h.2

/-- 109.2a: "card" + zone means exactly the objects in that zone -/
theorem card_zone (g : Game) (z : Zone) (o : GO) :
    o ∈ described g { card := true, zone := some z } ↔ o ∈ g.objs ∧ o.zone = z := by
  simp [described, inScope]

/-- 109.2c: "source" means objects in any zone -/
theorem source_any (g : Game) (d : Desc) (hs : d.source = true) : described g d = g.objs := by
  simp [described, inScope, hs]

/-- a named zone narrows the default: never wider than that zone (unless "source"/"spell") -/
theorem zone_only (g : Game) (d : Desc) (z : Zone) (hs : d.source = false) (hp : d.spell = false)
    (hz : d.zone = some z) (o : GO) (h : o ∈ described g d) : o.zone = z := by
  simp [described, inScope, hs, hp, hz] at h; exact h.2

/-! ## 109.3 characteristics -/

/-- 109.3: name, colour (incl. indicator), card types, subtypes, abilities (keyword bits and
parameterised keywords), power, toughness, printed loyalty, printed defense -/
def chars (p : SB.Perm) := (p.name, p.color, p.ctype, p.subs, p.kw, p.kwp, p.power, p.tough, p.loyP, p.defP)

/-- 109.3: tapping/untapping, a change of controller, attaching, marked damage and counters are
not characteristics: changing any of them keeps the characteristics -/
theorem chars_status (p : SB.Perm) (t : Bool) (c : Nat) (a : Option Nat) (dmg pl mi : Nat) (cs : List Nat) :
    chars { p with tapped := t, ctrl := c, attached := a, damage := dmg, plus := pl, minus := mi, ctrs := cs } = chars p := rfl

/-- 109.3 + 108.3: the owner and the zone are not characteristics either -/
theorem chars_zone_owner (o : GO) (z : Zone) (w : Nat) : chars { o with zone := z, owner := w }.p = chars o.p := rfl

/-! ## 109.4 controller, 109.5 "you" -/

/-- 109.4: the controller, if the object has one -/
def controllerOf (o : GO) : Option Nat :=
  if o.zone == .battlefield || o.zone == .stack then some o.p.ctrl else none

/-- 109.4: an object has a controller iff it is on the battlefield or the stack -/
theorem has_ctrl_iff (o : GO) : (controllerOf o).isSome ↔ (o.zone = .battlefield ∨ o.zone = .stack) := by
  unfold controllerOf; cases h : o.zone <;> simp

/-- 109.4: objects in any other zone are controlled by no player -/
theorem no_ctrl (o : GO) (hb : o.zone ≠ .battlefield) (hs : o.zone ≠ .stack) : controllerOf o = none := by
  unfold controllerOf; cases h : o.zone <;> simp_all

/-- 109.5: "you" on an object = its controller, or its owner if it has no controller -/
def you (o : GO) : Nat := (controllerOf o).getD o.owner

/-- 109.5 is the 108.4a answer: "you" = holderOf -/
theorem you_holder (o : GO) : you o = holderOf o := by
  unfold you controllerOf holderOf; split <;> simp_all

theorem you_ctrl (o : GO) (h : o.zone = .battlefield ∨ o.zone = .stack) : you o = o.p.ctrl := by
  rcases h with h | h <;> simp [you, controllerOf, h]

theorem you_owner (o : GO) (hb : o.zone ≠ .battlefield) (hs : o.zone ≠ .stack) : you o = o.owner := by
  simp [you, no_ctrl o hb hs]

/-- 109.5: for a permanent, "you" follows control changes (layer 2) and nothing else -/
theorem you_follows_control (o : GO) (hb : o.zone = .battlefield) (c : Nat) : you { o with p := { o.p with ctrl := c } } = c := by
  simp [you, controllerOf, hb]

end CR.Gm
