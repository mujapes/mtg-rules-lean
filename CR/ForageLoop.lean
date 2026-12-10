import CR.Forage
import CR.GameValidP3
/-!
# 701.61a forage on the real game (R24; connects the standalone CR/Forage, GAPS 306 style)

The standalone rule (Forage.forageOK over lists of card ids) is read off the real `Game`:
* `gyOf g pl` = the ids of the cards in pl's graveyard, `foodsOf isFood g pl` = the Food
  permanents pl controls (`isFood` = the Food subtype test, card data)
* the chosen option runs on the loop's effects: three `EffI.move _ .exile` (701.61a "exile three
  cards from your graveyard") or `EffI.sacrifice` of the Food (701.21a)
* forage_game_impossible: with fewer than three cards in the graveyard and no Food, no option can be
  chosen (701.61a + 118.3 when foraging is a cost; Forage.forage_impossible on the real lists)
-/
namespace CR.ForageLoop
open CR CR.Gm CR.GameValid CR.Forage

def gyOf (g : Game) (pl : Nat) : List Nat := (g.objs.filter (isZ .graveyard pl)).map (·.p.id)

def foodsOf (isFood : GO → Bool) (g : Game) (pl : Nat) : List Nat :=
  (g.objs.filter (fun o => onBf o && o.p.ctrl == pl && isFood o)).map (·.p.id)

/-- the option as a loop effect -/
def forageE : Fo → EffI
  | .exile3 cs => cs.foldr (fun c e => .seq (.move c .exile) e) (.prims 0 [])
  | .sacFood f => .sacrifice f

def forageOKG (isFood : GO → Bool) (g : Game) (pl : Nat) (o : Fo) : Bool := forageOK (gyOf g pl) (foodsOf isFood g pl) o

/-- 701.61a/118.3: nothing to forage with: no option is possible -/
theorem forage_game_impossible (isFood : GO → Bool) (g : Game) (pl : Nat) (o : Fo)
    (hg : (gyOf g pl).length < 3) (hf : foodsOf isFood g pl = []) (hd : (gyOf g pl).Nodup) :
    forageOKG isFood g pl o = false :=
  forage_impossible _ _ o hg hf hd

/-- the Food option runs the loop's sacrifice (701.21a: indestructible does not stop it) -/
theorem forage_food_run (f : Nat) (g : Game) : (forageE (.sacFood f)).run g = sacZ g f id := rfl

/-- the exile option: the three chosen cards are exiled one after another (each a new object, 400.7) -/
theorem forage_exile_run (a b c : Nat) (g : Game) :
    (forageE (.exile3 [a, b, c])).run g =
      (EffI.move c .exile).run ((EffI.move b .exile).run ((EffI.move a .exile).run g)) := rfl

/-- an option naming cards outside the graveyard is not possible -/
theorem forage_not_gy (isFood : GO → Bool) (g : Game) (pl : Nat) (cs : List Nat) (c : Nat) (hc : c ∈ cs)
    (hn : c ∉ gyOf g pl) : forageOKG isFood g pl (.exile3 cs) = false := by
  unfold forageOKG forageOK
  have : cs.all (gyOf g pl).contains = false := by
    rw [List.all_eq_false]; exact ⟨c, hc, by simpa using hn⟩
  simp [this]

/-- a Food that pl does not control on the battlefield can't be sacrificed for it -/
theorem forage_not_food (isFood : GO → Bool) (g : Game) (pl f : Nat) (hn : f ∉ foodsOf isFood g pl) :
    forageOKG isFood g pl (.sacFood f) = false := by
  simp [forageOKG, forageOK, hn]

end CR.ForageLoop
