import CR.Game
/-!
# Keyword actions that move permanents: 701.8 destroy, 701.21 sacrifice, 701.13 exile

* 400.7 a permanent that changes zones becomes a new object, with a zone event
* 701.8a destroy = battlefield -> owner's graveyard; 702.12b indestructible: not destroyed
* 701.21a sacrifice = its controller moves it to the graveyard; not destruction, so
          indestructible does not stop it (701.21a / 702.12b)
* 701.13a exile = to the exile zone (any permanent, indestructible or not)
* a missing object (already gone) = nothing happens (101.3, 608.2b-style)
-/
namespace CR.Gm
open CR

def findBf (g : Game) (t : Nat) : Option GO := g.objs.find? fun o => o.p.id == t && onBf o

/-- battlefield -> zone z as a new object, attachments cleared, one zone event. -/
def moveBf (g : Game) (t : Nat) (z : Zone) : Game :=
  match findBf g t with
  | none => g
  | some o =>
    { g with objs := g.objs.filter (fun x => x.p.id != t) ++
               [{ o with zone := z, p := (({ o.p with id := g.fresh, attached := none, ctrl := zctl o z }).setF SB.Flag.sick).printed }],
             fresh := g.fresh + 1,
             evs := g.evs ++ [.zone t g.fresh .battlefield z] }

def destroy (g : Game) (t : Nat) : Game :=
  match findBf g t with
  | some o => if o.p.has SB.Flag.indestr then g else moveBf g t .graveyard
  | none => g

def sacrifice (g : Game) (pl t : Nat) : Game :=
  match findBf g t with
  | some o => if o.p.ctrl == pl then moveBf g t .graveyard else g
  | none => g

def exileP (g : Game) (t : Nat) : Game := moveBf g t .exile

/-! ## Theorems (all states) -/

/-- 702.12b: destroying an indestructible permanent changes nothing. -/
theorem destroy_indestr (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = true) : destroy g t = g := by
  simp only [SB.Perm.has] at hi; simp [destroy, hf, hi]

/-- 701.21a: sacrifice ignores indestructible: the controller's permanent always moves. -/
theorem sacrifice_moves (g : Game) (pl t : Nat) (o : GO) (hf : findBf g t = some o) (hc : o.p.ctrl = pl) :
    sacrifice g pl t = moveBf g t .graveyard := by
  simp [sacrifice, hf, hc]

/-- 701.21a: only its controller can sacrifice it. -/
theorem sacrifice_own (g : Game) (pl t : Nat) (o : GO) (hf : findBf g t = some o) (hc : o.p.ctrl ≠ pl) :
    sacrifice g pl t = g := by
  simp [sacrifice, hf, hc]

/-- 400.7: a moved permanent becomes exactly one new object with one zone event. -/
theorem move_event (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    (moveBf g t z).fresh = g.fresh + 1 ∧
    (moveBf g t z).evs = g.evs ++ [.zone t g.fresh .battlefield z] := by
  simp [moveBf, hf]

/-- the old id is gone after the move (if ids were unique it now names nothing). -/
theorem move_old_gone (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o)
    (hfresh : g.fresh ≠ t) : ∀ x ∈ (moveBf g t z).objs, x.p.id ≠ t := by
  intro x hx; simp [moveBf, hf] at hx
  rcases hx with ⟨_, h⟩ | rfl
  · simpa using h
  · simpa using hfresh

/-- nothing there: no action does anything. -/
theorem move_gone_noop (g : Game) (pl t : Nat) (z : Zone) (h : findBf g t = none) :
    moveBf g t z = g ∧ destroy g t = g ∧ sacrifice g pl t = g := by
  simp [moveBf, destroy, sacrifice, h]

end CR.Gm
