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

/-- battlefield -> zone z as a new object, attachments cleared, one zone event.
W1: 613.7d the new object gets a timestamp as it enters (ts = its new id, the loop's clock g.fresh);
400.7/707.2/712.6a it is no longer a copy and has its normal characteristics (leaveP, GO.cvo cleared);
608.2h/113.7a its last known information (the record as it last existed on the battlefield) is kept in Game.lki -/
def moveBf (g : Game) (t : Nat) (z : Zone) : Game :=
  match findBf g t with
  | none => g
  | some o =>
    let p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o z, ts := g.fresh }).reborn
    let card := { o with zone := z, cvo := none, rgn := [], p }
    let event := Event.zone t g.fresh .battlefield z
    { g with objs := g.objs.filter (fun x => x.p.id != t) ++ [card],
             fresh := g.fresh + 1, evs := g.evs ++ [event], lki := g.lki ++ [lastKnownPerm g o],
             ext := if z = .graveyard then descentExt g.tbase g.cleanups g.ext [card] [event] else g.ext }

/-- 122.1h: where a permanent goes when it would be put into a graveyard from the battlefield:
exile if it has a finality counter -/
def finZ (o : GO) : Zone := if o.p.ctrs.contains SB.CK.finality then .exile else .graveyard

/-- 122.1c: the shield replacement: remove one shield counter from permanent t, nothing else -/
def shieldOff (g : Game) (t : Nat) : Game :=
  { g with objs := g.objs.map (fun x => if x.p.id == t && onBf x then
      { x with p := { x.p with ctrs := x.p.ctrs.erase SB.CK.shield } } else x) }


/-- W1: the destruction replacements on the object itself, as one update: 701.19a regeneration (one
shield used: all damage removed, deathtouch mark gone, tapped) if a shield made this turn is there,
else 122.1c one shield counter removed. Both are replacement effects of the affected permanent's
controller (616.1); OWN CALL (HOLES): the regeneration shield applies first. Removal from combat
(701.19a) is the combat state's business (not on Game) -/
def dRep (c : Nat) (x : GO) (allowed : Bool := true) : GO :=
  let regenerates := regAlive c x && allowed
  { x with rgn := if regenerates then x.rgn.erase c else x.rgn,
           p := { x.p with tapped := x.p.tapped || regenerates,
                           damage := if regenerates then 0 else x.p.damage,
                           dt := x.p.dt && !regenerates,
                           ctrs := if regenerates then x.p.ctrs else x.p.ctrs.erase SB.CK.shield } }

def destructionReplacement (g : Game) (o : GO) : GO :=
  dRep g.cleanups o (!regenerationForbidden g o.p.id)

/-- the destruction replacement on permanent t (regeneration or shield counter), nothing else -/
def repOff (g : Game) (t : Nat) : Game :=
  { g with objs := g.objs.map (fun x => if x.p.id == t && onBf x then destructionReplacement g x else x) }

/-- 701.8a destroy (by an effect): 702.12b indestructible stops it; 701.19a a regeneration shield
or 122.1c a shield counter replaces it; 122.1h finality sends it to exile -/
def destroy (g : Game) (t : Nat) : Game :=
  match findBf g t with
  | some o => if o.p.has SB.Flag.indestr then g
              else if regenerationShieldApplies g o || o.p.ctrs.contains SB.CK.shield then repOff g t
              else moveBf g t (finZ o)
  | none => g

/-- 701.21a sacrifice (122.1h finality: exile instead; a shield counter does not stop it) -/
def sacrifice (g : Game) (pl t : Nat) : Game :=
  match findBf g t with
  | some o => if o.p.ctrl == pl then moveBf g t (finZ o) else g
  | none => g

def exileP (g : Game) (t : Nat) : Game := moveBf g t .exile

/-! ## Theorems (all states) -/

/-- 702.12b: destroying an indestructible permanent changes nothing. -/
theorem destroy_indestr (g : Game) (t : Nat) (o : GO) (hf : findBf g t = some o)
    (hi : o.p.has SB.Flag.indestr = true) : destroy g t = g := by
  simp only [SB.Perm.has] at hi; simp [destroy, hf, hi]

/-- 701.21a: sacrifice ignores indestructible: the controller's permanent always moves. -/
theorem sacrifice_moves (g : Game) (pl t : Nat) (o : GO) (hf : findBf g t = some o) (hc : o.p.ctrl = pl) :
    sacrifice g pl t = moveBf g t (finZ o) := by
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

/-! ## 403.3 / 110.1: only permanents are reached (R10) -/

/-- an id that names no object on the battlefield: no battlefield operation finds it -/
theorem no_perm_not_found (g : Game) (t : Nat) (h : ∀ o ∈ g.objs, o.p.id = t → o.zone ≠ .battlefield) :
    findBf g t = none := by
  simp only [findBf, List.find?_eq_none, onBf]
  intro o ho hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact h o ho hc.1 hc.2

/-- 403.3: destroy, sacrifice, exile and every move from the battlefield act on permanents only:
aimed at an object in any other zone (a card in a graveyard, a spell, an emblem) they change nothing -/
theorem non_perm_untouched (g : Game) (t who : Nat) (z : Zone)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.zone ≠ .battlefield) :
    destroy g t = g ∧ sacrifice g who t = g ∧ exileP g t = g ∧ moveBf g t z = g := by
  have hf := no_perm_not_found g t h
  simp [destroy, sacrifice, exileP, moveBf, hf]

/-- ... so no object is made, no id is used and no event is emitted (nothing can trigger) -/
theorem untouched_nonperm_quiet (g : Game) (t : Nat) (z : Zone)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.zone ≠ .battlefield) :
    (moveBf g t z).evs = g.evs ∧ (moveBf g t z).fresh = g.fresh ∧ (moveBf g t z).objs = g.objs := by
  have e := (non_perm_untouched g t 0 z h).2.2.2
  rw [e]; exact ⟨rfl, rfl, rfl⟩

end CR.Gm
