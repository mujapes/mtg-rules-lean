import CR.Game
/-!
# Spell resolution on the combined game (608.2n, 608.3, 400.7)

* 608.3  a permanent spell resolving becomes a permanent: it moves stack -> battlefield
         (a new object, 400.7, with a zone event; its controller = the spell's controller)
* 608.2n an instant or sorcery: its effect happens, then it is put into its owner's
         graveyard (also a new object + event)
Card data: `perm : Nat → Bool` (by card id) says whether it is a permanent card.
-/
namespace CR.Gm

def findStack (g : Game) (i : Nat) : Option GO :=
  g.objs.find? fun o => o.p.id == i && o.zone == .stack

/-- move object `o` to zone `z` as a new object (400.7) with an event. -/
def moveTo (g : Game) (o : GO) (z : Zone) : Game :=
  let card := { o with zone := z, p := ({ o.p with id := g.fresh, ctrl := zctl o z, ts := g.fresh }).reborn }
  let event := Event.zone o.p.id g.fresh o.zone z
  { g with objs := g.objs.filter (fun x => x.p.id != o.p.id) ++ [card],
           fresh := g.fresh + 1, evs := g.evs ++ [event],
           ext := if z = .graveyard then descentExt g.tbase g.cleanups g.ext [card] [event] else g.ext }

/-- 608.3f (R26, GAPS 321): a resolving copy of a permanent spell becomes a token on the battlefield -/
def outGO (o : GO) (z : Zone) : GO := { o with token := o.token || (o.copy && z == .battlefield) }

/-- 702.150a (R46, GAPS 354): symbols of Phyrexian mana paid with life for spell id i (Game.phyl row) -/
def phyRow (g : Game) (i : Nat) : Option (Nat × Nat) := g.phyl.find? (·.1 == i)

/-- 702.150a (R46): the permanent entering from spell i (new id g0.fresh) gets two fewer loyalty
per symbol paid with life (truncated at 0); no row: unchanged -/
def phyEnt (g0 : Game) (i : Nat) (g : Game) : Game :=
  match phyRow g0 i with
  | none => g
  | some e => { g with objs := g.objs.map fun x =>
      if x.p.id == g0.fresh && x.zone == .battlefield then { x with p := { x.p with loyalty := x.p.loyalty - 2 * e.2 } } else x }

@[simp] theorem phyEnt_default (g0 : Game) (i : Nat) (g : Game) (h : phyRow g0 i = none) : phyEnt g0 i g = g := by
  simp [phyEnt, h]

@[simp] theorem phyEnt_evs (g0 : Game) (i : Nat) (g : Game) : (phyEnt g0 i g).evs = g.evs := by
  unfold phyEnt; split <;> rfl

theorem phyEnt_mem (g0 : Game) (i : Nat) (g : Game) (x : GO) (hx : x ∈ (phyEnt g0 i g).objs) :
    ∃ y ∈ g.objs, y.p.id = x.p.id := by
  unfold phyEnt at hx; split at hx
  · exact ⟨x, hx, rfl⟩
  · simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, by split <;> rfl⟩

/-- R48 (702.176a): Game.ext tags of impending. 21 = card data rows [card name, alternative-cost
index, N] ("that alternative cost is impending N"); 20 = permanents whose impending cost was paid,
rows [id], written on entry -/
def impPaidTag : Nat := 20
def impCardTag : Nat := 21

/-- the N of impending for spell i (card name nm) if Game.altp says its impending cost was paid, else 0 -/
def impN (g : Game) (i nm : Nat) : Nat :=
  match g.altp.lookup i with
  | none => 0
  | some j => match (g.ext impCardTag).find? (fun r => r.take 2 == [(nm : Int), (j : Int)]) with
    | none => 0
    | some r => (r.getD 2 0).toNat

/-- add n time counters (kind 4) to the battlefield object with id k -/
def impAdd (k n : Nat) (x : GO) : GO :=
  if x.p.id == k && x.zone == .battlefield then { x with p := { x.p with ctrs := x.p.ctrs ++ List.replicate n 4 } } else x

/-- record k as impending-paid under tag 20 -/
def impRec (k : Nat) (e : Nat → List (List Int)) : Nat → List (List Int) :=
  fun t => if t = impPaidTag then e t ++ [[(k : Int)]] else e t

/-- 702.176a: the permanent entering from spell i (new id g0.fresh) enters with N time counters
(counter kind 4) and is recorded as impending-paid; N = 0: unchanged -/
def impEnt (g0 : Game) (i nm : Nat) (g : Game) : Game :=
  if impN g0 i nm = 0 then g else
  { g with objs := g.objs.map (impAdd g0.fresh (impN g0 i nm)), ext := impRec g0.fresh g.ext }

@[simp] theorem impEnt_default (g0 : Game) (i nm : Nat) (g : Game) (h : impN g0 i nm = 0) : impEnt g0 i nm g = g := by
  simp [impEnt, h]

@[simp] theorem impEnt_evs (g0 : Game) (i nm : Nat) (g : Game) : (impEnt g0 i nm g).evs = g.evs := by
  unfold impEnt; split <;> rfl

@[simp] theorem impEnt_fresh (g0 : Game) (i nm : Nat) (g : Game) : (impEnt g0 i nm g).fresh = g.fresh := by
  unfold impEnt; split <;> rfl

theorem impEnt_mem (g0 : Game) (i nm : Nat) (g : Game) (x : GO) (hx : x ∈ (impEnt g0 i nm g).objs) :
    ∃ y ∈ g.objs, y.p.id = x.p.id := by
  unfold impEnt at hx; split at hx
  · exact ⟨x, hx, rfl⟩
  · simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, by simp only [impAdd]; split <;> rfl⟩

/-- R52 (GAPS 340): the generic "resolving permanent spell enters" hook. Card data
`ent g0 i nm g`: g0 = the game before resolution (the new permanent's id is g0.fresh), i = spell id,
nm = card name, g = the game after it entered; applied LAST in finishSpell. Default identity.
Frame (EntOnly): it may change only objects with the new id (keeping id, zone, owner), Game.ext and
Game.joinAtk; every other field (players, stack, fresh, evs, ...) and every other object stay. -/
def EntOnly (h : Game → Nat → Nat → Game → Game) : Prop :=
  ∀ g0 i nm g, ∃ (u : GO → GO) (e : Nat → List (List Int)) (j : List (Nat × Nat × Nat)),
    (∀ x, (u x).p.id = x.p.id ∧ (u x).zone = x.zone ∧ (u x).owner = x.owner) ∧
    h g0 i nm g = { g with objs := g.objs.map (fun x => if x.p.id = g0.fresh then u x else x), ext := e, joinAtk := j }

/-- the default entry hook: nothing -/
def entId : Game → Nat → Nat → Game → Game := fun _ _ _ g => g

@[simp] theorem entId_default (g0 : Game) (i nm : Nat) (g : Game) : entId g0 i nm g = g := rfl

theorem entId_only : EntOnly entId :=
  fun _ _ _ g => ⟨id, g.ext, g.joinAtk, fun _ => ⟨rfl, rfl, rfl⟩, by cases g; simp [entId]⟩

def finishSpell (perm : Nat → Bool) (g : Game) (i : Nat) (ent : Game → Nat → Nat → Game → Game := fun _ _ _ g => g) : Game :=
  match findStack g i with
  | none => g
  | some o => ent g i o.p.name (impEnt g i o.p.name (phyEnt g i (moveTo g (outGO o (if perm o.p.name then .battlefield else .graveyard)) (if perm o.p.name then .battlefield else .graveyard))))

/-- R52: a hooked resolution = the hook applied to the plain one -/
theorem finish_ent (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (ent : Game → Nat → Nat → Game → Game)
    (hf : findStack g i = some o) : finishSpell perm g i ent = ent g i o.p.name (finishSpell perm g i) := by
  simp [finishSpell, hf]

/-- R52 THEOREM (proved once for every hook): an EntOnly hook keeps every field of the plain
resolution but the new permanent's own record, Game.ext and Game.joinAtk; ids, zones, owners kept -/
theorem finish_ent_frame (perm : Nat → Bool) (g : Game) (i : Nat) (ent : Game → Nat → Nat → Game → Game)
    (hE : EntOnly ent) : ∃ (u : GO → GO) (e : Nat → List (List Int)) (j : List (Nat × Nat × Nat)),
    (∀ x, (u x).p.id = x.p.id ∧ (u x).zone = x.zone ∧ (u x).owner = x.owner) ∧
    finishSpell perm g i ent = { finishSpell perm g i with
      objs := (finishSpell perm g i).objs.map (fun x => if x.p.id = g.fresh then u x else x), ext := e, joinAtk := j } := by
  cases hf : findStack g i with
  | none => exact ⟨id, g.ext, g.joinAtk, fun _ => ⟨rfl, rfl, rfl⟩, by simp [finishSpell, hf]⟩
  | some o => rw [finish_ent perm g i o ent hf]; exact hE g i o.p.name _

theorem find_mem {β} (l : List β) (p : β → Bool) (x : β) (h : l.find? p = some x) : x ∈ l ∧ p x = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- 608.3: a permanent spell ends up on the battlefield as a new object with a fresh id. -/
theorem perm_spell_enters (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO)
    (hf : findStack g i = some o) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0) (hp : perm o.p.name = true) :
    { o with zone := .battlefield, token := o.token || o.copy, p := ({ o.p with id := g.fresh, ts := g.fresh }).reborn } ∈ (finishSpell perm g i).objs ∧
    Event.zone i g.fresh .stack .battlefield ∈ (finishSpell perm g i).evs := by
  have ⟨_, hpo⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpo
  unfold finishSpell; rw [hf]; simp only [hp, if_true, moveTo, outGO, impEnt_default g i _ _ hm, phyEnt_default g i _ hn]
  refine ⟨by simp [hpo.2], ?_⟩
  rw [hpo.1, hpo.2]; simp

/-- 608.2n: an instant/sorcery goes to the graveyard, with an event. -/
theorem nonperm_to_gy (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO)
    (hf : findStack g i = some o) (hp : perm o.p.name = false) :
    Event.zone i g.fresh .stack .graveyard ∈ (finishSpell perm g i).evs := by
  have ⟨_, hpo⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpo
  unfold finishSpell; rw [hf]; simp only [hp, moveTo, outGO, impEnt_evs, phyEnt_evs]
  rw [hpo.1, hpo.2]; simp

/-- 400.7: after resolution nothing with the spell's old id is left. -/
theorem old_gone (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (hf : findStack g i = some o)
    (hv : ∀ x ∈ g.objs, x.p.id < g.fresh) :
    ∀ x ∈ (finishSpell perm g i).objs, x.p.id ≠ i := by
  have ⟨hm, hpo⟩ := find_mem _ _ _ hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpo
  unfold finishSpell; rw [hf]; simp only [moveTo, outGO]
  intro x hx; obtain ⟨z, hz, hzid⟩ := impEnt_mem _ _ _ _ x hx; obtain ⟨y, hy, hid⟩ := phyEnt_mem _ _ _ z hz; rw [← hzid, ← hid]; clear hx hid; have hx := hy; clear hy
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨_, hne⟩ | rfl
  · rw [← hpo.1]; simpa using hne
  · have := hv o hm; rw [hpo.1] at this; simp; omega

end CR.Gm
