import CR.GameSpell
/-!
# 702.190b sneak: enters tapped and attacking (R51, GAPS 340)

Leaf; R52: on the resolution path as card data through the generic hook (finishSpell perm g i sneakEnt;
sneakEnt_only, sneak_res_*). Still open: the defender of the returned creature
lives in the combat record (CC), which the Game-level resolution cannot see, so the cast must
record it (tag 23) when the sneak cost is paid.

* ext 22: card data rows [card name, alt cost index of sneak]
* ext 23: rows [spell id, target kind, target] written at cast: the returned attacker's defender

508.4: entering attacking = a joinAtk entry (combat absorbs it: EnterAttacking.joined_attacks);
it was never declared, so no "whenever attacks" trigger (508.4 / 508.3a are declaration-only).
-/
namespace CR.KwSneak
open CR CR.Gm

def sneakCardTag : Nat := 22
def sneakTgtTag : Nat := 23

/-- the sneak cost was paid for spell i (card name nm): Game.altp's index matches a card row -/
def sneakPaid (g : Game) (i nm : Nat) : Bool :=
  match g.altp.lookup i with
  | none => false
  | some j => (g.ext sneakCardTag).any (fun r => r.take 2 == [(nm : Int), (j : Int)])

/-- the recorded defender (kind, target) of the creature returned for spell i -/
def sneakTgt (g : Game) (i : Nat) : Option (Nat × Nat) :=
  match (g.ext sneakTgtTag).find? (fun r => r.head? == some (i : Int)) with
  | none => none
  | some r => some ((r.getD 1 0).toNat, (r.getD 2 0).toNat)

/-- tap the battlefield object with id k -/
def tapK (k : Nat) (x : GO) : GO :=
  if x.p.id == k && x.zone == .battlefield then { x with p := { x.p with tapped := true } } else x

/-- 702.190b: the permanent from spell i (new id g0.fresh) enters tapped and attacking the
defender recorded for the returned creature; sneak not paid (or no record): unchanged -/
def sneakEnt (g0 : Game) (i nm : Nat) (g : Game) : Game :=
  if sneakPaid g0 i nm = true then
    match sneakTgt g0 i with
    | none => g
    | some (k, n) => { g with objs := g.objs.map (tapK g0.fresh), joinAtk := g.joinAtk ++ [(g0.fresh, k, n)] }
  else g

/-- cast normally (no sneak paid): neither tapped nor attacking -/
@[simp] theorem sneakEnt_default (g0 : Game) (i nm : Nat) (g : Game) (h : sneakPaid g0 i nm = false) :
    sneakEnt g0 i nm g = g := by simp [sneakEnt, h]

@[simp] theorem sneakEnt_evs (g0 : Game) (i nm : Nat) (g : Game) : (sneakEnt g0 i nm g).evs = g.evs := by
  unfold sneakEnt; split
  · split <;> rfl
  · rfl

@[simp] theorem sneakEnt_fresh (g0 : Game) (i nm : Nat) (g : Game) : (sneakEnt g0 i nm g).fresh = g.fresh := by
  unfold sneakEnt; split
  · split <;> rfl
  · rfl

/-- THEOREM (702.190b): sneak paid => the entering object is tapped -/
theorem sneak_tapped (g0 : Game) (i nm : Nat) (g : Game) (x : GO) (k n : Nat)
    (hp : sneakPaid g0 i nm = true) (ht : sneakTgt g0 i = some (k, n))
    (hx : x ∈ g.objs) (hid : x.p.id = g0.fresh) (hz : x.zone = .battlefield) :
    { x with p := { x.p with tapped := true } } ∈ (sneakEnt g0 i nm g).objs := by
  simp only [sneakEnt, hp, ht, if_true]
  exact List.mem_map.mpr ⟨x, hx, by simp [tapK, hid, hz]⟩

/-- THEOREM (702.190b, 508.4): sneak paid => it joins the attack against the returned creature's defender -/
theorem sneak_attacking (g0 : Game) (i nm : Nat) (g : Game) (k n : Nat)
    (hp : sneakPaid g0 i nm = true) (ht : sneakTgt g0 i = some (k, n)) :
    (g0.fresh, k, n) ∈ (sneakEnt g0 i nm g).joinAtk := by
  simp [sneakEnt, hp, ht]

/-- THEOREM: cast normally, no new joinAtk entry and no object changes -/
theorem sneak_normal (g0 : Game) (i nm : Nat) (g : Game) (h : sneakPaid g0 i nm = false) :
    (sneakEnt g0 i nm g).joinAtk = g.joinAtk ∧ (sneakEnt g0 i nm g).objs = g.objs := by
  simp [h]

/-- THEOREM: no Game.altp entry for the spell (cast normally) => sneak not paid -/
theorem sneak_not_alt (g : Game) (i nm : Nat) (h : g.altp.lookup i = none) : sneakPaid g i nm = false := by
  simp [sneakPaid, h]

/-! ## R52: on the resolution path through the generic entry hook (GameSpell.EntOnly, finishSpell's `ent`)
sneakEnt is pure card data: `finishSpell perm g i sneakEnt`. -/

/-- sneakEnt satisfies the hook frame: only the new object (tapped, same id/zone/owner) and joinAtk -/
theorem sneakEnt_only : EntOnly sneakEnt := by
  intro g0 i nm g
  unfold sneakEnt
  split
  · split
    · exact ⟨id, g.ext, g.joinAtk, fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩
    · rename_i k n _
      refine ⟨fun x => if x.zone = .battlefield then { x with p := { x.p with tapped := true } } else x,
        g.ext, g.joinAtk ++ [(g0.fresh, k, n)], fun x => by by_cases h : x.zone = .battlefield <;> simp [h], ?_⟩
      congr 1; apply List.map_congr_left; intro x _
      unfold tapK; by_cases h1 : x.p.id = g0.fresh <;> by_cases h2 : x.zone = .battlefield <;> simp [h1, h2]
  · exact ⟨id, g.ext, g.joinAtk, fun _ => ⟨rfl, rfl, rfl⟩, by simp⟩

/-- LOOP THEOREM (702.190b): sneak paid, a permanent spell resolves => its new object enters tapped -/
theorem sneak_res_tapped (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (k n : Nat)
    (hf : findStack g i = some o) (hn : phyRow g i = none) (hm : impN g i o.p.name = 0) (hp : perm o.p.name = true)
    (hs : sneakPaid g i o.p.name = true) (ht : sneakTgt g i = some (k, n)) :
    let x : GO := { o with zone := .battlefield, token := o.token || o.copy, p := ({ o.p with id := g.fresh, ts := g.fresh }).reborn }
    { x with p := { x.p with tapped := true } } ∈ (finishSpell perm g i sneakEnt).objs := by
  intro x
  rw [finish_ent perm g i o _ hf]
  exact sneak_tapped g i o.p.name _ x k n hs ht (perm_spell_enters perm g i o hf hn hm hp).1 (by simp [x]) rfl

/-- LOOP THEOREM (702.190b, 508.4): sneak paid => the new object joins the attack against the recorded
defender, and the event list is the plain resolution's (no declaration, so no "attacks" trigger, 508.4) -/
theorem sneak_res_attacking (perm : Nat → Bool) (g : Game) (i : Nat) (o : GO) (k n : Nat)
    (hf : findStack g i = some o) (hs : sneakPaid g i o.p.name = true) (ht : sneakTgt g i = some (k, n)) :
    (g.fresh, k, n) ∈ (finishSpell perm g i sneakEnt).joinAtk ∧
    (finishSpell perm g i sneakEnt).evs = (finishSpell perm g i).evs := by
  rw [finish_ent perm g i o _ hf]
  exact ⟨sneak_attacking g i o.p.name _ k n hs ht, sneakEnt_evs _ _ _ _⟩

/-- LOOP THEOREM: cast normally (no alternative cost recorded) => the hooked resolution is the plain one -/
theorem sneak_res_normal (perm : Nat → Bool) (g : Game) (i : Nat) (h : g.altp.lookup i = none) :
    finishSpell perm g i sneakEnt = finishSpell perm g i := by
  cases hf : findStack g i with
  | none => simp [finishSpell, hf]
  | some o => rw [finish_ent perm g i o _ hf]; exact sneakEnt_default _ _ _ _ (sneak_not_alt g i _ h)

end CR.KwSneak
