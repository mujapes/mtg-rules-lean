import CR.GameValidAllP5
/-!
# 701.65 Airbend on the loop (R31, GAPS 324)

R31 hub: two Game records.
* `Game.sxo` (stack-side exile requests): a resolving effect (an `EffI.book`, no core edit) asks for
  spell objects to be exiled from the stack; the loop's resolution (`GameValidStackP4.effF`) carries
  them out right after the effect (`sxoRun`: `leaveStack` to exile, 400.7 new object) and clears them.
* `Game.lcast` (lasting cast permissions): (player, exiled object id, cost). `GameCast.findCast` finds
  such an exiled object for that player (`findLast`), and the loop's castC charges the permission's
  cost rather than the mana cost (`costLast`, plus additional costs, 601.2f); 118.9a/107.3b: no other
  alternative cost, X = 0, not face down (`frL` in freeChoiceOK / fdChoiceOK). Normal timing and
  priority apply (the permission is not a 608.2g "cast it now").

Theorems:
* airbendS_req / airbendP: the two instructions (spell on the stack, permanent)
* sxoOne_gone: the airbent spell's entry leaves the stack; sxoOne_exiled: its card is in exile as a
  new object; sxoOne_grant: its owner holds the permission on that new object (701.65a)
* sxoOne_token: a token or copy gets no permission ("for each card")
* findLast_found / findLast_gone: the permission finds the object while it remains exiled and
  nothing once it has left exile (400.7: a new id)
* costLast_two: the spell then costs {2} (+ additional costs), not its mana cost
-/
namespace CR.Airbend
open CR CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

/-- 701.65a: {2} -/
def two : Cost := { colored := {}, generic := 2 }

/-- 701.65a: airbend spell t (on the stack): a stack-side exile request with the {2} permission -/
def airbendS (t : Nat) : EffI :=
  .book (fun g => { g with sxo := g.sxo ++ [(t, some two)] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem airbendS_req (t : Nat) (g : Game) :
    ((airbendS t).run g).sxo = g.sxo ++ [(t, some two)] := rfl

/-- the grant for the exiled card n: its owner may cast it for {2} (nothing for a token, 701.65a) -/
def grantG (n : Nat) (g : Game) : Game :=
  match g.objs.find? (fun o => o.p.id == n && o.zone == .exile) with
  | some o => if o.token || o.copy then g else { g with lcast := (o.owner, n, two) :: g.lcast }
  | none => g

theorem grantG_book (n : Nat) : BookOnly (grantG n) := by
  intro g; unfold grantG; split
  · split
    · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 701.65a: airbend permanent t: exile it; the exiled card (new id, 400.7) gets the permission -/
def airbendP (t : Nat) : EffI := .bind (.leave t .exile) (fun n => .book (grantG n) (grantG_book n))

/-- THEOREM (701.65a): a card exiled from the stack by the request is owned-castable for {2}:
its owner holds the permission on its NEW exile object -/
theorem sxoOne_grant (s : WG) (t : Nat) (k : Cost) (o : GO)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hc : (o.token || o.copy) = false) :
    (o.owner, s.g.fresh, k) ∈ (sxoOne s (t, some k)).g.lcast := by
  simp [sxoOne, hf, hc]

/-- THEOREM (701.65a "for each card"): a token or a copy gets no permission -/
theorem sxoOne_token (s : WG) (t : Nat) (k : Cost) (o : GO)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hc : (o.token || o.copy) = true) :
    sxoOne s (t, some k) = leaveStack s t .exile := by
  simp [sxoOne, hf, hc]

/-- the exile itself: the request moves the object exactly like leaveStack (lcast aside) -/
theorem sxoOne_objs (s : WG) (e : Nat × Option Cost) :
    (sxoOne s e).g.objs = (leaveStack s e.1 .exile).g.objs ∧ (sxoOne s e).stack = (leaveStack s e.1 .exile).stack := by
  unfold sxoOne; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- THEOREM (701.65a, 405.5): the airbent spell's entry is gone from the stack, the others stay -/
theorem sxoOne_gone (s : WG) (e : Nat × Option Cost) :
    ∀ y ∈ (sxoOne s e).stack, ¬ (isSpell y = true ∧ y.1 = e.1) := by
  intro y hy hc
  rw [(sxoOne_objs s e).2] at hy
  simp only [leaveStack, leaveRaw, lsS, List.mem_filter] at hy
  have := hy.2; simp [hc.1, hc.2] at this

/-- THEOREM (701.65a, 400.7): the card is in exile as a new object (id = the old fresh number) -/
theorem sxoOne_exiled (s : WG) (e : Nat × Option Cost) (o : GO)
    (hf : s.g.objs.find? (fun o => o.p.id == e.1 && o.zone == .stack) = some o)
    (hn : ∀ r ∈ ReplGame.rows s.g, r.applies (.move e.1 .stack .exile {}) = false) :
    ∃ o' ∈ (sxoOne s e).g.objs, o'.p.id = s.g.fresh ∧ o'.zone = .exile ∧ o'.owner = o.owner := by
  rw [(sxoOne_objs s e).1]
  have hz : exZ s.g e.1 .exile = .exile := by unfold exZ; split <;> rfl
  rw [leaveStack_norow s e.1 .exile (by rw [hz]; exact hn) (by
    rw [hz]
    exact ReplGame.attractionInactive_destination _ _ _ _ _ (.inr (.inl rfl)))]
  simp only [leaveRaw, hz, moveStackObj, hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_, rfl, rfl⟩
  simp [entO_id, SB.Perm.reborn]

/-- THEOREM (601.3, 701.65a): while it remains exiled, the permission finds the object for that player -/
theorem findLast_found (g : Game) (pl i : Nat) (k : Cost) (o : GO) (hl : (pl, i, k) ∈ g.lcast) (hr : laterOK g i = true)
    (hf : g.objs.find? (fun o => o.p.id == i && o.zone == .exile) = some o) : findLast g pl i = some o := by
  have : lastFor g pl i = true := List.any_eq_true.mpr ⟨_, hl, by simp⟩
  simp [findLast, this, hr, hf]

/-- THEOREM (701.65a "for as long as it remains exiled", 400.7): once no object with that id is in
exile, the permission gives nothing -/
theorem findLast_gone (g : Game) (pl i : Nat) (h : ∀ o ∈ g.objs, o.p.id = i → o.zone ≠ .exile) :
    findLast g pl i = none := by
  unfold findLast
  dsimp only
  split
  · rw [List.find?_eq_none]
    intro o ho
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro selected _
    exact False.elim (h o ho selected.1 selected.2)
  · rfl

/-- THEOREM (701.65a, 118.9, 601.2f): cast under the permission (not a free cast now), the spell's
cost is the permission's cost plus the additional costs chosen, not its mana cost -/
theorem costLast_perm (R : Rules) (g : Game) (pl i nm : Nat) (adds : List Nat) (base : Nat → Cost) (k : Cost)
    (h : lcOf g pl i = some k) :
    costLast R g pl i nm false adds base nm = adds.foldl (fun c j => costPlus c ((R.adds nm).getD j zeroCost)) k := by
  simp [costLast, h]

/-- THEOREM: with no additional cost, an airbent card costs exactly {2} -/
theorem costLast_two (R : Rules) (g : Game) (pl i nm : Nat) (base : Nat → Cost) (h : lcOf g pl i = some two) :
    costLast R g pl i nm false [] base nm = two := by
  simp [costLast, h]

/-- no lasting permission: the cost rule is unchanged -/
theorem costLast_none (R : Rules) (g : Game) (pl i nm : Nat) (fr : Bool) (adds : List Nat) (base : Nat → Cost)
    (h : lcOf g pl i = none) : costLast R g pl i nm fr adds base = base := by
  simp [costLast, h]

/-- THEOREM (608.2, 701.65a): the loop's resolution carries out and clears the requests -/
theorem sxoRun_clears (s : WG) (h : s.g.sxo = []) : sxoRun s = { s with g := tfApply (preparedPhasing { s.g with sxo := [] }) } := by
  simp [sxoRun, h, sxoGo]

end CR.Airbend
