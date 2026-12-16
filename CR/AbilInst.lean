import CR.LayerStoreAll
/-!
# Abilities by instance (core item 3, 12-11 late): what Game.abNow gives the loop

The loop's activation, mana-ability and loyalty lookups (GameValidP3.Move.apply, GameValidAllP4.actBlocked /
loyUsed) read `abNow R.ab g o.p` / `abNow R.mab g o.p`: the abilities of the object's LAYER-1 name (copies),
none face down, then the rank-13 store rows (grant / lose all / lose one) in timestamp order.
All theorems are about every game, every object and every card table.
-/
namespace CR.AbilInst
open CR CR.Gm

variable {β : Type}

/-- a rank-13 row of the one pass: object i, timestamp ts, mode md (0 gain, 1 lose all, 2 lose one), instance (nm, k) -/
def abRowU (i ts md nm k : Nat) : UNow.URow :=
  ⟨.ability, (i : Int), ts, false, false, fun _ => true, fun _ => false, UNow.abF md nm k⟩

theorem uA_row (g : Game) (i ts md nm k : Nat) (st : Int) (hl : lsLive g st = true) (rest : List Int) :
    UNow.uA g ((i : Int) :: abRk :: (md : Int) :: (nm : Int) :: (ts : Int) :: st :: (k : Int) :: rest) = some (abRowU i ts md nm k) := by
  simp [UNow.uA, hl, abRowU]

/-- the pass with only rank-13 rows on s and no own effects: the value at s -/
theorem uNow_ab2 (g : Game) (s : SB.Perm) (a b : UNow.URow) (hr : UNow.uRows g = [a, b])
    (he : UNow.uOwn g (goOf g s) = []) (hl : a.layer = b.layer) (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts < b.ts)
    (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt) (hal : ∀ m, a.alive m = true) (hbl : ∀ m, b.alive m = true) :
    UNow.uNow g.tbase g (goOf g s) = b.g (a.g (UNow.uBase g.tbase g (goOf g s))) := by
  rw [UNow.uNow_store _ _ _ he, hr]
  exact UNow.uPass_ts_order _ _ a b hl ha hb hts hta htb (fun m => by rw [hal, hal]) (fun m => by rw [hbl, hbl])

/-- THEOREM (113.3 + 613.7 in layer 6, on the one pass): an object not face down with a grant row (older) and a
"loses all abilities" row (newer) on it, nothing else: it has NO abilities (its printed ones and the grant gone) -/
theorem abNow_grant_then_lose (tab : Nat → List β) (g : Game) (s : SB.Perm) (t1 t2 nm k nm' k' : Nat)
    (hr : UNow.uRows g = [abRowU s.id t1 0 nm k, abRowU s.id t2 1 nm' k']) (he : UNow.uOwn g (goOf g s) = [])
    (hts : t1 < t2) : abNow tab g s = [] := by
  unfold abNow
  rw [uNow_ab2 g s _ _ hr he rfl rfl rfl hts (by simp [abRowU]) (by simp [abRowU]) (fun _ => rfl) (fun _ => rfl)]
  cases faces : splitAbilityNames g (goOf g s) <;>
    simp [UNow.URow.g, UNow.URow.hits, abRowU, UNow.abF, abOfObject, UNow.abOf, faces]

/-- THEOREM (113.3 + 613.7 in layer 6, on the one pass): "loses all abilities" (older) then a grant of instance
(nm, k) (newer), nothing else: the object has exactly the granted ability -/
theorem abNow_lose_then_grant (tab : Nat → List β) (g : Game) (s : SB.Perm) (t1 t2 nm k nm' k' : Nat) (a : β)
    (hr : UNow.uRows g = [abRowU s.id t1 1 nm' k', abRowU s.id t2 0 nm k]) (he : UNow.uOwn g (goOf g s) = [])
    (hts : t1 < t2) (ha : (tab nm)[k]? = some a) : abNow tab g s = [a] := by
  unfold abNow
  rw [uNow_ab2 g s _ _ hr he rfl rfl rfl hts (by simp [abRowU]) (by simp [abRowU]) (fun _ => rfl) (fun _ => rfl)]
  cases faces : splitAbilityNames g (goOf g s) <;>
    simp [UNow.URow.g, UNow.URow.hits, abRowU, UNow.abF, abOfObject, UNow.abOf, ha, faces]

/-- THEOREM (613.1f, 113.2c, on the one pass): an object not face down with one grant row of ability k of card nm
(nothing else) has its layer-1 abilities followed by the granted one -/
theorem abNow_grant (tab : Nat → List β) (g : Game) (s : SB.Perm) (hd : downNow g s.id = false) (ordinary : splitAbilityNames g (goOf g s) = none)
    (ts nm k : Nat) (a : β) (hr : UNow.uRows g = [abRowU s.id ts 0 nm k]) (he : UNow.uOwn g (goOf g s) = [])
    (ha : (tab nm)[k]? = some a) :
    abNow tab g s = tab (l1 g s).name ++ [a] := by
  unfold abNow; rw [UNow.uNow_store _ _ _ he, hr, UNow.uPass_one]
  simp only [UNow.URow.g, abRowU, UNow.URow.hits, UNow.uBase, goOf_p]
  simp [UNow.abF, abOfObject, UNow.abOf, UNow.cvOf, goOf_p, hd, ordinary, ha, List.map_map, Function.comp_def, List.zipIdx_map_fst,
    List.filter_eq_self.2 (fun _ _ => rfl)]

/-- 113.2c: adding a second instance of a printed ability keeps both
entries, including when their ability data is identical. -/
theorem abNow_duplicate (tab : Nat → List β) (g : Game) (s : SB.Perm)
    (hd : downNow g s.id = false) (ordinary : splitAbilityNames g (goOf g s) = none)
    (ts nm k printed : Nat) (a : β)
    (hr : UNow.uRows g = [abRowU s.id ts 0 nm k]) (he : UNow.uOwn g (goOf g s) = [])
    (ha : (tab nm)[k]? = some a) (hp : (tab (l1 g s).name)[printed]? = some a) :
    (abNow tab g s)[printed]? = some a ∧
      (abNow tab g s)[(tab (l1 g s).name).length]? = some a := by
  rw [abNow_grant tab g s hd ordinary ts nm k a hr he ha]
  have index : printed < (tab (l1 g s).name).length := (List.getElem?_eq_some_iff.mp hp).1
  simp [List.getElem?_append_left index, hp]

/-- 113.10a: the activation lookup receives the granted ability's
complete record, including its own costs and activation instructions. -/
theorem granted_activation_record (tab : Nat → List Ab) (g : Game) (s : SB.Perm)
    (hd : downNow g s.id = false) (ordinary : splitAbilityNames g (goOf g s) = none)
    (ts name k : Nat) (ability : Ab)
    (hr : UNow.uRows g = [abRowU s.id ts 0 name k]) (he : UNow.uOwn g (goOf g s) = [])
    (ha : (tab name)[k]? = some ability) :
    (abNow tab g s)[(tab (l1 g s).name).length]? = some ability := by
  simp [abNow_grant tab g s hd ordinary ts name k ability hr he ha]

/-- THEOREM (613.1f, 113): an object losing instance (nm, k) keeps every other instance -/
theorem abStep_lose_one (tab : Nat → List β) (l : List (Nat × Nat × β)) (ts nm k : Nat) :
    abStep tab l (ts, 2, nm, k) = l.filter fun x => !(x.1 == nm && x.2.1 == k) := rfl

/-! ## The effects that write ability rows -/

/-- the row: object t, mode md (0 gain, 1 lose all, 2 lose one), ability k of card nm, timestamp = next object
number, until cleanup if eot -/
def abRow (t : Game → Nat) (md : Nat) (nm k : Nat) (eot : Bool) (g : Game) : List Int :=
  [(t g : Int), abRk, md, nm, (g.fresh : Int), if eot then (g.cleanups : Int) else -1, k]

def abE (t : Game → Nat) (md nm k : Nat) (eot : Bool) : GameValid.EffI := LayerStoreAll.rowE (abRow t md nm k eot)


/-- THEOREM (113.3, 603.2, on the loop's trigger collection GameTrig.fires, triggers by instance): an object whose
one-pass value carries a "loses all abilities" row (here: the only row, no own effects) has none of its card's
triggered abilities: trigHas is false for every index, so fires emits none of them -/
theorem lost_no_trig (g : Game) (o : GO) (ts nm k j : Nat) (hr : UNow.uRows g = [abRowU o.p.id ts 1 nm k])
    (he : UNow.uOwn g o = []) : trigHas g o j = false := by
  apply trigHas_none
  rw [UNow.uNow_store _ _ _ he, hr, UNow.uPass_one]
  simp [UNow.URow.g, UNow.URow.hits, abRowU, UNow.abF]

/-- a grant row alone on o (no own effects): the granted instance is in o's one-pass value -/
theorem grant_abG (g : Game) (o : GO) (ts nm k : Nat) (hr : UNow.uRows g = [abRowU o.p.id ts 0 nm k])
    (he : UNow.uOwn g o = []) : (nm, k) ∈ (UNow.uNow g.tbase g o o.p.id).abG := by
  rw [UNow.uNow_store _ _ _ he, hr, UNow.uPass_one]
  simp [UNow.URow.g, UNow.URow.hits, abRowU, UNow.abF]

/-- THEOREM (113 / 613.1f / 603.2 on the loop's trigger collection): a TRIGGERED ability granted by a rank-13 row
(instance k of card nm, pattern (Game.trgT nm)[k]) triggers on a matching event, with the instance's key -/
theorem granted_trigger_fires (abil : GO → List GPat) (pre post : Game) (e : Event) (o : GO)
    (ho : o ∈ (lookIn pre post e).objs) (hb : hasAbil (lookIn pre post e) o = true) (ts nm k : Nat) (p : GPat)
    (hr : UNow.uRows (lookIn pre post e) = [abRowU o.p.id ts 0 nm k]) (he : UNow.uOwn (lookIn pre post e) o = [])
    (hp : ((lookIn pre post e).trgT nm)[k]? = some p) (hm : p o e = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true) :
    (⟨o.p.ctrl, (o.p.id, grantKey nm k)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e :=
  granted_fires abil pre post e o ho hb nm k p (grant_abG _ o ts nm k hr he) hp hm within

end CR.AbilInst
