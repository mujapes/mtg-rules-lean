import CR.GameValidP3
import CR.ReplGame
/-!
# W1c K14 (B3): a melded / merged permanent and its components leave in the SAME effect

W1b moved the components (GO.partOf, zone .phased) one SBA round after the permanent. `leaveParts t z`
moves the permanent (`EffI.leave`) and then, inside the same effect (no SBA check, no trigger window
in between, 608.2), each of its components to the same zone (`EffI.first` on "component of t", each a
new object, 400.7), and clears their component mark. Built only from existing constructors, so every
loop invariant holds for it unchanged.

THEOREM `leaveParts_all`: afterwards no component of t is left in the component zone, for every game,
every permanent and every destination other than the battlefield, the stack and outside the game.
-/
namespace CR.CovW1c_K14b
open CR CR.Gm CR.GameValid

/-- o is a component of the melded/merged permanent t -/
def isComp (t : Nat) (o : GO) : Bool := o.zone == .phased && o.partOf == some t

def nComp (g : Game) (t : Nat) : Nat := (g.objs.filter (isComp t)).length

/-- move k components of t to z, one effect step each -/
def firsts (t : Nat) (z : Zone) : Nat → EffI
  | 0 => .prims 0 []
  | k + 1 => .seq (.first (isComp t) z) (firsts t z k)

def clearH (t : Nat) (_ : Game) (o : GO) : GO :=
  if o.partOf == some t && o.zone != .phased then { o with partOf := none } else o

theorem clearH_kept (t : Nat) (g : Game) : Kept (clearH t g) := fun o => by
  unfold clearH; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem id_book : BookOnly (fun g : Game => g) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 713.8/731.3: permanent t leaves for z together with every component (count read as it starts) -/
def leaveParts (t : Nat) (z : Zone) : EffI :=
  .look (fun g => nComp g t) fun k =>
    .seq (.leave t z) (.seq (firsts t z k) (.gen (clearH t) (fun g => g) (clearH_kept t) id_book))

private def departedInto (g : Game) (start id : Nat) : List Nat :=
  ((g.evs.drop start).findSome? fun
    | .zone old new .battlefield zone =>
      if old == id && (zone == .graveyard || zone == .exile || zone == .command) then
        some [new, ReplGame.zc zone]
      else none
    | _ => none).getD []

private def liveCard (g : Game) (zone : Zone) (id : Nat) : Bool :=
  (objById g id).any (fun o => o.zone == zone && !o.token && !o.copy && !o.emblem) &&
    !downNow g id

/-- A continuation follows only live identities produced by this instruction.
Check each original component independently and retain the permanent's own
successor first. -/
def partReceipts (g : Game) (start main : Nat) (zone : Zone) (components : List Nat) : List Nat :=
  let arrived := components.filterMap fun id =>
    (g.evs.drop start).findSome? fun
      | .zone old fresh origin destination =>
        if origin == .phased && old == id && destination == zone && liveCard g zone fresh then some fresh else none
      | _ => none
  if liveCard g zone main && arrived.length == components.length then main :: arrived else []

private def clearParts (t : Nat) : EffI := .gen (clearH t) id (clearH_kept t) id_book

/-- 713.8c: after the permanent's real departure, move its captured
components to that public destination and apply the continuation to each
current card produced by the moves. -/
def leavePartsThen (permanent : Nat) (destination : Zone) (next : Nat → EffI) : EffI :=
  ReplGame.lookL (fun g => (g.objs.filter (isComp permanent)).map (·.p.id)) fun components =>
  .look (fun g => g.evs.length) fun start =>
    .seq (.leave permanent destination)
      (ReplGame.lookL (fun g => departedInto g start permanent) fun
        | [main, code] =>
          let zone := ReplGame.zd code
          let moves := components.foldr (fun component after =>
            .seq (.first (fun o => o.p.id == component && isComp permanent o) zone) after)
            (clearParts permanent)
          .seq moves (ReplGame.lookL (fun g => partReceipts g start main zone components) fun cards =>
            cards.foldr (fun id after => .seq (next id) after) (.prims 0 []))
        | _ => .prims 0 [])

theorem partReceipts_live (g : Game) (start main : Nat) (zone : Zone) (parts : List Nat)
    (card : Nat) (found : card ∈ partReceipts g start main zone parts) :
    liveCard g zone card = true := by
  dsimp only [partReceipts] at found
  split at found
  · rename_i valid
    rcases List.mem_cons.mp found with rfl | other
    · simp only [Bool.and_eq_true] at valid
      exact valid.1
    · obtain ⟨part, _, receipt⟩ := List.mem_filterMap.mp other
      obtain ⟨_, event, _, _, matched, _⟩ := List.findSome?_eq_some_iff.mp receipt
      cases event with
      | zone old fresh origin destination =>
        change (if origin == .phased && old == part && destination == zone && liveCard g zone fresh
          then some fresh else none) = some card at matched
        split at matched
        · rename_i hit
          simp only [Bool.and_eq_true] at hit
          cases matched
          exact hit.2
        · contradiction
      | _ => contradiction
  · contradiction

theorem firstTo_count (t : Nat) (z : Zone) (hz : z ≠ .phased) (f : Nat) :
    ∀ (l : List GO) (r : List GO × Event), firstTo (isComp t) z f l = some r →
      (r.1.filter (isComp t)).length + 1 = (l.filter (isComp t)).length
  | [], r, h => by simp [firstTo] at h
  | o :: os, r, h => by
    unfold firstTo at h
    split at h
    · rename_i hq; cases h
      have : isComp t { o with zone := z, p := ({ o.p with id := f, ctrl := zctl o z, ts := f }).reborn } = false := by
        simp [isComp, hz]
      simp only [List.filter_cons, hq, if_true, List.length_cons]
      rw [if_neg (by simp [isComp, hz])]
    · rename_i hq
      cases hr : firstTo (isComp t) z f os with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h; cases h
        have := firstTo_count t z hz f os r' hr
        simp [List.filter_cons, hq, this]

theorem firstTo_none_count (t : Nat) (z : Zone) (f : Nat) :
    ∀ (l : List GO), firstTo (isComp t) z f l = none → (l.filter (isComp t)).length = 0
  | [], _ => rfl
  | o :: os, h => by
    unfold firstTo at h
    split at h
    · cases h
    · rename_i hq
      cases hr : firstTo (isComp t) z f os with
      | none => simp [List.filter_cons, hq, firstTo_none_count t z f os hr]
      | some r' => rw [hr] at h; cases h

/-- the mover's filter is exactly "component of t" (components are in the component zone: never on the
stack, never fixed) when z is not the battlefield -/
theorem q_eq (t : Nat) (z : Zone) (hb : z ≠ .battlefield) :
    (fun o : GO => o.zone != .stack && (nbfx z o && isComp t o)) = isComp t := by
  funext o
  cases h : isComp t o
  · simp
  · have hp : o.zone = .phased := by simp [isComp] at h; exact h.1
    simp [nbfx, nbf, fixd, hp, hb]

/-- one step moves one component (if any is left) -/
theorem first_dec (t : Nat) (z : Zone) (hs : z ≠ .stack) (ho : z ≠ .outside) (hb : z ≠ .battlefield) (hp : z ≠ .phased)
    (g : Game) : nComp ((EffI.first (isComp t) z).run g) t = nComp g t - 1 := by
  simp only [EffI.run, hs, ho, or_self, if_false]
  rw [q_eq t z hb]
  have hE : ∀ g' : Game, entZ z g g' = g' := fun g' => by unfold entZ; simp [hb]
  rw [hE]; unfold nComp
  simp only [StickerClock.renewSelected_objs]
  unfold moveFirst
  cases hr : firstTo (isComp t) z g.fresh g.objs with
  | none => simp [firstTo_none_count t z g.fresh g.objs hr]
  | some r => have := firstTo_count t z hp g.fresh g.objs r hr; simp only [finishFirstMove_objs]; omega

theorem firsts_count (t : Nat) (z : Zone) (hs : z ≠ .stack) (ho : z ≠ .outside) (hb : z ≠ .battlefield) (hp : z ≠ .phased) :
    ∀ (k : Nat) (g : Game), nComp ((firsts t z k).run g) t = nComp g t - k
  | 0, g => rfl
  | k + 1, g => by
    show nComp ((firsts t z k).run ((EffI.first (isComp t) z).run g)) t = _
    rw [firsts_count t z hs ho hb hp k, first_dec t z hs ho hb hp]; omega

theorem app_eq (t : Nat) (l l' : List GO) (h : ∀ x ∈ l', x.zone ≠ .phased) :
    ((l ++ l').filter (isComp t)).length = (l.filter (isComp t)).length := by
  rw [List.filter_append, List.length_append]
  have : l'.filter (isComp t) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [isComp, h x hx])
  rw [this]; rfl

/-- the permanent's move adds no component -/
theorem leave_count (t : Nat) (z : Zone) (hp : z ≠ .phased) (g : Game) :
    nComp ((EffI.leave t z).run g) t ≤ nComp g t := by
  simp only [EffI.run, StickerClock.renewMoved]; split
  · exact Nat.le_refl _
  · unfold moveBf nComp; split
    · exact Nat.le_refl _
    · dsimp only
      rw [app_eq t _ _ (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simpa using hp)]
      exact (List.Sublist.filter (isComp t) List.filter_sublist).length_le

theorem clear_count (t : Nat) (g : Game) :
    nComp ((EffI.gen (clearH t) (fun g => g) (clearH_kept t) id_book).run g) t = nComp g t := by
  show ((g.objs.map (clearH t g)).filter (isComp t)).length = _
  unfold nComp
  rw [List.filter_map]; simp only [List.length_map]
  congr 1; apply List.filter_congr; intro o _
  simp only [Function.comp, clearH, isComp]
  split
  · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h; simp [h.2]
  · rfl

/-- SCHEMA (713.8a-c, 731.3a-c): when a melded or merged permanent leaves the battlefield for z, every
one of its components goes to z in the same effect (none is left in the component zone) -/
theorem leaveParts_all (t : Nat) (z : Zone) (hs : z ≠ .stack) (ho : z ≠ .outside) (hb : z ≠ .battlefield)
    (hp : z ≠ .phased) (g : Game) : nComp ((leaveParts t z).run g) t = 0 := by
  show nComp ((EffI.gen (clearH t) (fun g => g) (clearH_kept t) id_book).run
      ((firsts t z (nComp g t)).run ((EffI.leave t z).run g))) t = 0
  rw [clear_count, firsts_count t z hs ho hb hp]
  have := leave_count t z hp g; omega

end CR.CovW1c_K14b
