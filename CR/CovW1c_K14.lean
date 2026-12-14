import CR.GameValidStackP3
import CR.StickerComponent
/-!
# W1c K14 (B6): mutate resolution as a merge on the loop's own path

The obstacle recorded by W1b: the finishSpell entry hook's frame (EntOnly) cannot move the spell into
the component zone. On the loop's path no hook is needed: a resolving spell's effect runs while the
spell is still on the stack and its card then goes to the destination the card data gives
(`leaveStack`/`moveStackObj`, which keeps every GO field it does not set). So a mutating creature
spell with a legal target t resolves as:
  1. `markE s t` (EffI.gen, Kept): the spell object s on the stack becomes a component of t
     (GO.partOf := t, W1b);
  2. `topE s t` when it goes on top (EffI.gen, Kept): t takes the spell's characteristics, keeping its
     own id, controller, damage, counters, tapped status, attachment and timestamp (731.2);
  3. destination `.phased` (the component zone): the card leaves the stack into the component zone,
     still a component of t; it never enters the battlefield (702.140c).
Theorems quantified over every game, spell and target.
-/
namespace CR.CovW1c_K14
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- 1: the spell object becomes a component of t -/
def markH (s t : Nat) (_ : Game) (o : GO) : GO :=
  if o.p.id == s && o.zone == .stack then { o with partOf := some t } else o

theorem markH_kept (s t : Nat) (g : Game) : Kept (markH s t g) := fun o => by
  unfold markH; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem id_book : BookOnly (fun g : Game => g) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def markE (s t : Nat) : EffI :=
  .gen (markH s t) (StickerComponent.adopt .stack s t) (markH_kept s t)
    (StickerComponent.adopt_book .stack s t)

/-- 731.2: the merged permanent's characteristics when the spell goes on top: the spell's
characteristics with the permanent's own id, controller, damage, counters, tapped status,
attachment and timestamp (it is the same object, 731.2/702.140c) -/
def mergeP (top o : SB.Perm) : SB.Perm :=
  { top with id := o.id, ctrl := o.ctrl, damage := o.damage, dt := o.dt, tapped := o.tapped,
             plus := o.plus, minus := o.minus, ctrs := o.ctrs, attached := o.attached, ts := o.ts,
             loyalty := o.loyalty, defense := o.defense, kwc := o.kwc, des := o.des, bctl := o.bctl }

/-- the spell on the stack (its record) -/
def stackRec (g : Game) (s : Nat) : Option SB.Perm :=
  (g.objs.find? (fun o => o.p.id == s && o.zone == .stack)).map (·.p)

def topH (s t : Nat) (g : Game) (o : GO) : GO :=
  if o.p.id == t && o.zone == .battlefield then
    match stackRec g s with
    | some sp => { o with p := mergeP sp o.p }
    | none => o
  else o

theorem topH_kept (s t : Nat) (g : Game) : Kept (topH s t g) := fun o => by
  unfold topH; split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def topE (s t : Nat) : EffI := .gen (topH s t) (fun g => g) (topH_kept s t) id_book

/-- the mutating spell's effect: merge, on top (over) or under -/
def mutateE (s t : Nat) (over : Bool) : EffI :=
  if over then .seq (markE s t) (topE s t) else markE s t

theorem markE_run (s t : Nat) (g : Game) :
    (markE s t).run g = { StickerComponent.adopt .stack s t g with objs := g.objs.map (markH s t g) } := rfl

theorem mutateE_stickers (s t : Nat) (over : Bool) (g : Game)
    (legal : StickerComponent.canAdopt g .stack s t = true) :
    ((mutateE s t over).run g).ext StickerTrace.tag =
      (g.ext StickerTrace.tag).map (StickerComponent.adoptRow g.evs s t) := by
  cases over <;> exact StickerComponent.adopt_rows _ _ _ _ legal

/-- SCHEMA (608.3d, 702.140c, 731.1): after the mutating spell's effect, its card leaves the stack into
the component zone (never the battlefield) as a component of the target t; t stays the same object on
the battlefield (same id, zone) -/
theorem merge_component (s t : Nat) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == s && o.zone == .stack) = some o) (hts : t ≠ s) :
    let g1 := (markE s t).run g
    ∃ y ∈ (moveStackObj g1 s .phased).objs, y.zone = .phased ∧ y.partOf = some t ∧
      (∀ x ∈ g.objs, x.p.id = t → x.zone = .battlefield → ∃ x' ∈ (moveStackObj g1 s .phased).objs, x'.p.id = t ∧ x'.zone = .battlefield) := by
  intro g1
  have hz : o.zone = .stack := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hid : o.p.id = s := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hm : markH s t g o = { o with partOf := some t } := by simp [markH, hid, hz]
  have hf1 : g1.objs.find? (fun o => o.p.id == s && o.zone == .stack) = some { o with partOf := some t } := by
    show (g.objs.map (markH s t g)).find? _ = _
    rw [List.find?_map]
    have : (g.objs.find? ((fun o => o.p.id == s && o.zone == .stack) ∘ markH s t g)) = some o := by
      have e : ((fun o => o.p.id == s && o.zone == .stack) ∘ markH s t g) = (fun o => o.p.id == s && o.zone == .stack) := by
        funext x; simp only [Function.comp, markH]; split <;> rfl
      rw [e, hf]
    rw [this]; simp [hm]
  unfold moveStackObj; rw [hf1]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, ?_⟩
  intro x hx hxt hxz
  refine ⟨markH s t g x, List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hx, ?_⟩), ?_, ?_⟩
  · simp [markH, hxt, hts]
  · simp [markH, hxt, hts]
  · simp [markH, hxt, hts, hxz]

/-- SCHEMA (702.140c, 731.2): merging on top: the merged permanent (the same object t) has the spell's
characteristics, and keeps its own id, controller, damage, counters, tapped status and timestamp -/
theorem merge_on_top (s t : Nat) (g : Game) (x : GO) (hx : x.p.id = t) (hz : x.zone = .battlefield) (sp : SB.Perm)
    (hs : stackRec g s = some sp) :
    topH s t g x = { x with p := mergeP sp x.p } ∧ (mergeP sp x.p).id = x.p.id ∧ (mergeP sp x.p).ctrl = x.p.ctrl ∧
      (mergeP sp x.p).name = sp.name ∧ (mergeP sp x.p).power = sp.power ∧ (mergeP sp x.p).tough = sp.tough ∧
      (mergeP sp x.p).damage = x.p.damage ∧ (mergeP sp x.p).plus = x.p.plus := by
  refine ⟨by simp [topH, hx, hz, hs], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CR.CovW1c_K14
