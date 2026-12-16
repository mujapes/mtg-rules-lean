import CR.ExtStore
import CR.GameValidAllP2
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: "an ability that triggers whenever a player [does keyword action X] triggers after the
process is complete, even if some or all of those actions were impossible"

A keyword action X on the effect language is its body (any EffI) followed by X's completion event
(`Event.ext tag args`, emitted by the ExtStore bookkeeping step). THE GENERAL THEOREM `done_evs`:
for EVERY body and every game, the completion event is the last event logged, after every event
the body logged, and it is logged whatever the body did (`done_noop`: a body that changed nothing,
all actions impossible, still logs it). `done_fires`: the loop's trigger collection
(Gm.collect, read by GameValidAllP2.trigNew on the events since the resolution began) contains
every matching triggered ability of a permanent with abilities in the post-resolution game.
-/
namespace CR.KwR110a
open CR CR.Gm CR.GameValid

/-- keyword action: body, then its completion event -/
def doneE (body : EffI) (tag : Nat) (args : Game → List Int) : EffI :=
  .seq body (.book (fun g => Ext.emit g tag (args g)) (Ext.emit_book tag args))

/-- THE GENERAL THEOREM: the completion event is logged last, after all of the body's events -/
theorem done_evs (body : EffI) (tag : Nat) (args : Game → List Int) (g : Game) :
    ((doneE body tag args).run g).evs = (body.run g).evs ++ [.ext tag (args (body.run g))] ∧
    ((doneE body tag args).run g).objs = (body.run g).objs := ⟨rfl, rfl⟩

/-- even if every action of the process was impossible (the body changed nothing), the event is logged -/
theorem done_noop (body : EffI) (tag : Nat) (args : Game → List Int) (g : Game) (h : body.run g = g) :
    ((doneE body tag args).run g).evs = g.evs ++ [.ext tag (args g)] := by
  rw [(done_evs body tag args g).1, h]

/-- the events since resolution began (index n) end with the completion event -/
theorem done_new (body : EffI) (tag : Nat) (args : Game → List Int) (g : Game) (n : Nat)
    (hn : n ≤ (body.run g).evs.length) :
    ((doneE body tag args).run g).evs.drop n = (body.run g).evs.drop n ++ [.ext tag (args (body.run g))] := by
  rw [(done_evs body tag args g).1, List.drop_append_of_le_length hn]

/-- a non-zone extension event does not look back: triggers read the post-resolution game -/
theorem fires_ext (abil : GO → List GPat) (pre post : Game) (o : GO) (ho : o ∈ post.objs)
    (ha : hasAbil post o = true) (k : Nat) (p : GPat) (hp : (abil o)[k]? = some p) (hth : trigHas post o k = true)
    (tag : Nat) (a : List Int)
    (hm : p o (.ext tag a) = true) (within : triggerEventInRange post o (.ext tag a) = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post (.ext tag a) := by
  unfold fires sourceFires; apply List.mem_append_left
  have hl : lookIn pre post (.ext tag a) = post := by simp [lookIn, looksBack]
  rw [hl]; apply List.mem_flatMap.mpr; refine ⟨o, ho, ?_⟩
  simp only [within, ha, Bool.and_self, if_true]; apply List.mem_append_left; apply List.mem_filterMap.mpr
  have hk : k < (abil o).length := by
    rcases (List.getElem?_eq_some_iff.mp hp) with ⟨h, _⟩; exact h
  exact ⟨k, List.mem_range.mpr hk, by simp [hp, hm, hth]⟩

/-- THEOREM (603.2 on the loop): every triggered ability matching X's completion event, of a
permanent with abilities after the resolution, is among the abilities collected from the events
since the resolution began, whatever the body did -/
theorem done_fires (abil : GO → List GPat) (pre : Game) (body : EffI) (tag : Nat) (args : Game → List Int)
    (g : Game) (n : Nat) (hn : n ≤ (body.run g).evs.length) (o : GO)
    (ho : o ∈ ((doneE body tag args).run g).objs) (ha : hasAbil ((doneE body tag args).run g) o = true)
    (k : Nat) (p : GPat) (hp : (abil o)[k]? = some p) (hth : trigHas ((doneE body tag args).run g) o k = true)
    (hm : p o (.ext tag (args (body.run g))) = true)
    (within : triggerEventInRange ((doneE body tag args).run g) o (.ext tag (args (body.run g))) = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈
      collect abil pre ((doneE body tag args).run g) (((doneE body tag args).run g).evs.drop n) := by
  rw [done_new body tag args g n hn]; unfold collect
  rw [List.flatMap_append]; apply List.mem_append_right
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact fires_ext abil pre _ o ho ha k p hp hth tag _ hm within

end CR.KwR110a
