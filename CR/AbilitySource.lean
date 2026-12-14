import CR.TimingLoop
import CR.TrigLoop
/-!
# 113.7, 113.7a, 109.4b on the loop's stack entries and waiting triggers (R34)

* 113.7: the source of an activated ability on the stack is the object whose ability was activated:
  the loop's activation pushes the key (src, 2k+1) naming that object (act_source); the source of a
  triggered ability waiting to be put on the stack is the object whose ability triggered, and
  109.4b: it is controlled by the player who controlled that source when it triggered, read on the
  board the event looks at (trig_source)
* 113.7a: once activated or triggered, the ability exists independently of its source: an activation
  that sacrificed or otherwise removed its source still leaves its entry on the stack (act_source
  has no condition on the source afterwards), and an SBA round that destroys sources never touches
  the stack (source_gone_stack)
-/
namespace CR.AbilitySource
open CR CR.Gm CR.GameValid

/-- THEOREM (113.7, 113.7a): an activation that happens puts on the stack an entry whose source is
the activated object, whatever became of that object while the costs were paid -/
theorem act_source (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : activate abil m c pl src k cs ≠ c) :
    ∃ x, (activate abil m c pl src k cs).ps.s.stack = x :: c.ps.s.stack ∧ x.1 = src := by
  rcases TimingLoop.act_keeps_priority abil m c pl src k cs with e | ⟨_, _, e⟩
  · exact absurd e h
  · exact ⟨_, e, rfl⟩

/-- THEOREM (113.7, 109.4b): a triggered ability of an object's own abilities waits with that object
as its source and that object's controller (on the board the event is looked at) as its controller -/
theorem trig_source (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ (lookIn pre post e).objs.flatMap (fun o => if hasAbil (lookIn pre post e) o then
      ((List.range (abil o).length).filterMap (fun k => match (abil o)[k]? with
        | some p => if trigHas (lookIn pre post e) o k && p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
        | none => none)) ++ grantFires (lookIn pre post e) o e else [])) :
    ∃ o ∈ (lookIn pre post e).objs, w.ab.1 = o.p.id ∧ w.ctrl = o.p.ctrl := by
  obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
  refine ⟨o, ho, ?_⟩
  split at hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hw
      split at hk
      · split at hk
        · cases hk; exact ⟨rfl, rfl⟩
        · cases hk
      · cases hk
    · unfold grantFires at hw; obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hw
      split at hx
      · split at hx
        · cases hx; exact ⟨rfl, rfl⟩
        · cases hx
      · cases hx
  · simp at hw

/-- THEOREM (113.7a): an SBA round (destroying sources included) leaves every ability on the stack where it is -/
theorem source_gone_stack (abil : GO → List GPat) (s : WG) : (wstepL abil s).stack = s.stack := by
  unfold wstepL; split
  · unfold wstep; split <;> rfl
  · rfl

/-- 700.7: an instruction acting on its existing source uses the entry's
object ID. A quality in the wording does not become a target or a filter. -/
def withThisObject (entry : Nat × Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => if (objById g entry.1).isSome then 1 else 0)
    (fun present => if present = 1 then effect entry.1 else .prims 0 [])

theorem thisObject_present (g : Game) (entry : Nat × Nat) (o : GO)
    (found : objById g entry.1 = some o) (effect : Nat → EffI) :
    (withThisObject entry effect).run g = (effect entry.1).run g := by
  simp [withThisObject, EffI.run, found]

theorem thisObject_gone (g : Game) (entry : Nat × Nat)
    (gone : objById g entry.1 = none) (effect : Nat → EffI) :
    (withThisObject entry effect).run g = g := by
  simp [withThisObject, EffI.run, gone, runPrims]

end CR.AbilitySource
