import CR.GameValidAllP3

/-! # 603.7g: delayed triggers granted by a special action's source -/

namespace CR.SpecialActionDelay
open CR.Gm CR.GameValid CR.GameValidAll

/-- The action is available while its source is on the battlefield and its
own conditions hold. A delayed trigger created by the completed action
records the source and its controller from the game in which it was taken. -/
def grantedAction (source key : Nat) (options : DOpt) (pattern : Event → Bool)
    (action : SAct) : SAct :=
  { action with
    ok := fun pos g player => (findBf g source).isSome && action.ok pos g player
    delayed := fun player before after =>
      let existing := action.delayed player before after
      match findBf before source with
      | none => existing
      | some o => existing ++ [{ src := source, ctrl := ctlLive before o, k := key, dur := options.dur, ref := options.ref, born := after.evs.length, pat := pattern, tag := after.cleanups }] }

theorem granted_action_registration (source key player : Nat) (options : DOpt)
    (pattern : Event → Bool) (action : SAct) (before after : Game) (object : GO)
    (found : findBf before source = some object) :
    (grantedAction source key options pattern action).delayed player before after =
      action.delayed player before after ++ [{ src := source, ctrl := ctlLive before object, k := key, dur := options.dur, ref := options.ref, born := after.evs.length, pat := pattern, tag := after.cleanups }] := by
  simp [grantedAction, found]

theorem action_needs_source (source key : Nat) (options : DOpt) (pattern : Event → Bool)
    (action : SAct) (before : Game) (pos : TurnPos) (player : Nat)
    (absent : findBf before source = none) :
    (grantedAction source key options pattern action).ok pos before player = false := by
  simp [grantedAction, absent]

end CR.SpecialActionDelay
