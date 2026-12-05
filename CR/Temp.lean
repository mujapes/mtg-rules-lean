/-!
# temporary permanents as ONE rule: (when it goes, where it goes, leave-replacement)
* 702.109 dash: haste; at beginning of the next end step return it to owner's hand
* 702.152 blitz: haste + "when it dies draw a card"; at beginning of next end step sacrifice it
* 702.74 evoke: when it enters, if evoked, sacrifice it (ETB trigger, 603.4 intervening if)
* 702.84 unearth: haste; at beginning of next end step exile it; if it would leave the
  battlefield it is exiled instead of going anywhere else (614 replacement)
The end-step parts are delayed triggers (603.7, Delayed.lean): they trigger once.
-/
namespace CR.Temp

inductive Z where | hand | gy | exile | bf
deriving DecidableEq

inductive Kind where | dash | blitz | evoke | unearth

/-- where the delayed / ETB trigger moves it (blitz/evoke sacrifice => graveyard) -/
def fate : Kind → Z
  | .dash => .hand | .blitz => .gy | .evoke => .gy | .unearth => .exile

/-- leave-the-battlefield replacement: only unearth replaces the destination -/
def leaveTo (k : Kind) (dest : Z) : Z := match k with | .unearth => .exile | _ => dest

theorem unearth_always_exiled (dest : Z) : leaveTo .unearth dest = .exile := rfl
theorem dash_keeps (dest : Z) : leaveTo .dash dest = dest := rfl
theorem blitz_keeps (dest : Z) : leaveTo .blitz dest = dest := rfl

/-- after its trigger, the temporary permanent is never on the battlefield -/
theorem gone_after (k : Kind) : leaveTo k (fate k) ≠ .bf := by cases k <;> simp [fate, leaveTo]

/-- unearth: even a bounce ends in exile -/
theorem unearth_bounce : leaveTo .unearth .hand = .exile := rfl
end CR.Temp
