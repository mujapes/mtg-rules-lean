import CR.GameValidAllP1
import CR.GameValidP3
import CR.GameSpell
import CR.GameValidStackP6
/-!
# 603.7a/b/d/e: delayed triggered abilities in the loop: source, controller, once (R22)

`EffI.delay s c k o pat` (run by the resolving spell or ability) adds one delayed trigger to
Game.dnew; trigC gives it a fresh uid and fires it with `dfire`.

* 603.7a  it is created by the resolution only (one new entry, nothing else in the game changes),
          and sees only events after its creation (delay_born)
* 603.7d  a spell instruction can derive its delayed ability's source and controller
          from the resolving spell rather than supplying a controller in card data.
* 603.7e  delayed abilities created by other abilities retain the supplied source and controller.
* 603.7b  without a stated duration it triggers only once: at most one trigger per check
          (once_le_one) and it is gone after triggering (once_gone); with a duration it stays
          (lasting_stays) and triggers once per matching event (lasting_count)
-/
namespace CR.DelayedSrc
open CR CR.Gm CR.GameValid CR.GameValidAll

theorem delay_new (g : Game) (s c k : Nat) (o : DOpt) (p : Event → Bool) :
    ((EffI.delay s c k o p).run g).dnew =
      g.dnew ++ [{ ctrl := c, src := s, k := k, dur := o.dur, ref := o.ref, born := g.evs.length, pat := p, tag := g.cleanups }] := rfl

/-- Record the resolving spell's identity and controller before its
instructions run, and create the delayed trigger after those instructions. -/
def delayFromSpell (spell ability : Nat) (action : EffI) (opts : DOpt) (pattern : Event → Bool) : EffI :=
  .look (fun g => ((findStack g spell).map (fun card => card.p.ctrl + 1)).getD 0) fun
    | 0 => action
    | controller + 1 => .seq action (.delay spell controller ability opts pattern)

theorem spell_delay_source_controller (g : Game) (spell ability : Nat) (card : GO)
    (action : EffI) (opts : DOpt) (pattern : Event → Bool) (found : findStack g spell = some card) :
    let after := action.run g
    ((delayFromSpell spell ability action opts pattern).run g).dnew =
      after.dnew ++ [{ ctrl := card.p.ctrl, src := spell, k := ability, dur := opts.dur, ref := opts.ref, born := after.evs.length, pat := pattern, tag := after.cleanups }] := by
  simp [delayFromSpell, EffI.run, found]

/-- The creating ability passes its source and recorded stack
controller to the delayed ability, even if the source has left. -/
def delayFromAbility (entry : Nat × Nat) (ability : Nat) (action : EffI)
    (opts : DOpt) (pattern : Event → Bool) : EffI :=
  .look (fun g => ((GameValidStack.resolvingAbilityController g entry).map (· + 1)).getD 0) fun
    | 0 => action
    | controller + 1 => .seq action (.delay entry.1 controller ability opts pattern)

theorem ability_delay_source_controller (g : Game) (entry : Nat × Nat) (ability controller : Nat)
    (action : EffI) (opts : DOpt) (pattern : Event → Bool)
    (found : GameValidStack.resolvingAbilityController g entry = some controller) :
    let after := action.run g
    ((delayFromAbility entry ability action opts pattern).run g).dnew =
      after.dnew ++ [{ ctrl := controller, src := entry.1, k := ability, dur := opts.dur, ref := opts.ref,
                       born := after.evs.length, pat := pattern, tag := after.cleanups }] := by
  simp [delayFromAbility, EffI.run, found]

theorem delay_born (g : Game) (s c k : Nat) (o : DOpt) (p : Event → Bool) (d : DT)
    (hd : d ∈ ((EffI.delay s c k o p).run g).dnew) (hn : d ∉ g.dnew) : d.born = g.evs.length ∧ d.ctrl = c ∧ d.src = s := by
  rw [delay_new] at hd
  rcases List.mem_append.mp hd with h | h
  · exact absurd h hn
  · simp at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem delay_objs (g : Game) (s c k : Nat) (o : DOpt) (p : Event → Bool) :
    ((EffI.delay s c k o p).run g).objs = g.objs ∧ ((EffI.delay s c k o p).run g).evs = g.evs := ⟨rfl, rfl⟩

theorem dfire_ctrl (d : DT) (evs : List Event) (w : Waiting (Nat × Nat)) (h : w ∈ dfire d evs) :
    w.ctrl = d.ctrl ∧ w.ab = (d.src, 2 * d.k + 2) := by
  unfold dfire at h; split at h
  · simp only [List.mem_map] at h; obtain ⟨_, _, e⟩ := h; rw [← e]; exact ⟨rfl, rfl⟩
  · split at h
    · simp at h; rw [h]; exact ⟨rfl, rfl⟩
    · cases h

theorem dfire_src (d : DT) (evs : List Event) (w : Waiting (Nat × Nat)) (h : w ∈ dfire d evs) :
    w.ab.1 = d.src := by rw [(dfire_ctrl d evs w h).2]

theorem once_le_one (d : DT) (evs : List Event) (h : d.lasting = false) : (dfire d evs).length ≤ 1 := by
  unfold dfire; rw [h]; simp only [Bool.false_eq_true, if_false]; split <;> simp

theorem once_gone (d : DT) (evs : List Event) (h : d.lasting = false) (hf : evs.any d.pat = true) :
    dleft d evs = false := by
  simp [dleft, h, hf]

theorem lasting_stays (d : DT) (evs : List Event) (h : d.lasting = true) : dleft d evs = true := by
  simp [dleft, h]

theorem lasting_count (d : DT) (evs : List Event) (h : d.lasting = true) :
    (dfire d evs).length = (evs.filter d.pat).length := by
  simp [dfire, h]

end CR.DelayedSrc
