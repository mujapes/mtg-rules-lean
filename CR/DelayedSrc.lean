import CR.GameValidAllP1
import CR.GameValidP3
/-!
# 603.7a/b/d/e: delayed triggered abilities in the loop: source, controller, once (R22)

`EffI.delay s c k o pat` (run by the resolving spell or ability) adds one delayed trigger to
Game.dnew; trigC gives it a fresh uid and fires it with `dfire`.

* 603.7a  it is created by the resolution only (one new entry, nothing else in the game changes),
          and sees only events after its creation (delay_born)
* 603.7d/e  it keeps the source and controller the creating effect gave it, and every trigger it
          fires has that controller and that source (delay_new, dfire_ctrl, dfire_src); which
          player that is (the controller of the resolving spell or ability) is the caller's
          (card data, HOLES-FILLED R22-4)
* 603.7b  without a stated duration it triggers only once: at most one trigger per check
          (once_le_one) and it is gone after triggering (once_gone); with a duration it stays
          (lasting_stays) and triggers once per matching event (lasting_count)
-/
namespace CR.DelayedSrc
open CR CR.Gm CR.GameValid CR.GameValidAll

theorem delay_new (g : Game) (s c k : Nat) (o : DOpt) (p : Event → Bool) :
    ((EffI.delay s c k o p).run g).dnew =
      g.dnew ++ [{ ctrl := c, src := s, k := k, dur := o.dur, ref := o.ref, born := g.evs.length, pat := p, tag := g.cleanups }] := rfl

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
