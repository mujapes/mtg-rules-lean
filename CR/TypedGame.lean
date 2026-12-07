import CR.GameMain
import CR.LayerType
/-!
# Whole games with type-changing effects (613.1d layer 4, 205.3d, 506.4)
The headline theorem quantifies over every starting state, whatever its layer-4 rule `ty`
(any stable rule; `tyG base` reads Game.teffs, which `EffI.typeC` spells add to). So whole games
where spells change types keep every invariant.
-/
namespace CR.TypedGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- THEOREM: a fresh game whose layer 4 is driven by printed types + type-changing effects created
during play (EffI.typeC) never reaches an invalid state, whatever the players do -/
theorem typed_game_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (base : Nat → TyV) (_hty : s.cc.c.ps.s.ty = tyG base) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) :=
  no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is

/-- the layer-4 rule never changes inside the 117.5 window -/
theorem window_ty (abil) (n a : Nat) (s : WG) : (window (wsys abil) n a s).ty = s.ty := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => t.ty = s.ty)
    (fun t ht => by show (wstepL abil t).ty = s.ty; unfold wstepL wstep; split <;> (try split) <;> exact ht) s rfl

end CR.TypedGame

namespace CR.TypedGame
open CR CR.Gm

/-- THEOREM (514.2): after cleanup no "until end of turn" type-changing effect is left -/
theorem cleanup_ends_eot (g : Game) (t) (h : t ∈ (cleanupG g).teffs) : t.2.2.2.2.2.1 = false := by
  simp only [cleanupG, List.mem_filter] at h; simpa using h.2

/-- lasting type-changing effects survive cleanup -/
theorem cleanup_keeps_lasting (g : Game) (t) (h : t ∈ g.teffs) (hl : t.2.2.2.2.2.1 = false) : t ∈ (cleanupG g).teffs := by
  simp only [cleanupG, List.mem_filter]; exact ⟨h, by simp [hl]⟩

end CR.TypedGame
