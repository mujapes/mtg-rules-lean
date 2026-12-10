import CR.GameWin
/-!
# 613.5, 611.3a, 117.2b on the loop's trigger window: characteristics are always recomputed before priority (R34)

613.5: "The application of continuous effects as described by the layer system is continually and
automatically performed by the game." 611.3a: a static ability's effect isn't locked in. 117.2b: static
abilities continuously affect the game, priority doesn't apply to them. On the loop
every move ends in the trigger window (117.5), whose SBA rounds look at the recomputed board
(GameWin.wstepL lays first) and whose last step stores the recomputed board (withStack: `lay`).
Here: the board a player gets priority on is always a fixed point of the layer recomputation (nothing
left to recompute, laid_after_window), and each SBA round reads the current layered characteristics
(round_reads_layers), whatever the stored ones were.
-/
namespace CR.LayersAlways
open CR CR.Gm

/-- THEOREM (613.5, 611.3a): after the window the stored board is the layered board: recomputing changes nothing -/
theorem laid_after_window (abil : GO → List GPat) (n active : Nat) (s : WG) :
    lay (window (wsys abil) n active s).tyOf (window (wsys abil) n active s).ty (window (wsys abil) n active s).pt
      (window (wsys abil) n active s).g = (window (wsys abil) n active s).g := by
  show lay _ _ _ (lay _ _ _ _) = lay _ _ _ _
  exact lay_idem _ _ _ (sbaFix (wsys abil).toSBASys s).tyS (sbaFix (wsys abil).toSBASys s).ptIdem _

/-- THEOREM (613.5): an SBA round decides on the layered board: on any two stored boards with the same
layered characteristics, a round that does something does the same thing -/
theorem round_reads_layers (abil : GO → List GPat) (s : WG) (g' : Game)
    (h : lay s.tyOf s.ty s.pt g' = lay s.tyOf s.ty s.pt s.g) (ha : applies (lay s.tyOf s.ty s.pt s.g) = true) :
    wstepL abil { s with g := g' } = wstepL abil s := by
  unfold wstepL; simp only [h, ha, if_true]

end CR.LayersAlways
