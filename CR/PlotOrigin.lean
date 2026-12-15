import CR.GameValidAllP4

/-! # 702.170f: the plot special action can be granted in another zone -/

namespace CR.PlotOrigin
open CR.Gm CR.GameValid CR.GameValidAll

theorem granted_plot_found (R : Rules) (g : Game) (player id slot : Nat)
    (source : GO) (costs : Cost × Cost × Bool)
    (notInHand : findHand g player id = none)
    (found : objById g id = some source)
    (granted : plotAccessible R g player slot source = true)
    (offered : (R.exSA source.p.name)[slot]? = some costs) :
    saFind R g player id slot = some (source, costs) := by
  simp [saFind, notInHand, found, Option.filter, granted, offered]

theorem plot_uses_existing_zone (g : Game) (id : Nat) (source : GO)
    (found : objById g id = some source) :
    saOrigin g id = source.zone := by
  simp [saOrigin, found]

end CR.PlotOrigin
