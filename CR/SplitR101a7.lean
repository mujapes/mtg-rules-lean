import CR.TokenWords
/-!
# R101: 111.6, a token is not a card, on the game's token creation
-/
namespace CR.SplitR101a7
open CR.Gm CR.SB CR.CardWords CR.PermWords CR.TokenWords

/-- 111.6: creating a token adds a new object (with a created event) that is not a card -/
theorem created_not_card (g : Game) (p : SB.Perm) :
    ∃ n ∈ (create g p).objs, isCard n = false ∧ (create g p).evs = g.evs ++ [.created g.fresh] :=
  ⟨made g p, made_in g p, made_not_card g p, (create_new g p).2.1⟩

end CR.SplitR101a7
