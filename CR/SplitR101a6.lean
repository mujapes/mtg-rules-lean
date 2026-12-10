import CR.EmblemLoop
/-!
# R101: 114.3, an emblem has no characteristics other than its abilities
-/
namespace CR.SplitR101a6
open CR CR.Gm CR.GameValid

/-- 114.3: the emblem an effect creates has no name, no types or subtypes, no colour, no power,
toughness or loyalty, and is not legendary -/
theorem emblem_bare (g : Game) (pl : Nat) :
    ∃ n ∈ ((EffI.emblem pl).run g).objs, n.emblem = true ∧ n.zone = .command ∧ n.p.name = 0 ∧
      n.p.ctype = 0 ∧ n.p.subs = [] ∧ n.p.color = 0 ∧ n.p.power = 0 ∧ n.p.tough = 0 ∧
      n.p.loyalty = 0 ∧ n.p.pw = false ∧ n.p.creatureOrBattle = false ∧ n.p.legend = false :=
  ⟨_, (EmblemLoop.run_new g pl).1, by simp [emblemNew]⟩

end CR.SplitR101a6
