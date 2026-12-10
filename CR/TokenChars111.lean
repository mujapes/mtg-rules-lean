import CR.GameToken
/-!
# 111.3, 111.9 on the real Game (GameToken.tokO, R87 coverage)

* 111.3 the creating effect defines the token's characteristics; they act like printed values
* 111.9 "create [name], a legendary ..." = a token with that name that is legendary
-/
namespace CR.TokenChars111
open CR CR.Gm

/-- 111.3: the characteristics the creating effect defines (name, legendary, toughness,
planeswalker, loyalty, aura, creature-or-battle) are exactly the token's characteristics -/
theorem chars_defined (g : Game) (p : SB.Perm) :
    (tokO g p).p.name = p.name ∧ (tokO g p).p.legend = p.legend ∧ (tokO g p).p.tough = p.tough ∧
    (tokO g p).p.pw = p.pw ∧ (tokO g p).p.loyalty = p.loyalty ∧ (tokO g p).p.aura = p.aura ∧
    (tokO g p).p.creatureOrBattle = p.creatureOrBattle := by
  simp [tokO, SB.Perm.setF]

/-- 111.9: creating a named legendary token gives a legendary token with that name -/
theorem legendary_named (g : Game) (p : SB.Perm) (nm : Nat) :
    (tokO g { p with name := nm, legend := true }).p.name = nm ∧
    (tokO g { p with name := nm, legend := true }).p.legend = true ∧
    (tokO g { p with name := nm, legend := true }).token = true := by
  simp [tokO, SB.Perm.setF]

end CR.TokenChars111
