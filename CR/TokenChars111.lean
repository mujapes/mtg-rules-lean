import CR.GameValidP3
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

open CR.GameValid

/-- 111.10 / 111.11: a named token first uses its predefined profile,
then the card's Oracle profile if the name has no predefined token. -/
def namedTokenProfile (predefined oracle : Nat → Option SB.Perm) (player name : Nat) : Option SB.Perm :=
  ((predefined name).or (oracle name)).map (fun profile => { profile with ctrl := player, name := name })

def createNamedToken (predefined oracle : Nat → Option SB.Perm) (player name : Nat) : EffI :=
  .tokenOf (fun _ => namedTokenProfile predefined oracle player name)

theorem create_predefined_token (predefined oracle : Nat → Option SB.Perm) (player name : Nat)
    (g : Game) (profile : SB.Perm) (h : predefined name = some profile) :
    (createNamedToken predefined oracle player name).run g =
      create g { profile with ctrl := player, name := name } := by
  simp [createNamedToken, namedTokenProfile, h, EffI.run]

theorem create_oracle_token (predefined oracle : Nat → Option SB.Perm) (player name : Nat)
    (g : Game) (profile : SB.Perm) (hp : predefined name = none) (ho : oracle name = some profile) :
    (createNamedToken predefined oracle player name).run g =
      create g { profile with ctrl := player, name := name } := by
  simp [createNamedToken, namedTokenProfile, hp, ho, EffI.run]

end CR.TokenChars111
