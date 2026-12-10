import CR.GameValidStackP1
/-!
# 702.11 hexproof (a, c, f, g) and 702.122b/c "crews" / "crewed by" on the loop (R32) — a LEAF

* 702.11a: hexproof is a static ability: the loop reads it live from the layer-6 parameter list at
  every target check (hexFrom_live)
* 702.11c: a player with hexproof can't be the target of spells or abilities an opponent controls
  (the loop's general target rule tgtGen) — hex_player
* 702.11f/g: "hexproof from A and from B" / "from each ..." are separate instances: hexproof holds iff
  one instance hits (hex_any), adding one never removes it (hex_more)
* 702.122b/c: the activation records the creatures tapped for a crew cost (Game.crewd, written by the
  loop's activation through crewRec): the Vehicle is "crewed by" each of them (crewed_by)
-/
namespace CR.KwHexCrew
open CR CR.Gm CR.GameValidStack

/-- THEOREM (702.11a): hexproof is read live (layer 6 now) at every check -/
theorem hexFrom_live (g : Game) (o : GO) (s : SB.Perm) :
    hexFrom g o s = (kwP6 g o).any (fun v => v.1 == SB.Flag.hexproof && Qual.hits g v.2 s) := rfl

/-- THEOREM (702.11c): a player with hexproof from the source's quality can't be targeted by an opponent's spell or ability -/
theorem hex_player (g : Game) (s : SB.Perm) (p : Nat) (hp : p ≠ s.ctrl) (hh : hexPl g p s = true) :
    tgtGen g s (.pl p) = false := by
  simp [tgtGen, hp, hh]

def hexIn (g : Game) (l : List (Nat × Nat)) (s : SB.Perm) : Bool :=
  l.any fun v => v.1 == SB.Flag.hexproof && Qual.hits g v.2 s

/-- THEOREM (702.11f/g): hexproof holds iff one separate instance hits -/
theorem hex_any (g : Game) (l : List (Nat × Nat)) (s : SB.Perm) :
    hexIn g l s = true ↔ ∃ q, (SB.Flag.hexproof, q) ∈ l ∧ Qual.hits g q s = true := by
  simp only [hexIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, q⟩, hm, hk, hq⟩; simp only at hk hq; subst hk; exact ⟨q, hm, hq⟩
  · rintro ⟨q, hm, hq⟩; exact ⟨_, hm, rfl, hq⟩

theorem hex_more (g : Game) (l l' : List (Nat × Nat)) (s : SB.Perm) (h : hexIn g l s = true) : hexIn g (l ++ l') s = true := by
  simp only [hexIn, List.any_append, Bool.or_eq_true]; exact .inl h

/-- 702.122c: Vehicle v was crewed by creature i (latest crew-type activation of v) -/
def crewedBy (g : Game) (v i : Nat) : Bool := ((g.crewd.find? (·.1 == v)).map (·.2.contains i)).getD false

/-- THEOREM (702.122b/c): after an activation with a crew cost tapping cs, the Vehicle is crewed by each of them -/
theorem crewed_by (g : Game) (src : Nat) (a : Ab) (cs : List Nat) (hc : a.crew.isSome = true) (i : Nat) (hi : i ∈ cs) :
    crewedBy (crewRec g src a cs) src i = true := by
  simp [crewedBy, crewRec, hc, List.contains_iff_mem.mpr hi, hi]

end CR.KwHexCrew
