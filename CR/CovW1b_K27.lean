import CR.GameValidStackP6
/-!
# W1b K27: the further qualities on the machine (historic, outlaw, modified, basic, basic land type, worthy, colour pairs)

W1b widened THE quality function `Qual.hits` without re-encoding any code: code 0 with q / 8 = 0 is
still "everything" (702.16j); code 0 with q / 8 = k ≥ 1 is the further quality `Qual.x k`. Every loop
reader of qualities (protection `protFrom`, landwalk, sacrifice costs `sacOK`, ...) therefore reads
them. Schema: a protection instance from quality 8k protects from exactly the sources with quality k;
a "sacrifice a [quality] you control" cost accepts exactly your permanents with it.
Quantified over every game, object and source.
-/
namespace CR.CovW1b_K27
open CR CR.Gm CR.GameValidStack

theorem hits_x (g : Game) (k : Nat) (hk : 1 ≤ k) (s : SB.Perm) : Qual.hits g (8 * k) s = Qual.x g k s := by
  have h1 : (8 * k) % 8 = 0 := by omega
  have h2 : (8 * k) / 8 = k := by omega
  have h3 : (k == 0) = false := by simp; omega
  simp only [Qual.hits, h1, h2, h3, Bool.false_or]

/-- SCHEMA: o with protection from further quality k (a (protection, 8k) instance in live layer 6)
has protection from every source with that quality -/
theorem prot_x (g : Game) (o : GO) (s : SB.Perm) (k : Nat) (hk : 1 ≤ k)
    (hp : (SB.Flag.protection, 8 * k) ∈ kwP6 g o) (hs : Qual.x g k s = true) : protFrom g o s = true := by
  unfold protFrom
  exact List.any_eq_true.mpr ⟨_, hp, by simp [hits_x g k hk s, hs]⟩

/-- SCHEMA: "sacrifice a [quality k] you control" accepts permanent i exactly when i is a permanent pl
controls with that quality (700.12a: only permanents are considered) -/
theorem sac_x (g : Game) (pl i k : Nat) (hk : 1 ≤ k) :
    sacOK g pl (8 * k) i = g.objs.any (fun o => o.p.id == i && onBf o && o.p.ctrl == pl && Qual.x g k o.p) := by
  unfold sacOK; congr 1; funext o; rw [hits_x g k hk]

/-- 700.6 historic: legendary, artifact or Saga -/
theorem historic (g : Game) (s : SB.Perm) :
    Qual.hits g 8 s = (s.isLegendary || s.hasType SB.CT.artifact || s.subs.contains Sub.saga) := by
  rw [show (8 : Nat) = 8 * 1 from rfl, hits_x g 1 (by omega)]; simp [Qual.x]

/-- 700.12 outlaw: Assassin, Mercenary, Pirate, Rogue or Warlock -/
theorem outlaw (g : Game) (s : SB.Perm) :
    Qual.hits g 16 s = s.subs.any (fun t => Sub.outlaws.contains t) := by
  rw [show (16 : Nat) = 8 * 2 from rfl, hits_x g 2 (by omega)]; simp [Qual.x]

/-- 700.9 modified: a counter, equipped, or enchanted by an Aura its controller controls (read from the
other objects on the battlefield) -/
theorem modified (g : Game) (s : SB.Perm) : Qual.hits g 24 s = modifiedQ g s := by
  rw [show (24 : Nat) = 8 * 3 from rfl, hits_x g 3 (by omega)]; simp [Qual.x]

/-- 305.8 basic land: the basic supertype and the land type -/
theorem basic_land (g : Game) (s : SB.Perm) :
    Qual.hits g 32 s = (s.sup.testBit SB.Sup.basic && s.hasType SB.CT.land) := by
  rw [show (32 : Nat) = 8 * 4 from rfl, hits_x g 4 (by omega)]; simp [Qual.x]

/-- 305.6 "basic land type": one of Plains, Island, Swamp, Mountain, Forest -/
theorem basic_type (g : Game) (s : SB.Perm) :
    Qual.hits g 40 s = s.subs.any (fun t => Sub.basics.contains t) := by
  rw [show (40 : Nat) = 8 * 5 from rfl, hits_x g 5 (by omega)]; simp [Qual.x]

/-- 700.16 worthy: legendary, not a Villain, red and/or white (current colour, layer 5) -/
theorem worthy (g : Game) (s : SB.Perm) :
    Qual.hits g 48 s = (s.isLegendary && !s.subs.contains Sub.villain &&
      ((colNow g s).testBit SB.Col.red || (colNow g s).testBit SB.Col.white)) := by
  rw [show (48 : Nat) = 8 * 6 from rfl, hits_x g 6 (by omega)]; simp [Qual.x]

/-- 105.5 colour pairs: quality 8(7+i) is "exactly the i-th of the ten pairs", and each pair has exactly
two colours -/
theorem colour_pair (g : Game) (s : SB.Perm) (i : Nat) (hi : i < 10) :
    Qual.hits g (8 * (7 + i)) s = (colPairs[i]?).any (fun c => colNow g s == c) := by
  rw [hits_x g (7 + i) (by omega)]
  have : ¬ (7 + i = 1) ∧ ¬ (7 + i = 2) ∧ ¬ (7 + i = 3) ∧ ¬ (7 + i = 4) ∧ ¬ (7 + i = 5) ∧ ¬ (7 + i = 6) := by omega
  simp [Qual.x, this, show 7 + i < 17 by omega]

theorem pairs_two : colPairs.all (fun c => nCol c == 2) = true := by decide

end CR.CovW1b_K27
