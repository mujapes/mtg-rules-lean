import CR.UNowTie
import CR.LoseAbility
import CR.KwInstances
import CR.GameValidStackP7
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R109: "Multiple instances of [keyword] on the same object are redundant" on the loop's layer 6

`gainKwE t ts b d` is the effect-language instruction "t gains keyword b" (a Game.kweffs entry, like
KwEarthbend.hasteE, LoseAbility.loseKwE). THE GENERAL THEOREM (`gain_redundant`): when t already has
keyword b NOW (Gm.kw6, the value blocking/damage/attack read) and the new grant is the latest layer-6
effect on t (613.7: a new effect has a later timestamp), the run of the grant leaves t's layer-6
keyword value unchanged, so every keyword the loop reads (kwOn) is unchanged. Stable merge sort
lemma `order_snoc`: a strictly latest effect appended to the list sorts last, the rest unchanged.
-/
namespace CR.KwR109a
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem split_det {α} (p : α → Bool) : ∀ (l1 l2 : List α), (∀ b ∈ l1, p b = true) → (∀ z ∈ l2, p z = false) →
    (l1 ++ l2).takeWhile p = l1 ∧ (l1 ++ l2).dropWhile p = l2
  | [], [], _, _ => by simp
  | [], z :: l2, _, h2 => by simp [List.takeWhile, List.dropWhile, h2 z (by simp)]
  | b :: l1, l2, h1, h2 => by
    have ih := split_det p l1 l2 (fun x hx => h1 x (by simp [hx])) h2
    simp [List.takeWhile, List.dropWhile, h1 b (by simp), ih.1, ih.2]

theorem tw_snoc {α} (p : α → Bool) (y : α) (hy : p y = false) : ∀ (X : List α),
    (X ++ [y]).takeWhile p = X.takeWhile p ∧ (X ++ [y]).dropWhile p = X.dropWhile p ++ [y]
  | [] => by simp [List.takeWhile, List.dropWhile, hy]
  | x :: X => by
    have ih := tw_snoc p y hy X
    by_cases hx : p x = true
    · simp [List.takeWhile, List.dropWhile, hx, ih.1, ih.2]
    · simp at hx; simp [List.takeWhile, List.dropWhile, hx]

theorem tot {χ} (a b : CEff χ) : (before a b || before b a) = true := by
  rcases before_total a b with h | h <;> simp [h]

/-- a strictly latest effect appended sorts last; the others keep their sorted order -/
theorem order_snoc {χ} (G : CEff χ) : ∀ (l : List (CEff χ)), (∀ x ∈ l, before x G = true) →
    order (l ++ [G]) = order l ++ [G]
  | [], _ => by simp [order]
  | a :: t, h => by
    have ih := order_snoc G t (fun x hx => h x (by simp [hx]))
    obtain ⟨l1, l2, e1, e2, k1⟩ := List.mergeSort_cons (le := before) before_trans tot a (t ++ [G])
    obtain ⟨m1, m2, f1, f2, k2⟩ := List.mergeSort_cons (le := before) before_trans tot a t
    have s1 := order_sorted (a :: (t ++ [G])); unfold order at s1; rw [e1] at s1
    have s2 := order_sorted (a :: t); unfold order at s2; rw [f1] at s2
    have p1 : ∀ z ∈ l2, before a z = true := fun z hz =>
      (List.pairwise_cons.mp (List.pairwise_append.mp s1).2.1).1 z hz
    have p2 : ∀ z ∈ m2, before a z = true := fun z hz =>
      (List.pairwise_cons.mp (List.pairwise_append.mp s2).2.1).1 z hz
    let p := fun b => !before a b
    have d1 := split_det p l1 l2 (fun b hb => by simpa [p] using k1 b hb) (fun z hz => by simp [p, p1 z hz])
    have d2 := split_det p m1 m2 (fun b hb => by simpa [p] using k2 b hb) (fun z hz => by simp [p, p2 z hz])
    have hS : l1 ++ l2 = (m1 ++ m2) ++ [G] := by
      unfold order at ih; rw [← e2, ← f2]; exact ih
    have hG := tw_snoc p G (by simp [p, h a (by simp)]) (m1 ++ m2)
    rw [← hS, d1.1, d1.2, d2.1, d2.2] at hG
    show List.mergeSort (a :: (t ++ [G])) before = List.mergeSort (a :: t) before ++ [G]
    rw [e1, f1, hG.1, hG.2]; simp

/-- "t gains keyword b" (layer 6, timestamp ts, duration d) -/
def gainKE (t ts b : Nat) (d : DDur) (tag : Nat) : KE := ⟨t, ⟨.ability, ts, 0, 0, fun x => x ||| 2 ^ b⟩, d, tag, fun l => l⟩

def gainKwE (t ts b : Nat) (d : DDur) : EffI :=
  .book (fun g => { g with kweffs := g.kweffs ++ [gainKE t ts b d g.cleanups] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- THE GENERAL THEOREM (redundant instances, every flag keyword): o already having keyword b now,
another grant of b that is the latest layer-6 effect on o leaves o's layer-6 keyword value unchanged -/
theorem gain_redundant (g : Game) (o : GO) (ts b : Nat) (d : DDur)
    (hb : (kw6 g o).testBit b = true)
    (hal : KE.alive { g with kweffs := g.kweffs ++ [gainKE o.p.id ts b d g.cleanups] } (gainKE o.p.id ts b d g.cleanups) = true)
    (hlast : ∀ e ∈ desEff o ++ kwEffsOf g o, before e (gainKE o.p.id ts b d g.cleanups).e = true) (hs : lsAll g 6 .ability = [])
    (clear : keywordBanMask g o.p.id = 0) :
    kw6 ((gainKwE o.p.id ts b d).run g) o = kw6 g o := by
  simp only [gainKwE, EffI.run]
  have hk : kwEffsOf { g with kweffs := g.kweffs ++ [gainKE o.p.id ts b d g.cleanups] } o =
      kwEffsOf g o ++ [(gainKE o.p.id ts b d g.cleanups).e] := by
    simp only [kwEffsOf, counterKeywordEffects, recordedCounterStamp, stickerKeywordEffects, List.filter_append, List.map_append, List.append_assoc]
    simp only [KE.alive, liveObjs] at hal ⊢
    simp only [gainKE] at hal ⊢; simp [List.filter, hal, kwN]
  rw [kw6_old _ o (by exact hs), kw6_old g o hs, hk, ← List.append_assoc]
  have clearAfter : keywordBanMask { g with kweffs := g.kweffs ++ [gainKE o.p.id ts b d g.cleanups] } o.p.id = 0 := clear
  simp only [clear, clearAfter, lsBits, reduceCtorEq, if_false, Nat.and_zero, Nat.xor_zero]
  rw [l1_kweffs]
  unfold chars; rw [order_snoc _ _ hlast, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, gainKE]
  have rawBit : (chars (l1 g o.p).kw (desEff o ++ kwEffsOf g o)).testBit b = true := by
    simpa [kw6_old g o hs, lsBits, clear] using hb
  exact KwInstances.grant_redundant _ b rawBit

/-- the same, as the loop reads keywords (kwOn: blocking restrictions, damage, attack, SBA): every
keyword answer for o is unchanged by the redundant grant -/
theorem gain_redundant_kwOn (g : Game) (o : GO) (ts b : Nat) (d : DDur)
    (hb : kwOn g o b = true)
    (hal : KE.alive { g with kweffs := g.kweffs ++ [gainKE o.p.id ts b d g.cleanups] } (gainKE o.p.id ts b d g.cleanups) = true)
    (hlast : ∀ e ∈ desEff o ++ kwEffsOf g o, before e (gainKE o.p.id ts b d g.cleanups).e = true) (hs : lsAll g 6 .ability = []) (clear : keywordBanMask g o.p.id = 0) (f : Nat) :
    kwOn ((gainKwE o.p.id ts b d).run g) o f = kwOn g o f := by
  unfold kwOn; rw [gain_redundant g o ts b d hb hal hlast hs clear]

/-- "t gains parameterised keyword instance v" (layer 6, kwP6 part; flag part untouched) -/
def gainPKE (t ts : Nat) (v : Nat × Nat) (d : DDur) (tag : Nat) : KE := ⟨t, ⟨.ability, ts, 0, 0, id⟩, d, tag, fun l => l ++ [v]⟩

def gainPE (t ts : Nat) (v : Nat × Nat) (d : DDur) : EffI :=
  .book (fun g => { g with kweffs := g.kweffs ++ [gainPKE t ts v d g.cleanups] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- the new instance is appended to o's parameterised keywords now (latest layer-6 effect) -/
theorem gainP_kwP6 (g : Game) (o : GO) (ts : Nat) (v : Nat × Nat) (d : DDur)
    (hal : KE.alive { g with kweffs := g.kweffs ++ [gainPKE o.p.id ts v d g.cleanups] } (gainPKE o.p.id ts v d g.cleanups) = true)
    (hlast : ∀ e ∈ kwPEffsOf g o, before e (gainPKE o.p.id ts v d g.cleanups).pEff = true) (hP : lsAllP g = []) :
    kwP6 ((gainPE o.p.id ts v d).run g) o = kwP6 g o ++
      ([v].filter fun k => !(keywordBanMask g o.p.id).testBit k.1) := by
  simp only [gainPE, EffI.run]
  have hk : kwPEffsOf { g with kweffs := g.kweffs ++ [gainPKE o.p.id ts v d g.cleanups] } o =
      kwPEffsOf g o ++ [(gainPKE o.p.id ts v d g.cleanups).pEff] := by
    simp only [kwPEffsOf, List.filter_append, List.map_append]
    simp only [KE.alive, liveObjs] at hal ⊢
    simp only [gainPKE] at hal ⊢; simp [List.filter, hal]
  rw [UNowTie.kwP6_text ({ g with kweffs := g.kweffs ++ [gainPKE o.p.id ts v d g.cleanups] }) o hP, UNowTie.kwP6_text g o hP]; rw [hk]
  have hb := UNowTie.st5_kweffs g (g.kweffs ++ [gainPKE o.p.id ts v d g.cleanups]) o
  rw [hb]; unfold chars; rw [order_snoc _ _ hlast, List.foldl_append]
  have sameMask : keywordBanMask { g with kweffs := g.kweffs ++ [gainPKE o.p.id ts v d g.cleanups] } o.p.id =
      keywordBanMask g o.p.id := rfl
  rw [sameMask]
  simp [KE.pEff, gainPKE, List.filter_append]

/-- THEOREM (702.18b, permanents): another shroud instance on an object that has shroud now leaves
"has shroud" (the targeting gate's reading, GameValidStackP1.hasShroud) unchanged -/
theorem shroud_redundant (g : Game) (o : GO) (ts q : Nat) (d : DDur)
    (hs : CR.GameValidStack.hasShroud g o = true)
    (hal : KE.alive { g with kweffs := g.kweffs ++ [gainPKE o.p.id ts (SB.Flag.shroud, q) d g.cleanups] } (gainPKE o.p.id ts (SB.Flag.shroud, q) d g.cleanups) = true)
    (hlast : ∀ e ∈ kwPEffsOf g o, before e (gainPKE o.p.id ts (SB.Flag.shroud, q) d g.cleanups).pEff = true) (hP : lsAllP g = []) :
    CR.GameValidStack.hasShroud ((gainPE o.p.id ts (SB.Flag.shroud, q) d).run g) o = CR.GameValidStack.hasShroud g o := by
  unfold CR.GameValidStack.hasShroud at hs ⊢
  rw [gainP_kwP6 g o ts _ d hal hlast hP, List.any_append, hs]; simp
end CR.KwR109a
