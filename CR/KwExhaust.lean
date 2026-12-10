import CR.GameActivate
/-!
# 702.177 exhaust on the loop (R30, GAPS 337 (2))

R30 hub: `Gm.Ab.once` marks an "activate only once" ability (702.177a: "Exhaust — [Cost]: [Effect]"
means "[Cost]: [Effect]. Activate only once."). `Gm.activate` refuses it when the game-long ledger
`Game.exh` already holds (source id, ability index) (`exhDone`), and a successful activation writes
(player, source, index, turn tag) into the ledger (`exhMark`). A permanent that changes zones is a
new object with a new id (400.7), so its exhaust ability can be activated again: the ledger is per id.
* exh_refused: a second activation of the same exhaust ability of the same object does nothing
* exh_mark_done / exh_mark_other: the mark records exactly that ability
* exh_plain: abilities without exhaust write nothing
* exhThisTurn / exh_turn_mark (702.177b): "you haven't activated an exhaust ability this turn",
  read from the ledger's turn tags (Game.cleanups, 514.2)
-/
namespace CR.KwExhaust
open CR CR.Gm

/-- THEOREM (702.177a): an exhaust ability already activated (for this object) can't be activated again -/
theorem exh_refused (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (ha : (abil o)[k]? = some a) (hon : a.once = true)
    (hd : exhDone c.ps.s.g src k = true) : activate abil m c pl src k cs = c := by
  unfold activate actBf
  split; · rfl
  rw [hf]; simp only
  split; · rfl
  rw [ha]; simp only
  split; · rfl
  rw [if_pos (by simp [hon, hd])]

theorem exh_mark_done (g : Game) (pl src k : Nat) : exhDone (exhMark g pl src k true) src k = true := by
  simp [exhDone, exhMark]

theorem exh_mark_other (g : Game) (pl src k src' k' : Nat) (h : ¬(src' = src ∧ k' = k)) :
    exhDone (exhMark g pl src k true) src' k' = exhDone g src' k' := by
  simp only [exhDone, exhMark, List.any_cons]
  have : (src == src' && k == k') = false := by
    cases h1 : (src == src') <;> cases h2 : (k == k') <;> simp_all
  rw [this, Bool.false_or]

theorem exh_plain (g : Game) (pl src k : Nat) : exhMark g pl src k false = g := rfl

/-- 702.177b: pl has activated an exhaust ability this turn -/
def exhThisTurn (g : Game) (pl : Nat) : Bool := g.exh.any (fun e => e.1 == pl && e.2.2.2 == g.cleanups)

/-- THEOREM (702.177b): after pl activates an exhaust ability, pl has activated one this turn -/
theorem exh_turn_mark (g : Game) (pl src k : Nat) : exhThisTurn (exhMark g pl src k true) pl = true := by
  simp [exhThisTurn, exhMark]

end CR.KwExhaust
