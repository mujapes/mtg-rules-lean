import CR.CopyCopiable
import CR.CovW1_K11
/-!
# 707.2 on the loop's game state

A copy effect run by the loop (`CovW1_K11.copyE`, an `EffI` step) writes into the copy the source's
COPIABLE values `l1k g s`; those values do not change when the loop writes its layer-4 types and
layer-7 P/T into the records (`lay`, `setPT`): other effects' results are never copied (707.2).
-/
namespace CR.CopyLoop
open CR CR.Gm CR.CovW1_K11

/-- 707.2: the copy made by the loop wears the source's copiable values, and those values are the same
whether or not the loop has written the source's layer-4 / layer-7 results into its record -/
theorem copy_copiable (base : Nat → Int × Int) (typeOf ty) (pt : Game → GO → Nat × Int) (q) (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm)
    (g : Game) (o s : GO) (ho : o ∈ g.objs) (hi : o.p.id = t) (hb : onBf o = true) (hs : objById g src = some s) :
    (∃ x ∈ ((copyE t src exc).run g).objs, x.p = wear (exc (cvKey s (l1k g s)) o.p) o.p) ∧
    l1k (lay typeOf ty pt g) (layo typeOf ty pt g s) = l1k g s ∧
    ptB base (Gm.setPT q g) = ptB base g := by
  obtain ⟨x, hx, h1, -, -⟩ := copy_values t src exc g o s ho hi hb hs
  exact ⟨⟨x, hx, h1⟩, l1k_lay typeOf ty pt g s, LayerStore.ptB_setPT base q g⟩


/-- 707.2: a copy's keyword word: every copiable bit from the copiable values, the status bits (summoning
sickness 302.6, crewed "creature until end of turn" 702.122a) from the copy's own record, never from the source -/
theorem wear_kw (f p : SB.Perm) (k : Nat) :
    (wear f p).kw.testBit k = if statM.testBit k then p.kw.testBit k else f.kw.testBit k := kwWear_testBit _ _ _

/-- 707.2 (crew is not copied): the copy made by the loop is crewed exactly when it was itself -/
theorem copy_not_crewed (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm)
    (g : Game) (o s : GO) (ho : o ∈ g.objs) (hi : o.p.id = t) (hb : onBf o = true) (hs : objById g src = some s) :
    ∃ x ∈ ((copyE t src exc).run g).objs, x.p.kw.testBit SB.Flag.eotCre = o.p.kw.testBit SB.Flag.eotCre ∧
      x.p.kw.testBit SB.Flag.sick = o.p.kw.testBit SB.Flag.sick := by
  obtain ⟨x, hx, h1, -, -⟩ := copy_values t src exc g o s ho hi hb hs
  refine ⟨x, hx, ?_, ?_⟩
  · rw [h1, wear_kw, if_pos (by decide : statM.testBit SB.Flag.eotCre = true)]
  · rw [h1, wear_kw, if_pos (by decide : statM.testBit SB.Flag.sick = true)]
end CR.CopyLoop
