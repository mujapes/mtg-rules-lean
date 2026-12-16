import CR.GameValidAll
set_option linter.deprecated false
/-!
# Proof library: one accepted input keeps any step relation (R7, kernel/notes/proof-patterns.md)

`fcstep_rel`: every reflexive, transitive relation on window states that each building block of
`fcstep` keeps (moves, trigger collection, events, announcements, settling, the turn advance,
land drops, activation records, and the three board-only edits: discard, concession, ordering)
is kept by a whole input. Replaces the per-relation `unfold fcstep; by_cases; split` trees
(fcstep_ar/er/dr/fr/pt/or...): a relation file gives its building-block lemmas, nothing else.
General: quantified over the relation and every argument of `fcstep`.
-/
namespace CR.Lib
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem fcstep_rel (Rel : WG → WG → Prop) (refl : ∀ a, Rel a a)
    (trans : ∀ {a b c : WG}, Rel b c → Rel a b → Rel a c)
    (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn)
    (hm : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), Rel cc.c.ps.s (m.apply R' ctr cpy dest tg' legal X cc).c.ps.s)
    (ht : ∀ abil fx once pre (cc : CC), Rel cc.c.ps.s (trigC abil fx once pre cc).c.ps.s)
    (hw : ∀ (cc : CC) es, Rel cc.c.ps.s (withEvs cc es).c.ps.s)
    (ha : ∀ gr tg' (cc : CC), Rel cc.c.ps.s (annW tg' legal (tchPrune gr cc)).c.ps.s)
    (hs : ∀ c : CS, Rel c.ps.s (settleC R c).ps.s)
    (hx : ∀ X' (fs : FS), Rel fs.ps.s (advStepX R X' a fs).ps.s)
    (hl : ∀ (c : CS) pl i, Rel c.ps.s (landC R c pl i).ps.s)
    (hp : ∀ mv tg, (actBlocked R s mv || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) mv) = false →
      Rel s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s)
    (hd : ∀ ids, Rel s.cc.c.ps.s (cleanupMadnessWaits R s.cc.c.ps.s.g
      { s.cc with c := setGame (discTeamG R s.pos.active ids s.cc.c.ps.s.g).1 s.cc.c }).c.ps.s)
    (hc : ∀ pl, Rel s.cc.c.ps.s (setGame (concedeG s.cc.c.ps.s.g pl) s.cc.c).ps.s)
    (ho : ∀ pl rk tc ch, Rel s.cc.c.ps.s (setTch (setGame (setOrd s.cc.c.ps.s.g pl rk ch) s.cc.c) pl tc).ps.s)
    (hu : ∀ i, Rel s.cc.c.ps.s (setGame (upBoard R s.cc.c.ps.s.g i) s.cc.c).ps.s)
    (hf : ∀ R' fd alt nm sp ad gx pl n, Rel s.cc.c.ps.s (setGame (phyG pl n (xcMark R' nm (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx))) s.cc.c).ps.s)   -- R44: with the Phyrexian life payment
    (hsa : ∀ kd i owner a pl k, Rel s.cc.c.ps.s (setGame (saK kd owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i owner a)) (saPaid s.cc.c pl k)).ps.s)   -- W2c: with the kind's bookkeeping (saK)
    (hgs : ∀ k pl, Rel s.cc.c.ps.s (specialActionBase (R.sa k) s.pos s.cc.c pl).ps.s)
    (hbring : ∀ (w : WG) player id, Rel w
      { w with g := bringOut w.g player (fun card => card.p.id == id) .hand })
    (hdiscard : ∀ (w : WG) player id, Rel w { w with g := specialDiscardG w.g player id })
    (hDelayed : ∀ (c : CS) ds, Rel c.ps.s (addSpecialActionDelays c ds).ps.s)
    (hpay : ∀ (w : WG) pl effect, PayE pl effect → Rel w { w with g := tokGone (effect.run w.g) })
    (h93 : ∀ (w : WG) (e : Nat → List (List Int)), (∀ k, k ≠ 93 → k ≠ ReplGame.rTag → e k = w.g.ext k) → Rel w { w with g := { w.g with ext := e } }) :
    Rel s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
by
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC),
      Rel cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc => fcAct_rel Rel trans R' ctr cpy dest tg' legal X _ m cc (hm R' tg') (ht _ _ _) hw (ha R'.trinst tg') h93
  unfold fcstep; dsimp only
  by_cases hd' : s.cc.c.ps.stepDone = true
  · rw [if_pos hd']
    by_cases hh : holdC R s = true
    · rw [if_pos hh]
      cases i <;> try exact refl _
      dsimp only [discStep]
      split
      · exact hd _
      · exact trans (hm _ _ _ _) (hd _)
    · rw [if_neg hh]; exact trans (hs _) (hx (skipX R s X) (fsOf s))
  · rw [if_neg hd']
    cases i with
    | m mv tg =>
      dsimp only; split
      · exact refl _
      · rename_i hb
        have ha' : (actBlocked R s mv ||
            actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv ||
            actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) mv ||
            moveCostProhibited R s.cc.c.ps.s.g mv) = false := by
          have normalized : ((actBlocked R s mv || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g mv ||
              actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) mv ||
              moveCostProhibited R s.cc.c.ps.s.g mv) || actOpponentChoiceBad s (actTg (tgtC s tgt) tg) mv) = false := by
            simpa using hb
          exact (Bool.or_eq_false_iff.mp normalized).1
        exact trans (hg _ _ _ _) (hp mv tg (Bool.or_eq_false_iff.mp ha').1)
    | land j =>
      dsimp only
      split
      · exact trans (hm _ _ _ _) (trans (ht _ _ _ _ _) (hl _ _ _))
      · exact refl _
    | discard _ => exact refl _
    | concede pl => exact trans (hm _ _ _ _) (hc _)
    | order pl rk tc ch => exact trans (hm _ _ _ _) (ho _ _ _ _)
    | castC j md x tg alt adds dv fd =>
      dsimp only; split
      · exact refl _
      · split
        · split
          · split
            · exact refl _
            · rename_i result success
              exact trans (fcCastAct_rel Rel trans _ ctr cpy dest _ legal X s.pos.active
                _ _ _ _ _ result success (hm _ _) (ht _ _ _) hw (ha _ _) h93 (fun w _ h => hpay w _ _ h))
                (hf _ _ _ _ _ _ _ _ _)
          · exact refl _
        · exact refl _
    | protect => exact hg _ _ _ _
    | up pl j =>
      dsimp only; split
      · apply trans (hm _ _ _ _)
        exact trans (ht _ _ _ _ _) (hu j)
      · exact refl _
    | exileSA pl j k =>
      dsimp only; split
      · split
        · exact trans (hm _ _ _ _) (hsa _ _ _ _ _ _)
        · exact refl _
      · exact refl _
    | sa pl k =>
      dsimp only
      split
      · unfold fcRound
        apply trans (hm _ _ _ _)
        apply trans (ht _ _ _ _ _)
        have base := hgs k pl
        unfold specialActionApply
        apply trans (hDelayed _ _)
        unfold specialActionMove
        dsimp only
        split
        · exact trans (hbring _ _ _) base
        · split
          · exact base
          · exact trans (hdiscard _ _ _) base
      · exact refl _
    | _ => dsimp only; split; exact hg _ _ _ _; exact refl _

end CR.Lib
