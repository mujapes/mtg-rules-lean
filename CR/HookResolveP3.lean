import CR.HookResolveP2
set_option linter.deprecated false
/-!
# R64 (GAPS 340): compleated / impending entries survive the completing pass

General (any abilities, any table): after the pass completing the round on a permanent spell on
top, the new permanent carries the record the 614.1c entry hook gave it (newP: id fresh, tapped,
loyalty, Perm.ctrs) unless an SBA killed it in the window. Corollaries: 702.150a compleated
(loyalty reduced by 2 per Phyrexian symbol paid with life) and 702.176a impending (N time counters).
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- the post-effect game of resolving x (top of stack) -/
def postG (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x : Nat × Nat) (p : PS) (rest : List (Nat × Nat)) : Game :=
  (sxoRun (effCC tbl x { p.s with stack := rest })).g

/-- the hook-free entry record (614.1c base) -/
def baseP (g : Game) (o : GO) : SB.Perm :=
  entO g o .battlefield ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o .battlefield, ts := g.fresh }).reborn

/-- the record the entry hook gives -/
def newKey (g : Game) (o : GO) : Nat × Zone × Bool × Nat × List Nat :=
  ((entCopyZ g o .battlefield (KwEntHook.newP g o)).id, .battlefield, (entCopyZ g o .battlefield (KwEntHook.newP g o)).tapped, (entCopyZ g o .battlefield (KwEntHook.newP g o)).loyalty,
    (entCopyZ g o .battlefield (KwEntHook.newP g o)).ctrs)

/-- THEOREM (608.3 + 614.1c + 117.5): the completing pass puts the new permanent on the
battlefield with exactly the entry hook's record, unless an SBA killed it (hsafe over I) -/
theorem gpass_newP (t : CR.Table) (abil tbl dest) (p : PS) (x rest) (o : GO)
    (hn : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : p.s.g.ext entersPreparedTag = [])
    (h11 : ((postG tbl x p rest).ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (postG tbl x p rest), r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (postG tbl x p rest).objs.find? (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (I : WG → Prop) (hI : I (logResolution x (leaveStack (sxoRun (effCC tbl x { p.s with stack := rest })) x.1 .battlefield)))
    (hpres : ∀ t, I t → I (wstepL abil t))
    (hsafe : ∀ t, I t → ∀ y ∈ (wb t).objs, keyOf y = newKey (postG tbl x p rest) o →
      SB.dies (bfView (wb t)) y.p = false) :
    ∃ y ∈ (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.objs, keyOf y = newKey (postG tbl x p rest) o := by
  have hg := leave_perm_g _ x.1 h11 hr
  obtain ⟨y, hy, hz, hyp⟩ := KwEntHook.resolve_obj _ x.1 o hf
  rw [gpass_perm t abil tbl dest p x rest hn hs hx hd hprep h11]
  exact window_key abil t.n p.active _ _ rfl I hI hpres hsafe
    ⟨y, by simpa only [logResolution, hg, postG] using hy, by simp [keyOf, newKey, hz, hyp]⟩

/-- THEOREM 702.150a through the pass: the compleated permanent's loyalty is the hook-free entry
loyalty minus 2 per symbol paid with life, unless an SBA killed it -/
theorem gpass_comp (t : CR.Table) (abil tbl dest) (p : PS) (x rest) (o : GO) (e : Nat × Nat)
    (hn : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : p.s.g.ext entersPreparedTag = [])
    (h11 : ((postG tbl x p rest).ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (postG tbl x p rest), r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (postG tbl x p rest).objs.find? (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (he : (postG tbl x p rest).phyl.find? (·.1 == o.p.id) = some e) (hcp : (postG tbl x p rest).entCp o = 0)
    (I : WG → Prop) (hI : I (logResolution x (leaveStack (sxoRun (effCC tbl x { p.s with stack := rest })) x.1 .battlefield)))
    (hpres : ∀ t, I t → I (wstepL abil t))
    (hsafe : ∀ t, I t → ∀ y ∈ (wb t).objs, keyOf y = newKey (postG tbl x p rest) o →
      SB.dies (bfView (wb t)) y.p = false) :
    ∃ y ∈ (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.objs, y.zone = .battlefield ∧
      y.p.loyalty = (baseP (postG tbl x p rest) o).loyalty - 2 * e.2 := by
  obtain ⟨y, hy, hk⟩ := gpass_newP t abil tbl dest p x rest o hn hs hx hd hprep h11 hr hf I hI hpres hsafe
  simp only [keyOf, newKey, Prod.mk.injEq] at hk
  exact ⟨y, hy, hk.2.1, by rw [hk.2.2.2.1, entCopyZ_none _ _ _ _ hcp, KwEntHook.comp_loop _ o e he]; rfl⟩

/-- THEOREM 702.176a through the pass: the impending permanent's counters are the hook-free
entry counters plus N time counters (kind 4), unless an SBA killed it -/
theorem gpass_imp (t : CR.Table) (abil tbl dest) (p : PS) (x rest) (o : GO)
    (hn : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : p.s.g.ext entersPreparedTag = [])
    (h11 : ((postG tbl x p rest).ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (postG tbl x p rest), r.applies (.move x.1 .stack .battlefield {}) = false)
    (up : faceDownEntry (postG tbl x p rest) o = false)
    (hf : (postG tbl x p rest).objs.find? (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (I : WG → Prop) (hI : I (logResolution x (leaveStack (sxoRun (effCC tbl x { p.s with stack := rest })) x.1 .battlefield)))
    (hpres : ∀ t, I t → I (wstepL abil t))
    (hsafe : ∀ t, I t → ∀ y ∈ (wb t).objs, keyOf y = newKey (postG tbl x p rest) o →
      SB.dies (bfView (wb t)) y.p = false) :
    ∃ y ∈ (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.objs, y.zone = .battlefield ∧
      ∃ more, y.p.ctrs = (baseP (postG tbl x p rest) o).ctrs
        ++ List.replicate (impN (postG tbl x p rest) o.p.id o.p.name) 4 ++ more := by
  obtain ⟨y, hy, hk⟩ := gpass_newP t abil tbl dest p x rest o hn hs hx hd hprep h11 hr hf I hI hpres hsafe
  simp only [keyOf, newKey, Prod.mk.injEq] at hk
  exact ⟨y, hy, hk.2.1, by rw [hk.2.2.2.2, entCopyZ_ctrs]; exact KwEntHook.imp_loop _ o up⟩

end CR.HookResolve
