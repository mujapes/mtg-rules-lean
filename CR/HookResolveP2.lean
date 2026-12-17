import CR.HookResolve
set_option linter.deprecated false
/-!
# R63 (GAPS 340): an object survives the 117.5 window unless an SBA kills it

General, any object, any abilities: the window `window (wsys abil)` (704 SBA rounds with 613
layer recomputation, then 603.3 triggers onto the stack) keeps a battlefield object's id, zone,
tapped status, loyalty and its Perm.ctrs counters (time, stun, ...) provided no SBA round makes it
die (704.5f/g/i/...: SB.dies on the round's board). 704.5q/704.5r (annihilate, cap) and 613
(types, P/T) touch other fields only. Game.joinAtk (508.4 rows) is unchanged unconditionally.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- the tracked record of an object: id, zone, tapped, loyalty, counters of Perm.ctrs -/
def keyOf (o : GO) : Nat × Zone × Bool × Nat × List Nat :=
  (o.p.id, o.zone, o.p.tapped, o.p.loyalty, o.p.ctrs)

theorem fixP_key (V : SB.G) (o : GO) : keyOf { o with p := SB.fixP V o.p } = keyOf o := by
  by_cases hu : SB.unatt V o.p <;> simp [keyOf, SB.fixP, SB.annihilate, hu]

/-- 704.3: an SBA round keeps a battlefield object that does not die (zone unchanged, so no new id) -/
theorem run_key (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = false) :
    ∀ (f : Nat) (os : List GO), o ∈ os → ∃ o' ∈ (Gm.run V f os).1, keyOf o' = keyOf o := by
  intro f os
  induction os generalizing f with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · have ha : Gm.act V o = some { o with p := SB.fixP V o.p } := by simp [Gm.act, hb, hd]
      simp only [Gm.run, ha]
      exact ⟨_, List.mem_cons_self .., fixP_key V o⟩
    · simp only [Gm.run]
      split
      · exact ih f h
      · split
        · obtain ⟨o', h1, h2⟩ := ih f h; exact ⟨o', List.mem_cons_of_mem _ h1, h2⟩
        · obtain ⟨o', h1, h2⟩ := ih (f+1) h; exact ⟨o', List.mem_cons_of_mem _ h1, h2⟩

theorem step_key (g : Game) (o : GO) (ho : o ∈ g.objs) (hb : onBf o = true)
    (hd : SB.dies (bfView g) o.p = false) : ∃ o' ∈ (Gm.step g).objs, keyOf o' = keyOf o := by
  unfold Gm.step; split
  · obtain ⟨arrived, mem, same⟩ := run_key _ o hb hd _ _ ho
    exact ⟨_, List.mem_map_of_mem mem, same⟩
  · exact ⟨o, ho, rfl⟩

/-- 613 (layers 4 and 7) keeps the tracked record -/
theorem lay_key (tf ty pt) (g : Game) (o : GO) (ho : o ∈ g.objs) :
    ∃ o' ∈ (lay tf ty pt g).objs, keyOf o' = keyOf o :=
  ⟨layo tf ty pt g o, List.mem_map_of_mem (List.mem_map_of_mem ho), by
    simp [keyOf, layo, upd, updT, SubtypeType.clean]⟩

/-- the layered board a window round reads -/
abbrev wb (s : WG) : Game := lay s.tyOf s.ty s.pt s.g

/-- one plain SBA round changes the game exactly as Game.step (also when idle) -/
theorem wstep_g (abil) (s : WG) : (wstep abil s).g = Gm.step s.g := by
  unfold wstep; by_cases h : Gm.applies s.g
  · rw [if_pos h]
  · rw [if_neg h]; unfold Gm.step; rw [if_neg h]

/-- THEOREM (117.5 + 704 + 613, any object, any abilities): the window keeps an object with the
record k (on the battlefield) as long as no SBA round kills it. I is any invariant of the rounds
the caller can supply (True if the object can never die); hsafe = "no SBA applies to it". -/
theorem window_key (abil) (n a : Nat) (s : WG) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield) (I : WG → Prop) (hI : I s) (hpres : ∀ t, I t → I (wstepL abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hk : ∃ o ∈ s.g.objs, keyOf o = k) :
    ∃ o ∈ (window (wsys abil) n a s).g.objs, keyOf o = k := by
  have hbf : ∀ o : GO, keyOf o = k → onBf o = true := by
    intro o h; subst h; simp [onBf, keyOf] at hz ⊢; exact hz
  have h1 : I (sbaFix (wsys abil).toSBASys s) ∧ ∃ o ∈ (sbaFix (wsys abil).toSBASys s).g.objs, keyOf o = k := by
    refine sbaFix_pres _ (fun t => I t ∧ ∃ o ∈ t.g.objs, keyOf o = k) ?_ s ⟨hI, hk⟩
    rintro t ⟨ht, o, ho, hok⟩
    refine ⟨hpres t ht, ?_⟩
    show ∃ o ∈ (wstepL abil t).g.objs, keyOf o = k
    obtain ⟨o1, h1, e1⟩ := lay_key t.tyOf t.ty t.pt t.g o ho
    unfold wstepL; split
    · rw [wstep_g]
      obtain ⟨o2, h2, e2⟩ := step_key (wb t) o1 h1 (hbf o1 (e1.trans hok))
        (hsafe t ht o1 h1 (e1.trans hok))
      exact ⟨o2, h2, e2.trans (e1.trans hok)⟩
    · exact ⟨o, ho, hok⟩
  obtain ⟨o, ho, hok⟩ := h1.2
  obtain ⟨o1, h1', e1⟩ := lay_key _ _ _ _ o ho
  exact ⟨o1, h1', e1.trans hok⟩

/-- THEOREM (508.4): the window never touches the joinAtk rows -/
theorem window_joinAtk (abil) (n a : Nat) (s : WG) :
    (window (wsys abil) n a s).g.joinAtk = s.g.joinAtk := by
  have h1 : (sbaFix (wsys abil).toSBASys s).g.joinAtk = s.g.joinAtk := by
    refine sbaFix_pres _ (fun t => t.g.joinAtk = s.g.joinAtk) ?_ s rfl
    intro t ht
    show (wstepL abil t).g.joinAtk = s.g.joinAtk
    unfold wstepL; split
    · rw [wstep_g]; show (Gm.step (wb t)).joinAtk = _; unfold Gm.step; split <;> exact ht
    · exact ht
  exact h1

/-- THEOREM (702.190b + 608.3 + 117.5 + 117.4): after the pass completing the round on a sneak-paid
permanent spell on top (defender recorded as (k, n)), the new permanent (id = fresh of the
post-effect game g) is on the battlefield tapped and its 508.4 row (fresh, k, n) is in joinAtk,
unless a state-based action killed it in the window (hsafe, over any invariant I of the rounds) -/
theorem gpass_sneak (t : CR.Table) (abil tbl dest) (p : PS) (x rest) (o : GO) (k n : Nat)
    (hn : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : p.s.g.ext entersPreparedTag = [])
    (h11 : ((sxoRun (effCC tbl x { p.s with stack := rest })).g.ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (sxoRun (effCC tbl x { p.s with stack := rest })).g, r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (sxoRun (effCC tbl x { p.s with stack := rest })).g.objs.find?
      (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (hp : KwSneak.sneakPaid (sxoRun (effCC tbl x { p.s with stack := rest })).g o.p.id o.p.name = true)
    (ht : KwSneak.sneakTgt (sxoRun (effCC tbl x { p.s with stack := rest })).g o.p.id = some (k, n))
    (I : WG → Prop) (hI : I (logResolution x (leaveStack (sxoRun (effCC tbl x { p.s with stack := rest })) x.1 .battlefield)))
    (hpres : ∀ t, I t → I (wstepL abil t))
    (hsafe : ∀ t, I t → ∀ y ∈ (wb t).objs, y.p.id = (sxoRun (effCC tbl x { p.s with stack := rest })).g.fresh →
      y.zone = .battlefield → SB.dies (bfView (wb t)) y.p = false) :
    (∃ y ∈ (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.objs, y.zone = .battlefield ∧
      y.p.id = (sxoRun (effCC tbl x { p.s with stack := rest })).g.fresh ∧ y.p.tapped = true) ∧
    ((sxoRun (effCC tbl x { p.s with stack := rest })).g.fresh, k, n) ∈
      (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.joinAtk := by
  have hg := leave_perm_g _ x.1 h11 hr
  obtain ⟨⟨y, hy, hz, hid, htp⟩, hj⟩ := KwEntHook.sneak_loop _ x.1 o hf hp k n ht
  rw [gpass_perm t abil tbl dest p x rest hn hs hx hd hprep h11]
  refine ⟨?_, ?_⟩
  · obtain ⟨y', hy', e⟩ := window_key abil t.n p.active _ (keyOf y) (by simp [keyOf, hz]) I hI hpres
      (fun t' ht' o' ho' e' => hsafe t' ht' o' ho' (by rw [← hid]; exact congrArg Prod.fst e')
        (by have := congrArg (fun q => q.2.1) e'; simp only [keyOf] at this; rw [this, hz]))
      ⟨y, by simpa only [logResolution, hg] using hy, rfl⟩
    simp only [keyOf, Prod.mk.injEq] at e
    exact ⟨y', hy', by rw [e.2.1, hz], by rw [e.1, hid], by rw [e.2.2.1, htp]⟩
  · rw [window_joinAtk]; simpa only [logResolution, hg] using hj

end CR.HookResolve
