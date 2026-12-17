import CR.HookResolveP7
import CR.HookKeepP8
set_option linter.deprecated false
/-!
# R67 (GAPS 340): sneak, compleated, impending on lstep

The loop's pass move (CMove.t (.base .pass)) on an untargeted spell on top is, on objs and joinAtk,
gpassPrepared with effF and the table tblT (608.2b masking / 603.7c refs of the card table): apply_pass_eq
(wardPay does nothing with a spell on top, 702.21a). So gpass_sneak / gpass_newP feed
lstep_pass_key's record hk. Final theorems: lstep_sneak (on the battlefield tapped in the next loop
state; the 508.4 row (F,k,n) is in the pass move's joinAtk and, given joinOK and the row not yet
absorbed, F is in the move's CC.atk: the absorb runs inside that same lstep), lstep_newP with
lstep_comp_loy (loyalty = base - 2 per life-paid symbol, 702.150a) and lstep_imp_ctrs (N time
counters, 702.176a).
Remaining hypotheses, plain words: the game is not over; no protector choice waits; no 608.2g
free-cast window waits (so the dropFC branch is not on this path: lstep takes it only while waitF);
the input is the pass (or the player is out, 800.4a); the pass completes the round and is not
blocked (602.5b); the spell is untargeted, goes to the battlefield and is not exiled by ext 11; no
SBA ever kills the new permanent (hsafe); the day/night check does not transform it; no player has
lost this step; every 603.3d announce round keeps its record (card data, unchecked what announce
rounds do); the entry hooks (entH/entJ, sneak paid, sneak target row) are read on the post-effect
game (HKAll keeps them along an lrun from instFC: run_resolve_of / run_snk_read_of).
NOT covered: CC.atk / joinAtk after the window, dnFC, purgeFC and annFC parts of the same lstep.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- the table effT resolves an untargeted spell with (608.2b masking, 603.7c refs: card data) -/
def tblT (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (tgt : (Nat × Nat) → List Tgt)
    (legal : Game → Tgt → Bool) (x : Nat × Nat) (s : WG) : (Nat × Nat) → EffI × Option Nat × Option Nat :=
  maskTbl (refTbl s.g tbl) (tgtE s tgt) (legalG legal s.g x.1)

/-- an untargeted spell on top: effT's resolution is effF's with the masked table -/
theorem gpass_effT (t : CR.Table) (abil tbl dest tgt legal) (p : PS) (x rest)
    (hs : p.s.stack = x :: rest) (hx : isSpell x = true) (ht : tgt x = []) :
    gpassPrepared t abil (effT tbl dest tgt legal) p
      = gpassPrepared t abil (fun key s => logResolution key (effF (tblT tbl tgt legal x { p.s with stack := rest }) dest key s)) p := by
  have hw : isWard x = false := by simp [isSpell] at hx; simp [isWard, hx]
  unfold gpassPrepared; split
  · rfl
  · simp only [hs, resolveTopPrepared]
    simp [effT, effT0, tgtE, hx, hw, ht, auraRes, tblT]

/-- 702.21a: with a spell (not a ward trigger) on top, the ward payment step does nothing -/
theorem wardPay_spell (R : Rules) (c : CS) (x rest) (hs : c.ps.s.stack = x :: rest) (hx : isSpell x = true) :
    wardPay R c = c := by
  have hw : isWard x = false := by simp [isSpell] at hx; simp [isWard, hx]
  unfold wardPay; rw [hs]; simp [hw]

/-- the loop's pass move changes the game exactly as gpassPrepared with effT does (logging aside) -/
theorem apply_pass_g (R ctr cpy dest tgt legal X) (c : CC) :
    ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g.objs
      = (gpassPrepared R.table R.abil (effT (fun x => (R.eff x, ctr x, cpy x)) dest tgt legal) (wardPay R c.c).ps).s.g.objs ∧
    ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g.joinAtk
      = (gpassPrepared R.table R.abil (effT (fun x => (R.eff x, ctr x, cpy x)) dest tgt legal) (wardPay R c.c).ps).s.g.joinAtk := by
  simp [CMove.apply, CMove.apply0, TMove.applyT, prune, pruneRegenerated, absorbM, absorbR, isChk, absorb, absorbB, absorbA, keepPriorAttackers, retireWalkerControlTargets, pruneChangedCreatureControllers, logC, setGame]

/-- 508.4 (R21): the absorb that ends every move puts a not-yet-absorbed joinAtk row whose
creature passes joinOK into CC.atk (and prune keeps it: joinOK says it is on the battlefield) -/
theorem absorb_prune_atk (s : CC) (e : Nat × Nat × Nat) (he : e ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (hj : joinOK s.c.ps.s.g s.c.ps.active e 0 s.prot = true) : e.1 ∈ (prune (absorb s)).atk := by
  have hb : onBfId s.c.ps.s.g e.1 = true := by simp [joinOK] at hj; exact hj.1.1
  simp only [prune, absorb, absorbB, absorbA, List.mem_filter, List.mem_append, List.mem_eraseDups, List.mem_map]
  refine ⟨?_, hb⟩
  by_cases hc : s.atk.contains e.1 = true
  · exact Or.inl (by simpa using hc)
  · have eligible := joinOK_suffix s.c.ps.s.g s.c.ps.active s.joined e s.prot hj
    exact Or.inr ⟨e, ⟨he, by simpa [eligible] using hc⟩, rfl⟩

/-- 508.4 inside the pass move: a row the move's resolution appended to joinAtk (beyond the
rows already absorbed) whose creature passes joinOK is attacking (CC.atk) when the move ends -/
theorem apply_pass_atk (R ctr cpy dest tgt legal X) (c : CC) (e : Nat × Nat × Nat)
    (he : e ∈ ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g.joinAtk.drop c.joined)
    (hj : joinOK ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g
      ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.active e 0
      ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).prot = true)
    (hr : regeneratedSince c.c.ps.s.g ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g e.1 = false) :
    e.1 ∈ ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).atk := by
  let move := CMove.t (.base .pass)
  let pass := move.apply0 R ctr cpy dest tgt legal X c
  let initial := keepPriorAttackers move c (logC (declEvs move c pass) pass)
  let prior := pruneChangedCreatureControllers false c (retireWalkerControlTargets c initial)
  change e ∈ prior.c.ps.s.g.joinAtk.drop prior.joined at he
  let accepted := prune (pruneRegenerated c (absorbM move prior))
  change joinOK { prior.c.ps.s.g with atkB := battleChanges move c prior accepted }
    prior.c.ps.active e 0 prior.prot = true at hj
  rw [joinOK_battle_links] at hj
  have keeps := absorb_prune_atk prior e he hj
  have membership := List.mem_filter.mp keeps
  refine List.mem_filter.mpr ⟨(pruneRegenerated_attacker _ _ _).mpr ⟨membership.1, hr⟩, membership.2⟩

/-- the pass move's game is gpassPrepared's game with effF and the masked table (untargeted spell on top) -/
theorem apply_pass_eq (R ctr cpy dest tgt legal X) (c : CC) (x rest)
    (hs : c.c.ps.s.stack = x :: rest) (hx : isSpell x = true) (ht : tgt x = []) :
    let G := (gpassPrepared R.table R.abil (fun key s => logResolution key
      (effF (tblT (fun y => (R.eff y, ctr y, cpy y)) tgt legal x
        { c.c.ps.s with stack := rest }) dest key s)) c.c.ps).s.g
    ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g.objs = G.objs ∧
    ((CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X c).c.ps.s.g.joinAtk = G.joinAtk := by
  intro G
  have h := apply_pass_g R ctr cpy dest tgt legal X c
  rw [wardPay_spell R c.c x rest hs hx, gpass_effT _ _ _ _ _ _ _ x rest hs hx ht] at h
  exact h

/-- THEOREM (702.190b + 508.4 + 608.3 on lstep): the next input is the pass that resolves an
untargeted sneak-paid permanent spell x (defender (k, n) recorded). In the next loop state the new
permanent (id F = fresh of the post-effect game) is on the battlefield tapped; inside this lstep
the pass move put its 508.4 row (F, k, n) in joinAtk, and, if that row is beyond the rows already
absorbed and passes joinOK, the move's absorb made it attacking (CC.atk). -/
-- VACUOUS (R74, hsafe_univ_false): superseded by run_sneakR
theorem lstep_sneak (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (c : CC)
    (hc : c = (preAct s (actTg (tgtC s tgt) none) .pass).cc) (x rest) (o : GO) (k n : Nat)
    (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat)
    (htb : tbl = tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x { c.c.ps.s with stack := rest })
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none) (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (hn : ¬ passesAfterInput R.table.n c.c.ps < passLimit R.table.n c.c.ps.s.g) (hs : c.c.ps.s.stack = x :: rest) (hx : isSpell x = true)
    (ht : tgtC s tgt x = []) (hdx : dest x.1 = .battlefield)
    (hprep : c.c.ps.s.g.ext entersPreparedTag = [])
    (h11 : ((sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g.ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g, r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g.objs.find?
      (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (hp : KwSneak.sneakPaid (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g o.p.id o.p.name = true)
    (hT : KwSneak.sneakTgt (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g o.p.id = some (k, n))
    (hsafe : ∀ t, ∀ y ∈ (wb t).objs, y.p.id = (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g.fresh →
      y.zone = .battlefield → SB.dies (bfView (wb t)) y.p = false)
    (hdn : ∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g.fresh →
      let G := gstep R ctr cpy dest tgt legal X a s i
      q.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g)
    (hl : ∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false)
    (hA : ∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g.fresh →
      let P := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      ∀ cc : CC, KeyK q cc.c.ps.s (fcAgain (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active cc).c.ps.s) :
    let F := (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g.fresh
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c
    (∃ y ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs,
      y.zone = .battlefield ∧ y.p.id = F ∧ y.p.tapped = true) ∧
    (F, k, n) ∈ M.c.ps.s.g.joinAtk ∧
    ((F, k, n) ∈ M.c.ps.s.g.joinAtk.drop c.joined → joinOK M.c.ps.s.g M.c.ps.active (F, k, n) 0 M.prot = true →
      regeneratedSince c.c.ps.s.g M.c.ps.s.g F = false → F ∈ M.atk) := by
  intro F M
  have he := apply_pass_eq (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c x rest hs hx ht
  rw [← htb] at he
  obtain ⟨⟨y, hy, hz, hid, htp⟩, hj⟩ := gpass_sneak (rulesC s R).table (rulesC s R).abil tbl dest c.c.ps x rest o k n
    hn hs hx hdx hprep h11 hr hf hp hT (fun _ => True) trivial (fun _ _ => trivial)
    (fun t _ y hy e hz => hsafe t y hy e hz)
  refine ⟨?_, by rw [he.2]; exact hj, fun h1 h2 h3 => apply_pass_atk _ _ _ _ _ _ _ c _ h1 h2 h3⟩
  have hkz : (keyOf y).2.1 = .battlefield := by simp [keyOf, hz]
  have hk1 : (keyOf y).1 = F := by simp only [keyOf]; exact hid
  obtain ⟨y', hy', e⟩ := lstep_pass_key R ctr cpy dest tgt legal X a s i hg hpr hw hi hd hb (keyOf y) hkz
    (fun _ => True) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun t _ o' ho' e' => hsafe t o' ho' (by have := congrArg Prod.fst e'; simp only [keyOf] at this; rw [this]; exact hid)
      (by have := congrArg (fun q => q.2.1) e'; simpa [keyOf, hz] using this))
    ⟨y, by rw [capply_pass, ← hc, he.1]; exact hy, rfl⟩ (hdn _ hk1) hl (hA _ hk1)
  simp only [keyOf, Prod.mk.injEq] at e
  exact ⟨y', hy', by rw [e.2.1, hz], by rw [e.1, hid], by rw [e.2.2.1, htp]⟩

/-- THEOREM (608.3 + 614.1c on lstep): the next input is the pass resolving an untargeted permanent
spell x; in the next loop state the new permanent has exactly the entry hook's record -/
-- VACUOUS (R74, hsafe_univ_false): superseded by lstep_pass_keyR
theorem lstep_newP (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (c : CC)
    (hc : c = (preAct s (actTg (tgtC s tgt) none) .pass).cc) (x rest) (o : GO)
    (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat)
    (htb : tbl = tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x { c.c.ps.s with stack := rest })
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none) (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (hn : ¬ passesAfterInput R.table.n c.c.ps < passLimit R.table.n c.c.ps.s.g) (hs : c.c.ps.s.stack = x :: rest) (hx : isSpell x = true)
    (ht : tgtC s tgt x = []) (hdx : dest x.1 = .battlefield)
    (hprep : c.c.ps.s.g.ext entersPreparedTag = [])
    (h11 : ((postG tbl x c.c.ps rest).ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (postG tbl x c.c.ps rest), r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (postG tbl x c.c.ps rest).objs.find? (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (hsafe : ∀ t, ∀ y ∈ (wb t).objs, keyOf y = newKey (postG tbl x c.c.ps rest) o → SB.dies (bfView (wb t)) y.p = false)
    (hdn : let G := gstep R ctr cpy dest tgt legal X a s i
      (newKey (postG tbl x c.c.ps rest) o).1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g)
    (hl : ∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false)
    (hA : let P := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      ∀ cc : CC, KeyK (newKey (postG tbl x c.c.ps rest) o) cc.c.ps.s
        (fcAgain (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active cc).c.ps.s) :
    ∃ y ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs, keyOf y = newKey (postG tbl x c.c.ps rest) o := by
  have he := apply_pass_eq (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c x rest hs hx ht
  rw [← htb] at he
  obtain ⟨y, hy, hk⟩ := gpass_newP (rulesC s R).table (rulesC s R).abil tbl dest c.c.ps x rest o
    hn hs hx hdx hprep h11 hr hf (fun _ => True) trivial (fun _ _ => trivial) (fun t _ => hsafe t)
  exact lstep_pass_key R ctr cpy dest tgt legal X a s i hg hpr hw hi hd hb _ rfl
    (fun _ => True) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun t _ => hsafe t)
    ⟨y, by rw [capply_pass, ← hc, he.1]; exact hy, hk⟩ hdn hl hA

/-- THEOREM (702.150a on lstep): compleated: loyalty = entry loyalty - 2 per life-paid symbol -/
theorem lstep_comp_loy (g : Game) (o y : GO) (e : Nat × Nat) 
    (he : g.phyl.find? (·.1 == o.p.id) = some e) (hcp : g.entCp o = 0) (hk : keyOf y = newKey g o) :
    y.zone = .battlefield ∧ y.p.loyalty = (baseP g o).loyalty - 2 * e.2 := by
  simp only [keyOf, newKey, Prod.mk.injEq] at hk
  exact ⟨hk.2.1, by rw [hk.2.2.2.1, entCopyZ_none _ _ _ _ hcp, KwEntHook.comp_loop _ o e he]; rfl⟩

/-- THEOREM (702.176a on lstep): impending: counters = entry counters ++ N time counters -/
theorem lstep_imp_ctrs (g : Game) (o y : GO) (up : faceDownEntry g o = false) (hk : keyOf y = newKey g o) :
    y.zone = .battlefield ∧ ∃ more, y.p.ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 ++ more := by
  simp only [keyOf, newKey, Prod.mk.injEq] at hk
  exact ⟨hk.2.1, by rw [hk.2.2.2.2, entCopyZ_ctrs]; exact KwEntHook.imp_loop _ o up⟩

end CR.HookResolve
