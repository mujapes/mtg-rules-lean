import CR.KwEntHook
/-!
# R58 (GAPS 340): game-held hook data along the loop

R55 (inst_resolve) and R57 (snk_read) stop one step short of the loop: nothing shows that the
installed entry hooks (Game.entH / Game.entJ) and the ext 23 rows written at cast are still there
when a later lstep resolves the spell. Effects can rewrite any Game field (EffI.book f / EffI.gen's
bookkeeping b only satisfy BookOnly, which says nothing about entH, entJ or ext), so this cannot hold
for arbitrary card data. Here: the relation HK (hooks equal, ext 23 only extended), the card-data
condition StepKeeps stated at lstep level, its induction over lrun, and the two discharges.
Assumed (not proved here): StepKeeps itself, i.e. that lstep keeps HK for the given Rules / RCtx.
Proving it from conditions on R.eff / effLoop / X.drawR needs an HK frame through every lstep layer,
like the fcast frame FcastRunP1-P4 (NG / FR); plan in GAPS 340.
-/
namespace CR.HookKeep
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.CounterLoop CR.KwEntHook

/-- the game-held data the loop must carry from g to g': same entry hooks, ext 23 rows only appended -/
def HK (g g' : Game) : Prop :=
  g'.entH = g.entH ∧ g'.entJ = g.entJ ∧ g.ext KwSneak.sneakTgtTag <+: g'.ext KwSneak.sneakTgtTag

theorem HK.refl (g : Game) : HK g g := ⟨rfl, rfl, List.prefix_refl _⟩

theorem HK.trans {a b c : Game} (h1 : HK a b) (h2 : HK b c) : HK a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

/-- the well-behavedness condition on the card data (Rules, RCtx, choices), at the level of the
loop's own step function lstep: every step keeps the hooks and never removes an ext 23 row -/
def StepKeeps (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) : Prop :=
  ∀ s i, HK s.cc.c.ps.s.g (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g

/-- THEOREM: under StepKeeps, a whole run (lrun) keeps the hooks and the ext 23 rows -/
theorem lrun_hk (R ctr cpy dest tgt legal X a) (hK : StepKeeps R ctr cpy dest tgt legal X a) :
    ∀ (is : List FIn) (s : FC), HK s.cc.c.ps.s.g (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _ => HK.refl _
  | i :: is, s => (hK s i).trans (lrun_hk R ctr cpy dest tgt legal X a hK is _)

/-- a game whose hooks are the installed ones is its own installation -/
theorem inst_self (g : Game) (hH : g.entH = allH) (hJ : g.entJ = sneakJ) : inst g = g := by
  cases g; simp_all [inst]

/-- THEOREM (R55 on the loop): start from an installed state (instFC); under StepKeeps, in every state
the run reaches, moving any stack spell to the battlefield (moveStackObj, the loop's resolution
path) applies sneak / compleated / impending at once -/
theorem run_resolve (R ctr cpy dest tgt legal X a) (hK : StepKeeps R ctr cpy dest tgt legal X a)
    (is : List FIn) (s : FC) (t : Nat) (o : GO) :
    let g := (lrun R ctr cpy dest tgt legal X a is (instFC s)).cc.c.ps.s.g
    g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o →
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p = newP g o ∧
      (KwSneak.sneakPaid g o.p.id o.p.name = true → ∀ k n, KwSneak.sneakTgt g o.p.id = some (k, n) →
        x.p.tapped = true ∧ (g.fresh, k, n) ∈ (moveStackObj g t .battlefield).joinAtk) ∧
      (∀ e, g.phyl.find? (·.1 == o.p.id) = some e → x.p.loyalty = (baseP g o).loyalty - 2 * e.2) ∧
      x.p.ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 := by
  intro g hf
  have h := lrun_hk R ctr cpy dest tgt legal X a hK is (instFC s)
  have e : inst g = g := inst_self g h.1 h.2.1
  have r := inst_resolve g t o hf
  rw [e] at r; exact r

/-- THEOREM (R57 on the loop): an ext 23 row for sp present (first for sp) in some state stays readable
in every later state of the run under StepKeeps: sneakTgt decodes to the recorded defender -/
theorem run_snk_read (R ctr cpy dest tgt legal X a) (hK : StepKeeps R ctr cpy dest tgt legal X a)
    (is : List FIn) (s : FC) (dfd : Nat → ATgt) (sp a' : Nat) (pre : List (List Int))
    (hpre : pre.find? (fun r => r.head? == some (sp : Int)) = none)
    (he : ∃ post, s.cc.c.ps.s.g.ext KwSneak.sneakTgtTag = pre ++ snkRow dfd sp a' :: post) :
    ∃ k n, KwSneak.sneakTgt (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g sp = some (k, n) ∧
      joinTgt (k, n) = dfd a' := by
  obtain ⟨post, he⟩ := he
  obtain ⟨more, hm⟩ := (lrun_hk R ctr cpy dest tgt legal X a hK is s).2.2
  refine snk_read _ dfd sp a' pre hpre ⟨post ++ more, ?_⟩
  rw [← hm, he]; simp

end CR.HookKeep
