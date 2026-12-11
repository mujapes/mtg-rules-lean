import CR.CovW1c_K07
/-!
# 208.4 / 208.4a / 208.4b: the base power/toughness accessor (core item 4)

`ptBase base sab g o` = THE P/T pass of the loop (`LayerStore.ptStore` = `PTDepend.ptD` over the live
store `dsAll g`, every static P/T ability `sab`, 613.6 locking and 613.8 dependency) STOPPED AFTER 7b:
characteristic-defining abilities (7a) and setting effects (7b), ignoring 7c modifications, counters and
7d switches. It is the same rule and the same store as `WG.pt`, read from the current game, so it never
goes stale. `rDep_after_base` is the bridge: the full pass IS ptBase followed by 7c, counters and 7d.
-/
namespace CR.PTBase
open CR CR.Gm CR.PTDepend CR.PTLock CR.PTLayered CR.PTStatic CR.LayerStore CR.CovW1c_K07

/-- the P/T pass stopped after layer 7b (613.4a, 613.4b), every static ability included -/
def rBase (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (E : Game) : PTDepend.Res :=
  let r0 : PTDepend.Res := fun o => base o.p.id
  let r1 := memo E (stageD sab ds E .ptCDA [] r0)
  memo E (stageD sab ds E .ptSet [(.ptCDA, r0)] r1)

/-- 208.4: base power and toughness NOW, read like WG.pt (erased P/T, live store) -/
def ptBase (base : Nat → Int × Int) (sab : Nat → List Sab) (g : Game) (o : GO) : Int × Int :=
  rBase base sab (dsAll g) (erase g) (eraseO o)

/-- BRIDGE (208.4b, 613.4): the loop's full P/T pass is the base P/T (after 7a, 7b) followed by 7c,
counters and 7d: nothing in 7c/7d feeds back into the base -/
theorem rDep_after_base (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (E : Game) :
    rDep base sab ds E =
      stageD sab ds E .ptSwitch [(.ptCDA, fun o => base o.p.id), (.ptSet, memo E (stageD sab ds E .ptCDA [] (fun o => base o.p.id))),
          (.ptMod, rBase base sab ds E)]
        (memo E (ctrAdd (memo E (stageD sab ds E .ptMod [(.ptCDA, fun o => base o.p.id),
          (.ptSet, memo E (stageD sab ds E .ptCDA [] (fun o => base o.p.id)))] (rBase base sab ds E))))) := by
  unfold rDep rBase; rfl

/-- with no static P/T abilities the accessor is the fold of 7a then 7b (CovW1c_K07.baseI) -/
theorem ptBase_nil (base : Nat → Int × Int) (g : Game) (o : GO) : ptBase base (fun _ => []) g o = baseI base g o := by
  simp only [ptBase, rBase, memo_eq, stageD_nil, baseI]; rfl

/-- THEOREM (208.4a, 613.4b, 613.4c): a "has base power and toughness a/b" effect on an object with no
characteristic-defining or other setting effect makes a/b its BASE power and toughness, and a later
modification ("gets +c/+d", any amounts) leaves the base power and toughness at a/b -/
theorem set_is_base (base : Nat → Int × Int) (t : Game → Nat) (a b : Game → Int) (c d : Game → Int) (eot eot' : Bool)
    (g : Game) (o : GO) (hi : o.p.id = t g) (h7a : on (dsAll g) .ptCDA o.p.id = []) (h7b : on (dsAll g) .ptSet o.p.id = []) :
    ptBase base (fun _ => []) ((setE t a b eot).run g) o = (a g, b g) ∧
    ptBase base (fun _ => []) ((modE t c d eot').run ((setE t a b eot).run g)) o = (a g, b g) := by
  have hs : dsAll ((setE t a b eot).run g) = dsAll g ++
      [{ obj := t g, eff := effOf 0 (a g) (b g) g.fresh (g.ext tag).length, dur := if eot then .eot else .forever }] := by
    unfold setE; rw [dsAll_rowE, decodeG_old _ _ _ (by simp [mkRow])]
    cases eot <;> simp [decode, mkRow, liveRow]
  have hb : baseI base ((setE t a b eot).run g) o = (a g, b g) := by
    unfold baseI; rw [hs, on_snoc, on_snoc, h7a, h7b]
    simp [effOf, hi, chars, order]
  refine ⟨by rw [ptBase_nil, hb], ?_⟩
  rw [ptBase_nil, (modE_base base t c d eot' _ o).1, hb]

end CR.PTBase
