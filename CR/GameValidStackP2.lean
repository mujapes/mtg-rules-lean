import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
-- part 2 of CR.GameValidStack (lines 336-670 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

theorem moveBf_valid5 (g : Game) (t : Nat) (z : Zone) (hz : ¬(z = .stack ∨ z = .outside)) (h : Valid₅ g) :
    Valid₅ (moveBf g t z) := by
  intro o ho
  unfold moveBf at ho; split at ho
  · exact h o ho
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | rfl
    · exact h o ho
    · exact ⟨fun e => absurd (.inl e) hz, fun e => hz (.inr e)⟩

theorem valid5_entZ (z : Zone) (g0 g : Game) (h : Valid₅ g) : Valid₅ (entZ z g0 g) := by
  intro o ho
  obtain ⟨y, hy, e⟩ := entZ_mem z g0 g o ho
  rcases e with e | e <;> rw [e]
  · exact h y hy
  · simpa using h y hy

theorem EffI.valid5 : ∀ (e : EffI) (g : Game), Valid₅ g → Valid₅ (e.run g)
  | .prims src ps, g, h => valid5_of_zt _ _ (runPrims_zt src ps g) h
  | .primsK src ps, g, h => valid5_of_zt _ _ (primsK_dk src ps g).zt h
  | .leave t z, g, h => by
      simp only [EffI.run]; split
      · exact h
      · rename_i hz
        exact moveBf_valid5 g t z hz h
  | .prepareCopy source profile, g, h => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨original, inset, _, same⟩
      · simpa only [EffI.run, same] using h
      · intro o member
        simp only [EffI.run, same, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact h o old
        · simp [PrepareOne.copyObject]
  | .offerCopy player source, g, h => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨original, outsideStack, same⟩
      · simpa only [EffI.run, same] using h
      · intro o member
        simp only [EffI.run, same, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact h o old
        · exact ⟨fun stack => False.elim (outsideStack.1 stack), outsideStack.2⟩
  | .emblem pl, g, h => by
      intro o ho
      simp only [EffI.run, emblemG, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact h o ho
      · exact ⟨fun e => by simp [emblemNew] at e, by simp [emblemNew]⟩
  | .token p, g, h => by
      intro o ho
      simp only [EffI.run, create, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact h o ho
      · exact ⟨fun e => by simp at e, by simp⟩
  | .tokenOf pk, g, h => by
      simp only [EffI.run]; split
      · intro o ho
        simp only [create, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact h o ho
        · exact ⟨fun e => by simp at e, by simp⟩
      · exact h
  | .first q z, g, h => by
      simp only [EffI.run]; split
      · exact h
      · rename_i hz
        refine valid5_entZ _ _ _ ?_
        intro o ho
        unfold moveFirst at ho; split at ho
        · exact h o ho
        · rename_i r hr
          rcases firstTo_mem _ z g.fresh g.objs r hr o ho with ho | ho
          · exact h o ho
          · rw [ho]; exact ⟨fun e => absurd (.inl e) hz, fun e => hz (.inr e)⟩
  | .move t z, g, h => by
      simp only [EffI.run]; split
      · exact h
      · rename_i hz
        refine valid5_entZ _ _ _ ?_
        intro o ho
        unfold moveFirst at ho; split at ho
        · exact h o ho
        · rename_i r hr
          rcases firstTo_mem _ z g.fresh g.objs r hr o ho with ho | ho
          · exact h o ho
          · rw [ho]; exact ⟨fun e => absurd (.inl e) hz, fun e => hz (.inr e)⟩
  | .tap t on, g, h => by
      simp only [EffI.run, setTap]; split
      · exact h
      · split
        · exact h
        · exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .control t pl, g, h => by simp only [EffI.run]; split; exact h; exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .desig t d on, g, h => valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .destroy t rz, g, h => by
      rcases destroy_shape g t rz with e | e | ⟨z, h1, h2, e⟩ <;> rw [e]
      · exact h
      · exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
      · exact moveBf_valid5 g t z (by simp [h1, h2]) h
  | .sacrifice t rz, g, h => by
      rcases sacrifice_shape g t rz with e | ⟨z, h1, h2, e⟩ <;> rw [e]
      · exact h
      · exact moveBf_valid5 g t z (by simp [h1, h2]) h
  | .animate t, g, h => valid5_of_zt _ _ (onObj_zt _ _ _ (fun x => by simp [zt, (animF_id x).2, (animF_keep x).2.2])) h
  | .typeC _ _ _ _ _ _ _ _, g, h => valid5_of_zt _ _ rfl h
  | .joinAtk _ _ _, g, h => valid5_of_zt _ _ rfl h
  | .fromOut pl q z, g, h => by
      show Valid₅ (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, hz, hzo, _, _, e⟩ <;> rw [e]
      · exact h
      · intro o ho
        simp only [finishOutsideEntry, List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact h o ho
        · exact ⟨fun e => absurd e hz, hzo⟩
  | .book f hf, g, h => valid5_of_zt _ _ (congrArg (List.map _) (hf g).1) h
  | .lose _, _, h => valid5_of_zt _ _ rfl h
  | .gen f b hh _, g, h => valid5_of_zt _ _ (by
      show (g.objs.map (f g)).map zt = g.objs.map zt
      rw [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, zt, (hh g o).2.1, (hh g o).2.2.1]) h
  | .delay _ _ _ _ _, g, h => valid5_of_zt _ _ rfl h
  | .attach a t, g, h => by
      simp only [EffI.run]; rcases attachG_cases g a t with e | e <;> rw [e]
      · exact h
      · exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .attachP a q, g, h => by
      simp only [EffI.run]; rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact h
      · exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .putOnto t h, g, hv => putOnto_valid5 g t h hv
  | .putOntoC t, g, hv => putOnto_valid5 g t (pickHost g t) hv
  | .under e pl, g, h => by simp only [EffI.run]; split; exact h; exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) (EffI.valid5 e g h)
  | .bind e k, g, h => EffI.valid5 (k g.fresh) _ (EffI.valid5 e g h)
  | .seq a b, g, h => EffI.valid5 b _ (EffI.valid5 a g h)
  | .choose pl k imp d n f o, g, h => EffI.valid5 (o (pickC g pl k imp d n f)) g h
  | .look r k, g, h => EffI.valid5 (k (r g)) g h
  | .lookToken r k, g, h => EffI.valid5 (k (r g)) g h
  | .bottom pl q, g, h => by
      intro o mem
      obtain ⟨old, present, zone, token, _⟩ := commitReorder_member _ _ _ _ (botObjs_perm g pl q) mem
      simpa only [zone, token] using h old present
  | .arrange pl q tp k depth, g, h => by
      intro o mem
      obtain ⟨old, present, zone, token, _⟩ := commitReorder_member _ _ _ _ (arrObjs_perm g pl (q g) tp (k g) depth) mem
      simpa only [zone, token] using h old present
  | .draw pl, g, h => by
      simp only [EffI.run]; split
      · exact h
      split
      · intro o ho
        unfold moveFirst at ho; split at ho
        · exact h o ho
        · rename_i r hr
          rcases firstTo_mem _ .hand g.fresh g.objs r hr o ho with ho | ho
          · exact h o ho
          · rw [ho]; simp
      · exact h

/-! ## the SBA/trigger window -/

/-- R7: a dying permanent's SBA result stays in its zone (regeneration, shield counter) or goes to the
zone the one step chose (sbaZ) -/
theorem act_dies_zone (V : SB.G) (x o : GO) (hb : onBf x = true) (hd : SB.dies V x.p = true) (h : Gm.act V x = some o) :
    o.zone = x.zone ∨ o.zone = sbaZ x (V.dout x.p.id) := by
  unfold Gm.act at h; rw [if_pos hb, if_pos hd] at h
  by_cases h1 : (V.dout x.p.id == 1 && dmgOnly V x) = true
  · rw [if_pos h1] at h; cases h; exact .inl rfl
  rw [if_neg h1] at h
  by_cases h2 : (V.dout x.p.id == 2 && dmgOnly V x) = true
  · rw [if_pos h2] at h; cases h; exact .inl rfl
  rw [if_neg h2] at h
  by_cases h3 : (V.dout x.p.id == 3 && dmgOnly V x && x.p.ctrs.contains SB.CK.shield) = true
  · rw [if_pos h3] at h; cases h; exact .inl rfl
  rw [if_neg h3] at h; cases h; exact .inr rfl

theorem sbaZ_stack (o : GO) (c : Nat) : sbaZ o c ≠ .stack := by
  unfold sbaZ; split
  · split <;> simp
  · simp

theorem act_stack (V : SB.G) (x o : GO) (h : Gm.act V x = some o) (hz : o.zone = .stack) : o = x := by
  by_cases hb : onBf x = true
  · by_cases hd : SB.dies V x.p = true
    · rcases act_dies_zone V x o hb hd h with h1 | h1
      · have : x.zone = .battlefield := by simpa [onBf] using hb
        rw [h1, this] at hz; cases hz
      · exact absurd (h1.symm.trans hz) (sbaZ_stack _ _)
    · unfold Gm.act at h; rw [if_pos hb, if_neg hd] at h; cases h; simp_all [onBf]
  · unfold Gm.act at h; rw [if_neg hb] at h
    split at h
    · cases h
    · split at h
      · rename_i z hp; cases h; exact absurd hz (pdest_spec V x z hp).2.1
      · cases h; rfl

theorem run_stack_from (V : SB.G) : ∀ (f : Nat) (l : List GO) (o : GO), o ∈ (run V f l).1 → o.zone = .stack → o ∈ l
  | _, [], _, h, _ => by simp [run] at h
  | f, x :: xs, o, h, hz => by
    simp only [run] at h
    cases ha : Gm.act V x with
    | none => simp only [ha] at h; exact List.mem_cons_of_mem _ (run_stack_from V f xs o h hz)
    | some x' =>
      simp only [ha] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · rw [act_stack V x _ ha hz]; simp
        · exact List.mem_cons_of_mem _ (run_stack_from V f xs o h hz)
      · rename_i hzz
        rcases List.mem_cons.mp h with rfl | h
        · have := act_stack V x x' ha (by simpa using hz); subst this; exact absurd rfl hzz
        · exact List.mem_cons_of_mem _ (run_stack_from V (f+1) xs o h hz)

theorem deathZ_out (z : Zone) : deathZ z ≠ .outside := by cases z <;> decide

theorem dieZ_out (o : GO) : dieZ o ≠ .outside := by unfold dieZ; split <;> decide

theorem sbaZ_out (o : GO) (c : Nat) : sbaZ o c ≠ .outside := by
  unfold sbaZ; split
  · split <;> first | decide | exact dieZ_out _
  · exact dieZ_out _

theorem act_not_out (V : SB.G) (x o : GO) (h : Gm.act V x = some o) (hx : x.zone ≠ .outside) : o.zone ≠ .outside := by
  by_cases hb : onBf x = true
  · by_cases hd : SB.dies V x.p = true
    · rcases act_dies_zone V x o hb hd h with h1 | h1
      · rw [h1]; exact hx
      · rw [h1]; exact sbaZ_out _ _
    · unfold Gm.act at h; rw [if_pos hb, if_neg hd] at h; cases h; exact hx
  · unfold Gm.act at h; rw [if_neg hb] at h
    split at h
    · cases h
    · split at h
      · rename_i z hp; cases h; exact (pdest_spec V x z hp).2.2.1
      · cases h; exact hx

/-- an SBA round never puts an object outside the game (deaths go to deathZ, GAPS 284) -/
theorem run_not_out (V : SB.G) : ∀ (f : Nat) (l : List GO), (∀ x ∈ l, x.zone ≠ .outside) →
    ∀ o ∈ (run V f l).1, o.zone ≠ .outside
  | _, [], _, _, h => by simp [run] at h
  | f, x :: xs, hl, o, h => by
    have hxs : ∀ y ∈ xs, y.zone ≠ .outside := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [run] at h
    cases ha : Gm.act V x with
    | none => simp only [ha] at h; exact run_not_out V f xs hxs o h
    | some x' =>
      simp only [ha] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact act_not_out V x _ ha (hl x (by simp))
        · exact run_not_out V f xs hxs o h
      · rcases List.mem_cons.mp h with rfl | h
        · exact act_not_out V x x' ha (hl x (by simp))
        · exact run_not_out V (f+1) xs hxs o h

theorem step_valid5 (g : Game) (h : Valid₅ g) : Valid₅ (Gm.step g) := by
  intro o ho
  unfold Gm.step at ho; split at ho
  · obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp ho
    exact ⟨fun hz => (h old (run_stack_from _ _ _ old hOld hz)).1 hz,
      run_not_out _ _ _ (fun x hx => (h x hx).2) old hOld⟩
  · exact h o ho

/-- W3: the triggered-keyword and game-inherent tables give no spell entries (their keys are odd and above cascKey) -/
theorem tab_not_spell (g : Game) (e : Event) (w : Waiting (Nat × Nat)) (hw : w ∈ tabFires g e) : isSpell w.ab = false := by
  unfold tabFires ktFires gtFires at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · cases hw
    · obtain ⟨j, _, hw⟩ := List.mem_flatMap.mp hw
      split at hw
      · split at hw
        · unfold ktChunk at hw
          obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hw
          obtain ⟨_, _, hv⟩ := List.mem_filterMap.mp hv
          obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hv
          simp [isSpell, kwKey, ktBase]
        · cases hw
      · cases hw
  · obtain ⟨j, _, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · obtain ⟨cx, _, rfl⟩ := List.mem_map.mp hw
      simp [isSpell, gtKey, ktBase]
    · cases hw

private theorem sourceFires_not_spell (abil g e o) (w : Waiting (Nat × Nat))
    (hw : w ∈ sourceFires abil g e o) : isSpell w.ab = false := by
  unfold sourceFires at hw
  split at hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hw
      split at hk
      · split at hk
        · cases hk; simp [isSpell]
        · cases hk
      · cases hk
    · unfold grantFires at hw
      obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hw
      split at hx
      · split at hx
        · cases hx; simp [isSpell, grantKey]
        · cases hx
      · cases hx
  · cases hw

private theorem casc_not_spell (g : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ cascFires g e) : isSpell w.ab = false := by
  unfold cascFires at hw
  split at hw
  · split at hw
    · cases hw
    · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
      split at hw
      · rw [List.eq_of_mem_replicate hw]; simp [isSpell, cascKey]
      · cases hw
  · cases hw

theorem fires_not_spell (abil pre post e) (w : Waiting (Nat × Nat)) (hw : w ∈ fires abil pre post e) :
    isSpell w.ab = false := by
  unfold fires at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
    exact sourceFires_not_spell abil _ e o w hw
  · rcases List.mem_append.mp hw with hw | hw
    · unfold wardFires at hw
      split at hw
      · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
        split at hw
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
          simp [isSpell, wardKey, wardRaw]
        · cases hw
      · cases hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact casc_not_spell _ e w hw
      · rcases List.mem_append.mp hw with regular | entry
        · exact tab_not_spell _ e w regular
        · unfold graveyardEntryFires at entry
          split at entry
          · cases entry
          · split at entry
            · cases entry
            · split at entry
              · cases entry
              · split at entry
                · rcases List.mem_append.mp entry with printed | keyword
                  · exact sourceFires_not_spell abil post e _ w printed
                  · exact tab_not_spell post e w (List.mem_append_left _ (List.mem_filter.mp keyword).1)
                · split at entry
                  · rcases List.mem_append.mp entry with cascade | keyword
                    · exact casc_not_spell post e w cascade
                    · exact tab_not_spell post e w (List.mem_append_left _ (List.mem_filter.mp keyword).1)
                  · cases entry

theorem collect_not_spell (abil pre post evs) (w : Waiting (Nat × Nat)) (hw : w ∈ collect abil pre post evs) :
    isSpell w.ab = false := by
  unfold collect at hw
  obtain ⟨e, _, hw⟩ := List.mem_flatMap.mp hw
  exact fires_not_spell abil pre post e w hw

def WinOK (s : WG) : Prop := Valid₄ s ∧ Valid₅ s.g ∧ ∀ w ∈ s.pend, isSpell w.ab = false

theorem wstep_ok (abil) (s : WG) (h : WinOK s) : WinOK (wstep abil s) := by
  unfold wstep; split
  · refine ⟨fun x hx hs => step_valid4 s h.1 h.2.1 x hx hs, step_valid5 _ h.2.1, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.2.2 w hw
    · rcases List.mem_append.mp hw with regular | state
      · exact collect_not_spell _ _ _ _ w (wnew_sub _ _ _ w regular)
      · exact tab_not_spell _ _ w (List.mem_append_right _ (CR.GameValidAll.stateTriggerWaits_member _ _ w state).1)
  · exact h

theorem foldl_push_mem {τ} : ∀ (ws : List (Waiting τ)) (st : List τ) (x : τ),
    x ∈ ws.foldl (fun st w => w.ab :: st) st → x ∈ st ∨ ∃ w ∈ ws, w.ab = x
  | [], st, x, h => Or.inl h
  | w :: ws, st, x, h => by
    rcases foldl_push_mem ws (w.ab :: st) x h with h | ⟨v, hv, e⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨w, by simp, rfl⟩
      · exact Or.inl h
    · exact Or.inr ⟨v, by simp [hv], e⟩

theorem setPT_ok (pt) (s : WG) (h : WinOK s) : WinOK { s with g := setPT pt s.g } := by
  refine ⟨?_, ?_, h.2.2⟩
  · intro x hx hs
    obtain ⟨o, ho, hi, hz⟩ := h.1 x hx hs
    exact ⟨upd pt s.g o, upd_mem pt s.g o ho, hi, hz⟩
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := mem_setPT pt s.g o ho
    exact h.2.1 x hx

theorem setTY_ok (tf ty) (s : WG) (h : WinOK s) : WinOK { s with g := setTY tf ty s.g } := by
  refine ⟨?_, ?_, h.2.2⟩
  · intro x hx hs
    obtain ⟨o, ho, hi, hz⟩ := h.1 x hx hs
    exact ⟨updT tf ty s.g o, updT_mem tf ty s.g o ho, hi, hz⟩
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := mem_setTY tf ty s.g o ho
    exact h.2.1 x hx

theorem lay_ok (tf ty pt) (s : WG) (h : WinOK s) : WinOK { s with g := lay tf ty pt s.g } :=
  setPT_ok pt { s with g := setTY tf ty s.g } (setTY_ok tf ty s h)

theorem window_valid4 (abil) (n active : Nat) (s : WG) (h : WinOK s) :
    Valid₄ (window (wsys abil) n active s) ∧ Valid₅ (window (wsys abil) n active s).g := by
  have hf := sbaFix_pres (wsys abil).toSBASys WinOK
    (fun s hs => wstepL_pres abil WinOK (fun s h => setPT_ok s.pt s h) (fun s h => setTY_ok s.tyOf s.ty s h) (wstep_ok abil) s hs) s h
  have hf' := lay_ok (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty (sbaFix (wsys abil).toSBASys s).pt _ hf
  unfold window
  refine ⟨?_, hf'.2.1⟩
  intro x hx hs
  simp only [wsys, putWaiting] at hx
  rcases foldl_push_mem _ _ x hx with hx | ⟨w, hw, rfl⟩
  · exact hf'.1 x hx hs
  · have := hf.2.2 w (List.mem_filter.mp ((chosen_perm _ _).mem_iff.mp ((List.mergeSort_perm _ _).mem_iff.mp hw))).1; rw [this] at hs; cases hs

/-! ## resolving the top of the stack -/

theorem resolveTop_ok (abil) (tbl : (Nat × Nat) → EffI) (n active : Nat) (s : WG)
    (h12 : Valid12 s.g) (h : WinOK s) : WinOK (resolveTopPrepared abil (effOf tbl) n active s) := by
  unfold resolveTopPrepared; split
  · exact h
  · rename_i x rest hst
    have hin : WinOK (effOf tbl x { s with stack := rest }) := by
      refine ⟨?_, EffI.valid5 _ _ h.2.1, h.2.2⟩
      intro y hy hs
      have hy' : y ∈ s.stack := by rw [hst]; exact List.mem_cons_of_mem _ hy
      obtain ⟨o, ho, hid, hz⟩ := h.1 y hy' hs
      obtain ⟨o', ho', hid', hz'⟩ := EffI.keeps (tbl x) s.g h12 o ho hz
      exact ⟨o', ho', hid'.trans hid, hz'⟩
    have w := window_valid4 abil n active _ hin
    exact ⟨w.1, w.2, by
      intro v hv
      have := (window_ready (wsys abil) n active (effOf tbl x { s with stack := rest })).2
      have e : (window (wsys abil) n active (effOf tbl x { s with stack := rest })).pend = [] := rfl
      rw [e] at hv; cases hv⟩

/-! ## the full invariant at priority, for every player move -/

def Inv (c : CS) : Prop := Valid12 c.ps.s.g ∧ WinOK c.ps.s ∧ TokensOnBf c.ps.s.g

theorem window_tokens (abil) (n active : Nat) (s : WG) : TokensOnBf (window (wsys abil) n active s).g := by
  unfold window
  show TokensOnBf (lay (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty (sbaFix (wsys abil).toSBASys s).pt (sbaFix (wsys abil).toSBASys s).g)
  intro o ho ht
  have hd := sbaFix_done (wsys abil).toSBASys s
  simp only [wsys, applies, Bool.or_eq_false_iff] at hd
  have := List.any_eq_false.mp hd.1.2 o ho
  simp [ceases, ht] at this; by_cases hb : o.zone = .battlefield; exact .inl hb; exact .inr (this.1 hb)

theorem tokens_zt (g g' : Game) (h : g'.objs.map zt = g.objs.map zt) (ht : TokensOnBf g) : TokensOnBf g' := by
  intro o ho hto
  have : zt o ∈ g.objs.map zt := h ▸ List.mem_map_of_mem ho
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  simp only [zt, Prod.mk.injEq] at e
  rw [← e.1]; exact ht x hx (e.2.trans hto)

theorem setTap_zt (g : Game) (t : Nat) (on : Bool) : (setTap g t on).objs.map zt = g.objs.map zt := by
  unfold setTap; split
  · rfl
  · split
    · rfl
    · exact onObj_zt _ _ _ (fun _ => rfl)

theorem winok_g (s : WG) (g : Game) (st : List (Nat × Nat)) (h4 : Valid₄ { s with g := g, stack := st })
    (h5 : Valid₅ g) (hp : ∀ w ∈ s.pend, isSpell w.ab = false) : WinOK { s with g := g, stack := st } :=
  ⟨h4, h5, hp⟩

theorem tap_inv (s : WG) (g : Game) (st : List (Nat × Nat)) (hz : g.objs.map zt = s.g.objs.map zt)
    (hk : Keeps s.g g) (hst : ∀ x ∈ st, x ∈ s.stack ∨ isSpell x = false) (h : WinOK s) :
    WinOK { s with g := g, stack := st } := by
  refine ⟨?_, valid5_of_zt _ _ hz h.2.1, h.2.2⟩
  intro x hx hs
  rcases hst x hx with hx | hx
  · obtain ⟨o, ho, hid, hoz⟩ := h.1 x hx hs
    obtain ⟨o', ho', hid', hz'⟩ := hk o ho hoz
    exact ⟨o', ho', hid'.trans hid, hz'⟩
  · rw [hx] at hs; cases hs

theorem keeps_tap (g : Game) (t : Nat) (on : Bool) : Keeps g (setTap g t on) := by
  unfold setTap; split
  · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  · split
    · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
    · apply keeps_of_map
      unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
      simp only [Function.comp]; split <;> rfl


theorem tapAll_zt (g : Game) (cs : List Nat) : (tapAll g cs).objs.map zt = g.objs.map zt := by
  induction cs generalizing g with
  | nil => rfl
  | cons i is ih => exact (ih _).trans (setTap_zt _ _ _)

theorem keeps_tapAll (g : Game) (cs : List Nat) : Keeps g (tapAll g cs) := by
  induction cs generalizing g with
  | nil => exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  | cons i is ih => exact keeps_trans _ _ _ (keeps_tap _ _ _) (ih _)

theorem moveBf_mem_cases (g : Game) (t : Nat) (z : Zone) (x : GO) (hx : x ∈ (moveBf g t z).objs) :
    x ∈ g.objs ∨ x.zone = z := by
  unfold moveBf at hx; split at hx
  · exact .inl hx
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
    rcases hx with ⟨hx, _⟩ | rfl
    · exact .inl hx
    · exact .inr rfl

theorem sacSelf_valid5 (g : Game) (src : Nat) (b : Bool) (h : Valid₅ g) : Valid₅ (sacSelf g src b) := by
  intro x hx
  rcases sacSelf_mem g src b x hx with hx | ⟨o, zz, _, hx, _, hzz⟩
  · exact h x hx
  · exact moveBf_valid5 g src zz (by rcases hzz with e | e <;> simp [e]) h x hx

theorem sacSelf_tokens (g : Game) (src : Nat) (b : Bool) (h : TokensOnBf g) : TokensOnBf (sacSelf g src b) := by
  intro x hx ht
  rcases sacSelf_mem g src b x hx with hx | ⟨o, zz, _, hx, hc, hzz⟩
  · exact h x hx ht
  · rcases moveBf_mem_cases g src _ x hx with hx | hz
    · exact h x hx ht
    · exfalso; revert hc; unfold ceasedTok at *; rw [ht, hz]; rcases hzz with e | e <;> simp [e]

theorem winok_sacSelf (s : WG) (src : Nat) (b : Bool) (h : WinOK s) (hv : Valid12 s.g) :
    WinOK { s with g := sacSelf s.g src b } := by
  refine ⟨?_, sacSelf_valid5 _ _ _ h.2.1, h.2.2⟩
  intro x hx hs
  obtain ⟨o, ho, hid, hz⟩ := h.1 x hx hs
  obtain ⟨o', ho', hid', hz'⟩ := keeps_sacSelf s.g src b hv.2 o ho hz
  exact ⟨o', ho', hid'.trans hid, hz'⟩

theorem retBf_valid5 (g : Game) (src : Nat) (h : Valid₅ g) : Valid₅ (retBf g src) := by
  intro x hx
  rcases retBf_mem g src x hx with hx | ⟨hx, _⟩
  · exact h x hx
  · exact moveBf_valid5 g src .hand (by simp) h x hx

theorem retBf_tokens (g : Game) (src : Nat) (h : TokensOnBf g) : TokensOnBf (retBf g src) := by
  intro x hx ht
  rcases retBf_mem g src x hx with hx | ⟨hx, hc⟩
  · exact h x hx ht
  · rcases moveBf_mem_cases g src _ x hx with hx | hz
    · exact h x hx ht
    · exfalso; rw [ht, hz] at hc; simp at hc

theorem winok_retBf (s : WG) (src : Nat) (h : WinOK s) (hv : Valid12 s.g) :
    WinOK { s with g := retBf s.g src } := by
  refine ⟨?_, retBf_valid5 _ _ h.2.1, h.2.2⟩
  intro x hx hs
  obtain ⟨o, ho, hid, hz⟩ := h.1 x hx hs
  obtain ⟨o', ho', hid', hz'⟩ := keeps_retBf s.g src hv.2 o ho hz
  exact ⟨o', ho', hid'.trans hid, hz'⟩

theorem retAll_inv3 : ∀ (l : List Nat) (s : WG), Valid12 s.g → WinOK s → TokensOnBf s.g →
    Valid12 (retAll s.g l) ∧ WinOK { s with g := retAll s.g l } ∧ TokensOnBf (retAll s.g l)
  | [], _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | i :: l, s, h1, h2, h3 =>
    retAll_inv3 l { s with g := retBf s.g i } (retBf_valid _ _ h1) (winok_retBf s i h2 h1) (retBf_tokens _ _ h3)

/-- the game after a successful activation pays its tap/untap/crew/loyalty parts -/
def actG0 (c : CS) (src : Nat) (cs : List Nat) (a : Ab) (f : Nat → Nat → Nat) : Game :=
  loyG (tapAll (if a.tapC then setTap { c.ps.s.g with pctr := f } src true
    else if a.untapC then setTap { c.ps.s.g with pctr := f } src false else { c.ps.s.g with pctr := f }) (crewCs a cs)) src a.loy

theorem act_tail_inv0 (c : CS) (pl src k : Nat) (cs : List Nat) (a : Ab) (f : Nat → Nat → Nat) (p' : Mana) (h : Inv c) :
    Inv { ps := { c.ps with s := { c.ps.s with g := actG0 c src cs a f, stack := (src, 2 * k + 1) :: c.ps.s.stack }, passes := 0 },
          pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
  unfold actG0
  have hst : ∀ x ∈ (src, 2 * k + 1) :: c.ps.s.stack, x ∈ c.ps.s.stack ∨ isSpell x = false := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (by simp [isSpell])
    · exact Or.inl hx
  have hv : Valid12 { c.ps.s.g with pctr := f } := h.1
  have hk0 : Keeps c.ps.s.g { c.ps.s.g with pctr := f } := fun o ho hz => ⟨o, ho, rfl, hz⟩
  have hz0 : ({ c.ps.s.g with pctr := f } : Game).objs.map zt = c.ps.s.g.objs.map zt := rfl
  generalize hT : (if a.tapC then setTap { c.ps.s.g with pctr := f } src true
    else if a.untapC then setTap { c.ps.s.g with pctr := f } src false else { c.ps.s.g with pctr := f }) = T
  have hTv : Valid12 T ∧ T.objs.map zt = c.ps.s.g.objs.map zt ∧ Keeps c.ps.s.g T := by
    subst hT; split
    · exact ⟨setTap_valid _ _ _ hv, (setTap_zt _ _ _).trans hz0, keeps_trans _ _ _ hk0 (keeps_tap _ _ _)⟩
    · split
      · exact ⟨setTap_valid _ _ _ hv, (setTap_zt _ _ _).trans hz0, keeps_trans _ _ _ hk0 (keeps_tap _ _ _)⟩
      · exact ⟨hv, hz0, hk0⟩
  have hz : (loyG (tapAll T (crewCs a cs)) src a.loy).objs.map zt = c.ps.s.g.objs.map zt :=
    (loyG_zt _ _ _).trans ((tapAll_zt _ _).trans hTv.2.1)
  exact ⟨loyG_valid _ _ _ (tapAll_valid _ _ hTv.1),
    tap_inv _ _ _ hz (keeps_trans _ _ _ (keeps_trans _ _ _ hTv.2.2 (keeps_tapAll _ _)) (keeps_loyG _ _ _)) hst h.2.1,
    tokens_zt _ _ hz h.2.2⟩

/-- item 3 (R32): sacrificing the chosen permanents keeps the three board invariants -/
theorem sacAll_inv3 : ∀ (l : List Nat) (s : WG), Valid12 s.g → WinOK s → TokensOnBf s.g →
    Valid12 (sacAll s.g l) ∧ WinOK { s with g := sacAll s.g l } ∧ TokensOnBf (sacAll s.g l)
  | [], _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | i :: l, s, h1, h2, h3 =>
    sacAll_inv3 l { s with g := sacSelf s.g i true } (sacSelf_valid _ _ _ h1) (winok_sacSelf s i true h2 h1) (sacSelf_tokens _ _ _ h3)

/-- R29: the activation's board change: taps, crew, loyalty, then the sacrifice-self cost -/
def actG (c : CS) (src : Nat) (cs : List Nat) (a : Ab) (f : Nat → Nat → Nat) : Game :=
  sacAll (sacSelf (actG0 c src cs a f) src a.sacC) (sacOs a cs)

theorem act_tail_inv1 (c : CS) (pl src k : Nat) (cs : List Nat) (a : Ab) (f : Nat → Nat → Nat) (p' : Mana) (h : Inv c) :
    Inv { ps := { c.ps with s := { c.ps.s with g := actG c src cs a f, stack := (src, 2 * k + 1) :: c.ps.s.stack }, passes := 0 },
          pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
  have h0 := act_tail_inv0 c pl src k cs a f p' h
  exact sacAll_inv3 (sacOs a cs) { c.ps.s with g := sacSelf (actG0 c src cs a f) src a.sacC, stack := (src, 2 * k + 1) :: c.ps.s.stack }
    (sacSelf_valid _ _ _ h0.1) (winok_sacSelf _ src a.sacC h0.2.1 h0.1) (sacSelf_tokens _ _ _ h0.2.2)

/-- R31: a game edit that keeps the object list and the id counter keeps every invariant -/
theorem inv_regame (x : CS) (g' : Game) (ho : g'.objs = x.ps.s.g.objs) (hf : g'.fresh = x.ps.s.g.fresh) (h : Inv x) :
    Inv { x with ps := { x.ps with s := { x.ps.s with g := g' } } } := by
  obtain ⟨⟨v1, v2⟩, ⟨w4, w5, wp⟩, tk⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, wp⟩, ?_⟩
  · show ∀ o ∈ g'.objs, o.p.id < g'.fresh
    rw [ho, hf]; exact v1
  · show (g'.objs.map (·.p.id)).Nodup
    rw [ho]; exact v2
  · intro y hy hs
    obtain ⟨o, hm, hid, hz⟩ := w4 y hy hs
    exact ⟨o, by show o ∈ g'.objs; rw [ho]; exact hm, hid, hz⟩
  · intro o hm; exact w5 o (by have : o ∈ g'.objs := hm; rwa [ho] at this)
  · intro o hm; exact tk o (by have : o ∈ g'.objs := hm; rwa [ho] at this)

/-- item 3 (R32): an in-place change of the objects keeping id, zone and token keeps every invariant -/
theorem inv_regameMap (x : CS) (g' : Game) (f : GO → GO) (ho : g'.objs = x.ps.s.g.objs.map f) (hf : g'.fresh = x.ps.s.g.fresh)
    (hk : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone ∧ (f o).token = o.token) (h : Inv x) :
    Inv { x with ps := { x.ps with s := { x.ps.s with g := g' } } } := by
  obtain ⟨⟨v1, v2⟩, ⟨w4, w5, wp⟩, tk⟩ := h
  have back : ∀ o' ∈ g'.objs, ∃ o ∈ x.ps.s.g.objs, o' = f o := by
    intro o' hm; rw [ho] at hm; obtain ⟨o, h1, rfl⟩ := List.mem_map.mp hm; exact ⟨o, h1, rfl⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, wp⟩, ?_⟩
  · show ∀ o ∈ g'.objs, o.p.id < g'.fresh
    intro o' hm; obtain ⟨o, h1, rfl⟩ := back o' hm; rw [hf, (hk o).1]; exact v1 o h1
  · show (g'.objs.map (·.p.id)).Nodup
    rw [ho, List.map_map]
    have : ((·.p.id) ∘ f) = (fun o : GO => o.p.id) := funext fun o => (hk o).1
    rw [this]; exact v2
  · intro y hy hs
    obtain ⟨o, hm, hid, hz⟩ := w4 y hy hs
    exact ⟨f o, by show f o ∈ g'.objs; rw [ho]; exact List.mem_map_of_mem hm, (hk o).1.trans hid, (hk o).2.1.trans hz⟩
  · intro o' hm; obtain ⟨o, h1, rfl⟩ := back o' hm
    have := w5 o h1; rw [(hk o).2.1, (hk o).2.2]; exact this
  · intro o' hm ht; obtain ⟨o, h1, rfl⟩ := back o' hm
    rw [(hk o).2.1]; exact tk o h1 (by rw [← (hk o).2.2]; exact ht)

/-- R30: with the exhaust ledger entry (it changes no object) -/
theorem act_tail_inv (c : CS) (pl src k : Nat) (cs : List Nat) (a : Ab) (f : Nat → Nat → Nat) (p' : Mana) (h : Inv c) :
    Inv { ps := { c.ps with s := { c.ps.s with g := xPay a pl src cs (crewRec (exhMark (actG c src cs a f) pl src k a.once) src a cs), stack := (src, 2 * k + 1) :: c.ps.s.stack, eActivationX := recordActivationX c.ps.s pl src k a, eCrewMembers := recordCrewMembers c.ps.s src k a cs }, passes := 0 },
          pools := c.pools.set pl p', snow := snowAfter c pl a.mana.snowS } := by
  have h1 := act_tail_inv1 c pl src k cs a f p' h
  have ho : (crewRec (exhMark (actG c src cs a f) pl src k a.once) src a cs).objs = (actG c src cs a f).objs := by
    rw [(crewRec_objs _ _ _ _).1, exhMark_objs]
  have hf : (crewRec (exhMark (actG c src cs a f) pl src k a.once) src a cs).fresh = (actG c src cs a f).fresh := by
    rw [(crewRec_objs _ _ _ _).2.1]; cases a.once <;> rfl
  obtain ⟨fx, e, hfx⟩ := xPay_shape a pl src cs (crewRec (exhMark (actG c src cs a f) pl src k a.once) src a cs)
  exact inv_regameMap _ _ fx (by rw [e]; show List.map fx (crewRec (exhMark (actG c src cs a f) pl src k a.once) src a cs).objs = _; rw [ho]) (by rw [e]; exact hf)
    (fun o => ⟨(hfx o).1, (hfx o).2.1, (hfx o).2.2.1⟩) h1

/-- R30: what moveFirst leaves: old objects, or the moved one (in zone z, same token flag as an
object that matched the query) -/
theorem firstTo_tok (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event), firstTo q z f l = some r →
    ∀ o ∈ r.1, o ∈ l ∨ (o.zone = z ∧ ∃ x ∈ l, q x = true ∧ o.token = x.token)
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, o, ho => by
    simp only [firstTo] at h
    split at h
    · rename_i hq; cases h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact .inr ⟨rfl, x, by simp, hq, rfl⟩
      · exact .inl (by simp [ho])
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact .inl (by simp)
      · rcases firstTo_tok q z f xs r' hr' o ho with h1 | ⟨h1, y, hy, hq, ht⟩
        · exact .inl (by simp [h1])
        · exact .inr ⟨h1, y, by simp [hy], hq, ht⟩

theorem moveActivationSource_parts (g : Game) (q : GO → Bool) (z : Zone)
    (off : ∀ o, q o = true → o.zone ≠ .battlefield ∧ o.zone ≠ .phased)
    (hz : z ≠ .stack ∧ z ≠ .outside) (hv5 : Valid₅ g) (ht : TokensOnBf g) :
    Valid₅ (moveActivationSource g q z) ∧ TokensOnBf (moveActivationSource g q z) := by
  rcases moveActivationSource_cases g q z with same | moved | ⟨o, _, _, entered⟩
  · rw [same]; exact ⟨hv5, ht⟩
  · rw [moved]
    unfold moveFirst
    split
    · exact ⟨hv5, ht⟩
    · rename_i r hr
      constructor
      · intro x hx
        rcases firstTo_tok _ _ _ _ r hr x hx with old | ⟨zone, _⟩
        · exact hv5 x old
        · rw [zone]; exact ⟨fun e => (hz.1 e).elim, hz.2⟩
      · intro x hx token
        rcases firstTo_tok _ _ _ _ r hr x hx with old | ⟨_, y, hy, selected, sameToken⟩
        · exact ht x old token
        · exact ((ht y hy (sameToken ▸ token)).elim (off y selected).1 (off y selected).2).elim
  · rw [entered]
    constructor
    · intro x hx
      change x ∈ (toBf (activationEntryInput g o) o).objs at hx
      unfold toBf at hx
      simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
      rcases hx with ⟨old, _⟩ | rfl
      · exact hv5 x old
      · exact ⟨fun e => by simp at e, by simp⟩
    · intro x hx token
      change x ∈ (toBf (activationEntryInput g o) o).objs at hx
      unfold toBf at hx
      simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
      rcases hx with ⟨old, _⟩ | rfl
      · exact ht x old token
      · exact .inl rfl

theorem discSelf_parts (g : Game) (pl src : Nat) (hv5 : Valid₅ g) (ht : TokensOnBf g) :
    Valid₅ (discSelf g pl src) ∧ TokensOnBf (discSelf g pl src) := by
  unfold discSelf
  split
  · exact ⟨hv5, ht⟩
  · rename_i z resolved
    apply moveActivationSource_parts _ _ z _ (Game.sourceCostZ_allowed _ _ _ _ resolved (by decide)) hv5 ht
    intro o selected
    simp only [isZ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at selected
    rw [selected.2.2.1]
    decide

/-- R33 (b): exiling a card from a graveyard keeps the stack and token invariants -/
theorem exOne_parts (g : Game) (pl i : Nat) (hv5 : Valid₅ g) (ht : TokensOnBf g) :
    Valid₅ (moveFirst (exQ pl i) .exile g) ∧ TokensOnBf (moveFirst (exQ pl i) .exile g) := by
  unfold moveFirst; split
  · exact ⟨hv5, ht⟩
  · rename_i r hr
    constructor
    · intro o ho
      rcases firstTo_tok _ _ _ _ r hr o ho with ho | ⟨hz, x, hx, hq, htk⟩
      · exact hv5 o ho
      · rw [hz]; simp
    · intro o ho hto
      rcases firstTo_tok _ _ _ _ r hr o ho with ho | ⟨hz, x, hx, hq, htk⟩
      · exact ht o ho hto
      · exfalso
        have hxz : x.zone = .graveyard := by
          simp only [exQ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hq; exact hq.2.1.2
        rcases ht x hx (htk ▸ hto) with e | e <;> rw [hxz] at e <;> cases e

theorem winok_exOne (s : WG) (pl i : Nat) (h : WinOK s) (ht : TokensOnBf s.g) :
    WinOK { s with g := moveFirst (exQ pl i) .exile s.g } := by
  have hp := exOne_parts s.g pl i h.2.1 ht
  refine ⟨?_, hp.1, h.2.2⟩
  intro x hx hs
  obtain ⟨o, ho, hid, hz⟩ := h.1 x hx hs
  obtain ⟨o', ho', hid', hz'⟩ := keeps_first (fun o => o.p.id == i && o.zone == .graveyard && o.owner == pl) .exile s.g o ho hz
  exact ⟨o', ho', hid'.trans hid, hz'⟩

theorem exGy_inv3 (pl : Nat) : ∀ (l : List Nat) (s : WG), Valid12 s.g → WinOK s → TokensOnBf s.g →
    Valid12 (exGy pl s.g l) ∧ WinOK { s with g := exGy pl s.g l } ∧ TokensOnBf (exGy pl s.g l)
  | [], _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | i :: l, s, h1, h2, h3 =>
    exGy_inv3 pl l { s with g := moveFirst (exQ pl i) .exile s.g } (moveFirst_valid _ _ _ h1) (winok_exOne s pl i h2 h3)
      (exOne_parts s.g pl i h2.2.1 h3).2

/-- W2c: the activation cost's move of the card itself (discard from the hand, exile from the graveyard,
or none) keeps 4/5 and tokens on the battlefield (a card in a hand or graveyard is never a token) -/
theorem selfCost_parts (a : Ab) (g : Game) (pl src : Nat) (hv5 : Valid₅ g) (ht : TokensOnBf g) :
    Valid₅ (selfCost a g pl src) ∧ TokensOnBf (selfCost a g pl src) := by
  unfold selfCost; split
  · exact ⟨hv5, ht⟩
  split
  · exact ⟨hv5, ht⟩
  rename_i z resolved
  apply moveActivationSource_parts _ _ z _ (Game.sourceCostZ_allowed _ _ _ _ resolved (by unfold selfZ; split <;> simp)) hv5 ht
  intro x selected
  unfold selfQ selfP at selected
  split at selected
  · simp only [isZ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at selected
    rw [selected.2.2.1]; decide
  · split at selected
    · simp at selected
    · simp only [isZ, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at selected
      rw [selected.2.2.1]; decide

theorem handAct_inv (abil m) (c : CS) (pl src k : Nat) (h : Inv c) : Inv (handAct abil m c pl src k) := by
  rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
  · exact h
  · have hp := selfCost_parts a c.ps.s.g pl src h.2.1.2.1 h.2.2
    have valid : Valid12 (selfCost a c.ps.s.g pl src) :=
      selfCost_ind (Valid12 ·) _ _ _ _ h.1 (fun z => moveActivationSource_valid _ _ z h.1) h.1
    refine ⟨valid, ⟨?_, hp.1, h.2.1.2.2⟩, hp.2⟩
    intro x hx hs
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [isSpell] at hs
    · obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 x hx hs
      apply selfCost_ind (fun g' => ∃ y ∈ g'.objs, y.p.id = x.1 ∧ y.zone = .stack)
      · exact ⟨o, ho, hid, hz⟩
      · intro z
        rcases moveActivationSource_cases c.ps.s.g (selfQ a pl src) z with same | moved | ⟨source, mem, selected, entered⟩
        · change ∃ y ∈ (moveActivationSource _ _ _).objs, y.p.id = x.1 ∧ y.zone = .stack
          rw [same]
          exact ⟨o, ho, hid, hz⟩
        · change ∃ y ∈ (moveActivationSource _ _ _).objs, y.p.id = x.1 ∧ y.zone = .stack
          rw [moved]
          obtain ⟨y, hy, id, zone⟩ := keeps_first (selfP a pl src) z c.ps.s.g o ho hz
          exact ⟨y, hy, id.trans hid, zone⟩
        · change ∃ y ∈ (moveActivationSource _ _ _).objs, y.p.id = x.1 ∧ y.zone = .stack
          rw [entered]
          refine ⟨o, ?_, hid, hz⟩
          change o ∈ (toBf (activationEntryInput c.ps.s.g source) source).objs
          unfold toBf
          apply survive _ _ _ _ ho
          intro equal
          have sameObject := inj_of_nodup _ h.1.2 o source ho mem equal
          simp only [selfQ, Bool.and_eq_true, bne_iff_ne] at selected
          exact selected.1 (sameObject ▸ hz)
      · exact ⟨o, ho, hid, hz⟩

theorem activate_inv (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Inv c) : Inv (activate abil m c pl src k cs) :=
by
  unfold activate actBf
  split; · exact h
  split; · exact handAct_inv _ _ _ _ _ _ h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  rename_i g0 hq
  obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
  exact act_tail_inv c pl src k cs _ f _ h

end CR.GameValidStack
