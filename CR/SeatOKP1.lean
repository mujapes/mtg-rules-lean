import CR.GameLeaveAll
set_option linter.deprecated false
-- part 1 of CR.SeatOK (lines 16-297 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.SeatOK
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll


def SOK (n : Nat) (o : GO) : Prop := o.owner < n ∧ o.p.ctrl < n

def Seats (n : Nat) (g : Game) : Prop := ∀ o ∈ g.objs, o.owner < n ∧ o.p.ctrl < n

/-- `o'` descends from `o`: same owner, controller kept or handed back to the owner -/
def D (o o' : GO) : Prop := o'.owner = o.owner ∧ (o'.p.ctrl = o.p.ctrl ∨ o'.p.ctrl = o.owner)

theorem D_ok {n : Nat} {o o' : GO} (d : D o o') (h : o.owner < n ∧ o.p.ctrl < n) : o'.owner < n ∧ o'.p.ctrl < n := by
  obtain ⟨e1, e2 | e2⟩ := d
  · rw [e1, e2]; exact h
  · rw [e1, e2]; exact ⟨h.1, h.1⟩

theorem D_refl (o : GO) : D o o := ⟨rfl, Or.inl rfl⟩

theorem seats_of {n : Nat} {g g' : Game} (hd : ∀ o' ∈ g'.objs, ∃ o ∈ g.objs, D o o') (h : Seats n g) : Seats n g' := by
  intro o' ho'
  obtain ⟨o, ho, d⟩ := hd o' ho'
  exact D_ok d (h o ho)

theorem D_zctl (o : GO) (z : Zone) (o' : GO) (h1 : o'.owner = o.owner) (h2 : o'.p.ctrl = zctl o z) : D o o' := by
  refine ⟨h1, ?_⟩; unfold zctl at h2; split at h2
  · exact Or.inl h2
  · exact Or.inr h2

theorem D_holder (o : GO) (o' : GO) (h1 : o'.owner = o.owner) (h2 : o'.p.ctrl = holderOf o) : D o o' := by
  refine ⟨h1, ?_⟩; unfold holderOf at h2; split at h2
  · exact Or.inl h2
  · exact Or.inr h2

/-- removing objects by id and appending one descendant -/
theorem seats_filter_app {n : Nat} (objs : List GO) (t : Nat) (o n' : GO) (ho : o ∈ objs) (d : D o n')
    (h : ∀ x ∈ objs, x.owner < n ∧ x.p.ctrl < n) :
    ∀ x ∈ objs.filter (fun x => x.p.id != t) ++ [n'], x.owner < n ∧ x.p.ctrl < n := by
  intro x hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h x hx
  · exact D_ok d (h o ho)

theorem map_seats {n : Nat} (l : List GO) (f : GO → GO) (hf : ∀ o, o.owner < n ∧ o.p.ctrl < n → (f o).owner < n ∧ (f o).p.ctrl < n)
    (h : ∀ x ∈ l, x.owner < n ∧ x.p.ctrl < n) : ∀ x ∈ l.map f, x.owner < n ∧ x.p.ctrl < n := by
  intro x hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
  exact hf o (h o ho)

theorem onObj_seats {n : Nat} (g : Game) (i : Nat) (f : GO → GO)
    (hf : ∀ o, o.owner < n ∧ o.p.ctrl < n → (f o).owner < n ∧ (f o).p.ctrl < n) (h : Seats n g) :
    Seats n (onObj g i f) := by
  unfold onObj; intro x hx
  refine map_seats g.objs _ ?_ h x hx
  intro o ho; split
  · exact hf o ho
  · exact ho

/-- an edit that keeps owner and controller -/
theorem keepF {n : Nat} (f : GO → GO) (hf : ∀ o, (f o).owner = o.owner ∧ (f o).p.ctrl = o.p.ctrl) :
    ∀ o, o.owner < n ∧ o.p.ctrl < n → (f o).owner < n ∧ (f o).p.ctrl < n := by
  intro o h; rw [(hf o).1, (hf o).2]; exact h

/-! ## primitives -/

theorem moveBf_seats {n : Nat} (g : Game) (t : Nat) (z : Zone) (h : Seats n g) : Seats n (moveBf g t z) := by
  unfold moveBf; split
  · exact h
  · rename_i o hf
    have hm := (find_mem _ _ _ hf).1
    exact seats_filter_app g.objs t o _ hm (D_zctl o z _ (by simp) (by simp)) h


theorem crewRec_seats {n : Nat} (g : Game) (src : Nat) (a : Ab) (cs : List Nat) (h : Seats n g) : Seats n (crewRec g src a cs) := by
  exact h

theorem exhMark_seats {n : Nat} (g : Game) (pl src k : Nat) (b : Bool) (h : Seats n g) : Seats n (exhMark g pl src k b) := by
  cases b
  · exact h
  · exact h

theorem sacSelf_seats {n : Nat} (g : Game) (src : Nat) (b : Bool) (h : Seats n g) : Seats n (sacSelf g src b) := by
  intro x hx
  rcases sacSelf_mem g src b x hx with hx | ⟨o, zz, _, hx, _, hzz⟩
  · exact h x hx
  · exact moveBf_seats g src _ h x hx

theorem retBf_seats {n : Nat} (g : Game) (src : Nat) (h : Seats n g) : Seats n (retBf g src) := by
  intro x hx
  rcases retBf_mem g src x hx with hx | ⟨hx, _⟩
  · exact h x hx
  · exact moveBf_seats g src _ h x hx

theorem retAll_seats {n : Nat} : ∀ (l : List Nat) (g : Game), Seats n g → Seats n (retAll g l)
  | [], _, h => h
  | i :: l, g, h => retAll_seats l _ (retBf_seats g i h)

theorem moveTo_seats {n : Nat} (g : Game) (o : GO) (z : Zone) (ho : o ∈ g.objs) (h : Seats n g) :
    Seats n (moveTo g o z) :=
  seats_filter_app g.objs _ o _ ho (D_zctl o z _ rfl (by simp)) h

theorem toStack_seats {n : Nat} (g : Game) (o : GO) (ho : o ∈ g.objs) (h : Seats n g) : Seats n (toStack g o) :=
  seats_filter_app g.objs _ o _ ho (D_holder o _ rfl rfl) h

theorem toBf_seats {n : Nat} (g : Game) (o o0 : GO) (ho : o0 ∈ g.objs) (d : D o0 o) (h : Seats n g) :
    Seats n (toBf g o) :=
  seats_filter_app g.objs _ o0 _ ho ⟨d.1, by simp only [entCopy_ctrl, entO_ctrl]; exact d.2⟩ h

theorem firstTo_desc (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) (r : List GO × Event), firstTo q z f l = some r → ∀ o' ∈ r.1, ∃ o ∈ l, D o o'
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, o', ho' => by
    simp only [firstTo] at h
    split at h
    · cases h
      simp only [List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · exact ⟨x, by simp, D_zctl x z _ rfl rfl⟩
      · exact ⟨o', by simp [ho'], D_refl _⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · exact ⟨o', by simp, D_refl _⟩
      · obtain ⟨o, hm, d⟩ := firstTo_desc q z f xs r' hr' o' ho'
        exact ⟨o, by simp [hm], d⟩

theorem moveFirst_seats {n : Nat} (q : GO → Bool) (z : Zone) (g : Game) (h : Seats n g) : Seats n (moveFirst q z g) := by
  unfold moveFirst; split
  · exact h
  · rename_i r hr
    exact seats_of (g := g) (fun o' ho' => firstTo_desc q z g.fresh g.objs r hr o' ho') h

theorem create_seats {n : Nat} (g : Game) (p : SB.Perm) (hp : p.ctrl < n) (h : Seats n g) : Seats n (create g p) := by
  intro x hx
  simp only [create, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact ⟨hp, by simpa using hp⟩

theorem onObj_seats_attach {n : Nat} (g : Game) (a t : Nat) (h : Seats n g) : Seats n (attachG g a t) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  · exact h
  · intro x hx; exact onObj_seats g a (attachF g t) (fun _ ho => ho) h x hx

theorem onObj_seats_attachT {n : Nat} (g : Game) (a : Nat) (t : Tgt) (h : Seats n g) : Seats n (attachT g a t) := by
  rcases attachT_cases g a t with e | ⟨f, hf, e⟩ <;> rw [e]
  · exact h
  · intro x hx; exact onObj_seats g a f (fun o ho => by rw [(hf o).2.2.2.1, (hf o).2.2.2.2]; exact ho) h x hx

theorem setTap_seats {n : Nat} (g : Game) (t : Nat) (on : Bool) (h : Seats n g) : Seats n (setTap g t on) := by
  unfold setTap; split
  · exact h
  · split
    · exact h
    · intro x hx; exact onObj_seats g t _ (by exact keepF _ (fun _ => ⟨rfl, rfl⟩)) h x hx


/-- 606.4 (R26): paying a loyalty cost keeps owners and controllers -/
theorem loyG_seats {n : Nat} (g : Game) (src : Nat) (l : Option Int) (h : Seats n g) : Seats n (loyG g src l) := by
  cases l with
  | none => exact h
  | some k =>
    intro o ho
    simp only [loyG_objs, onObj, List.mem_map] at ho
    obtain ⟨x, hx, e⟩ := ho
    have := h x hx
    split at e <;> (rw [← e]; exact this)
theorem tapAll_seats {n : Nat} (g : Game) (cs : List Nat) (h : Seats n g) : Seats n (tapAll g cs) := by
  induction cs generalizing g with
  | nil => exact h
  | cons i is ih => exact ih _ (setTap_seats _ _ _ h)

theorem prim_seats {n : Nat} (src : Nat) (g : Game) (q : Prim) (h : Seats n g) : Seats n (prim src g q) := by
  cases q <;> simp only [prim] <;> (try split) <;>
    first
    | exact h
    | (intro x hx; exact onObj_seats g _ _ (by exact keepF _ (fun _ => ⟨rfl, rfl⟩)) h x hx)
    | (intro x hx; exact onObj_seats g _ _ (by exact keepF _ (fun o => ⟨rfl, by show (hit _ o.p).ctrl = o.p.ctrl; unfold hit; split <;> rfl⟩)) h x hx)

theorem runPrims_seats {n : Nat} (src : Nat) : ∀ (ps : List Prim) (g : Game), Seats n g → Seats n (runPrims src g ps)
  | [], _, h => h
  | q :: qs, g, h => runPrims_seats src qs (prim src g q) (prim_seats src g q h)

theorem primR_seats {n : Nat} (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) (h : Seats n g) :
    Seats n (primR pick rs src g q) := by
  unfold primR; split
  · exact h
  · exact prim_seats src g _ h

theorem runPrimsR_seats {n : Nat} (pick) (rs : List (Rep Prim)) (src : Nat) :
    ∀ (ps : List Prim) (g : Game), Seats n g → Seats n (runPrimsR pick rs src g ps)
  | [], _, h => h
  | q :: qs, g, h => by
    simp only [runPrimsR, List.foldl_cons]
    exact runPrimsR_seats pick rs src qs (primR pick rs src g q) (primR_seats pick rs src g q h)

theorem dmgFold_seats {n : Nat} (X : RCtx) (g0 : Game) :
    ∀ (l : List (Nat × Tgt × Nat)) (g : Game), Seats n g →
      Seats n (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0 (srcOf g0 a.1)) a.1 h (toPrim a)) g)
  | [], _, h => h
  | a :: l, g, h => by
    simp only [List.foldl_cons]
    exact dmgFold_seats X g0 l _ (primR_seats _ _ _ g _ h)

/-! ## SBAs (704): deaths hand control back to the owner, nothing else changes either -/

theorem fixP_ctrl (V : SB.G) (p : SB.Perm) : (SB.fixP V p).ctrl = p.ctrl := by
  unfold SB.fixP; split <;> (try split) <;> rfl

theorem act_D (V : SB.G) (o o' : GO) (h : Gm.act V o = some o') : D o o' := by
  unfold Gm.act at h
  by_cases hb : onBf o = true
  · rw [if_pos hb] at h
    by_cases hd : SB.dies V o.p = true
    · rw [if_pos hd] at h
      by_cases h1 : (V.dout o.p.id == 1 && dmgOnly V o) = true
      · rw [if_pos h1] at h; cases h; exact ⟨rfl, Or.inl rfl⟩
      rw [if_neg h1] at h
      by_cases h2 : (V.dout o.p.id == 2 && dmgOnly V o) = true
      · rw [if_pos h2] at h; cases h; exact ⟨rfl, Or.inl rfl⟩
      rw [if_neg h2] at h
      by_cases h3 : (V.dout o.p.id == 3 && dmgOnly V o && o.p.ctrs.contains SB.CK.shield) = true
      · rw [if_pos h3] at h; cases h; exact ⟨rfl, Or.inl rfl⟩
      rw [if_neg h3] at h; cases h; exact ⟨rfl, Or.inr (by simp)⟩
    · rw [if_neg hd] at h; cases h; exact ⟨rfl, Or.inl (fixP_ctrl V o.p)⟩
  · rw [if_neg hb] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, Or.inr (by simp)⟩
      · cases h; exact D_refl o

theorem run_desc (V : SB.G) : ∀ (f : Nat) (l : List GO), ∀ o' ∈ (run V f l).1, ∃ o ∈ l, D o o'
  | _, [], o', h => by simp [run] at h
  | f, x :: xs, o', h => by
    simp only [run] at h
    cases ha : Gm.act V x with
    | none =>
      simp only [ha] at h
      obtain ⟨o, hm, d⟩ := run_desc V f xs o' h
      exact ⟨o, by simp [hm], d⟩
    | some x' =>
      simp only [ha] at h
      split at h
      · simp only [List.mem_cons] at h; rcases h with rfl | h
        · exact ⟨x, by simp, act_D V x _ ha⟩
        · obtain ⟨o, hm, d⟩ := run_desc V f xs o' h
          exact ⟨o, by simp [hm], d⟩
      · simp only [List.mem_cons] at h; rcases h with rfl | h
        · have d := act_D V x x' ha; exact ⟨x, by simp, d.1, d.2⟩
        · obtain ⟨o, hm, d⟩ := run_desc V (f+1) xs o' h
          exact ⟨o, by simp [hm], d⟩

theorem step_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (Gm.step g) := by
  unfold Gm.step; split
  · apply seats_of (g := g) _ h
    intro o ho
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp ho
    exact run_desc _ _ _ old hOld
  · exact h

/-! ## the effect language: only token creation and gaining control name a player -/

/-- every player an effect hands an object to is a seat -/
def _root_.CR.GameValid.EffI.seatOK (n : Nat) : EffI → Prop
  | .token p => p.ctrl < n
  | .tokenOf pk => ∀ g p, pk g = some p → p.ctrl < n
  | .offerCopy player _ => player < n
  | .prepareCopy _ _ => True
  | .emblem pl => pl < n
  | .control _ pl => pl < n
  | .fromOut pl _ _ => pl < n
  | .under e pl => e.seatOK n ∧ pl < n
  | .bind e k => e.seatOK n ∧ ∀ m, (k m).seatOK n
  | .seq a b => a.seatOK n ∧ b.seatOK n
  | .choose _ _ _ _ _ _ o => ∀ i, (o i).seatOK n
  | .look r k => ∀ i, (k i).seatOK n
  | .lookToken r k => ∀ g, (k (r g)).seatOK n
  | _ => True

theorem mvBf_seats {n : Nat} (g : Game) (t : Nat) (h : Seats n g) : Seats n (mvBf g t) := by
  have h0 : Seats n (mvBf0 g t) := moveFirst_seats _ _ g h
  intro o ho
  obtain ⟨y, hy, e⟩ := mvBf_mem g t o ho
  rcases e with e | e <;> rw [e]
  · exact h0 y hy
  · simpa using h0 y hy

theorem entZ_seats {n : Nat} (z : Zone) (g0 g : Game) (h : Seats n g) : Seats n (entZ z g0 g) := by
  intro o ho
  obtain ⟨y, hy, e⟩ := entZ_mem z g0 g o ho
  rcases e with e | e <;> rw [e]
  · exact h y hy
  · simpa using h y hy

theorem hitR_ctrl (w d : Bool) (k : Nat) (p : SB.Perm) : (hitR w d k p).ctrl = p.ctrl := by
  unfold hitR hurtR; split
  · rfl
  · split <;> split <;> rfl

theorem toxG_seats {n : Nat} (sp : SB.Perm) (pl : Nat) (c : Bool) (g : Game) (h : Seats n g) : Seats n (toxG sp pl c g) := by
  unfold toxG; split
  · dsimp only
    split
    · unfold ReplGame.wbG; split <;> exact h
    · exact fun x hx => h x hx
  · exact h

theorem gainFromDamage_seats {n : Nat} (src : Nat) (g : Game) (pl k : Nat)
    (h : Seats n g) : Seats n (gainFromDamage src g pl k) := by
  intro o ho
  rw [gainFromDamage_objs] at ho
  exact h o ho

theorem damagePlayer_seats {n : Nat} (src : Nat) (g : Game) (pl k : Nat) (cmb : Bool)
    (h : Seats n g) : Seats n (damagePlayer src g pl k cmb) := by
  intro o ho
  rw [damagePlayer_objs] at ho
  exact h o ho

theorem primD_seats {n : Nat} (sp : SB.Perm) (src : Nat) (g : Game) (q : Prim) (h : Seats n g) :
    Seats n (primD sp src g q) := by
  cases q with
  | dmg t k =>
    simp only [primD]; split
    · exact h
    · have h1 : Seats n (onObj g t fun o => { o with p := hitR (witherish sp) (sp.has SB.Flag.deathtouch) k o.p }) :=
        onObj_seats g t _ (keepF _ (fun o => ⟨rfl, hitR_ctrl _ _ _ _⟩)) h
      split
      · exact gainFromDamage_seats _ _ _ _ (fun x hx => h1 x hx)
      · exact fun x hx => h1 x hx
  | dmgPl pl k c =>
    simp only [primD]; split
    · exact h
    · have h1 : Seats n (if sp.has Flag.infect then
          (infectDamagePlayer src g pl k c)
          else damagePlayer src g pl k c) := by
        split
        · unfold infectDamagePlayer; split
          · simp only [infectDamageWithoutPoison, ReplGame.wbG]
            split <;> exact fun x hx => h x hx
          · exact fun x hx => h x hx
        · exact damagePlayer_seats _ _ _ _ _ h
      have h2 := toxG_seats sp pl c _ h1
      split
      · exact gainFromDamage_seats _ _ _ _ h2
      · exact h2
  | _ => exact prim_seats _ _ _ h

theorem primsK_seats {n : Nat} (sp : SB.Perm) (src : Nat) : ∀ (ps : List Prim) (g : Game), Seats n g → Seats n (ps.foldl (primD sp src) g)
  | [], _, h => h
  | q :: ps, g, h => primsK_seats sp src ps _ (primD_seats sp src g q h)

theorem EffI.run_seats {n : Nat} : ∀ (e : EffI) (g : Game), e.seatOK n → Seats n g → Seats n (e.run g)
  | .prims src ps, g, _, h => runPrims_seats src ps g h
  | .primsK src ps, g, _, h => primsK_seats (srcOf g src) src ps g h
  | .leave t z, g, _, h => by simp only [EffI.run]; split; exact h; exact moveBf_seats g t z h
  | .token p, g, he, h => create_seats g p he h
  | .tokenOf pk, g, he, h => by simp only [EffI.run]; split; rename_i p hp; exact create_seats g p (he g p hp) h; exact h
  | .prepareCopy source profile, g, _, h => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨original, inset, old, same⟩
      · simpa only [EffI.run, same] using h
      · intro o member
        simp only [EffI.run, same, List.mem_append, List.mem_singleton] at member
        rcases member with member | rfl
        · exact h o member
        · exact ⟨(h original old).2, (h original old).2⟩
  | .offerCopy player source, g, seat, h => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨original, _, same⟩
      · simpa only [EffI.run, same] using h
      · intro o member
        simp only [EffI.run, same, List.mem_append, List.mem_singleton] at member
        rcases member with old | rfl
        · exact h o old
        · exact ⟨seat, seat⟩
  | .emblem pl, g, he, h => by
      intro x hx
      simp only [EffI.run, emblemG, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h x hx
      · have he' : pl < n := he; exact ⟨by simpa [emblemNew] using he', by simpa [emblemNew] using he'⟩
  | .first q z, g, _, h => by simp only [EffI.run]; split; exact h; exact entZ_seats _ _ _ (moveFirst_seats _ z g h)
  | .draw pl, g, _, h => by simp only [EffI.run]; split; exact h; split; exact moveFirst_seats _ _ g h; exact h
  | .move t z, g, _, h => by simp only [EffI.run]; split; exact h; exact entZ_seats _ _ _ (moveFirst_seats _ z g h)
  | .tap t on, g, _, h => setTap_seats g t on h
  | .desig t d on, g, _, h => onObj_seats g t _ (keepF _ (fun o => ⟨rfl, desF_ctrl d on o.p⟩)) h
  | .destroy t rz, g, _, h => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact h
      · exact onObj_seats g t _ (keepF _ (fun _ => ⟨rfl, rfl⟩)) h
      · exact moveBf_seats g t z h
  | .sacrifice t rz, g, _, h => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact h
      · exact moveBf_seats g t z h
  | .attach a t, g, _, h => onObj_seats_attach g a t h
  | .attachP a q, g, _, h => by
      show Seats n (attachPG g a q)
      rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact h
      · intro x hx; exact onObj_seats g a (attachPF g q) (fun _ ho => ho) h x hx
  | .putOnto t h, g, _, hs => by
      show Seats n (putOnto g t h)
      rcases putOnto_cases g t h with e | e | e <;> rw [e]
      · exact hs
      · exact mvBf_seats g t hs
      · exact onObj_seats_attach _ _ _ (mvBf_seats g t hs)
  | .putOntoC t, g, _, hs => by
      show Seats n (putOnto g t (pickHost g t))
      rcases putOnto_cases g t (pickHost g t) with e | e | e <;> rw [e]
      · exact hs
      · exact mvBf_seats g t hs
      · exact onObj_seats_attach _ _ _ (mvBf_seats g t hs)
  | .typeC _ _ _ _ _ _ _ _, g, _, h => h
  | .joinAtk _ _ _, g, _, h => h
  | .fromOut pl q z, g, he, h => by
      show Seats n (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
      · exact h
      · intro x hx
        simp only [finishOutsideEntry, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h x hx
        · exact ⟨he, he⟩
  | .book f hf, g, _, h => by intro o ho; simp only [EffI.run, (hf g).1] at ho; exact h o ho
  | .lose _, _, _, h => h
  | .gen f b hh _, g, _, h => by
      intro o' ho; obtain ⟨o, hm, rfl⟩ := genRun_mem f b g o' ho
      rw [(hh g o).2.2.2.1, (hh g o).2.2.2.2]; exact h o hm
  | .delay _ _ _ _ _, g, _, h => h
  | .animate t, g, _, h => by
      intro x hx; exact onObj_seats g t _ (by exact keepF _ (fun o => ⟨(animF_keep o).2.1, (animF_keep o).1⟩)) h x hx
  | .control t pl, g, he, h => by
      simp only [EffI.run]; split; exact h
      intro x hx
      refine onObj_seats g t _ ?_ h x hx
      intro o ho
      refine ⟨ho.1, ?_⟩
      show (gainCtl _ pl).ctrl < n
      unfold gainCtl; split
      · exact ho.2
      · exact he
  | .under e pl, g, he, h => by
      simp only [EffI.run]; split; exact h
      intro x hx
      refine onObj_seats _ g.fresh _ ?_ (EffI.run_seats e g he.1 h) x hx
      intro o ho
      refine ⟨ho.1, ?_⟩
      show (gainCtl o.p pl).ctrl < n
      unfold gainCtl; split
      · exact ho.2
      · exact he.2
  | .bind e k, g, he, h => EffI.run_seats (k g.fresh) _ (he.2 _) (EffI.run_seats e g he.1 h)
  | .seq a b, g, he, h => EffI.run_seats b _ he.2 (EffI.run_seats a g he.1 h)
  | .bottom pl q, g, _, h => by
      intro o mem
      obtain ⟨old, present, _, _, owner, ctl, _⟩ := commitReorder_member _ _ _ _ (botObjs_perm g pl q) mem
      simpa only [owner, ctl] using h old present
  | .arrange pl q tp k depth, g, _, h => by
      intro o mem
      obtain ⟨old, present, _, _, owner, ctl, _⟩ := commitReorder_member _ _ _ _ (arrObjs_perm g pl (q g) tp (k g) depth) mem
      simpa only [owner, ctl] using h old present
  | .choose pl k imp d n f o, g, he, h => EffI.run_seats (o (pickC g pl k imp d n f)) g (he _) h
  | .look r k, g, he, h => EffI.run_seats (k (r g)) g (he _) h
  | .lookToken r k, g, he, h => EffI.run_seats (k (r g)) g (he _) h

end CR.SeatOK
