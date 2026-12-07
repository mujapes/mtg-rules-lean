import CR.GameLeaveAll
set_option linter.deprecated false
/-!
# Every object's owner and controller is a real seat (108.3, 110.2)

`Seats n g`: every object in every zone has owner < n and controller < n. New owner/controller
values only enter through effects that name a player (701.7a token creation under a player,
gain control), so the effect language gets a side condition `EffI.seatOK n` (those players
are seats). Zone moves pick the object's own controller or owner (Game.zctl, holderOf),
SBA deaths and 800.4a hand control back to the owner, copies keep the original's: all
preserved without any hypothesis. Proven for every primitive, then the whole loop:
cplay (CMove), fcrun (the turn flow), grun and lrun (players leaving).
-/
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
    exact seats_filter_app g.objs t o _ hm (D_zctl o z _ rfl rfl) h

theorem moveTo_seats {n : Nat} (g : Game) (o : GO) (z : Zone) (ho : o ∈ g.objs) (h : Seats n g) :
    Seats n (moveTo g o z) :=
  seats_filter_app g.objs _ o _ ho (D_zctl o z _ rfl (by simp)) h

theorem toStack_seats {n : Nat} (g : Game) (o : GO) (ho : o ∈ g.objs) (h : Seats n g) : Seats n (toStack g o) :=
  seats_filter_app g.objs _ o _ ho (D_holder o _ rfl rfl) h

theorem toBf_seats {n : Nat} (g : Game) (o o0 : GO) (ho : o0 ∈ g.objs) (d : D o0 o) (h : Seats n g) :
    Seats n (toBf g o) :=
  seats_filter_app g.objs _ o0 _ ho ⟨d.1, d.2⟩ h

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

theorem tapAll_seats {n : Nat} (g : Game) (cs : List Nat) (h : Seats n g) : Seats n (tapAll g cs) := by
  induction cs generalizing g with
  | nil => exact h
  | cons i is ih => exact ih _ (setTap_seats _ _ _ h)

theorem prim_seats {n : Nat} (src : Nat) (g : Game) (q : Prim) (h : Seats n g) : Seats n (prim src g q) := by
  cases q <;> simp only [prim] <;> (try split) <;>
    first
    | exact h
    | (intro x hx; exact onObj_seats g _ _ (by exact keepF _ (fun _ => ⟨rfl, rfl⟩)) h x hx)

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
      Seats n (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0) a.1 h (toPrim a)) g)
  | [], _, h => h
  | a :: l, g, h => by
    simp only [List.foldl_cons]
    exact dmgFold_seats X g0 l _ (primR_seats _ _ _ g _ h)

/-! ## SBAs (704): deaths hand control back to the owner, nothing else changes either -/

theorem fixP_ctrl (V : SB.G) (p : SB.Perm) : (SB.fixP V p).ctrl = p.ctrl := by
  unfold SB.fixP; split <;> (try split) <;> rfl

theorem act_D (V : SB.G) (o o' : GO) (h : Gm.act V o = some o') : D o o' := by
  unfold Gm.act at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, Or.inr rfl⟩
    · cases h; exact ⟨rfl, Or.inl (fixP_ctrl V o.p)⟩
  · split at h
    · cases h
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
  · exact seats_of (g := g) (fun o' ho' => run_desc _ _ _ o' ho') h
  · exact h

/-! ## the effect language: only token creation and gaining control name a player -/

/-- every player an effect hands an object to is a seat -/
def _root_.CR.GameValid.EffI.seatOK (n : Nat) : EffI → Prop
  | .token p => p.ctrl < n
  | .control _ pl => pl < n
  | .fromOut pl _ _ => pl < n
  | .under e pl => e.seatOK n ∧ pl < n
  | .bind e k => e.seatOK n ∧ ∀ m, (k m).seatOK n
  | .seq a b => a.seatOK n ∧ b.seatOK n
  | .choose _ _ _ _ _ _ o => ∀ i, (o i).seatOK n
  | _ => True

theorem EffI.run_seats {n : Nat} : ∀ (e : EffI) (g : Game), e.seatOK n → Seats n g → Seats n (e.run g)
  | .prims src ps, g, _, h => runPrims_seats src ps g h
  | .leave t z, g, _, h => by simp only [EffI.run]; split; exact h; exact moveBf_seats g t z h
  | .token p, g, he, h => create_seats g p he h
  | .first q z, g, _, h => by simp only [EffI.run]; split; exact h; exact moveFirst_seats _ z g h
  | .move t z, g, _, h => by simp only [EffI.run]; split; exact h; exact moveFirst_seats _ z g h
  | .tap t on, g, _, h => setTap_seats g t on h
  | .desig t d on, g, _, h => onObj_seats g t _ (keepF _ (fun o => ⟨rfl, desF_ctrl d on o.p⟩)) h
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
      · exact moveFirst_seats _ _ g hs
      · exact onObj_seats_attach _ _ _ (moveFirst_seats _ _ g hs)
  | .putOntoC t, g, _, hs => by
      show Seats n (putOnto g t (pickHost g t))
      rcases putOnto_cases g t (pickHost g t) with e | e | e <;> rw [e]
      · exact hs
      · exact moveFirst_seats _ _ g hs
      · exact onObj_seats_attach _ _ _ (moveFirst_seats _ _ g hs)
  | .typeC _ _ _ _ _ _ _ _, g, _, h => h
  | .joinAtk _ _ _, g, _, h => h
  | .fromOut pl q z, g, he, h => by
      show Seats n (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
      · exact h
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h x hx
        · exact ⟨he, he⟩
  | .book f hf, g, _, h => by intro o ho; simp only [EffI.run, (hf g).1] at ho; exact h o ho
  | .delay _ _ _ _ _, g, _, h => h
  | .animate t, g, _, h => by
      intro x hx; exact onObj_seats g t _ (by exact keepF _ (fun o => ⟨(animF_keep o).2.1, (animF_keep o).1⟩)) h x hx
  | .control t pl, g, he, h => by
      intro x hx
      refine onObj_seats g t _ ?_ h x hx
      intro o ho
      refine ⟨ho.1, ?_⟩
      show (gainCtl _ pl).ctrl < n
      unfold gainCtl; split
      · exact ho.2
      · exact he
  | .under e pl, g, he, h => by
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
  | .bottom pl q, g, _, h => fun o ho => h o ((botObjs_mem g pl q o).mp ho)
  | .choose pl k imp d n f o, g, he, h => EffI.run_seats (o (pickC g pl k imp d n f)) g (he _) h

/-- 608.2b masking only drops instructions -/
theorem EffI.mask_seatOK {n : Nat} (ok okP : Nat → Bool) : ∀ (e : EffI), e.seatOK n → (e.mask ok okP).seatOK n
  | .prims _ _, _ => trivial
  | .leave t z, _ => by unfold EffI.mask; split <;> trivial
  | .token _, he => he
  | .first _ _, _ => trivial
  | .move t z, _ => by unfold EffI.mask; split <;> trivial
  | .tap t on, _ => by unfold EffI.mask; split <;> trivial
  | .desig t d on, _ => by unfold EffI.mask; split <;> trivial
  | .attach a t, _ => by unfold EffI.mask; split <;> trivial
  | .attachP a q, _ => by unfold EffI.mask; split <;> trivial
  | .putOnto t h, _ => by unfold EffI.mask; split <;> trivial
  | .putOntoC _, _ => trivial
  | .fromOut _ _ _, he => he
  | .control t pl, he => by unfold EffI.mask; split; exact he; trivial
  | .animate t, _ => by unfold EffI.mask; split <;> trivial
  | .typeC _ _ _ _ _ _ _ _, _ => by unfold EffI.mask; split <;> trivial
  | .joinAtk _ _ _, _ => by unfold EffI.mask; split <;> trivial
  | .book _ _, _ => trivial
  | .delay _ _ _ _ _, _ => trivial
  | .under e _, he => ⟨EffI.mask_seatOK ok okP e he.1, he.2⟩
  | .bind e k, he => ⟨EffI.mask_seatOK ok okP e he.1, fun m => EffI.mask_seatOK ok okP (k m) (he.2 m)⟩
  | .seq a b, he => ⟨EffI.mask_seatOK ok okP a he.1, EffI.mask_seatOK ok okP b he.2⟩
  | .bottom _ _, he => he
  | .choose _ _ _ _ _ _ o, he => fun i => EffI.mask_seatOK ok okP (o i) (he i)

/-! ## the SBA/trigger window, resolution, priority -/

theorem wstep_seats {n : Nat} (abil) (s : WG) (h : Seats n s.g) : Seats n (wstep abil s).g := by
  unfold wstep; split
  · exact step_seats s.g h
  · exact h

theorem setPT_seats {n : Nat} (pt) (g : Game) (h : Seats n g) : Seats n (setPT pt g) := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt g o ho
  exact h x hx

theorem setTY_seats {n : Nat} (tf ty) (g : Game) (h : Seats n g) : Seats n (setTY tf ty g) := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := mem_setTY tf ty g o ho
  exact h x hx

theorem window_seats {n : Nat} (abil) (k active : Nat) (s : WG) (h : Seats n s.g) :
    Seats n (window (wsys abil) k active s).g := by
  unfold window
  exact setPT_seats _ _ (setTY_seats _ _ _ (sbaFix_pres (wsys abil).toSBASys (fun s => Seats n s.g)
    (fun s hs => wstepL_pres abil (fun s => Seats n s.g) (fun s h => setPT_seats s.pt s.g h)
      (fun s h => setTY_seats s.tyOf s.ty s.g h)
      (fun s h => wstep_seats abil s h) s hs) s h))

theorem resolveTop_seats {n : Nat} (abil) (eff : (Nat × Nat) → WG → WG)
    (hE : ∀ x s, Seats n s.g → Seats n (eff x s).g) (k active : Nat) (s : WG) (h : Seats n s.g) :
    Seats n (resolveTop abil eff k active s).g := by
  unfold resolveTop; split
  · exact h
  · exact window_seats abil k active _ (hE _ _ h)

theorem gpass_seats {n : Nat} (t abil) (eff : (Nat × Nat) → WG → WG)
    (hE : ∀ x s, Seats n s.g → Seats n (eff x s).g) (p : PS) (h : Seats n p.s.g) :
    Seats n (gpass t abil eff p).s.g := by
  unfold gpass; split
  · exact h
  · split
    · exact h
    · exact resolveTop_seats abil eff hE _ _ _ h

theorem leaveStack_seats {n : Nat} (s : WG) (t : Nat) (z : Zone) (h : Seats n s.g) : Seats n (leaveStack s t z).g := by
  unfold leaveStack moveStackObj; split
  · exact h
  · rename_i o hf
    exact seats_filter_app s.g.objs t o _ (List.mem_of_find?_eq_some hf) (D_zctl o z _ rfl (by simp)) h

/-- 707.10 in the loop: the copy gets the copier as owner and controller (a seated player) -/
theorem copyWG_seats {n : Nat} (s : WG) (t : Nat) (c : Option Nat) (hc : ∀ v, c = some v → v < n)
    (h : Seats n s.g) : Seats n (copyWG s t c).g := by
  unfold copyWG; split
  · exact h
  · rename_i o hf
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h x hx
    · have ho := h o (List.mem_of_find?_eq_some hf)
      cases hcv : c with
      | none => simpa [hcv] using ho
      | some v => have := hc v hcv; simp [hcv, this]

theorem ctlOf_seat {n : Nat} (g : Game) (i : Nat) (h : Seats n g) : ∀ v, ctlOf g i = some v → v < n := by
  intro v hv
  simp only [ctlOf, Option.map_eq_some_iff] at hv
  obtain ⟨o, ho, rfl⟩ := hv
  exact (h o (List.mem_of_find?_eq_some ho)).2

theorem effOf_seats {n : Nat} (tbl : (Nat × Nat) → EffI) (hT : ∀ y, (tbl y).seatOK n) (x) (s : WG)
    (h : Seats n s.g) : Seats n (effOf tbl x s).g :=
  EffI.run_seats (tbl x) s.g (hT x) h

theorem effC_seats {n : Nat} (tbl : (Nat × Nat) → EffI × Option Nat) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG)
    (h : Seats n s.g) : Seats n (effC tbl x s).g := by
  have h1 := effOf_seats (fun y => (tbl y).1) hT x s h
  unfold effC; split
  · exact h1
  · exact leaveStack_seats _ _ _ h1

theorem effCC_seats {n : Nat} (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (hT : ∀ y, (tbl y).1.seatOK n)
    (x) (s : WG) (h : Seats n s.g) : Seats n (effCC tbl x s).g := by
  have h1 := effC_seats (fun y => ((tbl y).1, (tbl y).2.1)) hT x s h
  unfold effCC; split
  · exact h1
  · exact copyWG_seats _ _ _ (ctlOf_seat _ _ h1) h1

theorem effF_seats {n : Nat} (tbl dest) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG) (h : Seats n s.g) :
    Seats n (effF tbl dest x s).g := by
  have h1 := effCC_seats tbl hT x s h
  unfold effF; split
  · exact leaveStack_seats _ _ _ h1
  · exact h1

theorem effT0_seats {n : Nat} (tbl dest tgt legal) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG) (h : Seats n s.g) :
    Seats n (effT0 tbl dest tgt legal x s).g := by
  unfold effT0; split
  · split
    · exact h
    · split
      · exact leaveStack_seats _ _ _ h
      · rw [eraseU_g]; exact h
  split
  · have h1 := effF_seats (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest (fun y => EffI.mask_seatOK _ _ _ (EffI.mask_seatOK _ _ _ (hT y))) x s h
    rcases auraRes_cases (tgt x) (legalG legal s.g x.1) x (effF (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest x s) with e | ⟨a, t, e⟩ <;> rw [e]
    · exact h1
    · exact onObj_seats_attachT _ a t h1
  · split
    · exact leaveStack_seats _ _ _ h
    · exact h

/-! ## player moves -/


theorem effT_seats {n : Nat} (tbl dest tgt legal) (hT : ∀ y, (tbl y).1.seatOK n) (x) (s : WG) (h : Seats n s.g) :
    Seats n (effT tbl dest tgt legal x s).g :=
  effT0_seats tbl dest (tgtE s tgt) legal hT x s h

theorem cast_seats {n : Nat} (cost sorc mp) (c : CS) (pl i : Nat) (h : Seats n c.ps.s.g) :
    Seats n (Gm.cast cost sorc mp c pl i).ps.s.g := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  rename_i o ho
  have hm := (findCast_spec _ _ _ _ ho).1
  split; · exact h
  split; · exact h
  exact toStack_seats _ o hm h

theorem activate_seats {n : Nat} (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Seats n c.ps.s.g) :
    Seats n (activate abil m c pl src k cs).ps.s.g := by
  unfold activate
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only; split
  · exact tapAll_seats _ _ (setTap_seats _ _ _ h)
  · exact tapAll_seats _ _ h

theorem activateMana_seats {n : Nat} (mab paying) (c : CS) (pl src k : Nat) (h : Seats n c.ps.s.g) :
    Seats n (activateMana mab paying c pl src k).ps.s.g := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only; split
  · exact setTap_seats _ _ _ h
  · exact h

/-- the card pool names only seats -/
def RulesOK (n : Nat) (R : Rules) : Prop := (∀ x, (R.eff x).seatOK n) ∧ (∀ k m x a, (R.effMX k m x a).seatOK n) ∧
  (∀ k m x a d, (R.effDv k m x a d).seatOK n) ∧ ∀ ap np k e, e.seatOK n → (R.effCtx ap np k e).seatOK n

theorem move_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (m : Move) (c : CS) (h : Seats n c.ps.s.g) :
    Seats n (m.apply R c).ps.s.g := by
  cases m with
  | cast pl i => exact cast_seats _ _ _ c pl i h
  | act pl src k cs => exact activate_seats _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_seats _ _ c pl src k h
  | pass => exact gpass_seats _ _ _ (fun x s hs => effOf_seats R.eff hR.1 x s hs) c.ps h

theorem tmove_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (m : TMove) (c : CS) (h : Seats n c.ps.s.g) :
    Seats n (m.apply R c).ps.s.g := by
  cases m with
  | base m => exact move_seats R hR m c h
  | untap ap =>
    intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold untapGO; split <;> simp)) h x hx
  | cleanup =>
    intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold clearGO; split <;> simp)) h x hx
  | attack ap as =>
    intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold attackF; dsimp only; split <;> simp)) h x hx
  | damage ds asg => exact runPrims_seats 0 _ _ h
  | check k active => exact window_seats R.abil k active _ h

/-- payment effects never give anything to a new player (seatOK holds for each) -/
theorem payE_seatOK {n pl : Nat} {e : EffI} (h : PayE pl e) : e.seatOK n := by
  rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial

theorem tokGone_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (tokGone g) := fun o ho => h o (tokGone_sub g o ho)

theorem wardPay_seats {n : Nat} (R : Rules) (c : CS) (h : Seats n c.ps.s.g) : Seats n (wardPay R c).ps.s.g := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, pl, g', _, _, hc, e⟩ <;> rw [e]
  · exact h
  · exact tokGone_seats _ (hc.pres (Seats n) (fun e g he hg => EffI.run_seats e g (payE_seatOK he) hg) h)

theorem tmoveT_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (ctr cpy dest tgt legal) (m : TMove) (c : CS)
    (h : Seats n c.ps.s.g) : Seats n (m.applyT R ctr cpy dest tgt legal c).ps.s.g := by
  unfold TMove.applyT; split
  · exact gpass_seats _ _ _ (fun x s hs => effT_seats _ dest tgt legal (fun y => hR.1 y) x s hs) _ (wardPay_seats R c h)
  · exact tmove_seats R hR _ c h

theorem tplayT_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), Seats n c.ps.s.g → Seats n (tplayT R ctr cpy dest tgt legal ms c).ps.s.g
  | [], _, h => h
  | m :: ms, c, h => tplayT_seats R hR ctr cpy dest tgt legal ms _ (tmoveT_seats R hR ctr cpy dest tgt legal m c h)

/-! ## the combat loop (CMove) with draw replacements -/

/-- 614.11 draw replacements name only seats -/
def RCtxOK (n : Nat) (X : RCtx) : Prop := ∀ g ap e, X.drawR g ap = some e → e.seatOK n

theorem drawG_seats {n : Nat} (ap : Nat) (g : Game) (h : Seats n g) : Seats n (drawG ap g) := by
  unfold drawG; split
  · exact h
  · rename_i r hr
    rw [drawL_eq] at hr
    exact seats_of (g := g) (fun o' ho' => firstTo_desc _ _ _ _ r hr o' ho') h

theorem drawC_seats {n : Nat} (X : RCtx) (hX : RCtxOK n X) (ap : Nat) (g : Game) (h : Seats n g) :
    Seats n (drawC X ap g) := by
  unfold drawC; split
  · rename_i e he; exact EffI.run_seats e g (hX g ap e he) h
  · exact drawG_seats ap g h

theorem cmove_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal)
    (m : CMove) (s : CC) (h : Seats n s.c.ps.s.g) : Seats n (m.apply R ctr cpy dest tgt legal X s).c.ps.s.g := by
  show Seats n (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s.g
  cases m with
  | t m =>
    have := tmoveT_seats R hR ctr cpy dest tgt legal m s.c h
    cases m <;> exact this
  | block dp B => exact h
  | protect _ _ _ => simp only [CMove.apply0]; split <;> exact h
  | band _ _ => exact h
  | attackAt ap as =>
    simp only [CMove.apply0]
    exact tmoveT_seats R hR ctr cpy dest tgt legal (.attack ap _) s.c h
  | draw ap =>
    exact window_seats R.abil _ _ _ (drawC_seats X hX ap _ h)
  | fight dp asg =>
    simp only [CMove.apply0]; split
    · exact dmgFold_seats X _ _ _ h
    · exact h

/-- THEOREM: in the whole combat loop (casting, abilities, priority, resolution with targets,
counters, copies, replacements, turn steps, draws, attacks, blocks, damage, SBAs), every
object's owner and controller stays a seat, as long as the card pool and the draw
replacements only hand objects to seats -/
theorem cplay_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), Seats n s.c.ps.s.g → Seats n (cplay R ctr cpy dest tgt legal X ms s).c.ps.s.g
  | [], _, h => h
  | m :: ms, s, h => cplay_seats R hR X hX ctr cpy dest tgt legal ms _ (cmove_seats R hR X hX ctr cpy dest tgt legal m s h)

/-! ## the rules' own turn flow (FC): turn-based actions, land drops, 117.5 settling -/

theorem enter_seats {n : Nat} (p : TurnPos) (g : Game) (h : Seats n g) : Seats n (enter p g) := by
  unfold enter; split
  · intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold untapGO; split <;> simp)) h x hx
  · exact drawG_seats _ _ h
  · intro x hx
    exact map_seats _ _ (by exact keepF _ (fun o => by unfold clearGO; split <;> simp)) h x hx
  · exact h

theorem entW_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (p : TurnPos) (s : WG) (h : Seats n s.g) :
    Seats n (entW R X p s).g := by
  show Seats n (entW0 R X p s).g
  unfold entW0; split
  · exact window_seats R.abil _ _ _ (drawC_seats X hX p.active s.g h)
  · split
    · exact h
    · exact enter_seats p s.g h

theorem advStepX_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (a : Bool) (fs : FS) (h : Seats n fs.ps.s.g) :
    Seats n (advStepX R X a fs).ps.s.g := by
  unfold advStepX; dsimp only
  by_cases hk : R.skips (pnext R a fs) = true
  · simp only [hk, ite_true]; exact h
  · simp only [hk]; exact entW_seats R X hX _ _ h

theorem settleC_seats {n : Nat} (R : Rules) (c : CS) (h : Seats n c.ps.s.g) : Seats n (settleC R c).ps.s.g := by
  unfold settleC; split
  · exact h
  · exact window_seats R.abil _ _ _ h

/-- 305.1: a land comes in under the player whose hand it was in -/
theorem landC_seats {n : Nat} (R : Rules) (c : CS) (pl i : Nat) (h : Seats n c.ps.s.g) : Seats n (landC R c pl i).ps.s.g := by
  unfold landC; split
  · exact h
  · rename_i o ho
    have hm := (find_mem _ _ _ ho).1
    split
    · exact toBf_seats c.ps.s.g _ o hm ⟨rfl, Or.inl rfl⟩ h
    · exact h

theorem discardTo_seats {n : Nat} (R : Rules) (pl : Nat) : ∀ (ids : List Nat) (g : Game), Seats n g → Seats n (discardTo R pl ids g)
  | [], _, h => h
  | i :: is, g, h => by
    unfold discardTo; simp only [List.foldl_cons]
    apply discardTo_seats R pl is
    split
    · exact EffI.run_seats (disc1 pl i) g trivial h
    · exact h

theorem discG_seats {n : Nat} (R : Rules) (p : TurnPos) (pl : Nat) (ids : List Nat) (g : Game) (h : Seats n g) :
    Seats n (discG R pl ids g) := by
  have h1 := discardTo_seats R pl ids g h
  unfold discG; dsimp only; split
  · exact h1
  · exact enter_seats { p with step := .cleanup } _ h1

theorem skipX_ok {n : Nat} (R : Rules) (s : FC) (X : RCtx) (hX : RCtxOK n X) : RCtxOK n (skipX R s X) := by
  unfold skipX; split
  · intro g ap e he; simp only [Option.some.injEq] at he; subst he; trivial
  · exact hX

theorem backE_seatOK {n : Nat} (pl : Nat) : ∀ (ms acc : List Nat), (Dig.backE pl ms acc).seatOK n
  | [], _ => trivial
  | _ :: r, acc => ⟨trivial, fun _ => backE_seatOK pl r _⟩

theorem dig_seatOK {n : Nat} (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI)
    (ht : ∀ ms h, (take ms h).seatOK n) : ∀ (f : Nat) (ms : List Nat), (Dig.dig pl kb stop take f ms).seatOK n
  | 0, ms => backE_seatOK pl ms []
  | f + 1, ms => fun i => by
      show (if i == 1 then _ else _ : EffI).seatOK n
      split
      · exact ⟨trivial, fun _ => ht _ _⟩
      · split
        · exact ⟨trivial, fun _ => dig_seatOK pl kb stop take ht f _⟩
        · exact backE_seatOK pl ms []

/-- 702.85a: the engine's cascade names no new controller: always seat-safe -/
theorem cascLoop_seatOK {n : Nat} (R : Rules) (g : Game) (chs) (sid : Nat) : (Dig.cascLoop R g chs sid).seatOK n := by
  unfold Dig.cascLoop; split
  · trivial
  · refine dig_seatOK _ _ _ (Dig.cascTake _ _ _ R.smv) (fun ms h => ?_) _ _
    intro i
    show (if i == 0 then _ else _ : EffI).seatOK n
    split
    · exact ⟨trivial, backE_seatOK _ _ _⟩
    · exact backE_seatOK _ _ _

theorem rulesC_ok {n : Nat} (s : FC) (R : Rules) (hR : RulesOK n R) : RulesOK n (rulesC s R) := by
  refine ⟨fun k => ?_, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  show (effLoop s R k).seatOK n
  unfold effLoop; split
  · exact cascLoop_seatOK _ _ _ _
  refine hR.2.2.2 _ _ _ _ ?_
  simp only [effChosen]
  split
  · split
    · split
      · split
        · exact hR.2.1 _ _ _ _
        · exact hR.2.2.1 _ _ _ _ _
      · exact hR.2.1 _ _ _ _
    · exact hR.1 _
  · exact hR.1 _

theorem fcstep_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a)
    (s : FC) (i : FIn) (h : Seats n s.cc.c.ps.s.g) : Seats n (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), RulesOK n R' → Seats n (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s.g := fun R' tg' m hR' =>
    cmove_seats R' hR' X hX ctr cpy dest tg' legal _ _ (cmove_seats R' hR' X hX ctr cpy dest tg' legal _ _ (cmove_seats R' hR' X hX ctr cpy dest tg' legal m s.cc h))
  have hRC : RulesOK n (rulesC s R) := rulesC_ok s R hR
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ (discG_seats R s.pos s.pos.active _ _ h)
      · exact h
    · exact settleC_seats R _ (advStepX_seats R _ (skipX_ok R s X hX) a (fsOf s) h)
  · split
    · split
      · exact h
      · rename_i mv tg _
        have hp : (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s.g = s.cc.c.ps.s.g := by unfold preAct; split <;> rfl
        exact cmove_seats _ hRC X hX ctr cpy dest _ legal _ _ (cmove_seats _ hRC X hX ctr cpy dest _ legal _ _
          (cmove_seats _ hRC X hX ctr cpy dest _ legal _ _ (hp ▸ h)))
    · split; exact hcm _ _ _ hRC; exact h
    · split; exact hcm _ _ _ hRC; exact h
    · split; exact hcm _ _ _ hRC; exact h
    · split
      · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ (landC_seats R s.cc.c _ _ h)
      · exact h
    · split; exact hcm _ _ _ hRC; exact h
    · exact h
    · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ h
    · exact cmove_seats R hR X hX ctr cpy dest tgt legal _ _ h
    · split
      · exact h
      · split
        · exact hcm _ _ _ hRC
        · exact h
    · exact hcm _ _ _ hRC

/-- THEOREM: whole games in the rules' turn order keep every owner and controller a seat -/
theorem fcrun_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), Seats n s.cc.c.ps.s.g → Seats n (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _, h => h
  | i :: is, s, h => fcrun_seats R hR X hX ctr cpy dest tgt legal a is _ (fcstep_seats R hR X hX ctr cpy dest tgt legal a s i h)

theorem gstep_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a)
    (s : FC) (i : FIn) (h : Seats n s.cc.c.ps.s.g) : Seats n (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g := by
  unfold gstep; split
  · exact h
  · split
    · exact fcstep_seats R hR X hX ctr cpy dest tgt legal a s _ h
    · exact fcstep_seats R hR X hX ctr cpy dest tgt legal a s _ h

theorem grun_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), Seats n s.cc.c.ps.s.g → Seats n (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _, h => h
  | i :: is, s, h => grun_seats R hR X hX ctr cpy dest tgt legal a is _ (gstep_seats R hR X hX ctr cpy dest tgt legal a s i h)

/-! ## 800.4a players leaving: their objects go, control returns to the owner -/

theorem back_D (pl : Nat) (o : GO) : D o (back pl o) := by
  unfold back; split
  · exact ⟨rfl, Or.inr rfl⟩
  · exact D_refl o

theorem purge_seats {n : Nat} (pl : Nat) (s : WG) (h : Seats n s.g) : Seats n (purge pl s).g := by
  refine seats_of (g := s.g) ?_ h
  intro o' ho'
  obtain ⟨o, ho, _, e⟩ := (mem_leave pl s.g.objs o').mp ho'
  exact ⟨o, ho, e ▸ back_D pl o⟩

theorem purgeFold_seats {n : Nat} : ∀ (l : List Nat) (s : WG), Seats n s.g →
    Seats n (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s).g
  | [], _, h => h
  | p :: ps, s, h => by
    simp only [List.foldl_cons]
    apply purgeFold_seats ps
    split
    · exact purge_seats p s h
    · exact h

theorem purgeAll_seats {n : Nat} (s : WG) (h : Seats n s.g) : Seats n (purgeAll s).g :=
  purgeFold_seats _ s h

/-- 613.1b layer 2 keeps every controller a seat: a new controller owns some object (ctlIn) -/
theorem ctlIn_seat {n : Nat} {g : Game} {pl : Nat} (h : Seats n g) (hi : ctlIn g pl = true) : pl < n := by
  simp only [ctlIn, List.any_eq_true, beq_iff_eq] at hi
  obtain ⟨x, hx, rfl⟩ := hi; exact (h x hx).1

theorem ctlLive_seat {n : Nat} (g : Game) (o : GO) (h : Seats n g) (ho : o.p.ctrl < n) : ctlLive g o < n := by
  unfold ctlLive; split
  · rename_i e he
    have := List.mem_of_getLast? he
    simp only [List.mem_filter, Bool.and_eq_true] at this
    exact ctlIn_seat h this.2.2
  · split
    · exact ctlIn_seat h (by assumption)
    · exact ho

theorem setCtl_seats {n : Nat} (g : Game) (h : Seats n g) : Seats n (setCtl g) := by
  intro o ho; obtain ⟨x, hx, rfl⟩ := GameLeaveAll.mem_setCtl ho
  unfold ctlO; split
  · have := ctlLive_seat g x h (h x hx).2
    split <;> exact ⟨(h x hx).1, by simpa [SB.Perm.setF] using this⟩
  · exact h x hx

theorem purgeFC_seats {n : Nat} (R : Rules) (s : FC) (h : Seats n s.cc.c.ps.s.g) : Seats n (purgeFC R s).cc.c.ps.s.g :=
  settleC_seats R (pcs s) (setCtl_seats _ (purgeAll_seats s.cc.c.ps.s h))

theorem annFC_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal)
    (s : FC) (h : Seats n s.cc.c.ps.s.g) : Seats n (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s.g := by
  unfold annFC; split
  · exact h
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => Seats n cc.c.ps.s.g)
      (fun cc hc => cmove_seats _ (rulesC_ok s R hR) X hX ctr cpy dest _ legal _ _ hc)
      annFuel s.cc h

theorem dropOne_seats {n : Nat} (g : Game) (f : Nat × Nat × Option Zone) (h : Seats n g) : Seats n (dropOne g f) := by
  unfold dropOne; split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · rename_i o ho; exact moveTo_seats _ o _ (find_mem _ _ _ ho).1 h

theorem dropFold_seats {n : Nat} : ∀ (fs : List (Nat × Nat × Option Zone)) (g : Game), Seats n g → Seats n (fs.foldl dropOne g)
  | [], _, h => h
  | f :: fs, g, h => dropFold_seats fs _ (dropOne_seats g f h)

/-- 608.2g: closing the free-cast window (fallback moves) introduces no player -/
theorem dropC_seats {n : Nat} (c : CS) (h : Seats n c.ps.s.g) : Seats n (dropC c).ps.s.g :=
  dropFold_seats c.ps.s.g.fcast c.ps.s.g h

theorem lstep_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a)
    (s : FC) (i : FIn) (h : Seats n s.cc.c.ps.s.g) : Seats n (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g := by
  unfold lstep; split
  · exact h
  · split
    · exact annFC_seats R hR X hX ctr cpy dest tgt legal _ (purgeFC_seats R _
        (cmove_seats R hR X hX ctr cpy dest tgt legal _ _ (dropC_seats s.cc.c h)))
    · exact annFC_seats R hR X hX ctr cpy dest tgt legal _ (purgeFC_seats R _ (gstep_seats R hR X hX ctr cpy dest tgt legal a s i h))

/-- MAIN THEOREM: in whole games with players leaving (800.4a), from any start where every
object's owner and controller is a seat (< n), every reachable state keeps that, for any
inputs, provided the card effects and draw replacements only create tokens for / give control
to seats. Nothing else (zone moves, casting, copies, SBA deaths, leaving) can introduce a player. -/
theorem lrun_seats {n : Nat} (R : Rules) (hR : RulesOK n R) (X : RCtx) (hX : RCtxOK n X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), Seats n s.cc.c.ps.s.g → Seats n (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
  | [], _, h => h
  | i :: is, s, h => lrun_seats R hR X hX ctr cpy dest tgt legal a is _ (lstep_seats R hR X hX ctr cpy dest tgt legal a s i h)

end CR.SeatOK
