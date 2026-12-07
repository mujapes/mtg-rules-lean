import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
/-!
# Invariant 4: every SPELL entry on the stack (kind 0, see GAP 244 numbering) names an object
that is on the stack zone; abilities (odd = activated, even>0 = triggered) need no object.
-/
namespace CR.GameValidStack
open CR.Gm CR.GameValid

def isSpell (x : Nat × Nat) : Bool := x.2 == 0

/-! ## 115.4 + 702.16b / 702.18a / 702.11b-d: the GENERAL part of every target rule

The loop's `legal` parameter is only the card-specific part ("target creature"). Everything that
checks a target (601.2c choice, 608.2b recheck) uses `legalG`, which always intersects it with
`tgtGen`: protection from the source, shroud, hexproof (from a quality) against an opponent of the
source's controller, all read live (kwP6 layer 6, colNow layer 5). -/

/-- o has shroud now (702.18a) -/
def hasShroud (g : Game) (o : GO) : Bool := (kwP6 g o).any fun v => v.1 == SB.Flag.shroud

/-- o has hexproof (from a quality s has) now (702.11b/d; quality 0 = everything = plain hexproof) -/
def hexFrom (g : Game) (o : GO) (s : SB.Perm) : Bool :=
  (kwP6 g o).any fun v => v.1 == SB.Flag.hexproof && Qual.hits g v.2 s

/-- the general target rule for a spell/ability whose source is s (controller s.ctrl) -/
def tgtGen (g : Game) (s : SB.Perm) : Tgt → Bool
  | .obj t => match objById g t with
    | some o => !protFrom g o s && !hasShroud g o && !(o.p.ctrl != s.ctrl && hexFrom g o s)
    | none => true
  | .pl p => !protPl g p s && !shroudPl g p && !(p != s.ctrl && hexPl g p s)

/-- the target rule the loop applies: card part `legal` AND the general part for source id src
(the object anywhere in the game: last known information if it left, 113.7a) -/
def legalG (legal : Game → Tgt → Bool) (g : Game) (src : Nat) (t : Tgt) : Bool :=
  legal g t && match objById g src with
    | some s => tgtGen g s.p t
    | none => true

def Valid₄ (s : WG) : Prop :=
  ∀ x ∈ s.stack, isSpell x = true → ∃ o ∈ s.g.objs, o.p.id = x.1 ∧ o.zone = .stack

/-- activated entries are never spells -/
theorem act_not_spell (src k : Nat) : isSpell (src, 2 * k + 1) = false := by simp [isSpell]
/-- triggered entries are never spells -/
theorem trig_not_spell (src k : Nat) : isSpell (src, 2 * k + 2) = false := by simp [isSpell]
/-- activated and triggered entries never collide -/
theorem act_ne_trig (a b j k : Nat) : (a, 2 * j + 1) ≠ (b, 2 * k + 2) := by
  intro h; simp at h; omega

/-- objects other than the removed id survive `filter ++ [new]` -/
theorem survive (objs : List GO) (t : Nat) (n : GO) (o : GO) (ho : o ∈ objs) (ht : o.p.id ≠ t) :
    o ∈ objs.filter (fun x => x.p.id != t) ++ [n] := by
  simp [ho, ht]

theorem inj_of_nodup : ∀ (l : List GO), (l.map (·.p.id)).Nodup →
    ∀ a b, a ∈ l → b ∈ l → a.p.id = b.p.id → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb) h.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem ha) h.1
    · exact inj_of_nodup xs h.2 a b ha hb e

/-- 601.2a: casting keeps every spell entry backed by a stack object -/
theorem toStack_valid4 (s : WG) (o : GO) (hz : o.zone ≠ .stack) (hmem : o ∈ s.g.objs)
    (h2 : Valid₂ s.g) (h4 : Valid₄ s) :
    Valid₄ { s with g := toStack s.g o, stack := (s.g.fresh, 0) :: s.stack } := by
  intro x hx hs
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨{ o with zone := .stack, p := ({ o.p with id := s.g.fresh, ctrl := holderOf o }).reborn }, by simp [toStack], rfl, rfl⟩
  · obtain ⟨y, hy, hid, hyz⟩ := h4 x hx hs
    refine ⟨y, ?_, hid, hyz⟩
    show y ∈ (toStack s.g o).objs
    unfold toStack
    apply survive _ _ _ _ hy
    intro e
    -- y (on stack) and o (in hand) share an id: impossible by distinct ids
    have hne : y ≠ o := by intro h; rw [h] at hyz; exact hz hyz
    unfold Valid₂ at h2
    exact hne (inj_of_nodup _ h2 y o hy hmem e)

/-- a non-token object on the stack passes through an SBA round unchanged (704.5d needs a token,
704.5e a copy OFF the stack) -/
theorem run_keeps_stack (V : SB.G) : ∀ (f : Nat) (l : List GO) (o : GO), o ∈ l → o.zone = .stack →
    o.token = false → o ∈ (run V f l).1
  | _, [], _, h, _, _ => by cases h
  | f, x :: xs, o, h, hz, ht => by
    simp only [run]
    rcases List.mem_cons.mp h with rfl | h
    · have ha : Gm.act V o = some o := by
        simp [Gm.act, onBf, hz, ceases, ht]
      rw [ha]; simp
    · have ih := run_keeps_stack V f xs o h hz ht
      have ih' := run_keeps_stack V (f+1) xs o h hz ht
      cases Gm.act V x with
      | none => exact ih
      | some x' => simp only; split <;> simp [ih, ih']

/-- invariant 5: no token on the stack (704.5d), and (GAPS 284, 400.11b) no object of the game is in zone
.outside: cards outside the game live only in Game.outside -/
def Valid₅ (g : Game) : Prop := ∀ o ∈ g.objs, (o.zone = .stack → o.token = false) ∧ o.zone ≠ .outside

theorem step_valid4 (s : WG) (h4 : Valid₄ s) (h5 : Valid₅ s.g) : Valid₄ { s with g := Gm.step s.g } := by
  intro x hx hs
  obtain ⟨y, hy, hid, hyz⟩ := h4 x hx hs
  refine ⟨y, ?_, hid, hyz⟩
  show y ∈ (Gm.step s.g).objs
  unfold Gm.step; split
  · exact run_keeps_stack _ _ _ y hy hyz ((h5 y hy).1 hyz)
  · exact hy

/-- after SBAs settle (every time a player gets priority, 117.5), every token is on the
battlefield: 704.5d removed the rest -/
def TokensOnBf (g : Game) : Prop := ∀ o ∈ g.objs, o.token = true → o.zone = .battlefield

theorem settled_tokens (g : Game) : TokensOnBf (sbaFix Gm.sys g) := by
  intro o ho ht
  have := List.all_eq_true.mp (settled g).1 o ho
  simp [ceases, ht] at this
  exact this.1

theorem tokensOnBf_valid5 (g : Game) (h : TokensOnBf g) (hn : ∀ o ∈ g.objs, o.zone ≠ .outside) : Valid₅ g := by
  intro o ho; refine ⟨fun hz => ?_, hn o ho⟩; cases ht : o.token
  · rfl
  · have := h o ho ht; rw [hz] at this; cases this

/-- casting from a settled state puts no token on the stack -/
theorem toStack_valid5 (g : Game) (o : GO) (hmem : o ∈ g.objs) (hz : o.zone ≠ .battlefield)
    (ht : TokensOnBf g) (h5 : Valid₅ g) : Valid₅ (toStack g o) := by
  intro x hx
  unfold toStack at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h5 x hx
  · refine ⟨fun _ => ?_, by simp⟩
    cases hto : o.token
    · rfl
    · exact absurd (ht o hmem hto) hz

/-! ## effects keep every stack object (by id and zone) -/

def Keeps (g g' : Game) : Prop :=
  ∀ o ∈ g.objs, o.zone = .stack → ∃ o' ∈ g'.objs, o'.p.id = o.p.id ∧ o'.zone = .stack

theorem keeps_trans (a b c : Game) (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c := by
  intro o ho hz
  obtain ⟨o1, h1m, h1i, h1z⟩ := h1 o ho hz
  obtain ⟨o2, h2m, h2i, h2z⟩ := h2 o1 h1m h1z
  exact ⟨o2, h2m, h2i.trans h1i, h2z⟩

theorem keeps_of_map (g g' : Game)
    (h : g'.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone))) : Keeps g g' := by
  intro o ho hz
  have : (o.p.id, o.zone) ∈ g'.objs.map (fun o => (o.p.id, o.zone)) := h ▸ List.mem_map_of_mem ho
  obtain ⟨o', hm, e⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at e
  exact ⟨o', hm, e.1, e.2.trans hz⟩

theorem keeps_moveBf (g : Game) (t : Nat) (z : Zone) (h2 : Valid₂ g) : Keeps g (moveBf g t z) := by
  intro o ho hz
  unfold moveBf; split
  · exact ⟨o, ho, rfl, hz⟩
  · rename_i b hb
    have hbm := (find_mem _ _ _ hb)
    simp only [Bool.and_eq_true, beq_iff_eq] at hbm
    refine ⟨o, survive _ _ _ _ ho ?_, rfl, hz⟩
    intro e
    have : o = b := inj_of_nodup _ h2 o b ho hbm.1 (e.trans hbm.2.1.symm)
    rw [this] at hz; have := hbm.2.2; simp [onBf, hz] at this

theorem keeps_create (g : Game) (p : SB.Perm) : Keeps g (create g p) := by
  intro o ho hz; exact ⟨o, by simp [create, ho], rfl, hz⟩

theorem firstTo_keeps (q : GO → Bool) (z : Zone) (f : Nat) (hq : ∀ o, q o = true → o.zone ≠ .stack) :
    ∀ (l : List GO) (r : List GO × Event), firstTo q z f l = some r → ∀ o ∈ l, o.zone = .stack → o ∈ r.1
  | [], _, h, _, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, o, ho, hz => by
    simp only [firstTo] at h
    split at h
    · rename_i hx; cases h
      rcases List.mem_cons.mp ho with rfl | ho
      · exact absurd hz (hq _ hx)
      · simp [ho]
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases List.mem_cons.mp ho with rfl | ho
      · simp
      · simp [firstTo_keeps q z f hq xs r' hr' o ho hz]

theorem keeps_first (q : GO → Bool) (z : Zone) (g : Game) :
    Keeps g (moveFirst (fun o => o.zone != .stack && q o) z g) := by
  intro o ho hz
  unfold moveFirst; split
  · exact ⟨o, ho, rfl, hz⟩
  · rename_i r hr
    refine ⟨o, firstTo_keeps _ z g.fresh ?_ g.objs r hr o ho hz, rfl, hz⟩
    intro x hx; simp at hx; exact hx.1

theorem EffI.keeps : ∀ (e : EffI) (g : Game), Valid12 g → Keeps g (e.run g)
  | .prims src ps, g, _ => keeps_of_map _ _ (runPrims_keeps_ids src ps g).1
  | .leave t z, g, h => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; exact keeps_moveBf g t z h.2
  | .token p, g, _ => keeps_create g p
  | .first q z, g, _ => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; exact keeps_first (fun o => nbf z o && q o) z g
  | .move t z, g, _ => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; exact keeps_first (fun o => nbf z o && o.p.id == t) z g
  | .tap t on, g, _ => by
      unfold EffI.run setTap; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · split
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · apply keeps_of_map
          unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
          simp only [Function.comp]; split <;> rfl
  | .attach a t, g, _ => by
      simp only [EffI.run]; rcases attachG_cases g a t with e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g a _ (attachF_id g t))
  | .attachP a q, g, _ => by
      simp only [EffI.run]; rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g a _ (attachPF_id g q))
  | .putOnto t h, g, _ => by
      show Keeps g (putOnto g t h)
      rcases putOnto_cases g t h with e | e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_first (fun o => o.p.id == t) .battlefield g
      · refine keeps_trans _ _ _ (keeps_first (fun o => o.p.id == t) .battlefield g) ?_
        rcases attachG_cases (mvBf g t) g.fresh h with e2 | e2 <;> rw [e2]
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · exact keeps_of_map _ _ (onObj_ids _ _ _ (attachF_id _ h))
  | .putOntoC t, g, _ => by
      show Keeps g (putOnto g t (pickHost g t))
      rcases putOnto_cases g t (pickHost g t) with e | e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_first (fun o => o.p.id == t) .battlefield g
      · refine keeps_trans _ _ _ (keeps_first (fun o => o.p.id == t) .battlefield g) ?_
        rcases attachG_cases (mvBf g t) g.fresh (pickHost g t) with e2 | e2 <;> rw [e2]
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · exact keeps_of_map _ _ (onObj_ids _ _ _ (attachF_id _ (pickHost g t)))
  | .control t pl, g, _ => by
      apply keeps_of_map; unfold EffI.run onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
      simp only [Function.comp]; split <;> simp
  | .desig t d on, g, _ => keeps_of_map _ _ (onObj_ids g t (fun x => { x with p := desF d on x.p }) (fun x => ⟨desF_id d on x.p, rfl⟩))
  | .animate t, g, _ => keeps_of_map _ _ (onObj_ids g t animF animF_id)
  | .typeC _ _ _ _ _ _ _ _, g, _ => keeps_of_map _ _ rfl
  | .joinAtk _ _ _, g, _ => keeps_of_map _ _ rfl
  | .fromOut pl q z, g, _ => by
      show Keeps g (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact fun o ho hz => ⟨o, List.mem_append_left _ ho, rfl, hz⟩
  | .book f hf, g, _ => keeps_of_map _ _ (congrArg (List.map _) (hf g).1)
  | .delay _ _ _ _ _, g, _ => keeps_of_map _ _ rfl
  | .under e pl, g, h => by
      refine keeps_trans _ _ _ (EffI.keeps e g h) ?_
      exact keeps_of_map _ _ (onObj_ids (e.run g) g.fresh (fun x => { x with p := gainCtl x.p pl }) (fun x => ⟨gainCtl_id x.p pl, rfl⟩))
  | .bind e k, g, h => keeps_trans _ _ _ (EffI.keeps e g h) (EffI.keeps (k g.fresh) _ (EffI.valid e g h))
  | .seq a b, g, h => keeps_trans _ _ _ (EffI.keeps a g h) (EffI.keeps b _ (EffI.valid a g h))
  | .choose pl k imp d n f o, g, h => EffI.keeps (o (pickC g pl k imp d n f)) g h
  | .bottom pl q, g, _ => fun o ho hz => ⟨o, (botObjs_mem g pl q o).mpr ho, rfl, hz⟩

/-! ## no effect puts a token on the stack -/

def zt (o : GO) : Zone × Bool := (o.zone, o.token)

theorem onObj_zt (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, zt (f o) = zt o) :
    (onObj g i f).objs.map zt = g.objs.map zt := by
  unfold onObj; rw [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split
  · exact hf o
  · rfl

theorem prim_zt (src : Nat) (g : Game) (q : Prim) : (prim src g q).objs.map zt = g.objs.map zt := by
  cases q <;> simp only [prim] <;> (try split) <;> (try rfl) <;>
    first | exact onObj_zt _ _ _ (fun _ => rfl) | rfl

theorem runPrims_zt (src : Nat) : ∀ (ps : List Prim) (g : Game), (runPrims src g ps).objs.map zt = g.objs.map zt
  | [], g => rfl
  | q :: qs, g => by
    show (runPrims src (prim src g q) qs).objs.map zt = _
    rw [runPrims_zt src qs, prim_zt]

theorem valid5_of_zt (g g' : Game) (h : g'.objs.map zt = g.objs.map zt) (h5 : Valid₅ g) : Valid₅ g' := by
  intro o ho
  have : zt o ∈ g.objs.map zt := h ▸ List.mem_map_of_mem ho
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  simp only [zt, Prod.mk.injEq] at e
  rw [← e.2, ← e.1]; exact h5 x hx

theorem firstTo_mem (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) (r : List GO × Event), firstTo q z f l = some r → ∀ o ∈ r.1, o ∈ l ∨ o.zone = z
  | [], _, h, _, _ => by simp [firstTo] at h
  | x :: xs, r, h, o, ho => by
    simp only [firstTo] at h
    split at h
    · cases h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inr rfl
      · exact Or.inl (by simp [ho])
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inl (by simp)
      · rcases firstTo_mem q z f xs r' hr' o ho with h1 | h1
        · exact Or.inl (by simp [h1])
        · exact Or.inr h1

theorem mvBf_valid5 (g : Game) (t : Nat) (h : Valid₅ g) : Valid₅ (mvBf g t) := by
  intro o ho
  unfold mvBf moveFirst at ho; split at ho
  · exact h o ho
  · rename_i r hr
    rcases firstTo_mem _ .battlefield g.fresh g.objs r hr o ho with ho | ho
    · exact h o ho
    · exact ⟨fun e => by simp [ho] at e, by simp [ho]⟩

theorem attachG_v5 (g : Game) (a t : Nat) (h : Valid₅ g) : Valid₅ (attachG g a t) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  · exact h
  · exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h

theorem putOnto_valid5 (g : Game) (t h : Nat) (hv : Valid₅ g) : Valid₅ (putOnto g t h) := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact hv
  · exact mvBf_valid5 g t hv
  · exact attachG_v5 _ _ _ (mvBf_valid5 g t hv)

theorem EffI.valid5 : ∀ (e : EffI) (g : Game), Valid₅ g → Valid₅ (e.run g)
  | .prims src ps, g, h => valid5_of_zt _ _ (runPrims_zt src ps g) h
  | .leave t z, g, h => by
      simp only [EffI.run]; split
      · exact h
      · rename_i hz
        intro o ho
        unfold moveBf at ho; split at ho
        · exact h o ho
        · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
          rcases ho with ⟨ho, _⟩ | rfl
          · exact h o ho
          · exact ⟨fun e => absurd (.inl e) hz, fun e => hz (.inr e)⟩
  | .token p, g, h => by
      intro o ho
      simp only [EffI.run, create, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact h o ho
      · exact ⟨fun e => by simp at e, by simp⟩
  | .first q z, g, h => by
      simp only [EffI.run]; split
      · exact h
      · rename_i hz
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
  | .control t pl, g, h => valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .desig t d on, g, h => valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h
  | .animate t, g, h => valid5_of_zt _ _ (onObj_zt _ _ _ (fun x => by simp [zt, (animF_id x).2, (animF_keep x).2.2])) h
  | .typeC _ _ _ _ _ _ _ _, g, h => valid5_of_zt _ _ rfl h
  | .joinAtk _ _ _, g, h => valid5_of_zt _ _ rfl h
  | .fromOut pl q z, g, h => by
      show Valid₅ (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, hz, hzo, _, _, e⟩ <;> rw [e]
      · exact h
      · intro o ho
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact h o ho
        · exact ⟨fun e => absurd e hz, hzo⟩
  | .book f hf, g, h => valid5_of_zt _ _ (congrArg (List.map _) (hf g).1) h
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
  | .under e pl, g, h => valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) (EffI.valid5 e g h)
  | .bind e k, g, h => EffI.valid5 (k g.fresh) _ (EffI.valid5 e g h)
  | .seq a b, g, h => EffI.valid5 b _ (EffI.valid5 a g h)
  | .choose pl k imp d n f o, g, h => EffI.valid5 (o (pickC g pl k imp d n f)) g h
  | .bottom pl q, g, h => fun o ho => h o ((botObjs_mem g pl q o).mp ho)

/-! ## the SBA/trigger window -/

theorem act_stack (V : SB.G) (x o : GO) (h : Gm.act V x = some o) (hz : o.zone = .stack) : o = x := by
  unfold Gm.act at h
  split at h
  · split at h <;> cases h <;> simp_all [onBf]
  · split at h <;> cases h; rfl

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

theorem act_not_out (V : SB.G) (x o : GO) (h : Gm.act V x = some o) (hx : x.zone ≠ .outside) : o.zone ≠ .outside := by
  unfold Gm.act at h
  split at h
  · split at h <;> cases h
    · exact deathZ_out _
    · exact hx
  · split at h <;> cases h; exact hx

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
  · exact ⟨fun hz => (h o (run_stack_from _ _ _ o ho hz)).1 hz, run_not_out _ _ _ (fun x hx => (h x hx).2) o ho⟩
  · exact h o ho

theorem fires_not_spell (abil pre post e) (w : Waiting (Nat × Nat)) (hw : w ∈ fires abil pre post e) :
    isSpell w.ab = false := by
  unfold fires at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hw
      split at hk
      · split at hk
        · cases hk; simp [isSpell]
        · cases hk
      · cases hk
    · cases hw
  · rcases List.mem_append.mp hw with hw | hw
    · unfold wardFires at hw
      split at hw
      · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
        split at hw
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
          simp [isSpell, wardKey, wardRaw]
        · cases hw
      · cases hw
    · unfold cascFires at hw
      split at hw
      · split at hw
        · cases hw
        · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
          split at hw
          · rw [List.eq_of_mem_replicate hw]; simp [isSpell, cascKey]
          · cases hw
      · cases hw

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
    · exact collect_not_spell _ _ _ _ w hw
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
  simp only [wsys, putAll] at hx
  rcases foldl_push_mem _ _ x hx with hx | ⟨w, hw, rfl⟩
  · exact hf'.1 x hx hs
  · have := hf.2.2 w ((chosen_perm _ _).mem_iff.mp ((apnap_perm _ _ _).mem_iff.mp hw)); rw [this] at hs; cases hs

/-! ## resolving the top of the stack -/

theorem resolveTop_ok (abil) (tbl : (Nat × Nat) → EffI) (n active : Nat) (s : WG)
    (h12 : Valid12 s.g) (h : WinOK s) : WinOK (resolveTop abil (effOf tbl) n active s) := by
  unfold resolveTop; split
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
      have e : (window (wsys abil) n active (effOf tbl x { s with stack := rest })).pend = [] := chosen_eq_nil _ _ this
      rw [e] at hv; cases hv⟩

/-! ## the full invariant at priority, for every player move -/

def Inv (c : CS) : Prop := Valid12 c.ps.s.g ∧ WinOK c.ps.s ∧ TokensOnBf c.ps.s.g

theorem window_tokens (abil) (n active : Nat) (s : WG) : TokensOnBf (window (wsys abil) n active s).g := by
  unfold window
  show TokensOnBf (lay (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty (sbaFix (wsys abil).toSBASys s).pt (sbaFix (wsys abil).toSBASys s).g)
  intro o ho ht
  have hd := sbaFix_done (wsys abil).toSBASys s
  simp only [wsys, applies, Bool.or_eq_false_iff] at hd
  have := List.any_eq_false.mp hd.2 o ho
  simp [ceases, ht] at this; exact this.1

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
theorem activate_inv (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Inv c) : Inv (activate abil m c pl src k cs) := by
  unfold activate
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only
  have hst : ∀ x ∈ (src, 2 * k + 1) :: c.ps.s.stack, x ∈ c.ps.s.stack ∨ isSpell x = false := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (by simp [isSpell])
    · exact Or.inl hx
  split
  · exact ⟨tapAll_valid _ _ (setTap_valid _ _ _ h.1),
      tap_inv _ _ _ ((tapAll_zt _ _).trans (setTap_zt _ _ _)) (keeps_trans _ _ _ (keeps_tap _ _ _) (keeps_tapAll _ _)) hst h.2.1,
      tokens_zt _ _ ((tapAll_zt _ _).trans (setTap_zt _ _ _)) h.2.2⟩
  · exact ⟨tapAll_valid _ _ h.1, tap_inv _ _ _ (tapAll_zt _ _) (keeps_tapAll _ _) hst h.2.1,
      tokens_zt _ _ (tapAll_zt _ _) h.2.2⟩

theorem activateMana_inv (mab paying) (c : CS) (pl src k : Nat) (h : Inv c) :
    Inv (activateMana mab paying c pl src k) := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only
  have hst : ∀ x ∈ c.ps.s.stack, x ∈ c.ps.s.stack ∨ isSpell x = false := fun x hx => Or.inl hx
  split
  · exact ⟨setTap_valid _ _ _ h.1, tap_inv _ _ _ (setTap_zt _ _ _) (keeps_tap _ _ _) hst h.2.1,
      tokens_zt _ _ (setTap_zt _ _ _) h.2.2⟩
  · exact h

theorem gpass_inv (t abil) (tbl : (Nat × Nat) → EffI) (c : CS) (h : Inv c) :
    Inv { c with ps := gpass t abil (effOf tbl) c.ps } := by
  show Valid12 (gpass t abil (effOf tbl) c.ps).s.g ∧ WinOK (gpass t abil (effOf tbl) c.ps).s ∧
    TokensOnBf (gpass t abil (effOf tbl) c.ps).s.g
  unfold gpass; split
  · exact h
  · split
    · exact h
    · exact ⟨resolveTop_valid abil _ (effOf_valid tbl) _ _ _ h.1,
        resolveTop_ok abil tbl _ _ _ h.1 h.2.1, by
          unfold resolveTop; split
          · rename_i hs; rename_i hne; simp_all
          · exact window_tokens abil _ _ _⟩

theorem toStack_tokens (g : Game) (o : GO) (hmem : o ∈ g.objs) (hz : o.zone ≠ .battlefield) (ht : TokensOnBf g) :
    TokensOnBf (toStack g o) := by
  intro x hx hxt
  unfold toStack at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact ht x hx hxt
  · exact absurd (ht o hmem hxt) hz

theorem cast_inv (cost sorc mp) (c : CS) (pl i : Nat) (h : Inv c) : Inv (Gm.cast cost sorc mp c pl i) := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  rename_i o ho
  obtain ⟨hmem, _, hzs, hzb⟩ := findCast_spec _ _ _ _ ho
  split; · exact h
  split; · exact h
  exact ⟨toStack_valid _ _ h.1,
    ⟨toStack_valid4 c.ps.s o hzs hmem h.1.2 h.2.1.1, toStack_valid5 _ o hmem hzb h.2.2 h.2.1.2.1, h.2.1.2.2⟩,
    toStack_tokens _ o hmem hzb h.2.2⟩

/-! ## THE THEOREM -/

theorem move_inv (R : Rules) (m : Move) (c : CS) (h : Inv c) : Inv (m.apply R c) := by
  cases m with
  | cast pl i => exact cast_inv _ _ _ c pl i h
  | act pl src k cs => exact activate_inv _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_inv _ _ c pl src k h
  | pass => exact gpass_inv _ _ _ c h

/-- From any valid priority state, every sequence of player inputs (legal or not) keeps:
unique ids below the counter, every spell entry on the stack backed by a stack object,
no token on the stack, no waiting trigger that looks like a spell, all tokens on the battlefield. -/
theorem play_inv (R : Rules) : ∀ (ms : List Move) (c : CS), Inv c → Inv (play R ms c)
  | [], c, h => h
  | m :: ms, c, h => play_inv R ms (m.apply R c) (move_inv R m c h)

/-- a new game (cards numbered 0..n-1, counter n, no tokens, empty stack, nothing waiting)
satisfies the full invariant, so `play_inv` applies to every game from its first priority -/
theorem start_inv (c : CS) (hid : c.ps.s.g.objs.map (·.p.id) = List.range c.ps.s.g.objs.length)
    (hf : c.ps.s.g.fresh = c.ps.s.g.objs.length) (hst : c.ps.s.stack = []) (hp : c.ps.s.pend = [])
    (ht : ∀ o ∈ c.ps.s.g.objs, o.token = false) (hn : ∀ o ∈ c.ps.s.g.objs, o.zone ≠ .outside) : Inv c := by
  refine ⟨start_valid _ hid hf, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [hst] at hx; cases hx
  · intro o ho; exact ⟨fun _ => ht o ho, hn o ho⟩
  · intro w hw; rw [hp] at hw; cases hw
  · intro o ho hto; rw [ht o ho] at hto; cases hto

theorem new_game_never_invalid (R : Rules) (ms : List Move) (c : CS)
    (hid : c.ps.s.g.objs.map (·.p.id) = List.range c.ps.s.g.objs.length)
    (hf : c.ps.s.g.fresh = c.ps.s.g.objs.length) (hst : c.ps.s.stack = []) (hp : c.ps.s.pend = [])
    (ht : ∀ o ∈ c.ps.s.g.objs, o.token = false) (hn : ∀ o ∈ c.ps.s.g.objs, o.zone ≠ .outside) : Inv (play R ms c) :=
  play_inv R ms c (start_inv c hid hf hst hp ht hn)

/-! ## turn-based actions and attack declaration: per-object edits that keep id, zone, token -/

def Pure (f : GO → GO) : Prop := ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone ∧ (f o).token = o.token

theorem map_inv (f : GO → GO) (hf : Pure f) (s : WG) (h12 : Valid12 s.g) (hw : WinOK s) (ht : TokensOnBf s.g) :
    Valid12 { s.g with objs := s.g.objs.map f } ∧ WinOK { s with g := { s.g with objs := s.g.objs.map f } } ∧
    TokensOnBf { s.g with objs := s.g.objs.map f } := by
  have hi : ({ s.g with objs := s.g.objs.map f } : Game).objs.map (fun o => (o.p.id, o.zone)) =
      s.g.objs.map (fun o => (o.p.id, o.zone)) := by
    simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, (hf o).1, (hf o).2.1]
  have hz : ({ s.g with objs := s.g.objs.map f } : Game).objs.map zt = s.g.objs.map zt := by
    simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, zt, (hf o).2.1, (hf o).2.2]
  refine ⟨transfer _ _ hi rfl h12, ?_, tokens_zt _ _ hz ht⟩
  exact tap_inv s _ s.stack hz (keeps_of_map _ _ hi) (fun x hx => Or.inl hx) hw

theorem untap_pure (ap : Nat) : Pure (untapGO ap) := by
  intro o; unfold untapGO; split <;> simp [SB.Perm.clrF]

theorem cleanup_pure : Pure clearGO := by
  intro o; unfold clearGO; split <;> simp

theorem tapIds_pure (as : List Nat) :
    Pure (fun o => if onBf o && as.contains o.p.id && !o.p.has SB.Flag.vigil then { o with p := { o.p with tapped := true } } else o) := by
  intro o; dsimp only; split <;> simp

/-! ## full moves: player inputs plus turn-based steps (502.3 untap, 514.2 cleanup, 508.1 attacks) -/

inductive TMove where
  | base (m : Move)
  | untap (ap : Nat)
  | cleanup
  | attack (ap : Nat) (as : List Nat)
  | damage (dealers : List Nat) (asg : List (Nat × Tgt × Nat))
  | check (n active : Nat)

def editG (f : GO → GO) (c : CS) : CS :=
  { c with ps := { c.ps with s := { c.ps.s with g := { c.ps.s.g with objs := c.ps.s.g.objs.map f } } } }

/-- 508.1a: only eligible creatures of the active player become attackers; others are ignored -/
def attackF (ap : Nat) (as : List Nat) (g : Game) : GO → GO :=
  let ok := as.filter (eligible g ap).contains
  fun o => if onBf o && ok.contains o.p.id && !o.p.has SB.Flag.vigil then { o with p := { o.p with tapped := true } } else o

def setGame (g : Game) (c : CS) : CS :=
  { c with ps := { c.ps with s := { c.ps.s with g := g } } }

/-- any game edit that keeps (id, zone), token flags and the id counter keeps every invariant -/
theorem setGame_inv (g : Game) (c : CS) (h : Inv c)
    (hi : g.objs.map (fun o => (o.p.id, o.zone)) = c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)))
    (hf : g.fresh = c.ps.s.g.fresh) (hz : g.objs.map zt = c.ps.s.g.objs.map zt) : Inv (setGame g c) := by
  obtain ⟨h12, hw, ht⟩ := h
  exact ⟨transfer _ _ hi hf h12, tap_inv c.ps.s g c.ps.s.stack hz (keeps_of_map _ _ hi) (fun x hx => Or.inl hx) hw,
    tokens_zt _ _ hz ht⟩

def TMove.apply (R : Rules) : TMove → CS → CS
  | .base m, c => m.apply R c
  | .untap ap, c => editG (untapGO ap) c
  | .cleanup, c => editG clearGO c
  | .attack ap as, c => editG (attackF ap as c.ps.s.g) c
  | .damage ds asg, c => setGame (damageStep c.ps.s.g ds asg) c
  | .check n active, c => { c with ps := { c.ps with s := window (wsys R.abil) n active c.ps.s } }

theorem editG_inv (f : GO → GO) (hf : Pure f) (c : CS) (h : Inv c) : Inv (editG f c) := by
  obtain ⟨h12, hw, ht⟩ := h
  exact map_inv f hf c.ps.s h12 hw ht

theorem tmove_inv (R : Rules) (m : TMove) (c : CS) (h : Inv c) : Inv (m.apply R c) := by
  cases m with
  | base m => exact move_inv R m c h
  | untap ap => exact editG_inv _ (untap_pure ap) c h
  | cleanup => exact editG_inv _ cleanup_pure c h
  | attack ap as => exact editG_inv _ (tapIds_pure _) c h
  | damage ds asg =>
    exact setGame_inv _ c h (runPrims_keeps_ids 0 _ _).1 (runPrims_keeps_ids 0 _ _).2 (runPrims_zt 0 _ _)
  | check n active =>
    have w := window_valid4 R.abil n active _ h.2.1
    exact ⟨window_valid R.abil n active _ h.1, ⟨w.1, w.2, by
      intro v hv; have e := (game_window_ready R.abil n active c.ps.s).2; simp only [TMove.apply, e] at hv; cases hv⟩,
      window_tokens R.abil n active _⟩

def tplay (R : Rules) (ms : List TMove) (c : CS) : CS := ms.foldl (fun c m => m.apply R c) c

theorem tplay_inv (R : Rules) : ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplay R ms c)
  | [], c, h => h
  | m :: ms, c, h => tplay_inv R ms (m.apply R c) (tmove_inv R m c h)

/-! ## 701.6 countering a spell: its entries leave the stack, its card goes to the graveyard as a new object -/

def moveStackObj (g : Game) (t : Nat) (z : Zone) : Game :=
  match g.objs.find? (fun o => o.p.id == t && o.zone == .stack) with
  | none => g
  | some o =>
    { g with objs := g.objs.filter (fun x => x.p.id != t) ++
               [{ o with zone := z, p := ({ o.p with id := g.fresh, attached := none, ctrl := zctl o z }).reborn }],
             fresh := g.fresh + 1,
             evs := g.evs ++ [.zone t g.fresh .stack z] }

/-- a spell object leaves the stack to zone z (608.2n resolved, 701.6 countered) -/
def leaveStack (s : WG) (t : Nat) (z : Zone) : WG :=
  { s with stack := s.stack.filter (fun y => !(isSpell y && y.1 == t)),
           g := moveStackObj s.g t z }

def counterWG (s : WG) (t : Nat) : WG := leaveStack s t .graveyard

theorem leave_inv (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (hzo : z ≠ .outside) (h12 : Valid12 s.g) (hw : WinOK s) :
    Valid12 (leaveStack s t z).g ∧ WinOK (leaveStack s t z) := by
  unfold leaveStack moveStackObj
  split
  · refine ⟨h12, ⟨?_, hw.2.1, hw.2.2⟩⟩
    intro x hx hs; exact hw.1 x (List.mem_filter.mp hx).1 hs
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨freshMove _ _ _ _ rfl h12.1 h12.2, ⟨?_, ?_, hw.2.2⟩⟩
    · intro x hx hs
      simp only [List.mem_filter, hs, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
      obtain ⟨o', ho', hid, hz⟩ := hw.1 x hx.1 hs
      exact ⟨o', survive _ _ _ o' ho' (by rw [hid]; exact hx.2), hid, hz⟩
    · intro x hx
      simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
      rcases hx with ⟨hx, _⟩ | rfl
      · exact hw.2.1 x hx
      · exact ⟨fun hz => absurd hz hz0, hzo⟩

theorem counter_inv (s : WG) (t : Nat) (h12 : Valid12 s.g) (hw : WinOK s) :
    Valid12 (counterWG s t).g ∧ WinOK (counterWG s t) :=
  leave_inv s t .graveyard (by decide) (by decide) h12 hw

/-! ## resolution with stack-level effects: any WG effect that keeps the invariants is safe -/

def T3 (s : WG) : Prop := Valid12 s.g ∧ WinOK s ∧ TokensOnBf s.g

def T2 (s : WG) : Prop := Valid12 s.g ∧ WinOK s

theorem resolveTop_T3 (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, T2 s → T2 (eff x s))
    (n active : Nat) (s : WG) (h : T3 s) : T3 (resolveTop abil eff n active s) := by
  unfold resolveTop; split
  · exact h
  · rename_i x rest hst
    have hr : T2 { s with stack := rest } := by
      refine ⟨h.1, ⟨?_, h.2.1.2.1, h.2.1.2.2⟩⟩
      intro y hy hs; exact h.2.1.1 y (by rw [hst]; exact List.mem_cons_of_mem _ hy) hs
    have he := hE x _ hr
    have w := window_valid4 abil n active _ he.2
    refine ⟨window_valid abil n active _ he.1, ⟨w.1, w.2, ?_⟩, window_tokens abil n active _⟩
    intro v hv
    have e : (window (wsys abil) n active (eff x { s with stack := rest })).pend = [] :=
      (game_window_ready abil n active (eff x { s with stack := rest })).2
    rw [e] at hv; cases hv

theorem gpass_T3 (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, T2 s → T2 (eff x s)) (c : CS) (h : Inv c) :
    Inv { c with ps := gpass t abil eff c.ps } := by
  show T3 (gpass t abil eff c.ps).s
  unfold gpass; split
  · exact h
  · split
    · exact h
    · exact resolveTop_T3 abil eff hE _ _ _ h

/-- a resolving entry: its effect-language part, then (optionally) counter a spell (701.6) -/
def effC (tbl : (Nat × Nat) → EffI × Option Nat) : (Nat × Nat) → WG → WG := fun x s =>
  let s' := effOf (fun y => (tbl y).1) x s
  match (tbl x).2 with
  | none => s'
  | some t => counterWG s' t

theorem effOf_T2 (tbl : (Nat × Nat) → EffI) (x) (s : WG) (h : T2 s) : T2 (effOf tbl x s) := by
  refine ⟨(tbl x).valid s.g h.1, ⟨?_, EffI.valid5 _ _ h.2.2.1, h.2.2.2⟩⟩
  intro y hy hs
  obtain ⟨o, ho, hid, hz⟩ := h.2.1 y hy hs
  obtain ⟨o', ho', hid', hz'⟩ := EffI.keeps (tbl x) s.g h.1 o ho hz
  exact ⟨o', ho', hid'.trans hid, hz'⟩

theorem effC_T2 (tbl : (Nat × Nat) → EffI × Option Nat) : ∀ x s, T2 s → T2 (effC tbl x s) := by
  intro x s h
  have h1 := effOf_T2 (fun y => (tbl y).1) x s h
  unfold effC; split
  · exact h1
  · exact counter_inv _ _ h1.1 h1.2

/-- full game with counterspells: R's card effects plus a per-entry counter target `ctr` -/
def TMove.applyC (R : Rules) (ctr : (Nat × Nat) → Option Nat) : TMove → CS → CS
  | .base .pass, c => { c with ps := gpass R.table R.abil (effC (fun x => (R.eff x, ctr x))) c.ps }
  | m, c => m.apply R c

def tplayC (R : Rules) (ctr : (Nat × Nat) → Option Nat) (ms : List TMove) (c : CS) : CS := ms.foldl (fun c m => m.applyC R ctr c) c

/-- THEOREM: with counterspells, combat, turn steps and SBAs, no input sequence breaks any invariant -/
theorem tplayC_inv (R : Rules) (ctr) : ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplayC R ctr ms c)
  | [], c, h => h
  | m :: ms, c, h => by
    show Inv (tplayC R ctr ms (m.applyC R ctr c))
    apply tplayC_inv R ctr ms
    unfold TMove.applyC; split
    · exact gpass_T3 _ _ _ (effC_T2 _) c h
    · exact tmove_inv R _ c h

/-! ## 707.10 copying a spell: a new non-token object on the stack with a fresh id, and its own entry -/

/-- controller of the object with id i (the resolving spell or the source of the resolving ability) -/
def ctlOf (g : Game) (i : Nat) : Option Nat := (g.objs.find? fun o => o.p.id == i).map (·.p.ctrl)

/-- 707.10: the copy is controlled (and owned) by the player who put it on the stack: `c`, the controller
of the copying spell/ability (falls back to the original's if that is unknown) -/
def copyWG (s : WG) (t : Nat) (c : Option Nat) : WG :=
  match s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) with
  | none => s
  | some o =>
    { s with g := { s.g with objs := s.g.objs ++ [{ o with token := false, copy := true, owner := c.getD o.owner, p := { o.p with id := s.g.fresh, ctrl := c.getD o.p.ctrl, des := [] } }],
                             fresh := s.g.fresh + 1 },
             stack := (s.g.fresh, 0) :: s.stack }

theorem copy_T2 (s : WG) (t : Nat) (c : Option Nat) (h : T2 s) : T2 (copyWG s t c) := by
  unfold copyWG; split
  · exact h
  · rename_i o hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hflt : s.g.objs.filter (fun x => x.p.id != s.g.fresh) = s.g.objs := by
      rw [List.filter_eq_self]; intro o ho; have := h.1.1 o ho; simp; omega
    have v := freshMove s.g.objs s.g.fresh s.g.fresh
      { o with token := false, copy := true, owner := c.getD o.owner, p := { o.p with id := s.g.fresh, ctrl := c.getD o.p.ctrl, des := [] } } rfl h.1.1 h.1.2
    rw [hflt] at v
    refine ⟨v, ⟨?_, ?_, h.2.2.2⟩⟩
    · intro x hx hs
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, hp.2⟩
      · obtain ⟨o', ho', hid, hz⟩ := h.2.1 x hx hs
        exact ⟨o', List.mem_append_left _ ho', hid, hz⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.2.2.1 x hx
      · exact ⟨fun _ => rfl, by show o.zone ≠ _; rw [hp.2]; decide⟩

/-- resolving entry: effect-language part, then optionally counter a spell, then optionally copy one -/
def effCC (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) : (Nat × Nat) → WG → WG := fun x s =>
  let s' := effC (fun y => ((tbl y).1, (tbl y).2.1)) x s
  match (tbl x).2.2 with
  | none => s'
  | some t => copyWG s' t (ctlOf s'.g x.1)

theorem effCC_T2 (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) : ∀ x s, T2 s → T2 (effCC tbl x s) := by
  intro x s h
  have h1 := effC_T2 (fun y => ((tbl y).1, (tbl y).2.1)) x s h
  unfold effCC; split
  · exact h1
  · exact copy_T2 _ _ _ h1

def TMove.applyCC (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) : TMove → CS → CS
  | .base .pass, c => { c with ps := gpass R.table R.abil (effCC (fun x => (R.eff x, ctr x, cpy x))) c.ps }
  | m, c => m.apply R c

def tplayCC (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (ms : List TMove) (c : CS) : CS :=
  ms.foldl (fun c m => m.applyCC R ctr cpy c) c

/-- THEOREM: counterspells + spell copies + combat + turn steps + SBAs: no input sequence breaks any invariant -/
theorem tplayCC_inv (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) :
    ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplayCC R ctr cpy ms c)
  | [], c, h => h
  | m :: ms, c, h => by
    show Inv (tplayCC R ctr cpy ms (m.applyCC R ctr cpy c))
    apply tplayCC_inv R ctr cpy ms
    unfold TMove.applyCC; split
    · exact gpass_T3 _ _ _ (effCC_T2 _) c h
    · exact tmove_inv R _ c h

/-! ## after every priority window the board is settled (117.5 + 704.3): consequences -/

/-- the 704.5m/303.4 condition an Aura satisfies on a settled board -/
def AuraOK (V : SB.G) (o : SB.Perm) : Prop :=
  (∃ t, o.attached = some t ∧ o.attachOK = true ∧ (∃ x ∈ V.bf, x.id = t ∧ SB.hostA o x = true) ∧ t ≠ o.id ∧ o.enchK ≠ 4) ∨
  (o.attached = none ∧ ∃ q, o.attachedPl = some q ∧ o.enchK = 4 ∧ (V.pls[q]?).any (fun p => !p.lost) = true ∧ V.shieldPl q o.id = false)

/-- 704.5m/303.4c-d: on a settled board every Aura enchants, legally, a permanent that exists (not
itself, matching its enchant restriction) or a player still in the game -/
theorem settled_auras (g : Game) (h : Gm.applies g = false) :
    ∀ o ∈ (bfView g).bf, o.aura = true → AuraOK (bfView g) o := by
  intro o ho ha
  have hd : SB.dies (bfView g) o = false := by
    simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
    simpa using h.1.1.2 o ho
  unfold SB.dies at hd
  simp only [Bool.or_eq_false_iff, ha, Bool.true_and] at hd
  have hm := hd.2
  revert hm; cases hat : o.attached with
  | none =>
    cases hp : o.attachedPl with
    | none => simp
    | some q =>
      intro hm
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hm
      exact Or.inr ⟨hat, q, hp, hm.1.1, hm.1.2, hm.2⟩
  | some t =>
    intro hm
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, ne_eq] at hm
    obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩ := hm
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨x, hx, hxi, hxh⟩ := h4
    exact Or.inl ⟨t, hat, h2, ⟨x, hx, hxi, hxh⟩, h1, h3⟩


/-- 704.5f/g: on a settled board no creature has toughness ≤ 0 -/
theorem settled_tough (g : Game) (h : Gm.applies g = false) : ∀ o ∈ (bfView g).bf, o.isCreature = true → 0 < o.tough := by
  intro o ho hc
  have hd : SB.dies (bfView g) o = false := by
    simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
    simpa using h.1.1.2 o ho
  unfold SB.dies at hd
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, hc] at hd
  rcases hd.1.1.1.1.1.1 with h1 | h1
  · cases h1
  · have h2 := h1.1; simp only [decide_eq_false_iff_not] at h2; omega

/-- the check move always leaves a settled board -/
theorem check_settled (R : Rules) (n active : Nat) (c : CS) :
    Gm.applies ((TMove.check n active).apply R c).ps.s.g = false :=
  (game_window_ready R.abil n active c.ps.s).1

theorem settled_parts (g : Game) (h : Gm.applies g = false) :
    (∀ p ∈ (bfView g).pls, SB.loses p = false) ∧ (∀ o ∈ (bfView g).bf, SB.chg (bfView g) o = false) := by
  simp only [Gm.applies, SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact ⟨fun p hp => by simpa using h.1.1.1 p hp, fun o ho => by simpa using h.1.2 o ho⟩

/-- 704.5a/b/c: on a settled board every player still in the game has life > 0, did not draw
from an empty library, and has fewer than 10 poison counters -/
theorem settled_players (g : Game) (h : Gm.applies g = false) :
    ∀ p ∈ (bfView g).pls, p.lost = false → 0 < p.life ∧ p.drewEmpty = false ∧ p.poison < 10 := by
  intro p hp hl
  have := (settled_parts g h).1 p hp
  simp only [SB.loses, hl, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  refine ⟨?_, ?_, ?_⟩ <;> simp_all <;> omega

/-- 704.5q/n/p: on a settled board no permanent has both plus and minus counters, and no
Equipment/creature is attached illegally or to something gone -/
theorem settled_counters (g : Game) (h : Gm.applies g = false) :
    ∀ o ∈ (bfView g).bf, SB.both o = false ∧ SB.unatt (bfView g) o = false := by
  intro o ho
  have := (settled_parts g h).2 o ho
  simp only [SB.chg, Bool.or_eq_false_iff] at this
  exact ⟨this.1.1, this.1.2⟩

/-! ## 608.2n: a resolved spell's card leaves the stack (graveyard, or battlefield for permanents) -/

def safeZ (z : Zone) : Zone := if z = .stack ∨ z = .outside then .graveyard else z   -- a spell never resolves outside the game (400.11b)

theorem safeZ_ne (z : Zone) : safeZ z ≠ .stack := by unfold safeZ; split <;> simp_all

theorem safeZ_out (z : Zone) : safeZ z ≠ .outside := by unfold safeZ; split <;> simp_all

def effF (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone) : (Nat × Nat) → WG → WG :=
  fun x s => let s' := effCC tbl x s
    if isSpell x then leaveStack s' x.1 (safeZ (dest x.1)) else s'

theorem effF_T2 (tbl dest) : ∀ x s, T2 s → T2 (effF tbl dest x s) := by
  intro x s h
  have h1 := effCC_T2 tbl x s h
  unfold effF; split
  · exact leave_inv _ _ _ (safeZ_ne _) (safeZ_out _) h1.1 h1.2
  · exact h1

def TMove.applyF (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) : TMove → CS → CS
  | .base .pass, c => { c with ps := gpass R.table R.abil (effF (fun x => (R.eff x, ctr x, cpy x)) dest) c.ps }
  | m, c => m.apply R c

def tplayF (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) (ms : List TMove) (c : CS) : CS :=
  ms.foldl (fun c m => m.applyF R ctr cpy dest c) c

/-- THEOREM: full loop with spells leaving the stack on resolution, counters, copies, combat,
turn steps and SBAs: no input sequence breaks any invariant -/
theorem tplayF_inv (R : Rules) (ctr cpy dest) :
    ∀ (ms : List TMove) (c : CS), Inv c → Inv (tplayF R ctr cpy dest ms c)
  | [], c, h => h
  | m :: ms, c, h => by
    show Inv (tplayF R ctr cpy dest ms (m.applyF R ctr cpy dest c))
    apply tplayF_inv R ctr cpy dest ms
    unfold TMove.applyF; split
    · exact gpass_T3 _ _ _ (effF_T2 _ _) c h
    · exact tmove_inv R _ c h

/-! ## no orphan spells: every object on the stack has its spell entry (towards Valid₆) -/

def Valid₆ (s : WG) : Prop := ∀ o ∈ s.g.objs, o.zone = .stack → (o.p.id, 0) ∈ s.stack

theorem onObj_ids (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    (onObj g i f).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split
  · simp [hf o]
  · rfl

/-- effects never create stack objects: every stack object after an effect was on the stack before -/
theorem mvBf_back (g : Game) (t : Nat) : Keeps (mvBf g t) g := by
  intro o ho hoz
  unfold mvBf moveFirst at ho; split at ho
  · exact ⟨o, ho, rfl, hoz⟩
  · rename_i r hr
    rcases firstTo_mem _ .battlefield g.fresh g.objs r hr o ho with ho | ho
    · exact ⟨o, ho, rfl, hoz⟩
    · exact absurd (ho.symm.trans hoz) (by decide)

theorem attachG_back (g : Game) (a t : Nat) : Keeps (attachG g a t) g := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  · exact keeps_of_map _ _ (onObj_ids g a _ (attachF_id g t)).symm

theorem putOnto_back (g : Game) (t h : Nat) : Keeps (putOnto g t h) g := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  · exact mvBf_back g t
  · exact keeps_trans _ _ _ (attachG_back _ _ _) (mvBf_back g t)

theorem EffI.back : ∀ (e : EffI) (g : Game), Keeps (e.run g) g
  | .prims src ps, g => keeps_of_map _ _ (runPrims_keeps_ids src ps g).1.symm
  | .leave t z, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · rename_i hz0
        intro o ho hoz
        unfold moveBf at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
          rcases ho with ⟨ho, _⟩ | rfl
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd hoz (fun e => hz0 (.inl e))
  | .token p, g => by
      intro o ho hoz
      simp only [EffI.run, create, List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact ⟨o, ho, rfl, hoz⟩
      · cases hoz
  | .first q z, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · rename_i hz0
        intro o ho hoz
        unfold moveFirst at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · rename_i r hr
          rcases firstTo_mem _ z g.fresh g.objs r hr o ho with ho | ho
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd (ho.symm.trans hoz) (fun e => hz0 (.inl e))
  | .move t z, g => by
      simp only [EffI.run]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · rename_i hz0
        intro o ho hoz
        unfold moveFirst at ho; split at ho
        · exact ⟨o, ho, rfl, hoz⟩
        · rename_i r hr
          rcases firstTo_mem _ z g.fresh g.objs r hr o ho with ho | ho
          · exact ⟨o, ho, rfl, hoz⟩
          · exact absurd (ho.symm.trans hoz) (fun e => hz0 (.inl e))
  | .tap t on, g => by
      simp only [EffI.run, setTap]; split
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · split
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · apply keeps_of_map
          exact (onObj_ids g t (fun x => { x with p := { x.p with tapped := on } }) (fun _ => ⟨rfl, rfl⟩)).symm
  | .attach a t, g => by
      simp only [EffI.run]; rcases attachG_cases g a t with e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g a _ (attachF_id g t)).symm
  | .attachP a q, g => by
      simp only [EffI.run]; rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g a _ (attachPF_id g q)).symm
  | .putOnto t h, g => putOnto_back g t h
  | .putOntoC t, g => putOnto_back g t (pickHost g t)
  | .control t pl, g => by
      apply keeps_of_map
      exact (onObj_ids g t (fun x => { x with p := gainCtl { x.p with bctl := some (baseCtl x) } pl }) (fun x => ⟨gainCtl_id _ pl, rfl⟩)).symm
  | .desig t d on, g => keeps_of_map _ _ (onObj_ids g t (fun x => { x with p := desF d on x.p }) (fun x => ⟨desF_id d on x.p, rfl⟩)).symm
  | .animate t, g => keeps_of_map _ _ (onObj_ids g t animF animF_id).symm
  | .typeC _ _ _ _ _ _ _ _, g => keeps_of_map _ _ rfl
  | .joinAtk _ _ _, g => keeps_of_map _ _ rfl
  | .fromOut pl q z, g => by
      show Keeps (bringOut g pl q z) g
      rcases bringOut_cases g pl q z with e | ⟨c, rest, hz, _, _, _, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · intro o ho hoz
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · exact ⟨o, ho, rfl, hoz⟩
        · exact absurd hoz hz
  | .book f hf, g => keeps_of_map _ _ (congrArg (List.map _) (hf g).1.symm)
  | .delay _ _ _ _ _, g => keeps_of_map _ _ rfl
  | .under e pl, g => by
      refine keeps_trans _ _ _ ?_ (EffI.back e g)
      apply keeps_of_map
      exact (onObj_ids _ g.fresh (fun x => { x with p := gainCtl x.p pl }) (fun x => ⟨gainCtl_id x.p pl, rfl⟩)).symm
  | .bind e k, g => keeps_trans _ _ _ (EffI.back (k g.fresh) _) (EffI.back e g)
  | .seq a b, g => keeps_trans _ _ _ (EffI.back b _) (EffI.back a g)
  | .choose pl k imp d n f o, g => EffI.back (o (pickC g pl k imp d n f)) g
  | .bottom pl q, g => fun o ho hz => ⟨o, (botObjs_mem g pl q o).mp ho, rfl, hz⟩

theorem foldl_push_keep {τ} : ∀ (ws : List (Waiting τ)) (st : List τ) (x : τ),
    x ∈ st → x ∈ ws.foldl (fun st w => w.ab :: st) st
  | [], _, _, h => h
  | w :: ws, st, x, h => foldl_push_keep ws (w.ab :: st) x (List.mem_cons_of_mem _ h)

theorem v6_of_back (s s' : WG) (hb : Keeps s'.g s.g)
    (hst : ∀ x ∈ s.stack, isSpell x = true → x ∈ s'.stack) (h : Valid₆ s) : Valid₆ s' := by
  intro o ho hz
  obtain ⟨o0, ho0, hid, hz0⟩ := hb o ho hz
  have := hst _ (h o0 ho0 hz0) (by simp [isSpell])
  rw [hid] at this; exact this

theorem step_back (g : Game) : Keeps (Gm.step g) g := by
  intro o ho hz
  unfold Gm.step at ho; split at ho
  · exact ⟨o, run_stack_from _ _ _ o ho hz, rfl, hz⟩
  · exact ⟨o, ho, rfl, hz⟩

theorem wstep_v6 (abil) (s : WG) (h : Valid₆ s) : Valid₆ (wstep abil s) := by
  unfold wstep; split
  · exact v6_of_back s _ (step_back s.g) (fun x hx _ => hx) h
  · exact h

theorem setPT_v6 (pt) (s : WG) (h : Valid₆ s) : Valid₆ { s with g := setPT pt s.g } := by
  intro o ho hz
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt s.g o ho
  exact h x hx hz

theorem setTY_v6 (tf ty) (s : WG) (h : Valid₆ s) : Valid₆ { s with g := setTY tf ty s.g } := by
  intro o ho hz
  obtain ⟨x, hx, rfl⟩ := mem_setTY tf ty s.g o ho
  exact h x hx hz

theorem window_v6 (abil) (n active : Nat) (s : WG) (h : Valid₆ s) : Valid₆ (window (wsys abil) n active s) := by
  have hf := sbaFix_pres (wsys abil).toSBASys Valid₆
    (fun s hs => wstepL_pres abil Valid₆ (fun s h => setPT_v6 s.pt s h) (fun s h => setTY_v6 s.tyOf s.ty s h) (wstep_v6 abil) s hs) s h
  refine v6_of_back (sbaFix (wsys abil).toSBASys s) _ (fun o ho hz => by
    obtain ⟨y, hy, rfl⟩ := mem_setPT _ _ o ho; obtain ⟨x, hx, rfl⟩ := mem_setTY _ _ _ _ hy; exact ⟨x, hx, rfl, hz⟩) ?_ hf
  intro x hx _
  show x ∈ putAll n active _ _
  exact foldl_push_keep _ _ x hx

theorem editG_v6 (f : GO → GO) (hf : Pure f) (c : CS) (h : Valid₆ c.ps.s) : Valid₆ (editG f c).ps.s := by
  refine v6_of_back c.ps.s _ ?_ (fun x hx _ => hx) h
  apply keeps_of_map
  show c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) = (c.ps.s.g.objs.map f).map (fun o => (o.p.id, o.zone))
  simp only [List.map_map]; apply List.map_congr_left; intro o _; simp [Function.comp, (hf o).1, (hf o).2.1]

theorem damage_v6 (ds asg) (c : CS) (h : Valid₆ c.ps.s) : Valid₆ (setGame (damageStep c.ps.s.g ds asg) c).ps.s :=
  v6_of_back c.ps.s _ (keeps_of_map _ _ (runPrims_keeps_ids 0 _ _).1.symm) (fun x hx _ => hx) h

theorem tapAll_back (g : Game) (cs : List Nat) : Keeps (tapAll g cs) g := by
  induction cs generalizing g with
  | nil => exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  | cons i is ih => exact keeps_trans _ _ _ (ih _) (EffI.back (.tap i true) g)

theorem activate_v6 (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Valid₆ c.ps.s) :
    Valid₆ (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only
  split
  · exact v6_of_back c.ps.s _ (keeps_trans _ _ _ (tapAll_back _ _) (EffI.back (.tap src true) _)) (fun x hx _ => List.mem_cons_of_mem _ hx) h
  · exact v6_of_back c.ps.s _ (tapAll_back _ _) (fun x hx _ => List.mem_cons_of_mem _ hx) h

theorem activateMana_v6 (mab paying) (c : CS) (pl src k : Nat) (h : Valid₆ c.ps.s) :
    Valid₆ (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only
  split
  · exact v6_of_back c.ps.s _ (EffI.back (.tap src true) _) (fun x hx _ => hx) h
  · exact h

theorem cast_v6 (cost sorc mp) (c : CS) (pl i : Nat) (h : Valid₆ c.ps.s) : Valid₆ (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  intro x hx hz
  simp only [toStack, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact List.mem_cons_of_mem _ (h x hx hz)
  · exact List.mem_cons_self

/-! ### resolution: while a spell resolves only its own card may lack an entry -/

/-- Valid₆ with an optional exception: the resolving spell `e` -/
def V6x (e : Option Nat) (s : WG) : Prop :=
  ∀ o ∈ s.g.objs, o.zone = .stack → e ≠ some o.p.id → (o.p.id, 0) ∈ s.stack

theorem v6x_back (e) (s s' : WG) (hb : Keeps s'.g s.g)
    (hst : ∀ x ∈ s.stack, isSpell x = true → e ≠ some x.1 → x ∈ s'.stack) (h : V6x e s) : V6x e s' := by
  intro o ho hz he
  obtain ⟨o0, ho0, hid, hz0⟩ := hb o ho hz
  have := hst _ (h o0 ho0 hz0 (by rw [hid]; exact he)) (by simp [isSpell]) (by rw [hid]; exact he)
  rw [hid] at this; exact this

theorem effOf_v6x (e) (tbl : (Nat × Nat) → EffI) (x) (s : WG) (h : V6x e s) : V6x e (effOf tbl x s) :=
  v6x_back e s _ (EffI.back (tbl x) s.g) (fun y hy _ _ => hy) h

theorem leave_v6x (e) (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (h : V6x e s) : V6x e (leaveStack s t z) := by
  intro o ho hoz he
  unfold leaveStack moveStackObj at ho ⊢
  split at ho
  · rename_i hn
    have hne : o.p.id ≠ t := by
      intro ht
      have := List.find?_eq_none.mp hn o ho
      simp [ht, hoz] at this
    simp only [List.mem_filter, isSpell, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨h o ho hoz he, Or.inr (by simpa using hne)⟩
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton, bne_iff_ne, ne_eq] at ho
    rcases ho with ⟨ho, hne⟩ | rfl
    · simp only [List.mem_filter, isSpell, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨h o ho hoz he, Or.inr (by simpa using hne)⟩
    · exact absurd hoz hz0

theorem copy_v6x (e) (s : WG) (t : Nat) (c : Option Nat) (h : V6x e s) : V6x e (copyWG s t c) := by
  unfold copyWG; split
  · exact h
  · intro o ho hoz he
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact List.mem_cons_of_mem _ (h o ho hoz he)
    · exact List.mem_cons_self

/-- the resolving spell's card is the only exception; after it leaves, Valid₆ holds again -/
theorem leave_self_v6 (s : WG) (t : Nat) (z : Zone) (hz0 : z ≠ .stack) (h : V6x (some t) s) :
    Valid₆ (leaveStack s t z) := by
  intro o ho hoz
  have h' := leave_v6x (some t) s t z hz0 h o ho hoz
  apply h'
  intro e; cases e
  unfold leaveStack moveStackObj at ho
  split at ho
  · rename_i hn
    have := List.find?_eq_none.mp hn o ho
    simp [hoz] at this
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨_, hne⟩ | rfl
    · simp at hne
    · exact absurd hoz hz0

theorem v6_iff (s : WG) : Valid₆ s ↔ V6x none s :=
  ⟨fun h o ho hz _ => h o ho hz, fun h o ho hz => h o ho hz (by simp)⟩

theorem effCC_v6x (e) (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) (h : V6x e s) :
    V6x e (effCC tbl x s) := by
  have h1 : V6x e (effC (fun y => ((tbl y).1, (tbl y).2.1)) x s) := by
    unfold effC; split
    · exact effOf_v6x e _ x s h
    · exact leave_v6x e _ _ _ (by decide) (effOf_v6x e _ x s h)
  unfold effCC; split
  · exact h1
  · exact copy_v6x e _ _ _ h1

/-- popping the top entry: only a spell's own card loses its entry -/
theorem pop_v6x (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest) (h : Valid₆ s) :
    V6x (if isSpell x then some x.1 else none) { s with stack := rest } := by
  intro o ho hz he
  have hm := h o ho hz
  rw [hst] at hm
  rcases List.mem_cons.mp hm with e | hm
  · exfalso; apply he
    have : isSpell x = true := by rw [← e]; rfl
    rw [this, ← e]; simp
  · exact hm

theorem effF_v6 (tbl dest) (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest)
    (h : Valid₆ s) : Valid₆ (effF tbl dest x { s with stack := rest }) := by
  have hp := pop_v6x s x rest hst h
  unfold effF; split
  · rename_i hs; rw [if_pos hs] at hp
    exact leave_self_v6 _ _ _ (safeZ_ne _) (effCC_v6x _ tbl x _ hp)
  · rename_i hs; rw [if_neg hs] at hp
    exact (v6_iff _).2 (effCC_v6x _ tbl x _ hp)

theorem gpassF_v6 (t abil) (tbl dest) (c : CS) (h : Valid₆ c.ps.s) :
    Valid₆ (gpass t abil (effF tbl dest) c.ps).s := by
  unfold gpass; split
  · exact h
  · split
    · exact h
    · show Valid₆ (resolveTop abil (effF tbl dest) t.n c.ps.active c.ps.s)
      unfold resolveTop; split
      · exact h
      · rename_i x rest hst
        exact window_v6 abil _ _ _ (effF_v6 tbl dest c.ps.s x rest hst h)

theorem move_v6 (R : Rules) (m : Move) (c : CS) (hm : m ≠ .pass) (h : Valid₆ c.ps.s) : Valid₆ (m.apply R c).ps.s := by
  cases m with
  | cast pl i => exact cast_v6 _ _ _ c pl i h
  | act pl src k cs => exact activate_v6 _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_v6 _ _ c pl src k h
  | pass => exact absurd rfl hm

theorem tmoveF_v6 (R : Rules) (ctr cpy dest) (m : TMove) (c : CS) (h : Valid₆ c.ps.s) :
    Valid₆ (m.applyF R ctr cpy dest c).ps.s := by
  unfold TMove.applyF; split
  · exact gpassF_v6 _ _ _ _ c h
  · rename_i hne
    cases m with
    | base m => exact move_v6 R m c (fun e => hne (by rw [e])) h
    | untap ap => exact editG_v6 _ (untap_pure ap) c h
    | cleanup => exact editG_v6 _ cleanup_pure c h
    | attack ap as => exact editG_v6 _ (tapIds_pure _) c h
    | damage ds asg => exact damage_v6 ds asg c h
    | check n active => exact window_v6 R.abil n active _ h

/-- THEOREM: no input sequence ever leaves a card on the stack without its spell entry
(and all earlier invariants hold too) -/
theorem tplayF_v6 (R : Rules) (ctr cpy dest) :
    ∀ (ms : List TMove) (c : CS), Inv c → Valid₆ c.ps.s →
      Inv (tplayF R ctr cpy dest ms c) ∧ Valid₆ (tplayF R ctr cpy dest ms c).ps.s
  | [], c, h, h6 => ⟨h, h6⟩
  | m :: ms, c, h, h6 => by
    show Inv (tplayF R ctr cpy dest ms (m.applyF R ctr cpy dest c)) ∧ Valid₆ (tplayF R ctr cpy dest ms (m.applyF R ctr cpy dest c)).ps.s
    apply tplayF_v6 R ctr cpy dest ms
    · have := tplayF_inv R ctr cpy dest [m] c h; exact this
    · exact tmoveF_v6 R ctr cpy dest m c h6

/-! ## 608.2b targets: a spell whose target became illegal does nothing and goes to the graveyard -/

/-! ## 303.4a/608.3: a resolving Aura spell enters attached to its (first legal) object target

After the spell has left the stack (effF), the new permanent is the object numbered
`fresh - 1`; if it is an Aura on the battlefield it is attached (GameAttach.attachG, which
refuses itself / illegal attaches, 303.4d/j) to the spell's first still-legal object target. -/
def auraRes (ts : List Tgt) (ok : Tgt → Bool) (x : Nat × Nat) (s : WG) : WG :=
  if isSpell x then
    match ts.find? ok, findBf s.g (s.g.fresh - 1) with
    | some x, some o => if o.p.aura then { s with g := attachT s.g o.p.id x } else s
    | _, _ => s
  else s

theorem auraRes_cases (ts ok x) (s : WG) :
    auraRes ts ok x s = s ∨ ∃ a h, auraRes ts ok x s = { s with g := attachT s.g a h } := by
  unfold auraRes; split
  · split
    · split
      · exact Or.inr ⟨_, _, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem attachG_map (g : Game) (a t : Nat) :
    (attachG g a t).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  exact onObj_ids g a _ (attachF_id g t)

theorem attachG_zt (g : Game) (a t : Nat) : (attachG g a t).objs.map zt = g.objs.map zt := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  exact onObj_zt _ _ _ (fun _ => rfl)

theorem attachG_fresh (g : Game) (a t : Nat) : (attachG g a t).fresh = g.fresh := by
  rcases attachG_cases g a t with e | e <;> rw [e]; rfl

theorem attachT_map (g : Game) (a : Nat) (t : Tgt) :
    (attachT g a t).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  rcases attachT_cases g a t with e | ⟨f, hf, e⟩ <;> rw [e]
  exact onObj_ids g a f (fun x => ⟨(hf x).1, (hf x).2.1⟩)

theorem attachT_zt (g : Game) (a : Nat) (t : Tgt) : (attachT g a t).objs.map zt = g.objs.map zt := by
  rcases attachT_cases g a t with e | ⟨f, hf, e⟩ <;> rw [e]
  exact onObj_zt _ _ _ (fun x => by simp [zt, (hf x).2.1, (hf x).2.2.1])

theorem attachT_fresh (g : Game) (a : Nat) (t : Tgt) : (attachT g a t).fresh = g.fresh := by
  rcases attachT_cases g a t with e | ⟨f, _, e⟩ <;> rw [e]; rfl

theorem attachWG_T2 (s : WG) (a : Nat) (t : Tgt) (h : T2 s) : T2 { s with g := attachT s.g a t } := by
  refine ⟨transfer _ _ (attachT_map _ a t) (attachT_fresh _ a t) h.1, ?_, valid5_of_zt _ _ (attachT_zt _ a t) h.2.2.1, h.2.2.2⟩
  intro y hy hs
  obtain ⟨o, ho, hi, hz⟩ := h.2.1 y hy hs
  obtain ⟨o', ho', hi', hz'⟩ := keeps_of_map _ _ (attachT_map s.g a t) o ho hz
  exact ⟨o', ho', hi'.trans hi, hz'⟩

theorem attachWG_v6 (s : WG) (a : Nat) (t : Tgt) (h : Valid₆ s) : Valid₆ { s with g := attachT s.g a t } :=
  v6_of_back s _ (keeps_of_map _ _ (attachT_map s.g a t).symm) (fun x hx _ => hx) h

theorem auraRes_T2 (ts ok x) (s : WG) (h : T2 s) : T2 (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]
  · exact h
  · exact attachWG_T2 s a t h

theorem auraRes_v6 (ts ok x) (s : WG) (h : Valid₆ s) : Valid₆ (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]
  · exact h
  · exact attachWG_v6 s a t h

theorem auraRes_pt (ts ok x) (s : WG) : (auraRes ts ok x s).pt = s.pt := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]

/-! ## 113.7a/601.2c/603.3d: each ability entry on the stack keeps its own targets

`WG.etg` holds one record (entry id, stack key, targets) per ability entry, newest first; the r-th
newest record of a key belongs to the r-th topmost copy of that key on the stack. -/

/-- remove the r-th occurrence (0 = topmost) of y -/
def eraseOcc (y : Nat × Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | r, a :: l => if a = y then (if r = 0 then l else a :: eraseOcc y (r - 1) l) else a :: eraseOcc y r l

theorem mem_of_mem_eraseOcc (y : Nat × Nat) : ∀ (r : Nat) (l : List (Nat × Nat)) (z : Nat × Nat),
    z ∈ eraseOcc y r l → z ∈ l
  | _, [], _, h => by simp [eraseOcc] at h
  | r, a :: l, z, h => by
    unfold eraseOcc at h; split at h
    · split at h
      · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp h with e | e
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_eraseOcc y _ l z e)
    · rcases List.mem_cons.mp h with e | e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_eraseOcc y _ l z e)

theorem mem_eraseOcc_of_ne (y : Nat × Nat) : ∀ (r : Nat) (l : List (Nat × Nat)) (z : Nat × Nat),
    z ≠ y → z ∈ l → z ∈ eraseOcc y r l
  | _, [], _, _, h => by simp at h
  | r, a :: l, z, hn, h => by
    unfold eraseOcc; rcases List.mem_cons.mp h with e | e
    · subst e; simp [hn]
    · split
      · split
        · exact e
        · exact List.mem_cons_of_mem _ (mem_eraseOcc_of_ne y _ l z hn e)
      · exact List.mem_cons_of_mem _ (mem_eraseOcc_of_ne y _ l z hn e)

/-- the record of the topmost copy of key y: (entry id, targets) -/
def recOf (s : WG) (y : Nat × Nat) : Option (Nat × List Tgt) :=
  (s.etg.find? (·.2.1 == y)).map fun r => (r.1, r.2.2)

/-- 608.2b: the targets the entry y was put with: a spell's come from `tgt` (its cast choice), an
ability entry's from its own record -/
def tgtE (s : WG) (tgt : (Nat × Nat) → List Tgt) (y : Nat × Nat) : List Tgt :=
  if isSpell y then tgt y else match recOf s y with
    | some r => r.2
    | none => tgt y

/-- keep, per key, only as many records as copies on the stack (the oldest ones: a copy that left
from the top took the newest record) -/
def syncE (st : List (Nat × Nat)) : List (Nat × (Nat × Nat) × List Tgt) → List (Nat × (Nat × Nat) × List Tgt)
  | [] => []
  | r :: l => if ((syncE st l).filter (·.2.1 == r.2.1)).length < st.count r.2.1 then r :: syncE st l else syncE st l

def syncWG (s : WG) : WG := { s with etg := syncE s.stack s.etg }

/-- 701.6a: counter the ability entry with id u (its own copy, its record goes too) -/
def eraseU (s : WG) (u : Nat) : WG :=
  match s.etg.find? (·.1 == u) with
  | some r => if isSpell r.2.1 then s else
      { s with stack := eraseOcc r.2.1 ((s.etg.takeWhile (·.1 != u)).filter (·.2.1 == r.2.1)).length s.stack,
               etg := s.etg.filter (·.1 != u) }
  | none => s

theorem eraseU_mem (s : WG) (u : Nat) (z : Nat × Nat) (h : z ∈ (eraseU s u).stack) : z ∈ s.stack := by
  unfold eraseU at h; split at h
  · split at h
    · exact h
    · exact mem_of_mem_eraseOcc _ _ _ z h
  · exact h

theorem eraseU_keeps (s : WG) (u : Nat) (z : Nat × Nat) (hz : isSpell z = true) (h : z ∈ s.stack) :
    z ∈ (eraseU s u).stack := by
  unfold eraseU; split
  · split
    · exact h
    · rename_i hs; exact mem_eraseOcc_of_ne _ _ _ z (by intro e; subst e; simp_all) h
  · exact h

theorem eraseU_eq (s : WG) (u : Nat) : ∃ st e, eraseU s u = { s with stack := st, etg := e } := by
  unfold eraseU; split
  · split
    · exact ⟨s.stack, s.etg, rfl⟩
    · exact ⟨_, _, rfl⟩
  · exact ⟨s.stack, s.etg, rfl⟩

theorem eraseU_g (s : WG) (u : Nat) : (eraseU s u).g = s.g := by
  unfold eraseU; split
  · split <;> rfl
  · rfl

theorem eraseU_pend (s : WG) (u : Nat) : (eraseU s u).pend = s.pend := by
  unfold eraseU; split
  · split <;> rfl
  · rfl

/-- the source of the spell/ability a ward trigger names (whose controller pays) -/
def wardSrc (s : WG) (x : Nat × Nat) : Nat :=
  if isSpell (wardTgt x) then (wardTgt x).1 else ((s.etg.find? (·.1 == (wardTgt x).1)).map (·.2.1.1)).getD 0

def effT0 (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) : (Nat × Nat) → WG → WG := fun x s =>
  -- 702.21a: a ward trigger counters the spell/ability it names unless its cost was paid
  -- 701.6a: countering a spell moves its card to the graveyard; countering an ability removes its entry
  if isWard x then (if wardCostOf x == wardN - 1 then s else
    if isSpell (wardTgt x) then counterWG s (wardTgt x).1 else eraseU s (wardTgt x).1) else
  -- 608.2b: instructions on targets that are now illegal are dropped (TargetMask);
  -- 603.7c: and those on objects a delayed trigger refers to that left the expected zone
  if (tgt x).isEmpty || (tgt x).any (legalG legal s.g x.1) then auraRes (tgt x) (legalG legal s.g x.1) x (effF (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest x s) else
    if isSpell x then leaveStack s x.1 .graveyard else s

/-- the loop's resolution: every entry resolves with its own targets (tgtE) -/
def effT (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) : (Nat × Nat) → WG → WG := fun x s =>
  effT0 tbl dest (tgtE s tgt) legal x s

/-- 608.2b: it fizzles exactly when it has targets and every one is now illegal -/
theorem fizzles (tbl dest tgt legal) (x : Nat × Nat) (s : WG) (hne : (tgt x).isEmpty = false)
    (hl : ∀ t ∈ tgt x, legalG legal s.g x.1 t = false) (hs : isSpell x = true) :
    effT tbl dest tgt legal x s = leaveStack s x.1 .graveyard := by
  have : (tgt x).any (legalG legal s.g x.1) = false := by simpa using hl
  have hw : isWard x = false := by simp [isSpell] at hs; simp [isWard, hs]
  have he : tgtE s tgt x = tgt x := by simp [tgtE, hs]
  simp only [effT, effT0, he]; simp [hne, this, hs, hw]

/-- 608.2b: one legal target left is enough for the spell/ability to resolve (ts = its own targets) -/
theorem one_legal_resolves (tbl dest tgt legal) (x : Nat × Nat) (s : WG) (t : Tgt) (ht : t ∈ tgtE s tgt x)
    (hl : legalG legal s.g x.1 t = true) (hw : isWard x = false) : effT tbl dest tgt legal x s =
      auraRes (tgtE s tgt x) (legalG legal s.g x.1) x (effF (maskTbl (refTbl s.g tbl) (tgtE s tgt) (legalG legal s.g x.1)) dest x s) := by
  have : (tgtE s tgt x).any (legalG legal s.g x.1) = true := List.any_eq_true.mpr ⟨t, ht, hl⟩
  simp only [effT, effT0]; simp [this, hw]

theorem eraseU_T2 (s : WG) (u : Nat) (h : T2 s) : T2 (eraseU s u) := by
  unfold eraseU; split
  · split
    · exact h
    · exact ⟨h.1, ⟨fun y hy hs => h.2.1 y (mem_of_mem_eraseOcc _ _ _ y hy) hs, h.2.2.1, h.2.2.2⟩⟩
  · exact h

theorem effT0_T2 (tbl dest tgt legal) : ∀ x s, T2 s → T2 (effT0 tbl dest tgt legal x s) := by
  intro x s h
  unfold effT0; split
  · split
    · exact h
    · split
      · exact counter_inv _ _ h.1 h.2
      · exact eraseU_T2 _ _ h
  split
  · exact auraRes_T2 _ _ x _ (effF_T2 _ _ x s h)
  · split
    · exact leave_inv _ _ _ (by decide) (by decide) h.1 h.2
    · exact h

theorem effT_T2 (tbl dest tgt legal) : ∀ x s, T2 s → T2 (effT tbl dest tgt legal x s) :=
  fun x s h => effT0_T2 tbl dest (tgtE s tgt) legal x s h

theorem effT0_v6 (tbl dest tgt legal) (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest)
    (h : Valid₆ s) : Valid₆ (effT0 tbl dest tgt legal x { s with stack := rest }) := by
  have hp := pop_v6x s x rest hst h
  unfold effT0; split
  · rename_i hw
    have hs : isSpell x = false := by
      simp only [isWard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw; simp [isSpell]; omega
    rw [if_neg (by simp [hs])] at hp
    split
    · exact (v6_iff _).2 hp
    · split
      · exact (v6_iff _).2 (leave_v6x none _ _ _ (by decide) hp)
      · apply (v6_iff _).2
        intro o ho hz hne
        rw [eraseU_g] at ho
        exact eraseU_keeps _ _ _ (by simp [isSpell]) (hp o ho hz hne)
  split
  · exact auraRes_v6 _ _ x _ (effF_v6 _ _ s x rest hst h)
  · split
    · rename_i hs; rw [if_pos hs] at hp; exact leave_self_v6 _ _ _ (by decide) hp
    · rename_i hs; rw [if_neg hs] at hp; exact (v6_iff _).2 hp

theorem effT_v6 (tbl dest tgt legal) (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest)
    (h : Valid₆ s) : Valid₆ (effT tbl dest tgt legal x { s with stack := rest }) :=
  effT0_v6 tbl dest _ legal s x rest hst h

def lifeAt (g : Game) (pl : Nat) : Int := match g.pls[pl]? with | some p => p.life | none => 0

/-! ## 702.21a "ward—[cost]": a general cost (Rules.wcost: mana, life, discard, sacrifice, any
list of them), paid all-or-nothing (118.3, 601.2h) by the controller of the spell/ability the
trigger names. Every action is an ordinary effect (EffI), so every effect theorem covers it -/

/-- the effects a payment may run: nothing (mana: pool only), life loss of the payer, a discard
(first card with the chosen id in the payer's hand), a sacrifice (chosen permanent to graveyard) -/
def PayE (pl : Nat) (e : EffI) : Prop :=
  e = .prims 0 [] ∨ (∃ n : Nat, e = .prims 0 [.life pl (-(n : Int))]) ∨
    (∃ i, e = .first (fun o => o.p.id == i && isZ .hand pl o) .graveyard) ∨ (∃ i, e = .leave i .graveyard)

/-- the hand card / controlled permanent with quality q the payer picked (118.3: it must exist) -/
def inHand (g : Game) (pl i : Nat) : Bool := g.objs.any fun o => o.p.id == i && isZ .hand pl o
def sacOK (g : Game) (pl q i : Nat) : Bool := g.objs.any fun o => o.p.id == i && onBf o && o.p.ctrl == pl && Qual.hits g q o.p

/-- one part: the effect it runs, the pool after, the picks left; none = can't be paid now (118.3) -/
def wpstep (pl : Nat) (g : Game) (m : Mana) (ids : List Nat) : WPart → Option (EffI × Mana × List Nat)
  | .mana k => (pay m k).map fun m' => (.prims 0 [], m', ids)
  | .life n => if decide ((n : Int) ≤ lifeAt g pl) then some (.prims 0 [.life pl (-(n : Int))], m, ids) else none   -- 119.4
  | .discard => match ids with
    | i :: r => if inHand g pl i then some (.first (fun o => o.p.id == i && isZ .hand pl o) .graveyard, m, r) else none
    | [] => none
  | .sac q => match ids with
    | i :: r => if sacOK g pl q i then some (.leave i .graveyard, m, r) else none
    | [] => none
  | .manaX _ => none   -- never reached: wpay evaluates (WPart.at) first
  | .lifeX _ => none

/-- pay the parts in order, each checked against the state the earlier parts left; any failure =
nothing paid at all. Result: the game after the actions and the pool after the mana -/
def wpay (pl src : Nat) : List WPart → Game → Mana → List Nat → Option (Game × Mana)
  | [], g, m, _ => some (g, m)
  | p :: ps, g, m, ids => match wpstep pl g m ids (p.at g src pl) with   -- 702.1b: X read now
    | some (e, m', r) => wpay pl src ps (e.run g) m' r
    | none => none

/-- a chain of payment effects from g to g' -/
inductive PayChain (pl : Nat) : Game → Game → Prop
  | refl (g : Game) : PayChain pl g g
  | step (e : EffI) (g g' : Game) (he : PayE pl e) (h : PayChain pl (e.run g) g') : PayChain pl g g'

theorem wpstep_payE (pl : Nat) (g : Game) (m : Mana) (ids : List Nat) (p : WPart) (e : EffI) (m' : Mana) (r : List Nat)
    (h : wpstep pl g m ids p = some (e, m', r)) : PayE pl e := by
  cases p with
  | mana k =>
    unfold wpstep at h; dsimp only at h; cases hp : pay m k <;> rw [hp] at h <;> simp at h
    rw [← h.1]; exact Or.inl rfl
  | life n =>
    unfold wpstep at h; dsimp only at h; by_cases hl : (n : Int) ≤ lifeAt g pl
    · rw [if_pos (by simpa using hl)] at h; cases h; exact Or.inr (Or.inl ⟨n, rfl⟩)
    · rw [if_neg (by simpa using hl)] at h; cases h
  | discard =>
    unfold wpstep at h; dsimp only at h; cases ids with
    | nil => cases h
    | cons i t =>
      simp only at h; by_cases hh : inHand g pl i = true
      · rw [if_pos hh] at h; cases h; exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
      · rw [if_neg hh] at h; cases h
  | sac q =>
    unfold wpstep at h; dsimp only at h; cases ids with
    | nil => cases h
    | cons i t =>
      simp only at h; by_cases hh : sacOK g pl q i = true
      · rw [if_pos hh] at h; cases h; exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
      · rw [if_neg hh] at h; cases h
  | manaX _ => cases h
  | lifeX _ => cases h

theorem wpay_chain (pl src : Nat) : ∀ (ps : List WPart) (g : Game) (m : Mana) (ids : List Nat) (g' : Game) (m' : Mana),
    wpay pl src ps g m ids = some (g', m') → PayChain pl g g'
  | [], g, m, ids, g', m', h => by simp only [wpay, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact .refl g
  | p :: ps, g, m, ids, g', m', h => by
    simp only [wpay] at h; split at h
    · rename_i e m1 r hs
      exact .step e g g' (wpstep_payE pl g m ids _ e m1 r hs) (wpay_chain pl src ps _ m1 r g' m' h)
    · cases h

/-- property transport along a payment chain -/
theorem PayChain.pres {pl : Nat} (P : Game → Prop) (hP : ∀ e g, PayE pl e → P g → P (e.run g)) :
    ∀ {g g' : Game}, PayChain pl g g' → P g → P g'
  | _, _, .refl _, h => h
  | _, _, .step e g g' he hc, h => PayChain.pres P hP hc (hP e g he h)

/-- 704.5d at once for a token paid away (a sacrificed token): it ceases to exist before anyone
could see it in the graveyard (own call, HOLES-FILLED: SBAs are checked before the next priority
and the paid ward trigger resolves doing nothing) -/
def tokGone (g : Game) : Game := { g with objs := g.objs.filter fun o => !o.token || onBf o }

/-- 702.21a payment: when the round of passes completes with an unpaid ward trigger x on top,
the controller of the spell/ability it names may (R.wpay) pay its cost R.wcost k with the
objects they pick (R.wpick); paid = the trigger becomes paid (resolves doing nothing); any part
unpayable = nothing happens, so the trigger stays unpaid and counters -/
def wardPay (R : Rules) (c : CS) : CS :=
  match c.ps.s.stack with
  | x :: rest =>
    if !(c.ps.passes + 1 < R.table.n) && isWard x && wardCostOf x != wardN - 1 && R.wpay x then
      let pl := (ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0
      match wpay pl x.1 (R.wcost (wardCostOf x)) c.ps.s.g (c.pools.getD pl {}) (R.wpick x) with
      | some r =>
        { c with pools := c.pools.set pl r.2,
                 ps := { c.ps with s := { c.ps.s with g := tokGone r.1, stack := (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest } } }
      | none => c
    else c
  | [] => c

def TMove.applyT (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) : TMove → CS → CS
  | .base .pass, c => { wardPay R c with ps := gpass R.table R.abil (effT (fun x => (R.eff x, ctr x, cpy x)) dest tgt legal) (wardPay R c).ps }
  | m, c => m.apply R c

/-- wardPay leaves the game alone, or swaps a (non-spell) ward entry on top for its paid twin
after a chain of payment effects (and 704.5d for paid-away tokens) -/
theorem wardPay_cases (R : Rules) (c : CS) : wardPay R c = c ∨
    ∃ (x : Nat × Nat) (rest : List (Nat × Nat)) (P : List Mana) (pl : Nat) (g' : Game), c.ps.s.stack = x :: rest ∧ isWard x = true ∧
      PayChain pl c.ps.s.g g' ∧
      wardPay R c = { c with pools := P, ps := { c.ps with s := { c.ps.s with g := tokGone g', stack := (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest } } } := by
  unfold wardPay; split
  · rename_i x rest hst
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      dsimp only
      split
      · rename_i r hp
        exact Or.inr ⟨x, rest, _, _, r.1, hst, hc.1.1.2, wpay_chain _ _ _ _ _ _ r.1 r.2 hp, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem ward_not_spell (x : Nat × Nat) (h : isWard x = true) : isSpell x = false := by
  simp only [isWard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; simp [isSpell]; omega

theorem wardRaw_not_spell (a sid k : Nat) : isSpell (a, wardRaw sid k) = false := by simp [isSpell, wardRaw]

theorem tokGone_sub (g : Game) : ∀ o ∈ (tokGone g).objs, o ∈ g.objs := fun o ho => (List.mem_filter.mp ho).1

theorem tokGone_tokens (g : Game) : TokensOnBf (tokGone g) := by
  intro o ho ht
  have := (List.mem_filter.mp ho).2; simp [ht, onBf] at this; exact this

theorem tokGone_valid (g : Game) (h : Valid12 g) : Valid12 (tokGone g) :=
  ⟨fun o ho => h.1 o (tokGone_sub g o ho), (List.filter_sublist.map _).nodup h.2⟩

theorem tokGone_v5 (g : Game) (h : Valid₅ g) : Valid₅ (tokGone g) := fun o ho => h o (tokGone_sub g o ho)

theorem tokGone_keeps (g : Game) (h : Valid₅ g) : Keeps g (tokGone g) := by
  intro o ho hz
  refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, rfl, hz⟩
  simp [(h o ho).1 hz]

theorem tokGone_back (g : Game) : Keeps (tokGone g) g := fun o ho hz => ⟨o, tokGone_sub g o ho, rfl, hz⟩

/-- a payment chain keeps ids valid, every stack object, and Valid₅ -/
theorem payChain_ok {pl : Nat} {g g' : Game} (hc : PayChain pl g g') (h : Valid12 g) (h5 : Valid₅ g) :
    Valid12 g' ∧ Keeps g g' ∧ Valid₅ g' :=
  hc.pres (fun x => Valid12 x ∧ Keeps g x ∧ Valid₅ x)
    (fun e x _ hx => ⟨EffI.valid e x hx.1, keeps_trans _ _ _ hx.2.1 (EffI.keeps e x hx.1), EffI.valid5 e x hx.2.2⟩)
    ⟨h, fun o ho hz => ⟨o, ho, rfl, hz⟩, h5⟩

theorem payChain_back {pl : Nat} {g g' : Game} (hc : PayChain pl g g') : Keeps g' g := by
  induction hc with
  | refl _ => exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  | step e g g' _ _ ih => exact keeps_trans _ _ _ ih (EffI.back e g)

theorem wardPay_inv (R : Rules) (c : CS) (h : Inv c) : Inv (wardPay R c) := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, pl, g', hst, hw, hc, e⟩
  · rw [e]; exact h
  · rw [e]
    obtain ⟨hv, hk, h5⟩ := payChain_ok hc h.1 h.2.1.2.1
    refine ⟨tokGone_valid g' hv, ⟨?_, tokGone_v5 g' h5, h.2.1.2.2⟩, tokGone_tokens g'⟩
    intro y hy hs
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [wardRaw_not_spell] at hs; cases hs
    · obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 y (by rw [hst]; exact List.mem_cons_of_mem _ hy) hs
      obtain ⟨o2, ho2, hid2, hz2⟩ := keeps_trans _ _ _ hk (tokGone_keeps g' h5) o ho hz
      exact ⟨o2, ho2, hid2.trans hid, hz2⟩

theorem wardPay_v6 (R : Rules) (c : CS) (h : Valid₆ c.ps.s) : Valid₆ (wardPay R c).ps.s := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, pl, g', hst, hw, hc, e⟩
  · rw [e]; exact h
  · rw [e]
    intro o ho hz
    obtain ⟨o1, ho1, hid, hz1⟩ := keeps_trans _ _ _ (tokGone_back g') (payChain_back hc) o ho hz
    have hm := h o1 ho1 hz1
    rw [hst, hid] at hm
    rcases List.mem_cons.mp hm with e2 | hm
    · have := ward_not_spell x hw; rw [← e2] at this; simp [isSpell] at this
    · exact List.mem_cons_of_mem _ hm

def tplayT (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (ms : List TMove) (c : CS) : CS :=
  ms.foldl (fun c m => TMove.applyT R ctr cpy dest tgt legal m c) c

theorem gpassT_v6 (t abil) (tbl dest tgt legal) (c : CS) (h : Valid₆ c.ps.s) :
    Valid₆ (gpass t abil (effT tbl dest tgt legal) c.ps).s := by
  unfold gpass; split
  · exact h
  · split
    · exact h
    · show Valid₆ (resolveTop abil (effT tbl dest tgt legal) t.n c.ps.active c.ps.s)
      unfold resolveTop; split
      · exact h
      · rename_i x rest hst
        exact window_v6 abil _ _ _ (effT_v6 tbl dest tgt legal c.ps.s x rest hst h)

/-- MAIN THEOREM (current): targets with fizzling, counters, copies, spells leaving the stack,
combat, turn steps, SBAs and triggers: from any valid start, every input sequence keeps all six
invariants (ids unique and below the counter, every spell entry has its card on the stack and
vice versa, no token off the battlefield, no spell trigger pending) -/
theorem tplayT_ok (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), Inv c → Valid₆ c.ps.s →
      Inv (tplayT R ctr cpy dest tgt legal ms c) ∧ Valid₆ (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], c, h, h6 => ⟨h, h6⟩
  | m :: ms, c, h, h6 => by
    show Inv (tplayT R ctr cpy dest tgt legal ms (m.applyT R ctr cpy dest tgt legal c)) ∧
      Valid₆ (tplayT R ctr cpy dest tgt legal ms (m.applyT R ctr cpy dest tgt legal c)).ps.s
    apply tplayT_ok R ctr cpy dest tgt legal ms
    · unfold TMove.applyT; split
      · exact gpass_T3 _ _ _ (effT_T2 _ _ _ _) _ (wardPay_inv R c h)
      · exact tmove_inv R _ c h
    · unfold TMove.applyT; split
      · exact gpassT_v6 _ _ _ _ _ _ _ (wardPay_v6 R c h6)
      · rename_i hne
        have := tmoveF_v6 R ctr cpy dest m c h6
        unfold TMove.applyF at this; split at this
        · rename_i hne2; simp_all
        · exact this

/-! ## combat record: attackers and blocks ride along with the game -/

/-- replacement effects in force (614): chosen order and the effects, read off the game -/
structure RCtx where
  pick : Nat → List (Rep Prim) → Prim → Nat := fun _ _ _ => 0   -- 616.1: the choosing player (first argument) picks the replacement
  reps : Game → List (Rep Prim) := fun _ => []
  drawR : Game → Nat → Option EffI := fun _ _ => none   -- 614.11: "instead of drawing, ..."

/-- 616.1 with reword 86: the player who chooses among replacement effects for one combat damage
event (dealer, recipient, amount): the affected player (the damaged player, or the controller
of the damaged permanent); if no affected object exists, the controller of the source that
generates the event (reword 86), seat 0 if that is gone too -/
def chooser (g : Game) (a : Nat × Tgt × Nat) : Nat :=
  match a.2.1 with
  | .pl p => p
  | .obj t => match permOf g t with
    | some o => o.ctrl
    | none => ((permOf g a.1).map (·.ctrl)).getD 0

/-- combat damage through replacement/prevention (614, 615); each event's replacements are
chosen by its 616.1 chooser -/
def damageStepR (X : RCtx) (g : Game) (dealers : List Nat) (asg : List (Nat × Tgt × Nat)) : Game :=
  (asg.filter (dealsNow g dealers)).foldl (fun h a => primR (X.pick (chooser g a)) (X.reps g) a.1 h (toPrim a)) g

theorem primR_zt (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) :
    (primR pick rs src g q).objs.map zt = g.objs.map zt := by
  unfold primR; split
  · rfl
  · exact prim_zt src g _

theorem runPrimsR_facts (pick) (rs : List (Rep Prim)) (src : Nat) : ∀ (ps : List Prim) (g : Game),
    (runPrimsR pick rs src g ps).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (runPrimsR pick rs src g ps).fresh = g.fresh ∧ (runPrimsR pick rs src g ps).objs.map zt = g.objs.map zt
  | [], g => ⟨rfl, rfl, rfl⟩
  | q :: qs, g => by
    have ih := runPrimsR_facts pick rs src qs (primR pick rs src g q)
    have hf : (primR pick rs src g q).fresh = g.fresh := by
      unfold primR; split
      · rfl
      · exact (prim_keeps_ids src g _).2
    simp only [runPrimsR, List.foldl_cons] at ih ⊢
    exact ⟨ih.1.trans (primR_keeps_ids pick rs src g q), ih.2.1.trans hf, ih.2.2.trans (primR_zt pick rs src g q)⟩

theorem dmgFold_facts (X : RCtx) (g0 : Game) : ∀ (l : List (Nat × Tgt × Nat)) (g : Game),
    (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0) a.1 h (toPrim a)) g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0) a.1 h (toPrim a)) g).fresh = g.fresh ∧
    (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0) a.1 h (toPrim a)) g).objs.map zt = g.objs.map zt
  | [], g => ⟨rfl, rfl, rfl⟩
  | a :: l, g => by
    have ih := dmgFold_facts X g0 l (primR (X.pick (chooser g0 a)) (X.reps g0) a.1 g (toPrim a))
    have e := runPrimsR_facts (X.pick (chooser g0 a)) (X.reps g0) a.1 [toPrim a] g
    simp only [runPrimsR, List.foldl_cons, List.foldl_nil] at e
    simp only [List.foldl_cons]
    exact ⟨ih.1.trans e.1, ih.2.1.trans e.2.1, ih.2.2.trans e.2.2⟩

theorem damageR_ok (X : RCtx) (ds asg) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (damageStepR X c.ps.s.g ds asg) c) ∧ Valid₆ (setGame (damageStepR X c.ps.s.g ds asg) c).ps.s := by
  have f := dmgFold_facts X c.ps.s.g (asg.filter (dealsNow c.ps.s.g ds)) c.ps.s.g
  exact ⟨setGame_inv _ c h f.1 f.2.1 f.2.2, v6_of_back c.ps.s _ (keeps_of_map _ _ f.1.symm) (fun x hx _ => hx) h6⟩

structure CC where
  c   : CS
  atk : List Nat := []
  blk : List (Nat × Nat) := []
  stage : Nat := 0                 -- 510.4: damage steps already dealt this combat
  snapFS : List Nat := []
  snapDS : List Nat := []
  dfd : Nat → ATgt := fun _ => .pl 0  -- 506.2/508.1b: the player, planeswalker or battle each attacker attacks
  prot : Nat → Option Nat := fun _ => none  -- 310.11a: the protector of each battle (none = not a protected battle)
  bands : List (List Nat) := []    -- 702.22c: attacking bands (declared with the attack)
  ddef : ATgt → Option Nat := fun _ => none   -- 508.5: the defending player behind each attack target, as at declaration
  joined : Nat := 0   -- 508.4: how many Game.joinAtk entries combat has already absorbed

/-- 702.22c/d: a declared band is accepted if it has 2+ distinct attacking members, none already
in a band, at most one without banding, all attacking the same player/planeswalker/battle -/
def addBand (g : Game) (atk : List Nat) (dfd : Nat → ATgt) (acc : List (List Nat)) (b : List Nat) : List (List Nat) :=
  if decide (2 ≤ b.length) && b.eraseDups.length == b.length && b.all atk.contains &&
     b.all (fun a => !acc.any (·.contains a)) &&
     Band.bandOK (fun a => (permOf g a).any (·.has SB.Flag.banding)) b &&
     b.all (fun a => dfd a == dfd (b.headD 0))
  then acc ++ [b] else acc

inductive CMove where
  | t (m : TMove)
  | block (dp : Nat) (B : List (Nat × Nat))
  | attackAt (ap : Nat) (as : List (Nat × ATgt))   -- 508.1b: (attacker, what it attacks)
  | draw (ap : Nat)
  | fight (dp : Nat) (asg : List (Nat × Tgt × Nat))
  | protect (who b pl : Nat)   -- 310.11a: player who, the Siege battle b's controller, names its protector pl
  | band (ap : Nat) (bs : List (List Nat))   -- 702.22c: the attacking player forms bands

def attackersOK (ap : Nat) (as : List Nat) (g : Game) : List Nat := as.filter (eligible g ap).contains

/-- 506.4: i is still a creature on the battlefield (else it is removed from combat) -/
def onBfId (g : Game) (i : Nat) : Bool := g.objs.any fun o => o.p.id == i && onBf o && o.p.isCreature

/-- 506.4: a permanent that left the battlefield (or became a new object) or stopped being a
creature is removed from combat -/
def prune (s : CC) : CC :=
  let a' := s.atk.filter (onBfId s.c.ps.s.g)
  { s with atk := a', blk := s.blk.filter fun b => onBfId s.c.ps.s.g b.1 && a'.contains b.2 }

/-- 510.1: an attacker hits the defending player if unblocked, else one of its blockers;
a blocker hits the attacker it blocks -/
def combatLegal (atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) : Nat × Tgt × Nat → Bool
  | (src, .pl p, _) => atk.contains src && !(blk.any (·.2 == src)) && dfd src == .pl p
  | (src, .obj t, _) => (atk.contains src && blk.contains (t, src)) || blk.contains (src, t) ||
      -- 510.1a: an unblocked attacker hits the planeswalker or battle it attacks
      (atk.contains src && !(blk.any (·.2 == src)) && (dfd src == .pw t || dfd src == .battle t))

/-- the attacked planeswalker or battle, if any -/
def atkObj : ATgt → Option Nat
  | .pl _ => none | .pw i => some i | .battle i => some i

/-- 702.19c/510.1a: where an attacker's damage beyond its blockers goes — the attacked player,
planeswalker or battle -/
def toExcessC (dfd : Nat → ATgt) (e : Nat × Tgt × Nat) : Bool :=
  match e.2.1 with
  | .pl p => dfd e.1 == .pl p
  | .obj t => atkObj (dfd e.1) == some t

/-- 506.2: the player behind an attack target: the player, the planeswalker's controller,
the battle's protector (310.11a) -/
def defOf (g : Game) (prot : Nat → Option Nat) : ATgt → Option Nat
  | .pl p => some p
  | .pw i => (permOf g i).map (·.ctrl)
  | .battle i => prot i

/-- 506.3/508.1b: an attacker may attack an opponent seated at the table, a planeswalker an
opponent controls, or a battle an opponent protects (310.8) -/
def atkTgtOK (g : Game) (prot : Nat → Option Nat) (n ap : Nat) (t : ATgt) : Bool :=
  (match t with
    | .pl _ => true
    | .pw i => (permOf g i).any (·.pw)
    | .battle i => (permOf g i).any (·.siege)) &&
  (defOf g prot t).any fun d => d != ap && decide (d < n)

def blockersOfA (blk : List (Nat × Nat)) (a : Nat) : List Nat := (blk.filter (·.2 == a)).map (·.1)

def blkListC (g : Game) (blk : List (Nat × Nat)) (a : Nat) : List CR.Blocker :=
  (blockersOfA blk a).filterMap fun b => (permOf g b).map fun p => ⟨b, (p.tough - (p.damage : Int)).toNat⟩

def assignOfC (g : Game) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) (a : Nat) : CR.Assign :=
  ⟨(blkListC g blk a).map (fun b => ((asg.filter fun e => e.1 == a && e.2.1 == .obj b.id).map (·.2.2)).sum),
   ((asg.filter fun e => e.1 == a && toExcessC dfd e).map (·.2.2)).sum⟩

def powerOf (g : Game) (i : Nat) : Nat := match permOf g i with | some p => p.power | none => 0

/-- 510.1a/c/d, 702.19b: every attacker's split is legal (Combat.legal) and every blocker
assigns exactly its power, all to the attacker it blocks -/
def amountsOKC (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) : Bool :=
  atk.all (fun a => !ds.contains a || CR.legal (atkOf g a) (blkListC g blk a) (!(blockersOfA blk a).isEmpty) (assignOfC g blk dfd asg a)) &&
  blk.all (fun b => !ds.contains b.1 || ((asg.filter (·.1 == b.1)).map (·.2.2)).sum == powerOf g b.1)

/-- the damage a fight really deals: nothing at all unless the whole assignment is legal -/
def fightAsg (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) :
    List (Nat × Tgt × Nat) :=
  if asg.all (fun e => ds.contains e.1 && combatLegal atk blk dp e) && amountsOKC g ds atk blk dp asg then asg else []

/-- 510.4/702.7: who deals damage in this combat damage step -/
def stepDealersC (s : CC) : List Nat :=
  let g := s.c.ps.s.g
  let cs := s.atk ++ s.blk.map (·.1)
  if s.stage = 0 then (strikeSteps cs (kwNow g) (kwNow g) (alive g)).headD []
  else (strikeSteps cs (fun c => ⟨s.snapFS.contains c, s.snapDS.contains c⟩) (kwNow g) (alive g)).getD 1 []

/-- after the first step: one more step only if someone had first or double strike -/
def nextStage (s : CC) : Nat :=
  if s.stage = 0 && (s.atk ++ s.blk.map (·.1)).any (fun c => (kwNow s.c.ps.s.g c).fs || (kwNow s.c.ps.s.g c).ds)
  then 1 else 2

/-- 504.1 / 121.1 a draw, unless replaced (614.11) -/
def drawC (X : RCtx) (ap : Nat) (g : Game) : Game :=
  match X.drawR g ap with
  | some e => e.run g
  | none => drawG ap g

theorem drawL_eq (ap f : Nat) : ∀ l : List GO,
    drawL ap f l = firstTo (fun o => o.zone != .stack && isLib ap o) .hand f l
  | [] => rfl
  | o :: os => by
    have hq : (o.zone != .stack && isLib ap o) = isLib ap o := by
      unfold isLib; cases hz : o.zone <;> simp
    simp only [drawL, firstTo, hq]
    split
    · rename_i hl
      have hz : o.zone = .library := by unfold isLib at hl; simp at hl; exact hl.1
      rw [hz]
    · rw [drawL_eq ap f os]

theorem drawG_eff (ap : Nat) (g : Game) (h : (drawL ap g.fresh g.objs).isSome) :
    drawG ap g = (EffI.first (isLib ap) .hand).run g := by
  simp only [EffI.run, if_neg (by decide : ¬ (Zone.hand = Zone.stack ∨ Zone.hand = Zone.outside))]
  rw [show (fun o : GO => o.zone != Zone.stack && (nbf Zone.hand o && isLib ap o)) =
      (fun o => o.zone != .stack && isLib ap o) from rfl]
  simp only [drawG, moveFirst, ← drawL_eq]
  cases hd : drawL ap g.fresh g.objs with
  | none => simp [hd] at h
  | some r => rfl

theorem drawC_facts (X : RCtx) (ap : Nat) (g : Game) (h : Valid12 g) :
    Valid12 (drawC X ap g) ∧ Keeps g (drawC X ap g) ∧ Keeps (drawC X ap g) g ∧
    (Valid₅ g → Valid₅ (drawC X ap g)) := by
  unfold drawC; split
  · rename_i e _
    exact ⟨e.valid g h, EffI.keeps e g h, EffI.back e g, EffI.valid5 e g⟩
  · by_cases hs : (drawL ap g.fresh g.objs).isSome
    · rw [drawG_eff ap g hs]
      exact ⟨EffI.valid _ g h, EffI.keeps _ g h, EffI.back _ g, EffI.valid5 _ g⟩
    · have hn : drawL ap g.fresh g.objs = none := by simpa using hs
      simp only [drawG, hn]
      exact ⟨h, fun o ho hz => ⟨o, ho, rfl, hz⟩, fun o ho hz => ⟨o, ho, rfl, hz⟩, id⟩

/-- 509.1a perfected with 506.4c/508.5 (HOLES #57): the player who may block attacker a is the
player it attacks now (509.1a); if its planeswalker/battle is gone (506.4c) it is still the
defending player declared for it (508.5) -/
def blkDef (s : CC) (a : Nat) : Option Nat := (defOf s.c.ps.s.g s.prot (s.dfd a)).or (s.ddef (s.dfd a))

def CMove.apply0 (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) : CMove → CC → CC
  | .t (.attack ap as), s =>
    { s with
      c := (TMove.attack ap as).applyT R ctr cpy dest tgt legal s.c,
      atk := attackersOK ap as s.c.ps.s.g, blk := [],
      dfd := fun _ => .pl ((ap + 1) % R.table.n), stage := 0, snapFS := [], snapDS := [], bands := [], ddef := fun _ => some ((ap + 1) % R.table.n) }
  | .attackAt ap as, s =>
    -- 506.3/508.1b: each attacker attacks an opponent, an opponent's planeswalker or an opponent-protected battle
    let ok := as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2
    { s with
      c := (TMove.attack ap (ok.map (·.1))).applyT R ctr cpy dest tgt legal s.c,
      atk := attackersOK ap (ok.map (·.1)) s.c.ps.s.g, blk := [],
      dfd := fun a => ((ok.find? (·.1 == a)).map (·.2)).getD (.pl ((ap + 1) % R.table.n)),
      stage := 0, snapFS := [], snapDS := [], bands := [],
      ddef := defOf s.c.ps.s.g s.prot }
  | .t .cleanup, s =>
    { s with
      c := TMove.cleanup.applyT R ctr cpy dest tgt legal s.c, atk := [], blk := [],
      stage := 0, snapFS := [], snapDS := [], bands := [] }
  | .t m, s => { s with c := m.applyT R ctr cpy dest tgt legal s.c }
  -- 509.1a/802.4: untapped creatures of the player defending against that attacker (the attacked
  -- player, planeswalker controller or battle protector), each blocking a declared attacker
  -- 702.22h: a creature blocking one member of a band blocks every member of it
  -- 702.14c/702.16e: a declared block must also pass evOK (landwalk, protection; live kwP6);
  -- the band extension (702.22h) is not a declaration, so the outer filter is 509.1a only
  | .block _ B, s => { s with blk := (Band.extend s.bands (B.filter fun b =>
      ((blkDef s b.2).any fun d => (eligibleB s.c.ps.s.g d s.atk).contains b) && evOK s.c.ps.s.g b.1 b.2)).filter fun b =>
      ((blkDef s b.2).any fun d => (eligibleB s.c.ps.s.g d s.atk).contains b) }
  -- 702.22c/d: bands among the declared attackers, declared with them
  | .band _ bs, s => { s with bands := bs.foldl (addBand s.c.ps.s.g s.atk s.dfd) [] }
  -- 310.11a: as a Siege enters, its controller chooses an opponent to protect it (once)
  | .protect who b pl, s =>
    if (permOf s.c.ps.s.g b).any (fun p => p.siege && p.ctrl == who && p.ctrl != pl) && decide (pl < R.table.n) && s.prot b == none
    then { s with prot := fun x => if x = b then some pl else s.prot x } else s
  | .draw ap, s =>   -- then SBAs and triggers before anyone gets priority (117.5)
    let c1 := setGame (drawC X ap s.c.ps.s.g) s.c
    { s with c := { c1 with ps := { c1.ps with s := window (wsys R.abil) R.table.n ap c1.ps.s } } }
  | .fight dp asg, s =>
    if s.stage < 2 then
      let ds := stepDealersC s
      let g := s.c.ps.s.g
      let cs := s.atk ++ s.blk.map (·.1)
      { s with c := setGame (damageStepR X g ds (fightAsg g ds s.atk s.blk s.dfd asg)) s.c, stage := nextStage s,
               snapFS := if s.stage = 0 then cs.filter (fun c => (kwNow g c).fs) else s.snapFS,
               snapDS := if s.stage = 0 then cs.filter (fun c => (kwNow g c).ds) else s.snapDS }
    else s

/-- 508.4: what a joinAtk entry attacks -/
def joinTgt : Nat × Nat → ATgt
  | (0, n) => .pl n | (1, n) => .pw n | (_, n) => .battle n

/-- 508.4: creatures put onto the battlefield attacking join combat without being declared (no
508.1 costs or restrictions, no "whenever attacks" triggers); 508.4c a noncreature never joins -/
def absorb (s : CC) : CC :=
  let g := s.c.ps.s.g
  let nw := (g.joinAtk.drop s.joined).filter fun e => onBfId g e.1 && !s.atk.contains e.1
  { s with atk := s.atk ++ nw.map (·.1), joined := g.joinAtk.length,
           dfd := fun i => match nw.find? (·.1 == i) with
             | some e => joinTgt e.2 | none => s.dfd i }

def CMove.apply (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (m : CMove) (s : CC) : CC :=
  prune (absorb (m.apply0 R ctr cpy dest tgt legal X s))

/-- everything in combat is a permanent on the battlefield, and every block names an attacker -/
def CombatOK (s : CC) : Prop :=
  (∀ a ∈ s.atk, onBfId s.c.ps.s.g a = true) ∧
  (∀ b ∈ s.blk, onBfId s.c.ps.s.g b.1 = true ∧ b.2 ∈ s.atk)

theorem prune_ok (s : CC) : CombatOK (prune s) := by
  refine ⟨fun a ha => (List.mem_filter.mp ha).2, fun b hb => ?_⟩
  simp only [prune, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hb
  exact ⟨hb.2.1, List.mem_filter.mpr hb.2.2⟩

/-- THEOREM: after every move, combat only contains permanents on the battlefield and blocks
always name a current attacker (506.4, 509.1a) -/
theorem cmove_combat (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) :
    CombatOK (m.apply R ctr cpy dest tgt legal X s) := prune_ok _

/-- every block names a declared attacker and was made by an untapped defending creature -/
def BlocksOK (s : CC) : Prop := ∀ b ∈ s.blk, b.2 ∈ s.atk

theorem cmove_blocks (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : BlocksOK s) :
    BlocksOK (m.apply0 R ctr cpy dest tgt legal X s) := by
  cases m with
  | t m =>
    cases m with
    | attack ap as => intro b hb; cases hb
    | cleanup => intro b hb; cases hb
    | base _ => exact h
    | untap _ => exact h
    | damage _ _ => exact h
    | check _ _ => exact h
  | fight _ _ => simp only [CMove.apply0]; split <;> exact h
  | draw _ => exact h
  | protect _ _ _ => simp only [CMove.apply0]; split <;> exact h
  | block dp B =>
    intro b hb
    have h1 := (List.mem_filter.mp hb).2
    simp only [Option.any_eq_true] at h1
    obtain ⟨d, _, h2⟩ := h1
    simp only [eligibleB, List.contains_iff_mem, List.mem_flatMap, List.mem_map] at h2
    obtain ⟨_, _, a, ha, e⟩ := h2
    rw [← e]; exact ha
  | attackAt _ _ => intro b hb; cases hb
  | band _ _ => exact h

/-- declared attackers really were eligible when declared (508.1a) -/
theorem attackers_eligible (ap : Nat) (as : List Nat) (g : Game) :
    ∀ a ∈ attackersOK ap as g, a ∈ eligible g ap := by
  intro a ha; simp only [attackersOK, List.mem_filter, List.contains_iff_mem] at ha; exact ha.2

theorem cmove_ok (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : Inv s.c) (h6 : Valid₆ s.c.ps.s) :
    Inv (m.apply R ctr cpy dest tgt legal X s).c ∧ Valid₆ (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show Inv (m.apply0 R ctr cpy dest tgt legal X s).c ∧ Valid₆ (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tplayT_ok R ctr cpy dest tgt legal [m] s.c h h6
    cases m <;> exact this
  | block dp B => exact ⟨h, h6⟩
  | band _ _ => exact ⟨h, h6⟩
  | protect _ _ _ => show Inv (CMove.apply0 R ctr cpy dest tgt legal X (.protect _ _ _) s).c ∧ _; simp only [CMove.apply0]; split <;> exact ⟨h, h6⟩
  | attackAt ap as =>
    have r := tplayT_ok R ctr cpy dest tgt legal
      [.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))] s.c h h6
    simp only [CMove.apply0]; exact r
  | draw ap =>
    have f := drawC_facts X ap s.c.ps.s.g h.1
    have hw : WinOK (setGame (drawC X ap s.c.ps.s.g) s.c).ps.s := by
      refine ⟨?_, f.2.2.2 h.2.1.2.1, h.2.1.2.2⟩
      intro x hx hsp
      obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 x hx hsp
      obtain ⟨o', ho', hid', hz'⟩ := f.2.1 o ho hz
      exact ⟨o', ho', hid'.trans hid, hz'⟩
    have w := window_valid4 R.abil R.table.n ap _ hw
    refine ⟨⟨window_valid R.abil _ _ _ f.1, ⟨w.1, w.2, ?_⟩, window_tokens R.abil _ _ _⟩, ?_⟩
    · intro v hv
      have e : (window (wsys R.abil) R.table.n ap (setGame (drawC X ap s.c.ps.s.g) s.c).ps.s).pend = [] :=
        (game_window_ready R.abil R.table.n ap (setGame (drawC X ap s.c.ps.s.g) s.c).ps.s).2
      simp only [CMove.apply0] at hv; rw [e] at hv; cases hv
    · exact window_v6 R.abil _ _ _ (v6_of_back s.c.ps.s _ f.2.2.1 (fun x hx _ => hx) h6)
  | fight dp asg =>
    show Inv (CMove.apply0 R ctr cpy dest tgt legal X (.fight dp asg) s).c ∧ _
    simp only [CMove.apply0]; split
    · exact damageR_ok X _ _ s.c h h6
    · exact ⟨h, h6⟩

/-- THEOREM (510.1): damage a fight deals is all-or-nothing: if anything is dealt, every
entry follows the declared blocks and every attacker's and blocker's amounts are legal -/
theorem fight_follows (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat))
    (hne : fightAsg g ds atk blk dp asg ≠ []) :
    fightAsg g ds atk blk dp asg = asg ∧ (∀ e ∈ asg, ds.contains e.1 = true ∧ combatLegal atk blk dp e = true) ∧
      amountsOKC g ds atk blk dp asg = true := by
  unfold fightAsg at *
  split at hne
  · rename_i h
    have h' := h
    simp only [Bool.and_eq_true, List.all_eq_true] at h'
    exact ⟨if_pos h, fun e he => by simpa using h'.1 e he, h'.2⟩
  · exact absurd rfl hne

/-- 510.4: never a third combat damage step -/
theorem no_third_fight (R ctr cpy dest tgt legal X) (dp asg) (s : CC) (h : 2 ≤ s.stage) :
    CMove.apply0 R ctr cpy dest tgt legal X (.fight dp asg) s = s := by
  simp only [CMove.apply0]; rw [if_neg (by omega)]

/-- a new attack declaration and the cleanup step both start combat afresh (stage 0) -/
theorem attack_resets (R ctr cpy dest tgt legal X) (ap as) (s : CC) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.t (.attack ap as)) s).stage = 0 := rfl

theorem cleanup_resets (R ctr cpy dest tgt legal X) (s : CC) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.t .cleanup) s).stage = 0 ∧
    (CMove.apply0 R ctr cpy dest tgt legal X (.t .cleanup) s).atk = [] := ⟨rfl, rfl⟩

/-! ## 614.6 zone-change replacement on effects ("exile it instead"): a rewrite of the effect
itself, so every invariant proven for effects holds for the replaced one too -/

def _root_.CR.GameValid.EffI.replZ (f : Nat → Zone → Zone) : EffI → EffI
  | .leave t z => .leave t (f t z)
  | .first q z => .first q (f 0 z)     -- mill/discard/search: card-independent replacement ("exile instead")
  | .move t z => .move t (f t z)
  | .fromOut pl q z => .fromOut pl q (f 0 z)   -- 614.6: "put ... instead" applies to cards coming in too
  | .seq a b => .seq (a.replZ f) (b.replZ f)
  | .under e pl => .under (e.replZ f) pl
  | .bind e k => .bind (e.replZ f) (fun n => (k n).replZ f)
  | .choose pl k imp d n fe o => .choose pl k imp d n fe (fun i => (o i).replZ f)
  | e => e

/-- 614.6: a replaced move goes where the replacement says (unless that would be the stack) -/
theorem replZ_leave (f : Nat → Zone → Zone) (g : Game) (t : Nat) (z : Zone) (h : f t z ≠ .stack)
    (h' : f t z ≠ .outside) : ((EffI.leave t z).replZ f).run g = moveBf g t (f t z) := by
  simp [EffI.replZ, EffI.run, h, h']

/-- with no replacement, effects are untouched -/
theorem replZ_id : ∀ (e : EffI), e.replZ (fun _ z => z) = e
  | .leave _ _ => rfl
  | .first _ _ => rfl
  | .move _ _ => rfl
  | .seq a b => by simp [EffI.replZ, replZ_id a, replZ_id b]
  | .prims _ _ => rfl
  | .token _ => rfl
  | .tap _ _ => rfl
  | .control _ _ => rfl
  | .desig _ _ _ => rfl
  | .animate _ => rfl
  | .typeC _ _ _ _ _ _ _ _ => rfl
  | .joinAtk _ _ _ => rfl
  | .fromOut _ _ _ => rfl
  | .book _ _ => rfl
  | .delay _ _ _ _ _ => rfl
  | .attach _ _ => rfl
  | .attachP _ _ => rfl
  | .putOnto _ _ => rfl
  | .putOntoC _ => rfl
  | .bottom _ _ => rfl
  | .under e _ => by simp [EffI.replZ, replZ_id e]
  | .bind e k => by
      simp only [EffI.replZ, replZ_id e]; congr 1; funext n; exact replZ_id (k n)
  | .choose pl k imp d n fe o => by
      simp only [EffI.replZ]; congr 1; funext i; exact replZ_id (o i)

/-- a card table with replacements applied is still a card table: the main theorem covers it -/
theorem replaced_game_ok (R : Rules) (f : Nat → Zone → Zone) (ctr cpy dest tgt legal) (ms : List TMove) (c : CS)
    (h : Inv c) (h6 : Valid₆ c.ps.s) :
    let R' := { R with eff := fun x => (R.eff x).replZ f }
    Inv (tplayT R' ctr cpy dest tgt legal ms c) ∧ Valid₆ (tplayT R' ctr cpy dest tgt legal ms c).ps.s :=
  tplayT_ok _ ctr cpy dest tgt legal ms c h h6

/-- 614.6 on SBA deaths: a dying permanent goes where its replacement says (exile, hand,
library), otherwise to the graveyard; it never stays on the battlefield or reaches the stack -/
theorem death_replaced (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) :
    Gm.act V o = some { o with zone := deathZ o.dz, p := ({ o.p with ctrl := o.owner }).reborn } := by
  simp [Gm.act, hb, hd]

theorem death_exiled (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) (hx : o.dz = .exile) :
    ∃ o', Gm.act V o = some o' ∧ o'.zone = .exile := ⟨_, death_replaced V o hb hd, by simp [hx, deathZ]⟩

/-! ## THE HEADLINE: a whole game from a fresh start -/

def cplay (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ms : List CMove) (s : CC) : CC :=
  ms.foldl (fun s m => m.apply R ctr cpy dest tgt legal X s) s

/-- the complete validity statement for one state -/
def AllValid (s : CC) : Prop := Inv s.c ∧ Valid₆ s.c.ps.s ∧ CombatOK s

theorem cplay_ok (R ctr cpy dest tgt legal X) : ∀ (ms : List CMove) (s : CC), ms ≠ [] →
    Inv s.c → Valid₆ s.c.ps.s → AllValid (cplay R ctr cpy dest tgt legal X ms s)
  | [], _, h, _, _ => absurd rfl h
  | [m], s, _, h, h6 =>
    have r := cmove_ok R ctr cpy dest tgt legal X m s h h6
    ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X m s⟩
  | m :: m' :: ms, s, _, h, h6 =>
    have r := cmove_ok R ctr cpy dest tgt legal X m s h h6
    cplay_ok R ctr cpy dest tgt legal X (m' :: ms) _ (by simp) r.1 r.2

/-- MAIN THEOREM. Start a game with objects numbered 0..n-1, nothing on the stack, no tokens.
Then for ANY card pool written in the effect language (with counters, copies, targets,
replacement and prevention effects, draw replacements) and ANY sequence of inputs — casting,
activating, mana, passing priority, untap, draw, attacks, blocks, first/double-strike combat
damage, SBA checks, cleanup — every reachable state is valid:
* object ids are unique and below the id counter (400.7),
* every spell entry on the stack has its card on the stack, and every card on the stack has its entry,
* no token exists outside the battlefield and none is ever on the stack (111.7, 704.5d),
* no ability waits to be put on the stack across a priority window,
* combat only holds permanents on the battlefield, and every block names a current attacker. -/
theorem no_invalid_game_state (R ctr cpy dest tgt legal X) (ms : List CMove) (s : CC) (hms : ms ≠ [])
    (hid : s.c.ps.s.g.objs.map (·.p.id) = List.range s.c.ps.s.g.objs.length)
    (hf : s.c.ps.s.g.fresh = s.c.ps.s.g.objs.length) (hst : s.c.ps.s.stack = []) (hp : s.c.ps.s.pend = [])
    (ht : ∀ o ∈ s.c.ps.s.g.objs, o.token = false) (hz : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .stack)
    (hn : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .outside) :
    AllValid (cplay R ctr cpy dest tgt legal X ms s) :=
  cplay_ok R ctr cpy dest tgt legal X ms s hms (start_inv s.c hid hf hst hp ht hn)
    (fun o ho hzs => absurd hzs (hz o ho))

/-! ## priority bookkeeping stays in range (117) -/

def PrioOK (n : Nat) (c : CS) : Prop := c.ps.holder < n ∧ c.ps.active < n ∧ c.ps.passes < n

theorem gpass_prio (t : CR.Table) (abil eff) (c : CS) (h : PrioOK t.n c) :
    PrioOK t.n { c with ps := gpass t abil eff c.ps } := by
  unfold PrioOK gpass; split
  · rename_i hlt
    exact ⟨Nat.mod_lt _ t.hn, h.2.1, hlt⟩
  · split
    · exact ⟨h.1, h.2.1, t.hn⟩
    · exact ⟨h.2.1, h.2.1, t.hn⟩

theorem cast_prio (cost sorc mp) (c : CS) (pl i n : Nat) (hn : 0 < n) (h : PrioOK n c) :
    PrioOK n (Gm.cast cost sorc mp c pl i) := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact ⟨h.1, h.2.1, hn⟩

theorem activate_prio (abil m) (c : CS) (pl src k n : Nat) (cs : List Nat) (hn : 0 < n) (h : PrioOK n c) :
    PrioOK n (activate abil m c pl src k cs) := by
  unfold activate
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact ⟨h.1, h.2.1, hn⟩

theorem activateMana_prio (mab paying) (c : CS) (pl src k n : Nat) (h : PrioOK n c) :
    PrioOK n (activateMana mab paying c pl src k) := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact h

theorem cmove_prio (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : PrioOK R.table.n s.c) :
    PrioOK R.table.n (m.apply R ctr cpy dest tgt legal X s).c := by
  have hn := R.table.hn
  show PrioOK R.table.n (m.apply0 R ctr cpy dest tgt legal X s).c
  cases m with
  | t m =>
    cases m with
    | base m =>
      cases m with
      | cast pl i => exact cast_prio _ _ _ s.c pl i _ hn h
      | act pl src k cs => exact activate_prio _ _ s.c pl src k _ cs hn h
      | mana pl src k paying => exact activateMana_prio _ _ s.c pl src k _ h
      | pass => exact gpass_prio _ _ _ _ (by
          rcases wardPay_cases R s.c with e | ⟨x, rest, P, _, _, _, _, _, e⟩ <;> rw [e] <;> exact h)
    | untap _ => exact h
    | cleanup => exact h
    | attack _ _ => exact h
    | damage _ _ => exact h
    | check _ _ => exact h
  | block _ _ => exact h
  | attackAt _ _ => exact h
  | fight _ _ => simp only [CMove.apply0]; split <;> exact h
  | draw _ => exact h
  | band _ _ => exact h
  | protect _ _ _ => simp only [CMove.apply0]; split <;> exact h

end CR.GameValidStack
