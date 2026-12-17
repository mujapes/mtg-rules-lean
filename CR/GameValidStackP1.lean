import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
-- part 1 of CR.GameValidStack (lines 13-335 of the pre-split file; kernel/notes/module-splits.md)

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

/-- The two target kinds for the enchant restriction of an Aura.
Only live, phased-in battlefield permanents can be enchanted here. -/
def enchantTargetOK (g : Game) (hostView : GO → SB.Perm) (aura : SB.Perm) : Tgt → Bool
  | .pl player => aura.enchK == 4 && (g.pls[player]?).any (! ·.lost)
  | .obj id =>
    (findBf g id).any fun host =>
      !(g.out.any (·.1 == id)) && SB.hostA aura (hostView host)

/-- 608.2b and 702.5a: recheck a face-up Aura spell's own restriction
against the target's current characteristics before it can resolve. -/
def stackAuraTargetOK (g : Game) (source : GO) (target : Tgt) : Bool :=
  let aura := l1 g source.p
  source.zone != .stack || downNow g source.p.id || !aura.aura ||
    enchantTargetOK g (fun host =>
      let now := UNow.uNow g.tbase g host host.p.id
      { host.p with
        ctype := now.ty.ctype, creatureOrBattle := now.ty.cre, subs := now.ty.subs
        ctrl := now.ctrl, kw := now.kw, color := now.col }) { aura with ctrl := source.p.ctrl } target

/-- the target rule the loop applies: card part `legal` AND the general part for source id src
(the object anywhere in the game: last known information if it left, 113.7a) -/
def legalG (legal : Game → Tgt → Bool) (g : Game) (src : Nat) (t : Tgt) : Bool :=
  legal g t && match objById g src with
    | some s => tgtGen g s.p t && stackAuraTargetOK g s t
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
    (h2 : Valid₂ s.g) (h4 : Valid₄ s) (caster : Option Nat := none) :
    Valid₄ { s with g := toStack s.g o caster, stack := (s.g.fresh, 0) :: s.stack } := by
  intro x hx hs
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨stackCard s.g o caster, by simp [toStack], rfl, rfl⟩
  · obtain ⟨y, hy, hid, hyz⟩ := h4 x hx hs
    refine ⟨y, ?_, hid, hyz⟩
    show y ∈ (toStack s.g o caster).objs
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
        simp [Gm.act, onBf, hz, ceasesOn, ceases, ht, pdest]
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
  unfold Gm.step
  split
  · exact ⟨_, List.mem_map_of_mem (run_keeps_stack _ _ _ y hy hyz ((h5 y hy).1 hyz)), hid, hyz⟩
  · exact ⟨y, hy, hid, hyz⟩

/-- after SBAs settle (every time a player gets priority, 117.5), every token is on the
battlefield: 704.5d removed the rest -/
def TokensOnBf (g : Game) : Prop := ∀ o ∈ g.objs, o.token = true → o.zone = .battlefield ∨ o.zone = .phased   -- 702.26d: a phased-out token still exists

theorem settled_tokens (g : Game) : TokensOnBf (sbaFix Gm.sys g) := by
  intro o ho ht
  have := List.all_eq_true.mp (settled g).1 o ho
  simp [ceases, ht] at this
  exact this.1

theorem tokensOnBf_valid5 (g : Game) (h : TokensOnBf g) (hn : ∀ o ∈ g.objs, o.zone ≠ .outside) : Valid₅ g := by
  intro o ho; refine ⟨fun hz => ?_, hn o ho⟩; cases ht : o.token
  · rfl
  · rcases h o ho ht with e | e <;> rw [hz] at e <;> cases e

/-- casting from a settled state puts no token on the stack -/
theorem toStack_valid5 (g : Game) (o : GO) (hmem : o ∈ g.objs) (hz : o.zone ≠ .battlefield) (hph : o.zone ≠ .phased)
    (ht : TokensOnBf g) (h5 : Valid₅ g) (caster : Option Nat := none) :
    Valid₅ (toStack g o caster) := by
  intro x hx
  unfold toStack at hx
  simp only [stackMove_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h5 x hx
  · refine ⟨fun _ => ?_, by simp [stackCard]⟩
    cases hto : o.token
    · simp [stackCard, hto]
    · exact absurd (ht o hmem hto) (fun e => e.elim hz hph)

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


/-- 606.4 (R26): paying a loyalty cost keeps every object in its zone -/
theorem keeps_loyG (g : Game) (src : Nat) (l : Option Int) : Keeps g (loyG g src l) :=
  keeps_of_map _ _ (loyG_idz g src l)

theorem loyG_back (g : Game) (src : Nat) (l : Option Int) : Keeps (loyG g src l) g :=
  keeps_of_map _ _ (loyG_idz g src l).symm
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

/-- R29: the sacrifice-self cost keeps every stack object -/
theorem keeps_sacSelf (g : Game) (src : Nat) (b : Bool) (h2 : Valid₂ g) : Keeps g (sacSelf g src b) := by
  intro o ho hz
  cases b
  · exact ⟨o, ho, rfl, hz⟩
  · simp only [sacSelf]; split
    · exact ⟨o, ho, rfl, hz⟩
    · rename_i o' _
      split
      · exact ⟨o, ho, rfl, hz⟩
      rename_i zz _
      obtain ⟨o2, hm, hid, hz2⟩ := keeps_moveBf g src zz h2 o ho hz
      refine ⟨o2, ?_, hid, hz2⟩
      simp [dropCeased, List.mem_filter, hm, ceasedTok, hz2]

theorem keeps_retBf (g : Game) (src : Nat) (h2 : Valid₂ g) : Keeps g (retBf g src) := by
  intro o ho hz
  simp only [retBf]; split
  · exact ⟨o, ho, rfl, hz⟩
  · obtain ⟨o2, hm, hid, hz2⟩ := keeps_moveBf g src .hand h2 o ho hz
    refine ⟨o2, ?_, hid, hz2⟩
    simp [dropTok, List.mem_filter, hm, hz2]

theorem keeps_mvBf (g : Game) (t : Nat) : Keeps g (mvBf g t) :=
  keeps_trans _ _ _ (keeps_first (fun o => o.p.id == t) .battlefield g) (keeps_of_map _ _ (mvBf_idz g t))

theorem EffI.keeps : ∀ (e : EffI) (g : Game), Valid12 g → Keeps g (e.run g)
  | .prims src ps, g, _ => keeps_of_map _ _ (runPrims_keeps_ids src ps g).1
  | .primsK src ps, g, _ => keeps_of_map _ _ (primsK_dk src ps g).ids
  | .leave t z, g, h => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; exact keeps_moveBf g t z h.2
  | .token p, g, _ => keeps_create g p
  | .tokenOf pk, g, _ => by simp only [EffI.run]; split; exact keeps_create g _; exact fun o ho hz => ⟨o, ho, rfl, hz⟩
  | .first q z, g, _ => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; exact keeps_trans _ _ _ (keeps_first (fun o => nbfx z o && q o) z g) (keeps_of_map _ _ (entZ_idz _ _ _))
  | .move t z, g, _ => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; exact keeps_trans _ _ _ (keeps_first (fun o => canMoveCardIn g z o && o.p.id == t) z g) (keeps_of_map _ _ (entZ_idz _ _ _))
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
      · exact keeps_mvBf g t
      · refine keeps_trans _ _ _ (keeps_mvBf g t) ?_
        rcases attachG_cases (mvBf g t) g.fresh h with e2 | e2 <;> rw [e2]
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · exact keeps_of_map _ _ (onObj_ids _ _ _ (attachF_id _ h))
  | .putOntoC t, g, _ => by
      show Keeps g (putOnto g t (pickHost g t))
      rcases putOnto_cases g t (pickHost g t) with e | e | e <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_mvBf g t
      · refine keeps_trans _ _ _ (keeps_mvBf g t) ?_
        rcases attachG_cases (mvBf g t) g.fresh (pickHost g t) with e2 | e2 <;> rw [e2]
        · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
        · exact keeps_of_map _ _ (onObj_ids _ _ _ (attachF_id _ (pickHost g t)))
  | .control t pl, g, _ => by
      simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      apply keeps_of_map; unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
      simp only [Function.comp]; split <;> simp
  | .desig t d on, g, _ => keeps_of_map _ _ (onObj_ids g t (fun x => { x with p := desF d on x.p }) (fun x => ⟨desF_id d on x.p, rfl⟩))
  | .destroy t rz, g, h => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_of_map _ _ (onObj_ids g t (destructionReplacement g) (fun _ => ⟨rfl, rfl⟩))
      · exact keeps_moveBf g t z h.2
  | .sacrifice t rz, g, h => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact keeps_moveBf g t z h.2
  | .animate t, g, _ => keeps_of_map _ _ (onObj_ids g t animF animF_id)
  | .typeC _ _ _ _ _ _ _ _, g, _ => keeps_of_map _ _ rfl
  | .joinAtk _ _ _, g, _ => keeps_of_map _ _ rfl
  | .fromOut pl q z, g, _ => by
      show Keeps g (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
      · exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      · exact fun o ho hz => ⟨o, List.mem_append_left _ ho, rfl, hz⟩
  | .book f hf, g, _ => keeps_of_map _ _ (congrArg (List.map _) (hf g).1)
  | .gen f b hh _, g, _ => keeps_of_map _ _ (genRun_idz f b hh g)
  | .lose _, _, _ => keeps_of_map _ _ rfl
  | .delay _ _ _ _ _, g, _ => keeps_of_map _ _ rfl
  | .under e pl, g, h => by
      simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩
      refine keeps_trans _ _ _ (EffI.keeps e g h) ?_
      exact keeps_of_map _ _ (onObj_ids (e.run g) g.fresh (fun x => { x with p := gainCtl x.p pl }) (fun x => ⟨gainCtl_id x.p pl, rfl⟩))
  | .bind e k, g, h => keeps_trans _ _ _ (EffI.keeps e g h) (EffI.keeps (k g.fresh) _ (EffI.valid e g h))
  | .seq a b, g, h => keeps_trans _ _ _ (EffI.keeps a g h) (EffI.keeps b _ (EffI.valid a g h))
  | .choose pl k imp d n f o, g, h => EffI.keeps (o (pickC g pl k imp d n f)) g h
  | .look r k, g, h => EffI.keeps (k (r g)) g h
  | .lookToken r k, g, h => EffI.keeps (k (r g)) g h
  | .prepareCopy source profile, g, _ =>
      fun o ho hz => ⟨o, PrepareOne.ensureCopy_mem profile g source o ho, rfl, hz⟩
  | .offerCopy player source, g, _ => by
      intro o ho hz
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩
      · exact ⟨o, by simpa only [EffI.run, same] using ho, rfl, hz⟩
      · exact ⟨o, by simp only [EffI.run, same]; exact List.mem_append_left _ ho, rfl, hz⟩
  | .emblem pl, g, _ => fun o ho hz => ⟨o, by simp [EffI.run, emblemG, ho], rfl, hz⟩
  | .bottom pl q, g, _ => fun o ho hz =>
      ⟨o, commitReorder_keep _ _ _ _ (botObjs_perm g pl q) ho (by rw [hz]; decide), rfl, hz⟩
  | .arrange pl q tp k depth, g, _ => fun o ho hz =>
      ⟨o, commitReorder_keep _ _ _ _ (arrObjs_perm g pl (q g) tp (k g) depth) ho (by rw [hz]; decide), rfl, hz⟩
  | .draw pl, g, _ => by simp only [EffI.run]; split; exact fun o ho hz => ⟨o, ho, rfl, hz⟩; split; exact keeps_first (fun o => nbf .hand o && isZ .library pl o) .hand g; exact fun o ho hz => ⟨o, ho, rfl, hz⟩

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
  have h0 : Valid₅ (mvBf0 g t) := by
    intro o ho
    unfold mvBf0 moveFirst at ho; split at ho
    · exact h o ho
    · rename_i r hr
      rcases firstTo_mem _ .battlefield g.fresh g.objs r hr o ho with ho | ho
      · exact h o ho
      · exact ⟨fun e => by simp [ho] at e, by simp [ho]⟩
  intro o ho
  obtain ⟨y, hy, e⟩ := mvBf_mem g t o ho
  rcases e with e | e <;> rw [e]
  · exact h0 y hy
  · simpa using h0 y hy

theorem attachG_v5 (g : Game) (a t : Nat) (h : Valid₅ g) : Valid₅ (attachG g a t) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  · exact h
  · exact valid5_of_zt _ _ (onObj_zt _ _ _ (fun _ => rfl)) h

theorem putOnto_valid5 (g : Game) (t h : Nat) (hv : Valid₅ g) : Valid₅ (putOnto g t h) := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact hv
  · exact mvBf_valid5 g t hv
  · exact attachG_v5 _ _ _ (mvBf_valid5 g t hv)

end CR.GameValidStack
