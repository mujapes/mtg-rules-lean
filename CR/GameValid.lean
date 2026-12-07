import CR.Game
import CR.Turn
import CR.GameActivate
import CR.GameCards
import CR.GameCast
import CR.GameCombatStep
import CR.GameAttach
import CR.GameMove
import CR.GamePass
import CR.GameSpell
import CR.GameTap
import CR.GameToken
import CR.PrepareOne
/-!
# Toward "no invalid game state": invariant 1 — ids are bounded by the fresh counter
Valid₁ g := every object's id < g.fresh. Then a fresh id (400.7) can never collide with a live
object. Proven preserved by the all-zones SBA step.
-/
namespace CR.GameValid
open CR.Gm CR.SB

def Valid₁ (g : Game) : Prop := ∀ o ∈ g.objs, o.p.id < g.fresh

theorem act_id (V : G) (o o' : GO) (h : Gm.act V o = some o') : o'.p.id = o.p.id := by
  unfold Gm.act at h
  split at h
  · split at h <;> (cases h; simp [fixP, annihilate]; try split <;> rfl)
  · split at h <;> cases h; rfl

theorem run_bound (V : G) : ∀ (f : Nat) (l : List GO), (∀ o ∈ l, o.p.id < f) →
    ∀ o ∈ (run V f l).1, o.p.id < (run V f l).2.2
  | _, [], _, o, h => by simp [run] at h
  | f, x :: xs, hl, o, h => by
    have hx := hl x (by simp)
    have hxs : ∀ o ∈ xs, o.p.id < f := fun o ho => hl o (by simp [ho])
    simp only [run] at h ⊢
    cases ha : Gm.act V x with
    | none => simp only [ha] at h ⊢; exact run_bound V f xs hxs o h
    | some x' =>
      simp only [ha] at h ⊢
      split at h
      · rename_i hz; simp only [hz, ite_true]
        simp only [List.mem_cons] at h; rcases h with h | h
        · rw [h]; have := act_id V x x' ha; have := run_mono V f xs; omega
        · exact run_bound V f xs hxs o h
      · rename_i hz; simp only [hz, ite_false]
        simp only [List.mem_cons] at h; rcases h with h | h
        · subst h; simp; have := run_mono V (f+1) xs; omega
        · exact run_bound V (f+1) xs (fun o ho => Nat.lt_succ_of_lt (hxs o ho)) o h

theorem step_valid (g : Game) (h : Valid₁ g) : Valid₁ (Gm.step g) := by
  unfold Gm.step; split
  · exact run_bound _ _ _ h
  · exact h

/-- every output id is an old id from the input, or a new one ≥ f -/
theorem run_ids (V : G) : ∀ (f : Nat) (l : List GO), ∀ o ∈ (run V f l).1,
    (∃ x ∈ l, o.p.id = x.p.id) ∨ f ≤ o.p.id
  | _, [], o, h => by simp [run] at h
  | f, x :: xs, o, h => by
    simp only [run] at h
    cases ha : Gm.act V x with
    | none =>
      simp only [ha] at h
      rcases run_ids V f xs o h with ⟨y, hy, e⟩ | e
      · exact Or.inl ⟨y, by simp [hy], e⟩
      · exact Or.inr e
    | some x' =>
      simp only [ha] at h
      split at h
      · simp only [List.mem_cons] at h; rcases h with h | h
        · exact Or.inl ⟨x, by simp, by rw [h]; exact act_id V x x' ha⟩
        · rcases run_ids V f xs o h with ⟨y, hy, e⟩ | e
          · exact Or.inl ⟨y, by simp [hy], e⟩
          · exact Or.inr e
      · simp only [List.mem_cons] at h; rcases h with h | h
        · rw [h]; exact Or.inr (by simp)
        · rcases run_ids V (f+1) xs o h with ⟨y, hy, e⟩ | e
          · exact Or.inl ⟨y, by simp [hy], e⟩
          · exact Or.inr (by omega)

/-- invariant 2: ids pairwise distinct -/
def Valid₂ (g : Game) : Prop := (g.objs.map (·.p.id)).Nodup

theorem run_nodup (V : G) : ∀ (f : Nat) (l : List GO), (∀ o ∈ l, o.p.id < f) →
    (l.map (·.p.id)).Nodup → ((run V f l).1.map (·.p.id)).Nodup
  | _, [], _, _ => by simp [run]
  | f, x :: xs, hl, hn => by
    have hx := hl x (by simp)
    have hxs : ∀ o ∈ xs, o.p.id < f := fun o ho => hl o (by simp [ho])
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hxn, hn⟩ := hn
    simp only [run]
    cases ha : Gm.act V x with
    | none => exact run_nodup V f xs hxs hn
    | some x' =>
      simp only
      split
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, run_nodup V f xs hxs hn⟩
        rintro ⟨o, ho, e⟩
        rw [act_id V x x' ha] at e
        rcases run_ids V f xs o ho with ⟨y, hy, e2⟩ | e2
        · exact hxn ⟨y, hy, by rw [← e2, e]⟩
        · omega
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, run_nodup V (f+1) xs (fun o ho => Nat.lt_succ_of_lt (hxs o ho)) hn⟩
        rintro ⟨o, ho, e⟩
        rcases run_ids V (f+1) xs o ho with ⟨y, hy, e2⟩ | e2
        · have := hxs y hy; omega
        · omega

theorem step_valid₂ (g : Game) (h1 : Valid₁ g) (h2 : Valid₂ g) : Valid₂ (Gm.step g) := by
  unfold Gm.step; split
  · exact run_nodup _ _ _ h1 h2
  · exact h2

/-- invariant 3 (holds whenever SBAs are settled, 704.3): every attachment on the battlefield
points at an object on the battlefield. Not a per-step invariant: SBAs are simultaneous, so a host
leaving in the same check is caught by the next check (704.3 loop). -/
def Valid₃ (g : Game) : Prop :=
  ∀ o ∈ g.objs, onBf o = true → ∀ t, o.p.attached = some t → ∃ x ∈ g.objs, onBf x = true ∧ x.p.id = t

theorem settled_valid₃ (g : Game) : Valid₃ (sbaFix sys g) := by
  have hs := (settled g).2
  intro o ho hb t ht
  have hbf : o.p ∈ (bfView (sbaFix sys g)).bf := by
    simp only [bfView, List.mem_map, List.mem_filter]; exact ⟨o, ⟨ho, hb⟩, rfl⟩
  simp only [SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at hs
  have hd := hs.1.2 o.p hbf
  have hc := hs.2 o.p hbf
  have pres : (bfView (sbaFix sys g)).bf.any (fun x => x.id == t) = true := by
    by_cases ha : o.p.aura = true
    · have h5 : (bfView (sbaFix sys g)).bf.any (fun x => x.id == t && SB.hostA o.p x) = true := by
        simp only [dies, ht, ha] at hd
        cases h5 : (bfView (sbaFix sys g)).bf.any (fun x => x.id == t && SB.hostA o.p x)
        · simp [h5] at hd
        · rfl
      obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h5
      exact List.any_eq_true.mpr ⟨y, hy, by simp only [Bool.and_eq_true] at e; exact e.1⟩
    · simp only [chg, unatt, ht] at hc; simp_all [SB.present]
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp pres
  simp only [bfView, List.mem_map, List.mem_filter] at hy
  obtain ⟨x, ⟨hx, hxb⟩, rfl⟩ := hy
  exact ⟨x, hx, hxb, by simpa using e⟩

/-! ## zone moves (400.7): remove the old id, append a new object with the fresh id -/

def Valid12 (g : Game) : Prop := Valid₁ g ∧ Valid₂ g

theorem freshMove (objs : List GO) (f t : Nat) (n : GO) (hn : n.p.id = f)
    (h1 : ∀ o ∈ objs, o.p.id < f) (h2 : (objs.map (·.p.id)).Nodup) :
    (∀ o ∈ objs.filter (fun x => x.p.id != t) ++ [n], o.p.id < f + 1) ∧
    ((objs.filter (fun x => x.p.id != t) ++ [n]).map (·.p.id)).Nodup := by
  constructor
  · intro o ho; simp only [List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | rfl
    · have := h1 o ho; omega
    · omega
  · have sub : ((objs.filter (fun x => x.p.id != t)).map (·.p.id)).Sublist (objs.map (·.p.id)) :=
      (List.filter_sublist).map _
    rw [List.map_append]
    rw [List.nodup_append]
    refine ⟨sub.nodup h2, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    simp only [List.mem_map, List.mem_filter] at ha
    obtain ⟨o, ⟨ho, _⟩, rfl⟩ := ha
    intro e
    have := h1 o ho; omega

theorem moveBf_valid (g : Game) (t : Nat) (z : Zone) (h : Valid12 g) : Valid12 (moveBf g t z) := by
  unfold moveBf; split
  · exact h
  · exact freshMove g.objs g.fresh t _ rfl h.1 h.2

theorem moveTo_valid (g : Game) (o : GO) (z : Zone) (h : Valid12 g) : Valid12 (moveTo g o z) := by
  unfold moveTo
  exact freshMove g.objs g.fresh o.p.id _ (by simp [Perm.setF]) h.1 h.2

/-! ## in-place moves (mill, discard: firstTo) and token creation -/

theorem firstTo_ids (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∃ pre x post, l = pre ++ x :: post ∧
      r.1.map (·.p.id) = pre.map (·.p.id) ++ f :: post.map (·.p.id)
  | [], r, h => by simp [firstTo] at h
  | o :: os, r, h => by
    simp only [firstTo] at h
    split at h
    · cases h; exact ⟨[], o, os, rfl, by simp⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨pre, x, post, e, ids⟩ := firstTo_ids q z f os r' hr'
      exact ⟨o :: pre, x, post, by simp [e], by simp [ids]⟩

theorem moveFirst_valid (q : GO → Bool) (z : Zone) (g : Game) (h : Valid12 g) : Valid12 (moveFirst q z g) := by
  unfold moveFirst; split
  · exact h
  · rename_i r hr
    obtain ⟨pre, x, post, e, ids⟩ := firstTo_ids q z g.fresh g.objs r hr
    have h1 := h.1; have h2 := h.2
    unfold Valid₁ at h1; unfold Valid₂ at h2
    rw [e] at h1 h2
    constructor
    · intro o ho
      have : o.p.id ∈ r.1.map (·.p.id) := List.mem_map_of_mem ho
      rw [ids] at this
      simp only [List.mem_append, List.mem_cons, List.mem_map] at this
      rcases this with ⟨y, hy, ey⟩ | ey | ⟨y, hy, ey⟩
      · have := h1 y (by simp [hy]); simp; omega
      · simp; omega
      · have := h1 y (by simp [hy]); simp; omega
    · show (r.1.map (·.p.id)).Nodup
      rw [ids]
      simp only [List.map_append, List.map_cons] at h2
      rw [List.nodup_append] at h2 ⊢
      obtain ⟨hpre, hxp, hdis⟩ := h2
      rw [List.nodup_cons] at hxp ⊢
      refine ⟨hpre, ⟨?_, hxp.2⟩, ?_⟩
      · intro hm; simp only [List.mem_map] at hm; obtain ⟨y, hy, ey⟩ := hm
        have := h1 y (by simp [hy]); omega
      · intro a ha b hb; simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp only [List.mem_map] at ha; obtain ⟨y, hy, rfl⟩ := ha
          have := h1 y (by simp [hy]); omega
        · exact hdis a ha b (by simp [hb])

theorem create_valid (g : Game) (p : SB.Perm) (h : Valid12 g) : Valid12 (create g p) := by
  have hf : g.objs.filter (fun x => x.p.id != g.fresh) = g.objs := by
    rw [List.filter_eq_self]; intro o ho; have := h.1 o ho; simp; omega
  have := freshMove g.objs g.fresh g.fresh
    { zone := .battlefield, token := true, owner := p.ctrl, p := ({ p with id := g.fresh }).setF SB.Flag.sick } rfl h.1 h.2
  rw [hf] at this
  exact this

/-- 601.2a casting moves the card hand -> stack as a new object -/
theorem toStack_valid (g : Game) (o : GO) (h : Valid12 g) : Valid12 (toStack g o) :=
  freshMove g.objs g.fresh o.p.id _ rfl h.1 h.2

/-- the whole cast action (holder check, timing, payment) keeps the game valid -/
theorem cast_valid (cost sorc mp) (c : CS) (pl i : Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (Gm.cast cost sorc mp c pl i).ps.s.g := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact toStack_valid _ _ h

/-! ## in-place changes: same ids (and zones), same counter -> still valid -/

theorem transfer (g g' : Game) (hi : g'.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)))
    (hf : g'.fresh = g.fresh) (h : Valid12 g) : Valid12 g' := by
  have hid : g'.objs.map (·.p.id) = g.objs.map (·.p.id) := by
    have := congrArg (List.map Prod.fst) hi; simp only [List.map_map] at this; exact this
  constructor
  · intro o ho
    have : o.p.id ∈ g.objs.map (·.p.id) := hid ▸ List.mem_map_of_mem ho
    obtain ⟨x, hx, e⟩ := List.mem_map.mp this
    rw [hf, ← e]; exact h.1 x hx
  · unfold Valid₂; rw [hid]; exact h.2

/-- 510: a combat damage step (any assignment) keeps the game valid -/
theorem damageStep_valid (g : Game) (ds asg) (h : Valid12 g) : Valid12 (damageStep g ds asg) :=
  transfer g _ (runPrims_keeps_ids 0 _ g).1 (runPrims_keeps_ids 0 _ g).2 h

/-- any effect primitive sequence (damage, life, counters, ...) keeps the game valid -/
theorem runPrims_valid (src : Nat) (ps : List Prim) (g : Game) (h : Valid12 g) : Valid12 (runPrims src g ps) :=
  transfer g _ (runPrims_keeps_ids src ps g).1 (runPrims_keeps_ids src ps g).2 h

theorem onObj_valid (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone)
    (h : Valid12 g) : Valid12 (onObj g i f) := by
  refine transfer g (onObj g i f) ?_ rfl h
  unfold onObj; simp only [List.map_map]; apply List.map_congr_left; intro o _
  simp only [Function.comp]; split <;> simp [(hf o).1, (hf o).2]

/-- 701.26 tap / untap keeps the game valid -/
theorem setTap_valid (g : Game) (t : Nat) (on : Bool) (h : Valid12 g) : Valid12 (setTap g t on) := by
  unfold setTap; split
  · exact h
  · split
    · exact h
    · exact onObj_valid g t _ (fun _ => ⟨rfl, rfl⟩) h

theorem tapAll_valid (g : Game) (cs : List Nat) (h : Valid12 g) : Valid12 (tapAll g cs) := by
  induction cs generalizing g with
  | nil => exact h
  | cons i is ih => exact ih _ (setTap_valid _ _ _ h)

/-- 602 activating an ability (incl. tap cost) keeps the game valid -/
theorem activate_valid (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (activate abil m c pl src k cs).ps.s.g := by
  unfold activate
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only; split
  · exact tapAll_valid _ _ (setTap_valid _ _ _ h)
  · exact tapAll_valid _ _ h

/-- 605 mana abilities keep the game valid -/
theorem activateMana_valid (mab paying) (c : CS) (pl src k : Nat) (h : Valid12 c.ps.s.g) :
    Valid12 (activateMana mab paying c pl src k).ps.s.g := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  dsimp only; split
  · exact setTap_valid _ _ _ h
  · exact h

/-! ## the SBA/trigger window and resolving the top of the stack -/

theorem sbaFix_pres {σ} (W : SBASys σ) (P : σ → Prop) (hp : ∀ s, P s → P (W.sba s)) :
    ∀ s, P s → P (sbaFix W s) := by
  intro s
  induction s using sbaFix.induct (W := W) with
  | case1 s h ih => intro hs; rw [sbaFix]; simp [h]; exact ih (hp s hs)
  | case2 s h => intro hs; rw [sbaFix]; simp [h]; exact hs

theorem wstep_valid (abil) (s : WG) (h : Valid12 s.g) : Valid12 (wstep abil s).g := by
  unfold wstep; split
  · exact ⟨step_valid _ h.1, step_valid₂ _ h.1 h.2⟩
  · exact h

theorem setPT_valid (pt) (g : Game) (h : Valid12 g) : Valid12 (setPT pt g) :=
  transfer g _ (by simp only [setPT, List.map_map]; rfl) rfl h

theorem setTY_valid (tf ty) (g : Game) (h : Valid12 g) : Valid12 (setTY tf ty g) :=
  transfer g _ (by simp only [setTY, List.map_map]; rfl) rfl h

theorem lay_valid (tf ty pt) (g : Game) (h : Valid12 g) : Valid12 (lay tf ty pt g) :=
  setPT_valid _ _ (setTY_valid _ _ _ h)

theorem window_valid (abil) (n active : Nat) (s : WG) (h : Valid12 s.g) :
    Valid12 (window (wsys abil) n active s).g := by
  unfold window
  exact lay_valid _ _ _ _ (sbaFix_pres (wsys abil).toSBASys (fun s => Valid12 s.g)
    (fun s hs => wstepL_pres abil (fun s => Valid12 s.g) (fun s h => setPT_valid s.pt s.g h)
      (fun s h => setTY_valid s.tyOf s.ty s.g h)
      (fun s h => wstep_valid abil s h) s hs) s h)

/-- resolution keeps validity, GIVEN every card effect does (the effect table is a parameter) -/
theorem resolveTop_valid (abil) (eff : (Nat × Nat) → WG → WG)
    (heff : ∀ x s, Valid12 s.g → Valid12 (eff x s).g) (n active : Nat) (s : WG) (h : Valid12 s.g) :
    Valid12 (resolveTop abil eff n active s).g := by
  unfold resolveTop; split
  · exact h
  · exact window_valid abil n active _ (heff _ _ h)

/-- passing priority (incl. resolving when all pass) keeps validity, given valid effects -/
theorem gpass_valid (t abil) (eff : (Nat × Nat) → WG → WG)
    (heff : ∀ x s, Valid12 s.g → Valid12 (eff x s).g) (p : PS) (h : Valid12 p.s.g) :
    Valid12 (gpass t abil eff p).s.g := by
  unfold gpass; split
  · exact h
  · split
    · exact h
    · exact resolveTop_valid abil eff heff _ _ _ h

/-! ## the effect language: every effect built from these instructions keeps the game valid -/

/-- 702.122a/611.2: a noncreature becomes a creature until end of turn (Flag.eotCre: cleanup 514.2
and leaving the battlefield 400.7 end it); something already a creature or a battle is unchanged -/
def animF (x : GO) : GO :=
  if x.p.creatureOrBattle then x else { x with p := ({ x.p with creatureOrBattle := true } : SB.Perm).setF SB.Flag.eotCre }

theorem animF_id (x : GO) : (animF x).p.id = x.p.id ∧ (animF x).zone = x.zone := by
  unfold animF; split <;> exact ⟨rfl, rfl⟩

theorem animF_keep (x : GO) : (animF x).p.ctrl = x.p.ctrl ∧ (animF x).owner = x.owner ∧ (animF x).token = x.token := by
  unfold animF; split <;> exact ⟨rfl, rfl, rfl⟩

/-- 302.6: a permanent that changes controller has not been under its new controller's
control continuously since their most recent turn began -/
def gainCtl (p : SB.Perm) (pl : Nat) : SB.Perm :=
  if p.ctrl == pl then p else ({ p with ctrl := pl }).setF SB.Flag.sick

@[simp] theorem gainCtl_id (p : SB.Perm) (pl : Nat) : (gainCtl p pl).id = p.id := by
  unfold gainCtl; split <;> rfl

/-- GAPS 134: p becomes (on) / stops being (off) designation d; designations are a set
(701.15d etc.: becoming it again does nothing) -/
def desF (d : SB.Desig) (on : Bool) (p : SB.Perm) : SB.Perm :=
  if on then (if p.des.contains d then p else { p with des := d :: p.des }) else { p with des := p.des.filter (· != d) }

/-- desF changes nothing but the designation set -/
theorem desF_rest (d : SB.Desig) (on : Bool) (p : SB.Perm) : { desF d on p with des := p.des } = p := by
  unfold desF; split
  · split <;> rfl
  · rfl

@[simp] theorem desF_id (d : SB.Desig) (on : Bool) (p : SB.Perm) : (desF d on p).id = p.id := by
  unfold desF; split
  · split <;> rfl
  · rfl

@[simp] theorem desF_ctrl (d : SB.Desig) (on : Bool) (p : SB.Perm) : (desF d on p).ctrl = p.ctrl := by
  unfold desF; split
  · split <;> rfl
  · rfl

/-- an edit of bookkeeping only (effect lists, delayed triggers, choices, ...): cards, players and
the id counter are untouched, so every invariant about the board holds by one frame argument -/
def BookOnly (f : Game → Game) : Prop := ∀ g, (f g).objs = g.objs ∧ (f g).fresh = g.fresh ∧ (f g).pls = g.pls ∧ (f g).outside = g.outside ∧ (f g).ctleffs = g.ctleffs

/-- 400.4a: object o may be moved to zone z (instants/sorceries never onto the battlefield).
First conjunct so that for any other zone it reduces to `true && _` = `_`. -/
def nbf (z : Zone) (o : GO) : Bool := !(z == .battlefield && o.p.nonperm)

/-- 400.11b: the first card outside the game owned by pl with property q, and the rest -/
def pickOut (pl : Nat) (q : GO → Bool) : List GO → Option (GO × List GO)
  | [] => none
  | c :: cs => if c.owner == pl && q c then some (c, cs) else (pickOut pl q cs).map (fun r => (r.1, c :: r.2))

/-- 400.7/400.11b: a card brought into the game is a new object (fresh id), owned and controlled by pl -/
def newOut (c : GO) (pl : Nat) (z : Zone) (n : Nat) : GO := { zone := z, owner := pl, p := ({ c.p with id := n, ctrl := pl }).reborn }

/-- 400.11b, 701.48a (learn), wishes, 702.139 companion: put a card pl owns from outside the game
into zone z (any zone but the stack and outside itself; onto the battlefield as a new permanent,
summoning sick like every entering permanent (reborn), never an instant/sorcery, 400.4a). The
zone-change event (.zone old new .outside z) is what triggers see (603.6a, ETB triggers). -/
def bringOut (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : Game :=
  if z = .stack ∨ z = .outside then g else
  match pickOut pl (fun c => nbf z c && q c) g.outside with
  | none => g
  | some r => { g with outside := r.2, objs := g.objs ++ [newOut r.1 pl z g.fresh], fresh := g.fresh + 1,
                       evs := g.evs ++ [.zone r.1.p.id g.fresh .outside z] }

theorem pickOut_sub (pl : Nat) (q : GO → Bool) : ∀ (l : List GO) (r : GO × List GO), pickOut pl q l = some r → r.1 ∈ l ∧ r.2.Sublist l
  | [], r, h => by simp [pickOut] at h
  | c :: cs, r, h => by
      unfold pickOut at h; split at h
      · cases h; exact ⟨List.mem_cons_self .., List.sublist_cons_self _ _⟩
      · cases e : pickOut pl q cs with
        | none => rw [e] at h; cases h
        | some r' =>
          rw [e] at h; cases h
          have := pickOut_sub pl q cs r' e
          exact ⟨List.mem_cons_of_mem _ this.1, this.2.cons_cons _⟩

theorem bringOut_cases (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) :
    bringOut g pl q z = g ∨ ∃ c rest, z ≠ .stack ∧ z ≠ .outside ∧ c ∈ g.outside ∧ rest.Sublist g.outside ∧
      bringOut g pl q z = { g with outside := rest, objs := g.objs ++ [newOut c pl z g.fresh], fresh := g.fresh + 1, evs := g.evs ++ [.zone c.p.id g.fresh .outside z] } := by
  unfold bringOut; split
  · exact .inl rfl
  · rename_i hz
    split
    · exact .inl rfl
    · rename_i r hr
      have := pickOut_sub pl _ _ r hr
      exact .inr ⟨r.1, r.2, fun h => hz (.inl h), fun h => hz (.inr h), this.1, this.2, rfl⟩

inductive EffI where
  | prims (src : Nat) (ps : List Prim)
  | leave (t : Nat) (z : Zone)                  -- destroy/exile/bounce/sacrifice core
  | token (p : SB.Perm)
  | first (q : GO → Bool) (z : Zone)            -- mill / discard / tutor-to-zone
  | move (t : Nat) (z : Zone)                    -- 400.7: (target) card t, in any zone but the stack, to zone z
  | tap (t : Nat) (on : Bool)
  | control (t pl : Nat)                         -- gain control of a permanent
  | animate (t : Nat)                            -- 702.122a/611.2: "t becomes a creature until end of turn" (crew)
  | typeC (t : Nat) (st : Bool) (c : Nat) (cr : Bool) (sb : List Nat) (eot : Bool) (pt : Option (Int × Int) := none) (drop : Nat → Bool := fun _ => false)   -- drop: subtypes it removes first; 611.2/613.1d (+613.4b base P/T, Game.pteffs): t becomes (st) / also is the given types (Game.teffs); eot: until end of turn (514.2)
  | fromOut (pl : Nat) (q : GO → Bool) (z : Zone)   -- 400.11b: pl puts a card they own with property q from outside the game into z (701.48a learn, wishes)
  | joinAtk (t : Nat) (k n : Nat)   -- 508.4: t is put onto the battlefield attacking (k 0 player n, 1 planeswalker n, 2 battle n); combat picks it up (GameValidStack.absorb)
  | desig (t : Nat) (d : SB.Desig) (on : Bool)   -- GAPS 134: permanent t becomes (on) / is no longer (off) designated d (701.15b, 701.37b, 701.60, ...)
  | book (f : Game → Game) (hf : BookOnly f)   -- generic bookkeeping effect: new rule features add one of these in a leaf file, no core edit
  | delay (src ctl k : Nat) (o : DOpt) (pat : Event → Bool)   -- 603.7a: create a delayed triggered ability (src's k-th triggered ability, controlled by ctl)
  | attach (a t : Nat)                           -- 701.3a: attach permanent a to permanent t (303.4j: illegal = nothing)
  | attachP (a q : Nat)                          -- 303.4/701.3a: attach Aura a to player q (enchant player only)
  | putOnto (t h : Nat)                         -- 303.4f/g, 301.5e: put card t onto the battlefield attached to h
  | putOntoC (t : Nat)                          -- 303.4f: put Aura card t onto the battlefield; its controller chooses the host (Game.hostC)
  | under (e : EffI) (pl : Nat)                  -- 110.2a: "... under pl's control": the object e creates is pl's
  | bind (e : EffI) (k : Nat → EffI)           -- 400.7 + 610.3 "that card": k gets the new id of what e moved/created
  | seq (a b : EffI)
  | bottom (pl : Nat) (q : GO → Bool)   -- 401.4: pl's library cards with q go to the bottom, in the random order Game.rnd
  | choose (pl k : Nat) (imp : Bool) (d n : Nat) (feas : Game → Nat → Bool) (opts : Nat → EffI)   -- 608.2d: pl chooses one of n options (choice key k) while the effect resolves; feas = possible now; imp = may pick an impossible one (701.55b); d = option when none is possible


/-- 608.2d: the option pl's choice k selects in g: their pick (Game.picks, a loop input) if it
is in range and possible now (or impossibility is allowed, 701.55b); otherwise the first
possible option; d if none is possible -/
def pickC (g : Game) (pl k : Nat) (imp : Bool) (d n : Nat) (f : Game → Nat → Bool) : Nat :=
  if g.picks (pl, k) < n && (imp || f g (g.picks (pl, k))) then g.picks (pl, k)
  else ((List.range n).find? (f g)).getD d

/-- 401.4: the library cards of pl with q moved to the bottom (end of the object list = bottom),
ordered by the random key; every other object keeps its place -/
def botObjs (g : Game) (pl : Nat) (q : GO → Bool) : List GO :=
  g.objs.filter (fun o => !(isZ .library pl o && q o)) ++
    (g.objs.filter (fun o => isZ .library pl o && q o)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id))

theorem botObjs_perm (g : Game) (pl : Nat) (q : GO → Bool) : (botObjs g pl q).Perm g.objs := by
  unfold botObjs
  refine ((List.mergeSort_perm _ _).append_left _).trans ?_
  refine List.perm_append_comm.trans ?_
  have := List.filter_append_perm (fun o => isZ .library pl o && q o) g.objs
  simpa using this

theorem botObjs_mem (g : Game) (pl : Nat) (q : GO → Bool) (o : GO) : o ∈ botObjs g pl q ↔ o ∈ g.objs :=
  (botObjs_perm g pl q).mem_iff

def EffI.run : EffI → Game → Game
  | .prims src ps, g => runPrims src g ps
  | .leave t z, g => if z = .stack ∨ z = .outside then g else moveBf g t z          -- effects never put objects onto the stack (only casting/copying does) nor outside the game (400.11b, GAPS 284)
  | .token p, g => create g p
  | .first q z, g => if z = .stack ∨ z = .outside then g else moveFirst (fun o => o.zone != .stack && (nbf z o && q o)) z g   -- 400.4a   -- never pulls a spell off the stack
  | .move t z, g => if z = .stack ∨ z = .outside then g else moveFirst (fun o => o.zone != .stack && (nbf z o && o.p.id == t)) z g   -- 400.4a: an instant/sorcery stays put
  | .tap t on, g => setTap g t on
  | .control t pl, g => { onObj g t (fun x => { x with p := gainCtl { x.p with bctl := some (baseCtl x) } pl }) with ctleffs := g.ctleffs ++ [(t, pl, .game)] }   -- 613.1b: also a layer-2 record (611.2a: no stated end)
  | .animate t, g => { onObj g t animF with teffs := (onObj g t animF).teffs ++ [(t, false, 0, true, [], true, fun _ => false)] }   -- also a layer-4 entry, so crew keeps its timestamp (613.7)
  | .typeC t st c cr sb e q dr, g => { g with teffs := g.teffs ++ [(t, st, c, cr, sb, e, dr)], pteffs := g.pteffs ++ (q.map (fun v => (t, v.1, v.2, e))).toList }
  | .fromOut pl q z, g => bringOut g pl q z
  | .joinAtk t k n, g => { g with joinAtk := g.joinAtk ++ [(t, k, n)] }
  | .desig t d on, g => onObj g t (fun x => { x with p := desF d on x.p })
  | .book f _, g => f g
  | .delay s c k l p, g => { g with dnew := g.dnew ++ [{ ctrl := c, src := s, k := k, dur := l.dur, ref := l.ref, born := g.evs.length, pat := p, tag := g.cleanups }] }
  | .attach a t, g => attachG g a t
  | .attachP a q, g => attachPG g a q
  | .putOnto t h, g => Gm.putOnto g t h
  | .putOntoC t, g => Gm.putOnto g t (pickHost g t)
  | .under e pl, g => onObj (e.run g) g.fresh (fun x => { x with p := gainCtl x.p pl })   -- new object id = old counter
  | .bind e k, g => (k g.fresh).run (e.run g)
  | .seq a b, g => b.run (a.run g)
  | .choose pl k imp d n f o, g => (o (pickC g pl k imp d n f)).run g
  | .bottom pl q, g => { g with objs := botObjs g pl q }

theorem EffI.valid : ∀ (e : EffI) (g : Game), Valid12 g → Valid12 (e.run g)
  | .prims src ps, g, h => runPrims_valid src ps g h
  | .leave t z, g, h => by simp only [EffI.run]; split; exact h; exact moveBf_valid g t z h
  | .token p, g, h => create_valid g p h
  | .first q z, g, h => by simp only [EffI.run]; split; exact h; exact moveFirst_valid _ z g h
  | .move t z, g, h => by simp only [EffI.run]; split; exact h; exact moveFirst_valid _ z g h
  | .tap t on, g, h => setTap_valid g t on h
  | .control t pl, g, h => onObj_valid g t _ (fun x => ⟨gainCtl_id _ pl, rfl⟩) h
  | .desig t d on, g, h => onObj_valid g t _ (fun x => ⟨desF_id d on x.p, rfl⟩) h
  | .animate t, g, h => onObj_valid g t _ animF_id h
  | .typeC _ _ _ _ _ _ _ _, g, h => transfer g _ rfl rfl h
  | .joinAtk _ _ _, g, h => transfer g _ rfl rfl h
  | .fromOut pl q z, g, h => by
      show Valid12 (bringOut g pl q z)
      rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
      · exact h
      · have hf : g.objs.filter (fun x => x.p.id != g.fresh) = g.objs := by
          rw [List.filter_eq_self]; intro o ho; have := h.1 o ho; simp; omega
        have := freshMove g.objs g.fresh g.fresh (newOut c pl z g.fresh) rfl h.1 h.2
        rw [hf] at this
        exact this
  | .book f hf, g, h => transfer g _ (congrArg (List.map _) (hf g).1) (hf g).2.1 h
  | .delay _ _ _ _ _, g, h => transfer g _ rfl rfl h
  | .attach a t, g, h => by
      show Valid12 (attachG g a t)
      rcases attachG_cases g a t with e | e <;> rw [e]
      · exact h
      · exact onObj_valid g a _ (attachF_id g t) h
  | .attachP a q, g, h => by
      show Valid12 (attachPG g a q)
      rcases attachPG_cases g a q with e | e <;> rw [e]
      · exact h
      · exact onObj_valid g a _ (attachPF_id g q) h
  | .putOnto t h, g, hv => by
      show Valid12 (Gm.putOnto g t h)
      rcases putOnto_cases g t h with e | e | e <;> rw [e]
      · exact hv
      · exact moveFirst_valid _ _ g hv
      · have h1 := moveFirst_valid (fun o => o.zone != .stack && o.p.id == t) .battlefield g hv
        rcases attachG_cases (mvBf g t) g.fresh h with e2 | e2 <;> rw [e2]
        · exact h1
        · exact onObj_valid _ _ _ (attachF_id _ h) h1
  | .putOntoC t, g, hv => by
      show Valid12 (Gm.putOnto g t (pickHost g t))
      rcases putOnto_cases g t (pickHost g t) with e | e | e <;> rw [e]
      · exact hv
      · exact moveFirst_valid _ _ g hv
      · have h1 := moveFirst_valid (fun o => o.zone != .stack && o.p.id == t) .battlefield g hv
        rcases attachG_cases (mvBf g t) g.fresh (pickHost g t) with e2 | e2 <;> rw [e2]
        · exact h1
        · exact onObj_valid _ _ _ (attachF_id _ (pickHost g t)) h1
  | .under e pl, g, h => onObj_valid _ g.fresh _ (fun x => ⟨gainCtl_id x.p pl, rfl⟩) (EffI.valid e g h)
  | .bind e k, g, h => EffI.valid (k g.fresh) _ (EffI.valid e g h)
  | .seq a b, g, h => EffI.valid b _ (EffI.valid a g h)
  | .choose pl k imp d n f o, g, h => EffI.valid (o (pickC g pl k imp d n f)) g h
  | .bottom pl q, g, h => ⟨fun o ho => h.1 o ((botObjs_mem g pl q o).mp ho),
      ((botObjs_perm g pl q).map (fun o : GO => o.p.id)).nodup_iff.mpr (show (g.objs.map (fun o : GO => o.p.id)).Nodup from h.2)⟩

/-- any card-effect table written in the effect language -/
def effOf (tbl : (Nat × Nat) → EffI) : (Nat × Nat) → WG → WG := fun x s => { s with g := (tbl x).run s.g }

theorem effOf_valid (tbl : (Nat × Nat) → EffI) : ∀ x s, Valid12 s.g → Valid12 (effOf tbl x s).g :=
  fun x s h => (tbl x).valid s.g h

/-- MAIN (so far): with effects written in the effect language, passing priority —
including resolution and the SBA/trigger window — never produces an invalid game. -/
theorem gpass_valid_lang (t abil) (tbl : (Nat × Nat) → EffI) (p : PS) (h : Valid12 p.s.g) :
    Valid12 (gpass t abil (effOf tbl) p).s.g :=
  gpass_valid t abil _ (effOf_valid tbl) p h

/-! ## whole games: any sequence of player moves from a valid start stays valid -/

inductive Move where
  | cast (pl i : Nat)
  | act (pl src k : Nat) (cs : List Nat := [])   -- cs: creatures tapped for a crew cost (702.122a)
  | mana (pl src k : Nat) (paying : Bool)
  | pass

/-- 702.1b: a player named by a keyword parameter: a fixed seat, the controller of the keyword's
object ("your"), or the payer -/
inductive KPl where
  | seat (n : Nat) | ctrl | payer

/-- 702.1b: a keyword parameter given by a variable is an EXPRESSION over the game state, read
(evaluated) every time it is needed, never stored as a number: constants, a player's life total,
the number of battlefield permanents with a quality (Qual.hits), the keyword object's power /
toughness, sums -/
inductive KX where
  | const (n : Nat) | life (p : KPl) | count (q : Nat) | pow | tough | add (a b : KX)

def KPl.at (g : Game) (src pl : Nat) : KPl → Nat
  | .seat n => n
  | .ctrl => ((g.objs.find? fun o => o.p.id == src).map (·.p.ctrl)).getD 0
  | .payer => pl

/-- the value of a parameter expression in state g (src = the keyword's object, pl = the payer);
negative quantities read as 0 (107.1b) -/
def KX.eval (g : Game) (src pl : Nat) : KX → Nat
  | .const n => n
  | .life p => (match g.pls[p.at g src pl]? with | some q => q.life | none => 0).toNat
  | .count q => (g.objs.filter fun o => o.zone == .battlefield && Qual.hits g q o.p).length
  | .pow => ((g.objs.find? fun o => o.p.id == src).map (·.p.power)).getD 0
  | .tough => ((g.objs.find? fun o => o.p.id == src).map (·.p.tough.toNat)).getD 0
  | .add a b => a.eval g src pl + b.eval g src pl

/-- 702.21a "Ward—[cost]", 118: one part of a ward cost; a cost is a list of parts, all paid
(118.3, 601.2h all-or-nothing). Objects for discard/sacrifice are the payer's choice (Rules.wpick) -/
inductive WPart where
  | mana (k : Cost)     -- 202, 601.2f mana from the pool
  | life (n : Nat)      -- 119.4 pay N life
  | discard             -- 701.9 discard a card (any card in the payer's hand)
  | sac (q : Nat)       -- 701.21 sacrifice a permanent the payer controls with quality q (Qual.hits)
  | manaX (e : KX)      -- 702.1b "ward {X}": X generic mana, X read when paid
  | lifeX (e : KX)      -- 702.1b "ward—pay X life", X read when paid

/-- 702.1b: the part as it stands NOW (variables evaluated in g); fixed parts unchanged -/
def WPart.at (g : Game) (src pl : Nat) : WPart → WPart
  | .manaX e => .mana ⟨{}, e.eval g src pl⟩
  | .lifeX e => .life (e.eval g src pl)
  | p => p

structure Rules where
  table : CR.Table
  abil : GO → List GPat
  eff : (Nat × Nat) → EffI
  cost : Nat → Cost
  sorc : Nat → Bool
  ab : Nat → List Ab
  mab : Nat → List MAb
  main : Bool
  isLand : Nat → Bool := fun _ => false   -- 305: which card names are lands (card data)
  extraLands : Nat → Nat := fun _ => 0     -- 305.2: extra land drops a permanent with this name grants its controller
  extraP : Nat → Nat := fun _ => 0          -- 305.2: extra land drops this turn from resolved effects, per player
  wpay : (Nat × Nat) → Bool := fun _ => false   -- 702.21a: does the targeting spell's controller pay this ward trigger's cost (choice)
  wcost : Nat → List WPart := fun k => [.mana ⟨{}, k⟩]   -- 702.21a: the cost a ward instance's parameter names (card data; default "ward {k}")
  wpick : (Nat × Nat) → List Nat := fun _ => []    -- 702.21a: the objects the payer chooses, one per discard/sacrifice part in order (choice)
  abG : GO → List Ab → List Ab := fun _ l => l      -- 613.1f layer 6: activated abilities the object has (grants/losses)
  mabG : GO → List MAb → List MAb := fun _ l => l   -- 613.1f layer 6: mana abilities the object has
  maxHand : Game → Nat → Option Nat := fun _ _ => some 7   -- 402.2: maximum hand size per player (none = no maximum); effects may change it
  modes : Nat → Nat := fun _ => 1          -- 700.2: number of modes of a card (1 = not modal)
  xs : Nat → Nat := fun _ => 0             -- 107.3: number of {X} in the card's mana cost
  ntg : Nat → Nat → Nat := fun _ _ => 0    -- 601.2c: targets the spell needs, per mode
  effMX : (Nat × Nat) → Nat → Nat → List Nat → EffI := fun k _ _ _ => eff k   -- 601.2b: the spell's effect for the chosen mode, X and additional costs paid ("if it was kicked")
  effCtx : Nat → Nat → (Nat × Nat) → EffI → EffI := fun _ _ _ e => e   -- 101.4: the resolving effect built with the loop context (active player, seat count); default unchanged
  effDv : (Nat × Nat) → Nat → Nat → List Nat → List Nat → EffI := fun k m x a _ => effMX k m x a   -- 601.2d: the effect given the announced division (one part per target, in target order)
  alts : Nat → List Cost := fun _ => []     -- 118.9/601.2b: alternative costs the card offers (at most one may be chosen)
  adds : Nat → List Cost := fun _ => []     -- 118.8/601.2b: optional additional costs (kicker etc.), each at most once
  divs : Nat → Nat → Nat := fun _ _ => 0   -- 601.2d: amount card nm in mode md divides among its targets (0 = no division)
  extra : TurnPos → Option TurnPos := fun _ => none   -- 500.10: an effect adds a step right after this one (the new step's position)
  skips : TurnPos → Bool := fun _ => false   -- 500.11/614.10: steps skipped by effects ("skip your untap step")
  mv : Nat → Nat := fun _ => 0   -- 202.3: a card's mana value by name (card data)
  smv : Game → Nat → Nat := fun g h => ((g.objs.find? (·.p.id == h)).map (fun o => mv o.p.name)).getD 0   -- 702.85c/701.57a: the mana value object h would have as the spell cast now (X = 0, chosen half: card data); default its card's

def Move.apply (R : Rules) : Move → CS → CS
  | .cast pl i, c => Gm.cast R.cost R.sorc R.main c pl i
  | .act pl src k cs, c => activate (fun o => R.abG o (R.ab o.p.name)) R.main c pl src k cs
  | .mana pl src k paying, c => activateMana (fun o => R.mabG o (R.mab o.p.name)) paying c pl src k
  | .pass, c => { c with ps := gpass R.table R.abil (effOf R.eff) c.ps }

def play (R : Rules) (ms : List Move) (c : CS) : CS := ms.foldl (fun c m => m.apply R c) c

theorem move_valid (R : Rules) (m : Move) (c : CS) (h : Valid12 c.ps.s.g) : Valid12 (m.apply R c).ps.s.g := by
  cases m with
  | cast pl i => exact cast_valid _ _ _ c pl i h
  | act pl src k cs => exact activate_valid _ _ c pl src k cs h
  | mana pl src k paying => exact activateMana_valid _ _ c pl src k h
  | pass => exact gpass_valid_lang _ _ _ _ h

/-- THEOREM: no sequence of legal-or-illegal player inputs ever reaches a game state with a
duplicated or out-of-range object id, for any card pool written in the effect language. -/
theorem play_valid (R : Rules) : ∀ (ms : List Move) (c : CS), Valid12 c.ps.s.g → Valid12 (play R ms c).ps.s.g
  | [], c, h => h
  | m :: ms, c, h => play_valid R ms (m.apply R c) (move_valid R m c h)

/-- a fresh game: objects numbered 0..n-1, counter n -/
theorem start_valid (g : Game) (h : g.objs.map (·.p.id) = List.range g.objs.length) (hf : g.fresh = g.objs.length) :
    Valid12 g := by
  constructor
  · intro o ho
    have : o.p.id ∈ List.range g.objs.length := h ▸ List.mem_map_of_mem ho
    rw [hf]; simpa using this
  · unfold Valid₂; rw [h]; exact List.nodup_range

end CR.GameValid
