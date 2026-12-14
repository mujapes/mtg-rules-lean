import CR.GameValidAll
/-!
# 103: starting the game (GAPS 266)

Before turn 1 (103.1-103.6): the starting player is chosen, every library is shuffled, each
player draws an opening hand of seven, then mulligans (London, 103.5): a player who
mulligans shuffles their hand into their library, draws seven again, and once done puts one
card per mulligan taken on the bottom. Shuffles are inputs (the outcome of the random order,
as a permutation of positions); an input that is not a permutation leaves the library as is.
The two-player first-turn draw skip (103.8a) is in the loop itself (`skipX`).

`pregame` produces the turn-1 state; `start_game_ok` shows whole games from it never reach
an invalid state.
-/
namespace CR.Pregame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-! ## library reordering (shuffle, bottom): a permutation of the objects -/

/-- reorder pl's library: position k of the new library is old position ord[k]; accepted only
if ord is a permutation of the positions -/
def relib (pl : Nat) (ord : List Nat) (g : Game) : Game :=
  let lib := g.objs.filter (isLib pl)
  if ord.isPerm (List.range lib.length) then
    { g with objs := g.objs.filter (fun o => !isLib pl o) ++ ord.filterMap (lib[·]?) }
  else g

theorem range_filterMap {α : Type} : ∀ (l : List α), (List.range l.length).filterMap (l[·]?) = l
  | [] => rfl
  | a :: t => by
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.filterMap_cons, List.getElem?_cons_zero, List.filterMap_map]
    congr 1
    have : ((fun i => (a :: t)[i]?) ∘ Nat.succ) = (fun i => t[i]?) := by funext i; simp
    rw [this]; exact range_filterMap t

theorem relib_perm (pl ord) (g : Game) : (relib pl ord g).objs.Perm g.objs := by
  unfold relib; dsimp only; split
  · rename_i h
    have hp : ord.Perm (List.range (g.objs.filter (isLib pl)).length) := List.isPerm_iff.mp h
    have h2 := (hp.filterMap (fun i => (g.objs.filter (isLib pl))[i]?))
    rw [range_filterMap] at h2
    have e : (g.objs.filter (fun o => !isLib pl o) ++ g.objs.filter (isLib pl)).Perm g.objs :=
      List.perm_append_comm.trans (List.filter_append_perm (isLib pl) g.objs)
    exact (List.Perm.append_left _ h2).trans e
  · exact List.Perm.refl _

theorem relib_fresh (pl ord) (g : Game) : (relib pl ord g).fresh = g.fresh := by
  unfold relib; dsimp only; split <;> rfl

/-- 103.3 / 701.24: shuffle = the library in the random order the input gives -/
def shuffle (pl : Nat) (ord : List Nat) (g : Game) : Game := relib pl ord g


private theorem idxOf_map_range : ∀ (keys : List Nat), keys.Nodup →
    keys.map (fun key => keys.idxOf key) = List.range keys.length
  | [], _ => rfl
  | head :: rest, distinct => by
    have parts := List.nodup_cons.mp distinct
    rw [List.map_cons, List.idxOf_cons_self, List.length_cons, List.range_succ_eq_map]
    congr 1
    have mapRest : rest.map (fun key => (head :: rest).idxOf key) =
        (rest.map (fun key => rest.idxOf key)).map Nat.succ := by
      rw [List.map_map]
      apply List.map_congr_left
      intro key member
      have different : head ≠ key := fun eq => parts.1 (eq ▸ member)
      simp [List.idxOf_cons, different, Function.comp_def]
    rw [mapRest, idxOf_map_range rest parts.2]

private theorem same_object_in_ids {l : List GO} (ids : (l.map (·.p.id)).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, a.p.id = b.p.id → a = b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at ids
    intro a ha b hb eq
    rcases List.mem_cons.mp ha with same | tailA
    · subst a
      rcases List.mem_cons.mp hb with rfl | tailB
      · rfl
      · exact (ids.1 (List.mem_map.mpr ⟨b, tailB, eq.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | tailB
      · exact (ids.1 (List.mem_map.mpr ⟨a, tailA, eq⟩)).elim
      · exact ih ids.2 a tailA b tailB eq

/-- Every permutation of the library is realized by a valid shuffle input.
Unique IDs distinguish physical objects even when the card faces agree. -/
theorem shuffle_realizes_permutation (pl : Nat) (g : Game) (wanted : List GO)
    (distinct : ((g.objs.filter (isLib pl)).map (·.p.id)).Nodup)
    (permutation : wanted.Perm (g.objs.filter (isLib pl))) :
    ∃ order : List Nat, order.Perm (List.range (g.objs.filter (isLib pl)).length) ∧
      ((shuffle pl order g).objs.filter (isLib pl)) = wanted := by
  let lib := g.objs.filter (isLib pl)
  let keys := lib.map (·.p.id)
  let index := fun o : GO => keys.idxOf o.p.id
  let order := wanted.map index
  have orderOK : order.Perm (List.range lib.length) := by
    have perm := (permutation.map (fun o => o.p.id)).map (fun key => keys.idxOf key)
    change (wanted.map (·.p.id) |>.map (fun key => keys.idxOf key)).Perm
      (keys.map (fun key => keys.idxOf key)) at perm
    rw [idxOf_map_range keys distinct, List.length_map] at perm
    simpa [order, index, List.map_map, Function.comp_def] using perm
  have lookup (o : GO) (member : o ∈ lib) : lib[index o]? = some o := by
    have keyMem : o.p.id ∈ keys := List.mem_map.mpr ⟨o, member, rfl⟩
    have keyBound : index o < keys.length := List.idxOf_lt_length_of_mem keyMem
    have bound : index o < lib.length := by simpa [keys] using keyBound
    have key : (lib[index o]'bound).p.id = o.p.id := by
      have hk : keys[index o]'keyBound = o.p.id := List.getElem_idxOf keyBound
      dsimp only [keys] at hk
      rw [List.getElem_map] at hk
      exact hk
    rw [List.getElem?_eq_getElem bound, same_object_in_ids distinct _ (List.getElem_mem bound) _ member key]
  have read (l : List GO) (contained : ∀ o ∈ l, o ∈ lib) :
      (l.map index).filterMap (lib[·]?) = l := by
    induction l with
    | nil => rfl
    | cons o rest ih =>
      simp only [List.map_cons, List.filterMap_cons, lookup o (contained o (List.mem_cons_self ..)),
        ih (fun a mem => contained a (List.mem_cons_of_mem _ mem))]
  have keep : wanted.filter (isLib pl) = wanted := by
    apply List.filter_eq_self.mpr
    intro o member
    exact (List.mem_filter.mp (permutation.mem_iff.mp member)).2
  refine ⟨order, orderOK, ?_⟩
  have accepted : order.isPerm (List.range (g.objs.filter (isLib pl)).length) = true :=
    List.isPerm_iff.mpr orderOK
  simp only [shuffle, relib, accepted, ite_true]
  rw [show (order.filterMap (lib[·]?)) = wanted from read wanted (fun o m => permutation.mem_iff.mp m)]
  rw [List.filter_append, keep]
  have empty : ((g.objs.filter (fun o => !isLib pl o)).filter (isLib pl)) = [] := by
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro o _
    cases h : isLib pl o <;> simp [h]
  rw [empty, List.nil_append]

/-- 103.5: the cards put back this mulligan (ids ≥ f0) go to the bottom, in that order -/
def bottomNew (pl f0 : Nat) (g : Game) : Game :=
  let n := (g.objs.filter (isLib pl)).length
  let lib := g.objs.filter (isLib pl)
  relib pl ((List.range n).filter (fun i => (lib[i]?).any (fun o => decide (o.p.id < f0))) ++
            (List.range n).filter (fun i => !(lib[i]?).any (fun o => decide (o.p.id < f0)))) g


theorem perm_DQ (s : WG) (g : Game) (hp : g.objs.Perm s.g.objs) (hf : g.fresh = s.g.fresh) (h : DQ s) :
    DQ { s with g := g } := by
  obtain ⟨⟨h1, h2⟩, ⟨h4, h5, hpend⟩, ht, h6⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, hpend⟩, ?_, ?_⟩
  · intro o ho; rw [hf]; exact h1 o (hp.mem_iff.mp ho)
  · exact (hp.map _).nodup_iff.mpr h2
  · intro x hx hs; obtain ⟨o, ho, e1, e2⟩ := h4 x hx hs; exact ⟨o, hp.mem_iff.mpr ho, e1, e2⟩
  · intro o ho; exact h5 o (hp.mem_iff.mp ho)
  · intro o ho; exact ht o (hp.mem_iff.mp ho)
  · intro o ho; exact h6 o (hp.mem_iff.mp ho)

theorem relib_DQ (pl ord) (s : WG) (h : DQ s) : DQ { s with g := relib pl ord s.g } :=
  perm_DQ s _ (relib_perm pl ord s.g) (relib_fresh pl ord s.g) h

/-! ## moving a card out of hand or library, drawing -/

/-- move the first object matching q (never on the battlefield) to zone z (not the stack/battlefield) -/
theorem first_DQ (q : GO → Bool) (z : Zone) (hz : z ≠ .stack) (hzo : z ≠ .outside) (hzb : z ≠ .battlefield)
    (hq : ∀ o, q o = true → o.zone ≠ .battlefield ∧ o.zone ≠ .phased) (s : WG) (h : DQ s) :
    DQ { s with g := (EffI.first q z).run s.g } := by
  have t2 := effOf_T2 (fun _ => EffI.first q z) (0, 0) s ⟨h.1, h.2.1⟩
  refine ⟨t2.1, t2.2, ?_, ?_⟩
  · intro x hx ht
    simp only [EffI.run, if_neg (show ¬(z = Zone.stack ∨ z = Zone.outside) from fun e => e.elim hz hzo), entZ_other _ _ _ hzb, moveFirst] at hx
    split at hx
    · exact h.2.2.1 x hx ht
    · rename_i r hr
      rcases firstTo_cases _ _ _ _ r hr x hx with h1 | ⟨_, o, ho, hqo, htk⟩
      · exact h.2.2.1 x h1 ht
      · exact absurd (h.2.2.1 o ho (htk ▸ ht)) (fun e => e.elim (hq o (by simp only [Bool.and_eq_true] at hqo; exact hqo.2.2)).1 (hq o (by simp only [Bool.and_eq_true] at hqo; exact hqo.2.2)).2)
  · intro x hx hzs
    simp only [EffI.run, if_neg (show ¬(z = Zone.stack ∨ z = Zone.outside) from fun e => e.elim hz hzo), entZ_other _ _ _ hzb, moveFirst] at hx
    split at hx
    · exact h.2.2.2 x hx hzs
    · rename_i r hr
      rcases firstTo_cases _ _ _ _ r hr x hx with h1 | ⟨h1, _⟩
      · exact h.2.2.2 x h1 hzs
      · rw [h1] at hzs; exact absurd hzs hz

theorem drawG_DQ (pl : Nat) (s : WG) (h : DQ s) : DQ { s with g := drawG pl s.g } := by
  cases hs : (drawL pl s.g.fresh s.g.objs).isSome
  · have hn : drawL pl s.g.fresh s.g.objs = none := by simpa using hs
    have e : (drawG pl s.g).objs = s.g.objs ∧ (drawG pl s.g).fresh = s.g.fresh := by simp [drawG, hn]
    exact perm_DQ s _ (by rw [e.1]) e.2 h
  · rw [drawG_eff pl s.g hs]
    refine first_DQ _ _ (by decide) (by decide) (by decide) ?_ s h
    intro o ho; simp only [isLib, Bool.and_eq_true, beq_iff_eq] at ho; rw [ho.1]; decide

def draw7 (pl : Nat) (g : Game) : Game := (List.range 7).foldl (fun g _ => drawG pl g) g

theorem draw7_DQ (pl : Nat) (s : WG) (h : DQ s) : DQ { s with g := draw7 pl s.g } := by
  unfold draw7
  generalize List.range 7 = l
  induction l generalizing s with
  | nil => exact h
  | cons _ t ih =>
    simp only [List.foldl_cons]
    exact ih { s with g := drawG pl s.g } (drawG_DQ pl s h)

/-- hand card i of pl to their library -/
def toLib (pl i : Nat) : EffI := .first (fun o => o.p.id == i && isZ .hand pl o) .library

def toLibAll (pl : Nat) (ids : List Nat) (g : Game) : Game := ids.foldl (fun g i => (toLib pl i).run g) g

theorem toLibAll_DQ (pl : Nat) : ∀ (ids : List Nat) (s : WG), DQ s → DQ { s with g := toLibAll pl ids s.g }
  | [], _, h => h
  | i :: is, s, h => by
    unfold toLibAll; simp only [List.foldl_cons]
    have h1 := first_DQ (fun o => o.p.id == i && isZ .hand pl o) .library (by decide) (by decide) (by decide)
      (by intro o ho; simp only [Bool.and_eq_true, isZ, beq_iff_eq] at ho; rw [ho.2.1]; decide) s h
    exact toLibAll_DQ pl is _ h1

def handIds (pl : Nat) (g : Game) : List Nat := (g.objs.filter (isZ .hand pl)).map (·.p.id)

/-- 103.5 (London): one mulligan: hand into library, shuffle, draw seven -/
def mull1 (pl : Nat) (ord : List Nat) (g : Game) : Game :=
  draw7 pl (shuffle pl ord (toLibAll pl (handIds pl g) g))

/-- 103.5: a player's mulligans, then one card per mulligan from hand to the bottom -/
def mulls (pl : Nat) (shs : List (List Nat)) (bot : List Nat) (g : Game) : Game :=
  let g1 := shs.foldl (fun g o => mull1 pl o g) g
  if shs = [] then g1 else bottomNew pl g1.fresh (toLibAll pl (bot.take shs.length) g1)

theorem mull1_DQ (pl ord) (s : WG) (h : DQ s) : DQ { s with g := mull1 pl ord s.g } :=
  draw7_DQ pl { s with g := shuffle pl ord (toLibAll pl (handIds pl s.g) s.g) }
    (relib_DQ pl ord { s with g := toLibAll pl (handIds pl s.g) s.g } (toLibAll_DQ pl (handIds pl s.g) s h))

theorem mullsF_DQ (pl : Nat) : ∀ (l : List (List Nat)) (s : WG), DQ s →
    DQ { s with g := l.foldl (fun g o => mull1 pl o g) s.g }
  | [], _, h => h
  | o :: t, s, h => by
    have r := mullsF_DQ pl t { s with g := mull1 pl o s.g } (mull1_DQ pl o s h)
    dsimp only at r; simp only [List.foldl_cons]; exact r

theorem mulls_DQ (pl shs bot) (s : WG) (h : DQ s) : DQ { s with g := mulls pl shs bot s.g } := by
  have m := mullsF_DQ pl shs s h
  by_cases hs : shs = []
  · subst hs; exact h
  · have e : mulls pl shs bot s.g = bottomNew pl (shs.foldl (fun g o => mull1 pl o g) s.g).fresh
        (toLibAll pl (bot.take shs.length) (shs.foldl (fun g o => mull1 pl o g) s.g)) := by
      simp only [mulls, if_neg hs]
    rw [e]
    have t := toLibAll_DQ pl (bot.take shs.length) _ m
    dsimp only [bottomNew]
    exact relib_DQ pl _ { s with g := toLibAll pl (bot.take shs.length) (shs.foldl (fun g o => mull1 pl o g) s.g) } t

/-! ## the pregame -/

/-- 103.1-103.5 for n players: starting player `start`, opening shuffles `sh0`, then each
player's opening hand, then each player's mulligans `ml` (shuffles, cards to the bottom) -/
def pregameG (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (g : Game) : Game :=
  let g1 := (List.range n).foldl (fun g p => draw7 p (shuffle p (sh0 p) g)) g
  (List.range n).foldl (fun g p => mulls p (ml p).1 (ml p).2 g) g1

theorem open_DQ (sh0 : Nat → List Nat) : ∀ (l : List Nat) (s : WG), DQ s →
    DQ { s with g := l.foldl (fun g p => draw7 p (shuffle p (sh0 p) g)) s.g }
  | [], _, h => h
  | p :: t, s, h => by
    have r := open_DQ sh0 t { s with g := draw7 p (shuffle p (sh0 p) s.g) }
      (draw7_DQ p { s with g := shuffle p (sh0 p) s.g } (relib_DQ p (sh0 p) s h))
    dsimp only at r; simp only [List.foldl_cons]; exact r

theorem mullAll_DQ (ml : Nat → List (List Nat) × List Nat) : ∀ (l : List Nat) (s : WG), DQ s →
    DQ { s with g := l.foldl (fun g p => mulls p (ml p).1 (ml p).2 g) s.g }
  | [], _, h => h
  | p :: t, s, h => by
    simp only [List.foldl_cons]
    exact mullAll_DQ ml t { s with g := mulls p (ml p).1 (ml p).2 s.g } (mulls_DQ p _ _ s h)

theorem pregameG_DQ (n sh0 ml) (s : WG) (h : DQ s) : DQ { s with g := pregameG n sh0 ml s.g } :=
  mullAll_DQ ml (List.range n) { s with g := (List.range n).foldl (fun g p => draw7 p (shuffle p (sh0 p) g)) s.g }
    (open_DQ sh0 (List.range n) s h)

/-- the turn-1 state: the starting player is active and holds priority (103.1, 103.8),
no combat, turn count 1 -/
def pregame (n start : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : FC :=
  let ap := start % n
  let g := { pregameG n sh0 ml s.cc.c.ps.s.g with tlands := 0, landSeats := [] }   -- 305.2: no land played yet (R94: Game.tlands is the one counter)
  { s with pos := { s.pos with active := ap },
           cc := { c := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := g }, active := ap, holder := ap, passes := 0 } },
                   prot := s.cc.prot },
           turnNo := 1, casts := 0 }

theorem pregame_ok (n start sh0 ml) (s : FC) (h : FCOK s) : FCOK (pregame n start sh0 ml s) := by
  have d := perm_DQ _ { pregameG n sh0 ml s.cc.c.ps.s.g with tlands := 0, landSeats := [] } (List.Perm.refl _) rfl
    (pregameG_DQ n sh0 ml s.cc.c.ps.s ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1⟩)
  refine ⟨⟨d.1, d.2.1, d.2.2.1⟩, d.2.2.2, ?_, ?_⟩ <;> intro x hx <;> simp [pregame] at hx

theorem pregame_prio (n start sh0 ml) (s : FC) (hn : 0 < n) (h : FCPrio n s) : FCPrio n (pregame n start sh0 ml s) :=
  ⟨⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, hn⟩, Nat.mod_lt _ hn⟩

/-- THEOREM (103 + whole games): a game started by the rules of 103 and then played in turn
order never reaches an invalid state -/
theorem start_game_ok (R ctr cpy dest tgt legal X a) (start sh0 ml) (s : FC) (is : List FIn)
    (h : FCOK s) (hp : FCPrio R.table.n s) :
    FCOK (fcrun R ctr cpy dest tgt legal X a is (pregame R.table.n start sh0 ml s)) ∧
    FCPrio R.table.n (fcrun R ctr cpy dest tgt legal X a is (pregame R.table.n start sh0 ml s)) :=
  fcrun_all R ctr cpy dest tgt legal X a is _ (pregame_ok _ _ _ _ s h)
    (pregame_prio _ _ _ _ s R.table.hn hp)

/-- 103.3: shuffling only reorders the library: the same objects are in the game -/
theorem shuffle_same_cards (pl ord) (g : Game) : (shuffle pl ord g).objs.Perm g.objs := relib_perm _ _ g

/-- 103.1: the starting player takes the first turn and has priority first -/
theorem pregame_start (n start sh0 ml) (s : FC) :
    (pregame n start sh0 ml s).pos.active = start % n ∧ (pregame n start sh0 ml s).cc.c.ps.holder = start % n :=
  ⟨rfl, rfl⟩

/-- 103.8a: in a two-player game, the starting player's first draw step draws nothing -/
theorem first_draw_skipped (R : Rules) (s : FC) (X : RCtx) (h1 : s.turnNo = 1) (h2 : R.table.n = 2) (g ap) :
    (skipX R s X).drawR g ap = some (.prims 0 []) := by
  simp [skipX, h1, h2]

end CR.Pregame
