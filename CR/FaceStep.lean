import CR.GameValidAllP5
set_option linter.deprecated false
/-!
# R96 (bundle B1): cards with alternative sets of characteristics in the loop's cast and land play

709.3 / 712.8b / 712.9 / 716.3 / 719.3 / 721.3: as a player casts (FIn.castC) or plays (FIn.land) a card
printed with alternative sets of characteristics (GO.nrm present; GO.alt, GO.lay), the set chosen for
it (Game.faceCh, an input of the game) is put in use on the card BEFORE the loop's own cast / land
play looks at it (`faceIn`), so every legality check, cost and timing rule of `fcstep` reads the
chosen set and nothing else (709.3a, 712.8c, 716.3a, 719.3a, 721.3a), and the object put onto the
stack or the battlefield carries it (709.3b, 712.6e, 716.3b, 719.3b, 721.3b). A choice the layout does
not allow (`faceOK`) is refused: nothing happens. If the cast / play does not go through (no new
object: the id counter did not move), the game is exactly as it was (`faceBack`; 730: an illegal
action is reversed).

`fcstepF` is what `gstep` (hence `lstep`, the loop) runs for a player input. A card without
alternative sets (GO.nrm = none) and every other input go straight to `fcstep`.
-/
namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- a zone a card is cast or played from (never a spell or a permanent) -/
def faceZ (o : GO) : Bool := o.zone != .battlefield && o.zone != .stack && o.zone != .phased

/-- object j, where it can be cast or played from, with its k-th set of characteristics in use -/
def faceH (j k : Nat) (o : GO) : GO := if o.p.id == j && faceZ o then o.showAlt k else o

theorem showAlt_kept (k : Nat) (o : GO) : (o.showAlt k).p.id = o.p.id ∧ (o.showAlt k).zone = o.zone ∧
    (o.showAlt k).token = o.token ∧ (o.showAlt k).owner = o.owner ∧ (o.showAlt k).p.ctrl = o.p.ctrl := by
  unfold GO.showAlt; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨GO.castNormal_id o, rfl, rfl, rfl, GO.castNormal_ctrl o⟩

theorem faceH_kept (j k : Nat) : Kept (faceH j k) := by
  intro o; unfold faceH; split
  · exact showAlt_kept k o
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Register the prototype cost key as the card's printed name for name
comparisons, including the legend rule. A failed cast rolls this back. -/
def prototypeNameAlias (g : Game) (id chosen : Nat) : Option (List Int) := do
  let card ← objById g id
  let normal ← card.nrm
  let inset ← card.alt[0]?
  if chosen == 1 && card.lay == Lay.prototype && inset.name != normal.name then
    some [(inset.name : Int), (nameClass g normal.name : Int)]
  else none

def faceChoiceExt (g : Game) (id chosen : Nat) (transformed : Bool) (tag : Nat) : List (List Int) :=
  let state := if transformed then EnterTF.mark g g.fresh else g
  if tag = interchangeableNameTag then
    (prototypeNameAlias g id chosen).toList ++ state.ext tag
  else state.ext tag

/-- the choice as an in-place change of objects (the shape of a generic special action, so every
loop frame proved for those holds for it) -/
def faceSA (j k : Nat) (transformed : Bool := false) : SAct :=
  { h := fun _ _ => faceH j k
    hh := fun _ _ => faceH_kept j k
    e := fun _ g => faceChoiceExt g j k transformed }

/-- the state in which the cast / play is looked at: the chosen set in use on card j -/
def faceIn (s : FC) (j k : Nat) (transformed : Bool := false) : FC :=
  { s with cc := { s.cc with c := setGame ((faceSA j k transformed).run 0 s.cc.c.ps.s.g) s.cc.c } }

/-- nothing new was put anywhere: the game is as it was before the choice -/
def faceBack (s r : FC) : FC := if r.cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh then s else r

/-- which choices a layout allows.
k = 0 (the normal set): not a split card (709.3: a half is chosen; the combined card is no spell),
unless it has fuse and is cast from the hand (702.102a).
k ≥ 1 (the k-th alternative): it is printed on the card; a land play: only a modal double-faced
card's other face (712.9); a cast: a half of a split card (709.3), the other face of a modal
double-faced card (712.8b), the Adventure (716.3), the Omen (721.3), the prototype frame (719.3).
Never: a flip card's bottom half (710.2), a nonmodal double-faced card's back face (712.8 front
face up by default), a meld card's back (713), a prepare spell (723.3). -/
def faceOK (land : Bool) (o : GO) (k : Nat) : Bool :=
  if k = 0 then o.lay != Lay.split && (o.lay != Lay.fuse || (o.zone == .hand && !land))
  else decide (k ≤ o.alt.length) &&
    (if land then o.lay == Lay.mdfc
     else ((o.lay == Lay.split || o.lay == Lay.fuse) && decide (k ≤ 2)) || o.lay == Lay.mdfc ||
          o.lay == Lay.adventure || o.lay == Lay.omen || o.lay == Lay.prototype)

def freeTransformedTag : Nat := 200

def transformCastCard (o : GO) : Bool :=
  o.zone == .exile && o.lay == Lay.tdfc && o.nrm.isSome && !o.alt.isEmpty

/-- A permission names the exiled card and the player who may cast its
back face. It shares the ordinary free-cast window and expiry. -/
def offerFreeTransformed (player card : Nat) : EffI :=
  .book (fun g =>
    if liveP g player && (objById g card).any transformCastCard then
      { g with
        fcast := g.fcast ++ [(player, card, none)]
        ext := fun tag => if tag = freeTransformedTag then
          g.ext tag ++ [[(player : Int), (card : Int)]] else g.ext tag }
    else g) (fun g => by
      by_cases eligible : (liveP g player && (objById g card).any transformCastCard) = true <;> simp [eligible])

def freeTransformedFor (g : Game) (player card : Nat) : Bool :=
  freeFor g player card && (g.ext freeTransformedTag).contains [(player : Int), (card : Int)]

def forceTransformed (land : Bool) (s : FC) (o : GO) : Bool :=
  let g := s.cc.c.ps.s.g
  !land && transformCastCard o && freeTransformedFor g (castPl g s.cc.c.ps.holder o.p.id) o.p.id

/-- Disturb is printed on the front face. Its alternative-cost slot and
graveyard permission are configured on the spell's back face. -/
def disturbTransformed (R : Rules) (s : FC) (alt : Option Nat) (o : GO) : Bool :=
  let g := s.cc.c.ps.s.g
  let pl := castPl g s.cc.c.ps.holder o.p.id
  o.zone == .graveyard && o.lay == Lay.tdfc && o.owner == pl &&
    (o.nrm.any fun front => alt.isSome && R.disturb front.name == alt) &&
    (o.alt.head?.any fun back => R.gyc back.name == some (alt, false)) &&
    (findCast g pl o.p.id).isNone &&
    (graveCastChoice g pl o.p.id).all (· == [Int.ofNat pl, Int.ofNat o.p.id, -2])

/-- A face-down double-faced spell uses the card's front-face data
to find its permission, regardless of any face choice for a face-up cast. -/
def announcedFace (s : FC) (card : Nat) (o : GO) (faceDown : Bool) : Nat :=
  if faceDown && (o.lay == Lay.tdfc || o.lay == Lay.mdfc) then 0 else s.cc.c.ps.s.g.faceCh card

@[simp] theorem announcedFace_up (s : FC) (card : Nat) (o : GO) :
    announcedFace s card o false = s.cc.c.ps.s.g.faceCh card := rfl

/-- one cast / land play of card j through the choice of its set of characteristics -/
def faceStep (run : FC → FC) (land : Bool) (s : FC) (j : Nat) (faceDown : Bool := false)
    (disturb : GO → Bool := fun _ => false) : FC :=
  match objById s.cc.c.ps.s.g j with
  | none => run s
  | some o =>
    let transformed := forceTransformed land s o || disturb o
    let index := if transformed then 1 else announcedFace s j o faceDown
    if o.nrm.isNone then run s
    else if (transformed && !faceDown) || (!transformed && faceOK land o (announcedFace s j o faceDown)) then
      faceBack s (run (faceIn s j index transformed))
    else s

theorem faceStep_forced_transformed (run : FC → FC) (s : FC) (card : Nat) (faceDown : Bool) (o : GO)
    (found : objById s.cc.c.ps.s.g card = some o) (normal : o.nrm.isSome = true)
    (permission : forceTransformed false s o = true) :
    faceStep run false s card faceDown = if faceDown then s else faceBack s (run (faceIn s card 1 true)) := by
  have present : o.nrm.isNone = false := by cases profile : o.nrm <;> simp_all
  cases faceDown <;> simp [faceStep, found, present, permission]

/-- THE LOOP'S PLAYER-INPUT STEP (run by gstep): fcstep, with casts and land plays going through the
choice of the card's set of characteristics. While the step is done (the input only advances the
turn) nothing is chosen. -/
def fcstepF (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)
    (s : FC) (i : FIn) : FC :=
  match i with
  | .castC j _ _ _ alt _ _ faceDown =>
    if s.cc.c.ps.stepDone then fcstep R ctr cpy dest tgt legal X a s i
    else faceStep (fun s' => fcstep R ctr cpy dest tgt legal X a s' i) false s j faceDown (disturbTransformed R s alt)
  | .land j =>
    if s.cc.c.ps.stepDone then fcstep R ctr cpy dest tgt legal X a s i
    else faceStep (fun s' => fcstep R ctr cpy dest tgt legal X a s' i) true s j
  | _ => fcstep R ctr cpy dest tgt legal X a s i

/-! ## frames: whatever fcstep and an in-place change keep, fcstepF keeps -/

theorem faceStep_rel (Rel : FC → FC → Prop) (refl : ∀ s, Rel s s)
    (trans : ∀ {a b c : FC}, Rel a b → Rel b c → Rel a c)
    (run : FC → FC) (hr : ∀ s, Rel s (run s)) (hf : ∀ s j k transformed, Rel s (faceIn s j k transformed))
    (land : Bool) (s : FC) (j : Nat) (faceDown : Bool) (disturb : GO → Bool) : Rel s (faceStep run land s j faceDown disturb) := by
  unfold faceStep; split
  · exact hr s
  · rename_i o found
    split
    · exact hr s
    · dsimp only; split
      · let selected := faceIn s j (if forceTransformed land s o || disturb o then 1 else announcedFace s j o faceDown)
          (forceTransformed land s o || disturb o)
        change Rel s (faceBack s (run selected))
        by_cases returned : (run selected).cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh
        · simpa [faceBack, returned] using refl s
        · rw [faceBack, if_neg returned]
          exact trans (hf s j _ _) (hr selected)
      · exact refl s

/-- a reflexive, transitive relation between the states before and after that fcstep keeps and the
choice keeps is kept by the loop's step -/
theorem fcstepF_rel (Rel : FC → FC → Prop) (refl : ∀ s, Rel s s)
    (trans : ∀ {a b c : FC}, Rel a b → Rel b c → Rel a c)
    (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a : Bool)
    (hr : ∀ s i, Rel s (fcstep R ctr cpy dest tgt legal X a s i)) (hf : ∀ s j k transformed, Rel s (faceIn s j k transformed))
    (s : FC) (i : FIn) : Rel s (fcstepF R ctr cpy dest tgt legal X a s i) := by
  cases i with
  | castC j md x tg alt adds dv fd =>
    unfold fcstepF; dsimp only; split
    · exact hr s _
    · exact faceStep_rel Rel refl trans _ (fun s' => hr s' _) hf false s j fd (disturbTransformed R s alt)
  | land j =>
    unfold fcstepF; dsimp only; split
    · exact hr s _
    · exact faceStep_rel Rel refl trans _ (fun s' => hr s' _) hf true s j false (fun _ => false)
  | _ => exact hr s _

/-- the same for a one-state property -/
theorem fcstepF_ind (P : FC → Prop) (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a : Bool)
    (hr : ∀ s i, P s → P (fcstep R ctr cpy dest tgt legal X a s i)) (hf : ∀ s j k transformed, P s → P (faceIn s j k transformed))
    (s : FC) (i : FIn) (h : P s) : P (fcstepF R ctr cpy dest tgt legal X a s i) :=
  fcstepF_rel (fun a b => P a → P b) (fun _ h => h) (fun h1 h2 h => h2 (h1 h)) R ctr cpy dest tgt legal X a hr hf s i h

/-- the relation on window states (the form the relation files use): fcstep keeps it and every
generic in-place change (SAct) keeps it -/
theorem fcstepF_relW (Rel : WG → WG → Prop) (refl : ∀ a, Rel a a)
    (trans : ∀ {a b c : WG}, Rel b c → Rel a b → Rel a c)
    (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a : Bool)
    (hr : ∀ s i, Rel s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s)
    (hsa : ∀ (s : FC) (sa : SAct) pl, Rel s.cc.c.ps.s (setGame (sa.run pl s.cc.c.ps.s.g) s.cc.c).ps.s)
    (s : FC) (i : FIn) : Rel s.cc.c.ps.s (fcstepF R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
  fcstepF_rel (fun a b => Rel a.cc.c.ps.s b.cc.c.ps.s) (fun _ => refl _) (fun h1 h2 => trans h2 h1)
    R ctr cpy dest tgt legal X a hr (fun s j k transformed => hsa s (faceSA j k transformed) 0) s i

/-! ## the loop invariants -/

theorem faceH_bf (j k : Nat) (o : GO) (h : onBf o = true) : faceH j k o = o := by
  have hz : o.zone = .battlefield := by simpa [onBf] using h
  simp [faceH, faceZ, hz]

theorem faceH_onBf (j k : Nat) (o : GO) : onBf (faceH j k o) = onBf o := by
  simp [onBf, (faceH_kept j k o).2.1]

/-- a question asked only of permanents has the same answer after the choice -/
theorem faceH_any (j k : Nat) (P : GO → Bool) (hP : ∀ o, onBf o = false → P o = false) (l : List GO) :
    (l.map (faceH j k)).any P = l.any P := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [List.map_cons, List.any_cons, ih]
    by_cases hb : onBf o = true
    · rw [faceH_bf j k o hb]
    · have hb' : onBf o = false := by simpa using hb
      rw [hP o hb', hP (faceH j k o) (by rw [faceH_onBf]; exact hb')]

theorem faceIn_onBfId (s : FC) (j k i : Nat) :
    onBfId (faceIn s j k).cc.c.ps.s.g i = onBfId s.cc.c.ps.s.g i :=
  faceH_any j k (fun o => o.p.id == i && onBf o && o.p.isCreature && !o.p.hasType SB.CT.battle) (fun o h => by simp [h]) _

theorem faceIn_ok (s : FC) (j k : Nat) (h : FCOK s) (transformed : Bool := false) : FCOK (faceIn s j k transformed) := by
  have l := sactC_ok (faceSA j k transformed) 0 s.cc.c h.1 h.2.1
  refine ⟨l.1, l.2, fun a ha => ?_, fun b hb => ?_⟩
  · exact (faceIn_onBfId s j k a).trans (h.2.2.1 a ha)
  · exact ⟨(faceIn_onBfId s j k b.1).trans (h.2.2.2 b hb).1, (h.2.2.2 b hb).2⟩

/-- THEOREM: the loop's step with the choice of characteristics never reaches an invalid state -/
theorem fcstepF_ok (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCOK s) :
    FCOK (fcstepF R ctr cpy dest tgt legal X a s i) :=
  fcstepF_ind FCOK R ctr cpy dest tgt legal X a (fun s i h => fcstep_ok R ctr cpy dest tgt legal X a s i h)
    (fun s j k transformed h => faceIn_ok s j k h transformed) s i h

theorem fcstepF_prio (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : FCPrio R.table.n s) :
    FCPrio R.table.n (fcstepF R ctr cpy dest tgt legal X a s i) :=
  fcstepF_ind (FCPrio R.table.n) R ctr cpy dest tgt legal X a (fun s i h => fcstep_prio R ctr cpy dest tgt legal X a s i h)
    (fun _ _ _ _ h => h) s i h

/-- the choice changes no id, zone or the id counter -/
theorem faceIn_fresh (s : FC) (j k : Nat) : (faceIn s j k).cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh := rfl

theorem faceIn_done (s : FC) (j k : Nat) : (faceIn s j k).cc.c.ps.stepDone = s.cc.c.ps.stepDone := rfl


/-! ## properties a cast / land play re-establishes whenever it goes through -/

/-- the inputs that put a card somewhere: a cast or a land play -/
def FIn.isPut : FIn → Bool
  | .castC _ _ _ _ _ _ _ _ => true
  | .land _ => true
  | _ => false

/-- a cast or land play, while a player may act, either leaves the state exactly as it was or ends
in the loop's own move pipeline (fcAct / the priority check) -/
theorem fcstep_put_or (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (Q : CC → Prop)
    (hA : ∀ (R' : Rules) tg' pl card required choice cc result,
      fcCastAct R' ctr cpy dest tg' legal X s.pos.active pl card required choice cc = some result → Q result)
    (hC : ∀ cc : CC, Q ((CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X cc))
    (hi : i.isPut = true) (hd : ¬ s.cc.c.ps.stepDone = true) :
    fcstep R ctr cpy dest tgt legal X a s i = s ∨ Q (fcstep R ctr cpy dest tgt legal X a s i).cc := by
  cases i with
  | castC j md x tg alt adds dv fd =>
    unfold fcstep; dsimp only
    rw [if_neg hd]
    split
    · exact Or.inl rfl
    · split
      · split
        · split
          · exact Or.inl rfl
          · rename_i result success
            exact Or.inr (hA _ _ _ _ _ _ _ result success)
        · exact Or.inl rfl
      · exact Or.inl rfl
  | land j =>
    unfold fcstep; dsimp only
    rw [if_neg hd]
    split
    · exact Or.inr (hC _)
    · exact Or.inl rfl
  | _ => simp [FIn.isPut] at hi

/-- a property fcstep keeps, and that a cast / land play establishes whenever it changes the state,
is kept by the loop's step -/
theorem fcstepF_or (P : FC → Prop) (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a : Bool)
    (hr : ∀ s i, P s → P (fcstep R ctr cpy dest tgt legal X a s i))
    (ho : ∀ (s : FC) (i : FIn), i.isPut = true → ¬ s.cc.c.ps.stepDone = true →
      fcstep R ctr cpy dest tgt legal X a s i = s ∨ P (fcstep R ctr cpy dest tgt legal X a s i))
    (s : FC) (i : FIn) (h : P s) : P (fcstepF R ctr cpy dest tgt legal X a s i) := by
  have key : ∀ (land : Bool) (j : Nat) (faceDown : Bool) (disturb : GO → Bool), i.isPut = true → ¬ s.cc.c.ps.stepDone = true →
      P (faceStep (fun s' => fcstep R ctr cpy dest tgt legal X a s' i) land s j faceDown disturb) := by
    intro land j faceDown disturb hi hd
    unfold faceStep; split
    · exact hr s i h
    · rename_i o found
      split
      · exact hr s i h
      · dsimp only; split
        · let selected := faceIn s j (if forceTransformed land s o || disturb o then 1 else announcedFace s j o faceDown)
            (forceTransformed land s o || disturb o)
          change P (faceBack s (fcstep R ctr cpy dest tgt legal X a selected i))
          by_cases returned : (fcstep R ctr cpy dest tgt legal X a selected i).cc.c.ps.s.g.fresh = s.cc.c.ps.s.g.fresh
          · rwa [faceBack, if_pos returned]
          · rw [faceBack, if_neg returned]
            rcases ho selected i hi hd with e | e
            · apply False.elim
              apply returned
              rw [e]
              rfl
            · exact e
        · exact h
  cases i with
  | castC j md x tg alt adds dv fd =>
    unfold fcstepF; dsimp only; split
    · exact hr s _ h
    · rename_i hd; exact key false j fd (disturbTransformed R s alt) rfl hd
  | land j =>
    unfold fcstepF; dsimp only; split
    · exact hr s _ h
    · rename_i hd; exact key true j false (fun _ => false) rfl hd
  | _ => exact hr s _ h

/-- every object after the choice is an object before it with the choice applied -/
theorem faceIn_mem (s : FC) (j k : Nat) (transformed : Bool) (o' : GO)
    (h : o' ∈ (faceIn s j k transformed).cc.c.ps.s.g.objs) :
    ∃ o ∈ s.cc.c.ps.s.g.objs, o' = faceH j k o := by
  have h' : o' ∈ s.cc.c.ps.s.g.objs.map (faceH j k) := h
  obtain ⟨o, hm, e⟩ := List.mem_map.mp h'
  exact ⟨o, hm, e.symm⟩

end CR.GameValidAll
