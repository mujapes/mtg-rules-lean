import CR.ManaCast
import CR.GameCosts
import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.GameValidStackP3
import CR.GameValidStackP4
import CR.GameValidStackP5
import CR.DayNightPrev
import CR.ReplTrace
-- part 6 of CR.GameValidStack (lines 1648-1975 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid CR.ReplOne

theorem eraseU_pend (s : WG) (u : Nat) : (eraseU s u).pend = s.pend := by
  unfold eraseU; split
  · split <;> rfl
  · rfl

/-- the source of the spell/ability a ward trigger names (whose controller pays) -/
def wardSrc (s : WG) (x : Nat × Nat) : Nat :=
  if isSpell (wardTgt x) then (wardTgt x).1 else ((s.etg.find? (·.1 == (wardTgt x).1)).map (·.2.1.1)).getD 0

def resolvingAbilityControllerTag : Nat := 162

def recordedAbilityController (s : WG) (entry : Nat × Nat) : Option Nat :=
  recOf s entry >>= fun record => s.eControllers.lookup record.1

/-- The payer is the controller of the targeted stack entry. For
an ability, prefer its recorded controller to control of its source. -/
def wardPayer (s : WG) (x : Nat × Nat) : Option Nat :=
  let sourceController := fun _ => ctlOf s.g (wardSrc s x)
  if isSpell (wardTgt x) then sourceController ()
  else (recordedAbilityController s (wardTgt x)).orElse sourceController

def resolvingAbilityController (g : Game) (entry : Nat × Nat) : Option Nat :=
  ((g.ext resolvingAbilityControllerTag).find? (fun row => row.take 2 == [(entry.1 : Int), (entry.2 : Int)])) >>=
    fun row => row[2]?.map Int.toNat

def resolvingActivationXTag : Nat := 165

def recordedActivationX (s : WG) (entry : Nat × Nat) : Option Nat := do
  let record ← recOf s entry
  s.eActivationX.lookup record.1

def resolvingActivationX (g : Game) (entry : Nat × Nat) : Option Nat := do
  let row ← (g.ext resolvingActivationXTag).find? (fun row => row.take 2 == [(entry.1 : Int), (entry.2 : Int)])
  row[2]?.map Int.toNat

/-- W3d: the entry now resolving and its targets still legal, recorded for its effect (Game.cur) -/
def curSet (x : Nat × Nat) (ts : List Tgt) (legal : Game → Tgt → Bool) (s : WG) : WG :=
  { s with g := { s.g with
      cur := some (x, ts.filter (legalG legal s.g x.1))
      ext := fun tag => if tag = resolvingAbilityControllerTag then
        ((recordedAbilityController s x).map (fun ctrl => [(x.1 : Int), (x.2 : Int), (ctrl : Int)])).toList
        else if tag = resolvingActivationXTag then
          ((recordedActivationX s x).map (fun value => [(x.1 : Int), (x.2 : Int), (value : Int)])).toList
        else s.g.ext tag } }

def resolutionEventTag : Nat := 160

def resolutionEvent (entry : Nat × Nat) : Event :=
  .ext resolutionEventTag [(entry.1 : Int), (entry.2 : Int)]

def crewResolutionEventTag : Nat := 166

def crewResolutionEvent (entry : Nat × Nat) (uid : Nat) (members : List Nat) : Event :=
  .ext crewResolutionEventTag
    ((entry.1 : Int) :: (entry.2 : Int) :: (uid : Int) :: members.map Int.ofNat)

def recordedCrew (s : WG) (entry : Nat × Nat) : Option (Nat × List Nat) := do
  let record ← recOf s entry
  let members ← s.eCrewMembers.lookup record.1
  pure (record.1, members)

def recordedCrewMembers (s : WG) (entry : Nat × Nat) : Option (List Nat) :=
  (recordedCrew s entry).map (·.2)

/-- 707.10: a copied instruction sees the objects tapped for the
original ability's cost without treating the copy as a new payment. -/
def crewCostReferences (s : WG) (uid : Nat) : Option (List Nat) :=
  (s.eCopiedCrewReferences.lookup uid).or (s.eCrewMembers.lookup uid)

def recordedCrewReferences (s : WG) (entry : Nat × Nat) : Option (List Nat) := do
  let record ← recOf s entry
  crewCostReferences s record.1

/-- The event identifies the resolving crew ability and the creatures
tapped to pay that entry's cost, even with another crew entry on the stack. -/
def crewResolutionEvents (entry : Nat × Nat) (s : WG) : List Event :=
  (recordedCrew s entry).toList.map (fun (uid, members) => crewResolutionEvent entry uid members)

/-- Resolution is recorded after the effect and any Aura attachment.
A later trigger check can therefore observe the completed action. -/
def logResolution (entry : Nat × Nat) (s : WG) : WG :=
  { s with g := { s.g with evs := (s.g.evs ++ crewResolutionEvents entry s) ++ [resolutionEvent entry] } }

def effT0 (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) : (Nat × Nat) → WG → WG := fun x s =>
  -- 702.21a: a ward trigger counters the spell/ability it names unless its cost was paid
  -- 701.6a: countering a spell moves its card to the graveyard; countering an ability removes its entry
  if isWard x then (if wardCostOf x == wardN - 1 then s else
    if isSpell (wardTgt x) then counterWG s (wardTgt x).1 else eraseU s (wardTgt x).1) else
  -- 608.2b: instructions on targets that are now illegal are dropped (TargetMask);
  -- 603.7c: and those on objects a delayed trigger refers to that left the expected zone
  if (tgt x).isEmpty || (tgt x).any (legalG legal s.g x.1) then logResolution x (auraRes (tgt x) (legalG legal s.g x.1) x
      (effF (maskTbl (refTbl s.g tbl) tgt (legalG legal s.g x.1)) dest x (if isSpell x then s else curSet x (tgt x) legal s))) else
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
      logResolution x (auraRes (tgtE s tgt x) (legalG legal s.g x.1) x (effF (maskTbl (refTbl s.g tbl) (tgtE s tgt) (legalG legal s.g x.1)) dest x (if isSpell x then s else curSet x (tgtE s tgt x) legal s))) := by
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
  · exact auraRes_T2 _ _ x _ (effF_T2 _ _ x _ (by split; exact h; exact ⟨h.1, h.2⟩))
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
      · exact (v6_iff _).2 (counter_v6x none _ _ hp)
      · apply (v6_iff _).2
        intro o ho hz hne
        rw [eraseU_objs] at ho
        exact eraseU_keeps _ _ _ (by simp [isSpell]) (hp o ho hz hne)
  split
  · exact auraRes_v6 _ _ x _ (by split; exact effF_v6 _ _ s x rest hst h; exact effF_v6 _ _ (curSet x (tgt x) legal s) x rest hst h)
  · split
    · rename_i hs; rw [if_pos hs] at hp; exact leave_self_v6 _ _ _ (by decide) hp
    · rename_i hs; rw [if_neg hs] at hp; exact (v6_iff _).2 hp

theorem effT_v6 (tbl dest tgt legal) (s : WG) (x : Nat × Nat) (rest : List (Nat × Nat)) (hst : s.stack = x :: rest)
    (h : Valid₆ s) : Valid₆ (effT tbl dest tgt legal x { s with stack := rest }) :=
  effT0_v6 tbl dest _ legal s x rest hst h

def lifeAt (g : Game) (pl : Nat) : Int := lifeV g pl   -- 119.4/810.9a-b (R106): the team total in a shared-team game

/-! ## 702.21a "ward—[cost]": a general cost (Rules.wcost: mana, life, discard, sacrifice, any
list of them), paid all-or-nothing (118.3, 601.2h) by the controller of the spell/ability the
trigger names. Every action is an ordinary effect (EffI), so every effect theorem covers it -/

/-- Apply entry modifications only if the redirected payment produced the entrant. -/
def wardDiscardEnter (pl id : Nat) (mods : EntM) : EffI :=
  .bind (discardEffect pl id .battlefield) fun entrant =>
    .look (fun g => if (findBf g entrant).isSome then 1 else 0) fun entered =>
      if entered = 1 then ReplGame.entE mods entrant else .prims 0 []

theorem wardDiscardEnter_run (pl id : Nat) (mods : EntM) (g : Game) :
    (wardDiscardEnter pl id mods).run g =
      let moved := (discardEffect pl id .battlefield).run g
      if (findBf moved g.fresh).isSome then (ReplGame.entE mods g.fresh).run moved else moved := by
  change ((if (if (findBf ((discardEffect pl id .battlefield).run g) g.fresh).isSome then 1 else 0) =
      (1 : Nat) then ReplGame.entE mods g.fresh else .prims 0 []).run
      ((discardEffect pl id .battlefield).run g)) = _
  cases present : (findBf ((discardEffect pl id .battlefield).run g) g.fresh).isSome <;>
    simp [present, EffI.run, runPrims]

def wardDiscardReveal (id : Nat) (destination : Zone) (body : EffI) : EffI :=
  .look (·.evs.length) fun start =>
    .seq body (.book (ReplGame.revealDiscardResult start id (some destination))
      (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

def wardDiscardPayment (g : Game) (id : Nat) (body : EffI) : EffI :=
  match ReplGame.hiddenDiscardReveal g id with
  | none => body
  | some destination => wardDiscardReveal id destination body

/-- Effects committed with costs and cast-side designations. Replacement
write-back changes only the replacement store. The material effects retain
the payer and chosen object. -/
inductive PayE (pl : Nat) : EffI → Prop
  | mana : PayE pl (.prims 0 [])
  | life (d : Int) : PayE pl (.prims 0 [.life pl d])
  | discard (i : Nat) (z : Zone) :
      PayE pl (discardEffect pl i z)
  | discardEnter (i : Nat) (mods : EntM) : PayE pl (wardDiscardEnter pl i mods)
  | discardReveal (i : Nat) (dest : Zone) {body : EffI} :
      PayE pl body → PayE pl (wardDiscardReveal i dest body)
  | sacrifice (i : Nat) (rz : Zone → Zone) : PayE pl (.sacrifice i rz)
  | returnPermanent (i : Nat) (z : Zone) : PayE pl (.leave i z)
  | writeBack (tr : List (Nat × Nat × Nat)) :
      PayE pl (.book (ReplGame.wbG tr) (ReplGame.wbG_book tr))
  | unprepare (source : Nat) : PayE pl (.desig source CR.Gm.preparedDesignation false)
  | recordMadness (before : Game) (i : Nat) :
      PayE pl (ReplGame.recordDiscardMadnessEffect before i)
  | seq {a b : EffI} : PayE pl a → PayE pl b → PayE pl (.seq a b)

/-- A prohibition voids the proposed payment. An ordinary replacement pays
the cost and runs the modified event, with replacement bookkeeping first. -/
def resolveWardPart (g : Game) (e : REv) (orig : EffI) (decode : REv → EffI) : Option EffI :=
  let tr := ReplGame.traceG g e
  let wb := EffI.book (ReplGame.wbG tr) (ReplGame.wbG_book tr)
  match ReplGame.costEvent g e with
  | .prohibited => none
  | .replaced => some wb
  | .happens out =>
    let body := if ReplGame.enc out = ReplGame.enc e then orig else decode out
    some (if tr.isEmpty then body else .seq wb body)

theorem resolveWardPart_payE (pl : Nat) (g : Game) (e : REv) (orig : EffI) (decode : REv → EffI)
    (ho : PayE pl orig) (hd : ∀ out, PayE pl (decode out)) (p : EffI)
    (h : resolveWardPart g e orig decode = some p) : PayE pl p := by
  simp only [resolveWardPart] at h
  split at h
  · cases h
  · cases h
    exact .writeBack _
  · rename_i out _
    have hb : PayE pl (if ReplGame.enc out = ReplGame.enc e then orig else decode out) := by
      split
      · exact ho
      · exact hd out
    split at h
    · cases h; exact hb
    · cases h; exact .seq (.writeBack _) hb

theorem resolveWardPart_original (g : Game) (e : REv) (orig : EffI) (decode : REv → EffI)
    (ht : ReplGame.traceG g e = []) :
    resolveWardPart g e orig decode = some orig := by
  have h : ReplGame.replG g e = some e := by
    cases found : ReplGame.attractionRule g e with
    | some intrinsic => exact ReplGame.attractionEmpty_trace g e intrinsic found ht
    | none =>
      have htags : ReplGame.traceTags (ReplGame.pickG g) (ReplGame.rows g).length (ReplGame.rows g) e = [] := by
        unfold ReplGame.traceTags
        rw [← ReplGame.traceG_ordinary _ _ found, ht]
        rfl
      rw [ReplGame.replG_ordinary _ _ found]
      exact congrArg Prod.fst (ReplGame.empty_trace_unchanged _ _ _ _ htags)
  simp [resolveWardPart, ReplGame.costEvent, h, ht]

/-- A return cost uses the resolved zone for that move. -/
def returnPart (i : Nat) : REv → EffI
  | .move target .battlefield to _ => if target = i then .leave i to else .leave i .hand
  | _ => .leave i .hand

theorem returnPart_payE (pl i : Nat) (out : REv) : PayE pl (returnPart i out) := by
  unfold returnPart
  split
  · split <;> exact .returnPermanent _ _
  · exact .returnPermanent _ _

/-- Use a resolved life modification for the payer. -/
def lifePart (pl : Nat) (d : Int) : REv → EffI
  | .prim _ (.life who d') => .prims 0 [.life pl (if who = pl then d' else d)]
  | _ => .prims 0 [.life pl d]

/-- Use a resolved destination for the chosen card. -/
def discardPart (pl i : Nat) : REv → EffI
  | .move target .hand .battlefield mods =>
    if target = i then wardDiscardEnter pl i mods else discardEffect pl i
  | .move target .hand to _ =>
    if target = i then discardEffect pl i to else discardEffect pl i
  | _ => discardEffect pl i

theorem discardPart_payE (pl i : Nat) (result : REv) : PayE pl (discardPart pl i result) := by
  unfold discardPart
  split
  · split
    · exact .discardEnter _ _
    · exact .discard _ _
  · split <;> exact .discard _ _
  · exact .discard _ _

/-- A discard paid during ward resolution uses the ordinary replacement
loop and records madness only for the card that actually arrives in exile. -/
def resolveWardDiscard (g : Game) (pl i : Nat) : Option EffI :=
  if (ReplGame.discardMadness g i).isNone then
    resolveWardPart g (.move i .hand .graveyard {}) (discardEffect pl i) (discardPart pl i)
  else
    let trace := ReplGame.discardTrace g i
    let bookkeeping := EffI.book (ReplGame.wbG trace) (ReplGame.wbG_book trace)
    match ReplGame.discardCostEvent g i with
    | .prohibited => none
    | .replaced => some bookkeeping
    | .happens out => some (.seq bookkeeping
        (.seq (discardPart pl i out) (ReplGame.recordDiscardMadnessEffect g i)))

theorem resolveWardDiscard_payE (g : Game) (pl i : Nat) (e : EffI)
    (h : resolveWardDiscard g pl i = some e) : PayE pl e := by
  unfold resolveWardDiscard at h
  split at h
  · exact resolveWardPart_payE _ _ _ _ _ (.discard _ _) (discardPart_payE _ _) _ h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      exact .writeBack _
    · cases h
      exact .seq (.writeBack _) (.seq (discardPart_payE _ _ _) (.recordMadness _ _))

/-- Use a resolved destination for the chosen permanent. -/
def sacrificePart (i : Nat) (out : REv) : EffI :=
  .sacrifice i (fun start => match out with
    | .move j .battlefield to _ => if j = i then to else start
    | _ => start)

/-- the hand card / controlled permanent with quality q the payer picked (118.3: it must exist) -/
def inHand (g : Game) (pl i : Nat) : Bool := g.objs.any fun o => o.p.id == i && isZ .hand pl o
def sacOK (g : Game) (pl q i : Nat) : Bool := g.objs.any fun o => o.p.id == i && onBf o && o.p.ctrl == pl && Qual.hits g q o.p

/-- Resolve a selected discard without mutating the game. Callers commit the
effect only after all parts of their payment have succeeded. -/
@[simp] def discardPayment (g : Game) (pl id : Nat) : Option EffI :=
  if inHand g pl id then
    (resolveWardDiscard g pl id).map (wardDiscardPayment g id)
  else none

theorem discardPayment_payE (g : Game) (pl id : Nat) (effect : EffI)
    (paid : discardPayment g pl id = some effect) : PayE pl effect := by
  unfold discardPayment at paid
  split at paid
  · cases resolved : resolveWardDiscard g pl id with
    | none => simp [resolved] at paid
    | some body =>
      simp only [resolved, Option.map_some, Option.some.injEq] at paid
      subst effect
      have valid := resolveWardDiscard_payE g pl id body resolved
      unfold wardDiscardPayment
      split
      · exact valid
      · exact .discardReveal _ _ valid
  · cases paid

/-- Resolve a cost that asks for a card with a specified characteristic.
Use the same payment effect as an unrestricted discard once the card and
visibility requirements have been checked. -/
def qualifiedDiscardPayment (g : Game) (pl id : Nat) (quality : GO → Bool) : Option EffI :=
  if qualifiedDiscardOK g pl id quality then discardPayment g pl id else none

theorem qualifiedDiscardPayment_payE (g : Game) (pl id : Nat) (quality : GO → Bool)
    (effect : EffI) (paid : qualifiedDiscardPayment g pl id quality = some effect) :
    PayE pl effect := by
  unfold qualifiedDiscardPayment at paid
  split at paid
  · exact discardPayment_payE g pl id effect paid
  · cases paid

theorem qualifiedDiscardPayment_rejects (g : Game) (pl id : Nat) (quality : GO → Bool)
    (failed : qualifiedDiscardOK g pl id quality = false) :
    qualifiedDiscardPayment g pl id quality = none := by
  simp [qualifiedDiscardPayment, failed]

#guard
  let card : SB.Perm :=
    { id := 1, ctrl := 0, name := 42, tough := 0, damage := 0, dt := false, legend := false }
  let g : Game := { objs := [{ zone := .hand, p := card }], pls := [], fresh := 2 }
  let redirect (action : Nat) : Game :=
    { g with ext := fun tag =>
        if tag = ReplGame.rTag then [[-1, 0, 6, 1, 1, 3, Int.ofNat action, 0, 0, -1, 1]]
        else [] }
  let quality := fun (o : GO) => o.p.name == 42
  let hidden := redirect 2
  let revealed := redirect ReplGame.revealRedirectAct
  (discardPayment hidden 0 1).isSome &&
    (qualifiedDiscardPayment hidden 0 1 quality).isNone &&
    (qualifiedDiscardPayment revealed 0 1 quality).any (fun payment =>
      let paid := payment.run revealed
      (objById paid 2).any (fun o => o.zone == .library) && paid.rvl.contains (2, none))

/-- one part: the effect it runs, the pool after, the picks left; none = can't be paid now (118.3) -/
def wpstep (pl : Nat) (g : Game) (m : Mana) (ids : List Nat) : WPart → Option (EffI × Mana × List Nat)
  | .mana k => (pay m k.allMana).map fun m' => (.prims 0 [], m', ids)
  | .life n =>
    if n = 0 then some (.prims 0 [.life pl (-(n : Int))], m, ids) else
    if (n : Int) ≤ lifeAt g pl then
      (resolveWardPart g (.prim 0 (.life pl (-(n : Int)))) (.prims 0 [.life pl (-(n : Int))]) (lifePart pl (-(n : Int)))).map
        (fun e => (e, m, ids))
    else none
  | .discard => match ids with
    | i :: r =>
      (discardPayment g pl i).map (fun e => (e, m, r))
    | [] => none
  | .sac q => match ids with
    | i :: r =>
      if sacOK g pl q i then
        let z := ((findBf g i).map (fun o => finAfter o .graveyard)).getD .graveyard
        (resolveWardPart g (.move i .battlefield z {}) (.sacrifice i) (sacrificePart i)).map (fun e => (e, m, r))
      else none
    | [] => none
  | .manaX _ => none   -- never reached: wpay evaluates (WPart.at) first
  | .lifeX _ => none
  | .manaChoice _ _ _ => none   -- never reached after evaluation
  | .unpayable => none

/-- pay the parts in order, each checked against the state the earlier parts left; any failure =
nothing paid at all. Result: the game after the actions and the pool after the mana -/
def wpay (pl src : Nat) : List WPart → Game → Mana → List Nat → Option (Game × Mana)
  | [], g, m, _ => some (g, m)
  | p :: ps, g, m, ids => match wpstep pl g m ids (p.at g src pl) with   -- 702.1b: X read now
    | some (e, m', r) => wpay pl src ps (e.run g) m' r
    | none => none

/-- 107.4h (R30, GAPS 314): the {S} symbols among a ward cost's mana parts (each needs snow mana) -/
def wSnow : List WPart → Nat
  | [] => 0
  | .mana k :: ps => k.snowS + wSnow ps
  | _ :: ps => wSnow ps

/-- a chain of payment effects from g to g' -/
inductive PayChain (pl : Nat) : Game → Game → Prop
  | refl (g : Game) : PayChain pl g g
  | step (e : EffI) (g g' : Game) (he : PayE pl e) (h : PayChain pl (e.run g) g') : PayChain pl g g'

theorem wpstep_payE (pl : Nat) (g : Game) (m : Mana) (ids : List Nat) (p : WPart) (e : EffI) (m' : Mana) (r : List Nat)
    (h : wpstep pl g m ids p = some (e, m', r)) : PayE pl e := by
  have fromResolved (ev : REv) (orig : EffI) (decode : REv → EffI) (ho : PayE pl orig)
      (hp : ∀ out, PayE pl (decode out)) (rs : List Nat)
      (hm : (resolveWardPart g ev orig decode).map (fun x => (x, m, rs)) = some (e, m', r)) : PayE pl e := by
    cases hh : resolveWardPart g ev orig decode with
    | none => simp [hh] at hm
    | some eff =>
      simp only [hh, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      exact hm.1 ▸ resolveWardPart_payE pl g ev orig decode ho hp eff hh
  cases p with
  | mana k =>
    unfold wpstep at h
    cases hp : pay m k.allMana <;> simp [hp] at h
    exact h.1 ▸ .mana
  | life n =>
    simp only [wpstep] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ .life _
    · split at h
      · apply fromResolved _ _ _ (.life _) _ _ h
        intro out
        unfold lifePart
        split <;> exact .life _
      · cases h
  | discard =>
    cases ids with
    | nil => cases h
    | cons i t =>
      change (discardPayment g pl i).map (fun e => (e, m, t)) = some (e, m', r) at h
      cases resolved : discardPayment g pl i with
      | none => simp only [resolved, Option.map_none, reduceCtorEq] at h
      | some body =>
        simp only [resolved, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ discardPayment_payE g pl i body resolved
  | sac q =>
    cases ids with
    | nil => cases h
    | cons i t =>
      simp only [wpstep] at h
      split at h
      · exact fromResolved _ _ _ (.sacrifice _ _) (fun _ => .sacrifice _ _) _ h
      · cases h
  | manaX _ => cases h
  | lifeX _ => cases h
  | manaChoice _ _ _ => cases h
  | unpayable => cases h

/-- 614.17b: a prohibited discard offered as a ward cost makes payment fail. -/
theorem wpay_prohibited_discard (pl src i : Nat) (ps : List WPart) (g : Game) (m : Mana)
    (ids : List Nat) (ordinary : ReplGame.discardMadness g i = none)
    (h : ReplGame.costProhibited g (.move i .hand .graveyard {}) = true) :
    wpay pl src (.discard :: ps) g m (i :: ids) = none := by
  unfold ReplGame.costProhibited at h
  cases he : ReplGame.costEvent g (.move i .hand .graveyard {}) <;>
    simp [he] at h
  simp [wpay, WPart.at, wpstep, resolveWardDiscard, ordinary, resolveWardPart, he]

/-- 118.11: if an ordinary replacement cancels the chosen discard, that
part is paid and the next part sees the updated replacement store. -/
theorem wpay_replaced_discard (pl src i : Nat) (ps : List WPart) (g : Game) (m : Mana)
    (ids : List Nat) (hi : inHand g pl i = true) (ordinary : ReplGame.discardMadness g i = none)
    (hr : ReplGame.costEvent g (.move i .hand .graveyard {}) = .replaced) :
    wpay pl src (.discard :: ps) g m (i :: ids) =
      wpay pl src ps (ReplGame.wbG (ReplGame.traceG g (.move i .hand .graveyard {})) g) m ids := by
  have cancelled : ReplGame.replG g (.move i .hand .graveyard {}) = none := by
    unfold ReplGame.costEvent at hr
    split at hr
    · contradiction
    · assumption
  simp [wpay, WPart.at, wpstep, hi, resolveWardDiscard, ordinary, resolveWardPart, hr, EffI.run,
    wardDiscardPayment, ReplGame.hiddenDiscardReveal, ReplGame.discardRevealDestination, cancelled]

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
def tokGone (g : Game) : Game := { g with objs := g.objs.filter fun o => !o.token || onBf o || o.zone == .phased }   -- 702.26d (R32): a phased-out token still exists

/-- 702.21b: determine each X from the state at the start of resolution,
before any part of the payment changes that state. -/
def wardParts (R : Rules) (g : Game) (x : Nat × Nat) (payer : Nat) : List WPart :=
  (R.wcost (wardCostOf x)).map (WPart.at g x.1 payer)

/-- 702.21a payment: when the round of passes completes with an unpaid ward trigger x on top,
the controller of the spell/ability it names may (R.wpay) pay its cost R.wcost k with the
objects they pick (R.wpick); paid = the trigger becomes paid (resolves doing nothing); any part
unpayable = nothing happens, so the trigger stays unpaid and counters -/
def wardPay (R : Rules) (c : CS) : CS :=
  match c.ps.s.stack with
  | x :: rest =>
    if !(passesAfterInput R.table.n c.ps < passLimit R.table.n c.ps.s.g) && isWard x && wardCostOf x != wardN - 1 &&
        R.wpay x && (wardPayer c.ps.s x).any (liveP c.ps.s.g) then
      let pl := (wardPayer c.ps.s x).getD 0
      let parts := wardParts R c.ps.s.g x pl
      match wpay pl x.1 parts c.ps.s.g (c.pools.getD pl {}) (R.wpick x) with
      | some r =>
        if wSnow parts ≤ snowIn c pl then   -- 107.4h (R30): {S} parts need snow mana in the pool
        { c with pools := c.pools.set pl r.2, snow := snowAfter c pl (wSnow parts),
                 ps := { c.ps with s := { c.ps.s with g := tokGone r.1, stack := (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest } } }
        else c
      | none => c
    else c
  | [] => c

def TMove.applyT (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) : TMove → CS → CS
  | .base .pass, c =>
    let paid := wardPay R c
    ManaCast.syncManaEffects paid
      (gpassPrepared R.table R.abil (effT (fun x => (R.eff x, ctr x, cpy x)) dest tgt legal) paid.ps)
  | m, c => m.apply R c

/-- 106.3: mana requested by a resolving spell or nonmana ability goes
into the requested pool after resolution. The pre-resolution log is ignored. -/
theorem resolve_mana_gain (R : Rules) (ctr cpy dest tgt legal) (c : CS) (seat : Nat) (mana : Mana)
    (h : (gpassPrepared R.table R.abil (effT (fun x => (R.eff x, ctr x, cpy x)) dest tgt legal)
      (wardPay R c).ps).s.g.evs = (wardPay R c).ps.s.g.evs ++ [ManaCast.manaGainEvent seat mana]) :
    ((TMove.base .pass).applyT R ctr cpy dest tgt legal c).pools =
      (wardPay R c).pools.set seat (((wardPay R c).pools.getD seat {}).add mana) :=
  ManaCast.syncManaEffects_gain _ _ seat mana h

/-- 106.13: a resolving mana transfer moves the existing pool and its
snow-mana count together. -/
theorem resolve_mana_drain (R : Rules) (ctr cpy dest tgt legal) (c : CS) (source destination : Nat)
    (h : (gpassPrepared R.table R.abil (effT (fun x => (R.eff x, ctr x, cpy x)) dest tgt legal)
      (wardPay R c).ps).s.g.evs = (wardPay R c).ps.s.g.evs ++ [ManaCast.manaDrainEvent source destination]) :
    let applied := (TMove.base .pass).applyT R ctr cpy dest tgt legal c
    let drained := ManaCast.drainTo (wardPay R c) source destination
    applied.pools = drained.pools ∧ applied.snow = drained.snow :=
  ManaCast.syncManaEffects_drain _ _ source destination h

/-- wardPay leaves the game alone, or swaps a (non-spell) ward entry on top for its paid twin
after a chain of payment effects (and 704.5d for paid-away tokens) -/
theorem wardPay_cases (R : Rules) (c : CS) : wardPay R c = c ∨
    ∃ (x : Nat × Nat) (rest : List (Nat × Nat)) (P : List Mana) (S : Nat → Nat) (pl : Nat) (g' : Game), c.ps.s.stack = x :: rest ∧ isWard x = true ∧
      PayChain pl c.ps.s.g g' ∧
      wardPay R c = { c with pools := P, snow := S, ps := { c.ps with s := { c.ps.s with g := tokGone g', stack := (x.1, wardRaw (wardSid x) (wardN - 1)) :: rest } } } := by
  unfold wardPay; split
  · rename_i x rest hst
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      dsimp only
      split
      · rename_i r hp
        split
        · exact Or.inr ⟨x, rest, _, _, _, r.1, hst, hc.1.1.1.2, wpay_chain _ _ _ _ _ _ r.1 r.2 hp, rfl⟩
        · exact Or.inl rfl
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

/-- Committing a successful payment keeps both directions of stack
consistency when the payment leaves the stack entries in place. -/
theorem payChain_setGame_ok {pl : Nat} {c : CS} {g' : Game}
    (paid : PayChain pl c.ps.s.g g') (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (tokGone g') c) ∧ Valid₆ (setGame (tokGone g') c).ps.s := by
  obtain ⟨valid, keeps, zones⟩ := payChain_ok paid h.1 h.2.1.2.1
  refine ⟨⟨tokGone_valid g' valid, ⟨?_, tokGone_v5 g' zones, h.2.1.2.2⟩, tokGone_tokens g'⟩, ?_⟩
  · intro entry onStack spell
    obtain ⟨o, present, id, zone⟩ := h.2.1.1 entry onStack spell
    obtain ⟨o', present', id', zone'⟩ := keeps_trans _ _ _ keeps (tokGone_keeps g' zones) o present zone
    exact ⟨o', present', id'.trans id, zone'⟩
  · intro o present zone
    obtain ⟨old, oldPresent, id, oldZone⟩ :=
      keeps_trans _ _ _ (tokGone_back g') (payChain_back paid) o present zone
    have listed := h6 old oldPresent oldZone
    rwa [id] at listed

theorem wardPay_inv (R : Rules) (c : CS) (h : Inv c) : Inv (wardPay R c) := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', hst, hw, hc, e⟩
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
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', hst, hw, hc, e⟩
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
    Valid₆ (gpassPrepared t abil (effT tbl dest tgt legal) c.ps).s := by
  unfold gpassPrepared; split
  · exact h
  · split
    · exact h
    · show Valid₆ (resolveTopPrepared abil (effT tbl dest tgt legal) t.n c.ps.active c.ps.s)
      unfold resolveTopPrepared; split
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
  reps : Game → SB.Perm → List (Rep Prim) := fun _ _ => []   -- R26 (GAPS 327, 609.7b/614.2): the replacement/prevention effects applying to damage from this source, read as the damage is dealt (source = its last known information)
  drawR : Game → Nat → Option EffI := fun _ _ => none   -- 614.11: "instead of drawing, ..."
  drawRank : Game → Nat → Nat → Nat := fun _ _ seat => seat   -- 805.6a: the active team's seat order for draws
  -- R34 (GAPS 341): reason for new fields: the day/night designation lives in the full loop (FC.dn) and the
  -- daybound/nightbound abilities are card data; the untap step's entry (GameValidAllP1.entW0) reads both here
  dnNow : Option CR.DayNightPrev.DN := none   -- 726/502.2: day, night or neither as this step begins (set by the loop, GameValidAllP4.skipX)
  dnFlipL : Option CR.DayNightPrev.DN → Game → List Nat := fun _ _ => []   -- 702.145c/f: the permanents transformed as it becomes (or is) that day/night (card data; CR/DayNightLoop)
  dnBecome : Game → Option CR.DayNightPrev.DN → Option CR.DayNightPrev.DN := fun _ d => d   -- 702.145d/g: the day/night after the "any time" check on this board (card data: KwDaybound.becomes; CR/DayNightLoop)
  skThen : Game → Nat → Option EffI := fun _ _ => none   -- R10 (614.10b card data): the action a skip-then-act effect of source s has its player take ("skip ..., then ..."), run by the loop as the first thing of the next step taken (ReplGame.thenG)
  dnFace : Game → Nat → Option FaceC := fun _ _ => none   -- R37 (GAPS 347): 712.8d/e card data: the face now up of permanent i after a day/night transform (on the board after the flip), none = no face data; applied with a new timestamp (613.7g, GameValidAllP1.dnTf)

end CR.GameValidStack
