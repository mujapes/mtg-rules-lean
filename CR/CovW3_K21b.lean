import CR.CovW3_K21
/-!
# W3 K21 (second leaf): fabricate, exploit, annihilator, fading's entry, Cases' "to solve"

Rows of the machine's keyword table (Game.kwT) with their effects, as in CovW3_K21. Choices made
while the effect resolves are the game's choice inputs (Game.picks, 608.2d), keyed by the trigger's
stack key.
-/
namespace CR.CovW3_K21b
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21

def fExploit : Nat := 231
def fCaseSolve : Nat := 244

/-! ## 702.123 fabricate N -/

def fabricateT : KT := { flag := fFabricate, pat := fun _ o _ e => etbP o e }

/-- the 1/1 colorless Servo artifact creature token -/
def servoP (c : Nat) : SB.Perm := { id := 0, ctrl := c, tough := 1, damage := 0, dt := false, legend := false, name := 0, power := 1, creatureOrBattle := true, ctype := 2 ^ SB.CT.artifact }

/-- 702.123a: the controller chooses (choice key = the trigger's key): option 0 = N +1/+1 counters on
it, option 1 = N Servo tokens -/
def fabricateE (k : Nat × Nat) : EffI :=
  .choose (ktC k) k.2 false 0 2 (fun _ _ => true) (fun i => if i = 0 then .prims k.1 [.plus k.1 (ktP k)] else seqN (ktP k) (.under (.token (servoP (ktC k))) (ktC k)))

/-- THEOREM (702.123a): fabricate triggers exactly when its permanent enters -/
theorem fabricate_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    fabricateT.pat v o p e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := etbP_iff o e x

/-- THEOREM (702.123a): the effect puts N +1/+1 counters on it if its controller so chooses, and
otherwise creates exactly N Servos (controller still in the game) -/
theorem fabricate_eff (k : Nat × Nat) (g : Game) :
    (fabricateE k).run g = (if pickC g (ktC k) k.2 false 0 2 (fun _ _ => true) = 0 then runPrims k.1 g [.plus k.1 (ktP k)]
      else (seqN (ktP k) (.under (.token (servoP (ktC k))) (ktC k))).run g) := by
  simp only [fabricateE, EffI.run]; split <;> rfl

theorem fabricate_tokens (k : Nat × Nat) (g : Game) (hl : liveP g (ktC k) = true) :
    ((seqN (ktP k) (.under (.token (servoP (ktC k))) (ktC k))).run g).objs.length = g.objs.length + ktP k := by
  generalize ktP k = n
  induction n generalizing g with
  | zero => simp [seqN, EffI.run, runPrims]
  | succ n ih =>
    have h := under_token_len (servoP (ktC k)) (ktC k) g hl
    have e : (seqN (n+1) (.under (.token (servoP (ktC k))) (ktC k))).run g =
        (seqN n (.under (.token (servoP (ktC k))) (ktC k))).run ((EffI.under (.token (servoP (ktC k))) (ktC k)).run g) := rfl
    rw [e, ih _ h.2, h.1]; omega

/-! ## 702.110 exploit -/

def exploitT : KT := { flag := fExploit, pat := fun _ o _ e => etbP o e }

/-- i is a creature c controls on the battlefield -/
def creOf (g : Game) (i c : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == .battlefield && o.p.ctrl == c && o.p.isCreature

/-- 702.110a/b: the choice (Game.picks, key = the trigger's key): 0 = sacrifice nothing; i + 1 =
sacrifice creature i, if it is a creature the ability's controller controls; then the source
"exploits a creature" (Event.ext 62 [3, source, creature]) -/
def exploitE (k : Nat × Nat) : EffI :=
  .look (fun g => g.picks (ktC k, k.2)) (fun i => if i = 0 then .prims 0 [] else
    ifE (fun g => creOf g (i - 1) (ktC k)) (.seq (.sacrifice (i - 1)) (logE (.ext evTag [3, (k.1 : Int), ((i - 1 : Nat) : Int)]))))

theorem exploit_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    exploitT.pat v o p e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := etbP_iff o e x

/-- THEOREM (702.110a, 702.110b): choosing nothing does nothing; choosing a creature its controller
controls sacrifices it (701.21a) and logs that the source exploited it; any other choice does nothing -/
theorem exploit_eff (k : Nat × Nat) (g : Game) :
    (exploitE k).run g = (if g.picks (ktC k, k.2) = 0 then g
      else if creOf g (g.picks (ktC k, k.2) - 1) (ktC k) then
        { sacZ g (g.picks (ktC k, k.2) - 1) id with evs := (sacZ g (g.picks (ktC k, k.2) - 1) id).evs ++ [.ext evTag [3, (k.1 : Int), ((g.picks (ktC k, k.2) - 1 : Nat) : Int)]] }
      else g) := by
  simp only [exploitE, EffI.run]
  split
  · simp [EffI.run, runPrims]
  · rw [ifE_run]; split <;> rfl

/-! ## 702.86 annihilator N -/

/-- The defending seat is chosen by the attack target. When attacking a
battle, the declaration receipt records the protector instead of the controller. -/
def defP (v : GV) (attacker : Nat) : ATgt → Option Nat
  | .pl d => some d
  | .pw i => (v.objs.find? (fun o => onBf o && o.p.id == i)).map (·.p.ctrl)
  | .battle battle =>
    (sinceCombat v.evs).reverse.findSome? fun
      | .ext tag [a, b, d] =>
        if tag == GameValidStack.battleDefenderEventTag && a == (attacker : Int) &&
            b == (battle : Int) then some d.toNat else none
      | _ => none

def annihilatorT : KT := { flag := fAnnihilator, pat := fun v o _ e => match e with
  | .creatureAttacksTarget a _ t => if a == o.p.id then defP v a t else none
  | _ => none }

/-- Select distinct permanents from the original controlled set. Each
unavailable choice defaults to another member of that set. -/
def sacPicks (g : Game) (d key : Nat) : Nat → List Nat → List Nat
  | 0, _ | _, [] => []
  | n + 1, head :: tail =>
    let remaining := head :: tail
    let choice := g.picks (d, key + n)
    let selected := if remaining.contains choice then choice else head
    selected :: sacPicks g d key n (remaining.erase selected)

def sacN (d key n : Nat) : EffI :=
  ReplGame.lookL (fun g => sacPicks g d key n
    ((g.objs.filter (fun o => onBf o && ctlLive g o == d)).map (·.p.id))) fun choices =>
      choices.foldr (fun id next => .seq (.sacrifice id) next) (.prims 0 [])

def annihilatorE (k : Nat × Nat) : EffI := sacN (ktX k) k.2 (ktP k)

/-- THEOREM (702.86a, 506.2, 508.3a): annihilator triggers exactly when its creature is declared
attacking, referring to the defending player -/
theorem annihilator_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    annihilatorT.pat v o p e = some x ↔ ∃ ap t, e = .creatureAttacksTarget o.p.id ap t ∧ defP v o.p.id t = some x := by
  simp only [annihilatorT]; split
  · rename_i a ap t; constructor
    · intro h; split at h
      · rename_i hc; simp at hc; subst hc; exact ⟨ap, t, rfl, h⟩
      · cases h
    · rintro ⟨q, u, hh, hd⟩; simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; simp [hd]
  · constructor
    · intro h; cases h
    · rintro ⟨q, u, rfl, _⟩; rename_i hh; exact absurd rfl (hh o.p.id q u)

/-- THEOREM (702.86a, 701.21a): the effect is N sacrifices by the defending player, one after another,
each of a permanent that player controls when it is chosen -/
theorem annihilator_none_controlled (k : Nat × Nat) (g : Game) (n : Nat)
    (noPermanents : (g.objs.filter (fun o => onBf o && ctlLive g o == ktX k)) = []) :
    (sacN (ktX k) k.2 n).run g = g := by
  unfold sacN
  rw [ReplGame.lookL_run]
  cases n <;> simp [noPermanents, sacPicks, EffI.run, runPrims]


/-! ## 702.32a fading: "enters with N fade counters" (the entry hook keeps Perm.ctrs, Game.entS) -/

/-- card data for the entry hook: each fading instance N adds N fade counters -/
def fadingEnt (p : SB.Perm) : SB.Perm :=
  { p with ctrs := p.ctrs ++ (p.kwp.filter (fun v => v.1 == fFading)).flatMap (fun v => List.replicate v.2 CKfade) }

/-- THEOREM (702.32a, 614.1c, R9: the rule is the game's own entry code): for every game, a resolving
permanent spell with fading N enters with N fade counters per instance, one block of the entry counters -/
theorem fading_enters (g : Game) (o : GO) (p : SB.Perm) (up : faceDownEntry g o = false) :
    (p.kwp.filter (fun v => v.1 == fFading)).flatMap (fun v => List.replicate v.2 CKfade) <:+: (entS g o .battlefield p).ctrs := by
  rw [entS_ctrs _ _ _ up]
  exact ⟨p.ctrs ++ List.replicate (EntR.impNV g.altp g.ext o.p.id o.p.name) 4 ++ List.replicate (EntR.nOf g.ext 71 o.p.name) 4
    ++ List.replicate (EntR.nOf g.ext 72 o.p.name) 0 ++ List.replicate (EntR.nOf g.ext 73 o.p.id) 0, _,
    by simp only [EntR.addC, List.append_assoc]; rfl⟩
/-- the module's card-data form is the rule's -/
theorem fadingEnt_eq (a ph e o) : EntR.fadeH a ph e o = fadingEnt := rfl

/-! ## 720.3a Cases: "To solve — [condition]" -/

/-- the triggered half: at the beginning of its controller's end step (step code 10), if the Case is
not solved (the [condition] is the card's intervening if: Rules.tif on the key, 603.4) -/
def caseT : KT := { flag := fCaseSolve, pat := fun v o _ e => match e with
  | .begin 10 ap => if v.onTurn ap o.p.ctrl && !o.p.des.contains .solved then some o.p.id else none
  | _ => none }

def solvedNow (g : Game) (i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == .battlefield && o.p.des.contains .solved

/-- "this Case becomes solved", rechecked on resolution (603.4) -/
def caseE (cond : Game → Bool) (k : Nat × Nat) : EffI := ifE (fun g => cond g && !solvedNow g k.1) (.desig k.1 .solved true)

/-- THEOREM (720.3a, 720.3): "to solve" triggers exactly at the beginning of its controller's end step
while the Case is not solved -/
theorem case_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    caseT.pat v o p e = some x ↔
      ∃ ap, e = .begin 10 ap ∧ v.onTurn ap o.p.ctrl = true ∧
        o.p.des.contains .solved = false ∧ x = o.p.id := by
  simp only [caseT]; split
  · rename_i ap
    constructor
    · intro h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨ap, rfl, hc.1, hc.2, (Option.some.inj h).symm⟩
      · cases h
    · rintro ⟨seat, he, ht, hs, rfl⟩
      cases he
      rw [ht, hs]; rfl
  · rename_i hNoMatch
    constructor
    · intro h; cases h
    · rintro ⟨ap, rfl, _, _, _⟩
      exact absurd rfl (hNoMatch ap)

/-- THEOREM (720.3a, 603.4): on resolution the Case becomes solved when the condition holds and it is
not solved yet; otherwise nothing happens -/
theorem case_eff (cond : Game → Bool) (k : Nat × Nat) (g : Game) :
    (caseE cond k).run g = if cond g && !solvedNow g k.1 then onObj g k.1 (fun x => { x with p := desF .solved true x.p }) else g := by
  rw [caseE, ifE_run]; rfl

end CR.CovW3_K21b
