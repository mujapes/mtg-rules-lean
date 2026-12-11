import CR.CovW3_K21
/-!
# W3 K21/K43: champion (702.72a-c, 607.2k) on the machine's keyword table

"Champion an [object]" (quality q = the instance's parameter, Game.Qual.hits code) is ONE keyword row
with two triggers, told apart by the subject's parity: entering (subject 2·id) and leaving the
battlefield (subject 2·old id + 1, looked back). The entering effect: the controller's chosen object
(Game.picks) is exiled if it is another permanent they control with the quality, and the exiled card
is linked to the champion (extension-store tag 67 rows [champion id, exiled card's new id]: 607.2k
linked abilities, 702.72c "championed"); otherwise the champion is sacrificed. The leaving effect
returns each card linked to that champion that is still in exile to the battlefield.
-/
namespace CR.CovW3_K21d
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21

def fChampion : Nat := 218
def champTag : Nat := 67

def championT : KT := { flag := fChampion, pat := fun _ o _ e => match e with
  | .zone _ n _ .battlefield => if n == o.p.id then some (2 * n) else none
  | .zone old _ .battlefield _ => if old == o.p.id then some (2 * old + 1) else none
  | _ => none }

/-- the chosen object c is another permanent controller cl controls with quality q -/
def champOK (g : Game) (src cl q c : Nat) : Bool :=
  c != src && g.objs.any (fun o => o.p.id == c && o.zone == .battlefield && o.p.ctrl == cl && Qual.hits g q o.p)

def linkB (src n : Nat) (g : Game) : Game := Ext.put g champTag [(src : Int), (n : Int)]

/-- 702.72a (first ability), 607.2k -/
def champEnterE (src cl q key : Nat) : EffI :=
  .look (fun g => g.picks (cl, key)) fun c =>
  .look (fun g => if champOK g src cl q c then 1 else 0) fun b =>
  if b = 1 then .bind (.leave c .exile) (fun n => .book (linkB src n) (Ext.put_book champTag (fun _ => [(src : Int), (n : Int)])))
  else .sacrifice src

/-- the cards linked to champion src (607.2k) -/
def linked (g : Game) (src : Nat) : List Nat :=
  (g.ext champTag).filterMap fun r => match r with | [a, n] => if a == (src : Int) then some n.toNat else none | _ => none

def inExile (g : Game) (n : Nat) : Bool := g.objs.any (fun o => o.p.id == n && o.zone == .exile)

/-- return the m-th .. first linked cards that are still in exile -/
def retN (src : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | m + 1 => .seq (.look (fun g => ((linked g src)[m]?).getD 0) fun n =>
      .look (fun g => if inExile g n then 1 else 0) fun b => if b = 1 then .move n .battlefield else .prims 0 []) (retN src m)

/-- 702.72a (second ability): return the exiled cards linked to the champion (its id as it was) -/
def champLeaveE (src : Nat) : EffI := .look (fun g => (linked g src).length) (retN src)

/-- the effect for a key: the subject's parity tells the two abilities apart -/
def championE (k : Nat × Nat) : EffI :=
  if ktX k % 2 = 0 then champEnterE k.1 (ktC k) (ktP k) k.2 else champLeaveE (ktX k / 2)

/-- THEOREM (702.72a): champion's first ability triggers when its permanent enters -/
theorem champ_enters (v : GV) (o : GO) (q old : Nat) (fr : Zone) :
    championT.pat v o q (.zone old o.p.id fr .battlefield) = some (2 * o.p.id) := by
  simp [championT]

/-- THEOREM (702.72a): its second ability triggers when it leaves the battlefield for any other zone
(the event looks back, 603.10a, so the permanent as it was) -/
theorem champ_leaves (v : GV) (o : GO) (q n : Nat) (z : Zone) (hz : z ≠ .battlefield) :
    championT.pat v o q (.zone o.p.id n .battlefield z) = some (2 * o.p.id + 1) := by
  cases z <;> simp_all [championT]

/-- THEOREM (702.72a, 702.72c, 607.2k): resolving the first ability: when the controller's chosen object
is another permanent they control with the quality, it is exiled (a new object, 400.7, id = the game's
object counter) and that card is linked to the champion ("championed"); otherwise the champion is
sacrificed -/
theorem champ_enter_eff (src cl q key : Nat) (g : Game) :
    (champEnterE src cl q key).run g =
      if champOK g src cl q (g.picks (cl, key)) then linkB src g.fresh ((EffI.leave (g.picks (cl, key)) .exile).run g)
      else sacZ g src id := by
  simp only [champEnterE, EffI.run]
  by_cases h : champOK g src cl q (g.picks (cl, key)) = true
  · simp [h]; rfl
  · simp [h]; rfl

/-- THEOREM (702.72a, 607.2k): resolving the second ability with one card linked to the champion and
still in exile: that card is put onto the battlefield (EffI.move) -/
theorem champ_leave_one (src n : Nat) (g : Game) (hl : linked g src = [n]) (he : inExile g n = true) :
    (champLeaveE src).run g = (EffI.move n .battlefield).run g := by
  simp only [champLeaveE, EffI.run, hl, List.length_singleton, retN]
  simp [he, EffI.run, runPrims]

/-- THEOREM (702.72a): a linked card that has left exile is not returned (the link names the exiled card) -/
theorem champ_leave_gone (src n : Nat) (g : Game) (hl : linked g src = [n]) (he : inExile g n = false) :
    (champLeaveE src).run g = g := by
  simp only [champLeaveE, EffI.run, hl, List.length_singleton, retN]
  simp [he, EffI.run, runPrims]

end CR.CovW3_K21d
