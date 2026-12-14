import CR.RevealLoop
import CR.ReplStack
/-!
# 712.11a / 701.27j entering the battlefield transformed; the loop's post-move marks (R33 core pass (d))

A spell or ability that puts a double-faced card onto the battlefield "transformed" marks the card
(its id before the move) in Game.ext tag 6 (bookkeeping, EffI.gen). After every move the loop
(GameValidAllP2.trigC) runs `postMove`: every zone event old -> new onto the battlefield whose old id
is marked gives the new permanent its back face up (Game.tback, as TransformLoop does), and every
face-down object that left the battlefield or the stack is revealed (708.9, RevealLoop.revealAll).
Both happen before the move's triggers are collected.
-/
namespace CR.EnterTF
open CR CR.Gm CR.GameValid CR.Ext

/-- the extension tag (kernel/notes/ext-tags.md) -/
def etfTag : Nat := 6

/-- 712.11a: card i is to enter the battlefield transformed -/
def marked (g : Game) (i : Nat) : Bool := (get g etfTag).any (·.head? == some (i : Int))

/-- the effect part: mark card i (bookkeeping only) -/
def mark (g : Game) (i : Nat) : Game :=
  put (put g etfTag [(i : Int)]) ReplGame.rTag
    [-1, 0, 6, (i : Int), ReplGame.zc .stack, ReplGame.zc .battlefield, 13, 0, 0, -1, 0]

/-- Request back-face entry while resolving a spell or ability. The
entry replacement checks that the back face can enter. -/
def enterBackE (id : Nat) : EffI :=
  .book (fun g => mark g id) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- the new permanents that entered from a marked card in these events -/
def entered (g : Game) (evs : List Event) : List Nat :=
  evs.filterMap fun e => match e with
    | .zone old new _ .battlefield => if marked g old then some new else none
    | _ => none

/-- 712.11a: the permanents that entered transformed have their back face up -/
def etfApply (g : Game) (n0 : Nat) : Game := { g with tback := (entered g (g.evs.drop n0)).map (·, 1) ++ g.tback }

/-- written as an update of g's log, extension store and back-face list only, so every object field is g's by definition -/
def postMove (g : Game) (n0 : Nat) : Game :=
  let r := RevealLoop.revealAll g
  { g with evs := r.evs, ext := r.ext, tback := (etfApply r n0).tback }

theorem postMove_objs (g : Game) (n0 : Nat) : (postMove g n0).objs = g.objs := rfl
theorem postMove_fresh (g : Game) (n0 : Nat) : (postMove g n0).fresh = g.fresh := rfl

end CR.EnterTF
