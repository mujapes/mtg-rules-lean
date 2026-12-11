import CR.CovW3_K21
/-!
# W3 K21 (third leaf): soulbond (702.95) on the machine's keyword table

A pairing is an extension-store row (tag 66) [a, b, c]: creatures a and b paired by controller c.
"Paired" is read on the current game (pairedWith): the latest row naming the creature whose two
creatures are both still creatures on the battlefield under c's control; so a pair ends as soon as
either leaves the battlefield, stops being a creature or changes controller (702.95e), and a creature
is paired with at most one other (702.95d: a new pair is only made of two unpaired creatures).
-/
namespace CR.CovW3_K21c
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21

def fSoulbond : Nat := 226
def pairTag : Nat := 66

/-- i is a creature on the battlefield controlled by c (objects list) -/
def creC (objs : List GO) (i c : Nat) : Bool := objs.any fun o => o.p.id == i && o.zone == .battlefield && o.p.isCreature && o.p.ctrl == c

/-- the row is a live pair: both still creatures on the battlefield under the pairing controller -/
def liveRow (objs : List GO) : List Int → Bool
  | [a, b, c] => creC objs a.toNat c.toNat && creC objs b.toNat c.toNat
  | _ => false

/-- the creature x is paired with (702.95b): from the live pair rows naming it -/
def pairedWith (objs : List GO) (ext : Nat → List (List Int)) (x : Nat) : Option Nat :=
  (((ext pairTag).filter (liveRow objs)).reverse.find? (fun r => r.head? == some (x : Int) || r[1]? == some (x : Int))).bind
    fun r => match r with
      | [a, b, _] => some (if a == (x : Int) then b.toNat else a.toNat)
      | _ => none

def unpaired (objs : List GO) (ext : Nat → List (List Int)) (x : Nat) : Bool := (pairedWith objs ext x).isNone

/-- some other unpaired creature controlled by c -/
def otherUnpaired (objs : List GO) (ext : Nat → List (List Int)) (x c : Nat) : Bool :=
  objs.any fun o => o.p.id != x && o.zone == .battlefield && o.p.isCreature && o.p.ctrl == c && unpaired objs ext o.p.id

/-- 702.95a: both triggers of soulbond as one row: "when this creature enters, if you control both it
and another creature and both are unpaired" (subject = this creature) and "whenever another unpaired
creature you control enters, if this creature is unpaired" (subject = the entering creature) -/
def soulbondT : KT := { flag := fSoulbond, pat := fun v o _ e => match e with
  | .zone _ n _ .battlefield =>
      if n == o.p.id then (if unpaired v.objs v.ext o.p.id && otherUnpaired v.objs v.ext o.p.id o.p.ctrl then some n else none)
      else if creC v.objs n o.p.ctrl && unpaired v.objs v.ext n && unpaired v.objs v.ext o.p.id then some n else none
  | _ => none }

/-- 702.95a/c: the pairing (partner: the creature chosen, Game.picks; for the second trigger the entering
creature): made only if both are still unpaired creatures on the battlefield under the ability's
controller as it resolves, else neither becomes paired -/
def pairE (s c x : Nat) : EffI :=
  ifE (fun g => x != s && creC g.objs s c && creC g.objs x c && unpaired g.objs g.ext s && unpaired g.objs g.ext x)
    (.book (fun g => Ext.put g pairTag [(s : Int), (x : Int), (c : Int)]) (Ext.put_book pairTag (fun _ => [(s : Int), (x : Int), (c : Int)])))

/-- the effect for a key: partner = the subject if another creature entered, else the controller's choice -/
def soulbondE (k : Nat × Nat) : EffI :=
  if ktX k == k.1 then .look (fun g => g.picks (ktC k, k.2)) (fun x => pairE k.1 (ktC k) x) else pairE k.1 (ktC k) (ktX k)

/-- THEOREM (702.95a): soulbond triggers when its creature enters while it and another creature its
controller controls are unpaired, and when another unpaired creature that player controls enters
while it is unpaired -/
theorem soulbond_self (v : GV) (o : GO) (p old : Nat) (fr : Zone) :
    soulbondT.pat v o p (.zone old o.p.id fr .battlefield) =
      if unpaired v.objs v.ext o.p.id && otherUnpaired v.objs v.ext o.p.id o.p.ctrl then some o.p.id else none := by
  simp [soulbondT]

theorem soulbond_other (v : GV) (o : GO) (p old n : Nat) (fr : Zone) (hn : n ≠ o.p.id) :
    soulbondT.pat v o p (.zone old n fr .battlefield) =
      if creC v.objs n o.p.ctrl && unpaired v.objs v.ext n && unpaired v.objs v.ext o.p.id then some n else none := by
  simp [soulbondT, hn]

/-- THEOREM (702.95c): if either creature is no longer a creature on the battlefield under the
ability's controller, or either is already paired, when the pairing would happen, nothing happens -/
theorem pair_refused (s c x : Nat) (g : Game)
    (h : (x != s && creC g.objs s c && creC g.objs x c && unpaired g.objs g.ext s && unpaired g.objs g.ext x) = false) :
    (pairE s c x).run g = g := by
  rw [pairE, ifE_run]; simp [h]

/-- THEOREM (702.95a/b): otherwise the two become paired: the pair row is recorded -/
theorem pair_made (s c x : Nat) (g : Game)
    (h : (x != s && creC g.objs s c && creC g.objs x c && unpaired g.objs g.ext s && unpaired g.objs g.ext x) = true) :
    ((pairE s c x).run g).ext pairTag = g.ext pairTag ++ [[(s : Int), (x : Int), (c : Int)]] ∧ ((pairE s c x).run g).objs = g.objs := by
  rw [pairE, ifE_run]; simp only [h, if_true]
  exact ⟨by simp [EffI.run, Ext.put], rfl⟩

/-- THEOREM (702.95e): a row stops pairing as soon as either creature is not a creature on the battlefield
under the pairing controller (left, stopped being a creature, or changed controller) -/
theorem pair_ends (objs : List GO) (a b c : Int) (h : creC objs a.toNat c.toNat = false ∨ creC objs b.toNat c.toNat = false) :
    liveRow objs [a, b, c] = false := by
  rcases h with h | h <;> simp [liveRow, h]

/-- THEOREM (702.95d): a pairing is only made of two creatures that are both unpaired, so no creature
gets a second partner -/
theorem pair_needs_unpaired (s c x : Nat) (g : Game) (h : unpaired g.objs g.ext x = false ∨ unpaired g.objs g.ext s = false) :
    (pairE s c x).run g = g := by
  apply pair_refused
  rcases h with h | h <;> simp [h]

end CR.CovW3_K21c
