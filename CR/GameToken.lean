import CR.GameTrig
import CR.GameEff
/-!
# Tokens: 111.1, 701.7a create, 111.7/111.8 and 704.5d

* 701.7a create = put a token onto the battlefield; it is a new object (fresh id) with an
         event that enters-the-battlefield triggers can see (603.6a)
* 111.7 a token that leaves the battlefield can't move again / 704.5d ceases to exist (Game.lean)
* creating n tokens = n new objects, n events
-/
namespace CR.Gm
open CR

/-- the token as created, before the 614.12 entry replacements (111.2: owner = the creating player) -/
def tokO (g : Game) (p : SB.Perm) : GO :=
  { zone := .battlefield, token := true, owner := p.ctrl, p := ({ p with id := g.fresh, ts := g.fresh }).setF SB.Flag.sick }

def tokenEntryTag : Nat := 132

/-- A token entry row is [source or -1, required controller or -1,
required types, required colors, enters tapped, +1/+1 counters].
The source, when specified, must already be on the battlefield. -/
def tokenEntryMods (g : Game) (o : GO) : Bool × Nat :=
  match g.ext tokenEntryTag with
  | [] => (false, 0)
  | rows =>
    let prospective := { g with objs := g.objs ++ [o] }
    let live := UNow.uNow g.tbase prospective o o.p.id
    rows.foldl (fun mods row =>
      match row with
      | [source, controller, types, colors, tapped, counters] =>
        if (source < 0 || g.objs.any (fun sourceObject =>
            sourceObject.p.id == source.toNat && onBf sourceObject && !(g.out.any (·.1 == source.toNat)))) &&
            (controller < 0 || (live.ctrl : Int) == controller) &&
            (live.ty.ctype &&& types.toNat) == types.toNat &&
            (live.col &&& colors.toNat) == colors.toNat then
          (mods.1 || tapped != 0, mods.2 + counters.toNat)
        else mods
      | _ => mods) (false, 0)

/-- 614.12 and 701.7b: entry replacements inspect the prospective
layered token. The selected changes apply to its unlayered record. -/
def tokE (g : Game) (p : SB.Perm) : GO :=
  let token := tokO g p
  let base := entO g token .battlefield token.p
  let mods := tokenEntryMods g token
  { token with p := { base with tapped := base.tapped || mods.1, plus := base.plus + mods.2 } }

/-- 111.2: the player who creates a token owns it (here: the player it is created under) -/
def create (g : Game) (p : SB.Perm) : Game :=
  { g with objs := g.objs ++ [tokE g p],
           fresh := g.fresh + 1,
           evs := g.evs ++ [.created g.fresh],
           ext := battlefieldEntryExt (tokE g p).p g.cleanups g.ext }

def createN (p : SB.Perm) : Nat → Game → Game
  | 0, g => g
  | n + 1, g => createN p n (create g p)

/-! ## Theorems (all states) -/

theorem create_new (g : Game) (p : SB.Perm) :
    (create g p).fresh = g.fresh + 1 ∧ (create g p).evs = g.evs ++ [.created g.fresh] ∧
    tokE g p ∈ (create g p).objs := by
  simp [create]

/-- 614.12 (R28): the entry replacements change only tapped and the +1/+1 counters -/
@[simp] theorem tokE_zone (g : Game) (p : SB.Perm) : (tokE g p).zone = .battlefield := rfl
@[simp] theorem tokE_token (g : Game) (p : SB.Perm) : (tokE g p).token = true := rfl
@[simp] theorem tokE_owner (g : Game) (p : SB.Perm) : (tokE g p).owner = p.ctrl := rfl
theorem tokE_p (g : Game) (p : SB.Perm) :
    (tokE g p).p = { (tokO g p).p with
      tapped := (tokO g p).p.tapped || g.entT (tokO g p) || (tokenEntryMods g (tokO g p)).1
      plus := (tokO g p).p.plus + g.entP1 (tokO g p) + (tokenEntryMods g (tokO g p)).2
      lore := (tokO g p).p.lore + entryLore g (tokO g p) (tokO g p).p } := by
  simp [tokE, entO, tokO, roomEntryDesignations, Lay.split]
@[simp] theorem tokE_id (g : Game) (p : SB.Perm) : (tokE g p).p.id = g.fresh := by rw [tokE_p]; rfl
@[simp] theorem tokE_ctrl (g : Game) (p : SB.Perm) : (tokE g p).p.ctrl = p.ctrl := by rw [tokE_p]; rfl
@[simp] theorem tokE_ctype (g : Game) (p : SB.Perm) : (tokE g p).p.ctype = p.ctype := by rw [tokE_p]; rfl
@[simp] theorem tokE_subs (g : Game) (p : SB.Perm) : (tokE g p).p.subs = p.subs := by rw [tokE_p]; rfl
@[simp] theorem tokE_attached (g : Game) (p : SB.Perm) : (tokE g p).p.attached = p.attached := by rw [tokE_p]; rfl
theorem create_counter_stamp (g : Game) (p : SB.Perm) (key : Int)
    (counter : key ∈ entryCounterKinds (tokE g p).p) :
    [Int.ofNat g.fresh, key, Int.ofNat g.fresh] ∈ (create g p).ext counterStampTag := by
  have recorded := entryCounterExt_record (tokE g p).p g.ext key counter
  simpa [create, tokE, tokO, entO, SB.Perm.setF] using recorded

/-- no replacement in force: the token enters exactly as created -/
theorem tokE_plain (g : Game) (p : SB.Perm) (h1 : g.entT (tokO g p) = false) (h2 : g.entP1 (tokO g p) = 0)
    (lore : EntR.loreAdd g.ext (tokO g p) (tokO g p).p.kwp = 0)
    (noLayeredMods : tokenEntryMods g (tokO g p) = (false, 0)) :
    tokE g p = tokO g p := by
  unfold tokE
  dsimp only
  rw [entO, if_pos rfl, h1, h2, noLayeredMods]
  have zone : (tokO g p).zone ≠ .stack := by simp [tokO]
  have noRoom : (tokO g p).lay ≠ Lay.split := by simp [tokO, Lay.split]
  simp [entryLore, lore, zone, roomEntryDesignations, noRoom]

/-- creating never removes or changes an existing object -/
theorem create_keeps (g : Game) (p : SB.Perm) : ∀ o ∈ g.objs, o ∈ (create g p).objs := by
  intro o ho; simp [create, ho]

theorem createN_count (p : SB.Perm) : ∀ n (g : Game), (createN p n g).objs.length = g.objs.length + n
  | 0, _ => rfl
  | n + 1, g => by simp only [createN]; rw [createN_count p n]; simp [create]; omega

theorem createN_fresh (p : SB.Perm) : ∀ n (g : Game), (createN p n g).fresh = g.fresh + n
  | 0, _ => rfl
  | n + 1, g => by simp only [createN]; rw [createN_fresh p n]; simp [create]; omega

/-- a created token is not removed by 704.5d while it stays on the battlefield -/
theorem token_on_bf_stays (g : Game) (p : SB.Perm) :
    ({ zone := .battlefield, token := true, p := ({ p with id := g.fresh, ts := g.fresh }).setF SB.Flag.sick } : GO).zone = .battlefield := rfl

/-! ## 603.6a enters-the-battlefield, one pattern for every way in -/

/-- "when [this] enters": a zone change onto the battlefield naming it, or its creation. -/
def entersSelf : GPat := fun o e =>
  match e with
  | .zone _ n _ to => to == .battlefield && n == o.p.id
  | .created i => i == o.p.id
  | _ => false

/-- "whenever a [quality] enters": any object entering; `q` reads the entered object. -/
def entersAny (g : Game) (q : GO → Bool) : GPat := fun _ e =>
  let hit := fun i => g.objs.any fun x => x.p.id == i && q x
  match e with
  | .zone _ n _ to => to == .battlefield && hit n
  | .created i => hit i
  | _ => false

theorem etb_token (g : Game) (p : SB.Perm) :
    entersSelf { zone := .battlefield, token := true, p := ({ p with id := g.fresh, ts := g.fresh }).setF SB.Flag.sick } (.created g.fresh) = true := by
  simp [entersSelf]

theorem etb_card (o : GO) (old : Nat) (z : Zone) :
    entersSelf o (.zone old o.p.id z .battlefield) = true := by
  simp [entersSelf]

/-- leaving or other events never count as entering -/
theorem etb_not_leave (o : GO) (old n : Nat) (to : Zone) (h : to ≠ .battlefield) (fr : Zone) :
    entersSelf o (.zone old n fr to) = false := by
  simp [entersSelf, h]

end CR.Gm
