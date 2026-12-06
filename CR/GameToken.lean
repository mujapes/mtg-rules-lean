import CR.GameMoveR
/-!
# Tokens: 111.1, 701.7a create, 111.7/111.8 and 704.5d

* 701.7a create = put a token onto the battlefield; it is a new object (fresh id) with an
         event that enters-the-battlefield triggers can see (603.6a)
* 111.7 a token that leaves the battlefield can't move again / 704.5d ceases to exist (Game.lean)
* creating n tokens = n new objects, n events
-/
namespace CR.Gm
open CR

/-- 111.2: the player who creates a token owns it (here: the player it is created under) -/
def create (g : Game) (p : SB.Perm) : Game :=
  { g with objs := g.objs ++ [{ zone := .battlefield, token := true, owner := p.ctrl, p := ({ p with id := g.fresh }).setF SB.Flag.sick }],
           fresh := g.fresh + 1,
           evs := g.evs ++ [.created g.fresh] }

def createN (p : SB.Perm) : Nat → Game → Game
  | 0, g => g
  | n + 1, g => createN p n (create g p)

/-! ## Theorems (all states) -/

theorem create_new (g : Game) (p : SB.Perm) :
    (create g p).fresh = g.fresh + 1 ∧ (create g p).evs = g.evs ++ [.created g.fresh] ∧
    { zone := .battlefield, token := true, owner := p.ctrl, p := ({ p with id := g.fresh }).setF SB.Flag.sick } ∈ (create g p).objs := by
  simp [create]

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
    ({ zone := .battlefield, token := true, p := ({ p with id := g.fresh }).setF SB.Flag.sick } : GO).zone = .battlefield := rfl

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
    entersSelf { zone := .battlefield, token := true, p := ({ p with id := g.fresh }).setF SB.Flag.sick } (.created g.fresh) = true := by
  simp [entersSelf]

theorem etb_card (o : GO) (old : Nat) (z : Zone) :
    entersSelf o (.zone old o.p.id z .battlefield) = true := by
  simp [entersSelf]

/-- leaving or other events never count as entering -/
theorem etb_not_leave (o : GO) (old n : Nat) (to : Zone) (h : to ≠ .battlefield) (fr : Zone) :
    entersSelf o (.zone old n fr to) = false := by
  simp [entersSelf, h]

end CR.Gm
