/-!
# GAPS 159, 179, 190 one general rule (113.6, 604.3): an ability EXISTS in every zone; it
FUNCTIONS only in its function-zone set. Default = battlefield (permanents) / stack (spells);
the ability's own text widens it (cycling: hand 702.29; haunt: exile 702.55; recover: graveyard);
characteristic-defining abilities (changeling 702.73a) function in ALL zones and outside the game.
Queries about having an ability ("has cycling", "typecycling is cycling") read existence, not function.
-/
namespace CR.ZoneFunction

inductive Zone | hand | library | gy | exile | stack | battlefield | command | outside
  deriving DecidableEq

inductive Fz | default | these (zs : List Zone) | all

structure Ab where
  family : String          -- "cycling" for any typecycling
  fz : Fz

def functions (permanentCard : Bool) (a : Ab) (z : Zone) : Bool :=
  match a.fz with
  | .default => if permanentCard then z == .battlefield else z == .stack
  | .these zs => zs.contains z
  | .all => true

def hasAbility (abs : List Ab) (fam : String) : Bool := abs.any (·.family == fam)

/-- existence is zone-free: the query takes no zone -/
theorem cdas_everywhere (p : Bool) (a : Ab) (h : a.fz = .all) (z : Zone) : functions p a z = true := by
  simp [functions, h]

theorem default_only_bf (a : Ab) (h : a.fz = .default) (z : Zone) (hz : z ≠ .battlefield) :
    functions true a z = false := by simp [functions, h, hz]

theorem haunt_in_exile : functions true ⟨"haunt", .these [.exile]⟩ .exile = true := rfl
theorem cycling_in_hand_only : functions true ⟨"cycling", .these [.hand]⟩ .battlefield = false := rfl

/-- 159: a typecycling instance answers "has cycling" -/
theorem typecycling_family (abs : List Ab) :
    hasAbility (⟨"cycling", .these [.hand]⟩ :: abs) "cycling" = true := by simp [hasAbility]

end CR.ZoneFunction
