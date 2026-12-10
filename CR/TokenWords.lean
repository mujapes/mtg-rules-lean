import CR.GameToken
import CR.PermWords
/-!
# 111.1 / 111.2 / 111.6 on the real Game (GameToken.create)

* 111.1  a created token is a permanent (on the battlefield) of kind token (109.1).
* 111.2  its owner is the creating player and it enters under that player's control.
* 111.6  a token isn't a card (108.2b).
-/
namespace CR.TokenWords
open CR.Gm CR.SB CR.CardWords CR.PermWords

/-- the object `create` adds -/
def made (g : Game) (p : SB.Perm) : GO :=
  tokE g p

theorem made_in (g : Game) (p : SB.Perm) : made g p ∈ (create g p).objs := (create_new g p).2.2

/-- 111.1 + 109.1 -/
theorem made_perm_token (g : Game) (p : SB.Perm) : isPerm (made g p) = true ∧ kind (made g p) = .token := ⟨rfl, rfl⟩

/-- 111.6 / 108.2b -/
theorem made_not_card (g : Game) (p : SB.Perm) : isCard (made g p) = false := rfl

/-- 111.2: owner = controller = the creating player -/
theorem made_owner_ctrl (g : Game) (p : SB.Perm) : (made g p).owner = p.ctrl ∧ (made g p).p.ctrl = p.ctrl := by
  refine ⟨rfl, ?_⟩; simp [made]

end CR.TokenWords
