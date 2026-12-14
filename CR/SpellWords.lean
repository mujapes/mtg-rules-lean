import CR.GameCast
import CR.CardWords
/-!
# 112.1 / 112.2 on the real Game (GameCast.toStack, 601.2a)

* 112.1  casting moves the card to the stack: the new object is on the stack, a card (not a
  token, and not a copy unless the object was one: 112.1a/b copies are spells too), and the
  old object is gone from its zone.
* 112.2  a spell's owner is the card's owner; its controller is the player who held it
  (holderOf, 108.4a: the owner for a card in hand/graveyard/exile).
-/
namespace CR.SpellWords
open CR.Gm CR.SB CR.CardWords

/-- 112.1: an object is a spell iff it is on the stack -/
def isSpell (o : GO) : Bool := o.zone == .stack

/-- the object `toStack` puts on the stack -/
def spellOf (g : Game) (o : GO) : GO :=
  { o with zone := .stack, p := ({ o.p with id := g.fresh, ts := g.fresh, ctrl := holderOf o }).reborn }

theorem spell_in (g : Game) (o : GO) : spellOf g o ∈ (toStack g o).objs := by
  simp [toStack, spellOf, stackCard]

/-- 112.1: it is a spell, the token/copy status of the cast object is kept (a cast card stays a card) -/
theorem spell_is (g : Game) (o : GO) : isSpell (spellOf g o) = true ∧ isCard (spellOf g o) = isCard o := ⟨rfl, rfl⟩

/-- 112.1 (400.7): the cast object leaves its zone: no object with its id remains -/
theorem old_gone (g : Game) (o : GO) (x : GO) (hx : x ∈ (toStack g o).objs) (hi : x.p.id = o.p.id)
    (hf : ∀ y ∈ g.objs, y.p.id < g.fresh) (ho : o.p.id < g.fresh) : False := by
  simp only [toStack, stackMove_objs, List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨_, hne⟩ | e
  · simp [hi] at hne
  · subst e; simp [stackCard] at hi; have := hi; simp [this] at ho

/-- 112.2: owner kept; controller = whoever held the card (its owner off battlefield/stack, 108.4a) -/
theorem spell_owner_ctrl (g : Game) (o : GO) :
    (spellOf g o).owner = o.owner ∧ (spellOf g o).p.ctrl = holderOf o := by
  refine ⟨rfl, ?_⟩; simp [spellOf, Perm.printed]

/-- 112.2 for a card cast from hand (owner's zone): controller = owner -/
theorem hand_spell_ctrl (g : Game) (o : GO) (h : o.zone = .hand) : (spellOf g o).p.ctrl = o.owner := by
  rw [(spell_owner_ctrl g o).2]; unfold holderOf; simp [h]

end CR.SpellWords
