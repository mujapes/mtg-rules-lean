import CR.GameMove
import CR.CardWords
/-!
# 114 Emblems, 408 the command zone — on the whole-game state

* 114.1/114.2/408.2  "[Player] gets an emblem": a new object in the command zone, owned and
         controlled by that player (`getEmblem`).
* 114.3  no characteristics other than its abilities: no types, no mana cost, no colour
         (`emblemP`: the blank permanent data; its abilities come from the rules' per-object
         ability lookup, like every object's).
* 114.5  neither a card nor a permanent; 403.3 permanents exist only on the battlefield.
* 408.1  objects in the command zone are not permanents and cannot be destroyed.
* 114.4  its abilities function in the command zone: the object stays there for the rest of the
         game, since no battlefield operation and no state-based action can reach it.
Getting an emblem emits no event: no rule makes it a zone change of an existing object (it is
created in the zone, 408.2) and nothing triggers on it (HOLES-FILLED 63, own call).
The ids of the emblems are kept beside the Game (`getEmblem` returns the new id; GO has no
card/non-card field: GAPS 306).
-/
namespace CR.Gm
open CR

/-- 114.3: the data of an emblem: an id and its controller, nothing else -/
def emblemP (pl id : Nat) : SB.Perm :=
  { id := id, ctrl := pl, tough := 0, damage := 0, dt := false, legend := false, name := 0 }

/-- the emblem object pl gets when the next free id is `id` -/
def emblemO (pl id : Nat) : GO := { zone := .command, owner := pl, p := emblemP pl id, emblem := true }

/-- 114.2: pl gets an emblem -/
def getEmblem (g : Game) (pl : Nat) : Game :=
  { g with objs := g.objs ++ [emblemO pl g.fresh], fresh := g.fresh + 1 }

/-! ## 114.2 -/

/-- it is a new object (400.7 fresh id) in the command zone -/
theorem getEmblem_new (g : Game) (pl : Nat) :
    emblemO pl g.fresh ∈ (getEmblem g pl).objs ∧ (getEmblem g pl).fresh = g.fresh + 1 ∧
    (emblemO pl g.fresh).zone = .command := by
  simp [getEmblem, emblemO]

/-- owned and controlled by the player who got it; the command zone object is held by its owner -/
theorem emblem_owner_controller (pl id : Nat) :
    (emblemO pl id).owner = pl ∧ (emblemO pl id).p.ctrl = pl ∧ holderOf (emblemO pl id) = pl := by
  simp [emblemO, emblemP, holderOf]

/-- nothing else in the game changes: every object, the players, the events (nothing can trigger) -/
theorem getEmblem_keeps (g : Game) (pl : Nat) :
    (∀ o ∈ g.objs, o ∈ (getEmblem g pl).objs) ∧ (getEmblem g pl).pls = g.pls ∧
    (getEmblem g pl).evs = g.evs ∧ (getEmblem g pl).objs.length = g.objs.length + 1 := by
  refine ⟨fun o ho => by simp [getEmblem, ho], rfl, rfl, by simp [getEmblem]⟩

/-- a player may have any number of emblems: n gets = n new objects -/
def getEmblems (pl : Nat) : Nat → Game → Game
  | 0, g => g
  | n + 1, g => getEmblems pl n (getEmblem g pl)

theorem getEmblems_count (pl : Nat) : ∀ n (g : Game),
    (getEmblems pl n g).objs.length = g.objs.length + n ∧ (getEmblems pl n g).fresh = g.fresh + n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, g => by
    have h := getEmblems_count pl n (getEmblem g pl)
    simp only [getEmblems, getEmblem, List.length_append, List.length_cons, List.length_nil] at h ⊢
    omega

/-! ## 114.3 no characteristics -/

/-- no card type (not a creature, battle, planeswalker, Aura), not legendary, no power/toughness,
no keyword bits, no counters -/
theorem emblem_blank (pl id : Nat) :
    (emblemP pl id).creatureOrBattle = false ∧ (emblemP pl id).pw = false ∧
    (emblemP pl id).aura = false ∧ (emblemP pl id).legend = false ∧
    (emblemP pl id).power = 0 ∧ (emblemP pl id).tough = 0 ∧ (emblemP pl id).kw = 0 ∧
    (emblemP pl id).plus = 0 ∧ (emblemP pl id).minus = 0 := by
  simp [emblemP]

/-! ## 114.5 / 403.3 / 408.1 not a permanent, cannot be destroyed -/

theorem emblem_not_on_bf (pl id : Nat) : onBf (emblemO pl id) = false := by
  simp [onBf, emblemO]


private theorem plView_congr {g g' : Game} (h1 : g'.pls = g.pls) (h2 : g'.team = g.team) (h3 : g'.tshare = g.tshare) :
    plView g' = plView g := by
  have e0 : teamOf g' = teamOf g := by funext k; simp only [teamOf, h2]
  have em : mates g' = mates g := by funext k; simp only [mates, e0, h1]
  have eL : teamLife g' = teamLife g := by funext k; unfold teamLife; rw [em, h1]
  have eP : teamPoison g' = teamPoison g := by funext k; unfold teamPoison; rw [em, h1]
  have eC : poisonCap g' = poisonCap g := by funext k; unfold poisonCap; rw [em]
  have eM : mateLost g' = mateLost g := by funext k; unfold mateLost; rw [em, h1]
  have ht : tv g' = tv g := by funext k p; unfold tv; rw [eL, eP, eC, eM]
  have hl : ∀ i ps, tvl g' i ps = tvl g i ps := by
    intro i ps; induction ps generalizing i with
    | nil => rfl
    | cons p ps ih => simp only [tvl, ht, ih]
  unfold plView shared; rw [h2, h3, h1, hl]
/-- the battlefield (what every state-based action and every "permanent" rule looks at) is the
same with and without the emblem -/
theorem emblem_not_permanent (g : Game) (pl : Nat) :
    (bfView (getEmblem g pl)).bf = (bfView g).bf ∧ (bfView (getEmblem g pl)).pls = (bfView g).pls := by
  exact ⟨by simp [bfView, getEmblem, List.filter_append, emblem_not_on_bf], plView_congr rfl rfl rfl⟩

/-- 704.5d/e never apply: it is neither a token nor a copy, so it does not cease to exist -/
theorem emblem_never_ceases (pl id : Nat) : ceases (emblemO pl id) = false := by
  simp [ceases, emblemO]

/-- in a state whose ids are below the counter (GameValidP1.Valid₁), the new emblem's id names
no permanent -/
theorem emblem_id_no_perm (g : Game) (pl : Nat) (hv : ∀ o ∈ g.objs, o.p.id < g.fresh) :
    ∀ o ∈ (getEmblem g pl).objs, o.p.id = g.fresh → o.zone ≠ .battlefield := by
  intro o ho hid
  simp only [getEmblem, List.mem_append, List.mem_singleton] at ho
  cases ho with
  | inl h => have := hv o h; omega
  | inr h => rw [h]; simp [emblemO]

/-- 408.1: it cannot be destroyed, sacrificed, exiled or moved by anything that acts on
permanents: each of these leaves the whole game unchanged -/
theorem emblem_cant_be_destroyed (g : Game) (pl who : Nat) (z : Zone)
    (hv : ∀ o ∈ g.objs, o.p.id < g.fresh) :
    destroy (getEmblem g pl) g.fresh = getEmblem g pl ∧
    sacrifice (getEmblem g pl) who g.fresh = getEmblem g pl ∧
    exileP (getEmblem g pl) g.fresh = getEmblem g pl ∧
    moveBf (getEmblem g pl) g.fresh z = getEmblem g pl := by
  exact non_perm_untouched (getEmblem g pl) g.fresh who z (emblem_id_no_perm g pl hv)

/-! ## 114.4 it stays in the command zone -/

/-- moving (destroying, sacrificing, exiling) ANY permanent leaves an emblem where it is, in a
state where its id is its own (ids unique: GameValidP1) -/
theorem emblem_survives_move (g : Game) (e : GO) (he : e ∈ g.objs) (hz : e.zone = .command)
    (hu : ∀ o ∈ g.objs, o.p.id = e.p.id → o = e) (t : Nat) (z : Zone) :
    e ∈ (moveBf g t z).objs := by
  unfold moveBf
  cases hf : findBf g t with
  | none => exact he
  | some o =>
    have ho := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, onBf] at ho
    have hne : e.p.id ≠ t := by
      intro e1
      have hoe := hu o (List.mem_of_find?_eq_some hf) (ho.1.trans e1.symm)
      rw [hoe, hz] at ho
      exact absurd ho.2 (by decide)
    simp only [List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
    exact Or.inl ⟨he, hne⟩

/-- so the same holds for destroy, sacrifice and exile -/
theorem emblem_survives (g : Game) (e : GO) (he : e ∈ g.objs) (hz : e.zone = .command)
    (hu : ∀ o ∈ g.objs, o.p.id = e.p.id → o = e) (who t : Nat) :
    e ∈ (destroy g t).objs ∧ e ∈ (sacrifice g who t).objs ∧ e ∈ (exileP g t).objs := by
  have hm := emblem_survives_move g e he hz hu t
  refine ⟨?_, ?_, hm .exile⟩
  · unfold destroy
    cases findBf g t with
    | none => exact he
    | some o => by_cases hi : o.p.has SB.Flag.indestr = true
                · simp only [hi, if_true]; exact he
                · dsimp only; rw [if_neg hi]; split
                  · simp only [shieldOff, List.mem_map]; exact ⟨e, he, by simp [onBf, hz]⟩
                  · exact hm _
  · unfold sacrifice
    cases findBf g t with
    | none => exact he
    | some o => by_cases hc : (o.p.ctrl == who) = true
                · simp only [hc, if_true]; exact hm _
                · simp only [hc]; exact he

/-- 114.5 (R17, GAPS 306 (d) closed): an emblem is not a card: the GO kind field says so -/
theorem emblem_not_card (pl id : Nat) : CardWords.isCard (emblemO pl id) = false := rfl

/-- 109.1/114.5: an emblem is its own kind of object (not card, token or copy) -/
theorem emblem_kind (pl id : Nat) : CardWords.kind (emblemO pl id) = .emblem := rfl

/-- 114.5 on the game: the object getEmblem creates is an emblem, not a card -/
theorem getEmblem_not_card (g : Game) (pl : Nat) :
    ∀ o ∈ (getEmblem g pl).objs, o ∉ g.objs → CardWords.isCard o = false := by
  intro o ho hn
  simp [getEmblem] at ho
  rcases ho with h | h
  · exact absurd h hn
  · subst h; rfl

end CR.Gm
