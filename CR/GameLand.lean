import CR.GameCast
import CR.GameEff
/-!
# Playing a land on the combined game (305.1, 305.2, 116.2a, 116.3, 505.6b)

* 116.2a playing a land is a special action: it never uses the stack
* 305.1/505.6b only the active player, with priority, in a main phase, stack empty
* 305.2 one land per turn (land drops counted in `drops`, reset each turn by the turn loop)
* 400.7 hand -> battlefield is a NEW object with a zone event
* 116.3 the player keeps priority afterwards (passes reset)
Card data: `isLand : Nat → Bool` by card (name) id.
-/
namespace CR.Gm
open CR

structure LS where
  ps    : PS
  drops : Nat := 0          -- lands played this turn (305.2)

def toBf (g : Game) (o : GO) : Game :=
  let entering := entCopy g o (entO g o .battlefield ({ o.p with id := g.fresh, ts := g.fresh }).reborn)
  { g with objs := g.objs.filter (fun x => x.p.id != o.p.id) ++
                   [{ o with zone := .battlefield, p := entering }],
           fresh := g.fresh + 1,
           tback := entTb g o g.fresh,
           evs := g.evs ++ [.zone o.p.id g.fresh o.zone .battlefield],
           ext := battlefieldEntryExt entering g.cleanups g.ext }

theorem toBf_counter_stamp (g : Game) (o : GO) :
    ∃ entrant ∈ (toBf g o).objs, entrant.p.id = g.fresh ∧
      ∀ key ∈ entryCounterKinds entrant.p,
        [Int.ofNat g.fresh, key, Int.ofNat g.fresh] ∈ (toBf g o).ext counterStampTag := by
  unfold toBf
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_⟩
  · simp [entO]
  · intro key hasCounter
    have recorded := entryCounterExt_record _ g.ext key hasCounter
    simpa [entO, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF] using recorded

def mayLand (c : LS) (pl : Nat) (mainPhase : Bool) : Bool :=
  c.ps.holder == pl && pl == c.ps.active && mainPhase && c.ps.s.stack.isEmpty && c.drops == 0

def playLand (isLand : Nat → Bool) (mainPhase : Bool) (c : LS) (pl i : Nat) : LS :=
  if !mayLand c pl mainPhase then c else
  match findHand c.ps.s.g pl i with
  | none => c
  | some o =>
    if !isLand o.p.name then c else
    { ps := { c.ps with s := { c.ps.s with g := toBf c.ps.s.g o }, passes := 0 },
      drops := c.drops + 1 }

/-! ## Theorems (all states, all cards) -/

/-- 305.2: a second land drop in the same turn changes nothing. -/
theorem land_once (isLand m) (c : LS) (pl i : Nat) (h : c.drops ≠ 0) :
    playLand isLand m c pl i = c := by
  unfold playLand mayLand; simp [h]

/-- 305.1/116.2a: not the active player's priority -> nothing. -/
theorem land_needs_active_priority (isLand m) (c : LS) (pl i : Nat)
    (h : c.ps.holder ≠ pl ∨ pl ≠ c.ps.active) : playLand isLand m c pl i = c := by
  unfold playLand mayLand; rcases h with h | h <;> simp [h]

/-- 305.1: never with a non-empty stack. -/
theorem land_stack_empty (isLand m) (c : LS) (pl i : Nat)
    (h : c.ps.s.stack.isEmpty = false) : playLand isLand m c pl i = c := by
  unfold playLand mayLand; simp [h]

/-- 116.2a: a land play never touches the stack, and the player keeps priority (116.3). -/
theorem land_no_stack (isLand m) (c : LS) (pl i : Nat) :
    (playLand isLand m c pl i).ps.s.stack = c.ps.s.stack ∧
    (playLand isLand m c pl i).ps.holder = c.ps.holder := by
  unfold playLand; split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

/-- Any land play either changes nothing or counts exactly one drop. -/
theorem land_counts (isLand m) (c : LS) (pl i : Nat) :
    playLand isLand m c pl i = c ∨ (playLand isLand m c pl i).drops = c.drops + 1 := by
  unfold playLand; split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- 400.7: the land enters as a fresh object, with exactly one zone event. -/
theorem toBf_event (g : Game) (o : GO) :
    (toBf g o).fresh = g.fresh + 1 ∧
    (toBf g o).evs = g.evs ++ [.zone o.p.id g.fresh o.zone .battlefield] := ⟨rfl, rfl⟩

/-- 305.2: the land-drop count starts over each turn (called by the turn loop at 500/502). -/
def newTurn (c : LS) (active : Nat) : LS :=
  { c with drops := 0, ps := { c.ps with active := active } }

theorem newTurn_drops (c : LS) (a : Nat) : (newTurn c a).drops = 0 := rfl

/-- After a new turn, the drop limit no longer blocks the active player. -/
theorem newTurn_allows (c : LS) (a : Nat) (m : Bool)
    (hh : c.ps.holder = a) (hs : c.ps.s.stack.isEmpty = true) (hm : m = true) :
    mayLand (newTurn c a) a m = true := by
  simp [mayLand, newTurn, hh, hs, hm]

end CR.Gm
