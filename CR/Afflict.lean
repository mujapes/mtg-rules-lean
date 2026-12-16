import CR.Keywords
import CR.SeatOK

/-!
# 702.130 Afflict

Done by Codex (GAPS 305). Afflict N matches the single-creature becomes-blocked
event (509.3c). At resolution it uses the attacking creature's defending player
(508.5), including the combat state's recorded defender for a removed attacker in shared combat.
Register each instance as a separate trigger and use its source ID in the effect.
-/
namespace CR.Afflict
open CR.Gm CR.GameValid CR.GameValidStack CR.SeatOK

def pat : GPat := fun o ev => match ev with
  | .becomesBlocked a => a == o.p.id
  | _ => false

def eff (seats : Nat) (combat : CC) (src n : Nat) : EffI :=
  .prims src ((defendingRef combat src).toList.filterMap fun pl =>
    if pl < seats then some (.life pl (-(n : Int))) else none)

theorem triggers_self (o : GO) : pat o (.becomesBlocked o.p.id) = true := by
  simp [pat]

theorem other_quiet (o : GO) (a : Nat) (h : a ≠ o.p.id) :
    pat o (.becomesBlocked a) = false := by
  simp [pat, h]

theorem per_pair_quiet (o : GO) (b a : Nat) : pat o (.blocks b a) = false := rfl

/-- 509.3c: a new block pair produces the summary event if the attacker had no blocker. -/
theorem blocked_event (old new : List (Nat × Nat)) (b a : Nat) (h : (b, a) ∈ new)
    (fresh : ∀ p ∈ old, p.2 ≠ a) : CR.Event.becomesBlocked a ∈ blockEvs old new := by
  have hOld : (b, a) ∉ old := fun hp => fresh _ hp rfl
  have hNew : (b, a) ∈ new.eraseDups.filter (fun p => !old.contains p) := by
    simp [h, hOld]
  have hAny : old.any (fun p => p.2 == a) = false := by
    simp [List.any_eq_false]; intro x y hxy; exact fresh (x, y) hxy
  unfold blockEvs
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨a, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨(b, a), hNew, rfl⟩), by simp [hAny]⟩, rfl⟩

/-- 603.2: the declaration events feed each registered afflict instance into the waiting list. -/
theorem collected (abil : GO → List GPat) (pre post : Game) (o : GO) (k b : Nat)
    (old new : List (Nat × Nat)) (ho : o ∈ post.objs) (hb : onBf o = true)
    (hk : (abil o)[k]? = some pat) (h : (b, o.p.id) ∈ new)
    (fresh : ∀ p ∈ old, p.2 ≠ o.p.id) (hth : trigHas post o k = true) :
    ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ collect abil pre post (blockEvs old new) := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hk
  apply List.mem_flatMap.mpr
  refine ⟨.becomesBlocked o.p.id, blocked_event old new b _ h fresh, ?_⟩
  simp only [fires, lookIn, looksBack, Bool.false_eq_true, ite_false]
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨o, ho, ?_⟩
  simp only [sourceFires, hasAbil, hb, Bool.true_or, self_blocks_summary_in_range, Bool.and_true, ite_true]
  exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hlt, by simp [hk, triggers_self, hth]⟩)

/-- 702.130a: the instruction is life loss for the relevant seat. -/
theorem loses_life (seats : Nat) (combat : CC) (g : Game) (src n pl : Nat)
    (hd : defendingRef combat src = some pl) (hp : pl < seats) (hl : liveP g pl = true) :
    ((eff seats combat src n).run g).pls = (CR.Gm.setLife g pl (-(n : Int))).pls := by
  by_cases hz : n = 0
  · subst n
    simp [eff, hd, hp, EffI.run, runPrims, prim, CR.Gm.setLife]
    change g.pls = g.pls.modify pl id
    exact (List.modify_id pl g.pls).symm
  · simp [eff, hd, hp, hl, EffI.run, runPrims, prim, hz]

/-- The generic life-loss effect satisfies the whole-game seat invariant. -/
theorem seat_safe (seats : Nat) (combat : CC) (src n : Nat) :
    (eff seats combat src n).seatOK seats := by
  unfold eff
  cases hd : defendingRef combat src with
  | none => simp [EffI.seatOK]
  | some pl =>
    by_cases hp : pl < seats <;> simp [EffI.seatOK]

theorem instances (k : Nat) : (kwPats (List.replicate k (.trig pat))).length = k :=
  kwPats_replicate pat k

end CR.Afflict
