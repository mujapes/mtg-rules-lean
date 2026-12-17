import CR.Discover
import CR.FreeCast
/-!
# 702.85 Cascade, from the same pieces as discover (Dig.dig, the free-cast window)

* 702.85a "When you cast this spell": GameTrig.cascFires (part of every `fires`) triggers on the
  spell's own cast (it moves to the stack from another zone) once per cascade instance it has
  live (kwP6, Flag.cascade): 702.85b, multiple instances trigger separately. The stack key is
  (spell id, cascKey): never a spell, a printed trigger or a ward key.
* Resolution (GameValidAll.rulesC): the engine's cascade Dig.cascLoop: you = the spell's
  controller; N = its mana value (202.3e: card MV + X, X from its cast choices, last known if it
  left the stack); exile from the top until a nonland card with MV < N (the shared Dig.dig with
  stop rule Dig.cascHit); you may cast it without paying its mana cost if the RESULTING spell's
  MV is < N (702.85c, Rules.smv); a cast is a Game.fcast permission used in the free-cast window
  (FreeCast). All exiled cards not cast go to the bottom in a random order (EffI.bottom).
-/
namespace CR.Cascade
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Choice CR.Discover CR.Dig

/-! ## the trigger -/

/-- THEOREM (702.85b): when a spell is cast, every cascade instance it has gives its own waiting
trigger (n instances = n copies of its key), controlled by the spell's controller -/
theorem casc_each (g : Game) (a n : Nat) (fr : Zone) (hfr : fr ≠ .stack) (o : GO) (ho : o ∈ g.objs)
    (hz : o.zone = .stack) (hi : o.p.id = n) :
    (List.replicate (cascN g o) (⟨o.p.ctrl, (n, cascKey)⟩ : Waiting (Nat × Nat))).Sublist (cascFires g (.zone a n fr .stack)) := by
  have hf : (fr == Zone.stack) = false := by simpa using hfr
  simp only [cascFires, hf, Bool.false_eq_true, ite_false]
  have key : ∀ l : List GO, o ∈ l → (List.replicate (cascN g o) (⟨o.p.ctrl, (n, cascKey)⟩ : Waiting (Nat × Nat))).Sublist
      (l.flatMap fun o' => if (o'.zone == .stack && o'.p.id == n) = true then List.replicate (cascN g o') ⟨o'.p.ctrl, (o'.p.id, cascKey)⟩ else []) := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons x xs ih =>
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hl with rfl | h
      · simp only [hz, hi, beq_self_eq_true, Bool.and_self, ite_true]
        exact List.sublist_append_left _ _
      · exact (ih h).trans (List.sublist_append_right _ _)
  exact key g.objs ho

/-- THEOREM (702.85a): only a cast triggers it: a move within the stack (a copy, or the stack
reordered) never does -/
theorem casc_not_from_stack (g : Game) (a n : Nat) : cascFires g (.zone a n .stack .stack) = [] := by
  simp [cascFires]

/-- every cascade trigger is a cascade key of an object on the stack with that id -/
theorem casc_key (g : Game) (e : Event) (w : Waiting (Nat × Nat)) (hw : w ∈ cascFires g e) :
    isCasc w.ab = true ∧ ∃ o ∈ g.objs, o.zone = .stack ∧ o.p.id = w.ab.1 ∧ o.p.ctrl = w.ctrl := by
  unfold cascFires at hw; split at hw
  · split at hw
    · cases hw
    · obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
      split at hw
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [List.eq_of_mem_replicate hw]
        exact ⟨by simp [isCasc], o, ho, hc.1, rfl, rfl⟩
      · cases hw
  · cases hw

/-- THEOREM (603.2): cascade triggers are part of what the loop collects on every event -/
theorem casc_in_fires (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ cascFires (lookIn pre post e) e) : w ∈ fires abil pre post e := by
  unfold fires; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw))

/-- a cascade key is no spell, no ward trigger, no printed triggered or activated ability -/
theorem casc_key_kinds (x : Nat × Nat) (h : isCasc x = true) :
    isSpell x = false ∧ isWard x = false ∧ (∀ k, x.2 ≠ 2 * k + 2) ∧ (∀ k, k < wardN → x.2 ≠ 2 * k + 1) := by
  simp only [isCasc, beq_iff_eq, cascKey, wardN] at h
  refine ⟨by simp [isSpell, h], by simp [isWard, h, wardN], fun k => by omega, fun k hk => by simp [wardN] at hk; omega⟩

/-- THEOREM (702.85a): in the loop a cascade trigger resolves as the engine's cascade -/
theorem casc_resolves (s : FC) (R : Rules) (x : Nat × Nat) (h : isCasc x = true) :
    (rulesC s R).eff x = protectSiegeDefeat s.cc.c.ps.s (replaceLoopEffect s x (PlayerControl.routeChoices (cascLoop R s.cc.c.ps.s.g s.chs x.1))) := rulesC_casc s R x h

/-- THEOREM (702.85a, 202.3e): the spell's mana value read at resolution is its card MV plus X
times its {X} count (X from its cast choices), for you = its controller -/
theorem casc_spell (R : Rules) (g : Game) (chs) (sid : Nat) (o : GO) (ho : lastObj g (g.evs.length + 1) sid = some o) :
    cascLoop R g chs sid = cascE o.p.ctrl (cascKey + 1 + sid) cascKey
      (let x := (recordedCastX g sid).getD (((chs.lookup sid).map (·.2.1)).getD 0)
       if o.zone == .stack then manaValueWithX R g o x else R.mv o.p.name + R.xs o.p.name * x)
      R.isLand R.mv R.smv (g.objs.length + 1) := by
  simp [cascLoop, ho]

/-- the spell itself while on the stack is what lastObj finds -/
theorem lastObj_here (g : Game) (f sid : Nat) (o : GO) (ho : g.objs.find? (·.p.id == sid) = some o) :
    lastObj g (f + 1) sid = some o := by simp [lastObj, ho]

/-! ## the dig with cascade's stop rule -/

/-- THEOREM (702.85a): the stop rule: a nonland card with mana value LESS than N -/
theorem cascHit_iff (isLand : Nat → Bool) (mv : Nat → Nat) (N : Nat) (o : GO) :
    cascHit isLand mv N o = true ↔ isLand o.p.name = false ∧ mv o.p.name < N := by
  simp [cascHit]

/-- THEOREM (702.85a): cascading from a spell with mana value 0 never hits -/
theorem casc_zero_no_hit (isLand : Nat → Bool) (mv : Nat → Nat) (o : GO) : cascHit isLand mv 0 o = false := by
  simp [cascHit]

theorem casc_hit (pl k kb N : Nat) (isLand mv smv) (f : Nat) (g : Game) (h : topK (cascHit isLand mv N) pl g = 1) :
    (cascE pl k kb N isLand mv smv (f + 1)).run g =
      (cascTake pl k N smv [] g.fresh).run ((EffI.first (isZ .library pl) .exile).run g) :=
  gdig_hit pl kb _ _ f [] g h

theorem casc_miss (pl k kb N : Nat) (isLand mv smv) (f : Nat) (ms : List Nat) (g : Game)
    (h : topK (cascHit isLand mv N) pl g = 2) :
    (dig pl kb (cascHit isLand mv N) (cascTake pl k N smv) (f + 1) ms).run g =
      (dig pl kb (cascHit isLand mv N) (cascTake pl k N smv) f (ms ++ [g.fresh])).run ((EffI.first (isZ .library pl) .exile).run g) :=
  gdig_miss pl kb _ _ f ms g h

/-- THEOREM (702.85a): no hit before the library runs out: every exiled card goes to the bottom -/
theorem casc_empty (pl k kb N : Nat) (isLand mv smv) (f : Nat) (ms : List Nat) (g : Game)
    (h : topK (cascHit isLand mv N) pl g = 0) :
    (dig pl kb (cascHit isLand mv N) (cascTake pl k N smv) (f + 1) ms).run g = (Dig.backE pl ms []).run g :=
  gdig_empty pl kb _ _ f ms g h

/-- discover and cascade are the SAME dig, differing only in the stop rule and the take -/
theorem same_dig (pl k kb N : Nat) (isLand mv smv) (f : Nat) :
    discover pl k kb N isLand mv smv f = dig pl kb (hitC isLand mv N) (takeE pl k N smv) f [] ∧
    cascE pl k kb N isLand mv smv f = dig pl kb (cascHit isLand mv N) (cascTake pl k N smv) f [] := ⟨rfl, rfl⟩

/-! ## the take: cast for free or to the bottom -/

/-- THEOREM (702.85c): the free cast needs the RESULTING spell's MV < N; otherwise the hit goes
to the bottom with the misses whatever the pick -/
theorem casc_too_big (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) (g : Game) (hb : N ≤ smv g h) :
    (cascTake pl k N smv ms h).run g = (Dig.backE pl (ms ++ [h]) []).run g := by
  have hp : pickC g pl k false 1 2 (fun g i => i != 0 || decide (smv g h < N)) = 1 := by
    obtain ⟨hl, hf⟩ := pick_feasible g pl k 1 2 (fun g i => i != 0 || decide (smv g h < N)) ⟨1, by omega, rfl⟩
    have h2 : ¬ smv g h < N := by omega
    revert hl hf; generalize pickC g pl k false 1 2 _ = i; intro hl hf
    simp only [h2, decide_false, Bool.or_false, bne_iff_ne, ne_eq] at hf; omega
  simp only [cascTake, EffI.run, hp]; rfl

/-- THEOREM (702.85a): with the resulting spell's MV < N, a pick of "cast" grants the free cast
(fallback: the library bottom) and the misses go to the bottom now -/
theorem casc_cast (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) (g : Game)
    (hb : smv g h < N) (hp : g.picks (pl, k) = 0) :
    (cascTake pl k N smv ms h).run g = (Dig.backE pl ms []).run { g with fcast := g.fcast ++ [(pl, h, some .library)] } := by
  have : pickC g pl k false 1 2 (fun g i => i != 0 || decide (smv g h < N)) = 0 := by
    rw [pick_kept g pl k 1 2 false _ (by omega) (.inr (by simp [hp, hb]))]; exact hp
  simp only [cascTake, EffI.run, this]; rfl

/-- THEOREM (702.85a): declining puts the hit to the bottom with the misses -/
theorem casc_decline (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) (g : Game)
    (hp : g.picks (pl, k) = 1) :
    (cascTake pl k N smv ms h).run g = (Dig.backE pl (ms ++ [h]) []).run g := by
  have : pickC g pl k false 1 2 (fun g i => i != 0 || decide (smv g h < N)) = 1 := by
    rw [pick_kept g pl k 1 2 false _ (by omega) (.inr (by simp [hp]))]; exact hp
  simp only [cascTake, EffI.run, this]; rfl

/-- THEOREM (702.85a, 401.4): putting the cards on the bottom only reorders the objects -/
theorem casc_bottom_same (pl : Nat) (q : GO → Bool) (g : Game) (hidden : NoPublicLibrary g) :
    ((EffI.bottom pl q).run g).objs.Perm g.objs := by
  change (commitReorder g _ _).objs.Perm g.objs
  rw [commitReorder_private _ _ _ (botObjs_perm _ _ _) hidden]
  exact botObjs_perm g pl _

/-- THEOREM (608.2g): a granted cascade card not cast goes to its library's bottom (end of the
object list) when the window closes, if it is still where it was -/
theorem casc_fallback_bottom (g : Game) (pl h : Nat) (o : GO)
    (ho : g.objs.find? (fun o => o.p.id == h && o.zone != .stack && (o.zone != .battlefield && o.zone != .phased)) = some o)
    (free : paidResolutionFallback g pl o.p.id = false) :
    dropOne g (pl, h, some .library) = moveTo g o .library ∧
      ∃ rest, (moveTo g o .library).objs = rest ++ [{ o with zone := .library, p := ({ o.p with id := g.fresh, ctrl := zctl o .library, ts := g.fresh }).reborn }] := by
  refine ⟨by simp [dropOne, ho, castFallback, free], _, rfl⟩

/-- whole game: cascade is an EffI -/
theorem cascade_valid (pl k kb N : Nat) (isLand mv smv) (fuel : Nat) (g : Game) (h : Valid12 g) :
    Valid12 ((cascE pl k kb N isLand mv smv fuel).run g) := EffI.valid _ g h

end CR.Cascade
