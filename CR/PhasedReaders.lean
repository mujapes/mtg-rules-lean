import CR.PhasingLoop
import CR.GameAttack
/-!
# 702.26b on every reader of the loop (R32, GAPS 318)

R32 hub: a phased-out permanent has the status `Zone.phased` (CR/Phasing.phz; same object, same id,
702.26d no zone change in the rules' sense, no zone event, owner/controller/counters/damage/tapped/
attachment kept). `rmPh g` is the game with every phased-out permanent REMOVED. For each reader of
the loop: the result on `g` equals the result on `rmPh g`, i.e. the reader treats phased-out
permanents as though they do not exist (702.26b).

Theorems (all states):
* bf_filter_rm: the general form: any battlefield filter (onBf + any further condition) of the game
  is the same with phased-out permanents removed. Every reader below is an instance.
* attack_rm (508.1a: creatures able to attack), findBf_rm (608.2b/115: finding a permanent by id
  on the battlefield, as targeting/legality on resolution and combat damage do),
  sba_rm (704: the battlefield and players SBAs read),
  ctlCount_rm ("controls" counts: permanents pl controls with any property), fires_rm (603.2:
  triggered abilities of permanents on one event: the permanents' part), hasAbil_phased (a phased-out
  permanent has no abilities that trigger), untap_phased (502.3: not untapped).
* phaseIn_back (702.26c): a phased-out permanent that phases in is on the battlefield again, the same
  object (same id and characteristics: 702.26d/f counters, damage, tapped state, attachment stay).
* token_stays (702.26d): a phased-out token still exists through state-based actions (704.5d does
  not apply: ceases is false).
-/
namespace CR.PhasedReaders
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- the game with phased-out permanents removed -/
def rmPh (g : Game) : Game := { g with objs := g.objs.filter fun o => o.zone != .phased }

/-! ## three list facts: a reader that ignores phased-out objects gives the same result without them -/

theorem filter_rm (P : GO → Bool) (hP : ∀ o, o.zone = .phased → P o = false) :
    ∀ l : List GO, (l.filter fun o => o.zone != .phased).filter P = l.filter P
  | [] => rfl
  | o :: l => by
    by_cases h : o.zone = .phased
    · simp [List.filter_cons, h, hP o h, filter_rm P hP l]
    · simp [List.filter_cons, h, filter_rm P hP l]

theorem find_rm (P : GO → Bool) (hP : ∀ o, o.zone = .phased → P o = false) :
    ∀ l : List GO, (l.filter fun o => o.zone != .phased).find? P = l.find? P
  | [] => rfl
  | o :: l => by
    by_cases h : o.zone = .phased
    · simp [List.filter_cons, h, hP o h, find_rm P hP l]
    · by_cases hp : P o = true <;> simp [List.filter_cons, h, hp, List.find?_cons, find_rm P hP l]

theorem flatMap_rm {α : Type} (F : GO → List α) (hF : ∀ o, o.zone = .phased → F o = []) :
    ∀ l : List GO, (l.filter fun o => o.zone != .phased).flatMap F = l.flatMap F
  | [] => rfl
  | o :: l => by
    by_cases h : o.zone = .phased
    · simp [List.filter_cons, h, hF o h, flatMap_rm F hF l]
    · simp [List.filter_cons, h, flatMap_rm F hF l]

theorem onBf_ph (o : GO) (h : o.zone = .phased) : onBf o = false := by simp [onBf, h]

/-- THEOREM (702.26b, general): a battlefield filter is the same without phased-out permanents -/
theorem bf_filter_rm (g : Game) (q : GO → Bool) :
    (rmPh g).objs.filter (fun o => onBf o && q o) = g.objs.filter (fun o => onBf o && q o) :=
  filter_rm _ (fun o h => by simp [onBf_ph o h]) g.objs

/-- THEOREM (702.26b, 508.1a): the creatures able to attack are computed as if phased-out ones did not exist -/
theorem attack_rm (g : Game) (ap : Nat) : eligible (rmPh g) ap = eligible g ap := by
  unfold eligible; simp only [rmPh]; rw [filter_rm _ (fun o h => by simp [onBf_ph o h])]

/-- THEOREM (702.26b): finding a permanent on the battlefield by id (targets, legality on resolution, damage) -/
theorem findBf_rm (g : Game) (t : Nat) : findBf (rmPh g) t = findBf g t := by
  unfold findBf; simp only [rmPh]; rw [find_rm _ (fun o h => by simp [onBf_ph o h])]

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
/-- THEOREM (702.26b, 704): the battlefield and players state-based actions look at -/
theorem sba_rm (g : Game) : (bfView (rmPh g)).bf = (bfView g).bf ∧ (bfView (rmPh g)).pls = (bfView g).pls := by
  refine ⟨?_, plView_congr rfl rfl rfl⟩; simp only [bfView, rmPh]; rw [filter_rm _ (fun o h => onBf_ph o h)]

/-- "permanents pl controls with property q" -/
def ctlCount (g : Game) (pl : Nat) (q : GO → Bool) : Nat := (g.objs.filter fun o => onBf o && (o.p.ctrl == pl && q o)).length

/-- THEOREM (702.26b/d: "not under its controller's control while phased out"): counts of what a player controls -/
theorem ctlCount_rm (g : Game) (pl : Nat) (q : GO → Bool) : ctlCount (rmPh g) pl q = ctlCount g pl q := by
  unfold ctlCount; rw [bf_filter_rm g (fun o => o.p.ctrl == pl && q o)]

/-- THEOREM (702.26b, 603.2): a phased-out permanent has no abilities that trigger -/
theorem hasAbil_phased (g : Game) (o : GO) (h : o.zone = .phased) : hasAbil g o = false := by
  simp [hasAbil, onBf_ph o h]

/-- the permanents' part of trigger collection on one event -/
def firesP (abil : GO → List GPat) (g : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  g.objs.flatMap fun o =>
    if hasAbil g o then
      (List.range (abil o).length).filterMap fun k =>
        match (abil o)[k]? with
        | some p => if p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
        | none => none
    else []

theorem fires_split (abil) (pre post : Game) (e : Event) :
    fires abil pre post e = firesP abil (lookIn pre post e) e ++ (wardFires (lookIn pre post e) e ++ cascFires (lookIn pre post e) e) := rfl

/-- THEOREM (702.26b, 603.2): the triggered abilities of permanents on an event are the same with
phased-out permanents removed (in the state the event is looked at, 603.10) -/
theorem fires_rm (abil) (g : Game) (e : Event) : firesP abil (rmPh g) e = firesP abil g e := by
  show (g.objs.filter fun o => o.zone != .phased).flatMap _ = g.objs.flatMap _
  exact flatMap_rm _ (fun o h => by simp [hasAbil_phased (rmPh g) o h]) g.objs

/-- THEOREM (702.26b, 502.3): a phased-out permanent is not untapped -/
theorem untap_phased (ap : Nat) (o : GO) (h : o.zone = .phased) : untapGO ap o = o := by
  simp [untapGO, onBf_ph o h]

/-- THEOREM (702.26d): a phased-out token or copy continues to exist (704.5d/e do not apply) -/
theorem token_stays (o : GO) (h : o.zone = .phased) : ceases o = false := by
  simp [ceases, h]

/-- THEOREM (702.26c/d/f): a phased-out permanent that phases in is on the battlefield again as the
same object: same id and characteristics (counters, damage, tapped state, attachment kept), owner, token -/
theorem phaseIn_back (g : Game) (ids : List Nat) (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .phased) (hi : o.p.id ∈ ids) :
    ∃ o' ∈ (phaseIn g ids).objs, o'.p = o.p ∧ o'.zone = .battlefield ∧ o'.owner = o.owner ∧ o'.token = o.token := by
  refine ⟨phz (ids ++ ids.flatMap (attachedOut g)) .battlefield o, List.mem_map_of_mem ho, by simp, ?_, by simp, by simp⟩
  have hc : (ids ++ ids.flatMap (attachedOut g)).contains o.p.id = true := List.contains_iff_mem.mpr (List.mem_append_left _ hi)
  unfold phz; rw [if_pos (by rw [hc]; simp [hz])]

end CR.PhasedReaders
