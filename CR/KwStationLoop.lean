import CR.KwAddLoop
/-!
# 702.183 tiered, 702.184 station on the loop (R29)

* 702.183a tiered: "choose one; as an additional cost, pay the cost of that mode": spree's machinery
  (CR/KwAddLoop: modes = additional-cost indices read by effMX) with exactly one mode chosen:
  tieredOK, tiered_run (the one chosen part), tiered_spree_ok (a tiered choice is a spree choice).
* 702.184a station: "tap another untapped creature you control: put charge counters on this
  permanent equal to the tapped creature's power; activate only as a sorcery". The cost is the loop's
  crew-shaped cost with threshold 0 (crewOK: other, untapped, creature, you control) at sorcery speed
  (`stationAb`): station_not_self, station_sorcery; the effect reads the tapped creature's power as it
  resolves (608.2h: current value) through EffI.look and puts that many counters of the charge kind
  on the source (`stationE`): station_run, station_zero (power 0: nothing, 122.1 a zero count puts no
  counters). "Another creature" (exactly one) and the effect knowing WHICH creature was tapped are
  GAPS 338 (crewOK allows several; the activation's tapped list is not handed to the effect).
  702.184b station cards (722): layout, no separate statement here. 702.184c: a static ability using
  another characteristic = a different `r` in stationE (stationBy), station_by_run.
-/
namespace CR.KwStationLoop
open CR CR.Gm CR.GameValid CR.GameValidAll CR.KwAddLoop

/-- 702.183a: exactly one mode -/
def tieredOK (adds : List Nat) : Bool := adds.length == 1

theorem tiered_spree_ok (adds : List Nat) (h : tieredOK adds = true) : spreeOK adds = true := by
  cases adds <;> simp_all [tieredOK, spreeOK]

/-- THEOREM (702.183a): a tiered spell with mode i chosen does exactly part i -/
theorem tiered_run (parts : List EffI) (i : Nat) (e : EffI) (hi : parts[i]? = some e) (g : Game) :
    (spreeE parts [i]).run g = e.run g :=
  by
    have hl : i < parts.length := by
      rcases Nat.lt_or_ge i parts.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hi; cases hi
    have hf : ∀ n, i < n → (List.range n).filter (fun j => [i].contains j) = [i] := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.filter_append]
        rcases Nat.lt_or_ge i m with h | h
        · rw [ih h]; simp; omega
        · have : i = m := by omega
          subst this
          have h0 : (List.range i).filter (fun j => [i].contains j) = [] := by
            rw [List.filter_eq_nil_iff]; intro a ha; simp at ha ⊢; omega
          rw [h0]; simp
    rw [spree_run]; unfold spreeParts; rw [hf _ hl]; simp [hi]

/-- 702.184a: the station cost: tap another untapped creature you control (crew-shaped, threshold
0), activate only as a sorcery -/
def stationAb (m : Cost) : Ab := { mana := m, crew := some 0, sorc := true }

theorem station_not_self (abil md) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (m : Cost)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some (stationAb m))
    (hs : src ∈ cs) : activate abil md c pl src k cs = c :=
  CardTypes.crew_not_self abil md c pl src k cs o _ 0 hf hc ha rfl hs

theorem station_sorcery (abil md) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (m : Cost)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some (stationAb m))
    (ht : (md && (seatAllowed c.ps.s.g c.ps.active pl) && c.ps.s.stack.isEmpty) = false) : activate abil md c pl src k cs = c := by
  have hb : mayCast ((stationAb m).sorc || (stationAb m).loy.isSome) md (seatAllowed c.ps.s.g c.ps.active pl) c.ps.s.stack.isEmpty = false := by
    simp only [stationAb, mayCast, Bool.true_or, Bool.not_true, Bool.false_or]; exact ht
  unfold activate actBf
  split
  · rfl
  · rw [hf]; dsimp only; rw [if_neg (show ¬ (o.p.ctrl ≠ pl) from fun h => h hc)]; rw [ha]; dsimp only; rw [if_pos (by simp [hb])]

/-- 702.184c: the effect with the number read by r from the tapped creature t (power by default) -/
def stationBy (r : Game → Nat → Nat) (src t ck : Nat) : EffI := .look (fun g => r g t) (fun n => .prims src [.ctr src ck n])

/-- 702.184a: charge counters (kind ck) equal to t's power as the ability resolves -/
def stationE (src t ck : Nat) : EffI := stationBy powOf src t ck

theorem station_by_run (r : Game → Nat → Nat) (src t ck : Nat) (g : Game) :
    (stationBy r src t ck).run g = prim src g (.ctr src ck (r g t)) := by
  simp [stationBy, EffI.run, runPrims]

/-- THEOREM (702.184a, 608.2h): station puts exactly (power of t now) counters of the charge kind on
the source (when present) -/
theorem station_run (src t ck : Nat) (g : Game) :
    (stationE src t ck).run g = prim src g (.ctr src ck (powOf g t)) := station_by_run _ _ _ _ _

/-- power 0 (or the creature gone, 0): nothing happens -/
theorem station_zero (src t ck : Nat) (g : Game) (h : powOf g t = 0) : (stationE src t ck).run g = g := by
  rw [station_run, h]; simp [prim]

end CR.KwStationLoop
