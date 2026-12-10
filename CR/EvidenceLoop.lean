import CR.ForageLoop
/-!
# 701.59 collect evidence on the real game (R24; connects the standalone CR/Evidence)

* 701.59a collect evidence N: exile any number of cards from your graveyard with total mana value
          N or greater: the choice is read off the real graveyard (`ForageLoop.gyOf`), the mana
          value is card data (`mv`, by object id), the exile is the loop's `EffI.move _ .exile`
          one card after another (`evidenceE`)
* 701.59b a player whose whole graveyard has total mana value below N can't choose to collect
          evidence (evidence_impossible)
* 701.59a the whole graveyard is always a legal choice when it reaches N (evidence_whole)
-/
namespace CR.EvidenceLoop
open CR CR.Gm CR.GameValid CR.Evid CR.ForageLoop

def evidenceOK (mv : Nat → Nat) (g : Game) (pl n : Nat) (chosen : List Nat) : Prop := ok mv (gyOf g pl) chosen n

def evidenceE (chosen : List Nat) : EffI := chosen.foldr (fun c e => .seq (.move c .exile) e) (.prims 0 [])

/-- 701.59b: not enough mana value in the whole graveyard: no choice works -/
theorem evidence_impossible (mv : Nat → Nat) (g : Game) (pl n : Nat) (chosen : List Nat)
    (hd : (gyOf g pl).Nodup) (h : total mv (gyOf g pl) < n) : ¬ evidenceOK mv g pl n chosen :=
  impossible mv _ chosen n hd h

/-- 701.59a: enough in the whole graveyard: exiling all of it is a legal choice -/
theorem evidence_whole (mv : Nat → Nat) (g : Game) (pl n : Nat) (hd : (gyOf g pl).Nodup)
    (h : n ≤ total mv (gyOf g pl)) : evidenceOK mv g pl n (gyOf g pl) :=
  possible_whole mv _ n hd h

/-- collecting evidence 0 is always possible (exile nothing) -/
theorem evidence_zero (mv : Nat → Nat) (g : Game) (pl : Nat) : evidenceOK mv g pl 0 [] :=
  ⟨List.nodup_nil, List.nil_subset _, Nat.zero_le _⟩

/-- the chosen cards are exiled one at a time, in the chosen order -/
theorem evidence_run_cons (c : Nat) (cs : List Nat) (g : Game) :
    (evidenceE (c :: cs)).run g = (evidenceE cs).run ((EffI.move c .exile).run g) := rfl

theorem evidence_run_nil (g : Game) : (evidenceE []).run g = g := rfl

end CR.EvidenceLoop
