import CR.Evidence
/-!
# 702.122 crew N: "Tap any number of untapped creatures you control with total power N or
greater: this becomes an artifact creature until end of turn." (cost 118 + activated 602)
A creature can crew even if summoning sick (tapping for a cost other than {T} is allowed, 302.6).
Same arithmetic as collect evidence (Evid): a distinct subset with total ≥ N.
702.171 saddle is the same with "sorcery speed".
-/
namespace CR.Crew

def ok (pow : Nat → Nat) (untapped chosen : List Nat) (n : Nat) : Prop := CR.Evid.ok pow untapped chosen n

theorem crew_impossible (pow : Nat → Nat) (u c : List Nat) (n : Nat) (hu : u.Nodup) (h : CR.Evid.total pow u < n) :
    ¬ ok pow u c n := CR.Evid.impossible pow u c n hu h

theorem crew_all (pow : Nat → Nat) (u : List Nat) (n : Nat) (hu : u.Nodup) (h : n ≤ CR.Evid.total pow u) :
    ok pow u u n := CR.Evid.possible_whole pow u n hu h

/-- crew 0 can be paid by tapping nothing -/
theorem crew_zero (pow : Nat → Nat) (u : List Nat) : ok pow u [] 0 := CR.Evid.zero_free pow u
end CR.Crew
