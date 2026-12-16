/-!
# 508.1d / 509.1c requirements: obey as many as possible without breaking a restriction
General over any declaration type D: `legal` = restrictions (508.1c), `reqs` = requirements,
`cands` = every declaration the player could make. A choice is OK if legal and no legal
candidate obeys more requirements. Goad, "attacks each combat if able", "must be blocked"... are data.
-/
namespace CR.Req

def count {D : Type} (reqs : List (D → Bool)) (d : D) : Nat := (reqs.filter (· d)).length

def maxOK {D : Type} (legal : D → Bool) (reqs : List (D → Bool)) (cands : List D) (d : D) : Bool :=
  let score := count reqs d
  legal d && cands.all fun c => !legal c || count reqs c ≤ score

theorem count_le {D : Type} (reqs : List (D → Bool)) (d : D) : count reqs d ≤ reqs.length :=
  List.length_filter_le _ _

/-- if some legal candidate obeys every requirement, any OK choice obeys every requirement -/
theorem all_if_possible {D : Type} (legal : D → Bool) (reqs : List (D → Bool)) (cands : List D) (d c : D)
    (hd : maxOK legal reqs cands d = true) (hc : c ∈ cands) (hl : legal c = true) (hall : count reqs c = reqs.length) :
    count reqs d = reqs.length := by
  simp only [maxOK, Bool.and_eq_true, List.all_eq_true] at hd
  have := hd.2 c hc; simp [hl] at this
  have := count_le reqs d; omega

/-- restrictions win: an OK choice is always legal (508.1d never forces an illegal attack) -/
theorem ok_legal {D : Type} (legal : D → Bool) (reqs : List (D → Bool)) (cands : List D) (d : D)
    (h : maxOK legal reqs cands d = true) : legal d = true := by
  simp [maxOK] at h; exact h.1

/-- no requirements: every legal choice is OK -/
theorem no_reqs {D : Type} (legal : D → Bool) (cands : List D) (d : D) : maxOK legal [] cands d = legal d := by
  simp [maxOK, count]
end CR.Req
