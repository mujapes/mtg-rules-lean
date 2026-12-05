/-!
# 702.22 banding (core of it: bands, shared blocks, who assigns damage)
* 22c a band = attackers with banding + at most ONE attacker without banding
* 22d all in a band attack the same target
* 22h/i a blocker blocking one member blocks every member of its band
* 22j a blocked attacker whose blockers include a bander: the DEFENDING player assigns its damage
* 22k a blocker blocking a bander: the ACTIVE player assigns its damage
-/
namespace CR.Band

def bandOK (banding : Nat → Bool) (band : List Nat) : Bool := (band.filter (!banding ·)).length ≤ 1

/-- 22h: blocks extend to the whole band (blocker, attacker) -/
def extend (bands : List (List Nat)) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  blocks.flatMap fun (b, a) => match bands.find? (·.contains a) with
    | some band => band.map (b, ·)
    | none => [(b, a)]

theorem extend_band (bands : List (List Nat)) (blocks : List (Nat × Nat)) (b a a' : Nat) (band : List Nat)
    (hblk : (b, a) ∈ blocks) (hf : bands.find? (·.contains a) = some band) (ha' : a' ∈ band) : (b, a') ∈ extend bands blocks := by
  simp only [extend, List.mem_flatMap]; exact ⟨(b, a), hblk, by simp only [hf]; exact List.mem_map.mpr ⟨a', ha', rfl⟩⟩

theorem extend_keeps (bands : List (List Nat)) (blocks : List (Nat × Nat)) (b a : Nat) (hblk : (b, a) ∈ blocks) :
    (b, a) ∈ extend bands blocks := by
  simp only [extend, List.mem_flatMap]; refine ⟨(b, a), hblk, ?_⟩
  split
  · rename_i band hf; have := List.find?_some hf; simp at this; simpa using this
  · simp

inductive Who where | active | defending
deriving DecidableEq

/-- who assigns an attacker's damage (22j) -/
def attackerAssigner (blockersHaveBanding : Bool) : Who := if blockersHaveBanding then .defending else .active
/-- who assigns a blocker's damage (22k) -/
def blockerAssigner (blockingABander : Bool) : Who := if blockingABander then .active else .defending

theorem normal_assigners : attackerAssigner false = .active ∧ blockerAssigner false = .defending := ⟨rfl, rfl⟩
theorem band_flips : attackerAssigner true = .defending ∧ blockerAssigner true = .active := ⟨rfl, rfl⟩

theorem one_nonbander (banding : Nat → Bool) (band : List Nat) (h : bandOK banding band = true)
    (x y : Nat) (hx : x ∈ band) (hy : y ∈ band) (hxn : banding x = false) (hyn : banding y = false) (hne : x ≠ y) : False := by
  simp [bandOK] at h
  have hx' : x ∈ band.filter (!banding ·) := by simp [hx, hxn]
  have hy' : y ∈ band.filter (!banding ·) := by simp [hy, hyn]
  match hl : band.filter (!banding ·), h with
  | [], _ => simp [hl] at hx'
  | [z], _ => simp [hl] at hx' hy'; exact hne (hx'.trans hy'.symm)
  | _ :: _ :: _, h => simp [hl] at h
end CR.Band
