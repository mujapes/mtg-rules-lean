/-!
# GAP 202 (702.94a): miracle only for the FIRST card a player draws this turn (per-turn count).
# GAP 203 (702.95a-c): soulbond pair: symmetric; ends when either leaves, stops being a creature,
or changes controller.
# GAP 204 (702.96a): overload = mechanical text substitution target -> each.
# GAP 205 (702.97a): scavenge reads power of the exiled card as the cost was paid (snapshot).
# GAP 206 (702.99c): cipher link survives control change/type change; ends only on a zone change.
-/
namespace CR.KwRecords9

-- 202
def miracleOK (drawsThisTurnBefore : Nat) : Bool := drawsThisTurnBefore == 0
theorem miracle_second_no (k : Nat) : miracleOK (k + 1) = false := by simp [miracleOK]

-- 203
structure P where
  id : Nat
  creature : Bool
  ctrl : Nat
  onBf : Bool
def paired (a b : P) : Bool := a.onBf && b.onBf && a.creature && b.creature && a.ctrl == b.ctrl
theorem pair_symm (a b : P) : paired a b = paired b a := by
  simp only [paired]; cases a.onBf <;> cases b.onBf <;> cases a.creature <;> cases b.creature <;> simp; exact Bool.eq_iff_iff.mpr ⟨fun h => by simp_all, fun h => by simp_all⟩
theorem pair_ctrl_breaks (a b : P) (h : a.ctrl ≠ b.ctrl) : paired a b = false := by simp [paired, h]

-- 204: text tokens
inductive Tok | target | each | w (s : String) deriving DecidableEq
def overload (t : List Tok) : List Tok := t.map fun x => if x = .target then .each else x
theorem overload_no_target (t : List Tok) : Tok.target ∉ overload t := by
  simp [overload]; intro x _; split <;> simp_all
theorem overload_len (t : List Tok) : (overload t).length = t.length := by simp [overload]

-- 205
def scavengeAmt (powerAtPay _powerLater : Nat) : Nat := powerAtPay

-- 206: link persists unless a zone-change counter moved
def cipherLinked (zcCardAtEncode zcCard zcCreatureAtEncode zcCreature : Nat) : Bool :=
  zcCardAtEncode == zcCard && zcCreatureAtEncode == zcCreature
theorem cipher_survives (a b : Nat) : cipherLinked a a b b = true := by simp [cipherLinked]
theorem cipher_zone_breaks (a b c : Nat) (h : a ≠ c) : cipherLinked a c b b = false := by simp [cipherLinked, h]

end CR.KwRecords9
