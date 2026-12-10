import CR.SBAP2
import CR.ObjectWords
/-!
# 201 Name, on the object data of the game (SB.Perm.name) (R19)

The game stores a name as a number (`Perm.name`), the Oracle (English) name's code: 201.2 is
the encoding itself, the printed language never enters the state. Code 0 is "no name"
(face-down 708.2, emblems 114.3).

* 201.2a  same name: both have a name and the names agree (`sameName`); a nameless object has the
          same name as nothing, not even another nameless one (nameless_none)
* 201.2b/c different names: each has a name, no two share it (`diffNames`, `diffFrom`)
* 201.3a  interchangeable names: a canonical code `ix` per name; with ix = id, the plain rule
          (sameNameI_id)
* 201.4/201.4g choosing a card name: a name of a card in the Oracle reference (`oracle`), never a
          token-only name; choosing an interchangeable name chooses all of them (chosen_all)
* 201.5   "this object" by name means the object itself: an effect keyed by the object's id is
          unchanged by a name change (byId_rename)
* 400.7   a zone change keeps the name (reborn_name)
-/
namespace CR.CardName
open CR CR.Gm

/-- 201.2a: two names are the same name: both present and equal -/
def sameName (a b : Nat) : Bool := a != 0 && a == b

theorem nameless_none (b : Nat) : sameName 0 b = false := by simp [sameName]
theorem nameless_none' (a : Nat) : sameName a 0 = false := by
  unfold sameName; by_cases h : a = 0 <;> simp [h]

theorem sameName_symm (a b : Nat) : sameName a b = sameName b a := by
  unfold sameName; by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun e => h e.symm
    have h1 : (a == b) = false := by simpa using h
    have h2 : (b == a) = false := by simpa using h'
    simp [h1, h2]

theorem sameName_trans (a b c : Nat) (h1 : sameName a b = true) (h2 : sameName b c = true) :
    sameName a c = true := by
  simp only [sameName, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at *
  exact ⟨h1.1, h1.2.trans h2.2⟩

/-- 201.2b: a group has different names: each has a name and no two share one -/
def diffNames (ns : List Nat) : Bool := !ns.contains 0 && decide ns.Nodup

/-- 201.2b: one nameless member spoils it -/
theorem diffNames_nameless (ns : List Nat) (h : 0 ∈ ns) : diffNames ns = false := by
  simp [diffNames, h]

/-- 201.2c: object a has a different name than the group: a has a name, none of them shares it
(the others may be nameless) -/
def diffFrom (a : Nat) (ns : List Nat) : Bool := a != 0 && !ns.contains a

theorem diffFrom_nameless (ns : List Nat) : diffFrom 0 ns = false := by simp [diffFrom]

theorem diffFrom_others_nameless (a : Nat) (ha : a ≠ 0) (n : Nat) :
    diffFrom a (List.replicate n 0) = true := by
  simp [diffFrom, ha, List.mem_replicate]

/-- 201.3a: same name up to interchangeable names (ix maps a name to its canonical code; 0 stays 0) -/
def sameNameI (ix : Nat → Nat) (a b : Nat) : Bool := sameName (ix a) (ix b)

theorem sameNameI_id (a b : Nat) : sameNameI id a b = sameName a b := rfl

/-- interchangeable names are the same name -/
theorem interchangeable (ix : Nat → Nat) (a b : Nat) (h : ix a = ix b) (hn : ix a ≠ 0) :
    sameNameI ix a b = true := by
  have hb : ix b ≠ 0 := h ▸ hn
  simp [sameNameI, sameName, h, hb]

/-- 201.4: a name may be chosen iff it is the name of a card in the Oracle reference
(`oracle`); token-only names are not in it -/
def chooseOK (oracle : Nat → Bool) (n : Nat) : Bool := n != 0 && oracle n

theorem token_name_refused (oracle : Nat → Bool) (n : Nat) (h : oracle n = false) : chooseOK oracle n = false := by
  simp [chooseOK, h]

/-- 201.4g: choosing n chooses every name interchangeable with it -/
def chosen (ix : Nat → Nat) (n m : Nat) : Bool := sameNameI ix n m

theorem chosen_all (ix : Nat → Nat) (n m : Nat) (h : ix n = ix m) (hn : ix n ≠ 0) : chosen ix n m = true :=
  interchangeable ix n m h hn

/-- 201.5: what an object's text calls "this" is its id: changing its name does not move it -/
def byId (objs : List GO) (self : Nat) : Option GO := objs.find? (fun o : GO => o.p.id == self)

def rename (n : Nat) (o : GO) : GO := { o with p := { o.p with name := n } }

theorem byId_rename (objs : List GO) (self n : Nat) :
    (byId (objs.map (rename n)) self).map (fun o : GO => o.p.id) = (byId objs self).map (fun o : GO => o.p.id) := by
  unfold byId; rw [List.find?_map]; simp only [Option.map_map]; rfl

/-- 400.7: a zone change keeps the name (it is a card characteristic, 109.3) -/
theorem reborn_name (p : SB.Perm) : p.reborn.name = p.name := rfl

end CR.CardName
