/-!
# 612 text-changing effects (R25)

An object's text is a list of words, each tagged with how it is used (612.2). A text-changing effect
replaces one word by another only where the word is used in the matching way; names are a separate
part of the text that such an effect never touches (612.2), except a token-defining creature type that
is also the token's name (612.2a: it is tagged as a creature type). Granted abilities are not text
(612.3). Exchanging text boxes (612.5), "full text" (612.6), name-setting (612.8), name words added
(612.9) and splice (612.10) are operations on the same record.

Standalone: the loop's Game has no text record (GAPS 331); this is the rule machine the layer-3 step
of that record will run.
-/
namespace CR.TextChange

/-- 612.2: how a word is used -/
inductive Use | color | landType | creatureType | otherSub | plain
  deriving DecidableEq, Repr

structure Word where
  use : Use
  v   : Nat
  deriving DecidableEq, Repr

/-- the text of an object: name words, type-line/rules text (incl. token-defining words, 612.4),
abilities granted from outside (612.3), and the other "full text" parts (612.6) -/
structure Txt where
  name    : List Nat
  body    : List Word
  granted : List Word
  rest    : List Nat   -- mana cost, color indicator, power, toughness as text (612.6)
  deriving Repr

/-- 612.2: replace word a by b where it is used as `u` -/
def chW (u : Use) (a b : Nat) (w : Word) : Word := if w.use = u ∧ w.v = a then { w with v := b } else w

/-- 612.2/612.3: a text-changing effect on an object: printed and token-defining text only -/
def change (u : Use) (a b : Nat) (t : Txt) : Txt := { t with body := t.body.map (chW u a b) }

/-- 612.2: a word used another way is unchanged -/
theorem change_other_use (u : Use) (a b : Nat) (w : Word) (h : w.use ≠ u) : chW u a b w = w := by
  simp [chW, h]

/-- 612.2: a different word is unchanged -/
theorem change_other_word (u : Use) (a b : Nat) (w : Word) (h : w.v ≠ a) : chW u a b w = w := by
  simp [chW, h]

/-- 612.2: the matching word becomes the new one, keeping its use -/
theorem change_hit (u : Use) (a b : Nat) (w : Word) (hu : w.use = u) (hv : w.v = a) :
    chW u a b w = { use := u, v := b } := by
  cases w; simp_all [chW]

/-- 612.2: a text-changing effect never changes a name -/
theorem change_name (u : Use) (a b : Nat) (t : Txt) : (change u a b t).name = t.name := rfl

/-- 612.3: granted abilities are not modified -/
theorem change_granted (u : Use) (a b : Nat) (t : Txt) : (change u a b t).granted = t.granted := rfl

/-- 612.2: nor mana cost, color indicator, P/T text -/
theorem change_rest (u : Use) (a b : Nat) (t : Txt) : (change u a b t).rest = t.rest := rfl

/-- the number of words is kept -/
theorem change_length (u : Use) (a b : Nat) (t : Txt) : (change u a b t).body.length = t.body.length := by
  simp [change]

/-- changing a word to itself does nothing -/
theorem change_self (u : Use) (a : Nat) (t : Txt) : change u a a t = t := by
  cases t with
  | mk n bd gr r =>
    simp only [change, Txt.mk.injEq, true_and, and_true]
    conv => rhs; rw [← List.map_id bd]
    apply List.map_congr_left; intro w _; cases w; simp [chW]; intro _ h; exact h.symm

/-- after the change no word used as u reads a (when a ≠ b) -/
theorem change_gone (u : Use) (a b : Nat) (t : Txt) (hab : a ≠ b) :
    ∀ w ∈ (change u a b t).body, ¬ (w.use = u ∧ w.v = a) := by
  intro w hw ⟨hu, hv⟩
  simp only [change, List.mem_map] at hw
  obtain ⟨x, _, rfl⟩ := hw
  by_cases h : x.use = u ∧ x.v = a
  · simp [chW, h] at hv; exact hab hv.symm
  · simp [chW, h] at hu hv; exact h ⟨hu, hv⟩

/-- 612.5: exchange the rules text (body) of two objects -/
def exchange (s t : Txt) : Txt × Txt := ({ s with body := t.body }, { t with body := s.body })

theorem exchange_twice (s t : Txt) : exchange (exchange s t).1 (exchange s t).2 = (s, t) := by
  cases s; cases t; rfl

/-- 612.5: names, granted abilities and the rest stay with their objects -/
theorem exchange_keeps (s t : Txt) :
    (exchange s t).1.name = s.name ∧ (exchange s t).1.granted = s.granted ∧ (exchange s t).2.name = t.name := ⟨rfl, rfl, rfl⟩

/-- 612.6: "has the full text of" o: name, body and the rest are o's; granted abilities stay -/
def fullText (o t : Txt) : Txt := { t with name := o.name, body := o.body, rest := o.rest }

theorem fullText_granted (o t : Txt) : (fullText o t).granted = t.granted := rfl
theorem fullText_name (o t : Txt) : (fullText o t).name = o.name := rfl

/-- 612.8: setting a name: it loses any names it had and has only the specified one -/
def setName (n : Nat) (t : Txt) : Txt := { t with name := [n] }

theorem setName_only (n : Nat) (t : Txt) (m : Nat) : m ∈ (setName n t).name ↔ m = n := by
  simp [setName]

/-- 612.9: a name sticker adds a word to the name -/
def addName (n : Nat) (t : Txt) : Txt := { t with name := t.name ++ [n] }

theorem addName_keeps (n : Nat) (t : Txt) (m : Nat) (h : m ∈ t.name) : m ∈ (addName n t).name := by
  simp [addName, h]

/-- 612.10: splice adds the spliced text after the spell's own, replacing nothing -/
def splice (add : List Word) (t : Txt) : Txt := { t with body := t.body ++ add }

theorem splice_prefix (add : List Word) (t : Txt) : t.body <+: (splice add t).body := ⟨add, rfl⟩

/-- 612.10 + 612.2: a later text change reaches the spliced text too (it is now the spell's text) -/
theorem change_splice (u : Use) (a b : Nat) (add : List Word) (t : Txt) :
    (change u a b (splice add t)).body = (change u a b t).body ++ add.map (chW u a b) := by
  simp [change, splice]

end CR.TextChange
