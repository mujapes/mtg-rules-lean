import CR.FaceDownCast
/-!
# 708.2a/708.4: the announcement of a face-down spell (R31, GAPS 315)

R31 hub: the loop's castC checks the announced mode, X and targets (601.2b/c, `choiceOK`) against
`chR R fd`: for a spell cast face down, the face-down characteristics (`fdR`: no name, no text, so
one mode, no {X}, no targets, not a land card), not the printed card's.
* fd_one_mode: a face-down spell's only mode is mode 0 (700.2: no modes)
* fd_no_targets: it has no targets (any announced target list but [] is refused)
* fd_no_x: X is 0
* fd_choice_ok: the announcement "mode 0, X = 0, no targets" is accepted whatever the printed card
  says (its printed modes/targets/X are not read)
* up_same: a face-up cast reads the card data unchanged
-/
namespace CR.FaceDownChoice
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem fd_one_mode (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt)
    (h : choiceOK (chR R true) g legal src nm md x tg = true) : md = 0 := by
  simp only [chR, fdR, choiceOK, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem fd_no_targets (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt)
    (h : choiceOK (chR R true) g legal src nm md x tg = true) : tg = [] := by
  simp only [chR, fdR, choiceOK, targetCountOK, ite_true, Bool.and_eq_true, beq_iff_eq] at h
  exact List.eq_nil_of_length_eq_zero h.1.1.1.2

theorem fd_no_x (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt)
    (h : choiceOK (chR R true) g legal src nm md x tg = true) : x = 0 := by
  simp only [chR, fdR, choiceOK, ite_true, Bool.and_eq_true] at h
  simpa using h.1.1.1.1.2

theorem fd_choice_ok (R : Rules) (g : Game) (legal) (src nm : Nat) :
    choiceOK (chR R true) g legal src nm 0 0 [] = true := by
  simp [chR, fdR, choiceOK, targetCountOK, tgroupsOK]

theorem up_same (R : Rules) (g : Game) (legal) (src nm md x : Nat) (tg : List Tgt) :
    choiceOK (chR R false) g legal src nm md x tg = choiceOK R g legal src nm md x tg := rfl

end CR.FaceDownChoice
