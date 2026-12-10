import CR.GameValidP2
/-!
# 108.2 / 108.2b / 108.5 / 109.1 on the real Game

* 108.2  "card" = a Magic card or an object represented by one; 108.2b tokens are not cards;
  a copy of a card/spell (706, 707.10) is not represented by a card either: `isCard`.
* 109.1  every object of the game is exactly one of card / token / copy (`kind`); abilities on the
  stack live in the stack system (CS); an emblem (114.5, GO.emblem since R17) is its own kind, not a card.
* 108.5  an effect that would bring a nontraditional card (other than a dungeon) in from outside
  the game does not: it stays outside. `bring108` = the real `bringOut` (400.11b) with the 108.5
  guard; whether a physical card is traditional (108.2a) is a property of the card given as `trad`.
-/
namespace CR.CardWords
open CR.Gm CR.SB CR.GameValid

/-- 108.2 + 108.2b + 114.5: an object is a card iff it is neither a token, a copy nor an emblem (GO.emblem, R17) -/
def isCard (o : GO) : Bool := !o.token && !o.copy && !o.emblem

inductive Kind | card | token | copy | emblem deriving DecidableEq

/-- 109.1: the kind of an object (a token copy counts as a token, 111.1/707.10) -/
def kind (o : GO) : Kind := if o.emblem then .emblem else if o.token then .token else if o.copy then .copy else .card

theorem card_iff_kind (o : GO) : isCard o = true ↔ kind o = .card := by
  unfold isCard kind; cases o.emblem <;> cases o.token <;> cases o.copy <;> simp

/-- 108.2b: a token is never a card -/
theorem token_not_card (o : GO) (h : o.token = true) : isCard o = false := by simp [isCard, h]

/-- 400.11b + 108.2: what is brought in from outside the game is a card (new object, no token/copy) -/
theorem newOut_card (c : GO) (pl : Nat) (z : Zone) (n : Nat) : isCard (newOut c pl z n) = true := rfl

/-- 108.5 guard: traditional, or a dungeon (309) -/
def ok108 (trad dung : GO → Bool) (c : GO) : Bool := trad c || dung c

/-- 108.5 + 400.11b: bring a card in from outside, never a nontraditional non-dungeon card -/
def bring108 (g : Game) (trad dung : GO → Bool) (pl : Nat) (q : GO → Bool) (z : Zone) : Game :=
  bringOut g pl (fun c => ok108 trad dung c && q c) z

theorem pickOut_keeps (pl : Nat) (q : GO → Bool) : ∀ (l : List GO) (r : GO × List GO),
    pickOut pl q l = some r → ∀ c ∈ l, q c = false → c ∈ r.2
  | [], r, h => by simp [pickOut] at h
  | d :: ds, r, h => by
      intro c hc hq
      unfold pickOut at h; split at h
      · rename_i hd
        cases h
        rcases List.mem_cons.1 hc with e | e
        · subst e; simp [hq] at hd
        · exact e
      · cases e : pickOut pl q ds with
        | none => rw [e] at h; cases h
        | some r' =>
          rw [e] at h; cases h
          rcases List.mem_cons.1 hc with e2 | e2
          · subst e2; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (pickOut_keeps pl q ds r' e c e2 hq)

/-- 108.5: a nontraditional non-dungeon card outside the game stays outside, whatever the effect asks -/
theorem nontrad_stays (g : Game) (trad dung : GO → Bool) (pl : Nat) (q : GO → Bool) (z : Zone)
    (c : GO) (hc : c ∈ g.outside) (ht : trad c = false) (hd : dung c = false) :
    c ∈ (bring108 g trad dung pl q z).outside := by
  unfold bring108 bringOut; split
  · exact hc
  · split
    · exact hc
    · rename_i r hr
      exact pickOut_keeps pl _ _ r hr c hc (by simp [ok108, nbf, ht, hd])

/-- 108.5: a dungeon card is not stopped by the guard (only by q and 400.4a) -/
theorem dungeon_passes (trad dung : GO → Bool) (c : GO) (hd : dung c = true) : ok108 trad dung c = true := by
  simp [ok108, hd]

/-- with only traditional cards (most games, 108.2a) the guard changes nothing -/
theorem all_trad_same (g : Game) (trad dung : GO → Bool) (ht : ∀ c, trad c = true) (pl q z) :
    bring108 g trad dung pl q z = bringOut g pl q z := by
  unfold bring108; congr; funext c; simp [ok108, ht]

end CR.CardWords
