import CR.CovW3_K21b
/-!
# W3 K21: myriad (702.116a) on the machine's keyword table

"Whenever this creature attacks, for each opponent other than defending player, you may create a
token that's a copy of this creature that's tapped and attacking that player ... If one or more
tokens are created this way, exile the tokens at end of combat." One keyword row on the attack
declaration (subject = the defending player, CovW3_K21b.defP); the effect asks for each other
opponent q (the controller's choice in Game.picks) and, if wanted, creates the copy (EffI.tokenOf with
the source's characteristics as they are), taps it, records it entering combat attacking q
(Game.joinAtk, 508.4: absorbed by combat) and creates the end-of-combat exile trigger for it
(EffI.delay on the end-of-combat begin event; its key = the row's key with parameter 1 and the token
as subject).
-/
namespace CR.CovW3_K21g
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21 CR.CovW3_K21b

def fMyriad : Nat := 233

def myriadT : KT := { flag := fMyriad, pat := fun v o _ e => match e with
  | .creatureAttacksTarget a _ t => if a == o.p.id then defP v a t else none
  | _ => none }

/-- the copy's characteristics: the source's (as it is now), under controller c -/
def copyOf (src c : Nat) (g : Game) : Option SB.Perm := (g.objs.find? (fun o => o.p.id == src)).map fun o => { o.p with ctrl := c }

/-- one opponent q: if wanted, the tapped attacking copy and its exile at end of combat -/
def oneCopy (j src c q key : Nat) : EffI :=
  .look (fun g => g.picks (c, key + q)) fun b =>
    if b = 1 then .bind (.tokenOf (copyOf src c)) fun n =>
      .seq (.tap n true) (.seq (.joinAtk n 0 q) (.delay src c (kwKey j 1 c n) ⟨.once, none⟩ eocPat))
    else .prims 0 []

/-- the opponents other than the defending player d, in seat order -/
def others (g : Game) (c d : Nat) : List Nat :=
  (List.range g.pls.length).filter fun q => q != c && q != d && (g.pls[q]?).any (!·.lost)

def eachOther (j src c d key : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | i + 1 => .seq (.look (fun g => ((others g c d)[i]?).getD c) fun q => if q = c then .prims 0 [] else oneCopy j src c q key)
                  (eachOther j src c d key i)

/-- the effect for a key: the attack part (parameter 0), or the end-of-combat exile (parameter 1) -/
def myriadE (k : Nat × Nat) : EffI :=
  if ktP k = 1 then .leave (ktX k) .exile
  else .look (fun g => (others g (ktC k) (ktX k)).length) (eachOther (ktJ k) k.1 (ktC k) (ktX k) k.2)

/-- THEOREM (702.116a): myriad triggers exactly when its creature is declared attacking a player or a
planeswalker, referring to the defending player -/
theorem myriad_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    myriadT.pat v o p e = some x ↔ ∃ ap t, e = .creatureAttacksTarget o.p.id ap t ∧ defP v o.p.id t = some x := by
  simp only [myriadT]; split
  · rename_i a ap t; constructor
    · intro h; split at h
      · rename_i hc; simp at hc; subst hc; exact ⟨ap, t, rfl, h⟩
      · cases h
    · rintro ⟨q, u, hh, hd⟩; simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; simp [hd]
  · constructor
    · intro h; cases h
    · rintro ⟨q, u, rfl, _⟩; rename_i hh; exact absurd rfl (hh o.p.id q u)

/-- THEOREM (702.116a): for an opponent q the controller chose, the copy is created (new id = the
object counter), tapped, recorded entering combat attacking q, and its end-of-combat exile trigger is
created; when not chosen, nothing -/
theorem one_copy (j src c q key : Nat) (g : Game) :
    (oneCopy j src c q key).run g =
      if g.picks (c, key + q) = 1 then
        (EffI.delay src c (kwKey j 1 c g.fresh) ⟨.once, none⟩ eocPat).run
          ((EffI.joinAtk g.fresh 0 q).run ((EffI.tap g.fresh true).run ((EffI.tokenOf (copyOf src c)).run g)))
      else g := by
  simp only [oneCopy, EffI.run]; split <;> simp_all [EffI.run, runPrims]

/-- THEOREM (702.116a): the end-of-combat part exiles the token (the key's subject) -/
theorem myriad_exile (j c n s : Nat) (hj : j < 64) (hc : c < 64) :
    myriadE (s, kwKey j 1 c n) = .leave n .exile := by
  have h := kwKey_dec s j 1 c n hj (by decide) hc
  simp [myriadE, h.2.2.2.2.1, h.2.2.2.2.2]

end CR.CovW3_K21g
