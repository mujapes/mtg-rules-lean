import CR.GameMove
/-!
# 306.5a / 310.4a: loyalty and defense off the battlefield (core item 4)

`loyNow` / `defNow`: on the battlefield the loyalty (defense) of a permanent is its counters
(Perm.loyalty / defense, 306.5b/310.4b); anywhere else it is the number printed on the card (Perm.loyP /
defP, the printed characteristic; none = the card prints no number). The battlefield mover writes the
printed numbers into the new object (Perm.reborn, 400.7), so reader and record agree.
-/
namespace CR.PrintedLD
open CR CR.Gm

/-- 306.5a: the loyalty of an object (counters on the battlefield, printed number elsewhere) -/
def loyNow (o : GO) : Nat := if o.zone == .battlefield then o.p.loyalty else o.p.loyP.getD o.p.loyalty
/-- 310.4a: the defense of an object (counters on the battlefield, printed number elsewhere) -/
def defNow (o : GO) : Nat := if o.zone == .battlefield then o.p.defense else o.p.defP.getD o.p.defense

/-- THEOREM (306.5a, 310.4a, 400.7): a planeswalker or battle (any permanent with printed numbers) that
leaves the battlefield for any other zone becomes a new object whose loyalty and defense are the numbers
printed on the card, whatever loyalty/defense counters, damage or effects it had as a permanent -/
theorem leaves_printed (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) (hz : z ≠ .battlefield)
    (hc : o.cvo = none) (hn : o.nrm = none) (n d : Nat) (hl : o.p.loyP = some n) (hd : o.p.defP = some d) :
    ∃ x ∈ (moveBf g t z).objs, x.p.id = g.fresh ∧ x.zone = z ∧ loyNow x = n ∧ defNow x = d ∧
      x.p.loyalty = n ∧ x.p.defense = d := by
  refine ⟨{ o with zone := z, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o z, ts := g.fresh }).reborn },
    by simp [moveBf, hf], ?_⟩
  simp [loyNow, defNow, hz, hc, hn, hl, hd, SB.Perm.setF, SB.Perm.clrF]

end CR.PrintedLD
