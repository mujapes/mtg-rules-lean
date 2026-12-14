import CR.GameWin
/-!
# 707.10 copying a spell or ability on the stack

* 707.10  a copy of a spell is put on the stack; it is NOT cast (no cast event: "whenever you
          cast" abilities don't trigger, GameCastEv.youCast)
* 707.10a/c the copy's controller is the player who copied it (unless stated otherwise)
* 704.5e a spell copy in a zone other than the stack ceases to exist (Game.ceases)
* the copy is a new object (fresh id) on top of the stack; the original stays
-/
namespace CR.Gm
open CR

def copySpell (w : WG) (sid ctl : Nat) : WG :=
  match w.g.objs.find? (fun o => o.p.id == sid && o.zone == .stack) with
  | none => w
  | some o =>
    -- 707.10: the copy is owned by the player under whose control it was put on the stack
    let c : GO := { o with copy := true, cmdr := none, owner := ctl, p := { o.p with id := w.g.fresh, ctrl := ctl, des := [] } }
    { w with g := { w.g with objs := w.g.objs ++ [c], fresh := w.g.fresh + 1 },
             stack := (w.g.fresh, 0) :: w.stack }

/-- 707.10: copying emits no event at all, in particular no cast event -/
theorem copy_not_cast (w : WG) (sid ctl : Nat) : (copySpell w sid ctl).g.evs = w.g.evs := by
  unfold copySpell; split <;> rfl

/-- the original stays; exactly one new stack entry on top -/
theorem copy_on_top (w : WG) (sid ctl : Nat) (o : GO)
    (h : w.g.objs.find? (fun o => o.p.id == sid && o.zone == .stack) = some o) :
    (copySpell w sid ctl).stack = (w.g.fresh, 0) :: w.stack ∧
    ∀ x ∈ w.g.objs, x ∈ (copySpell w sid ctl).g.objs := by
  simp only [copySpell, h]; exact ⟨trivial, fun x hx => List.mem_append_left _ hx⟩

/-- 704.5e: the copy, once anywhere but the stack (or battlefield for permanent copies), ceases -/
theorem copy_ceases (o : GO) (hc : o.copy = true) (hz : o.zone ≠ .stack) (hb : o.zone ≠ .battlefield) (hp : o.zone ≠ .phased) :
    ceases o = true := by
  simp [ceases, hc, hz, hb, hp]

theorem copy_absent (w : WG) (sid ctl : Nat)
    (h : w.g.objs.find? (fun o => o.p.id == sid && o.zone == .stack) = none) : copySpell w sid ctl = w := by
  simp [copySpell, h]

end CR.Gm
