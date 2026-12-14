import CR.GameEff
import CR.GameMove
import CR.StickerClock
/-!
# 701.3 attach, 702.6 equip

* 701.3a attach = put on / move onto an object
* 701.3b can't legally be attached there -> it doesn't move; already attached there -> nothing
* 701.3c attaching to a DIFFERENT object gives a new timestamp (here: the game's fresh counter
         value is recorded as `ts`, then fresh advances; layers order by it, 613.7e)
* 702.6a equip = sorcery-speed activated ability (GameActivate.Ab with sorc := true) whose
         effect is: attach this to target creature you control
-/
namespace CR.Gm
open CR

/-- `ok eq tgt`: whether `eq` can legally be attached to `tgt` (e.g. creature you control,
no protection from it: GameProtect.attachOKP). -/
def attach (ok : Nat → Nat → Bool) (g : Game) (eq tgt : Nat) : Game :=
  match findBf g eq, findBf g tgt with
  | some e, some _ =>
    if !ok eq tgt then g                                          -- 701.3b illegal
    else if e.p.attached == some tgt then g                       -- 701.3b already there
    else { StickerClock.renew { g with fresh := g.fresh + 1 } eq with
             objs := (onObj g eq (fun x => { x with p := { x.p with attached := some tgt, ts := g.fresh } })).objs }                          -- 701.3c new timestamp tick
  | _, _ => g

/-- 702.6a: equip's legality = target is a creature its controller controls -/
def equipOK (g : Game) (eq tgt : Nat) : Bool :=
  match findBf g eq, findBf g tgt with
  | some e, some t => t.p.isCreature && t.p.ctrl == e.p.ctrl   -- 702.6a: target creature you control
  | _, _ => false

theorem attach_illegal (ok) (g : Game) (eq tgt : Nat) (h : ok eq tgt = false) : attach ok g eq tgt = g := by
  unfold attach; split
  · simp [h]
  · rfl

theorem attach_same (ok) (g : Game) (eq tgt : Nat) (e : GO) (he : findBf g eq = some e)
    (hs : e.p.attached = some tgt) : attach ok g eq tgt = g := by
  unfold attach; rw [he]; split
  · rename_i e' t' h1 h2; cases h1; simp [hs]
  · rfl

/-- attaching never creates, removes or renumbers objects -/
theorem attach_ids (ok) (g : Game) (eq tgt : Nat) : (attach ok g eq tgt).objs.map (·.p.id) = g.objs.map (·.p.id) := by
  unfold attach; split
  · split
    · rfl
    · split
      · rfl
      · simp [onObj, List.map_map]; intro x _; split <;> rfl
  · rfl

/-- 702.6a: equip can't attach to an opponent's creature -/
theorem equip_not_opponent (g : Game) (eq tgt : Nat) (e t : GO) (he : findBf g eq = some e) (ht : findBf g tgt = some t)
    (hc : t.p.ctrl ≠ e.p.ctrl) : attach (equipOK g) g eq tgt = g := by
  apply attach_illegal; simp [equipOK, he, ht, hc]

/-- 701.3c/613.7e: after a real attach, the attachment carries a timestamp newer than any
handed out before (fresh is the next unused value) -/
theorem attach_new_ts (ok) (g : Game) (eq tgt : Nat) (e t : GO) (he : findBf g eq = some e) (ht : findBf g tgt = some t)
    (hok : ok eq tgt = true) (hn : e.p.attached ≠ some tgt) :
    ∀ x ∈ (attach ok g eq tgt).objs, x.p.id = eq → x.zone = .battlefield → x.p.ts = g.fresh ∧ x.p.attached = some tgt := by
  intro x hx hi hz
  have hb : (e.p.attached == some tgt) = false := by simpa using hn
  simp only [attach, he, ht, hok, hb, Bool.not_true, Bool.false_eq_true, if_false, onObj, List.mem_map] at hx
  obtain ⟨y, _, hy⟩ := hx
  split at hy
  · subst hy; exact ⟨rfl, rfl⟩
  · rename_i hc; subst hy; simp_all

end CR.Gm
