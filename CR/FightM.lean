import CR.FightG
import CR.EffDmg
import CR.ExchangeFight
/-!
# R112: 701.14c on the machine's fight (a LEAF)

`Gm.fightG` is the loop's fight: each creature deals damage equal to its (pre-fight) power to the other.
-/
namespace CR.FightM
open CR CR.Gm

/-- THEOREM (701.14c): a creature that fights itself is dealt damage by itself twice, each time equal to
its power (as two damage events from its own last known characteristics); for a plain creature both are
the machine's plain damage primitive -/
theorem fight_self (ctlOf tox kind) (g : Game) (a : Nat) (pa : SB.Perm) (ha : permOf g a = some pa) :
    fightG ctlOf tox kind g a a =
      dealDmg pa (ctlOf a) (tox a) false kind (dealDmg pa (ctlOf a) (tox a) false kind g (.obj a) pa.power) (.obj a) pa.power := by
  simp [fightG, ha]

theorem fight_self_plain (ctlOf tox kind) (g : Game) (a : Nat) (pa : SB.Perm) (ha : permOf g a = some pa)
    (hk : kind a = ⟨true, false, false⟩) (hw : pa.has Flag.wither = false) (hi : pa.has Flag.infect = false)
    (hd : pa.has SB.Flag.deathtouch = false) (hl : pa.has Flag.lifelink = false) (hn : pa.power ≠ 0) :
    fightG ctlOf tox kind g a a = prim pa.id (prim pa.id g (.dmg a pa.power)) (.dmg a pa.power) := by
  rw [fight_self ctlOf tox kind g a pa ha, dealDmg_plain_creature pa _ _ _ kind g a _ hk hw hi hd hl hn,
    dealDmg_plain_creature pa _ _ _ kind _ a _ hk hw hi hd hl hn]

open CR.GameValid CR.ReplOne CR.ReplGame

/-- Resolve each operand against the same battlefield and layer state. -/
def fighter (pt : ExchangeFight.ReadPT) (legal : Game → Nat → Bool) (id : Nat)
    (g : Game) : Option SB.Perm := do
  let o ← findBf g id
  let c := UNow.uNow g.tbase g o id
  if c.ty.cre && !(g.out.any (·.1 == id)) && legal g id then
    some { o.p with power := (pt g o).1.toNat, ctrl := c.ctrl, kw := c.kw, kwp := c.kwp }
  else none

theorem fighter_reads_power (pt : ExchangeFight.ReadPT) (legal : Game → Nat → Bool)
    (g : Game) (id : Nat) (o : GO) (sp : SB.Perm) (present : findBf g id = some o)
    (snapshot : fighter pt legal id g = some sp) : sp.power = (pt g o).1.toNat := by
  simp only [fighter, present] at snapshot
  dsimp only [Bind.bind, Option.bind] at snapshot
  split at snapshot
  · cases snapshot
    rfl
  · contradiction

private def hit (sp : SB.Perm) (target amount : Nat) (g : Game) (o : GO) : GO :=
  if amount != 0 && dmgAt g target && o.p.id == target && onBf o then
    { o with p := hitR (witherish sp) (sp.has SB.Flag.deathtouch) amount o.p }
  else o

private theorem hit_kept (sp : SB.Perm) (target amount : Nat) (g : Game) : Kept (hit sp target amount g) :=
  fun o => by
    unfold hit
    split
    · exact ⟨(EffDmg.hitR_id _ _ _ _).1, rfl, rfl, rfl, (EffDmg.hitR_id _ _ _ _).2⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def recordHit (sp : SB.Perm) (target amount : Nat) (g : Game) : Game :=
  if amount != 0 && dmgAt g target then damageObjectBook sp sp.id target amount g else g

private theorem recordHit_book (sp : SB.Perm) (target amount : Nat) : BookOnly (recordHit sp target amount) :=
  fun g => by
    unfold recordHit
    split
    · unfold damageObjectBook
      split
      · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, Nat.le_succ _, rfl, rfl, rfl⟩
        · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

private def outcome (sp : SB.Perm) (target amount : Nat) (k : Option REv → EffI) : EffI :=
  if amount = 0 then k none else
    let event := REv.prim sp.id (.dmg target amount)
    let proposal := fun (_ : Game) => some event
    lookL (code proposal) fun result =>
      let replaced := match result with
        | [3] => some event
        | 2 :: fields => dec fields
        | _ => none
      .seq (.book (wbF proposal) (wbF_book proposal)) (k replaced)

private def applyHit (sp : SB.Perm) (effect : Option REv) (after : EffI) : EffI :=
  match effect with
  | some (.prim src (.dmg target amount)) =>
    if src != sp.id then .seq (.primsK src [.dmg target amount]) after else
      .look (fun g => if dmgAt g target && !shieldedAt g target && sp.has SB.Flag.lifelink then amount else 0) fun gain =>
        .seq (.gen (hit sp target amount) (recordHit sp target amount) (hit_kept sp target amount)
          (recordHit_book sp target amount))
          (.seq after (if gain = 0 then .prims sp.id [] else EffDmg.gainKE sp.id sp.ctrl gain))
  | some event =>
    .seq (dkG (fun id zone => .move id zone) (fun _ => .prims sp.id []) event) after
  | none => after

/-- Capture both sources and determine both object-damage outcomes before
applying damage. A creature fighting itself proposes one hit for twice its
nonnegative power. The caller supplies targeting legality for the instruction. -/
def fightE (pt : ExchangeFight.ReadPT) (legal : Game → Nat → Bool) (a b : Nat) : EffI :=
  .lookToken (fighter pt legal a) fun left =>
  .lookToken (fighter pt legal b) fun right =>
    match left, right with
    | some x, some y =>
      if a = b then outcome x a (2 * x.power) fun result =>
        applyHit x result (.prims a [])
      else outcome x b x.power fun toB =>
        outcome y a y.power fun toA =>
          applyHit x toB (applyHit y toA (.prims a []))
    | _, _ => .prims a []

theorem fightE_illegal (pt : ExchangeFight.ReadPT) (legal : Game → Nat → Bool) (a b : Nat) (g : Game)
    (h : fighter pt legal a g = none ∨ fighter pt legal b g = none) :
    (fightE pt legal a b).run g = g := by
  rcases h with h | h <;> simp [fightE, EffI.run, h, runPrims]

end CR.FightM
