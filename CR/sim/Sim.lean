import CR.GameLayers
/-!
# Random-game runner on the executable spec (step 1 of simulation, 12-05)

Synthetic cards, random choices. Drives cast / pass / resolve / SBA window / triggers
through the spec and checks JOIN invariants that are not (yet) proved:
  I1 object ids unique          I2 every id < fresh
  I3 every stack-zone object has a stack entry, and an empty stack leaves no stack-zone object
  I4 no SBA pending and no trigger waiting whenever a player holds priority after a resolution
Run: LEAN_PATH=<lean>/lib/lean:.. lean --run sim/Sim.lean [games] [steps]
-/
namespace CR.Sim
open CR CR.Gm CR.SB

def rnd (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

-- synthetic card data, by card id 0..5
def perm (c : Nat) : Bool := c < 4
def sorc (c : Nat) : Bool := c % 2 == 0
def cost (c : Nat) : Cost := { colored := {}, generic := c % 3 }
/-- card 1 has "when this dies, ..." (ability 0) -/
def abil (c : Nat) : List GPat :=
  if c == 1 then [fun o e => match e with
    | .zone a _ .battlefield .graveyard => a == o.p.id | _ => false] else []
/-- card text as data over spec primitives (GameEff); the target is a choice (here: pseudo-random). -/
def text (c t : Nat) : List Prim :=
  if c == 4 then [.dmg t 2] else if c == 5 then [.minus t 1, .dmgPl 1 1] else if c == 2 then [.plus t 1] else []
def legalT (g : Game) (t : Nat) : Bool := present g t
/-- resolution via the spec (GameTarget.resolveT), target recorded at cast. -/
def eff (tg : List (Nat × Nat)) (x : Nat × Nat) (s : WG) : WG :=
  { s with g := resolveT perm legalT text x.1 s.g ((tg.find? (·.1 == x.1)).map (·.2)) }

def table : CR.Table := ⟨2, by decide⟩

def mkObj (id ctrl c : Nat) (z : Zone) (t : Int) (tok : Bool) : GO :=
  { zone := z, token := tok, p := { id := id, ctrl := ctrl, tough := t, damage := 0, dt := false,
                                     legend := c == 3, name := c } }

/-- random starting game: hands, battlefields (some lethal damage, tokens, legends). -/
def gen (seed : Nat) : Nat × CS := Id.run do
  let mut r := seed
  let mut objs : List GO := []
  let mut id := 0
  for pl in [0, 1] do
    for _ in [0:3] do
      r := rnd r; objs := objs ++ [mkObj id pl (r / 7 % 6) .hand 1 false]; id := id + 1
    for _ in [0:3] do
      r := rnd r
      let c := r / 7 % 6
      let o := mkObj id pl c .battlefield ((r / 64 % 3 : Nat) : Int) (r / 512 % 4 == 0)
      objs := objs ++ [{ o with p := { o.p with damage := r / 2048 % 3 } }]; id := id + 1
  let g : Game := { objs := objs, pls := [{ life := 20, poison := 0, drewEmpty := false, lost := false },
                                          { life := 20, poison := 0, drewEmpty := false, lost := false }],
                    fresh := id }
  let s : WG := window (wsys abil) 2 0 { g := g }
  return (r, { ps := { s := s, active := 0, holder := 0, passes := 0 }, pools := [{ c := 3 }, { c := 3 }] })

def ids (g : Game) : List Nat := g.objs.map (·.p.id)

def inv (c : CS) (afterRes : Bool) : List String :=
  let g := c.ps.s.g
  let is := ids g
  let i1 := if is.eraseDups.length == is.length then [] else ["I1 duplicate ids"]
  let i2 := if is.all (· < g.fresh) then [] else ["I2 id >= fresh"]
  let stk := g.objs.filter (·.zone == .stack)
  let i3 := if stk.all (fun o => c.ps.s.stack.any (·.1 == o.p.id)) then [] else ["I3 stack object without entry"]
  let i4 := if afterRes && (applies g || !c.ps.s.pend.isEmpty) then ["I4 not ready after resolution"] else []
  i1 ++ i2 ++ i3 ++ i4

def run1 (seed steps : Nat) : List String × Nat := Id.run do
  let (r0, c0) := gen seed
  let mut r := r0
  let mut c := c0
  let mut bad : List String := inv c false
  let mut tg : List (Nat × Nat) := []
  for _ in [0:steps] do
    r := rnd r
    let pl := c.ps.holder
    let hand := c.ps.s.g.objs.filter (fun o => o.zone == .hand && o.p.ctrl == pl)
    let before := c.ps.s.stack.length
    if r / 16 % 3 == 0 && !hand.isEmpty then
      let o := hand.getD (r / 64 % hand.length) (mkObj 0 0 0 .hand 1 false)
      let bf := c.ps.s.g.objs.filter (·.zone == .battlefield)
      let tgt := (bf.getD (r / 8192 % (bf.length + 1)) o).p.id
      let t' := castT cost sorc legalT (r / 4096 % 2 == 0) { c := c, tg := tg } pl o.p.id tgt
      c := t'.c; tg := t'.tg
      bad := bad ++ inv c false
    else if r / 16 % 5 == 1 then
      -- a combat damage step: each creature of the active player hits a random target (spec damageStep), then the 117.5 window
      -- 613: refresh layered P/T first (base from card id; anthem +1/+1 from each card-3 legend, ptMod; card 0 sets 0/1, ptSet)
      let anth := c.ps.s.g.objs.filter (fun o => o.zone == .battlefield && o.p.name == 3)
      let effs : List (Nat × CEff (Int × Int)) := (c.ps.s.g.objs.filter (·.zone == .battlefield)).flatMap fun o =>
        (if o.p.name == 0 then [(o.p.id, { layer := .ptSet, ts := 0, f := fun _ => (0, 1) })] else []) ++
        anth.map fun a => (o.p.id, { layer := .ptMod, ts := a.p.id + 1, f := fun pt => (pt.1 + 1, pt.2 + 1) })
      let base := fun (_ : Nat) => ((2 : Int), (2 : Int))
      let gr := refresh base effs c.ps.s.g
      let s0 := window (wsys abil) 2 c.ps.active { c.ps.s with g := gr }
      c := { c with ps := { c.ps with s := s0 } }
      let g := c.ps.s.g
      let atk := g.objs.filter (fun o => o.zone == .battlefield && o.p.ctrl == c.ps.active)
      let bf := g.objs.filter (·.zone == .battlefield)
      let asg := atk.map fun a => (a.p.id, (if r / 32 % 2 == 0 then Tgt.pl (1 - c.ps.active) else Tgt.obj (bf.getD (a.p.id % (bf.length + 1)) a).p.id), a.p.power)
      let g' := damageStep g (atk.map (·.p.id)) asg
      let s' := window (wsys abil) 2 c.ps.active { c.ps.s with g := g' }
      c := { c with ps := { c.ps with s := s' } }
      bad := bad ++ inv c true
    else
      let ps' := gpass table abil (eff tg) c.ps
      let resolved := ps'.s.stack.length < before || (before > 0 && ps'.passes == 0 && c.ps.passes + 1 ≥ 2)
      c := { c with ps := if ps'.stepDone then { ps' with stepDone := false } else ps' }
      bad := bad ++ inv c resolved
    c := { c with pools := [{ c := 3 }, { c := 3 }] }
  return (bad, c.ps.s.g.evs.length)

end CR.Sim

open CR.Sim in
def main (args : List String) : IO Unit := do
  let games := (args.getD 0 "200").toNat!
  let steps := (args.getD 1 "60").toNat!
  let mut total := 0
  let mut evs := 0
  let mut kinds : List (String × Nat) := []
  for i in [0:games] do
    let (bad, ne) := run1 (i * 7919 + 1) steps
    evs := evs + ne
    total := total + bad.length
    for b in bad do
      kinds := match kinds.find? (·.1 == b) with
        | some _ => kinds.map fun (k, n) => if k == b then (k, n + 1) else (k, n)
        | none => kinds ++ [(b, 1)]
  IO.println s!"games {games} steps {steps} zone-events {evs} violations {total}"
  for (k, n) in kinds do IO.println s!"  {n}  {k}"
