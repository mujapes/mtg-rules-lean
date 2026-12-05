import Core
import Core2
def mk (p1 t1 p2 t2 pb tb : Nat) (k1 k2 kb : Nat) : Game :=
  let kw (o : Obj) (k : Nat) : Obj := { o with firstStrike := k % 2 == 1, doubleStrike := (k / 2) % 2 == 1, trample := (k / 4) % 2 == 1, deathtouch := (k / 8) % 2 == 1, lifelink := (k / 16) % 2 == 1 }
  { objs := [kw { id := 1, zone := .battlefield, creature := true, power := p1, toughness := t1 } k1,
             kw { id := 2, zone := .battlefield, creature := true, power := p2, toughness := t2 } k2,
             kw { id := 3, zone := .battlefield, creature := true, power := pb, toughness := tb, controller := 2 } kb],
    life := 20 }
def cases : List Game := Id.run do
  let mut r := []
  for p1 in [1,3] do
    for t1 in [1,3] do
      for pb in [1,3] do
        for tb in [1,4] do
          for k1 in [0,1,2,4,8,16,5,12] do
            for k2 in [0,2,4] do
              for kb in [0,1,8] do
                r := mk p1 t1 2 2 pb tb k1 k2 kb :: r
  return r
def sweep : List (Game × List (Nat × Nat)) :=
  (cases.flatMap fun g => [(g, [(3,1)]), (g, [(3,2)])]).filter fun (g, bl) =>
    !(sameG (combatAll g [1,2] bl) (combatAll g [2,1] bl))
#eval (cases.length, sweep.length, (sweep.take 3).map fun (g, bl) => (g.objs.map (fun (o : Obj) => (o.power, o.toughness, o.firstStrike, o.doubleStrike, o.trample, o.deathtouch, o.lifelink)), bl))
def maxDmg (g : Game) : Nat := (g.objs.filter (·.controller == 1)).foldl (fun s o => s + o.power * (if o.doubleStrike then 2 else 1)) 0
def bad2 : List (Game × List (Nat × Nat)) :=
  (cases.flatMap fun g => [(g, []), (g, [(3,1)]), (g, [(3,2)])]).filter fun (g, bl) =>
    let r := combatAll g [1,2] bl
    let noLL := !(g.objs.any (·.lifelink))
    (noLL && r.life != g.life) || decide (g.life2 - r.life2 > (maxDmg g : Int))
#eval (bad2.length, (bad2.take 3).map fun (g, bl) => (g.objs.map (fun (o : Obj) => (o.power, o.toughness, o.firstStrike, o.doubleStrike, o.trample, o.deathtouch, o.lifelink)), bl))
def noColors : Colors := { col := fun _ => 0, prot := fun _ => [] }
def diff : List (String × Game × List (Nat × Nat)) :=
  (cases.flatMap fun g => [(g, []), (g, [(3,1)]), (g, [(3,2)])]).filterMap fun (g, bl) =>
    let a := combatAll g [1,2] bl
    if !(sameG a (combatC g [1,2] bl [])) then some ("C", g, bl)
    else if !(sameG a (combatP g [1,2] [] bl [] [])) then some ("P", g, bl)
    else if !(sameG a (combatPro noColors g [1,2] bl)) then some ("Pro", g, bl)
    else none
#eval (diff.length, (diff.take 3).map fun (n, g, bl) => (n, g.objs.map (fun (o : Obj) => (o.power, o.toughness, o.firstStrike, o.doubleStrike, o.trample, o.deathtouch, o.lifelink)), bl))
/-- reference: 1 attacker (a) vs 1 blocker (b), written straight from 510/702.2/702.4/702.7/702.19 -/
def ref (pa ta ka pb tb kb : Nat) : Bool × Bool × Nat := Id.run do
  let fsA := ka % 2 == 1; let dsA := (ka / 2) % 2 == 1; let trA := (ka / 4) % 2 == 1; let dtA := (ka / 8) % 2 == 1
  let fsB := kb % 2 == 1; let dsB := (kb / 2) % 2 == 1; let dtB := (kb / 8) % 2 == 1
  let mut dA := 0; let mut dB := 0; let mut aDead := false; let mut bDead := false; let mut toP := 0
  let anyFirst := fsA || dsA || fsB || dsB
  for step in (if anyFirst then [1, 2] else [2]) do
    let aHits := !aDead && (if step == 1 then fsA || dsA else (!fsA || dsA) )
    let bHits := !bDead && !aDead && (if step == 1 then fsB || dsB else (!fsB || dsB))
    -- attacker assignment: to blocker if alive, else (trample) to player
    let mut toB := 0
    if aHits then
      if bDead then
        if trA then toP := toP + pa
      else
        let need := if dtA then min 1 (tb - dB) else tb - dB
        if trA then
          toB := min pa need
          toP := toP + (pa - toB)
        else
          toB := pa
    let toA := if bHits then pb else 0
    dB := dB + toB; dA := dA + toA
    if !bDead && (dB ≥ tb || (dtA && toB > 0)) then bDead := true
    if !aDead && (dA ≥ ta || (dtB && toA > 0)) then aDead := true
  return (aDead, bDead, toP)
def mk1 (pa ta ka pb tb kb : Nat) : Game :=
  let kw (o : Obj) (k : Nat) : Obj := { o with firstStrike := k % 2 == 1, doubleStrike := (k / 2) % 2 == 1, trample := (k / 4) % 2 == 1, deathtouch := (k / 8) % 2 == 1 }
  { objs := [kw { id := 1, zone := .battlefield, creature := true, power := pa, toughness := ta } ka,
             kw { id := 3, zone := .battlefield, creature := true, power := pb, toughness := tb, controller := 2 } kb], life := 20 }
def oracle : List (List Nat) := Id.run do
  let mut bad := []
  for pa in [1,2,3,5] do
    for ta in [1,2,4] do
      for pb in [0,1,2,4] do
        for tb in [1,2,4] do
          for ka in List.range 16 do
            for kb in [0,1,2,8,9] do
              let r := combatAll (mk1 pa ta ka pb tb kb) [1] [(3,1)]
              let got := ((r.objs.map (·.zone)) == [.graveyard, Zone.battlefield] || (r.objs.map (·.zone)) == [.graveyard, .graveyard], (r.objs.map (·.zone)).getLast? == some .graveyard, (20 - r.life2).toNat)
              if got != ref pa ta ka pb tb kb then bad := [pa, ta, ka, pb, tb, kb] :: bad
  return bad
#eval (oracle.length, oracle.take 8)
