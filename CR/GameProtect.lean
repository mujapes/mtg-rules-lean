import CR.GameReplace
import CR.GameTarget
/-!
# 702.16 protection on the game: D, E, (B in GameEvasion), T

Protection from a quality = from sources with that color (color bits, like Evasion.Info.col).
* 702.16b T: can't be the target of spells/abilities from such sources (601.2c: no cast)
* 702.16c E: can't be enchanted/equipped/fortified by such permanents; 704.5m/n then remove
            them (attachOK false feeds SBA.unatt / SBA.dies)
* 702.16d D: damage from such sources is prevented (615: the event does not happen)
* 702.16e B: in GameEvasion (protection_block, flow)
-/
namespace CR.Gm
open CR

/-- the protected object's protection overlaps the source's colors -/
def shields (prot col : Nat → Nat) (o src : Nat) : Bool := (prot o &&& col src) != 0

/-- 702.16d: damage to a protected object from such a source is prevented before replacement. -/
def primP (prot col : Nat → Nat) (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) : Game :=
  match q with
  | .dmg t _ => if shields prot col t src then g else primR pick rs src g q
  | _ => primR pick rs src g q

/-- 702.16b: targeting legality with protection added on top of any base rule. -/
def legalTP (prot col : Nat → Nat) (src : Nat) (legalT : Game → Nat → Bool) (g : Game) (t : Nat) : Bool :=
  legalT g t && !shields prot col t src

/-- 702.16c: an attachment stays legal only if the object has no protection from it. -/
def attachOKP (prot col : Nat → Nat) (base : Bool) (host att : Nat) : Bool :=
  base && !shields prot col host att

/-! ## Theorems (all states, all sources) -/

/-- 702.16d: damage from a source it has protection from changes nothing. -/
theorem prot_damage (prot col pick rs src) (g : Game) (t n : Nat) (h : shields prot col t src = true) :
    primP prot col pick rs src g (.dmg t n) = g := by
  simp [primP, h]

/-- 702.16d only stops damage: all other instructions run as before. -/
theorem prot_only_damage (prot col pick rs src) (g : Game) (q : Prim) (h : ∀ t n, q ≠ .dmg t n) :
    primP prot col pick rs src g q = primR pick rs src g q := by
  cases q with
  | dmg t n => exact absurd rfl (h t n)
  | _ => rfl

/-- 702.16b: a spell from such a source can't target it — the cast is refused (601.2c). -/
theorem prot_target (prot col src legalT cost sorc m) (t : TgS) (pl i tgt : Nat)
    (h : shields prot col tgt src = true) :
    castT cost sorc (legalTP prot col src legalT) m t pl i tgt = t :=
  castT_illegal cost sorc _ m t pl i tgt (by simp [legalTP, h])

/-- 702.16c: an attachment from a source it has protection from is never legal. -/
theorem prot_attach (prot col base host att) (h : shields prot col host att = true) :
    attachOKP prot col base host att = false := by
  simp [attachOKP, h]

/-- No protection: all three wrappers are exactly the base rules. -/
theorem no_prot (col : Nat → Nat) (src t : Nat) :
    shields (fun _ => 0) col t src = false := by simp [shields]

/-! ## 702.11 hexproof, 702.18 shroud, 702.21 ward (targeting family) -/

/-- target-relevant keyword data by object id -/
structure TK where
  hexproof : Nat → Bool
  shroud   : Nat → Bool
  ctrl     : Nat → Nat        -- controller of the target object

/-- 702.18a shroud: no spell or ability targets it; 702.11b hexproof: none an opponent controls. -/
def legalTK (k : TK) (caster : Nat) (legalT : Game → Nat → Bool) (g : Game) (t : Nat) : Bool :=
  legalT g t && !k.shroud t && (!k.hexproof t || k.ctrl t == caster)

theorem shroud_target (k : TK) (caster legalT cost sorc m) (s : TgS) (pl i tgt : Nat) (h : k.shroud tgt = true) :
    castT cost sorc (legalTK k caster legalT) m s pl i tgt = s :=
  castT_illegal cost sorc _ m s pl i tgt (by simp [legalTK, h])

theorem hexproof_target (k : TK) (caster legalT cost sorc m) (s : TgS) (pl i tgt : Nat)
    (h : k.hexproof tgt = true) (ho : k.ctrl tgt ≠ caster) :
    castT cost sorc (legalTK k caster legalT) m s pl i tgt = s :=
  castT_illegal cost sorc _ m s pl i tgt (by simp [legalTK, h, ho])

/-- 702.11b: hexproof never stops its own controller. -/
theorem hexproof_own (k : TK) (caster legalT g t) (h : k.ctrl t = caster) (hs : k.shroud t = false) :
    legalTK k caster legalT g t = legalT g t := by
  simp [legalTK, h, hs]

/-- 702.21a ward: a triggered ability "counter that spell or ability unless its controller pays";
the trigger's resolution, given whether the payment was made. Countered = removed from the
stack without resolving (701.6a). -/
def wardResolve (paid : Bool) (stack : List (Nat × Nat)) (sid : Nat) : List (Nat × Nat) :=
  if paid then stack else stack.filter (·.1 != sid)

theorem ward_paid (stack sid) : wardResolve true stack sid = stack := rfl

theorem ward_unpaid_gone (stack sid) : ∀ e ∈ wardResolve false stack sid, e.1 ≠ sid := by
  intro e he; simp [wardResolve, List.mem_filter] at he; exact he.2

/-- countering touches only that spell or ability; everything else on the stack stays in order. -/
theorem ward_keeps_others (stack sid) :
    wardResolve false stack sid = stack.filter (·.1 != sid) := rfl

/-! ## 115.10 becomes-target event, and ward's trigger condition (702.21a) -/

def addEv (t : TgS) (e : Event) : TgS :=
  { t with c := { t.c with ps := { t.c.ps with s := { t.c.ps.s with g :=
    { t.c.ps.s.g with evs := t.c.ps.s.g.evs ++ [e] } } } } }

/-- casting with a target; a cast that happened emits "stack object targets tgt" (115.10). -/
def castTE (cost : Nat → Cost) (sorc : Nat → Bool) (legalT : Game → Nat → Bool) (m : Bool)
    (t : TgS) (pl i tgt : Nat) : TgS :=
  let t' := castT cost sorc legalT m t pl i tgt
  if t'.tg.length = t.tg.length then t' else addEv t' (.target t.c.ps.s.g.fresh tgt pl 0)

/-- every cast that happened leaves a target event naming the caster -/
theorem castTE_event (cost sorc legalT m) (t : TgS) (pl i tgt : Nat)
    (h : (castT cost sorc legalT m t pl i tgt).tg.length ≠ t.tg.length) :
    Event.target t.c.ps.s.g.fresh tgt pl 0 ∈ (castTE cost sorc legalT m t pl i tgt).c.ps.s.g.evs := by
  simp [castTE, h, addEv]

/-- a refused cast emits nothing -/
theorem castTE_refused (cost sorc legalT m) (t : TgS) (pl i tgt : Nat)
    (h : (castT cost sorc legalT m t pl i tgt).tg.length = t.tg.length) :
    castTE cost sorc legalT m t pl i tgt = castT cost sorc legalT m t pl i tgt := by
  simp [castTE, h]

/-- 702.21a: ward triggers when the object becomes the target of something an opponent controls. -/
def wardPat (ward : Nat → Bool) : GPat := fun o e =>
  match e with
  | .target _ t c _ => o.p.id == t && ward o.p.id && c != o.p.ctrl
  | _ => false

theorem ward_triggers (ward : Nat → Bool) (o : GO) (s c : Nat) (ix : Nat) (hw : ward o.p.id = true) (hc : c ≠ o.p.ctrl) :
    wardPat ward o (.target s o.p.id c ix) = true := by simp [wardPat, hw, hc]

theorem ward_own_quiet (ward : Nat → Bool) (o : GO) (s ix : Nat) :
    wardPat ward o (.target s o.p.id o.p.ctrl ix) = false := by simp [wardPat]

/-! ## 702.16c joined to 704.5m/n: protection makes the SBA remove the attachment -/

/-- an Aura attached to something with protection from it goes to the graveyard (704.5m) -/
theorem prot_aura_dies (prot col : Nat → Nat) (base : Bool) (g : SB.G) (o : SB.Perm) (t : Nat)
    (ha : o.aura = true) (hat : o.attached = some t)
    (hok : o.attachOK = attachOKP prot col base t o.id) (hs : shields prot col t o.id = true) :
    SB.dies g o = true := by
  have : o.attachOK = false := by rw [hok]; exact prot_attach prot col base t o.id hs
  simp [SB.dies, ha, hat, this]

/-- Equipment/Fortification attached to something with protection from it becomes unattached (704.5n) -/
theorem prot_equip_falls (prot col : Nat → Nat) (base : Bool) (g : SB.G) (o : SB.Perm) (t : Nat)
    (ha : o.aura = false) (hat : o.attached = some t)
    (hok : o.attachOK = attachOKP prot col base t o.id) (hs : shields prot col t o.id = true) :
    SB.unatt g o = true := by
  have : o.attachOK = false := by rw [hok]; exact prot_attach prot col base t o.id hs
  simp [SB.unatt, ha, hat, this]

end CR.Gm
