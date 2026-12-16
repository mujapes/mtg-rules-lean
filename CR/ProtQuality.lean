import CR.GameValidP3

/-!
# GAP 145 (702.16a): protection quality = predicate on the SOURCE's current characteristics,
in whatever zone the source is (spell on stack by its type, permanent by current type); a card
name only hits when the quality is stated as a name.
# GAP 146 (702.16b-e): DEBT = one predicate, four consumers: Damage prevented, Enchanted/Equipped
(attach), Blocked, Targeted. "from everything"/"from a player" only change the predicate.
# GAP 147 (702.16n/p): "doesn't remove X" = per-instance exempt set; Benevolent Blessing-style
exemptions freeze the attached set when the effect starts.
-/
namespace CR.ProtQuality

structure Src where
  id : Nat
  ctrl : Nat
  types : List String       -- current characteristics in its current zone
  colors : List String
  name : String

inductive Q | type (t : String) | color (c : String) | named (n : String) | player (p : Nat) | everything

def hits (s : Src) : Q → Bool
  | .type t => s.types.contains t
  | .color c => s.colors.contains c
  | .named n => s.name == n
  | .player p => s.ctrl == p
  | .everything => true

/-- the single DEBT predicate -/
def shields (qs : List Q) (s : Src) : Bool := qs.any (hits s)

def canTarget (qs : List Q) (s : Src) : Bool := !shields qs s
def canBlock  (qs : List Q) (blocker : Src) : Bool := !shields qs blocker
def dmgAfter  (qs : List Q) (s : Src) (n : Nat) : Nat := if shields qs s then 0 else n
/-- attachment stays unless shielded AND not in this instance's exempt set (snapshot ids) -/
def attachStays (qs : List Q) (exempt : List Nat) (a : Src) : Bool := !shields qs a || exempt.contains a.id

/-- general: all four consumers agree, they read only `shields` -/
theorem debt_uniform (qs : List Q) (s : Src) (n : Nat) (h : shields qs s = true) :
    canTarget qs s = false ∧ canBlock qs s = false ∧ dmgAfter qs s n = 0 ∧ attachStays qs [] s = false := by
  simp [canTarget, canBlock, dmgAfter, attachStays, h]

theorem no_prot_noop (qs : List Q) (s : Src) (n) (h : shields qs s = false) :
    canTarget qs s = true ∧ dmgAfter qs s n = n ∧ attachStays qs [] s = true := by
  simp [canTarget, dmgAfter, attachStays, h]

/-- 702.16p: exempt (snapshotted) attachments stay even when shielded -/
theorem exempt_stays (qs ex) (a : Src) (h : ex.contains a.id = true) : attachStays qs ex a = true := by
  simp_all [attachStays]

/-- 145: a name-quality never hits by type, a type-quality never by name -/
example : hits ⟨1, 0, ["Instant"], [], "Lightning Bolt"⟩ (.type "Lightning Bolt") = false := rfl
example : hits ⟨1, 0, ["Instant"], [], "Lightning Bolt"⟩ (.named "Lightning Bolt") = true := rfl

open CR.Gm CR.GameValid

inductive AttachmentExemption where
  | aura (id : Nat)
  | allAuras
  | alreadyAttached (permitted : GO → Bool)

/-- Register the exception of one protection instance. The caller
supplies the same source and lifetime as that protection effect. -/
def exemptProtectionAttachments (source ending : Int) (host quality : Nat)
    (exemption : AttachmentExemption) : EffI :=
  .book (fun g =>
    let ids := match exemption with
      | .aura id => [(id : Int)]
      | .allAuras => [-1]
      | .alreadyAttached permitted =>
        (g.objs.filter (fun o => onBf o && o.p.attached == some host &&
          permitted o && Qual.hits g quality o.p)).map (fun (o : GO) => (o.p.id : Int))
    let rows := ids.map (fun id => [(host : Int), id, (quality : Int), source, ending, (g.fresh : Int)])
    { g with
      fresh := g.fresh + 1
      ext := fun tag => if tag = attachmentProtectionTag then rows ++ g.ext tag else g.ext tag })
    (fun _ => ⟨rfl, Nat.le_succ _, rfl, rfl, rfl⟩)

theorem exemption_records_existing_attachment (source ending : Int) (host quality : Nat)
    (permitted : GO → Bool) (g : Game) (attachment : GO)
    (present : attachment ∈ g.objs) (battlefield : onBf attachment = true)
    (attached : attachment.p.attached = some host) (included : permitted attachment = true)
    (hit : Qual.hits g quality attachment.p = true) :
    [(host : Int), (attachment.p.id : Int), (quality : Int), source, ending, (g.fresh : Int)] ∈
      ((exemptProtectionAttachments source ending host quality (.alreadyAttached permitted)).run g).ext
        attachmentProtectionTag := by
  simp only [exemptProtectionAttachments, EffI.run, ite_true]
  apply List.mem_append_left
  apply List.mem_map_of_mem
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨present, by simp [battlefield, attached, included, hit]⟩

/-- Exemption rows do not permit a new attachment. -/
theorem new_attachment_still_checked (g : Game) (host attachment : GO)
    (new : attachment.p.attached ≠ some host.p.id) :
    protFromAttachment g host attachment = protFrom g host attachment.p := by
  simp [protFromAttachment, new]

private def protectionExample (instances : Nat) : Game :=
  let face : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1,
      kwp := List.replicate instances (SB.Flag.protection, 0) }
  let host : GO := { zone := .battlefield, p := face }
  let aura : GO := { zone := .battlefield, p := { face with id := 2, attached := some 1, aura := true, kwp := [] } }
  { objs := [host, aura], pls := [], fresh := 3 }

example :
    let game := (exemptProtectionAttachments 2 (-1) 1 0 (.aura 2)).run (protectionExample 1)
    shieldAtt game 1 2 = false := by
  simp (disch := decide) [exemptProtectionAttachments, protectionExample, EffI.run, shieldAtt, objById,
    protFromAttachment, attachmentProtectionTag, attachmentProtectionExemptions,
    kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase, downNow, kwPEffsOf, keywordBanMask,
    l1, l1Hit, lsAllK, l1G, rowsK, chars, order, List.mergeSort,
    Qual.hits, lsOnBf, lsLive, attachmentHostInRange, battlefieldPermanentInRange] <;> decide

example :
    let game := (exemptProtectionAttachments 2 (-1) 1 0 (.aura 2)).run (protectionExample 2)
    shieldAtt game 1 2 = true := by
  simp (disch := decide) [exemptProtectionAttachments, protectionExample, EffI.run, shieldAtt, objById,
    protFromAttachment, attachmentProtectionTag, attachmentProtectionExemptions,
    kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase, downNow, kwPEffsOf, keywordBanMask,
    l1, l1Hit, lsAllK, l1G, rowsK, chars, order, List.mergeSort,
    Qual.hits, lsOnBf, lsLive, attachmentHostInRange, battlefieldPermanentInRange] <;> decide

end CR.ProtQuality
