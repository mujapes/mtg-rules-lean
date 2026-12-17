import CR.ReplKeep
import CR.SeatOKP1
/-! Core item 2: the one replacement step (ReplGame.replT) keeps seatOK (only seats get objects). -/
namespace CR.ReplKeep
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame CR.SeatOK

theorem evT_seat (n : Nat) (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI)
    (hd : ∀ e, (dk e).seatOK n) (ho : orig.seatOK n) : (evT ev dk orig).seatOK n :=
  evT_all (EffI.seatOK n) (fun _ _ h => h) (fun _ _ ha hb => ⟨ha, hb⟩) ev dk orig trivial hd ho

theorem rep_seat (n : Nat) (e : EffI) (h : e.seatOK n) : ∀ k, (rep e k).seatOK n :=
  rep_all (EffI.seatOK n) (fun _ _ ha hb => ⟨ha, hb⟩) trivial e h

theorem dkG_seat (n : Nat) (mk : Nat → Zone → EffI) (tok : Nat → EffI) (hm : ∀ i z, (mk i z).seatOK n)
    (ht : ∀ k, (tok k).seatOK n) : ∀ e, (dkG mk tok e).seatOK n :=
  dkG_all (EffI.seatOK n) (fun _ _ ha hb => ⟨ha, hb⟩) trivial (fun _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ he hk => ⟨he, hk⟩) (fun _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) mk tok hm ht
/-! ## seatOK -/

private theorem replacePrimitive_seat (n : Nat) (source : Nat) (q : Prim) :
    (replacePrimitive source q).seatOK n := by
  have decode : ∀ e, (decodePrimitive source e).seatOK n :=
    dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)
  exact replacePrimitive_all (EffI.seatOK n) (fun _ _ h => h)
    (fun _ _ a b => ⟨a, b⟩) source q (evT_seat n _ _ _ decode trivial) trivial trivial decode

private theorem returnExiledCard_seat (n card : Nat) : (returnExiledCard card).seatOK n := by
  intro present
  change (if present = 1 then evT _ _ _ else EffI.prims 0 []).seatOK n
  split
  · exact evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  · trivial

private theorem replFirst_seat (n : Nat) (q : GO → Bool) (z : Zone) :
    (replFirst q z).seatOK n := by
  have decode : ∀ e, (dkG (fun i to => .move i to) (fun _ => .first q z) e).seatOK n :=
    dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)
  exact replFirst_all (EffI.seatOK n) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩) q z
    (evT_seat n _ _ _ decode trivial) trivial trivial decode (fun _ => trivial)
    (fun _ _ _ _ => trivial)

private theorem departureReturns_seat (n : Nat) (effect : EffI) (safe : effect.seatOK n) :
    (withPhaseReturns (withExileReturns effect)).seatOK n := by
  have exiles : (withExileReturns effect).seatOK n := by
    intro cursor
    cases cursor with
    | zero => exact safe
    | succ start =>
      refine ⟨safe, lookL_all (EffI.seatOK n) (fun _ _ h => h) _ _ ?_⟩
      intro cards
      constructor
      · trivial
      · induction cards with
        | nil => trivial
        | cons card rest ih => exact ⟨returnExiledCard_seat n card, ih⟩
  intro cursor
  cases cursor with
  | zero => exact exiles
  | succ start => exact ⟨exiles, trivial⟩

private theorem attractionArrival_seat (n : Nat) (read : Game → Option REv) (effect : EffI)
    (valid : effect.seatOK n) : (withAttractionArrival read effect).seatOK n :=
  attractionArrival_all (EffI.seatOK n) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    (fun _ _ => trivial) read effect valid

private theorem preparedEntries_seat (n : Nat) (effect : EffI) (valid : effect.seatOK n) :
    (withPreparedEntries effect).seatOK n :=
  preparedEntries_all (EffI.seatOK n) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    (fun _ => ⟨trivial, trivial⟩) trivial effect valid

theorem replT_seat (n : Nat) : ∀ e, e.seatOK n → (replT e).seatOK n
  | .prims src ps, _ =>
      foldr_seq (EffI.seatOK n) (fun _ _ a b => ⟨a, b⟩) (replacePrimitive src)
        (.prims src []) (replacePrimitive_seat n src) trivial ps
  | .primsK src ps, _ =>
      foldr_seq (EffI.seatOK n) (fun _ _ a b => ⟨a, b⟩) (replacePrimitive src)
        (.prims src []) (replacePrimitive_seat n src) trivial ps
  | .draw pl, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .leave t z, _ => departureReturns_seat n _
      (attractionArrival_seat n _ _ (evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial))
  | .move t z, _ => departureReturns_seat n _
      (preparedEntries_seat n _ (attractionArrival_seat n _ _
        (evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)))
  | .first q z, _ => departureReturns_seat n _ (preparedEntries_seat n _ (attractionArrival_seat n _ _ (replFirst_seat n q z)))
  | .destroy t rz, _ => departureReturns_seat n _
      (evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)
  | .sacrifice t rz, _ => departureReturns_seat n _
      (attractionArrival_seat n _ _ (evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial))
  | .token p, h => fun count => ⟨trivial, rep_seat n _ h count⟩
  | .tokenOf pk, h => by
    intro g
    cases hp : pk g with
    | none => trivial
    | some p =>
      have hs := h g p hp
      by_cases hn : p.nonperm = true
      · simp [replT, hp, EffI.seatOK, hn]
      · simp only [replT, hp, EffI.seatOK] at *
        have hf : p.nonperm = false := Bool.eq_false_iff.mpr hn
        simp only [hf, Bool.false_eq_true, ite_false]
        exact fun count => ⟨trivial, rep_seat n (.token p) hs count⟩
  | .seq a b, h => ⟨replT_seat n a h.1, replT_seat n b h.2⟩
  | .under e pl, h => ⟨replT_seat n e h.1, h.2⟩
  | .bind e k, h => ⟨replT_seat n e h.1, fun m => replT_seat n (k m) (h.2 m)⟩
  | .choose _ _ _ _ _ _ o, h => fun i => replT_seat n (o i) (h i)
  | .look r k, h => fun i => replT_seat n (k i) (h i)
  | .lookToken r k, h => fun g => replT_seat n (k (r g)) (h g)
  | .tap _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .control _ _, h => fun n => match n with
      | 0 => h
      | _ + 1 => ⟨h, trivial⟩
  | .animate _, h => h
  | .typeC _ _ _ _ _ _ _ _, h => h
  | .fromOut _ _ _, h => preparedEntries_seat n _ (by
    intro selected
    cases selected with
    | zero => trivial
    | succ _ =>
      intro _
      exact evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => h) (fun _ => h)) h)
  | .joinAtk _ _ _, h => h
  | .desig _ _ _, h => h
  | .book _ _, h => h
  | .gen _ _ _ _, h => h
  | .lose who, _ => by show (loseT who).seatOK n; exact lookL_all (EffI.seatOK n) (fun _ _ h => h) (saved who) _ (fun _ => ⟨trivial, trivial⟩)
  | .delay _ _ _ _ _, h => h
  | .attach _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .attachP _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .putOnto _ _, _ => preparedEntries_seat n _ (attractionArrival_seat n _ _ (evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial))
  | .putOntoC _, _ => preparedEntries_seat n _ (attractionArrival_seat n _ _ (evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial))
  | .bottom _ _, h => h
  | .arrange _ _ _ _ _, h => h
  | .prepareCopy _ _, h | .offerCopy _ _, h | .emblem _, h => h

private theorem guardInstruction_seat (n : Nat) (allowed : Game → Bool)
    (effect : EffI) (safe : effect.seatOK n) : (guardInstruction allowed effect).seatOK n := by
  intro result
  change (if result = 1 then effect else .prims 0 []).seatOK n
  split
  · exact safe
  · trivial

private theorem guardPrimitives_seat (n : Nat) (protector : Game → Nat → Option Nat) (controller source : Nat) (keywordAware : Bool) :
    ∀ parts, (guardPrimitives protector controller source keywordAware parts).seatOK n
  | [] => trivial
  | part :: rest => by
    refine ⟨guardInstruction_seat n _ _ ?_, guardPrimitives_seat n protector _ _ _ rest⟩
    cases keywordAware <;> trivial

theorem guardEffectRange_seat (n : Nat) (protector : Game → Nat → Option Nat) (controller : Nat) :
    ∀ effect, effect.seatOK n → (guardEffectRange protector controller effect).seatOK n
  | .prims source parts, _ => guardPrimitives_seat n protector controller source false parts
  | .primsK source parts, _ => guardPrimitives_seat n protector controller source true parts
  | .seq left right, h =>
    ⟨guardEffectRange_seat n protector controller left h.1, guardEffectRange_seat n protector controller right h.2⟩
  | .under e _, h => guardInstruction_seat n _ _ ⟨guardEffectRange_seat n protector controller e h.1, h.2⟩
  | .bind e next, h =>
    ⟨guardEffectRange_seat n protector controller e h.1, fun value => guardEffectRange_seat n protector controller (next value) (h.2 value)⟩
  | .choose _ _ _ _ _ _ next, h => fun i => guardEffectRange_seat n protector controller (next i) (h i)
  | .look _ next, h => fun i => guardEffectRange_seat n protector controller (next i) (h i)
  | .lookToken read next, h => fun i => guardEffectRange_seat n protector controller (next (read i)) (h i)
  | .leave _ _, h | .move _ _, h | .tap _ _, h | .animate _, h | .typeC _ _ _ _ _ _ _ _, h
  | .joinAtk _ _ _, h | .desig _ _ _, h | .destroy _ _, h | .sacrifice _ _, h | .putOntoC _, h
  | .draw _, h | .emblem _, h | .prepareCopy _ _, h | .offerCopy _ _, h | .bottom _ _, h | .arrange _ _ _ _ _, h | .fromOut _ _ _, h
  | .control _ _, h | .attachP _ _, h | .attach _ _, h | .putOnto _ _, h =>
    guardInstruction_seat n _ _ h
  | .book _ _, h | .lose _, h | .token _, h | .tokenOf _, h
  | .delay _ _ _ _ _, h => h
  | .gen _ _ _ _, h => h
  | .first _ _, _ => by
    intro selection
    cases selection <;> trivial

theorem rangedReplacement_seat (n : Nat) (protector : Game → Nat → Option Nat) (controller : Nat) (effect : EffI) (h : effect.seatOK n) :
    (rangedReplacement protector controller effect).seatOK n :=
  guardEffectRange_seat n protector controller _ (replT_seat n _ (guardEffectRange_seat n protector controller _ h))

end CR.ReplKeep
