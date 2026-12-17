import CR.ReplKeep
import CR.FcastRunP1
/-! Core item 2: the one replacement step (ReplGame.replT) keeps NG (no new cast permissions). -/
namespace CR.ReplKeep
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame CR.FcastRun

theorem loseWb_fcast : ∀ (S : List Nat) (g : Game), (loseWb S g).fcast = g.fcast
  | [], _ => rfl
  | p :: S, g => by
    show (loseWb S (ReplGame.wbG _ g)).fcast = _
    rw [loseWb_fcast S]; unfold ReplGame.wbG; split <;> rfl

theorem wbF_fcast (ev : Game → Option REv) (g : Game) : (wbF ev g).fcast = g.fcast := by
  unfold wbF; split
  · rfl
  · unfold prevLog ReplGame.wbG; split <;> split <;> rfl

theorem evT_NG (P) (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI)
    (hd : ∀ e, NG P (dk e)) (ho : NG P orig) : NG P (evT ev dk orig) :=
  evT_all (NG P) (fun _ _ h => h) (fun _ _ ha hb => ⟨ha, hb⟩) ev dk orig
    (fun g x hx => .inl (by rw [wbF_fcast] at hx; exact hx)) hd ho

theorem idb_NG (P) : NG P (.book (fun g => g) id_book) := fun _ _ hx => .inl hx

theorem rep_NG (P) (e : EffI) (h : NG P e) : ∀ n, NG P (rep e n) :=
  rep_all (NG P) (fun _ _ ha hb => ⟨ha, hb⟩) (idb_NG P) e h

theorem dkG_NG (P) (mk : Nat → Zone → EffI) (tok : Nat → EffI) (hm : ∀ i z, NG P (mk i z))
    (ht : ∀ n, NG P (tok n)) : ∀ e, NG P (dkG mk tok e) :=
  dkG_all (NG P) (fun _ _ ha hb => ⟨ha, hb⟩) (idb_NG P) (fun _ => fun _ _ hx => .inl hx) (fun _ _ => trivial)
    (fun _ _ => fun _ _ hx => .inl hx) (fun _ => trivial) (fun _ _ => trivial) (fun i k g x hx => .inl (by simpa [actBook_fcast] using hx))
    (fun _ _ he hk => ⟨he, hk⟩) (fun _ _ => fun _ _ hx => .inl hx) (fun _ => fun _ _ hx => .inl hx) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) mk tok hm ht
private theorem replToken_NG (P) (p : SB.Perm) : NG P (replToken p) := by
  intro n
  refine ⟨?_, rep_NG P (.token p) trivial n⟩
  intro g x found
  have same : (tokenCreationWriteBack p g).fcast = g.fcast := by
    unfold tokenCreationWriteBack
    split
    · rfl
    · unfold ReplGame.wbG; split <;> rfl
  exact .inl (same ▸ found)

/-! ## NG -/


private theorem replacePrimitive_NG (P) (source : Nat) (q : Prim) :
    NG P (replacePrimitive source q) := by
  have decode : ∀ e, NG P (decodePrimitive source e) :=
    dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)
  refine replacePrimitive_all (NG P) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    source q (evT_NG P _ _ _ decode trivial) ?_ trivial decode
  intro g x found
  have same : (effectDamageWriteBack (.prim source q) g).fcast = g.fcast := by
    unfold effectDamageWriteBack prevLog ReplGame.wbG
    dsimp only
    split <;> split <;> rfl
  exact .inl (same ▸ found)

private theorem departureReturns_NG (P) (effect : EffI) (valid : NG P effect) :
    NG P (withPhaseReturns (withExileReturns effect)) := by
  apply departureReturns_all (NG P) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    _ _ _ trivial effect valid
  · intro cursor g permission present
    apply Or.inl
    dsimp only [consumeExileReturns] at present
    split at present <;> exact present
  · intro cursor g permission present
    apply Or.inl
    dsimp only [takePhaseReturns] at present
    split at present <;> exact present
  · intro card present
    change NG P (if present = 1 then evT _ _ _ else EffI.prims 0 [])
    split
    · exact evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
    · trivial

private theorem replFirst_NG (P) (q : GO → Bool) (z : Zone) : NG P (replFirst q z) := by
  have decode : ∀ e, NG P (dkG (fun i to => .move i to) (fun _ => .first q z) e) :=
    dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)
  refine replFirst_all (NG P) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩) q z
    (evT_NG P _ _ _ decode trivial) trivial trivial decode ?_ (fun _ _ _ _ _ _ hx => .inl hx)
  intro card g x hx
  have unchanged : (ReplGame.wbG (discardTrace g card) g).fcast = g.fcast := by
    unfold ReplGame.wbG
    split <;> rfl
  exact .inl (by simpa only [unchanged] using hx)

private theorem attractionArrival_NG (P : Pm → Prop) (read : Game → Option REv) (effect : EffI)
    (valid : NG P effect) : NG P (withAttractionArrival read effect) :=
  attractionArrival_all (NG P) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    (fun old start g x hx => by
      obtain ⟨ext, frame, keep⟩ := markJunkyardArrival_extOnly old start g
      exact .inl (by simpa only [frame] using hx)) read effect valid

private theorem preparedEntries_NG (P : Pm → Prop) (effect : EffI) (valid : NG P effect) :
    NG P (withPreparedEntries effect) :=
  preparedEntries_all (NG P) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    (fun _ => ⟨trivial, trivial⟩) trivial effect valid

theorem replT_NG (P) : ∀ e, NG P e → NG P (replT e)
  | .prims src ps, _ =>
      foldr_seq (NG P) (fun _ _ a b => ⟨a, b⟩) (replacePrimitive src)
        (.prims src []) (replacePrimitive_NG P src) trivial ps
  | .primsK src ps, _ =>
      foldr_seq (NG P) (fun _ _ a b => ⟨a, b⟩) (replacePrimitive src)
        (.prims src []) (replacePrimitive_NG P src) trivial ps
  | .draw pl, _ => evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .leave t z, _ => departureReturns_NG P _
      (attractionArrival_NG P _ _ (evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial))
  | .move t z, _ => departureReturns_NG P _
      (preparedEntries_NG P _ (attractionArrival_NG P _ _
        (evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)))
  | .first q z, _ => departureReturns_NG P _ (preparedEntries_NG P _ (attractionArrival_NG P _ _ (replFirst_NG P q z)))
  | .destroy t rz, _ => departureReturns_NG P _
      (evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)
  | .sacrifice t rz, _ => departureReturns_NG P _
      (attractionArrival_NG P _ _ (evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial))
  | .token p, _ => replToken_NG P p
  | .tokenOf pk, _ => by
    intro p
    cases p with
    | none => exact fun _ _ hx => Or.inl hx
    | some p =>
      change NG P (if p.nonperm then .book id id_book else replToken p)
      split
      · exact fun _ _ hx => Or.inl hx
      · exact replToken_NG P p
  | .seq a b, h => ⟨replT_NG P a h.1, replT_NG P b h.2⟩
  | .under e pl, h => replT_NG P e h
  | .bind e k, h => ⟨replT_NG P e h.1, fun n => replT_NG P (k n) (h.2 n)⟩
  | .choose _ _ _ _ _ _ o, h => fun i => replT_NG P (o i) (h i)
  | .look r k, h => fun i => replT_NG P (k i) (h i)
  | .lookToken r k, h => fun i => replT_NG P (k i) (h i)
  | .tap _ _, h => evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .control _ _, h => fun n => match n with
      | 0 => h
      | _ + 1 => ⟨h, fun _ _ present => .inl present⟩
  | .animate _, h => h
  | .typeC _ _ _ _ _ _ _ _, h => h
  | .fromOut _ _ _, _ => preparedEntries_NG P _ (by
    intro selected
    cases selected with
    | zero => trivial
    | succ _ =>
      intro _
      exact evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)
  | .joinAtk _ _ _, h => h
  | .desig _ _ _, h => h
  | .book _ _, h => h
  | .gen _ _ _ _, h => h
  | .lose who, _ => by show NG P (loseT who); exact lookL_all (NG P) (fun _ _ h => h) (saved who) _ (fun S => ⟨fun g x hx => .inl (by rw [loseWb_fcast] at hx; exact hx), trivial⟩)
  | .delay _ _ _ _ _, h => h
  | .attach _ _, h => evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .attachP _ _, h => evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .putOnto _ _, _ => preparedEntries_NG P _ (attractionArrival_NG P _ _ (evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial))
  | .putOntoC _, _ => preparedEntries_NG P _ (attractionArrival_NG P _ _ (evT_NG P _ _ _ (dkG_NG P _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial))
  | .bottom _ _, h => h
  | .arrange _ _ _ _ _, h => h
  | .prepareCopy _ _, h | .offerCopy _ _, h | .emblem _, h => h

private theorem guardInstruction_NG (P : Pm → Prop) (allowed : Game → Bool)
    (effect : EffI) (safe : NG P effect) : NG P (guardInstruction allowed effect) := by
  intro result
  change NG P (if result = 1 then effect else .prims 0 [])
  split
  · exact safe
  · trivial

private theorem guardPrimitives_NG (P : Pm → Prop) (protector : Game → Nat → Option Nat) (controller source : Nat) (keywordAware : Bool) :
    ∀ parts, NG P (guardPrimitives protector controller source keywordAware parts)
  | [] => trivial
  | part :: rest => by
    refine ⟨guardInstruction_NG P _ _ ?_, guardPrimitives_NG P protector _ _ _ rest⟩
    cases keywordAware <;> trivial

theorem guardEffectRange_NG (P : Pm → Prop) (protector : Game → Nat → Option Nat) (controller : Nat) :
    ∀ effect, NG P effect → NG P (guardEffectRange protector controller effect)
  | .prims source parts, _ => guardPrimitives_NG P protector controller source false parts
  | .primsK source parts, _ => guardPrimitives_NG P protector controller source true parts
  | .seq left right, h =>
    ⟨guardEffectRange_NG P protector controller left h.1, guardEffectRange_NG P protector controller right h.2⟩
  | .under e _, h => guardInstruction_NG P _ _ (guardEffectRange_NG P protector controller e h)
  | .bind e next, h =>
    ⟨guardEffectRange_NG P protector controller e h.1, fun value => guardEffectRange_NG P protector controller (next value) (h.2 value)⟩
  | .choose _ _ _ _ _ _ next, h => fun i => guardEffectRange_NG P protector controller (next i) (h i)
  | .look _ next, h => fun i => guardEffectRange_NG P protector controller (next i) (h i)
  | .lookToken read next, h => fun i => guardEffectRange_NG P protector controller (next i) (h i)
  | .leave _ _, h | .move _ _, h | .tap _ _, h | .animate _, h | .typeC _ _ _ _ _ _ _ _, h
  | .joinAtk _ _ _, h | .desig _ _ _, h | .destroy _ _, h | .sacrifice _ _, h | .putOntoC _, h
  | .draw _, h | .emblem _, h | .prepareCopy _ _, h | .offerCopy _ _, h | .bottom _ _, h | .arrange _ _ _ _ _, h | .fromOut _ _ _, h
  | .control _ _, h | .attachP _ _, h | .attach _ _, h | .putOnto _ _, h =>
    guardInstruction_NG P _ _ h
  | .book _ _, h | .lose _, h | .token _, h | .tokenOf _, h
  | .delay _ _ _ _ _, h => h
  | .gen _ _ _ _, h => h
  | .first _ _, _ => by
    intro selection
    cases selection <;> trivial

theorem rangedReplacement_NG (P : Pm → Prop) (protector : Game → Nat → Option Nat) (controller : Nat) (effect : EffI) (h : NG P effect) :
    NG P (rangedReplacement protector controller effect) :=
  guardEffectRange_NG P protector controller _ (replT_NG P _ (guardEffectRange_NG P protector controller _ h))

end CR.ReplKeep
