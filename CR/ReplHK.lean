import CR.ReplKeep
import CR.HookKeepP1
/-! Core item 2: the one replacement step (ReplGame.replT) keeps HKD (entry hooks kept). -/
namespace CR.ReplKeep
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame CR.HookKeep CR.HookKeepP1

theorem loseWb_hk : ∀ (S : List Nat) (g : Game), HK g (loseWb S g)
  | [], g => HK.refl g
  | p :: S, g => by
    have h1 : HK g (ReplGame.wbG (traceG g (.lose p)) g) := by
      unfold ReplGame.wbG; split
      · exact HK.refl _
      · exact ⟨rfl, rfl, by simp [rTag, KwSneak.sneakTgtTag]⟩
    exact h1.trans (loseWb_hk S _)

theorem wbF_hk (ev : Game → Option REv) (g : Game) : HK g (wbF ev g) := by
  unfold wbF; split
  · exact HK.refl _
  · unfold prevLog ReplGame.wbG; split <;> split
    all_goals first | exact HK.refl _ | exact ⟨rfl, rfl, by simp [rTag, KwSneak.sneakTgtTag]⟩

theorem idb_HKD : HKD (.book (fun g => g) id_book) := fun g => HK.refl g

theorem evT_HKD (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI)
    (hd : ∀ e, HKD (dk e)) (ho : HKD orig) : HKD (evT ev dk orig) :=
  evT_all HKD (fun _ _ h => h) (fun _ _ ha hb => ⟨ha, hb⟩) ev dk orig (wbF_hk ev) hd ho

theorem rep_HKD (e : EffI) (h : HKD e) : ∀ n, HKD (rep e n) :=
  rep_all HKD (fun _ _ ha hb => ⟨ha, hb⟩) idb_HKD e h

theorem dkG_HKD (mk : Nat → Zone → EffI) (tok : Nat → EffI) (hm : ∀ i z, HKD (mk i z))
    (ht : ∀ n, HKD (tok n)) : ∀ e, HKD (dkG mk tok e) :=
  dkG_all HKD (fun _ _ ha hb => ⟨ha, hb⟩) idb_HKD (fun _ => fun g => HK.refl g) (fun _ _ => trivial)
    (fun _ _ => fun g => ⟨rfl, rfl, by simp [ctlRow, lsTag, KwSneak.sneakTgtTag]⟩) (fun _ => trivial) (fun _ _ => trivial) (fun i k g => by
      unfold actBook
      split
      · exact ⟨rfl, rfl, by simp [regeneratedTag, KwSneak.sneakTgtTag]⟩
      · exact HK.refl g)
    (fun _ _ he hk => ⟨he, hk⟩) (fun _ _ => fun g => HK.refl g) (fun _ => fun g => ⟨rfl, rfl, List.prefix_refl _⟩) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ => trivial) (fun _ _ => trivial) mk tok hm ht

private theorem replToken_HKD (p : SB.Perm) : HKD (replToken p) := by
  intro n
  refine ⟨?_, rep_HKD (.token p) trivial n⟩
  intro g
  unfold tokenCreationWriteBack
  split
  · exact HK.refl _
  · unfold ReplGame.wbG
    split
    · exact HK.refl _
    · exact ⟨rfl, rfl, by simp [rTag, KwSneak.sneakTgtTag]⟩

/-! ## HKD -/


private theorem replacePrimitive_HKD  (source : Nat) (q : Prim) :
    HKD (replacePrimitive source q) := by
  have decode : ∀ e, HKD (decodePrimitive source e) :=
    dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)
  refine replacePrimitive_all HKD (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    source q (evT_HKD _ _ _ decode trivial) ?_ trivial decode
  intro g
  unfold effectDamageWriteBack prevLog ReplGame.wbG
  dsimp only
  split <;> split
  all_goals first | exact HK.refl _ | exact ⟨rfl, rfl, by simp [rTag, KwSneak.sneakTgtTag]⟩

private theorem departureReturns_HKD (effect : EffI) (valid : HKD effect) :
    HKD (withPhaseReturns (withExileReturns effect)) := by
  apply departureReturns_all HKD (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    _ _ _ trivial effect valid
  · intro cursor g
    dsimp only [consumeExileReturns]
    split
    · exact HK.refl _
    · exact ⟨rfl, rfl, by simp [exileReturnLinkTag, KwSneak.sneakTgtTag]⟩
  · intro cursor g
    dsimp only [takePhaseReturns]
    split
    · exact HK.refl _
    · exact ⟨rfl, rfl, by simp [phUntilTag, KwSneak.sneakTgtTag]⟩
  · intro card present
    change HKD (if present = 1 then evT _ _ _ else EffI.prims 0 [])
    split
    · exact evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
    · trivial

private theorem replFirst_HKD (q : GO → Bool) (z : Zone) : HKD (replFirst q z) := by
  have decode : ∀ e, HKD (dkG (fun i to => .move i to) (fun _ => .first q z) e) :=
    dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)
  refine replFirst_all HKD (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩) q z
    (evT_HKD _ _ _ decode trivial) trivial trivial decode ?_ (fun _ _ _ _ g => ?_)
  · intro card g
    change HK g (ReplGame.wbG (discardTrace g card) g)
    unfold ReplGame.wbG
    split
    · exact HK.refl _
    · exact ⟨rfl, rfl, by simp [rTag, KwSneak.sneakTgtTag]⟩
  · exact ⟨rfl, rfl, List.prefix_refl _⟩

private theorem attractionArrival_HKD (read : Game → Option REv) (effect : EffI)
    (valid : HKD effect) : HKD (withAttractionArrival read effect) :=
  attractionArrival_all (HKD) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    (fun old start g => by
      obtain ⟨ext, frame, keep⟩ := markJunkyardArrival_extOnly old start g
      rw [frame]
      refine ⟨rfl, rfl, ?_⟩
      change g.ext KwSneak.sneakTgtTag <+: ext KwSneak.sneakTgtTag
      rw [keep _ (by decide)]
      exact List.prefix_refl _) read effect valid

private theorem preparedEntries_HKD (effect : EffI) (valid : HKD effect) :
    HKD (withPreparedEntries effect) :=
  preparedEntries_all (HKD) (fun _ _ h => h) (fun _ _ a b => ⟨a, b⟩)
    (fun _ => ⟨trivial, trivial⟩) trivial effect valid

theorem replT_HKD : ∀ e, HKD e → HKD (replT e)
  | .prims src ps, _ =>
      foldr_seq HKD (fun _ _ a b => ⟨a, b⟩) (replacePrimitive src)
        (.prims src []) (replacePrimitive_HKD src) trivial ps
  | .primsK src ps, _ =>
      foldr_seq HKD (fun _ _ a b => ⟨a, b⟩) (replacePrimitive src)
        (.prims src []) (replacePrimitive_HKD src) trivial ps
  | .draw pl, _ => evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .leave t z, _ => departureReturns_HKD _
      (attractionArrival_HKD _ _ (evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial))
  | .move t z, _ => departureReturns_HKD _
      (preparedEntries_HKD _ (attractionArrival_HKD _ _
        (evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)))
  | .first q z, _ => departureReturns_HKD _ (preparedEntries_HKD _ (attractionArrival_HKD _ _ (replFirst_HKD q z)))
  | .destroy t rz, _ => departureReturns_HKD _
      (evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)
  | .sacrifice t rz, _ => departureReturns_HKD _
      (attractionArrival_HKD _ _ (evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial))
  | .token p, _ => replToken_HKD p
  | .tokenOf pk, _ => by
    intro p
    cases p with
    | none => exact HK.refl
    | some p =>
      change HKD (if p.nonperm then .book id id_book else replToken p)
      split
      · exact HK.refl
      · exact replToken_HKD p
  | .seq a b, h => ⟨replT_HKD a h.1, replT_HKD b h.2⟩
  | .under e pl, h => replT_HKD e h
  | .bind e k, h => ⟨replT_HKD e h.1, fun n => replT_HKD (k n) (h.2 n)⟩
  | .choose _ _ _ _ _ _ o, h => fun i => replT_HKD (o i) (h i)
  | .look r k, h => fun i => replT_HKD (k i) (h i)
  | .lookToken r k, h => fun i => replT_HKD (k i) (h i)
  | .tap _ _, h => evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .control _ _, h => fun n => match n with
      | 0 => h
      | _ + 1 => ⟨h, HK.refl⟩
  | .animate _, h => h
  | .typeC _ _ _ _ _ _ _ _, h => h
  | .fromOut _ _ _, _ => preparedEntries_HKD _ (by
    intro selected
    cases selected with
    | zero => trivial
    | succ _ =>
      intro _
      exact evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial)
  | .joinAtk _ _ _, h => h
  | .desig _ _ _, h => h
  | .book _ _, h => h
  | .gen _ _ _ _, h => h
  | .lose who, _ => by show HKD (loseT who); exact lookL_all HKD (fun _ _ h => h) (saved who) _ (fun S => ⟨loseWb_hk S, trivial⟩)
  | .delay _ _ _ _ _, h => h
  | .attach _ _, h => evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .attachP _ _, h => evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .putOnto _ _, _ => preparedEntries_HKD _ (attractionArrival_HKD _ _ (evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial))
  | .putOntoC _, _ => preparedEntries_HKD _ (attractionArrival_HKD _ _ (evT_HKD _ _ _ (dkG_HKD _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial))
  | .bottom _ _, h => h
  | .arrange _ _ _ _ _, h => h
  | .prepareCopy _ _, h | .offerCopy _ _, h | .emblem _, h => h

end CR.ReplKeep
