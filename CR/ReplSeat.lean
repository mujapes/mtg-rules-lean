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

theorem replT_seat (n : Nat) : ∀ e, e.seatOK n → (replT e).seatOK n
  | .prims src ps, _ =>
      foldr_seq (EffI.seatOK n) (fun _ _ ha hb => ⟨ha, hb⟩) (fun q => evT (fun _ => some (.prim src q)) (dkG (fun i z => .move i z) (fun _ => .prims src [])) (.primsK src [q])) (.prims src []) (fun _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) (by trivial)) (by trivial) ps
  | .primsK src ps, _ =>
      foldr_seq (EffI.seatOK n) (fun _ _ ha hb => ⟨ha, hb⟩) (fun q => evT (fun _ => some (.prim src q)) (dkG (fun i z => .move i z) (fun _ => .prims src [])) (.primsK src [q])) (.prims src []) (fun _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) (by trivial)) (by trivial) ps
  | .draw pl, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .leave t z, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .move t z, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .first q z, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .destroy t rz, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .sacrifice t rz, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => trivial)) trivial
  | .token p, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (rep_seat n _ h)) h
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
        exact evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (rep_seat n (.token p) hs)) hs
  | .seq a b, h => ⟨replT_seat n a h.1, replT_seat n b h.2⟩
  | .under e pl, h => ⟨replT_seat n e h.1, h.2⟩
  | .bind e k, h => ⟨replT_seat n e h.1, fun m => replT_seat n (k m) (h.2 m)⟩
  | .choose _ _ _ _ _ _ o, h => fun i => replT_seat n (o i) (h i)
  | .look r k, h => fun i => replT_seat n (k i) (h i)
  | .lookToken r k, h => fun g => replT_seat n (k (r g)) (h g)
  | .tap _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .control _ _, h => h
  | .animate _, h => h
  | .typeC _ _ _ _ _ _ _ _, h => h
  | .fromOut _ _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => h) (fun _ => h)) h
  | .joinAtk _ _ _, h => h
  | .desig _ _ _, h => h
  | .book _ _, h => h
  | .gen _ _ _ _, h => h
  | .lose who, _ => by show (loseT who).seatOK n; exact lookL_all (EffI.seatOK n) (fun _ _ h => h) (saved who) _ (fun _ => ⟨trivial, trivial⟩)
  | .delay _ _ _ _ _, h => h
  | .attach _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .attachP _ _, h => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => trivial) (fun _ => h)) h
  | .putOnto _ _, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial
  | .putOntoC _, _ => evT_seat n _ _ _ (dkG_seat n _ _ (fun _ _ => by split <;> trivial) (fun _ => trivial)) trivial
  | .bottom _ _, h => h
  | .arrange _ _ _ _, h => h
  | .emblem _, h => h

end CR.ReplKeep
