import CR.ReplGame
/-!
# Core item 2: the one replacement step keeps the loop's effect-language conditions

`replT` (every event of an effect through `repl` on the game's rows) adds only `look`, `book` (the rows'
write-back: extension store tag 70 only), `gen` (regeneration / shield / enters-tapped: objects kept) and
instructions of the kinds the effect already had. So the conditions the loop proves its invariants from
carry over: NG (no new cast permissions), HKD (entry hooks kept), seatOK (only seats get objects).
-/
namespace CR.ReplKeep
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame

/-! ## look trees -/

theorem lookN_all (P : EffI → Prop) (hl : ∀ r k, (∀ i, P (k i)) → P (.look r k))
    (r : Game → List Nat) (k : List Nat → EffI) (hk : ∀ c, P (k c)) :
    ∀ m i acc, P (lookN r m i acc k) := by
  intro m; induction m with
  | zero => intro i acc; exact hk _
  | succ m ih => intro i acc; exact hl _ _ (fun v => ih _ _)

theorem lookL_all (P : EffI → Prop) (hl : ∀ r k, (∀ i, P (k i)) → P (.look r k))
    (r : Game → List Nat) (k : List Nat → EffI) (hk : ∀ c, P (k c)) : P (lookL r k) :=
  hl _ _ (fun n => lookN_all P hl r k hk n 0 [])


theorem foldr_seq {α : Type} (P : EffI → Prop) (hs : ∀ a b, P a → P b → P (.seq a b)) (F : α → EffI) (init : EffI)
    (hF : ∀ q, P (F q)) (hi : P init) : ∀ ps : List α, P (ps.foldr (fun q acc => .seq (F q) acc) init)
  | [] => hi
  | q :: qs => hs _ _ (hF q) (foldr_seq P hs F init hF hi qs)

theorem preparedEntries_all (P : EffI → Prop)
    (look : ∀ read next, (∀ i, P (next i)) → P (.look read next))
    (seq : ∀ a b, P a → P b → P (.seq a b))
    (prepare : ∀ id, P (prepareArrivedPermanent id))
    (empty : P (.prims 0 [])) (effect : EffI) (valid : P effect) :
    P (withPreparedEntries effect) := by
  unfold withPreparedEntries
  apply look
  intro cursor
  cases cursor with
  | zero => exact valid
  | succ cursor =>
    apply seq _ _ valid
    apply lookL_all P look
    exact foldr_seq P seq prepareArrivedPermanent _ prepare empty

theorem attractionArrival_all (P : EffI → Prop)
    (look : ∀ read next, (∀ i, P (next i)) → P (.look read next))
    (seq : ∀ a b, P a → P b → P (.seq a b))
    (record : ∀ id start, P (.book (markJunkyardArrival id start) (markJunkyardArrival_book id start)))
    (read : Game → Option REv) (effect : EffI) (valid : P effect) :
    P (withAttractionArrival read effect) := by
  unfold withAttractionArrival
  apply lookL_all P look
  intro ids
  split
  · exact seq _ _ valid (record _ _)
  · exact valid

theorem departureReturns_all (P : EffI → Prop)
    (look : ∀ read next, (∀ i, P (next i)) → P (.look read next))
    (seq : ∀ a b, P a → P b → P (.seq a b))
    (consume : ∀ cursor, P (consumeExileReturns cursor))
    (phase : ∀ cursor, P (takePhaseReturns cursor))
    (returnCard : ∀ card, P (returnExiledCard card))
    (empty : P (.prims 0 [])) (effect : EffI) (valid : P effect) :
    P (withPhaseReturns (withExileReturns effect)) := by
  have exiles : P (withExileReturns effect) := by
    unfold withExileReturns
    apply look
    intro cursor
    cases cursor with
    | zero => exact valid
    | succ cursor =>
      apply seq _ _ valid
      apply lookL_all P look
      intro cards
      exact seq _ _ (consume cursor) (foldr_seq P seq returnExiledCard _ returnCard empty cards)
  unfold withPhaseReturns
  apply look
  intro cursor
  cases cursor with
  | zero => exact exiles
  | succ cursor => exact seq _ _ exiles (phase cursor)


theorem evT_all (P : EffI → Prop) (hl : ∀ r k, (∀ i, P (k i)) → P (.look r k))
    (hs : ∀ a b, P a → P b → P (.seq a b)) (ev : Game → Option REv) (dk : REv → EffI) (orig : EffI)
    (hb : P (.book (wbF ev) (wbF_book ev))) (hd : ∀ e, P (dk e)) (ho : P orig) : P (evT ev dk orig) := by
  unfold evT; apply lookL_all P hl; intro c; split
  · exact hb
  · exact hs _ _ hb ho
  · split
    · exact hs _ _ hb (hd _)
    · exact ho
  · exact ho

theorem replFirst_all (P : EffI → Prop)
    (hl : ∀ r k, (∀ i, P (k i)) → P (.look r k))
    (hs : ∀ a b, P a → P b → P (.seq a b)) (q : GO → Bool) (z : Zone)
    (ordinary : P (evT (evFirst q z) (dkG (fun i to => .move i to) (fun _ => .first q z)) (.first q z)))
    (original : P (.first q z)) (empty : P (.prims 0 []))
    (decoded : ∀ e, P (dkG (fun i to => .move i to) (fun _ => .first q z) e))
    (writeBack : ∀ card, P (.book (fun g => ReplGame.wbG (discardTrace g card) g) (fun g => wbG_book _ g)))
    (record : ∀ start card flag cost, P (.book (Mad.recordMadnessExileAt start card flag cost)
      (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))) : P (replFirst q z) := by
  unfold replFirst
  apply hl
  intro marked
  dsimp only
  split
  · apply lookL_all P hl
    intro data
    split
    · rename_i card start len payload
      have move : P (((ReplGame.dec (payload.drop len)).map
          (dkG (fun i to => .move i to) (fun _ => .first q z))).getD (.prims 0 [])) := by
        cases h : ReplGame.dec (payload.drop len) with
        | none => simpa only [h, Option.map_none, Option.getD_none] using empty
        | some e => simpa only [h, Option.map_some, Option.getD_some] using decoded e
      split
      · exact hs _ _ (writeBack card) (hs _ _ move (record start card _ _))
      · exact hs _ _ (writeBack card) move
    · exact original
  · exact ordinary

theorem replacePrimitive_all (P : EffI → Prop)
    (hl : ∀ r k, (∀ i, P (k i)) → P (.look r k))
    (hs : ∀ a b, P a → P b → P (.seq a b)) (source : Nat) (q : Prim)
    (legacy : P (evT (fun _ => some (.prim source q))
      (decodePrimitive source) (.primsK source [q])))
    (writeBack : P (.book (effectDamageWriteBack (.prim source q))
      (effectDamageWriteBack_book (.prim source q))))
    (noDamage : P (.prims source []))
    (outcome : ∀ e, P (decodePrimitive source e)) : P (replacePrimitive source q) := by
  unfold replacePrimitive
  dsimp only
  split
  · apply lookL_all P hl
    intro result
    apply hs _ _ writeBack
    split
    · exact noDamage
    · exact outcome _
  · exact legacy

theorem rep_all (P : EffI → Prop) (hs : ∀ a b, P a → P b → P (.seq a b)) (hi : P (.book (fun g => g) id_book))
    (e : EffI) (h : P e) : ∀ n, P (rep e n)
  | 0 => hi
  | n + 1 => hs _ _ h (rep_all P hs hi e h n)

theorem entE_all (P : EffI → Prop) (hs : ∀ a b, P a → P b → P (.seq a b)) (hi : P (.book (fun g => g) id_book))
    (ht : ∀ nid, P (.gen (tapF nid) (fun g => g) (tapF_kept nid) id_book)) (hp : ∀ s q, P (.prims s q))
    (hc : ∀ nid pl, P (.book (ctlRow nid pl) (ctlRow_book nid pl)))
    (hcp : ∀ nid src, P (copyF nid src)) (hbk : ∀ nid, P (.book (backF nid) (backF_book nid)))
    (m : EntM) (nid : Nat) : P (entE m nid) := by
  unfold entE
  refine hs _ _ ?_ (hs _ _ (hp _ _) (hs _ _ ?_ (hs _ _ ?_ ?_)))
  · split
    · exact ht _
    · exact hi
  · split
    · exact hc _ _
    · exact hi
  · split
    · exact hcp _ _
    · exact hi
  · split
    · exact hbk _
    · exact hi

theorem dkG_all (P : EffI → Prop) (hs : ∀ a b, P a → P b → P (.seq a b)) (hi : P (.book (fun g => g) id_book))
    (ht : ∀ nid, P (.gen (tapF nid) (fun g => g) (tapF_kept nid) id_book)) (hp : ∀ s q, P (.prims s q))
    (hc : ∀ nid pl, P (.book (ctlRow nid pl) (ctlRow_book nid pl))) (hdr : ∀ p, P (.draw p)) (hde : ∀ i rz, P (.destroy i rz))
    (ha : ∀ i k, P (.gen (actF i k) (actBook i k) (actF_kept i k) (actBook_only i k)))
    (hbd : ∀ e k, P e → (∀ n, P (k n)) → P (.bind e k))
    (hcp : ∀ nid src, P (copyF nid src)) (hbk : ∀ nid, P (.book (backF nid) (backF_book nid)))
    (htp : ∀ i on, P (.tap i on)) (hat : ∀ a t, P (.attach a t)) (hap : ∀ a t, P (.attachP a t))
    (hlo : ∀ p, P (.lose (fun _ => [p])))
    (hpk : ∀ s q, P (.primsK s q))
    (mk : Nat → Zone → EffI) (tok : Nat → EffI) (hm : ∀ i z, P (mk i z)) (htk : ∀ n, P (tok n)) :
    ∀ e, P (dkG mk tok e)
  | .prim _ _ => hpk _ _
  | .draw _ => hdr _
  | .drawBatch p n => by
      induction n with
      | zero => exact hi
      | succ n ih => exact hs _ _ (hdr p) ih
  | .move i _ to m => by
      show P (if m.plain then mk i to else .bind (mk i to) (entE m))
      split
      · exact hm _ _
      · exact hbd _ _ (hm _ _) (fun n => entE_all P hs hi ht hp hc hcp hbk m n)
  | .destroy _ => hde _ _
  | .create _ n => htk n
  | .skip _ _ => hi
  | .act _ _ => ha _ _
  | .tap _ _ => htp _ _
  | .attach a t pl => by
      show P (if pl then .attachP a t else .attach a t)
      split
      · exact hap _ _
      · exact hat _ _
  | .lose _ => hlo _
theorem drawWith_all (P : EffI → Prop) (d : Game → Nat → Option EffI) (hd : ∀ g ap e, d g ap = some e → P e)
    (hr : ∀ ap, P (replT (.draw ap))) : ∀ g ap e, drawWith d g ap = some e → P e := by
  intro g ap e h
  rcases drawWith_cases d g ap e h with h | h
  · exact hd g ap e h
  · rw [h]; exact hr ap

end CR.ReplKeep
