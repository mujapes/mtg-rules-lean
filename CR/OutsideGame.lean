import CR.GameValid
import CR.LibGFrame
import CR.CardWords
import CR.Undef
import CR.ReplGame
/-!
# 400.11: outside the game (GAPS 284, 125)

Game.outside holds the cards outside the game, each with its owner (GO.owner). What is there
depends on the format, so it is a game parameter (`Fmt`, filled in by `Fmt.start`):
* MTR 3.16: in tournament play "a card from outside the game" means a card in that player's
  sideboard (constructed: at most 15 cards, MTR 3.16/6.x);
* MTR 7.x (limited): the unused cards of the player's pool are the sideboard;
* Commander (commander rules): parts of abilities that bring cards from outside the game
  "do not function": nothing is outside the game;
* casual play (400.11a): whatever cards the player owns and chooses to make available.

400.11c: spells and abilities in the game cannot affect cards outside the game, except those
that explicitly bring cards into the game (400.11b: 701.48a learn, wishes, 702.139 companion).
In the loop the only such effect is `EffI.fromOut`; theorems below, all quantified over every
effect and every game state:
* `run_outside_sub`: no effect ever adds or changes a card outside the game (sublist);
* `run_outside_eq`: an effect without `fromOut` leaves the outside-the-game cards untouched;
* `fromOut_new`: a card brought in is a new object (400.7): its id is the counter, which no
  object in the game had; it is owned and controlled by the player who brought it in;
* `fromOut_takes`: the brought-in card left the outside list (one copy removed, rest kept).
Onto the battlefield the card enters as a new permanent (reborn: summoning sick, no counters or
attachments) and the move is the event `.zone old new .outside z`, so ETB triggers see it;
614.6 zone replacement applies (EffI.replZ). Whole games: OutsideRun.outside_never_grows.
Seats (SeatOK), validity (EffI.valid), stack keeping and token rules cover fromOut in the core
proofs, so the whole-game theorems (GameMain) include it.
-/
namespace CR.OutsideGame
open CR CR.Gm CR.GameValid

/-! ## format parameter -/

/-- a format's outside-the-game contents per player (cards as permanents' printed data) -/
structure Fmt where
  side : Nat → List SB.Perm

/-- the outside-the-game zone at the start of a game with n players -/
def Fmt.outside (f : Fmt) (n : Nat) : List GO :=
  (List.range n).flatMap fun pl => (f.side pl).map fun p => { zone := .outside, owner := pl, p := { p with ctrl := pl } }

/-- a game started in format f: the outside-the-game zone comes from the format -/
def Fmt.start (f : Fmt) (g : Game) : Game := { g with outside := f.outside g.pls.length }

/-- commander: nothing outside the game (wish/learn parts do not function) -/
def commander : Fmt := ⟨fun _ => []⟩

/-- tournament constructed: the registered sideboard of at most 15 cards (MTR 3.16) -/
def constructed (sb : Nat → List SB.Perm) : Fmt := ⟨fun pl => (sb pl).take 15⟩

theorem commander_empty (g : Game) : (commander.start g).outside = [] := by
  simp [Fmt.start, Fmt.outside, commander]

theorem constructed_le (sb : Nat → List SB.Perm) (pl : Nat) : ((constructed sb).side pl).length ≤ 15 := by
  simp only [constructed, List.length_take]; exact Nat.min_le_left _ _

/-- every card outside the game at the start belongs to a player in the game -/
theorem start_owned (f : Fmt) (g : Game) : ∀ c ∈ (f.start g).outside, c.owner < g.pls.length ∧ c.p.ctrl = c.owner := by
  intro c hc
  simp only [Fmt.start, Fmt.outside, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨pl, hpl, p, _, rfl⟩ := hc
  exact ⟨hpl, rfl⟩

/-! ## 903.11: authorized imports into Commander games -/

/-- 903.11a: check the starting deck, currently owned cards, and color identity.
Name and identity readers are supplied by the card data. -/
def commanderImportLegal (startingNames : List Nat) (name identity : GO → Nat)
    (commanderIdentity : Nat → Nat) (g : Game) (player : Nat) (card : GO) : Bool :=
  (Undef.commanderColorIdentity commanderIdentity g player).any fun colors =>
    CardWords.isCard card && !(startingNames.contains (name card)) &&
      !(g.objs.any (fun o => o.owner == player && CardWords.isCard o && name o == name card)) &&
      (identity card &&& colors) == identity card

theorem commanderImportLegal_spec (startingNames : List Nat) (name identity : GO → Nat)
    (commanderIdentity : Nat → Nat) (g : Game) (player : Nat) (card : GO) :
    commanderImportLegal startingNames name identity commanderIdentity g player card = true ↔
      ∃ colors, Undef.commanderColorIdentity commanderIdentity g player = some colors ∧
        CardWords.isCard card = true ∧ name card ∉ startingNames ∧
        (∀ o ∈ g.objs, o.owner = player → CardWords.isCard o = true → name o ≠ name card) ∧
        (identity card &&& colors) = identity card := by
  cases h : Undef.commanderColorIdentity commanderIdentity g player <;>
    simp [commanderImportLegal, h, List.any_eq_false, and_assoc]

/-- Run an outside-card effect with an explicit Commander permission and
the Commander eligibility checks. The selected card still moves through fromOut. -/
def commanderImport (permitted : Bool) (startingNames : List Nat) (name identity : GO → Nat)
    (commanderIdentity : Nat → Nat) (player : Nat) (query : GO → Bool) (dest : Zone) : EffI :=
  .look (fun g =>
    if permitted then
      let eligible := fun c => c.owner == player && query c && nbf dest c &&
        commanderImportLegal startingNames name identity commanderIdentity g player c
      ((g.outside.findIdx? eligible).map Nat.succ).getD 0
    else 0) fun
      | 0 => .prims 0 []
      | index + 1 =>
        -- Carry the eligibility data into fromOut so another outside card
        -- with the same supplied ID cannot bypass the check.
        .look (fun g => (g.outside[index]?.map (·.p.id)).getD 0) fun id =>
          .look (fun g => (g.outside[index]?.map name).getD 0) fun selectedName =>
            .look (fun g => (g.outside[index]?.map identity).getD 0) fun selectedIdentity =>
              ReplGame.withCommanderOutsideAuthorization player id
                (.fromOut player (fun c => c.p.id == id && name c == selectedName &&
                  identity c == selectedIdentity && CardWords.isCard c && query c) dest)

theorem commanderImport_forbidden (startingNames : List Nat) (name identity : GO → Nat)
    (commanderIdentity : Nat → Nat) (player : Nat) (query : GO → Bool) (dest : Zone) (g : Game) :
    (commanderImport false startingNames name identity commanderIdentity player query dest).run g = g := by
  simp [commanderImport, EffI.run, runPrims]

private def commanderOutsideExample : Game :=
  let face : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1, color := 1 }
  ReplGame.markCommanderFormat
    { objs := [{ zone := .command, p := face, cmdr := some 1 }]
      outside := [{ zone := .outside, p := { face with id := 2, name := 2 } }]
      pls := [], fresh := 3 }

example :
    let after := (ReplGame.replT (.fromOut 0 (fun _ => true) .hand)).run commanderOutsideExample
    (after.outside.map (·.p.id), after.evs) = ([2], []) := by decide

example :
    let permission := commanderImport true [] (·.p.name) (·.p.color) (fun _ => 1)
      0 (fun _ => true) .hand
    let after := (ReplGame.replT permission).run commanderOutsideExample
    (after.outside.isEmpty, after.evs, after.ext ReplGame.commanderOutsideTag) =
      (true, [.zone 2 3 .outside .hand], [[-1]]) := by decide

/-! ## 400.11c: effects and the outside-the-game zone -/

/-- the effect contains an instruction that brings a card from outside the game (400.11b) -/
def BringsIn : EffI → Prop
  | .fromOut _ _ _ => True
  | .under e _ => BringsIn e
  | .bind e k => BringsIn e ∨ ∃ n, BringsIn (k n)
  | .seq a b => BringsIn a ∨ BringsIn b
  | .choose _ _ _ _ _ _ o => ∃ i, BringsIn (o i)
  | .look r k => ∃ i, BringsIn (k i)
  | .lookToken r k => ∃ i, BringsIn (k i)
  | _ => False

theorem prim_out (src : Nat) (g : Game) (p : Prim) : (prim src g p).outside = g.outside :=
  (Lib.prim_gkeeps src g p).outside

theorem runPrims_out (src : Nat) : ∀ (ps : List Prim) (g : Game), (runPrims src g ps).outside = g.outside :=
  fun ps g => (Lib.runPrims_gkeeps src ps g).outside

theorem moveBf_out (g : Game) (t : Nat) (z : Zone) : (moveBf g t z).outside = g.outside :=
  (Lib.moveBf_gkeeps g t z).outside

theorem moveFirst_out (q : GO → Bool) (z : Zone) (g : Game) : (moveFirst q z g).outside = g.outside :=
  (Lib.moveFirst_gkeeps q z g).outside

theorem setTap_out (g : Game) (t : Nat) (on : Bool) : (setTap g t on).outside = g.outside :=
  (Lib.setTap_gkeeps g t on).outside

theorem attachG_out (g : Game) (a t : Nat) : (attachG g a t).outside = g.outside :=
  (Lib.attachG_gkeeps g a t).outside

theorem attachPG_out (g : Game) (a q : Nat) : (attachPG g a q).outside = g.outside :=
  (Lib.attachPG_gkeeps g a q).outside

theorem putOnto_out (g : Game) (t h : Nat) : (putOnto g t h).outside = g.outside :=
  (Lib.putOnto_gkeeps g t h).outside

theorem bringOut_sub (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : (bringOut g pl q z).outside.Sublist g.outside := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, hr, e⟩ <;> rw [e]
  · exact List.Sublist.refl _
  · exact hr

/-- 400.11c: an effect that does not explicitly bring cards in leaves outside the game alone -/
theorem run_outside_eq : ∀ (e : EffI) (g : Game), ¬ BringsIn e → (e.run g).outside = g.outside
  | .prims src ps, g, _ => runPrims_out src ps g
  | .primsK src ps, g, _ => (primsK_dk src ps g).outside
  | .leave t z, g, _ => by simp only [EffI.run]; split; rfl; exact moveBf_out _ _ _
  | .token p, g, _ => rfl
  | .tokenOf pk, g, _ => by simp only [EffI.run]; split <;> rfl
  | .prepareCopy source profile, g, _ => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨_, _, _, same⟩ <;>
        simp only [EffI.run, same]
  | .offerCopy player source, g, _ => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩ <;>
        simp only [EffI.run, same]
  | .emblem _, g, _ => rfl
  | .first q z, g, _ => by simp only [EffI.run, StickerClock.renewSelected]; split; rfl; exact (entZ_outside _ _ _).trans (moveFirst_out _ _ _)
  | .move t z, g, _ => by simp only [EffI.run]; split; rfl; exact (entZ_outside _ _ _).trans (moveFirst_out _ _ _)
  | .tap t on, g, _ => setTap_out g t on
  | .control t pl, g, _ => by simp only [EffI.run]; split <;> rfl
  | .animate t, g, _ => rfl
  | .typeC _ _ _ _ _ _ _ _, g, _ => rfl
  | .fromOut _ _ _, g, h => absurd trivial h
  | .joinAtk _ _ _, g, _ => rfl
  | .desig t d on, g, _ => rfl
  | .destroy t rz, g, _ => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_out _ _ _
  | .sacrifice t rz, g, _ => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_out _ _ _
  | .book f hf, g, _ => (hf g).2.2.2.1
  | .gen f b _ hb, g, _ => (genRun_frame f b hb g).2.2.1
  | .lose _, _, _ => rfl
  | .delay _ _ _ _ _, g, _ => rfl
  | .attach a t, g, _ => attachG_out g a t
  | .attachP a q, g, _ => attachPG_out g a q
  | .putOnto t h, g, _ => putOnto_out g t h
  | .putOntoC t, g, _ => putOnto_out g t _
  | .under e pl, g, h => by simp only [EffI.run]; split; rfl; exact run_outside_eq e g h
  | .bind e k, g, h => by
      show ((k g.fresh).run (e.run g)).outside = _
      rw [run_outside_eq (k g.fresh) _ (fun h' => h (.inr ⟨_, h'⟩)), run_outside_eq e g (fun h' => h (.inl h'))]
  | .seq a b, g, h => by
      show (b.run (a.run g)).outside = _
      rw [run_outside_eq b _ (fun h' => h (.inr h')), run_outside_eq a g (fun h' => h (.inl h'))]
  | .bottom _ _, g, _ => rfl
  | .arrange _ _ _ _ _, g, _ => rfl
  | .draw _, g, _ => by simp only [EffI.run]; split; rfl; split; exact moveFirst_out _ _ _; rfl
  | .choose pl k imp d n f o, g, h => run_outside_eq (o (pickC g pl k imp d n f)) g (fun h' => h ⟨_, h'⟩)
  | .look r k, g, h => run_outside_eq (k (r g)) g (fun h' => h ⟨_, h'⟩)
  | .lookToken r k, g, h => run_outside_eq (k (r g)) g (fun h' => h ⟨_, h'⟩)

/-- 400.11c (no effect adds or alters a card outside the game; at most it takes cards out) -/
theorem run_outside_sub : ∀ (e : EffI) (g : Game), (e.run g).outside.Sublist g.outside
  | .prims src ps, g => by rw [run_outside_eq (.prims src ps) g (fun h => h)]; exact .refl _
  | .primsK src ps, g => by rw [run_outside_eq (.primsK src ps) g (fun h => h)]; exact .refl _
  | .leave t z, g => by rw [run_outside_eq (.leave t z) g (fun h => h)]; exact .refl _
  | .token p, g => by rw [run_outside_eq (.token p) g (fun h => h)]; exact .refl _
  | .tokenOf pk, g => by rw [run_outside_eq (.tokenOf pk) g (fun h => h)]; exact .refl _
  | .prepareCopy source profile, g => by
      rw [run_outside_eq (.prepareCopy source profile) g (fun h => h)]
      exact .refl _
  | .offerCopy player source, g => by
      rw [run_outside_eq (.offerCopy player source) g (fun h => h)]
      exact .refl _
  | .emblem pl, g => by rw [run_outside_eq (.emblem pl) g (fun h => h)]; exact .refl _
  | .first q z, g => by rw [run_outside_eq (.first q z) g (fun h => h)]; exact .refl _
  | .move t z, g => by rw [run_outside_eq (.move t z) g (fun h => h)]; exact .refl _
  | .tap t on, g => by rw [run_outside_eq (.tap t on) g (fun h => h)]; exact .refl _
  | .control t pl, g => by rw [run_outside_eq (.control t pl) g (fun h => h)]; exact .refl _
  | .animate t, g => by rw [run_outside_eq (.animate t) g (fun h => h)]; exact .refl _
  | .typeC a b c d e f i j, g => by rw [run_outside_eq (.typeC a b c d e f i j) g (fun h => h)]; exact .refl _
  | .fromOut pl q z, g => bringOut_sub g pl q z
  | .joinAtk a b c, g => by rw [run_outside_eq (.joinAtk a b c) g (fun h => h)]; exact .refl _
  | .desig t d on, g => by rw [run_outside_eq (.desig t d on) g (fun h => h)]; exact .refl _
  | .destroy t rz, g => by rw [run_outside_eq (.destroy t rz) g (fun h => h)]; exact .refl _
  | .sacrifice t rz, g => by rw [run_outside_eq (.sacrifice t rz) g (fun h => h)]; exact .refl _
  | .book f hf, g => by rw [run_outside_eq (.book f hf) g (fun h => h)]; exact .refl _
  | .gen f b hh hb, g => by rw [run_outside_eq (.gen f b hh hb) g (fun h => h)]; exact .refl _
  | .lose w, g => by rw [run_outside_eq (.lose w) g (fun h => h)]; exact .refl _
  | .delay a b c d e, g => by rw [run_outside_eq (.delay a b c d e) g (fun h => h)]; exact .refl _
  | .attach a t, g => by rw [run_outside_eq (.attach a t) g (fun h => h)]; exact .refl _
  | .attachP a q, g => by rw [run_outside_eq (.attachP a q) g (fun h => h)]; exact .refl _
  | .putOnto t h, g => by rw [run_outside_eq (.putOnto t h) g (fun h => h)]; exact .refl _
  | .putOntoC t, g => by rw [run_outside_eq (.putOntoC t) g (fun h => h)]; exact .refl _
  | .under e pl, g => by simp only [EffI.run]; split; exact .refl _; exact run_outside_sub e g
  | .bind e k, g => (run_outside_sub (k g.fresh) (e.run g)).trans (run_outside_sub e g)
  | .seq a b, g => (run_outside_sub b (a.run g)).trans (run_outside_sub a g)
  | .bottom a b, g => by rw [run_outside_eq (.bottom a b) g (fun h => h)]; exact .refl _
  | .arrange a b c d depth, g => by rw [run_outside_eq (.arrange a b c d depth) g (fun h => h)]; exact .refl _
  | .draw a, g => by rw [run_outside_eq (.draw a) g (fun h => h)]; exact .refl _
  | .choose pl k imp d n f o, g => run_outside_sub (o (pickC g pl k imp d n f)) g
  | .look r k, g => run_outside_sub (k (r g)) g
  | .lookToken r k, g => run_outside_sub (k (r g)) g

/-- 400.7 + 400.11b: a card brought in from outside the game is a new object: its id is the old
counter, which no object of a valid game had; it enters zone z owned and controlled by pl (never
an instant/sorcery onto the battlefield, 400.4a), and the move is a zone-change event from
.outside that triggers see (603.6a) -/
theorem fromOut_new (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) (h : Valid12 g)
    (hb : bringOut g pl q z ≠ g) :
    (∀ o ∈ g.objs, o.p.id ≠ g.fresh) ∧ ∃ c ∈ g.outside, (nbf z c && q c) = true ∧ c.owner = pl ∧
      newOut c pl z g.fresh ∈ (bringOut g pl q z).objs ∧ (newOut c pl z g.fresh).p.id = g.fresh ∧
      (newOut c pl z g.fresh).owner = pl ∧ (newOut c pl z g.fresh).p.ctrl = pl ∧ z ≠ .stack ∧ z ≠ .outside ∧
      (bringOut g pl q z).evs = g.evs ++ [.zone c.p.id g.fresh .outside z] := by
  refine ⟨fun o ho e => by have := h.1 o ho; omega, ?_⟩
  unfold bringOut at hb ⊢
  split at hb
  · exact absurd rfl hb
  · rename_i hz
    split at hb
    · exact absurd rfl hb
    · rename_i r hr
      simp only [hz, if_false, hr]
      have hm := (pickOut_sub pl _ _ r hr).1
      have hq := pickOut_q pl _ g.outside r hr
      exact ⟨r.1, hm, (Bool.and_eq_true_iff.mp hq.2).1, hq.1, by simp [finishOutsideEntry], rfl, rfl, rfl, fun e => hz (.inl e), fun e => hz (.inr e), rfl⟩
where
  pickOut_q (pl : Nat) (q : GO → Bool) : ∀ (l : List GO) (r : GO × List GO), pickOut pl q l = some r → r.1.owner = pl ∧ q r.1 = true
    | [], r, h => by simp [pickOut] at h
    | c :: cs, r, h => by
        unfold pickOut at h; split at h
        · rename_i hc; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc
        · cases e : pickOut pl q cs with
          | none => rw [e] at h; cases h
          | some r' => rw [e] at h; cases h; exact pickOut_q pl q cs r' e

/-- the brought-in card left the outside-the-game zone: one fewer card there -/
theorem fromOut_takes (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) (hb : bringOut g pl q z ≠ g) :
    (bringOut g pl q z).outside.length + 1 = g.outside.length := by
  unfold bringOut at hb ⊢
  split at hb
  · exact absurd rfl hb
  · rename_i hz
    split at hb
    · exact absurd rfl hb
    · rename_i r hr
      simp only [hz, if_false, hr]
      exact len pl _ g.outside r hr
where
  len (pl : Nat) (q : GO → Bool) : ∀ (l : List GO) (r : GO × List GO), pickOut pl q l = some r → r.2.length + 1 = l.length
    | [], r, h => by simp [pickOut] at h
    | c :: cs, r, h => by
        unfold pickOut at h; split at h
        · cases h; rfl
        · cases e : pickOut pl q cs with
          | none => rw [e] at h; cases h
          | some r' => rw [e] at h; cases h; have := len pl q cs r' e; simp; omega

/-- 400.11c, tournament side (MTR 3.16): only the owner brings their own cards in; the new object
is owned by the same player as the card it came from -/
theorem fromOut_owner (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) :
    ∀ o ∈ (bringOut g pl q z).objs, o ∈ g.objs ∨ (o.owner = pl ∧ o.p.id = g.fresh) := by
  intro o ho
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e] at ho
  · exact .inl ho
  · simp only [finishOutsideEntry, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact .inl ho
    · exact .inr ⟨rfl, rfl⟩

end CR.OutsideGame
