import CR.GameWin
set_option linter.deprecated false
/-!
# Proof library: frames of the window state (R7, kernel/notes/proof-patterns.md)

Most steps of the engine change only the board (`WG.g`'s objects, zones, counters) and the stack
of entries. Every relation of the run files that reads only the bookkeeping fields below
(AnnRun's AR: plog/ann; EtgRun's ER: etg/efresh; DelsRun's DR: dels/dfresh; PTFixed: pt;
OutsideRun's OR: g.outside; CtlRun's OR: g.ctleffs) therefore holds between s and any t with
`Keeps s t`. A step's frame is proved ONCE as `Keeps s (f s)`; each relation then follows from
its `R.same` applied to the projections (`h.plog h.ann`, ...).
General: stated for all window states, no card or rule names.
-/
namespace CR.Lib
open CR CR.Gm

/-- t agrees with s on every bookkeeping field the run relations read -/
structure Keeps (s t : WG) : Prop where
  pt      : t.pt = s.pt
  dels    : t.dels = s.dels
  dfresh  : t.dfresh = s.dfresh
  plog    : t.plog = s.plog
  ann     : t.ann = s.ann
  etg     : t.etg = s.etg
  efresh  : t.efresh = s.efresh
  outside : t.g.outside = s.g.outside
  ctleffs : t.g.ctleffs = s.g.ctleffs

theorem Keeps.refl (s : WG) : Keeps s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {a b c : WG} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5,
   h2.6.trans h1.6, h2.7.trans h1.7, h2.8.trans h1.8, h2.9.trans h1.9⟩

/-- close `Keeps s t` when t is s with only other fields replaced (definitional) -/
macro "keeps_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)


/-- g' agrees with g on the lists outside the board that the run relations read -/
structure GKeeps (g g' : Game) : Prop where
  outside : g'.outside = g.outside
  ctleffs : g'.ctleffs = g.ctleffs
  fcast   : g'.fcast = g.fcast

theorem GKeeps.refl (g : Game) : GKeeps g g := ⟨rfl, rfl, rfl⟩

theorem GKeeps.trans {a b c : Game} (h1 : GKeeps a b) (h2 : GKeeps b c) : GKeeps a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3⟩

/-- a window state whose board is replaced by one with the same outside lists, other fields
untouched (definitionally), keeps every bookkeeping field -/
macro "keeps_g " h:term : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ($h).outside, ($h).ctleffs⟩)

end CR.Lib
