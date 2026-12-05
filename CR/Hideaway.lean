import CR.LibOps
/-!
# 702.75 hideaway N: look at top N, exile ONE face down, rest to the bottom in a random order.
Linked (607) to the later "you may play the exiled card" ability. Uses LibOps: card conservation.
-/
namespace CR.Hide

/-- (new library, exiled card) from a choice `ex` among the seen cards and a random order `bot` -/
def hide (lib : List Nat) (n : Nat) (ex : Nat) (bot : List Nat) : List Nat × Nat := (lib.drop n ++ bot, ex)

def ok (lib : List Nat) (n ex : Nat) (bot : List Nat) : Prop := (ex :: bot).Perm (lib.take n)

theorem hide_perm (lib : List Nat) (n ex : Nat) (bot : List Nat) (h : ok lib n ex bot) :
    ((hide lib n ex bot).2 :: (hide lib n ex bot).1).Perm lib := by
  simp only [hide, ok] at *
  have e := List.take_append_drop n lib
  have p1 : (ex :: (lib.drop n ++ bot)).Perm ((ex :: bot) ++ lib.drop n) := List.Perm.cons _ List.perm_append_comm
  have p2 : ((ex :: bot) ++ lib.drop n).Perm (lib.take n ++ lib.drop n) := h.append_right _
  rw [e] at p2; exact p1.trans p2

/-- the exiled card was one of the top N -/
theorem from_top (lib : List Nat) (n ex : Nat) (bot : List Nat) (h : ok lib n ex bot) : ex ∈ lib.take n :=
  h.subset (List.mem_cons_self ..)
end CR.Hide
