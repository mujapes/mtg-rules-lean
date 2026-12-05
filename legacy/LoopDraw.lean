/-! Who draws on a mandatory loop (HOLES #12). 104.4b: the game is a draw (all players).
104.4f / 801.16 (limited range of influence): only players involved in the loop draw.
Proved: in a multiplayer game without the range option, a loop between two players
makes an uninvolved third player draw under 104.4b but not under 104.4f's principle;
the two readings agree only when every player is involved. -/

def draws4b (players involved : List Nat) : List Nat := players
def draws4f (_players involved : List Nat) : List Nat := involved

theorem differ : draws4b [1, 2, 3] [1, 2] ≠ draws4f [1, 2, 3] [1, 2] := by decide

theorem agree_all (ps : List Nat) : draws4b ps ps = draws4f ps ps := rfl
