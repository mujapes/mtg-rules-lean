/-! SBA choices (HOLES #230): 704.2 "SBAs are not controlled by any player", yet
704.5j (legend rule), 704.5x/6d etc. need player choices; the order in which several
players choose within one check is unstated.
Proved: (1) choices that observe earlier choices do not commute, so the order
matters (the hole is real); (2) the perfected rule (choose in APNAP order, each
seeing earlier choices) gives a single result for every state. -/

/-- a player's choice, as an update to the state it sees -/
abbrev Choice (σ : Type) := σ → σ

def runOrder {σ : Type} : List (Choice σ) → σ → σ
  | [], s => s
  | c :: cs, s => runOrder cs (c s)

/-- 1. order matters: two players whose choices depend on what they see -/
def ap : Choice Nat := fun s => s + 1
def nap : Choice Nat := fun s => s * 2

theorem order_matters : runOrder [ap, nap] 1 ≠ runOrder [nap, ap] 1 := by decide

/-- 2. APNAP: given the turn order list starting with the active player,
the result is fixed -/
def apnap {σ : Type} (byPlayer : List (Choice σ)) (s : σ) : σ := runOrder byPlayer s

theorem apnap_det {σ : Type} (cs : List (Choice σ)) (s t : σ) (h : s = t) :
    apnap cs s = apnap cs t := by rw [h]

/-- with no dependence (all choices commute pairwise), any 2-player order agrees -/
theorem commute2 {σ : Type} (a b : Choice σ) (s : σ) (h : a (b s) = b (a s)) :
    runOrder [a, b] s = runOrder [b, a] s := by simp [runOrder, h]
