import Mathlib

open SimpleGraph
open scoped BigOperators

/-- A downward-closed subset of the grid in the coordinate order. -/
def guptaSlowestChainIsOrderIdeal {m n : ℕ} (A : Finset (Fin m × Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v : Fin m × Fin n, v.1 ≤ u.1 → v.2 ≤ u.2 → v ∈ A

/-- The set itself together with its horizontal and vertical neighbours. -/
noncomputable def guptaSlowestChainClosedNeighborhood {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    Finset (Fin m × Fin n) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ A ∨ ∃ u ∈ A, (pathGraph m □ pathGraph n).Adj u v)

/-- The least closed-neighbourhood size of an order ideal of size `s`. -/
noncomputable def guptaSlowestChainNu (m n s : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ A : Finset (Fin m × Fin n),
    guptaSlowestChainIsOrderIdeal A ∧ A.card = s ∧
      (guptaSlowestChainClosedNeighborhood A).card = t}

/-- The size and growth conditions on an abstract chain of level counts. -/
def guptaSlowestChainIsNuChain (m n : ℕ) (c : ℤ → ℕ) : Prop :=
  (∀ ℓ : ℤ, c ℓ ≤ m * n) ∧ (∀ ℓ : ℤ, guptaSlowestChainNu m n (c ℓ) ≤ c (ℓ + 1))

/-- The level-crossing sum on the half-open interval of levels `[lo, hi)`. -/
noncomputable def guptaSlowestChainScore (m n : ℕ) (c : ℤ → ℕ) (lo hi : ℤ) : ℕ :=
  ∑ ℓ ∈ Finset.Ico lo hi, min (c ℓ) (m * n - c ℓ)

/-- The coordinate sum in the paper's one-based indexing. -/
def guptaSlowestChainAntidiagonalHeight {m n : ℕ} (v : Fin m × Fin n) : ℤ :=
  ((v.1.val : ℤ) + 1) + ((v.2.val : ℤ) + 1)

/-- The sublevel counts of the coordinate sum. -/
noncomputable def guptaSlowestChainAntidiagonalCounts (m n : ℕ) (ℓ : ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter
    (fun v => guptaSlowestChainAntidiagonalHeight v ≤ ℓ)).card

/-- The antidiagonal median dispersion from Theorem 4.1. -/
noncomputable def guptaSlowestChainDispersionBound (m n : ℕ) : ℕ :=
  sInf (Set.range fun K : ℤ =>
    ∑ v : Fin m × Fin n, (guptaSlowestChainAntidiagonalHeight v - K).natAbs)

/-- Conjecture 4.6. The antidiagonal attains the maximum over abstract chains.
Its summands vanish outside `[2, m + n)`. Testing every finite interval gives
the upper bound for the whole sum because the summands are nonnegative. -/
def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), 0 < n → n ≤ m →
    guptaSlowestChainIsNuChain m n (guptaSlowestChainAntidiagonalCounts m n) ∧
    guptaSlowestChainScore m n (guptaSlowestChainAntidiagonalCounts m n)
        2 ((m : ℤ) + (n : ℤ)) = guptaSlowestChainDispersionBound m n ∧
    ∀ (c : ℤ → ℕ), guptaSlowestChainIsNuChain m n c →
      ∀ lo hi : ℤ, guptaSlowestChainScore m n c lo hi ≤ guptaSlowestChainDispersionBound m n
