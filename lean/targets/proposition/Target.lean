import Mathlib

open scoped BigOperators

private noncomputable def jiangZhouLatticeCount {n : ℕ}
    (multiplicity : Fin n → Fin n → ℕ) (m : ℕ) : ℕ :=
  Nat.card {x : Fin n → ℤ |
    ∃ t : Fin n → Fin n → ℝ,
      (∀ u v, 0 ≤ t u v ∧ t u v ≤ (m : ℝ) * (multiplicity u v : ℝ)) ∧
      ∀ w, (x w : ℝ) =
        ∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            (if w = u then (m : ℝ) * (multiplicity u v : ℝ) - t u v else 0) +
              (if w = v then t u v else 0)
          else 0}

private noncomputable def jiangZhouHStarCoeff {n : ℕ}
    (multiplicity : Fin n → Fin n → ℕ) (r j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ k * (Nat.choose (r + 1) k : ℤ) *
      (jiangZhouLatticeCount multiplicity (j - k) : ℤ)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (multiplicity : Fin n → Fin n → ℕ),
    (∀ u v, u < v → (0 < multiplicity u v ↔ G.Adj u v)) →
    let r := n - Nat.card G.ConnectedComponent
    ∀ j : ℕ, j + 2 ≤ r →
      jiangZhouHStarCoeff multiplicity r j * jiangZhouHStarCoeff multiplicity r (j + 2) ≤
        (jiangZhouHStarCoeff multiplicity r (j + 1)) ^ 2
