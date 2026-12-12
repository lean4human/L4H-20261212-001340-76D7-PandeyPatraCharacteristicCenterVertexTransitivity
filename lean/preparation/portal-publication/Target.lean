import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    letI : DecidableRel G.Adj := fun v u => Classical.propDecidable (G.Adj v u)
    let laplacian : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun x v => Finset.univ.sum (fun u : Fin n => if G.Adj v u then x v - x u else 0)
    let eigenvector : ℝ → (Fin n → ℝ) → Prop :=
      fun value x => (∃ v : Fin n, x v ≠ 0) ∧
        ∀ v : Fin n, laplacian x v = value * x v
    let fiedler : (Fin n → ℝ) → Prop :=
      fun x => ∃ value : ℝ,
        0 < value ∧ eigenvector value x ∧
          ∀ (other : ℝ) (y : Fin n → ℝ), 0 < other → eigenvector other y → value ≤ other
    let characteristic : Fin n → Prop :=
      fun v => ∃ x : Fin n → ℝ, fiedler x ∧
        ∃ u : Fin n, G.Adj v u ∧ ((x v = 0 ∧ x u ≠ 0) ∨ x v * x u < 0)
    2 ≤ n → G.Connected →
      (∀ v : Fin n, characteristic v) →
        ∀ u v : Fin n, ∃ σ : SimpleGraph.Iso G G, σ u = v
