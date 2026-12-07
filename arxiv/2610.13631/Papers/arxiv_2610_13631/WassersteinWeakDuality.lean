module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2610_13631.ProblemSetup

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Mixture Wasserstein Ambiguity Sets, Integrability, and Weak Duality

Formalizes the mixture Wasserstein ambiguity set, local and global augmented Lagrangians,
first-moment integrability of the multiclass Crammer–Singer loss, Wasserstein DRO weak duality,
dual attainment, and finite-support three-branch primal transport constructions from Section 3
and Appendix A.1 of
`arXiv:2610.13631v1` (*"Private and Distributionally Robust Federated Multiclass Classification"*):

1. **Mixture of Wasserstein balls and augmented Lagrangians**: `mixtureWassersteinAmbiguitySet`,
   probability-measure and support guarantees
   (`isProbabilityMeasure_of_mem_mixtureWassersteinAmbiguitySet`,
   `support_null_of_mem_mixtureWassersteinAmbiguitySet`), `localAugmentedLagrangian`, and
   `globalAugmentedLagrangian`.
2. **Client subproblem objectives and first-moment integrability**: `clientSubproblemObjective`,
   `IsClientSubproblemFeasible`, `clientReformulatedObjective`, dual-norm Lipschitz bounds
   (`crammerSingerLoss_sub_le_dualNormPenalty_mul_norm`), and integrability over 1-Wasserstein
   balls (`integrable_crammerSingerLoss_of_mem_wassersteinAmbiguitySet`).
3. **Weak duality, dual attainment, and discrete transport primal measures**:
   `integral_crammerSingerLoss_le_dualObj`, `exists_dualMin_wassersteinDRO`, finite-support
   three-branch transport ambiguity membership (`threeBranchMeasure_mem_wassersteinAmbiguitySet`),
   two-branch dual attainment (`twoBranch_attains_dualObj`), unit-vector dual-norm attainment
   (`exists_unit_vec_attain_dualNormPenalty`), and Finset indicator sum helper
   (`sum_ite_mem_const`).

## Main declarations

- `Papers.arxiv_2610_13631.mixtureWassersteinAmbiguitySet`,
  `Papers.arxiv_2610_13631.localAugmentedLagrangian`,
  `Papers.arxiv_2610_13631.globalAugmentedLagrangian`.
- `Papers.arxiv_2610_13631.clientSubproblemObjective`,
  `Papers.arxiv_2610_13631.IsClientSubproblemFeasible`,
  `Papers.arxiv_2610_13631.clientReformulatedObjective`,
  `Papers.arxiv_2610_13631.integrable_crammerSingerLoss_of_mem_wassersteinAmbiguitySet`.
- `Papers.arxiv_2610_13631.integral_crammerSingerLoss_le_dualObj`,
  `Papers.arxiv_2610_13631.exists_dualMin_wassersteinDRO`,
  `Papers.arxiv_2610_13631.threeBranchMeasure_mem_wassersteinAmbiguitySet`,
  `Papers.arxiv_2610_13631.twoBranch_attains_dualObj`,
  `Papers.arxiv_2610_13631.exists_unit_vec_attain_dualNormPenalty`.

## Source correspondence

- `main.tex`, Section 3 (lines 194–290) and Appendix A.1 (lines 880–925).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2610_13631

/-! ### 1. Mixture of Wasserstein balls and augmented Lagrangians -/

section MixtureAndLagrangian

/-- Mixture of Wasserstein balls ambiguity set: convex combinations
`∑ g, ENNReal.ofReal (α g) • Q_g g` of local Wasserstein ambiguity ball members `Q_g g` with
nonnegative weights summing to `1`. -/
@[expose]
noncomputable def mixtureWassersteinAmbiguitySet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {K G : ℕ} (r : Fin G → ℝ) (κ : ℝ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))) :
    Set (Measure (E × EuclideanSpace ℝ (Fin K))) :=
  {Q | ∃ (α : Fin G → ℝ) (Q_g : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))),
    (∀ g, 0 ≤ α g) ∧
    (∑ g : Fin G, α g = 1) ∧
    (∀ g, Q_g g ∈ wassersteinAmbiguitySet (r g) κ (P₀ g)) ∧
    Q = ∑ g : Fin G, ENNReal.ofReal (α g) • Q_g g}

/-- Definitional unfolding of `mixtureWassersteinAmbiguitySet`. -/
theorem mixtureWassersteinAmbiguitySet_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {K G : ℕ} (r : Fin G → ℝ) (κ : ℝ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))) :
    mixtureWassersteinAmbiguitySet r κ P₀ =
      {Q | ∃ (α : Fin G → ℝ) (Q_g : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))),
        (∀ g, 0 ≤ α g) ∧
        (∑ g : Fin G, α g = 1) ∧
        (∀ g, Q_g g ∈ wassersteinAmbiguitySet (r g) κ (P₀ g)) ∧
        Q = ∑ g : Fin G, ENNReal.ofReal (α g) • Q_g g} :=
  rfl

/-- Membership characterization for `mixtureWassersteinAmbiguitySet`. -/
@[simp, grind =]
theorem mem_mixtureWassersteinAmbiguitySet_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {K G : ℕ} {r : Fin G → ℝ} {κ : ℝ}
    {P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))}
    {Q : Measure (E × EuclideanSpace ℝ (Fin K))} :
    Q ∈ mixtureWassersteinAmbiguitySet r κ P₀ ↔
      ∃ (α : Fin G → ℝ) (Q_g : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))),
        (∀ g, 0 ≤ α g) ∧
        (∑ g : Fin G, α g = 1) ∧
        (∀ g, Q_g g ∈ wassersteinAmbiguitySet (r g) κ (P₀ g)) ∧
        Q = ∑ g : Fin G, ENNReal.ofReal (α g) • Q_g g :=
  Iff.rfl

/-- Every measure in `mixtureWassersteinAmbiguitySet` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_mixtureWassersteinAmbiguitySet {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] {K G : ℕ} {r : Fin G → ℝ} {κ : ℝ}
    {P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))}
    {Q : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hQ : Q ∈ mixtureWassersteinAmbiguitySet r κ P₀) :
    IsProbabilityMeasure Q := by
  obtain ⟨α, Q_g, hα0, hα1, hQg, rfl⟩ := hQ
  refine ⟨?_⟩
  have hunit : ∀ g : Fin G, Q_g g Set.univ = 1 := fun g ↦
    ((mem_wassersteinAmbiguitySet_iff (r g) κ (P₀ g) (Q_g g)).mp (hQg g)).1.measure_univ
  have hsum : ∀ s : Finset (Fin G),
      (∑ g ∈ s, ENNReal.ofReal (α g) • Q_g g) Set.univ = ∑ g ∈ s, ENNReal.ofReal (α g) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, hunit a, mul_one,
        Finset.sum_insert ha, ih]
  rw [hsum Finset.univ, ← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ hα0 g), hα1, ENNReal.ofReal_one]

/-- Every measure in `mixtureWassersteinAmbiguitySet` assigns zero mass outside
`Set.univ ×ˢ oneHotLabelSet K`. -/
theorem support_null_of_mem_mixtureWassersteinAmbiguitySet {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] {K G : ℕ} {r : Fin G → ℝ} {κ : ℝ}
    {P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K))}
    {Q : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hQ : Q ∈ mixtureWassersteinAmbiguitySet r κ P₀) :
    Q (Set.univ ×ˢ oneHotLabelSet K)ᶜ = 0 := by
  obtain ⟨α, Q_g, _, _, hQg, rfl⟩ := hQ
  have hnull : ∀ g : Fin G, Q_g g (Set.univ ×ˢ oneHotLabelSet K)ᶜ = 0 := fun g ↦
    ((mem_wassersteinAmbiguitySet_iff (r g) κ (P₀ g) (Q_g g)).mp (hQg g)).2.1
  have hsum : ∀ s : Finset (Fin G),
      (∑ g ∈ s, ENNReal.ofReal (α g) • Q_g g) (Set.univ ×ˢ oneHotLabelSet K)ᶜ = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, hnull a, mul_zero,
        zero_add, ih]
  exact hsum Finset.univ

/-- Client-level augmented Lagrangian combining the local worst-case Crammer–Singer risk over
`wassersteinAmbiguitySet r_g κ P₀_g` with the quadratic consensus penalty
`(ρ / 2) * ‖M_g - M + μ_g‖_F^2`. -/
@[expose]
noncomputable def localAugmentedLagrangian {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ ρ : ℝ)
    (P₀_g : Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g M μ_g : Matrix (Fin K) (Fin P) ℝ) : ℝ :=
  sSup ((fun Q ↦ ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q) ''
      wassersteinAmbiguitySet r_g κ P₀_g) +
    (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2

/-- Definitional unfolding of `localAugmentedLagrangian`. -/
theorem localAugmentedLagrangian_def {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ ρ : ℝ)
    (P₀_g : Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g M μ_g : Matrix (Fin K) (Fin P) ℝ) :
    localAugmentedLagrangian e r_g κ ρ P₀_g M_g M μ_g =
      sSup ((fun Q ↦ ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q) ''
          wassersteinAmbiguitySet r_g κ P₀_g) +
        (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2 :=
  rfl

/-- Global augmented Lagrangian `∑ g, α g * localAugmentedLagrangian ...` across `G` clients. -/
@[expose]
noncomputable def globalAugmentedLagrangian {K P G : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g : Fin G → Matrix (Fin K) (Fin P) ℝ) (M : Matrix (Fin K) (Fin P) ℝ)
    (μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) : ℝ :=
  ∑ g : Fin G, α g * localAugmentedLagrangian e (r g) κ ρ (P₀ g) (M_g g) M (μ_g g)

/-- Definitional unfolding of `globalAugmentedLagrangian`. -/
theorem globalAugmentedLagrangian_def {K P G : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (α r : Fin G → ℝ) (κ ρ : ℝ)
    (P₀ : Fin G → Measure (E × EuclideanSpace ℝ (Fin K)))
    (M_g : Fin G → Matrix (Fin K) (Fin P) ℝ) (M : Matrix (Fin K) (Fin P) ℝ)
    (μ_g : Fin G → Matrix (Fin K) (Fin P) ℝ) :
    globalAugmentedLagrangian e α r κ ρ P₀ M_g M μ_g =
      ∑ g : Fin G, α g * localAugmentedLagrangian e (r g) κ ρ (P₀ g) (M_g g) M (μ_g g) :=
  rfl

end MixtureAndLagrangian

/-! ### 2. Client subproblem formulation and first-moment integrability -/

section ClientSubproblemAndIntegrability

/-- Epigraph objective of the convex client subproblem:
`lam_g * r_g + (N_g : ℝ)⁻¹ * ∑ n, s n + (ρ / 2) * ‖M_g - M + μ_g‖_F^2`. -/
@[expose]
noncomputable def clientSubproblemObjective {K P N_g : ℕ} (r_g ρ : ℝ)
    (M μ_g M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ) : ℝ :=
  lam_g * r_g + (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s n + (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2

/-- Definitional unfolding of `clientSubproblemObjective`. -/
theorem clientSubproblemObjective_def {K P N_g : ℕ} (r_g ρ : ℝ)
    (M μ_g M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ) :
    clientSubproblemObjective r_g ρ M μ_g M_g lam_g s =
      lam_g * r_g + (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, s n + (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2 :=
  rfl

/-- Feasibility predicate for the client epigraph subproblem, encoding the nominal sample loss
constraints, label-flip slack constraints, and dual-norm bounds. -/
@[expose]
def IsClientSubproblemFeasible {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ) : Prop :=
  (∀ n : Fin N_g, crammerSingerLoss M_g (e (samples n).1) (samples n).2 ≤ s n) ∧
  (∀ n : Fin N_g, ∀ y ∈ oneHotLabelSet K, y ≠ (samples n).2 →
    crammerSingerLoss M_g (e (samples n).1) y - κ * lam_g ≤ s n) ∧
  (∀ i j : Fin K,
    ‖Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel i - oneHotLabel j) M_g)‖ ≤
      lam_g)

/-- Definitional unfolding of `IsClientSubproblemFeasible`. -/
theorem isClientSubproblemFeasible_def {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ) :
    IsClientSubproblemFeasible e κ samples M_g lam_g s =
      ((∀ n : Fin N_g, crammerSingerLoss M_g (e (samples n).1) (samples n).2 ≤ s n) ∧
      (∀ n : Fin N_g, ∀ y ∈ oneHotLabelSet K, y ≠ (samples n).2 →
        crammerSingerLoss M_g (e (samples n).1) y - κ * lam_g ≤ s n) ∧
      (∀ i j : Fin K,
        ‖Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel i - oneHotLabel j) M_g)‖ ≤ lam_g)) :=
  rfl

/-- Characterization of `IsClientSubproblemFeasible`. -/
@[simp, grind =]
theorem isClientSubproblemFeasible_iff {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ) :
    IsClientSubproblemFeasible e κ samples M_g lam_g s ↔
      (∀ n : Fin N_g, crammerSingerLoss M_g (e (samples n).1) (samples n).2 ≤ s n) ∧
      (∀ n : Fin N_g, ∀ y ∈ oneHotLabelSet K, y ≠ (samples n).2 →
        crammerSingerLoss M_g (e (samples n).1) y - κ * lam_g ≤ s n) ∧
      (∀ i j : Fin K,
        ‖Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel i - oneHotLabel j) M_g)‖ ≤ lam_g) :=
  Iff.rfl

theorem localRobustLoss_eq_sup' {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    (lam_g : ℝ) :
    localRobustLoss e κ M_g x_n y_n lam_g =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦
          crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
            if oneHotLabel k = y_n then 0 else κ * lam_g) :=
  rfl

/-- Equivalence between the epigraph feasibility constraints `IsClientSubproblemFeasible` and
the sample-wise `localRobustLoss` and `dualNormPenalty` bounds when sample labels are one-hot. -/
theorem isClientSubproblemFeasible_iff_localRobustLoss {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) (s : Fin N_g → ℝ) :
    IsClientSubproblemFeasible e κ samples M_g lam_g s ↔
      (∀ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g ≤ s n) ∧
        dualNormPenalty e M_g ≤ lam_g := by
  rw [isClientSubproblemFeasible_iff, dualNormPenalty_le_iff, ← and_assoc]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨h1, h2⟩ n
    rw [localRobustLoss_eq_sup']
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    by_cases hk : oneHotLabel k = (samples n).2
    · simp only [hk, ite_true, sub_zero]
      exact h1 n
    · simp only [hk, ite_false]
      exact h2 n (oneHotLabel k) (oneHotLabel_mem_oneHotLabelSet k) hk
  · intro h
    refine ⟨fun n ↦ ?_, fun n y hy_mem hne ↦ ?_⟩
    · obtain ⟨k, hk⟩ := mem_oneHotLabelSet_iff.mp (hy n)
      have hle := (Finset.le_sup' (fun c : Fin K ↦
        crammerSingerLoss M_g (e (samples n).1) (oneHotLabel c) -
          if oneHotLabel c = (samples n).2 then 0 else κ * lam_g)
        (Finset.mem_univ k)).trans (h n)
      simpa [← hk] using hle
    · obtain ⟨k, rfl⟩ := mem_oneHotLabelSet_iff.mp hy_mem
      have hle := (Finset.le_sup' (fun c : Fin K ↦
        crammerSingerLoss M_g (e (samples n).1) (oneHotLabel c) -
          if oneHotLabel c = (samples n).2 then 0 else κ * lam_g)
        (Finset.mem_univ k)).trans (h n)
      simpa [hne] using hle

/-- Reformulated client objective with slack variables eliminated in favor of `localRobustLoss`. -/
@[expose]
noncomputable def clientReformulatedObjective {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ ρ : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M μ_g M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) : ℝ :=
  lam_g * r_g +
    (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g +
    (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2

/-- Definitional unfolding of `clientReformulatedObjective`. -/
theorem clientReformulatedObjective_def {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ ρ : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M μ_g M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    clientReformulatedObjective e r_g κ ρ samples M μ_g M_g lam_g =
      lam_g * r_g +
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_g +
        (ρ / 2) * ‖M_g - M + μ_g‖ ^ 2 :=
  rfl

theorem coordDotFunctional_oneHotLabel_sub {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (i j : Fin K) (v : E) :
    Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel i - oneHotLabel j) M_g) v =
      (M_g *ᵥ e v) i - (M_g *ᵥ e v) j := by
  rw [Optimization.coordDotFunctional_apply]
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, PiLp.sub_apply, oneHotLabel_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Lipschitz / dual-norm variation bound for the Crammer–Singer loss at any one-hot label:
`ℓ_CS(M_g; e x, v_{(j)}) - ℓ_CS(M_g; e x', v_{(j)}) ≤ φ(M_g) ‖x - x'‖`. -/
theorem crammerSingerLoss_sub_le_dualNormPenalty_mul_norm {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x x' : E) (j : Fin K) :
    crammerSingerLoss M_g (e x) (oneHotLabel j) -
        crammerSingerLoss M_g (e x') (oneHotLabel j) ≤
      dualNormPenalty e M_g * ‖x - x'‖ := by
  rw [crammerSingerLoss_oneHotLabel, crammerSingerLoss_oneHotLabel]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin K ↦ (M_g *ᵥ e x) k - (M_g *ᵥ e x) j + if k = j then 0 else 1)
  have hle' := Finset.le_sup'
    (fun k : Fin K ↦ (M_g *ᵥ e x') k - (M_g *ᵥ e x') j + if k = j then 0 else 1)
    (Finset.mem_univ k₀)
  have hdiff : ((M_g *ᵥ e x) k₀ - (M_g *ᵥ e x) j + if k₀ = j then 0 else 1) -
      ((M_g *ᵥ e x') k₀ - (M_g *ᵥ e x') j + if k₀ = j then 0 else 1) =
      Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g) (x - x') := by
    rw [coordDotFunctional_oneHotLabel_sub, map_sub, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  have hop : Optimization.coordDotFunctional e
      (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g) (x - x') ≤
      ‖Optimization.coordDotFunctional e
        (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g)‖ * ‖x - x'‖ :=
    (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
        (Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g))
        (x - x'))
  have hpen : ‖Optimization.coordDotFunctional e
      (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g)‖ ≤ dualNormPenalty e M_g :=
    (dualNormPenalty_le_iff e M_g).mp le_rfl k₀ j
  calc
    Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ (M_g *ᵥ e x) k - (M_g *ᵥ e x) j + if k = j then 0 else 1) -
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ (M_g *ᵥ e x') k - (M_g *ᵥ e x') j + if k = j then 0 else 1)
        ≤ ((M_g *ᵥ e x) k₀ - (M_g *ᵥ e x) j + if k₀ = j then 0 else 1) -
            ((M_g *ᵥ e x') k₀ - (M_g *ᵥ e x') j + if k₀ = j then 0 else 1) := by linarith
    _ = Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g) (x - x') := hdiff
    _ ≤ ‖Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel k₀ - oneHotLabel j) M_g)‖ * ‖x - x'‖ := hop
    _ ≤ dualNormPenalty e M_g * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right hpen (norm_nonneg _)

/-- Linear growth upper bound on `crammerSingerLoss` over `oneHotLabelSet K`:
`crammerSingerLoss M_g (e x) y ≤ 1 + dualNormPenalty e M_g * ‖x‖`. -/
theorem crammerSingerLoss_le_one_add_dualNormPenalty_mul_norm {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x : E) {y : EuclideanSpace ℝ (Fin K)}
    (hy : y ∈ oneHotLabelSet K) :
    crammerSingerLoss M_g (e x) y ≤ 1 + dualNormPenalty e M_g * ‖x‖ := by
  obtain ⟨j, rfl⟩ := mem_oneHotLabelSet_iff.mp hy
  have hlip := crammerSingerLoss_sub_le_dualNormPenalty_mul_norm e M_g x 0 j
  have h0 : crammerSingerLoss M_g (e 0) (oneHotLabel j) ≤ 1 := by
    rw [crammerSingerLoss_oneHotLabel]
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    simp only [map_zero, Matrix.mulVec_zero, Pi.zero_apply, sub_zero, zero_add]
    split_ifs <;> norm_num
  rw [sub_zero] at hlip
  linarith

private lemma separableTransportCostENNReal_eq {E : Type*} [NormedAddCommGroup E] {K : ℕ}
    (κ : ℝ) (z : (E × EuclideanSpace ℝ (Fin K)) × (E × EuclideanSpace ℝ (Fin K))) :
    separableTransportCostENNReal κ z = ENNReal.ofReal (separableTransportCost κ z.1 z.2) :=
  rfl

private lemma lintegral_ofReal_norm_fst_lt_top_of_hasFiniteMoment {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    {P₀ : Measure (E × EuclideanSpace ℝ (Fin K))} [IsFiniteMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 1 P₀) :
    ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂P₀ < ⊤ := by
  obtain ⟨ξ₀, hξ₀⟩ := TauCeti.hasFiniteMoment_def.1 hP₀
  have hint_dist : Integrable (fun ξ ↦ dist ξ ξ₀) P₀ :=
    memLp_one_iff_integrable.1 (memLp_dist_iff_memLp_edist.2 hξ₀)
  have hmono : ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂P₀ ≤
      ∫⁻ ξ, (ENNReal.ofReal (dist ξ ξ₀) + ENNReal.ofReal ‖ξ₀.1‖) ∂P₀ := by
    refine lintegral_mono fun ξ ↦ ?_
    rw [← ENNReal.ofReal_add dist_nonneg (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖ξ.1‖ ≤ ‖ξ.1 - ξ₀.1‖ + ‖ξ₀.1‖ := by
      simpa [sub_add_cancel] using norm_add_le (ξ.1 - ξ₀.1) ξ₀.1
    have h2 : ‖ξ.1 - ξ₀.1‖ ≤ dist ξ ξ₀ := by
      rw [dist_eq_norm]
      exact norm_fst_le (ξ - ξ₀)
    linarith
  refine hmono.trans_lt ?_
  rw [lintegral_add_right (fun ξ ↦ ENNReal.ofReal (dist ξ ξ₀)) measurable_const, lintegral_const]
  have hfin1 : ∫⁻ ξ, ENNReal.ofReal (dist ξ ξ₀) ∂P₀ < ⊤ := by
    have hfi := hint_dist.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfi
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg] using hfi
  exact ENNReal.add_lt_top.mpr
    ⟨hfin1, ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top (measure_lt_top P₀ _)⟩

private lemma lintegral_ofReal_norm_fst_lt_top_of_mem {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {r_g κ : ℝ} (hκ : 0 ≤ κ) {P₀ : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hP0_fst : ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂P₀ < ⊤)
    {Q : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hQ : Q ∈ wassersteinAmbiguitySet r_g κ P₀) :
    ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂Q < ⊤ := by
  have hcost_lt : TauCeti.transportCost (separableTransportCostENNReal κ) P₀ Q < ⊤ :=
    hQ.2.2.trans_lt ENNReal.ofReal_ne_top.lt_top
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp hcost_lt
  have hfst_eq : ∫⁻ z, ENNReal.ofReal ‖z.1.1‖ ∂π = ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂P₀ := by
    rw [← hπ.fst_eq]
    exact (lintegral_map (μ := π) (ENNReal.continuous_ofReal.measurable.comp
      continuous_fst.norm.measurable) measurable_fst).symm
  have hsnd_eq : ∫⁻ z, ENNReal.ofReal ‖z.2.1‖ ∂π = ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂Q := by
    rw [← hπ.snd_eq]
    exact (lintegral_map (μ := π) (ENNReal.continuous_ofReal.measurable.comp
      continuous_fst.norm.measurable) measurable_snd).symm
  have hmono : ∫⁻ z, ENNReal.ofReal ‖z.2.1‖ ∂π ≤
      ∫⁻ z, (separableTransportCostENNReal κ z + ENNReal.ofReal ‖z.1.1‖) ∂π := by
    refine lintegral_mono fun z ↦ ?_
    rw [separableTransportCostENNReal_eq,
      ← ENNReal.ofReal_add (separableTransportCost_nonneg hκ z.1 z.2) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖z.2.1‖ ≤ ‖z.1.1 - z.2.1‖ + ‖z.1.1‖ := by
      rw [norm_sub_rev]
      simpa [sub_add_cancel] using norm_add_le (z.2.1 - z.1.1) z.1.1
    have h2 : ‖z.1.1 - z.2.1‖ ≤ separableTransportCost κ z.1 z.2 := by
      rw [separableTransportCost_def]
      split_ifs <;> linarith
    linarith
  have hadd : ∫⁻ z, (separableTransportCostENNReal κ z + ENNReal.ofReal ‖z.1.1‖) ∂π =
      (∫⁻ z, separableTransportCostENNReal κ z ∂π) + ∫⁻ z, ENNReal.ofReal ‖z.1.1‖ ∂π :=
    lintegral_add_right (fun z ↦ separableTransportCostENNReal κ z)
      (ENNReal.continuous_ofReal.measurable.comp
        (continuous_fst.comp continuous_fst).norm.measurable)
  rw [← hsnd_eq]
  refine hmono.trans_lt ?_
  rw [hadd, hfst_eq]
  exact ENNReal.add_lt_top.mpr ⟨hπ_lt, hP0_fst⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_crammerSingerLoss_snd {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) :
    Continuous (fun ξ : E × EuclideanSpace ℝ (Fin K) ↦
      crammerSingerLoss M_g (e ξ.1) ξ.2) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have h1 : @Continuous
      (Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K)) ℝ
      (@instTopologicalSpaceProd _ _ Pi.topologicalSpace _) _
      (fun p ↦ crammerSingerLoss p.1 p.2.1 p.2.2) :=
    continuous_crammerSingerLoss
  have hconst : @Continuous (E × EuclideanSpace ℝ (Fin K)) (Matrix (Fin K) (Fin P) ℝ)
      _ Pi.topologicalSpace (fun _ ↦ M_g) :=
    @continuous_const _ _ _ Pi.topologicalSpace M_g
  have hpair : Continuous (fun ξ : E × EuclideanSpace ℝ (Fin K) ↦ (e ξ.1, ξ.2)) :=
    (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst).prodMk continuous_snd
  have h2 : @Continuous (E × EuclideanSpace ℝ (Fin K))
      (Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K))
      _ (@instTopologicalSpaceProd _ _ Pi.topologicalSpace _)
      (fun ξ ↦ (M_g, (e.toLinearMap ∘ Prod.fst) ξ, ξ.2)) :=
    hconst.prodMk hpair
  have heq : (fun ξ : E × EuclideanSpace ℝ (Fin K) ↦
      crammerSingerLoss M_g (e ξ.1) ξ.2) =
      (fun p : Matrix (Fin K) (Fin P) ℝ × (Fin P → ℝ) × EuclideanSpace ℝ (Fin K) ↦
        crammerSingerLoss p.1 p.2.1 p.2.2) ∘
      (fun ξ : E × EuclideanSpace ℝ (Fin K) ↦
        (M_g, (e.toLinearMap ∘ Prod.fst) ξ, ξ.2)) := rfl
  rw [heq]
  exact @Continuous.comp _ _ _ _ (@instTopologicalSpaceProd _ _ Pi.topologicalSpace _) _
    _ _ h1 h2

/-- Integrability of `ξ ↦ crammerSingerLoss M_g (e ξ.1) ξ.2` against every measure in
`wassersteinAmbiguitySet r_g κ P₀` whenever `0 ≤ κ` and the nominal finite measure `P₀` has
finite first moment. -/
theorem integrable_crammerSingerLoss_of_mem_wassersteinAmbiguitySet_of_hasFiniteMoment
    {K P : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ : ℝ} (hκ : 0 ≤ κ)
    {P₀ : Measure (E × EuclideanSpace ℝ (Fin K))} [IsFiniteMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 1 P₀) (M_g : Matrix (Fin K) (Fin P) ℝ)
    {Q : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hQ : Q ∈ wassersteinAmbiguitySet r_g κ P₀) :
    Integrable (fun ξ ↦ crammerSingerLoss M_g (e ξ.1) ξ.2) Q := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : IsProbabilityMeasure Q := hQ.1
  have hQ_fst_lt : ∫⁻ ξ, ENNReal.ofReal ‖ξ.1‖ ∂Q < ⊤ :=
    lintegral_ofReal_norm_fst_lt_top_of_mem hκ
      (lintegral_ofReal_norm_fst_lt_top_of_hasFiniteMoment hP₀) hQ
  refine ⟨(continuous_crammerSingerLoss_snd e M_g).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae : ∀ᵐ ξ ∂Q, ‖crammerSingerLoss M_g (e ξ.1) ξ.2‖ₑ ≤
      1 + ENNReal.ofReal (dualNormPenalty e M_g) * ENNReal.ofReal ‖ξ.1‖ := by
    refine (ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ ?_
    have hnonneg : 0 ≤ crammerSingerLoss M_g (e ξ.1) ξ.2 :=
      crammerSingerLoss_nonneg M_g (e ξ.1) hξ.2
    have hle : crammerSingerLoss M_g (e ξ.1) ξ.2 ≤ 1 + dualNormPenalty e M_g * ‖ξ.1‖ :=
      crammerSingerLoss_le_one_add_dualNormPenalty_mul_norm e M_g ξ.1 hξ.2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (dualNormPenalty_nonneg e M_g) (norm_nonneg _)),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (dualNormPenalty_nonneg e M_g)]
  refine (lintegral_mono_ae hae).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top Q _),
      ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hQ_fst_lt⟩

/-- Integrability of `ξ ↦ crammerSingerLoss M_g (e ξ.1) ξ.2` against every measure in
`wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples)` whenever `0 ≤ κ`. -/
theorem integrable_crammerSingerLoss_of_mem_wassersteinAmbiguitySet {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ : ℝ} (hκ : 0 ≤ κ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ)
    {Q : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hQ : Q ∈ wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples)) :
    Integrable (fun ξ ↦ crammerSingerLoss M_g (e ξ.1) ξ.2) Q := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  exact integrable_crammerSingerLoss_of_mem_wassersteinAmbiguitySet_of_hasFiniteMoment
    e hκ (hasFiniteMoment_finiteProbMeasure 1 samples _) M_g hQ

end ClientSubproblemAndIntegrability

/-! ### 3. Exact Wasserstein DRO strong duality for the Crammer–Singer loss -/

section WassersteinDROStrongDuality

/-- One-dimensional empirical Wasserstein DRO dual objective
`λ * r_g + N_g⁻¹ ∑ n, L_n(M_g, λ)`. -/
@[expose]
noncomputable def droDualObj {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam : ℝ) : ℝ :=
  lam * r_g +
    (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam

theorem droDualObj_def {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ : ℝ) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam : ℝ) :
    droDualObj e r_g κ samples M_g lam =
      lam * r_g +
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam :=
  rfl

theorem sum_ite_mem_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (c : ℝ) :
    (∑ x : ι, if x ∈ S then c else 0) = (S.card : ℝ) * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem crammerSingerLoss_le_localRobustLoss {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) {y_n : EuclideanSpace ℝ (Fin K)}
    (hy_n : y_n ∈ oneHotLabelSet K) (lam : ℝ) :
    crammerSingerLoss M_g (e x_n) y_n ≤ localRobustLoss e κ M_g x_n y_n lam := by
  obtain ⟨j, rfl⟩ := mem_oneHotLabelSet_iff.mp hy_n
  rw [localRobustLoss_eq_sup']
  have hle := Finset.le_sup' (fun k : Fin K ↦
    crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
      if oneHotLabel k = oneHotLabel j then 0 else κ * lam) (Finset.mem_univ j)
  refine le_trans ?_ hle
  simp

theorem uniformProbMeasure_mem_wassersteinAmbiguitySet {K N_g : ℕ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {r_g κ : ℝ} (_hr : 0 ≤ r_g) (_hκ : 0 ≤ κ) [NeZero N_g]
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K) :
    uniformProbMeasure samples ∈
      wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples) := by
  have : IsProbabilityMeasure (uniformProbMeasure samples) :=
    isProbabilityMeasure_uniformProbMeasure samples
  refine Optimization.self_mem_transportAmbiguityBall
    (measurable_separableTransportCostENNReal κ)
    (fun ξ ↦ by simp [separableTransportCostENNReal_eq]) _ _ ?_ r_g
  rw [uniformProbMeasure_def, finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hnot : samples n ∉ (Set.univ ×ˢ oneHotLabelSet K)ᶜ :=
    fun h ↦ h ⟨Set.mem_univ _, hy n⟩
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Weak duality for the inner Crammer–Singer 1-Wasserstein DRO problem: for every dual
multiplier `lam ≥ dualNormPenalty e M_g`, every measure `Q` in the ambiguity set has expected
loss at most `lam * r_g + (N_g : ℝ)⁻¹ * ∑ n, localRobustLoss e κ M_g x_n y_n lam`. -/
theorem integral_crammerSingerLoss_le_dualObj {K P N_g : ℕ} [NeZero K] [NeZero N_g] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (M_g : Matrix (Fin K) (Fin P) ℝ) {Q : Measure (E × EuclideanSpace ℝ (Fin K))}
    (hQ : Q ∈ wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples))
    {lam : ℝ} (hlam : dualNormPenalty e M_g ≤ lam) :
    ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q ≤
      lam * r_g +
        (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam := by
  classical
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : IsProbabilityMeasure Q := hQ.1
  have hlam0 : 0 ≤ lam := (dualNormPenalty_nonneg e M_g).trans hlam
  have hint_Q : Integrable (fun ξ ↦ crammerSingerLoss M_g (e ξ.1) ξ.2) Q :=
    integrable_crammerSingerLoss_of_mem_wassersteinAmbiguitySet e hκ.le samples M_g hQ
  let P₀ := uniformProbMeasure samples
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_uniformProbMeasure samples
  let L_fn : E × EuclideanSpace ℝ (Fin K) → ℝ :=
    fun ξ ↦ localRobustLoss e κ M_g ξ.1 ξ.2 lam
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / (lam + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  have hlt : TauCeti.transportCost (separableTransportCostENNReal κ) P₀ Q <
      ENNReal.ofReal (r_g + δ') :=
    hQ.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp hlt
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let d_real : (E × EuclideanSpace ℝ (Fin K)) × (E × EuclideanSpace ℝ (Fin K)) → ℝ :=
    fun z ↦ separableTransportCost κ z.1 z.2
  have hd_meas : Measurable d_real := by
    refine Measurable.add
      ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)).norm.measurable
      ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
      measurable_const measurable_const
  have hint_d : Integrable d_real π := by
    refine ⟨hd_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (fun z ↦ ‖d_real z‖ₑ) = separableTransportCostENNReal κ := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (separableTransportCost_nonneg hκ.le z.1 z.2),
        separableTransportCostENNReal_eq]
    rw [hrew]
    exact hπ_lt.trans_le le_top
  have hint_d_le : ∫ z, d_real z ∂π ≤ r_g + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all π fun z ↦ separableTransportCost_nonneg hκ.le z.1 z.2)
      hd_meas.aestronglyMeasurable]
    have hle : ∫⁻ z, ENNReal.ofReal (d_real z) ∂π ≤ ENNReal.ofReal (r_g + δ') := by
      simpa only [separableTransportCostENNReal_eq] using hπ_lt.le
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle
  have hint_snd : Integrable (fun z : (E × EuclideanSpace ℝ (Fin K)) ×
      (E × EuclideanSpace ℝ (Fin K)) ↦ crammerSingerLoss M_g (e z.2.1) z.2.2) π :=
    hπ.integrable_comp_snd hint_Q
  have hint_L : Integrable L_fn P₀ := by
    dsimp [P₀]
    rw [uniformProbMeasure_def]
    exact integrable_finiteProbMeasure samples _ L_fn
  have hint_fst : Integrable (fun z : (E × EuclideanSpace ℝ (Fin K)) ×
      (E × EuclideanSpace ℝ (Fin K)) ↦ L_fn z.1) π :=
    hπ.integrable_comp_fst hint_L
  have hae1 : ∀ᵐ z ∂π, z.1 ∈ Finset.univ.image samples := by
    have hP0_ae : ∀ᵐ ξ ∂P₀, ξ ∈ Finset.univ.image samples := by
      dsimp [P₀]
      rw [uniformProbMeasure_def]
      exact finiteProbMeasure_ae_mem_image samples _
    exact hπ.measurePreserving_fst.quasiMeasurePreserving.ae hP0_ae
  have hae2 : ∀ᵐ z ∂π, z.2 ∈ Set.univ ×ˢ oneHotLabelSet K :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hQ.2.1)
  have hae_ineq : ∀ᵐ z ∂π,
      crammerSingerLoss M_g (e z.2.1) z.2.2 ≤ L_fn z.1 + lam * d_real z := by
    filter_upwards [hae1, hae2] with z hz1 hz2
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hz1
    obtain ⟨j, hj⟩ := mem_oneHotLabelSet_iff.mp hz2.2
    rw [hj]
    have hlip := crammerSingerLoss_sub_le_dualNormPenalty_mul_norm e M_g z.2.1 z.1.1 j
    have hpen : dualNormPenalty e M_g * ‖z.2.1 - z.1.1‖ ≤ lam * ‖z.1.1 - z.2.1‖ := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
    have hloc : crammerSingerLoss M_g (e z.1.1) (oneHotLabel j) -
        (if oneHotLabel j = z.1.2 then 0 else κ * lam) ≤ L_fn z.1 := by
      dsimp [L_fn]
      rw [localRobustLoss_eq_sup']
      exact Finset.le_sup' (fun k : Fin K ↦
        crammerSingerLoss M_g (e z.1.1) (oneHotLabel k) -
          if oneHotLabel k = z.1.2 then 0 else κ * lam) (Finset.mem_univ j)
    have hd_eq : lam * ‖z.1.1 - z.2.1‖ + (if oneHotLabel j = z.1.2 then 0 else κ * lam) =
        lam * d_real z := by
      dsimp [d_real]
      rw [separableTransportCost_def]
      by_cases heq : z.1.2 = oneHotLabel j
      · simp only [hj, heq, ite_true]
        ring
      · have hne : oneHotLabel j ≠ z.1.2 := fun h ↦ heq h.symm
        simp only [hj, heq, hne, ite_false]
        ring
    linarith
  have hint_mono := integral_mono_ae hint_snd (hint_fst.add (hint_d.const_mul lam)) hae_ineq
  change ∫ z, crammerSingerLoss M_g (e z.2.1) z.2.2 ∂π ≤
    ∫ z, (L_fn z.1 + lam * d_real z) ∂π at hint_mono
  rw [integral_add hint_fst (hint_d.const_mul lam), integral_const_mul,
    hπ.integral_comp_snd hint_Q.aestronglyMeasurable,
    hπ.integral_comp_fst hint_L.aestronglyMeasurable] at hint_mono
  have hP0_eq : ∫ ξ, L_fn ξ ∂P₀ =
      (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam := by
    dsimp [P₀]
    rw [integral_uniformProbMeasure, Fintype.card_fin, smul_eq_mul]
  rw [hP0_eq] at hint_mono
  have hmul_le : lam * ∫ z, d_real z ∂π ≤ lam * (r_g + δ') :=
    mul_le_mul_of_nonneg_left hint_d_le hlam0
  have hlam_δ : lam * δ' ≤ δ := by
    have hle1 : lam / (lam + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      lam * δ' = (lam / (lam + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  linarith

private lemma continuous_localRobustLoss {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) :
    Continuous (localRobustLoss e κ M_g x_n y_n) := by
  change Continuous (fun lam : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin K ↦ crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
      if oneHotLabel k = y_n then 0 else κ * lam))
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
    Continuous.sub continuous_const ?_
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul continuous_id

/-- Existence of a dual minimizer `lam_star ≥ dualNormPenalty e M_g` attaining the infimum of
the 1-Wasserstein DRO dual objective over `{lam | dualNormPenalty e M_g ≤ lam}`. -/
theorem exists_dualMin_wassersteinDRO {K P N_g : ℕ} [NeZero K] [NeZero N_g] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    {r_g κ : ℝ} (hr : 0 ≤ r_g) (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ) :
    ∃ lam_star : ℝ,
      dualNormPenalty e M_g ≤ lam_star ∧
      IsLeast
        ((fun lam : ℝ ↦ lam * r_g +
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam) ''
          {lam : ℝ | dualNormPenalty e M_g ≤ lam})
        (lam_star * r_g +
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star) := by
  let g := droDualObj e r_g κ samples M_g
  let φ := dualNormPenalty e M_g
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  have ha_le : ∀ (n : Fin N_g) (lam : ℝ),
      crammerSingerLoss M_g (e (samples n).1) (samples n).2 ≤
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam :=
    fun n lam ↦ crammerSingerLoss_le_localRobustLoss e κ M_g (samples n).1 (hy n) lam
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · let B_n : Fin N_g → ℝ := fun n ↦
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
        (crammerSingerLoss M_g (e (samples n).1) (oneHotLabel k) -
          crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ
    let lam_star : ℝ := max φ (Finset.univ.sup' Finset.univ_nonempty B_n)
    have hlam_ge : φ ≤ lam_star := le_max_left _ _
    have hL_eq : ∀ n : Fin N_g,
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star =
          crammerSingerLoss M_g (e (samples n).1) (samples n).2 := fun n ↦ by
      refine le_antisymm ?_ (ha_le n lam_star)
      rw [localRobustLoss_eq_sup']
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      split_ifs with hk
      · rw [sub_zero, hk]
      · have hBn : (crammerSingerLoss M_g (e (samples n).1) (oneHotLabel k) -
            crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ ≤ lam_star := by
          have h1 : (crammerSingerLoss M_g (e (samples n).1) (oneHotLabel k) -
              crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ ≤ B_n n :=
            Finset.le_sup' (fun c : Fin K ↦
              (crammerSingerLoss M_g (e (samples n).1) (oneHotLabel c) -
                crammerSingerLoss M_g (e (samples n).1) (samples n).2) / κ)
              (Finset.mem_univ k)
          have h2 : B_n n ≤ Finset.univ.sup' Finset.univ_nonempty B_n :=
            Finset.le_sup' B_n (Finset.mem_univ n)
          exact h1.trans (h2.trans (le_max_right _ _))
        have hmul := (div_le_iff₀ hκ).mp hBn
        linarith
    refine ⟨lam_star, hlam_ge, ⟨lam_star, hlam_ge, rfl⟩, ?_⟩
    rintro _ ⟨lam, _, rfl⟩
    simp only [mul_zero, zero_add, hL_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
    exact Finset.sum_le_sum fun n _ ↦ ha_le n lam
  · let a_avg : ℝ :=
      (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, crammerSingerLoss M_g (e (samples n).1) (samples n).2
    let B : ℝ := max φ ((g φ - a_avg) / r_g + 1)
    have hφB : φ ≤ B := le_max_left _ _
    have hcont : Continuous g := by
      refine Continuous.add (continuous_id.mul continuous_const)
        (continuous_const.mul (continuous_sum_finset Finset.univ _ fun n _ ↦ ?_))
      exact continuous_localRobustLoss e κ M_g (samples n).1 (samples n).2
    obtain ⟨lam_star, hmem, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨φ, le_rfl, hφB⟩ hcont.continuousOn
    refine ⟨lam_star, hmem.1, ⟨lam_star, hmem.1, rfl⟩, ?_⟩
    rintro _ ⟨lam, hlam_ge, rfl⟩
    rcases le_or_gt lam B with hleB | hgtB
    · exact isMinOn_iff.mp hmin lam ⟨hlam_ge, hleB⟩
    · have hmin_φ : g lam_star ≤ g φ := isMinOn_iff.mp hmin φ ⟨le_rfl, hφB⟩
      have hgt1 : (g φ - a_avg) / r_g < lam := by
        have : (g φ - a_avg) / r_g + 1 < lam := lt_of_le_of_lt (le_max_right _ _) hgtB
        linarith
      have hgt2 : g φ - a_avg < lam * r_g := (div_lt_iff₀ hr_pos).mp hgt1
      have ha_sum : a_avg ≤
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g, localRobustLoss e κ M_g (samples n).1 (samples n).2 lam := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
        exact Finset.sum_le_sum fun n _ ↦ ha_le n lam
      dsimp [g, droDualObj] at hmin_φ hgt2 ⊢
      linarith

/-- Finite set of alternative class indices `k : Fin K` whose one-hot vector differs from `y_n`. -/
@[expose]
noncomputable def flipIndexSet {K : ℕ} (y_n : EuclideanSpace ℝ (Fin K)) :
    Finset (Fin K) := by
  classical
  exact Finset.univ.filter (fun k : Fin K ↦ oneHotLabel k ≠ y_n)

/-- Alternative class index `k ≠ y_n` maximizing the Crammer–Singer loss at `(M_g, x_n)`. -/
@[expose]
noncomputable def optimalFlipIdx {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) {y_n : EuclideanSpace ℝ (Fin K)}
    (h : (flipIndexSet y_n).Nonempty) : Fin K :=
  Classical.choose (Finset.exists_mem_eq_sup' h
    (fun k : Fin K ↦ crammerSingerLoss M_g (e x_n) (oneHotLabel k)))

theorem optimalFlipIdx_ne {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) {y_n : EuclideanSpace ℝ (Fin K)}
    (h : (flipIndexSet y_n).Nonempty) :
    oneHotLabel (optimalFlipIdx e M_g x_n h) ≠ y_n := by
  have hmem := (Classical.choose_spec (Finset.exists_mem_eq_sup' h
    (fun k : Fin K ↦ crammerSingerLoss M_g (e x_n) (oneHotLabel k)))).1
  exact (Finset.mem_filter.mp hmem).2

theorem localRobustLoss_eq_max_of_nonempty {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) {y_n : EuclideanSpace ℝ (Fin K)}
    (hy_n : y_n ∈ oneHotLabelSet K) (h : (flipIndexSet y_n).Nonempty) (lam : ℝ) :
    localRobustLoss e κ M_g x_n y_n lam =
      max (crammerSingerLoss M_g (e x_n) y_n)
        (crammerSingerLoss M_g (e x_n) (oneHotLabel (optimalFlipIdx e M_g x_n h)) - κ * lam) := by
  let k_star := optimalFlipIdx e M_g x_n h
  have hk_ne : oneHotLabel k_star ≠ y_n := optimalFlipIdx_ne e M_g x_n h
  have hk_eq := (Classical.choose_spec (Finset.exists_mem_eq_sup' h
    (fun k : Fin K ↦ crammerSingerLoss M_g (e x_n) (oneHotLabel k)))).2
  have hk_max : ∀ k ∈ flipIndexSet y_n,
      crammerSingerLoss M_g (e x_n) (oneHotLabel k) ≤
        crammerSingerLoss M_g (e x_n) (oneHotLabel k_star) := fun k hk ↦
    (Finset.le_sup' (fun c : Fin K ↦
      crammerSingerLoss M_g (e x_n) (oneHotLabel c)) hk).trans_eq hk_eq
  refine le_antisymm ?_ ?_
  · rw [localRobustLoss_eq_sup']
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    by_cases hk : oneHotLabel k = y_n
    · simp only [hk, ite_true, sub_zero]
      exact le_max_left _ _
    · simp only [hk, ite_false]
      have hk_mem : k ∈ flipIndexSet y_n := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      exact (sub_le_sub_right (hk_max k hk_mem) (κ * lam)).trans (le_max_right _ _)
  · refine max_le (crammerSingerLoss_le_localRobustLoss e κ M_g x_n hy_n lam) ?_
    rw [localRobustLoss_eq_sup']
    have hle := Finset.le_sup' (fun k : Fin K ↦
      crammerSingerLoss M_g (e x_n) (oneHotLabel k) -
        if oneHotLabel k = y_n then 0 else κ * lam) (Finset.mem_univ k_star)
    simp only [hk_ne, ite_false] at hle
    exact hle

theorem localRobustLoss_eq_self_of_empty {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) {y_n : EuclideanSpace ℝ (Fin K)}
    (hy_n : y_n ∈ oneHotLabelSet K) (h : ¬ (flipIndexSet y_n).Nonempty) (lam : ℝ) :
    localRobustLoss e κ M_g x_n y_n lam = crammerSingerLoss M_g (e x_n) y_n := by
  refine le_antisymm ?_ (crammerSingerLoss_le_localRobustLoss e κ M_g x_n hy_n lam)
  rw [localRobustLoss_eq_sup']
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have hk : oneHotLabel k = y_n := by
    by_contra hne
    exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩⟩
  simp [hk]

theorem localRobustLoss_antitone {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {κ : ℝ} (hκ : 0 < κ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    localRobustLoss e κ M_g x_n y_n lam₂ ≤ localRobustLoss e κ M_g x_n y_n lam₁ := by
  rw [localRobustLoss_eq_sup', localRobustLoss_eq_sup']
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have hle := Finset.le_sup' (fun c : Fin K ↦
    crammerSingerLoss M_g (e x_n) (oneHotLabel c) -
      if oneHotLabel c = y_n then 0 else κ * lam₁) (Finset.mem_univ k)
  by_cases hk : oneHotLabel k = y_n
  · simp only [hk, ↓reduceIte, sub_zero] at hle ⊢
    exact hle
  · simp only [hk, ↓reduceIte] at hle ⊢
    have hmul : κ * lam₁ ≤ κ * lam₂ := mul_le_mul_of_nonneg_left hlam hκ.le
    linarith

/-- Three-branch support points `(x_n, y_n)`, `(x_n, yFlip n)`, and `zExtra` indexed by
`Fin N_g × Fin 3` for primal Wasserstein attainment. -/
@[expose]
noncomputable def threeBranchPts {K N_g : ℕ} {E : Type*}
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (yFlip : Fin N_g → EuclideanSpace ℝ (Fin K))
    (zExtra : E × EuclideanSpace ℝ (Fin K)) :
    Fin N_g × Fin 3 → E × EuclideanSpace ℝ (Fin K) :=
  fun p ↦
    if p.2 = 0 then samples p.1
    else if p.2 = 1 then ((samples p.1).1, yFlip p.1)
    else zExtra

/-- Probability weights over `Fin N_g × Fin 3` splitting mass `(1 / N_g)` across unperturbed,
label-flipped, and feature-shifted transport branches. -/
@[expose]
noncomputable def threeBranchWeights (N_g : ℕ) [NeZero N_g]
    (w : Fin N_g → ℝ) (ε : ℝ) : Fin N_g × Fin 3 → ℝ :=
  let n₀ : Fin N_g := ⟨0, NeZero.pos N_g⟩
  fun p ↦
    if p.2 = 0 then (1 - w p.1) * (if p.1 = n₀ then 1 - ε else 1) / N_g
    else if p.2 = 1 then w p.1 * (if p.1 = n₀ then 1 - ε else 1) / N_g
    else (if p.1 = n₀ then ε else 0) / N_g

theorem threeBranchWeights_apply_zero_eq (N_g : ℕ) [NeZero N_g] (w : Fin N_g → ℝ) (ε : ℝ)
    {n : Fin N_g} (hn : n = ⟨0, NeZero.pos N_g⟩) :
    threeBranchWeights N_g w ε (n, 0) = (1 - w n) * (1 - ε) / N_g := by
  dsimp only [threeBranchWeights]
  simp [hn]

theorem threeBranchWeights_apply_zero_ne (N_g : ℕ) [NeZero N_g] (w : Fin N_g → ℝ) (ε : ℝ)
    {n : Fin N_g} (hn : n ≠ ⟨0, NeZero.pos N_g⟩) :
    threeBranchWeights N_g w ε (n, 0) = (1 - w n) / N_g := by
  have hne0 : n ≠ 0 := hn
  dsimp only [threeBranchWeights]
  simp [hne0]

theorem threeBranchWeights_apply_one_eq (N_g : ℕ) [NeZero N_g] (w : Fin N_g → ℝ) (ε : ℝ)
    {n : Fin N_g} (hn : n = ⟨0, NeZero.pos N_g⟩) :
    threeBranchWeights N_g w ε (n, 1) = w n * (1 - ε) / N_g := by
  dsimp only [threeBranchWeights]
  simp [hn]

theorem threeBranchWeights_apply_one_ne (N_g : ℕ) [NeZero N_g] (w : Fin N_g → ℝ) (ε : ℝ)
    {n : Fin N_g} (hn : n ≠ ⟨0, NeZero.pos N_g⟩) :
    threeBranchWeights N_g w ε (n, 1) = w n / N_g := by
  have hne0 : n ≠ 0 := hn
  dsimp only [threeBranchWeights]
  simp [hne0]

theorem threeBranchWeights_apply_two_eq (N_g : ℕ) [NeZero N_g] (w : Fin N_g → ℝ) (ε : ℝ)
    {n : Fin N_g} (hn : n = ⟨0, NeZero.pos N_g⟩) :
    threeBranchWeights N_g w ε (n, 2) = ε / N_g := by
  dsimp only [threeBranchWeights]
  simp [hn]

theorem threeBranchWeights_apply_two_ne (N_g : ℕ) [NeZero N_g] (w : Fin N_g → ℝ) (ε : ℝ)
    {n : Fin N_g} (hn : n ≠ ⟨0, NeZero.pos N_g⟩) :
    threeBranchWeights N_g w ε (n, 2) = 0 := by
  have hne0 : n ≠ 0 := hn
  dsimp only [threeBranchWeights]
  simp [hne0]

theorem threeBranchWeights_nonneg (N_g : ℕ) [NeZero N_g]
    {w : Fin N_g → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (p : Fin N_g × Fin 3) :
    0 ≤ threeBranchWeights N_g w ε p := by
  have h1w : 0 ≤ 1 - w p.1 := sub_nonneg.mpr (hw1 p.1)
  have h1e : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hw_p : 0 ≤ w p.1 := hw0 p.1
  dsimp only [threeBranchWeights]
  split_ifs <;> positivity

private lemma threeBranchWeights_sum_three (N_g : ℕ) [NeZero N_g]
    (w : Fin N_g → ℝ) (ε : ℝ) (n : Fin N_g) :
    ∑ m : Fin 3, threeBranchWeights N_g w ε (n, m) = (N_g : ℝ)⁻¹ := by
  rw [Fin.sum_univ_three]
  dsimp only [threeBranchWeights]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  split_ifs <;> ring

private lemma isWeightVec_threeBranchWeights (N_g : ℕ) [NeZero N_g]
    {w : Fin N_g → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsWeightVec (threeBranchWeights N_g w ε) := by
  refine ⟨threeBranchWeights_nonneg N_g hw0 hw1 hε0 hε1, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [threeBranchWeights_sum_three]
  have hN : (N_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_g)
  simp [Finset.sum_const, nsmul_eq_mul, hN]

/-- Three-branch discrete transport distribution lies in `wassersteinAmbiguitySet` whenever its
expected feature-and-label transport cost is at most `r_g`. -/
theorem threeBranchMeasure_mem_wassersteinAmbiguitySet {K P N_g : ℕ} [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ : ℝ} (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    {w : Fin N_g → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    {yFlip : Fin N_g → EuclideanSpace ℝ (Fin K)}
    (hyFlip : ∀ n : Fin N_g, yFlip n ∈ oneHotLabelSet K)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {zExtra : E × EuclideanSpace ℝ (Fin K)} (hzExtra : zExtra.2 ∈ oneHotLabelSet K)
    (hcost : ∑ n : Fin N_g,
      (threeBranchWeights N_g w ε (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
        threeBranchWeights N_g w ε (n, 2) * separableTransportCost κ (samples n) zExtra) ≤ r_g) :
    finiteProbMeasure (threeBranchPts samples yFlip zExtra) (threeBranchWeights N_g w ε) ∈
      wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  let zPts := threeBranchPts samples yFlip zExtra
  let wQ := threeBranchWeights N_g w ε
  have hwQ : IsWeightVec wQ := isWeightVec_threeBranchWeights N_g hw0 hw1 hε0 hε1
  have hprob : IsProbabilityMeasure (finiteProbMeasure zPts wQ) :=
    isProbabilityMeasure_finiteProbMeasure zPts hwQ
  rw [mem_wassersteinAmbiguitySet_iff]
  refine ⟨hprob, ?_, ?_⟩
  · rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp2 : (zPts p).2 ∈ oneHotLabelSet K := by
      dsimp [zPts, threeBranchPts]
      split_ifs
      · exact hy p.1
      · exact hyFlip p.1
      · exact hzExtra
    have hnot : zPts p ∉ (Set.univ ×ˢ oneHotLabelSet K)ᶜ :=
      fun h ↦ h ⟨Set.mem_univ _, hp2⟩
    rw [Set.indicator_of_notMem hnot, mul_zero]
  · rw [uniformProbMeasure_def, Fintype.card_fin]
    let W : Fin N_g → (Fin N_g × Fin 3) → ℝ := fun n p ↦ if n = p.1 then wQ p else 0
    have hW : IsDiscreteCoupling (fun _ : Fin N_g ↦ (N_g : ℝ)⁻¹) wQ W := by
      refine ⟨fun n p ↦ ?_, fun n ↦ ?_, fun p ↦ ?_⟩
      · dsimp [W]
        split_ifs
        · exact hwQ.nonneg p
        · exact le_rfl
      · dsimp [W]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact threeBranchWeights_sum_three N_g w ε n
      · dsimp [W]
        rw [Finset.sum_ite_eq']
        simp
    have hπ := isCoupling_discreteCouplingMeasure samples zPts hW
    have hle := TauCeti.transportCost_le_lintegral hπ (separableTransportCostENNReal κ)
    rw [lintegral_discreteCouplingMeasure] at hle
    have hsum_eq : ∑ i : Fin N_g, ∑ j : Fin N_g × Fin 3,
        ENNReal.ofReal (W i j) * separableTransportCostENNReal κ (samples i, zPts j) =
        ENNReal.ofReal (∑ n : Fin N_g,
          (wQ (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
            wQ (n, 2) * separableTransportCost κ (samples n) zExtra)) := by
      have hinner : ∀ n : Fin N_g, ∑ j : Fin N_g × Fin 3,
          ENNReal.ofReal (W n j) * separableTransportCostENNReal κ (samples n, zPts j) =
          ENNReal.ofReal (wQ (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
            wQ (n, 2) * separableTransportCost κ (samples n) zExtra) := fun n ↦ by
        rw [Fintype.sum_prod_type]
        have hcol : ∀ n' : Fin N_g, (∑ m : Fin 3,
            ENNReal.ofReal (W n (n', m)) *
              separableTransportCostENNReal κ (samples n, zPts (n', m))) =
            if n = n' then
              ENNReal.ofReal (wQ (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
                wQ (n, 2) * separableTransportCost κ (samples n) zExtra)
            else 0 := fun n' ↦ by
          by_cases hnn' : n = n'
          · subst hnn'
            rw [Fin.sum_univ_three]
            simp only [W, ite_true, separableTransportCostENNReal_eq, zPts, threeBranchPts,
              Fin.isValue, Fin.reduceEq, ite_false]
            have h0 : separableTransportCost κ (samples n) (samples n) = 0 :=
              separableTransportCost_self κ (samples n)
            have h1 : separableTransportCost κ (samples n) ((samples n).1, yFlip n) =
                if (samples n).2 = yFlip n then 0 else κ := by
              rw [separableTransportCost_def]
              simp
            have hd1 : 0 ≤ (if (samples n).2 = yFlip n then 0 else κ) := by
              split_ifs <;> [exact le_rfl; exact hκ.le]
            have hd2 : 0 ≤ separableTransportCost κ (samples n) zExtra :=
              separableTransportCost_nonneg hκ.le (samples n) zExtra
            rw [h0, ENNReal.ofReal_zero, mul_zero, zero_add, h1,
              ← ENNReal.ofReal_mul (hwQ.nonneg (n, 1)), ← ENNReal.ofReal_mul (hwQ.nonneg (n, 2)),
              ← ENNReal.ofReal_add (mul_nonneg (hwQ.nonneg (n, 1)) hd1)
                (mul_nonneg (hwQ.nonneg (n, 2)) hd2)]
          · simp [W, hnn']
        simp_rw [hcol, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [hinner]
      rw [← ENNReal.ofReal_sum_of_nonneg]
      intro n _
      refine add_nonneg
        (mul_nonneg (hwQ.nonneg (n, 1)) (by split_ifs <;> [exact le_rfl; exact hκ.le]))
        (mul_nonneg (hwQ.nonneg (n, 2)) (separableTransportCost_nonneg hκ.le (samples n) zExtra))
    rw [hsum_eq] at hle
    exact hle.trans (ENNReal.ofReal_le_ofReal hcost)

theorem integral_crammerSingerLoss_threeBranchMeasure {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_g : Matrix (Fin K) (Fin P) ℝ)
    {w : Fin N_g → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    (yFlip : Fin N_g → EuclideanSpace ℝ (Fin K))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (zExtra : E × EuclideanSpace ℝ (Fin K)) :
    ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂
        finiteProbMeasure (threeBranchPts samples yFlip zExtra) (threeBranchWeights N_g w ε) =
      ∑ n : Fin N_g,
        (threeBranchWeights N_g w ε (n, 0) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
          threeBranchWeights N_g w ε (n, 1) * crammerSingerLoss M_g (e (samples n).1) (yFlip n) +
          threeBranchWeights N_g w ε (n, 2) * crammerSingerLoss M_g (e zExtra.1) zExtra.2) := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  rw [integral_finiteProbMeasure _ (threeBranchWeights_nonneg N_g hw0 hw1 hε0 hε1),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [threeBranchPts, Fin.isValue, ite_true, Fin.reduceEq, ite_false, smul_eq_mul]

theorem twoBranch_attains_dualObj {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) {r_g κ : ℝ} (hκ : 0 < κ)
    {samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hy : ∀ n : Fin N_g, (samples n).2 ∈ oneHotLabelSet K)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_star : ℝ)
    {w : Fin N_g → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    {yFlip : Fin N_g → EuclideanSpace ℝ (Fin K)}
    (hyFlip : ∀ n : Fin N_g, yFlip n ∈ oneHotLabelSet K)
    (hflip_val : ∀ n : Fin N_g, w n ≠ 0 →
      yFlip n ≠ (samples n).2 ∧
      crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star + κ * lam_star)
    (hstay_val : ∀ n : Fin N_g, w n ≠ 1 →
      crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
        localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star)
    (hbudget : ∑ n : Fin N_g, (w n / N_g) * κ ≤ r_g)
    (hcomp : (r_g - ∑ n : Fin N_g, (w n / N_g) * κ) * lam_star = 0) :
    ∃ Q ∈ wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples),
      ∫ ξ, crammerSingerLoss M_g (e ξ.1) ξ.2 ∂Q =
        lam_star * r_g +
          (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
            localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star := by
  let n₀ : Fin N_g := ⟨0, NeZero.pos N_g⟩
  let zExtra := samples n₀
  let Q := finiteProbMeasure (threeBranchPts samples yFlip zExtra) (threeBranchWeights N_g w 0)
  have hQ_mem : Q ∈ wassersteinAmbiguitySet r_g κ (uniformProbMeasure samples) := by
    refine threeBranchMeasure_mem_wassersteinAmbiguitySet e hκ hy hw0 hw1 hyFlip
      le_rfl zero_le_one (hy n₀) ?_
    have hterm : ∀ n : Fin N_g,
        threeBranchWeights N_g w 0 (n, 1) * (if (samples n).2 = yFlip n then 0 else κ) +
          threeBranchWeights N_g w 0 (n, 2) * separableTransportCost κ (samples n) zExtra ≤
          (w n / N_g) * κ := fun n ↦ by
      have hw2 : threeBranchWeights N_g w 0 (n, 2) = 0 := by
        dsimp [threeBranchWeights]
        split_ifs <;> simp
      have hw1_eq : threeBranchWeights N_g w 0 (n, 1) = w n / N_g := by
        dsimp [threeBranchWeights]
        split_ifs <;> simp
      rw [hw2, zero_mul, add_zero, hw1_eq]
      by_cases hwn : w n = 0
      · simp [hwn]
      · have hne : (samples n).2 ≠ yFlip n := (hflip_val n hwn).1.symm
        simp [hne]
    exact (Finset.sum_le_sum fun n _ ↦ hterm n).trans hbudget
  refine ⟨Q, hQ_mem, ?_⟩
  rw [integral_crammerSingerLoss_threeBranchMeasure e samples M_g hw0 hw1 yFlip le_rfl zero_le_one]
  have hterm_int : ∀ n : Fin N_g,
      threeBranchWeights N_g w 0 (n, 0) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
        threeBranchWeights N_g w 0 (n, 1) * crammerSingerLoss M_g (e (samples n).1) (yFlip n) +
        threeBranchWeights N_g w 0 (n, 2) * crammerSingerLoss M_g (e zExtra.1) zExtra.2 =
        (N_g : ℝ)⁻¹ * localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star +
          ((w n / N_g) * κ) * lam_star := fun n ↦ by
    have hw0_eq : threeBranchWeights N_g w 0 (n, 0) = (1 - w n) / N_g := by
      dsimp [threeBranchWeights]
      split_ifs <;> simp
    have hw1_eq : threeBranchWeights N_g w 0 (n, 1) = w n / N_g := by
      dsimp [threeBranchWeights]
      split_ifs <;> simp
    have hw2_eq : threeBranchWeights N_g w 0 (n, 2) = 0 := by
      dsimp [threeBranchWeights]
      split_ifs <;> simp
    rw [hw0_eq, hw1_eq, hw2_eq, zero_mul, add_zero]
    let L_n := localRobustLoss e κ M_g (samples n).1 (samples n).2 lam_star
    have h1 : (1 - w n) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 =
        (1 - w n) * L_n := by
      by_cases hw_one : w n = 1
      · simp [hw_one]
      · rw [hstay_val n hw_one]
    have h2 : w n * crammerSingerLoss M_g (e (samples n).1) (yFlip n) =
        w n * (L_n + κ * lam_star) := by
      by_cases hw_zero : w n = 0
      · simp [hw_zero]
      · rw [(hflip_val n hw_zero).2]
    calc
      ((1 - w n) / N_g) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
          (w n / N_g) * crammerSingerLoss M_g (e (samples n).1) (yFlip n)
          = ((1 - w n) * crammerSingerLoss M_g (e (samples n).1) (samples n).2 +
              w n * crammerSingerLoss M_g (e (samples n).1) (yFlip n)) / N_g := by ring
      _ = ((1 - w n) * L_n + w n * (L_n + κ * lam_star)) / N_g := by rw [h1, h2]
      _ = (N_g : ℝ)⁻¹ * L_n + ((w n / N_g) * κ) * lam_star := by ring
  have hsum_w : ∑ n : Fin N_g, (w n / N_g) * κ * lam_star =
      (∑ n : Fin N_g, (w n / N_g) * κ) * lam_star :=
    (Finset.sum_mul Finset.univ (fun n ↦ (w n / N_g) * κ) lam_star).symm
  simp_rw [hterm_int, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_w]
  linarith

theorem exists_unit_vec_attain_dualNormPenalty {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (M_g : Matrix (Fin K) (Fin P) ℝ) (hφ : 0 < dualNormPenalty e M_g) :
    ∃ (i_star j_star : Fin K) (u_star : E),
      ‖u_star‖ = 1 ∧
      Optimization.coordDotFunctional e
          (Matrix.vecMul (oneHotLabel i_star - oneHotLabel j_star) M_g) u_star =
        dualNormPenalty e M_g := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  obtain ⟨⟨i_star, j_star⟩, _, hij⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin K × Fin K)).Nonempty)
    (fun p : Fin K × Fin K ↦
      ‖Optimization.coordDotFunctional e (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖)
  let ψ := Optimization.coordDotFunctional e
    (Matrix.vecMul (oneHotLabel i_star - oneHotLabel j_star) M_g)
  have hψ_norm : ‖ψ‖ = dualNormPenalty e M_g :=
    le_antisymm ((dualNormPenalty_le_iff e M_g).mp le_rfl i_star j_star)
      ((dualNormPenalty_le_iff e M_g).mpr fun i j ↦
        (Finset.le_sup' (fun p : Fin K × Fin K ↦
          ‖Optimization.coordDotFunctional e
            (Matrix.vecMul (oneHotLabel p.1 - oneHotLabel p.2) M_g)‖)
          (Finset.mem_univ (i, j))).trans_eq hij)
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hψ_norm
    linarith
  obtain ⟨v, hv⟩ : ∃ v : E, ψ v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hψ_ne
    ext x
    exact hnone x
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact hv rfl
  let v₁ : E := ‖v‖⁻¹ • v
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨v₁, mem_sphere_zero_iff_norm.mpr hv₁_norm⟩
    (continuous_abs.comp ψ.continuous).continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
  have habs_eq : |ψ u₀| = ‖ψ‖ := by
    refine le_antisymm ?_ ?_
    · calc
        |ψ u₀| = ‖ψ u₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖u₀‖ := ψ.le_opNorm u₀
        _ = ‖ψ‖ := by rw [hu₀_norm, mul_one]
    · refine ContinuousLinearMap.opNorm_le_bound ψ (abs_nonneg _) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hx_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hmax := isMaxOn_iff.mp hu₀_max (‖x‖⁻¹ • x) hx_mem
        dsimp only [Function.comp_apply] at hmax
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hmax
        rw [Real.norm_eq_abs]
        calc
          |ψ x| = ‖x‖ * (‖x‖⁻¹ * |ψ x|) := by
            rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]
          _ ≤ ‖x‖ * |ψ u₀| := mul_le_mul_of_nonneg_left hmax (norm_nonneg x)
          _ = |ψ u₀| * ‖x‖ := mul_comm _ _
  refine ⟨i_star, j_star, if 0 ≤ ψ u₀ then u₀ else -u₀, ?_, ?_⟩
  · split_ifs <;> simp [hu₀_norm]
  · split_ifs with hpos
    · rw [← abs_of_nonneg hpos, habs_eq, hψ_norm]
    · have hneg : ψ u₀ < 0 := lt_of_not_ge hpos
      rw [map_neg, ← abs_of_neg hneg, habs_eq, hψ_norm]


end WassersteinDROStrongDuality

end Papers.arxiv_2610_13631
