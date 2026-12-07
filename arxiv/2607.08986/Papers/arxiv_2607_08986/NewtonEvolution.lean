module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Papers.arxiv_2607_08986.Defs

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Convolution Estimates, Test-Class Non-Vacuity, and Newton-to-Weak Evolution

This module establishes the Lipschitz, linear-growth, and coupling comparison bounds for
`convolveFunctionMeasure` and `vlasovField`, proves non-vacuity of the $C^\infty_c$ test class,
proves Hamiltonian conservation along $N$-particle Newton trajectories, develops the empirical
measure calculus, and proves the exact weak Vlasov evolution of the empirical measure curve.

## Main declarations

* `Papers.arxiv_2607_08986.convolveFunctionMeasure_lipschitz_in_x`,
  `Papers.arxiv_2607_08986.norm_convolveFunctionMeasure_sub_le_of_isCoupling`,
  `Papers.arxiv_2607_08986.lipschitzWith_convolveFunctionMeasure_of_isProbabilityMeasure`, and
  `Papers.arxiv_2607_08986.lipschitzWith_vlasovField_of_isProbabilityMeasure`: Lipschitz and
  coupling stability bounds for the convolved force field and Vlasov vector field.
* `Papers.arxiv_2607_08986.exists_nonzero_contDiff_top_hasCompactSupport`: non-vacuity of the
  `ContDiff ℝ (⊤ : ℕ∞)` compactly supported test function space.
* `Papers.arxiv_2607_08986.hasDerivAt_newtonHamiltonian_eq_zero`: conservation of the
  mean-field Hamiltonian under `AssW`.
* `Papers.arxiv_2607_08986.weakEvolutionEmpiricalMeasure` and
  `Papers.arxiv_2607_08986.empiricalMeasureSolvesVlasov`: exact weak Vlasov evolution of the
  $N$-particle empirical measure with explicit diagonal remainder and cancellation under `AssW`.

## Source correspondence

* Section 3.1 (`\label{ssec:newton-to-weak}`), lines 754–806 ->
  `hasDerivAt_newtonHamiltonian_eq_zero`, `weakEvolutionEmpiricalMeasure`,
  `empiricalMeasureSolvesVlasov`, `exists_nonzero_contDiff_top_hasCompactSupport`
* Section 3.3, line 918 -> `convolveFunctionMeasure_lipschitz_in_x`,
  `norm_convolveFunctionMeasure_sub_le_of_isCoupling`
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-! ### Convolution and Vlasov Vector Field Estimates -/

/-- Pointwise linear growth bound for a Lipschitz kernel $K : \mathbb{R}^d \to \mathbb{R}^d$. -/
theorem norm_sub_le_of_lipschitzWith {d : ℕ} {K : PhysSpace d → PhysSpace d} {L : NNReal}
    (hK : LipschitzWith L K) (x y : PhysSpace d) :
    ‖K (x - y)‖ ≤ (‖K 0‖ + (L : ℝ) * ‖x‖) + (L : ℝ) * ‖y‖ := by
  have h1 : ‖K (x - y) - K 0‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hK.dist_le_mul (x - y) 0
  have h2 : ‖K (x - y)‖ ≤ ‖K 0‖ + ‖K (x - y) - K 0‖ := by
    calc ‖K (x - y)‖ = ‖K 0 + (K (x - y) - K 0)‖ := by abel_nf
      _ ≤ ‖K 0‖ + ‖K (x - y) - K 0‖ := norm_add_le _ _
  have h3 : (L : ℝ) * ‖x - y‖ ≤ (L : ℝ) * (‖x‖ + ‖y‖) := by
    gcongr
    exact norm_sub_le x y
  linarith

/-- A Lipschitz kernel $y \mapsto K(x - y)$ is Bochner-integrable against any finite measure $\rho$
with finite first moment $\int \|y\|\,d\rho(y) < \infty$. -/
theorem integrable_sub_of_lipschitzWith {d : ℕ} {K : PhysSpace d → PhysSpace d} {L : NNReal}
    (hK : LipschitzWith L K) {ρ : Measure (PhysSpace d)} [IsFiniteMeasure ρ]
    (hρ : Integrable (fun y : PhysSpace d ↦ ‖y‖) ρ) (x : PhysSpace d) :
    Integrable (fun y : PhysSpace d ↦ K (x - y)) ρ := by
  have hcont : Continuous (fun y : PhysSpace d ↦ K (x - y)) :=
    hK.continuous.comp (continuous_const.sub continuous_id)
  refine ((integrable_const (‖K 0‖ + (L : ℝ) * ‖x‖)).add (hρ.const_mul (L : ℝ))).mono'
    hcont.aestronglyMeasurable (.of_forall fun y ↦ norm_sub_le_of_lipschitzWith hK x y)

/-- Linear growth bound on `convolveFunctionMeasure K ρ x` when $K(0) = 0$ and $\rho$ is a
probability measure with finite first moment. -/
theorem norm_convolveFunctionMeasure_le {d : ℕ} {K : PhysSpace d → PhysSpace d} {L : NNReal}
    (hK : LipschitzWith L K) (hK0 : K 0 = 0) {ρ : Measure (PhysSpace d)} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun y : PhysSpace d ↦ ‖y‖) ρ) (x : PhysSpace d) :
    ‖convolveFunctionMeasure K ρ x‖ ≤ (L : ℝ) * ‖x‖ + (L : ℝ) * ∫ y, ‖y‖ ∂ρ := by
  have hint := integrable_sub_of_lipschitzWith hK hρ x
  have hdom : Integrable (fun y : PhysSpace d ↦ (L : ℝ) * ‖x‖ + (L : ℝ) * ‖y‖) ρ :=
    (integrable_const ((L : ℝ) * ‖x‖)).add (hρ.const_mul (L : ℝ))
  calc ‖convolveFunctionMeasure K ρ x‖
      ≤ ∫ y, ‖K (x - y)‖ ∂ρ := by
        rw [convolveFunctionMeasure_def]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((L : ℝ) * ‖x‖ + (L : ℝ) * ‖y‖) ∂ρ := by
        refine integral_mono hint.norm hdom fun y ↦ ?_
        have h := norm_sub_le_of_lipschitzWith hK x y
        simpa [hK0] using h
    _ = (L : ℝ) * ‖x‖ + (L : ℝ) * ∫ y, ‖y‖ ∂ρ := by
        rw [integral_add (integrable_const _) (hρ.const_mul _), integral_const,
          integral_const_mul]
        simp [Measure.real]

/-- Spatial Lipschitz continuity of the convolved force field: if $K$ is $L$-Lipschitz and $\rho$
is a probability measure with finite first moment, then $x \mapsto (K * \rho)(x)$ is
$L$-Lipschitz. -/
theorem convolveFunctionMeasure_lipschitz_in_x {d : ℕ} {K : PhysSpace d → PhysSpace d}
    {L : NNReal} (hK : LipschitzWith L K) {ρ : Measure (PhysSpace d)} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun y : PhysSpace d ↦ ‖y‖) ρ) :
    LipschitzWith L (convolveFunctionMeasure K ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hint₁ := integrable_sub_of_lipschitzWith hK hρ x₁
  have hint₂ := integrable_sub_of_lipschitzWith hK hρ x₂
  rw [dist_eq_norm, convolveFunctionMeasure_def, convolveFunctionMeasure_def,
    ← integral_sub hint₁ hint₂]
  calc ‖∫ y, (K (x₁ - y) - K (x₂ - y)) ∂ρ‖
      ≤ ∫ y, ‖K (x₁ - y) - K (x₂ - y)‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : PhysSpace d, (L : ℝ) * dist x₁ x₂ ∂ρ := by
        refine integral_mono (hint₁.sub hint₂).norm (integrable_const _) fun y ↦ ?_
        have hlip := hK.dist_le_mul (x₁ - y) (x₂ - y)
        have hsub : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by abel
        simpa only [dist_eq_norm, hsub] using hlip
    _ = (L : ℝ) * dist x₁ x₂ := by
        rw [integral_const]
        simp [Measure.real]

/-- For any $L$-Lipschitz kernel $K : \mathbb{R}^d \to \mathbb{R}^d$ and any probability measure
$\rho$ on $\mathbb{R}^d$, the convolved field $x \mapsto (K * \rho)(x)$ is $L$-Lipschitz without
a finite-moment hypothesis. -/
theorem lipschitzWith_convolveFunctionMeasure_of_isProbabilityMeasure {d : ℕ}
    {K : PhysSpace d → PhysSpace d} {L : NNReal} (hK : LipschitzWith L K)
    (ρ : Measure (PhysSpace d)) [IsProbabilityMeasure ρ] :
    LipschitzWith L (convolveFunctionMeasure K ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  let g₁ : PhysSpace d → PhysSpace d := fun y ↦ K (x₁ - y)
  let g₂ : PhysSpace d → PhysSpace d := fun y ↦ K (x₂ - y)
  have hc₁ : Continuous g₁ := hK.continuous.comp (continuous_const.sub continuous_id)
  have hc₂ : Continuous g₂ := hK.continuous.comp (continuous_const.sub continuous_id)
  have hdiff_bound : ∀ y, ‖g₁ y - g₂ y‖ ≤ (L : ℝ) * dist x₁ x₂ := fun y ↦ by
    have hlip := hK.dist_le_mul (x₁ - y) (x₂ - y)
    have hsub : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by abel
    simpa only [g₁, g₂, dist_eq_norm, hsub] using hlip
  have hdiff_int : Integrable (fun y ↦ g₁ y - g₂ y) ρ :=
    (integrable_const ((L : ℝ) * dist x₁ x₂)).mono' (hc₁.sub hc₂).aestronglyMeasurable
      (.of_forall hdiff_bound)
  have hiff : Integrable g₁ ρ ↔ Integrable g₂ ρ :=
    ⟨fun h₁ ↦ by
      have heq : g₂ = fun y ↦ g₁ y - (g₁ y - g₂ y) := by ext y; simp [g₁, g₂]
      exact heq ▸ h₁.sub hdiff_int,
     fun h₂ ↦ by
      have heq : g₁ = fun y ↦ (g₁ y - g₂ y) + g₂ y := by ext y; simp [g₁, g₂]
      exact heq ▸ hdiff_int.add h₂⟩
  by_cases h₁ : Integrable g₁ ρ
  · have h₂ : Integrable g₂ ρ := hiff.mp h₁
    rw [dist_eq_norm, convolveFunctionMeasure_def, convolveFunctionMeasure_def,
      ← integral_sub h₁ h₂]
    calc ‖∫ y, (g₁ y - g₂ y) ∂ρ‖
        ≤ ∫ y, ‖g₁ y - g₂ y‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : PhysSpace d, (L : ℝ) * dist x₁ x₂ ∂ρ :=
          integral_mono hdiff_int.norm (integrable_const _) hdiff_bound
      _ = (L : ℝ) * dist x₁ x₂ := by rw [integral_const]; simp [Measure.real]
  · have h₂ : ¬ Integrable g₂ ρ := fun h ↦ h₁ (hiff.mpr h)
    rw [convolveFunctionMeasure_def, convolveFunctionMeasure_def,
      integral_undef h₁, integral_undef h₂, dist_self]
    positivity

/-- Coupling comparison estimate for `convolveFunctionMeasure`: for any coupling $\pi$ of two
phase-space measures $\mu_1, \mu_2 \in \mathcal{P}_1$, the difference between the convolved force
fields at $x_1$ and $x_2$ is bounded by $L \|x_1 - x_2\| + L \int \mathrm{dist}(z_1, z_2)\,d\pi$. -/
theorem norm_convolveFunctionMeasure_sub_le_of_isCoupling {d : ℕ}
    {K : PhysSpace d → PhysSpace d} {L : NNReal} (hK : LipschitzWith L K)
    {μ₁ μ₂ : Measure (PhaseSpace d)} (hμ₁ : HasFiniteFirstMoment μ₁)
    (hμ₂ : HasFiniteFirstMoment μ₂) {π : Measure (PhaseSpace d × PhaseSpace d)}
    (hπ : TauCeti.IsCoupling π μ₁ μ₂) (x₁ x₂ : PhysSpace d) :
    ‖convolveFunctionMeasure K (spatialMarginal μ₁) x₁ -
        convolveFunctionMeasure K (spatialMarginal μ₂) x₂‖ ≤
      (L : ℝ) * ‖x₁ - x₂‖ + (L : ℝ) * ∫ q, dist q.1 q.2 ∂π := by
  have : IsProbabilityMeasure μ₁ := hμ₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hμ₂.isProbabilityMeasure
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure (spatialMarginal μ₁) := hμ₁.isProbabilityMeasure_spatialMarginal
  have : IsProbabilityMeasure (spatialMarginal μ₂) := hμ₂.isProbabilityMeasure_spatialMarginal
  have hint_ρ₁ := integrable_sub_of_lipschitzWith hK hμ₁.integrable_norm_spatialMarginal x₁
  have hint_ρ₂ := integrable_sub_of_lipschitzWith hK hμ₂.integrable_norm_spatialMarginal x₂
  have hint_μ₁ : Integrable (fun z : PhaseSpace d ↦ K (x₁ - z.1)) μ₁ := by
    rw [spatialMarginal_def] at hint_ρ₁
    exact
      (integrable_map_measure hint_ρ₁.aestronglyMeasurable measurable_fst.aemeasurable).1 hint_ρ₁
  have hint_μ₂ : Integrable (fun z : PhaseSpace d ↦ K (x₂ - z.1)) μ₂ := by
    rw [spatialMarginal_def] at hint_ρ₂
    exact
      (integrable_map_measure hint_ρ₂.aestronglyMeasurable measurable_fst.aemeasurable).1 hint_ρ₂
  have h1 : convolveFunctionMeasure K (spatialMarginal μ₁) x₁ = ∫ q, K (x₁ - q.1.1) ∂π := by
    rw [convolveFunctionMeasure_def, spatialMarginal_def,
      integral_map measurable_fst.aemeasurable
        (spatialMarginal_def μ₁ ▸ hint_ρ₁).aestronglyMeasurable,
      ← hπ.integral_comp_fst hint_μ₁.aestronglyMeasurable]
  have h2 : convolveFunctionMeasure K (spatialMarginal μ₂) x₂ = ∫ q, K (x₂ - q.2.1) ∂π := by
    rw [convolveFunctionMeasure_def, spatialMarginal_def,
      integral_map measurable_fst.aemeasurable
        (spatialMarginal_def μ₂ ▸ hint_ρ₂).aestronglyMeasurable,
      ← hπ.integral_comp_snd hint_μ₂.aestronglyMeasurable]
  have hint_π₁ : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ K (x₁ - q.1.1)) π :=
    hπ.integrable_comp_fst hint_μ₁
  have hint_π₂ : Integrable (fun q : PhaseSpace d × PhaseSpace d ↦ K (x₂ - q.2.1)) π :=
    hπ.integrable_comp_snd hint_μ₂
  have hint_dist := hμ₁.integrable_dist_of_isCoupling hμ₂ hπ
  rw [h1, h2, ← integral_sub hint_π₁ hint_π₂]
  calc ‖∫ q, (K (x₁ - q.1.1) - K (x₂ - q.2.1)) ∂π‖
      ≤ ∫ q, ‖K (x₁ - q.1.1) - K (x₂ - q.2.1)‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ q, ((L : ℝ) * ‖x₁ - x₂‖ + (L : ℝ) * dist q.1 q.2) ∂π := by
        refine integral_mono (hint_π₁.sub hint_π₂).norm
          ((integrable_const _).add (hint_dist.const_mul _)) fun q ↦ ?_
        have hlip := hK.dist_le_mul (x₁ - q.1.1) (x₂ - q.2.1)
        rw [dist_eq_norm, dist_eq_norm] at hlip
        have hdecomp : (x₁ - q.1.1) - (x₂ - q.2.1) = (x₁ - x₂) - (q.1.1 - q.2.1) := by abel
        have htri : ‖(x₁ - q.1.1) - (x₂ - q.2.1)‖ ≤ ‖x₁ - x₂‖ + dist q.1 q.2 := by
          rw [hdecomp]
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [← dist_eq_norm]
          exact le_max_left (dist q.1.1 q.2.1) (dist q.1.2 q.2.2)
        calc ‖K (x₁ - q.1.1) - K (x₂ - q.2.1)‖
            ≤ (L : ℝ) * ‖(x₁ - q.1.1) - (x₂ - q.2.1)‖ := hlip
          _ ≤ (L : ℝ) * (‖x₁ - x₂‖ + dist q.1 q.2) := by gcongr
          _ = (L : ℝ) * ‖x₁ - x₂‖ + (L : ℝ) * dist q.1 q.2 := mul_add _ _ _
    _ = (L : ℝ) * ‖x₁ - x₂‖ + (L : ℝ) * ∫ q, dist q.1 q.2 ∂π := by
        rw [integral_add (integrable_const _) (hint_dist.const_mul _), integral_const,
          integral_const_mul]
        simp [Measure.real]

/-- At any time $t$ where $\rho_t$ is a probability measure, `vlasovField gradW ρ t` is
$\max(1, L)$-Lipschitz on phase space. -/
theorem lipschitzWith_vlasovField_of_isProbabilityMeasure {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (ρ : ℝ → Measure (PhysSpace d)) (t : ℝ) [IsProbabilityMeasure (ρ t)] :
    LipschitzWith (max 1 L) (vlasovField gradW ρ t) := by
  have hconv := lipschitzWith_convolveFunctionMeasure_of_isProbabilityMeasure hL (ρ t)
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [vlasovField_def, vlasovField_def, Prod.dist_eq]
  refine max_le ?_ ?_
  · calc dist z₁.2 z₂.2 ≤ dist z₁ z₂ := le_max_right _ _
      _ = 1 * dist z₁ z₂ := (one_mul _).symm
      _ ≤ ↑(max 1 L) * dist z₁ z₂ := by
          gcongr
          exact_mod_cast le_max_left (1 : NNReal) L
  · rw [dist_neg_neg]
    calc dist (convolveFunctionMeasure gradW (ρ t) z₁.1)
          (convolveFunctionMeasure gradW (ρ t) z₂.1)
        ≤ (L : ℝ) * dist z₁.1 z₂.1 := hconv.dist_le_mul z₁.1 z₂.1
      _ ≤ (L : ℝ) * dist z₁ z₂ := by
          gcongr
          exact le_max_left _ _
      _ ≤ ↑(max 1 L) * dist z₁ z₂ := by
          gcongr
          exact_mod_cast le_max_right (1 : NNReal) L

/-! ### Test-Function Class Non-Vacuity and Hamiltonian Conservation -/

/-- Non-vacuity of the $C^\infty_c(\mathbb{R}^d \times \mathbb{R}^d)$ test class: there exists a
compactly supported $C^\infty$ function $\varphi$ (`ContDiff ℝ (⊤ : ℕ∞) φ`) with
$\varphi(0) \neq 0$, certifying that the `ContDiff ℝ (⊤ : ℕ∞)` exponent does not collapse the test
class to $\{0\}$. -/
theorem exists_nonzero_contDiff_top_hasCompactSupport (d : ℕ) :
    ∃ φ : PhaseSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ φ 0 ≠ 0 := by
  let b : ContDiffBump (0 : PhaseSpace d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
  exact one_ne_zero

/-- Antisymmetry of the off-diagonal pairwise force sum for an odd interaction gradient:
$\sum_{i}\sum_{j \neq i} \langle v_j, \nabla W(x_i - x_j)\rangle =
-\sum_{i}\sum_{j \neq i} \langle v_i, \nabla W(x_i - x_j)\rangle$. -/
private theorem sum_offDiag_inner_second_eq_neg {d : ℕ} {N : ℕ}
    (gradW : PhysSpace d → PhysSpace d) (hod : ∀ y, gradW (-y) = -gradW y)
    (x v : Fin N → PhysSpace d) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (v j) (gradW (x i - x j))) =
      -∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (v i) (gradW (x i - x j)) := by
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (v j) (gradW (x i - x j))) =
        ∑ j : Fin N, ∑ i ∈ Finset.univ.erase j, inner ℝ (v j) (gradW (x i - x j)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, ne_eq,
        true_and, and_true] at h ⊢
      exact Ne.symm h
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · rintro ⟨j, i⟩ h
      refine ⟨⟨i, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, ne_eq,
        true_and, and_true] at h ⊢
      exact Ne.symm h
    · rintro ⟨i, j⟩ _
      rfl
  rw [hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : x j - x i = -(x i - x j) := by abel
  rw [hneg, hod, inner_neg_right]

/-- Conservation of the mean-field $N$-particle Hamiltonian along any Newton solution under
`AssW W`: $\frac{d}{dt} H_N(X(t), V(t)) = 0$. -/
theorem hasDerivAt_newtonHamiltonian_eq_zero {d : ℕ} {N : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    {X V : ℝ → Fin N → PhysSpace d} (hSol : IsNewtonSolution N gradW X V) (t : ℝ) :
    HasDerivAt (fun s ↦ newtonHamiltonian N W (X s) (V s)) 0 t := by
  obtain ⟨hSolX, hSolV⟩ := (isNewtonSolution_def N gradW X V).mp hSol
  have hkin : HasDerivAt (fun s ↦ ∑ i : Fin N, ‖V s i‖ ^ 2)
      (∑ i : Fin N, (2 : ℝ) * inner ℝ (V t i)
        (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j))) t := by
    have hsum : (fun s ↦ ∑ i : Fin N, ‖V s i‖ ^ 2) =
        ∑ i : Fin N, fun s ↦ @inner ℝ (PhysSpace d) _ (V s i) (V s i) := by
      ext s
      simp only [Finset.sum_apply, real_inner_self_eq_norm_sq]
    rw [hsum]
    refine HasDerivAt.sum fun i _ ↦ ?_
    have hinner := (hSolV t i).inner ℝ (hSolV t i)
    convert hinner using 1
    rw [real_inner_comm _ (V t i)]
    ring
  have hpot : HasDerivAt
      (fun s ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W (X s i - X s j))
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (gradW (X t i - X t j)) (V t i - V t j)) t := by
    have hsum : (fun s ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, W (X s i - X s j)) =
        ∑ i : Fin N, fun s ↦ ∑ j ∈ Finset.univ.erase i, W (X s i - X s j) := by
      ext s; simp
    rw [hsum]
    refine HasDerivAt.sum fun i _ ↦ ?_
    have hsum' : (fun s ↦ ∑ j ∈ Finset.univ.erase i, W (X s i - X s j)) =
        ∑ j ∈ Finset.univ.erase i, fun s ↦ W (X s i - X s j) := by
      ext s; simp
    rw [hsum']
    refine HasDerivAt.sum fun j _ ↦ ?_
    have hW := (AssW.differentiable (W := W) (X t i - X t j)).hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt t hW ((hSolX t i).sub (hSolX t j))
    have hval : fderiv ℝ W (X t i - X t j) (V t i - V t j) =
        inner ℝ (gradW (X t i - X t j)) (V t i - V t j) := by
      rw [hgradW, gradient, InnerProductSpace.toDual_symm_apply]
    rwa [hval] at hcomp
  have hcomb : HasDerivAt (fun s ↦ newtonHamiltonian N W (X s) (V s))
      ((2 * (N : ℝ))⁻¹ * (∑ i : Fin N, (2 : ℝ) * inner ℝ (V t i)
        (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j))) +
      (2 * (N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (gradW (X t i - X t j)) (V t i - V t j))) t := by
    simp_rw [newtonHamiltonian_def]
    exact HasDerivAt.add (hkin.const_mul (2 * (N : ℝ))⁻¹) (hpot.const_mul (2 * (N : ℝ) ^ 2)⁻¹)
  convert hcomb using 1
  have hod : ∀ y, gradW (-y) = -gradW y := fun y ↦ by
    rw [hgradW (-y), hgradW y, AssW.gradient_neg W y]
  have h1 : (∑ i : Fin N, (2 : ℝ) * inner ℝ (V t i)
        (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j))) =
      -(2 * (N : ℝ)⁻¹) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (V t i) (gradW (X t i - X t j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_sum]
    ring
  have h2 : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (gradW (X t i - X t j)) (V t i - V t j)) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        inner ℝ (V t i) (gradW (X t i - X t j)) := by
    have hsplit : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          inner ℝ (gradW (X t i - X t j)) (V t i - V t j)) =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (V t i) (gradW (X t i - X t j))) -
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, inner ℝ (V t j) (gradW (X t i - X t j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, real_inner_comm (gradW _), real_inner_comm (gradW _)]
    rw [hsplit, sum_offDiag_inner_second_eq_neg gradW hod (X t) (V t)]
    ring
  rw [h1, h2]
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · field_simp [hN]
    ring

/-! ### Empirical Measure Calculus and Exact Weak Evolution -/

/-- Total mass of a finite sum of Dirac measures on `Set.univ`. -/
private theorem finset_sum_dirac_univ {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (p : ι → α) :
    (∑ i ∈ s, Measure.dirac (p i)) Set.univ = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- For $N > 0$, `empiricalMeasure N x v` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {d : ℕ} {N : ℕ} (hN : 0 < N)
    (x v : Fin N → PhysSpace d) : IsProbabilityMeasure (empiricalMeasure N x v) := by
  constructor
  rw [empiricalMeasure_def, smul_apply, finset_sum_dirac_univ, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hN.ne') (ENNReal.natCast_ne_top N)

/-- Every function on phase space is integrable against a finite sum of Dirac measures. -/
private theorem integrable_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) (p : ι → α) (g : α → E) :
    Integrable g (∑ i ∈ s, Measure.dirac (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (integrable_dirac (by simp)).add_measure ih

/-- Bochner integral against a finite sum of Dirac measures. -/
private theorem integral_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) (p : ι → α) (g : α → E) :
    ∫ z, g z ∂(∑ i ∈ s, Measure.dirac (p i)) = ∑ i ∈ s, g (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (integrable_dirac (by simp)) (integrable_finset_sum_dirac s p g),
      integral_dirac, ih]

/-- Every function on phase space is integrable against `empiricalMeasure N x v`. -/
theorem integrable_empiricalMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (N : ℕ) (x v : Fin N → PhysSpace d) (g : PhaseSpace d → E) :
    Integrable g (empiricalMeasure N x v) := by
  rw [empiricalMeasure_def]
  by_cases hN : N = 0
  · subst hN
    simp
  · refine (integrable_finset_sum_dirac Finset.univ (fun i : Fin N ↦ (x i, v i)) g).smul_measure ?_
    exact ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN)

/-- Bochner integral against `empiricalMeasure N x v`:
$\int g\,d\mu^N = \frac{1}{N} \sum_{i=1}^N g(x_i, v_i)$. -/
@[simp]
theorem integral_empiricalMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (x v : Fin N → PhysSpace d) (g : PhaseSpace d → E) :
    ∫ z, g z ∂(empiricalMeasure N x v) = (N : ℝ)⁻¹ • ∑ i : Fin N, g (x i, v i) := by
  rw [empiricalMeasure_def, integral_smul_measure,
    integral_finset_sum_dirac Finset.univ (fun i : Fin N ↦ (x i, v i)) g,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- For $N > 0$, `empiricalMeasure N x v` has finite first moment. -/
theorem hasFiniteFirstMoment_empiricalMeasure {d : ℕ} {N : ℕ} (hN : 0 < N)
    (x v : Fin N → PhysSpace d) : HasFiniteFirstMoment (empiricalMeasure N x v) :=
  hasFiniteFirstMoment_iff.mpr
    ⟨isProbabilityMeasure_empiricalMeasure hN x v,
      integrable_empiricalMeasure N x v (fun z ↦ ‖z.1‖ + ‖z.2‖)⟩

/-- Pushforward of a finite sum of Dirac measures along a measurable map. -/
private theorem map_finset_sum_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) {ι : Type*} (s : Finset ι) (p : ι → α) :
    Measure.map f (∑ i ∈ s, Measure.dirac (p i)) = ∑ i ∈ s, Measure.dirac (f (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf,
      Measure.map_dirac' hf, ih]

/-- Spatial marginal of `empiricalMeasure N x v`:
$(\pi_x)_\#\mu^N = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$. -/
theorem spatialMarginal_empiricalMeasure {d : ℕ} (N : ℕ) (x v : Fin N → PhysSpace d) :
    spatialMarginal (empiricalMeasure N x v) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) := by
  rw [spatialMarginal_def, empiricalMeasure_def, Measure.map_smul,
    map_finset_sum_dirac measurable_fst Finset.univ (fun i : Fin N ↦ (x i, v i))]
  exact measurable_fst.aemeasurable

/-- Convolution of a kernel $K$ against the spatial marginal of `empiricalMeasure N x v`:
$(K * \rho^N)(y) = \frac{1}{N} \sum_{j=1}^N K(y - x_j)$. -/
theorem convolveFunctionMeasure_spatialMarginal_empiricalMeasure {d : ℕ}
    (N : ℕ) (K : PhysSpace d → PhysSpace d) (x v : Fin N → PhysSpace d) (y : PhysSpace d) :
    convolveFunctionMeasure K (spatialMarginal (empiricalMeasure N x v)) y =
      (N : ℝ)⁻¹ • ∑ j : Fin N, K (y - x j) := by
  rw [convolveFunctionMeasure_def, spatialMarginal_empiricalMeasure, integral_smul_measure,
    integral_finset_sum_dirac Finset.univ x (fun z ↦ K (y - z)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Decomposition of the Fréchet derivative of a differentiable phase-space test function $\varphi$
into its spatial and velocity gradients:
$D\varphi(z)(dx, dv) = \langle dx, \nabla_x\varphi(z)\rangle +
\langle dv, \nabla_v\varphi(z)\rangle$. -/
private theorem fderiv_phaseSpace_apply_eq_inner_gradient {d : ℕ}
    {φ : PhaseSpace d → ℝ} {z : PhaseSpace d} (hφ : DifferentiableAt ℝ φ z)
    (dx dv : PhysSpace d) :
    fderiv ℝ φ z (dx, dv) =
      inner ℝ dx (gradient (fun x ↦ φ (x, z.2)) z.1) +
      inner ℝ dv (gradient (fun v ↦ φ (z.1, v)) z.2) := by
  have hx : HasFDerivAt (fun x : PhysSpace d ↦ φ (x, z.2))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (PhysSpace d) (PhysSpace d))) z.1 :=
    hφ.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hv : HasFDerivAt (fun v : PhysSpace d ↦ φ (z.1, v))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (PhysSpace d) (PhysSpace d))) z.2 :=
    hφ.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hgx : inner ℝ dx (gradient (fun x ↦ φ (x, z.2)) z.1) = fderiv ℝ φ z (dx, 0) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hx.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hgv : inner ℝ dv (gradient (fun v ↦ φ (z.1, v)) z.2) = fderiv ℝ φ z (0, dv) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hv.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hgx, hgv, ← map_add]
  congr 1
  ext <;> simp

/-- **Weak evolution of the empirical measure along the Newton flow.**
Differentiating $\langle \mu^N_t, \varphi \rangle$ along a solution $(X, V)$ of the $N$-particle
Newton system and adding and subtracting the diagonal $i = j$ yields `WeakEvolutionEq` with explicit
diagonal remainder `empiricalDiagonalRemainder N gradW X V gradVφ`, together with the $O(1/N)$
remainder bound $|R^N(t)| \le N^{-1} \|\nabla W(0)\| B$ whenever $\|\nabla_v \varphi\| \le B$. -/
theorem weakEvolutionEmpiricalMeasure {d : ℕ} (N : ℕ)
    (gradW : PhysSpace d → PhysSpace d) (X V : ℝ → Fin N → PhysSpace d)
    (hSol : IsNewtonSolution N gradW X V)
    (φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (gradXφ gradVφ : PhaseSpace d → PhysSpace d)
    (hgradX : ∀ z, gradXφ z = gradient (fun x => φ (x, z.2)) z.1)
    (hgradV : ∀ z, gradVφ z = gradient (fun v => φ (z.1, v)) z.2) :
    WeakEvolutionEq gradW (empiricalMeasureCurve N X V) φ gradXφ gradVφ
      (empiricalDiagonalRemainder N gradW X V gradVφ) ∧
    (∀ B : ℝ, 0 ≤ B → (∀ z, ‖gradVφ z‖ ≤ B) → ∀ t : ℝ,
      |empiricalDiagonalRemainder N gradW X V gradVφ t| ≤
        (N : ℝ)⁻¹ * ‖gradW 0‖ * B) := by
  constructor
  · obtain ⟨hSolX, hSolV⟩ := (isNewtonSolution_def N gradW X V).mp hSol
    rw [weakEvolutionEq_def]
    intro t
    have hcurve : (fun s ↦ ∫ z, φ z ∂(empiricalMeasureCurve N X V s)) =
        fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (X s i, V s i) := by
      ext s
      simp [empiricalMeasureCurve_apply, smul_eq_mul]
    rw [hcurve]
    have hsum_deriv : HasDerivAt (fun s ↦ ∑ i : Fin N, φ (X s i, V s i))
        (∑ i : Fin N, (inner ℝ (V t i) (gradXφ (X t i, V t i)) -
          inner ℝ (convolveFunctionMeasure gradW
            (spatialMarginal (empiricalMeasureCurve N X V t)) (X t i))
            (gradVφ (X t i, V t i)) +
          (N : ℝ)⁻¹ * inner ℝ (gradW 0) (gradVφ (X t i, V t i)))) t := by
      have hfn : (fun s ↦ ∑ i : Fin N, φ (X s i, V s i)) =
          ∑ i : Fin N, fun s ↦ φ (X s i, V s i) := by
        ext s; simp
      rw [hfn]
      refine HasDerivAt.sum fun i _ ↦ ?_
      have hdiff : DifferentiableAt ℝ φ (X t i, V t i) :=
        (hφ.differentiable (by simp)).differentiableAt
      have htraj : HasDerivAt (fun s ↦ (X s i, V s i))
          (V t i, -(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j)) t :=
        (hSolX t i).prodMk (hSolV t i)
      have hcomp : HasDerivAt (fun s ↦ φ (X s i, V s i))
          (fderiv ℝ φ (X t i, V t i)
            (V t i, -(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j))) t :=
        HasFDerivAt.comp_hasDerivAt t hdiff.hasFDerivAt htraj
      convert hcomp using 1
      rw [fderiv_phaseSpace_apply_eq_inner_gradient hdiff, ← hgradX (X t i, V t i),
        ← hgradV (X t i, V t i)]
      have hdiag : (∑ j : Fin N, gradW (X t i - X t j)) =
          gradW 0 + ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ gradW (X t i - X t j)) (Finset.mem_univ i),
          sub_self]
      have hforce : (-(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (X t i - X t j)) =
          -convolveFunctionMeasure gradW
            (spatialMarginal (empiricalMeasureCurve N X V t)) (X t i) +
            (N : ℝ)⁻¹ • gradW 0 := by
        rw [empiricalMeasureCurve_apply,
          convolveFunctionMeasure_spatialMarginal_empiricalMeasure, hdiag, smul_add, neg_smul]
        abel
      rw [hforce, inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      ring
    have hmul := hsum_deriv.const_mul (N : ℝ)⁻¹
    convert hmul using 1
    simp only [empiricalMeasureCurve_apply, integral_empiricalMeasure, smul_eq_mul,
      empiricalDiagonalRemainder_def, Finset.sum_add_distrib, mul_add]
  · intro B hB hbound t
    by_cases hN : N = 0
    · subst hN
      simp [empiricalDiagonalRemainder_def]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
      rw [empiricalDiagonalRemainder_def, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
      have hsum_le : |∑ i : Fin N, (N : ℝ)⁻¹ * inner ℝ (gradW 0) (gradVφ (X t i, V t i))| ≤
          ∑ _i : Fin N, (N : ℝ)⁻¹ * (‖gradW 0‖ * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNpos.le)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _))
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, (N : ℝ)⁻¹ * inner ℝ (gradW 0) (gradVφ (X t i, V t i))|
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (N : ℝ)⁻¹ * (‖gradW 0‖ * B) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hNpos.le)
        _ = (N : ℝ)⁻¹ * ‖gradW 0‖ * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']

/-- **The empirical measure of an $N$-particle Newton system solves the weak Vlasov equation
exactly.** Under `AssW W`, evenness of $W$ forces $\nabla W(0) = 0$, killing the diagonal
remainder in `weakEvolutionEmpiricalMeasure`. -/
theorem empiricalMeasureSolvesVlasov {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (X V : ℝ → Fin N → PhysSpace d) (hSol : IsNewtonSolution N gradW X V) :
    IsVlasovSolution gradW (empiricalMeasureCurve N X V) := by
  rw [isVlasovSolution_def]
  intro φ hφ _hsupp gradXφ gradVφ hgradX hgradV
  have hrem : empiricalDiagonalRemainder N gradW X V gradVφ = fun _ ↦ 0 := by
    ext t
    simp [empiricalDiagonalRemainder_def, hgradW 0, AssW.gradient_zero W]
  rw [← hrem]
  exact (weakEvolutionEmpiricalMeasure N gradW X V hSol φ hφ gradXφ gradVφ hgradX hgradV).1

end Papers.arxiv_2607_08986

end
