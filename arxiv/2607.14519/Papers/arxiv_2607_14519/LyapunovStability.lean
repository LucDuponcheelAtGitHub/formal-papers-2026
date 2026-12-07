module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani,
"State-Dependent Metric Projection Neural Network for Variational Inequalities",
arXiv:2607.14519 (v1), https://arxiv.org/abs/2607.14519.
Original paper copyright (c) 2026 Mohammed Alshahrani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_14519.Operators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 4: Lyapunov Stability and Step-Size Analysis for SD-SPNN

This module formalizes Section 4 of Mohammed Alshahrani,
*State-Dependent Metric Projection Neural Network for Variational Inequalities*
(`arXiv:2607.14519v1`), including local nonexpansiveness of the projected map `T`, Lyapunov
stability of equilibria via the Euclidean and weighted quadratic Lyapunov functions, a 2D
counterexample showing that the paper's sufficient step-size inequality alone does not guarantee
local nonexpansiveness of `T` on constrained domains, and sharp repairs for constant-metric
cocoercive operators and general state-dependent metrics.

## Main declarations

- **Local nonexpansiveness**:
  `IsLocallyNonexpansiveOn`, `isLocallyNonexpansiveOn_def`, `isLocallyNonexpansiveOn_iff`,
  `IsLocallyNonexpansiveAt`, `isLocallyNonexpansiveAt_def`, `isLocallyNonexpansiveAt_iff`.
- **Lyapunov functions & stability**:
  `euclidLyapunov`, `euclidLyapunov_def`, `euclidLyapunov_apply`, `euclidLyapunov_nonneg`,
  `euclidLyapunov_eq_zero_iff`, `weightedLyapunov`, `weightedLyapunov_def`,
  `weightedLyapunov_apply`, `weightedLyapunov_nonneg`, `weightedLyapunov_one`,
  `one_div_mul_euclidLyapunov_le_weightedLyapunov`, `weightedLyapunov_le_mul_euclidLyapunov`,
  `hasDerivWithinAt_euclidLyapunov`, `inner_sdspnnStep_sub_nonpos_of_isLocallyNonexpansiveOn`,
  `antitoneOn_euclidLyapunov_of_isLocallyNonexpansiveOn`,
  `lyapunov_stability_of_isLocallyNonexpansiveOn`,
  `lyapunov_stability_Ici_of_isLocallyNonexpansiveOn`.
- **Regularity predicates**:
  `IsLipschitzOn`, `isLipschitzOn_def`, `isLipschitzOn_iff`,
  `IsCocoerciveOn`, `isCocoerciveOn_def`, `isCocoerciveOn_iff`.
- **Counterexample & sharp repairs for Lemma 9 (`main.tex:757-831`)**:
  `counterexample_lem_T_nonexp_sufficient`, `sdMetricNorm_sdspnnStep_sub_le_const_metric`,
  `isLocallyNonexpansiveOn_const_one`, `exists_lipschitzOnWith_sdspnnStep_nhds`,
  `locallyLipschitzOn_sdspnnStep_of_isLipschitzOn`,
  `exists_lipschitzOnWith_sdspnnStep_nhds_of_map_eq_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.14519v1`):
- Assumption 3 / Eq. (9) (`main.tex:527-534`):
  `IsLocallyNonexpansiveOn`, `IsLocallyNonexpansiveAt`.
- Theorem 6 / Eq. (10) (`main.tex:547-613`):
  `euclidLyapunov`, `weightedLyapunov`, `hasDerivWithinAt_euclidLyapunov`,
  `antitoneOn_euclidLyapunov_of_isLocallyNonexpansiveOn`,
  `lyapunov_stability_of_isLocallyNonexpansiveOn`.
- Assumptions 4–5 (`main.tex:622-638`): `IsLipschitzOn`.
- Lemma 9 / Eq. (11) (`main.tex:757-831`):
  `counterexample_lem_T_nonexp_sufficient`, `sdMetricNorm_sdspnnStep_sub_le_const_metric`,
  `exists_lipschitzOnWith_sdspnnStep_nhds`, `exists_lipschitzOnWith_sdspnnStep_nhds_of_map_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2607_14519

/-! ### Local Nonexpansiveness and Lyapunov Stability (Theorem 6) -/

section LyapunovStability

variable {n : ℕ}

/-- Assumption 3 (`main.tex:527-534`): `T := sdspnnStep S α M F` fixes `xbar ∈ S` and is
Euclidean nonexpansive on a relative neighborhood `U ∈ 𝓝[S] xbar` with `U ⊆ S`. -/
@[expose] def IsLocallyNonexpansiveOn (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xbar : EuclideanSpace ℝ (Fin n)) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  xbar ∈ S ∧ U ⊆ S ∧ U ∈ 𝓝[S] xbar ∧ sdspnnStep S α M F xbar = xbar ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖sdspnnStep S α M F x - sdspnnStep S α M F y‖ ≤ ‖x - y‖

theorem isLocallyNonexpansiveOn_def (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xbar : EuclideanSpace ℝ (Fin n)) (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsLocallyNonexpansiveOn S α M F xbar U =
      (xbar ∈ S ∧ U ⊆ S ∧ U ∈ 𝓝[S] xbar ∧ sdspnnStep S α M F xbar = xbar ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖sdspnnStep S α M F x - sdspnnStep S α M F y‖ ≤ ‖x - y‖) := rfl

theorem isLocallyNonexpansiveOn_iff {S : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsLocallyNonexpansiveOn S α M F xbar U ↔
      xbar ∈ S ∧ U ⊆ S ∧ U ∈ 𝓝[S] xbar ∧ sdspnnStep S α M F xbar = xbar ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖sdspnnStep S α M F x - sdspnnStep S α M F y‖ ≤ ‖x - y‖ := Iff.rfl

theorem IsLocallyNonexpansiveOn.mem_nhds_self {S : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsLocallyNonexpansiveOn S α M F xbar U) : xbar ∈ U := mem_of_mem_nhdsWithin h.1 h.2.2.1

/-- Existential form of Assumption 3 (`main.tex:527-534`): there exists a relative
neighborhood `U` of `xbar` in `S` on which `sdspnnStep S α M F` is nonexpansive. -/
@[expose] def IsLocallyNonexpansiveAt (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xbar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U, IsLocallyNonexpansiveOn S α M F xbar U

theorem isLocallyNonexpansiveAt_def (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xbar : EuclideanSpace ℝ (Fin n)) :
    IsLocallyNonexpansiveAt S α M F xbar = ∃ U, IsLocallyNonexpansiveOn S α M F xbar U := rfl

theorem isLocallyNonexpansiveAt_iff {S : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} :
    IsLocallyNonexpansiveAt S α M F xbar ↔ ∃ U, IsLocallyNonexpansiveOn S α M F xbar U := Iff.rfl

/-- Quadratic Euclidean Lyapunov function $V(x) := \frac{1}{2}\|x - \bar{x}\|^2$. -/
@[expose] noncomputable def euclidLyapunov (xbar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - xbar‖ ^ 2

theorem euclidLyapunov_def (xbar x : EuclideanSpace ℝ (Fin n)) :
    euclidLyapunov xbar x = (1 / 2 : ℝ) * ‖x - xbar‖ ^ 2 := rfl

@[simp, grind =]
theorem euclidLyapunov_apply (xbar x : EuclideanSpace ℝ (Fin n)) :
    euclidLyapunov xbar x = (1 / 2 : ℝ) * ‖x - xbar‖ ^ 2 := rfl

theorem euclidLyapunov_nonneg (xbar x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclidLyapunov xbar x := by rw [euclidLyapunov_apply]; positivity

theorem euclidLyapunov_eq_zero_iff (xbar x : EuclideanSpace ℝ (Fin n)) :
    euclidLyapunov xbar x = 0 ↔ x = xbar := by
  rw [euclidLyapunov_apply, mul_eq_zero]; norm_num [sub_eq_zero]

theorem euclidLyapunov_le_iff (xbar x y : EuclideanSpace ℝ (Fin n)) :
    euclidLyapunov xbar x ≤ euclidLyapunov xbar y ↔ ‖x - xbar‖ ≤ ‖y - xbar‖ := by
  rw [euclidLyapunov_apply, euclidLyapunov_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]⟩
  nlinarith [norm_nonneg (x - xbar), norm_nonneg (y - xbar)]

/-- Matrix-weighted quadratic Lyapunov function
$V_Q(x) := \frac{1}{2}\|x - \bar{x}\|_Q^2$ (`main.tex:607-613`). -/
@[expose] noncomputable def weightedLyapunov (Q : Matrix (Fin n) (Fin n) ℝ)
    (xbar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * sdMetricNorm Q (x - xbar) ^ 2

theorem weightedLyapunov_def (Q : Matrix (Fin n) (Fin n) ℝ) (xbar x : EuclideanSpace ℝ (Fin n)) :
    weightedLyapunov Q xbar x = (1 / 2 : ℝ) * sdMetricNorm Q (x - xbar) ^ 2 := rfl

@[simp, grind =]
theorem weightedLyapunov_apply (Q : Matrix (Fin n) (Fin n) ℝ) (xbar x : EuclideanSpace ℝ (Fin n)) :
    weightedLyapunov Q xbar x = (1 / 2 : ℝ) * sdMetricNorm Q (x - xbar) ^ 2 := rfl

theorem weightedLyapunov_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (xbar x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedLyapunov Q xbar x := by rw [weightedLyapunov_apply]; positivity

theorem weightedLyapunov_one (xbar x : EuclideanSpace ℝ (Fin n)) :
    weightedLyapunov (1 : Matrix (Fin n) (Fin n) ℝ) xbar x = euclidLyapunov xbar x := by
  simp [weightedLyapunov_apply, euclidLyapunov_apply]

/-- Lower quadratic equivalence between `weightedLyapunov (M xbar)` and `euclidLyapunov`
under `IsUniformMetricBounded S M L` (`main.tex:607-613`). -/
theorem one_div_mul_euclidLyapunov_le_weightedLyapunov {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / L) * euclidLyapunov xbar x ≤ weightedLyapunov (M xbar) xbar x := by
  have hsq := pow_le_pow_left₀
    (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg L)) (norm_nonneg _))
    (hB.one_div_sqrt_mul_norm_le_sdMetricNorm hM hxbar (x - xbar)) 2
  rw [mul_pow, _root_.one_div_pow, Real.sq_sqrt hB.pos.le] at hsq
  rw [weightedLyapunov_apply, euclidLyapunov_apply]; linarith

/-- Upper quadratic equivalence between `weightedLyapunov (M xbar)` and `euclidLyapunov`
under `IsUniformMetricBounded S M L` (`main.tex:607-613`). -/
theorem weightedLyapunov_le_mul_euclidLyapunov {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) (x : EuclideanSpace ℝ (Fin n)) :
    weightedLyapunov (M xbar) xbar x ≤ L * euclidLyapunov xbar x := by
  have hsq := pow_le_pow_left₀ (sdMetricNorm_nonneg _ _)
    (hB.sdMetricNorm_le_sqrt_mul_norm hM hxbar (x - xbar)) 2
  rw [mul_pow, Real.sq_sqrt hB.pos.le] at hsq
  rw [weightedLyapunov_apply, euclidLyapunov_apply]; linarith

/-- Time derivative of `euclidLyapunov xbar (x t)` along an SD-SPNN trajectory:
$\frac{d}{dt} V(x(t)) = \lambda \langle x(t) - \bar{x}, T(x(t)) - x(t) \rangle$. -/
theorem hasDerivWithinAt_euclidLyapunov {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I) (xbar : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ euclidLyapunov xbar (x s))
      (lam * ⟪x t - xbar, sdspnnStep S α M F (x t) - x t⟫_ℝ) I t := by
  have hmul := (((hx.hasDerivWithinAt ht).sub_const xbar).norm_sq).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) * (2 * ⟪x t - xbar, sdspnnRHS S lam α M F (x t)⟫_ℝ) =
      lam * ⟪x t - xbar, sdspnnStep S α M F (x t) - x t⟫_ℝ := by
    rw [sdspnnRHS_apply, sdspnnField_apply, real_inner_smul_right]; ring
  rwa [heq] at hmul

/-- Nonpositivity of $\langle z - \bar{x}, T(z) - z \rangle$ on `U` under
`IsLocallyNonexpansiveOn S α M F xbar U`. -/
theorem inner_sdspnnStep_sub_nonpos_of_isLocallyNonexpansiveOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
    ⟪z - xbar, sdspnnStep S α M F z - z⟫_ℝ ≤ 0 := by
  have hsplit : sdspnnStep S α M F z - z =
      (sdspnnStep S α M F z - sdspnnStep S α M F xbar) - (z - xbar) := by rw [hU.2.2.2.1]; abel
  have hcs : ⟪z - xbar, sdspnnStep S α M F z - sdspnnStep S α M F xbar⟫_ℝ ≤ ‖z - xbar‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <| by
      simpa [sq] using mul_le_mul_of_nonneg_left
        (hU.2.2.2.2 z hz xbar hU.mem_nhds_self) (norm_nonneg _)
  rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]; linarith

/-- Along any trajectory segment `[t₀, t₁]` staying inside `U`, the Euclidean Lyapunov function
$t \mapsto V(x(t))$ is antitone (nonincreasing). -/
theorem antitoneOn_euclidLyapunov_of_isLocallyNonexpansiveOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) (hlam : 0 < lam)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I)
    {t₀ t₁ : ℝ} (hI : Set.Icc t₀ t₁ ⊆ I) (hxU : x '' Set.Icc t₀ t₁ ⊆ U) :
    AntitoneOn (fun t ↦ euclidLyapunov xbar (x t)) (Set.Icc t₀ t₁) := by
  have hd_at : ∀ t ∈ interior (Set.Icc t₀ t₁),
      HasDerivAt (fun s ↦ euclidLyapunov xbar (x s))
        (lam * ⟪x t - xbar, sdspnnStep S α M F (x t) - x t⟫_ℝ) t := fun t ht ↦
    ((hasDerivWithinAt_euclidLyapunov hx xbar (hI (interior_subset ht))).mono hI).hasDerivAt
      (mem_nhds_iff.mpr ⟨interior (Set.Icc t₀ t₁), interior_subset, isOpen_interior, ht⟩)
  refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun t ht ↦ ((hasDerivWithinAt_euclidLyapunov hx xbar (hI ht)).mono hI).continuousWithinAt)
    (fun t ht ↦ (hd_at t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
  rw [(hd_at t ht).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos hlam.le
    (inner_sdspnnStep_sub_nonpos_of_isLocallyNonexpansiveOn hU (hxU ⟨t, interior_subset ht, rfl⟩))

/-- Theorem 6 (`main.tex:547-559`): under Assumption 3
(`IsLocallyNonexpansiveOn S α M F xbar U`) and `0 < lam`, `xbar` is a Lyapunov stable
equilibrium of the SD-SPNN ODE on any finite interval `[0, T]`. -/
theorem lyapunov_stability_of_isLocallyNonexpansiveOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) (hlam : 0 < lam) :
    ∃ r₀ > 0, S ∩ Metric.closedBall xbar r₀ ⊆ U ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {T : ℝ}, 0 ≤ T →
        ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)},
          IsSDSPNNTrajectoryOn S lam α M F x (Set.Icc 0 T) →
          ‖x 0 - xbar‖ < min ε r₀ →
          ∀ t ∈ Set.Icc 0 T, x t ∈ U ∧ ‖x t - xbar‖ ≤ ‖x 0 - xbar‖ ∧ ‖x t - xbar‖ < ε := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU.2.2.1
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sub : S ∩ Metric.closedBall xbar r₀ ⊆ U := fun z ⟨hzS, hzB⟩ ↦
    hr₁_sub ⟨Metric.closedBall_subset_ball (by dsimp [r₀]; linarith) hzB, hzS⟩
  refine ⟨r₀, hr₀_pos, hr₀_sub, fun {ε} hε {T} hT {x} hx hx0 ↦ ?_⟩
  let r : ℝ := ‖x 0 - xbar‖
  have hr_lt_ε : r < ε := lt_of_lt_of_le hx0 (min_le_left _ _)
  have hr_lt_r₀ : r < r₀ := lt_of_lt_of_le hx0 (min_le_right _ _)
  have hstay : ∀ t ∈ Set.Icc 0 T, ‖x t - xbar‖ ≤ r := by
    by_contra! hnot
    obtain ⟨t_bad, ht_bad_mem, ht_bad_gt⟩ := hnot
    let E : Set ℝ := {t ∈ Set.Icc 0 T | r < ‖x t - xbar‖}
    have hE_ne : E.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_gt⟩
    have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_star : ℝ := sInf E
    have ht_star_nonneg : 0 ≤ t_star := le_csInf hE_ne fun t ht ↦ ht.1.1
    have ht_star_le_T : t_star ≤ T := (csInf_le hE_bdd ⟨ht_bad_mem, ht_bad_gt⟩).trans ht_bad_mem.2
    have ht_star_mem : t_star ∈ Set.Icc 0 T := ⟨ht_star_nonneg, ht_star_le_T⟩
    have hbefore : ∀ s ∈ Set.Ico 0 t_star, ‖x s - xbar‖ ≤ r := fun s hs ↦ by
      by_contra! hgt
      exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, hs.2.le.trans ht_star_le_T⟩, hgt⟩) hs.2
    let φ : ℝ → ℝ := fun t ↦ ‖x t - xbar‖
    have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := (hx.continuousOn.sub continuousOn_const).norm
    have hφ_ge : r ≤ φ t_star := by
      by_contra! hlt
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hφ_cont t_star ht_star_mem (Iio_mem_nhds hlt))
      obtain ⟨t', ht'E, ht'_lt⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right t_star hδ₁_pos)
      have ht'_ball : t' ∈ Metric.ball t_star δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd ht'E))]
        linarith
      exact not_lt_of_ge (hδ₁_sub ⟨ht'_ball, ht'E.1⟩).le ht'E.2
    have hφ_le : φ t_star ≤ r := by
      by_cases ht₀ : t_star = 0
      · simp [φ, ht₀, r]
      · have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_nonneg (Ne.symm ht₀)
        refine le_of_forall_pos_le_add fun η hη ↦ ?_
        obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          (hφ_cont t_star ht_star_mem (Ioi_mem_nhds (sub_lt_self _ hη)))
        let s : ℝ := max 0 (t_star - δ₁ / 2)
        have hs_lt : s < t_star := max_lt ht_star_pos (by linarith)
        have hs_ball : s ∈ Metric.ball t_star δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
          linarith [le_max_right (0 : ℝ) (t_star - δ₁ / 2)]
        have hs_le_r : φ s ≤ r := hbefore s ⟨le_max_left _ _, hs_lt⟩
        have hs_gt : φ t_star - η < φ s :=
          hδ₁_sub ⟨hs_ball, le_max_left _ _, hs_lt.le.trans ht_star_le_T⟩
        linarith
    have hφ_star_lt : φ t_star < r₀ := (le_antisymm hφ_le hφ_ge).symm ▸ hr_lt_r₀
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hφ_cont t_star ht_star_mem (Iio_mem_nhds hφ_star_lt))
    obtain ⟨t₁, ht₁E, ht₁_lt⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right t_star hδ₂_pos)
    have hI₁ : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁E.1.2
    have hxU₁ : x '' Set.Icc 0 t₁ ⊆ U := by
      rintro _ ⟨s, hs, rfl⟩
      refine hr₀_sub ⟨hx.mem (hI₁ hs), ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_cases hst : s < t_star
      · exact (hbefore s ⟨hs.1, hst⟩).trans hr_lt_r₀.le
      · push Not at hst
        have hs_ball : s ∈ Metric.ball t_star δ₂ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]; linarith [hs.2]
        exact (hδ₂_sub ⟨hs_ball, hI₁ hs⟩).le
    have hlyap_le : euclidLyapunov xbar (x t₁) ≤ euclidLyapunov xbar (x 0) :=
      antitoneOn_euclidLyapunov_of_isLocallyNonexpansiveOn hU hlam hx hI₁ hxU₁
        ⟨le_rfl, ht₁E.1.1⟩ ⟨ht₁E.1.1, le_rfl⟩ ht₁E.1.1
    rw [euclidLyapunov_le_iff] at hlyap_le
    exact not_lt_of_ge hlyap_le ht₁E.2
  intro t ht
  have htr : ‖x t - xbar‖ ≤ r := hstay t ht
  refine ⟨hr₀_sub ⟨hx.mem ht, ?_⟩, htr, lt_of_le_of_lt htr hr_lt_ε⟩
  rw [Metric.mem_closedBall, dist_eq_norm]; exact htr.trans hr_lt_r₀.le

/-- Global-time (`[0, ∞)`) corollary of Theorem 6 (`main.tex:547-559`). -/
theorem lyapunov_stability_Ici_of_isLocallyNonexpansiveOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsLocallyNonexpansiveOn S α M F xbar U) (hlam : 0 < lam) :
    ∃ r₀ > 0, S ∩ Metric.closedBall xbar r₀ ⊆ U ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)},
        IsSDSPNNTrajectoryOn S lam α M F x (Set.Ici 0) →
        ‖x 0 - xbar‖ < min ε r₀ →
        ∀ t ∈ Set.Ici 0, x t ∈ U ∧ ‖x t - xbar‖ ≤ ‖x 0 - xbar‖ ∧ ‖x t - xbar‖ < ε := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub, hfin⟩ := lyapunov_stability_of_isLocallyNonexpansiveOn hU hlam
  exact ⟨r₀, hr₀_pos, hr₀_sub, fun {ε} hε {x} hx hx0 t ht ↦
    hfin hε ht (hx.mono Set.Icc_subset_Ici_self) hx0 t ⟨ht, le_rfl⟩⟩

end LyapunovStability

/-! ### Global Lipschitz Continuity, Cocoercivity, Counterexample, and Sharp Repairs -/

section SufficientConditionsAndCounterexample

variable {n : ℕ}

/-- Global Lipschitz continuity on `S` with positive constant `K > 0`. -/
@[expose] def IsLipschitzOn {α : Type*} [SeminormedAddCommGroup α]
    (S : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → α) (K : ℝ) : Prop :=
  0 < K ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ K * ‖x - y‖

theorem isLipschitzOn_def {α : Type*} [SeminormedAddCommGroup α]
    (S : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → α) (K : ℝ) :
    IsLipschitzOn S g K = (0 < K ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ K * ‖x - y‖) := rfl

theorem isLipschitzOn_iff {α : Type*} [SeminormedAddCommGroup α]
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → α} {K : ℝ} :
    IsLipschitzOn S g K ↔ 0 < K ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ K * ‖x - y‖ := Iff.rfl

/-- Cocoercivity (inverse strong monotonicity) of `F` on `S` with modulus `β > 0`:
$\beta \|F(x) - F(y)\|^2 \le \langle F(x) - F(y), x - y \rangle$ for all $x, y \in S$. -/
@[expose] def IsCocoerciveOn (S : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) : Prop :=
  0 < β ∧ ∀ x ∈ S, ∀ y ∈ S, β * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ

theorem isCocoerciveOn_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    IsCocoerciveOn S F β =
      (0 < β ∧ ∀ x ∈ S, ∀ y ∈ S, β * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ) := rfl

theorem isCocoerciveOn_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β : ℝ} :
    IsCocoerciveOn S F β ↔
      0 < β ∧ ∀ x ∈ S, ∀ y ∈ S, β * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl

private noncomputable def ceSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}

private noncomputable def ceField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def ceMetric (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 : ℝ), -Real.sin (x 1); -Real.sin (x 1), (2 : ℝ)]

private lemma ceSet_nonempty : ceSet.Nonempty := ⟨0, by dsimp [ceSet]; exact le_rfl⟩

private lemma ceSet_isClosed : IsClosed ceSet :=
  isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)

private lemma ceSet_convex : Convex ℝ ceSet := by
  intro x hx y hy a b ha hb _; dsimp [ceSet] at hx hy ⊢; change 0 ≤ a * x 0 + b * y 0; nlinarith

private lemma ce_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma ce_inner_ceMetric (x u : EuclideanSpace ℝ (Fin 2)) :
    sdMetricInner (ceMetric x) u u =
      2 * u 0 ^ 2 - 2 * Real.sin (x 1) * u 0 * u 1 + 2 * u 1 ^ 2 := by
  rw [sdMetricInner_def, Matrix.inner_toEuclideanCLM]
  simp [ceMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

private lemma ce_norm_sq_le_inner_ceMetric (x u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 ≤ sdMetricInner (ceMetric x) u u := by
  rw [ce_norm_sq_eq, ce_inner_ceMetric]
  have hsin : |Real.sin (x.ofLp 1)| ≤ 1 := Real.abs_sin_le_one _
  have h2quad : |2 * (Real.sin (x.ofLp 1) * u.ofLp 0 * u.ofLp 1)| ≤
      u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc, abs_mul]
    have h2 : 2 * |u.ofLp 0 * u.ofLp 1| ≤ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u.ofLp 0| - |u.ofLp 1|), sq_abs (u.ofLp 0), sq_abs (u.ofLp 1)]
    nlinarith [abs_nonneg (u.ofLp 0 * u.ofLp 1)]
  have hpos := le_of_abs_le h2quad
  have h2mul : 2 * Real.sin (x.ofLp 1) * u.ofLp 0 * u.ofLp 1 =
      2 * (Real.sin (x.ofLp 1) * u.ofLp 0 * u.ofLp 1) := by ring
  rw [h2mul]; linarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]

private lemma ceMetric_posDef (x : EuclideanSpace ℝ (Fin 2)) : (ceMetric x).PosDef := by
  have hHerm : (ceMetric x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ceMetric]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hv (by simpa [u] using congrArg WithLp.ofLp h))
  have hlow := ce_norm_sq_le_inner_ceMetric x u
  have hdot : star v ⬝ᵥ (ceMetric x) *ᵥ v = sdMetricInner (ceMetric x) u u := by
    rw [sdMetricInner_def, Matrix.inner_toEuclideanCLM]; simp [u]
  linarith

private lemma ceMetric_uniformBounded : IsUniformMetricBounded ceSet ceMetric 4 := by
  refine ⟨by norm_num, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    have hsin : |Real.sin (x 1)| ≤ 1 := Real.abs_sin_le_one (x 1)
    have hsin_sq : Real.sin (x 1) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (Real.sin (x 1)), abs_nonneg (Real.sin (x 1))]
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric x) u‖ ^ 2 ≤
        (4 * ‖u‖) ^ 2 := by
      rw [ce_norm_sq_eq, mul_pow, ce_norm_sq_eq]
      suffices (2 * u 0 + -(Real.sin (x 1) * u 1)) ^ 2 +
          (-(Real.sin (x 1) * u 0) + 2 * u 1) ^ 2 ≤ 4 ^ 2 * (u 0 ^ 2 + u 1 ^ 2) by
        simpa [ceMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      have hcross : |u 0 * u 1| ≤ (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) := by
        rw [abs_mul]; nlinarith [sq_nonneg (|u 0| - |u 1|), sq_abs (u 0), sq_abs (u 1)]
      have hterm : |Real.sin (x 1) * u 0 * u 1| ≤ (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) := by
        rw [mul_assoc, abs_mul]; nlinarith [abs_nonneg (u 0 * u 1)]
      have hneg := neg_abs_le (Real.sin (x 1) * u 0 * u 1)
      have hpos := le_abs_self (Real.sin (x 1) * u 0 * u 1)
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric x) u),
      norm_nonneg u]
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    let v := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric x)⁻¹ u
    have hlow := ce_norm_sq_le_inner_ceMetric x v
    have hinner : sdMetricInner (ceMetric x) v v = ⟪v, u⟫_ℝ := by
      rw [sdMetricInner_def]; dsimp only [v]
      rw [toEuclideanCLM_apply_inv_of_posDef (ceMetric_posDef x)]
    have hcs : ‖v‖ ^ 2 ≤ ‖v‖ * ‖u‖ := by
      rw [hinner] at hlow; exact hlow.trans (real_inner_le_norm v u)
    have hv_le : ‖v‖ ≤ ‖u‖ := by nlinarith [norm_nonneg v, norm_nonneg u]
    change ‖v‖ ≤ 4 * ‖u‖; linarith [norm_nonneg u]

private lemma ceMetric_lipschitzOn : IsLipschitzOn ceSet ceMetric 2 := by
  refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
    fun u ↦ ?_
  have hsin_le : |Real.sin (x 1) - Real.sin (y 1)| ≤ ‖x - y‖ :=
    (Real.abs_sin_sub_sin_le (x 1) (y 1)).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2))
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric x - ceMetric y) u‖ ^ 2 ≤
      (2 * ‖x - y‖ * ‖u‖) ^ 2 := by
    rw [ce_norm_sq_eq]
    suffices ((-Real.sin (x 1) + Real.sin (y 1)) * u 1) ^ 2 +
        ((-Real.sin (x 1) + Real.sin (y 1)) * u 0) ^ 2 ≤ (2 * ‖x - y‖ * ‖u‖) ^ 2 by
      simpa [ceMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : ((-Real.sin (x 1) + Real.sin (y 1)) * u 1) ^ 2 +
        ((-Real.sin (x 1) + Real.sin (y 1)) * u 0) ^ 2 =
        |Real.sin (x 1) - Real.sin (y 1)| ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by rw [sq_abs]; ring
    have hsq1 : |Real.sin (x 1) - Real.sin (y 1)| ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (x 1) - Real.sin (y 1)), norm_nonneg (x - y)]
    rw [h1, ← ce_norm_sq_eq]
    calc |Real.sin (x 1) - Real.sin (y 1)| ^ 2 * ‖u‖ ^ 2
        ≤ (2 * ‖x - y‖) ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      _ = (2 * ‖x - y‖ * ‖u‖) ^ 2 := by ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric x - ceMetric y) u),
    mul_nonneg (norm_nonneg (x - y)) (norm_nonneg u)]

/-- Counterexample to Lemma 9 (`main.tex:757-831`): there exist a nonempty closed convex
half-plane `S ⊆ ℝ²`, a `1`-Lipschitz monotone map `F`, a state metric `M` with uniform bound
`L = 4` and Lipschitz constant `K_M = 2`, a VI solution `xbar = 0`, and a step size `α = 1/12 > 0`
satisfying `α (L K + K_M ‖F(xbar)‖) = 1/2 < 1`, such that in EVERY relative neighborhood
`U ∈ 𝓝[S] xbar`, `sdspnnStep S α M F` fails to be nonexpansive. -/
theorem counterexample_lem_T_nonexp_sufficient :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xbar : EuclideanSpace ℝ (Fin 2)) (α L K K_M : ℝ),
      S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ Continuous F ∧
      IsStateMetricOn Set.univ M ∧ IsUniformMetricBounded S M L ∧ LocallyLipschitzOn S M ∧
      IsLipschitzOn S F K ∧ IsLipschitzOn S M K_M ∧
      (∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪F x - F y, x - y⟫_ℝ) ∧
      xbar ∈ S ∧ GameTheory.IsVariationalInequalitySol S F xbar ∧
      sdspnnStep S α M F xbar = xbar ∧
      0 < α ∧ α * (L * K + K_M * ‖F xbar‖) < 1 ∧
      ∀ U ∈ 𝓝[S] xbar, ∃ x ∈ U, ∃ y ∈ U,
        ‖x - y‖ < ‖sdspnnStep S α M F x - sdspnnStep S α M F y‖ := by
  have hvi : GameTheory.IsVariationalInequalitySol ceSet ceField 0 := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨by simp [ceSet], fun w hw ↦ ?_⟩
    dsimp [ceSet] at hw; simp [ceField, EuclideanSpace.inner_single_left, hw]
  have hM_loc : LocallyLipschitzOn ceSet ceMetric := fun _ _ ↦
    ⟨2, ceSet, self_mem_nhdsWithin,
      lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ by
        simpa [dist_eq_norm] using ceMetric_lipschitzOn.2 u hu v hv⟩
  refine ⟨ceSet, ceMetric, ceField, 0, 1 / 12, 4, 1, 2,
    ceSet_nonempty, ceSet_isClosed, ceSet_convex, continuous_const,
    fun x _ ↦ ceMetric_posDef x, ceMetric_uniformBounded, hM_loc,
    ⟨zero_lt_one, fun x _ y _ ↦ by simp [ceField]⟩, ceMetric_lipschitzOn,
    fun x _ y _ ↦ by simp [ceField], by simp [ceSet], hvi,
    (sdspnnStep_eq_self_iff_isVariationalInequalitySol ceSet_nonempty ceSet_isClosed ceSet_convex
      (by norm_num) (by simp [ceSet]) (ceMetric_posDef 0)).mpr hvi,
    by norm_num, ?_, ?_⟩
  · have hnorm : ‖ceField 0‖ = 1 := by simp [ceField]
    rw [hnorm]; norm_num
  · intro U hU
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let s : ℝ := min (δ / 4) (1 / 48)
    have hs_pos : 0 < s := lt_min (by positivity) (by norm_num)
    have hs_le_δ : s ≤ δ / 4 := min_le_left _ _
    have hs_le_c : s ≤ 1 / 48 := min_le_right _ _
    let x : EuclideanSpace ℝ (Fin 2) := !₂[s, s]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[s, 0]
    have hxU : x ∈ U := hδ_sub ⟨by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖x‖ ^ 2 < δ ^ 2 := by rw [ce_norm_sq_eq]; simp [x]; nlinarith
      nlinarith [norm_nonneg x], by dsimp [ceSet, x]; simpa using hs_pos.le⟩
    have hyU : y ∈ U := hδ_sub ⟨by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖y‖ ^ 2 < δ ^ 2 := by rw [ce_norm_sq_eq]; simp [y]; nlinarith
      nlinarith [norm_nonneg y], by dsimp [ceSet, y]; simpa using hs_pos.le⟩
    have hxy_norm : ‖x - y‖ = s := by
      have hsq : ‖x - y‖ ^ 2 = s ^ 2 := by rw [ce_norm_sq_eq]; simp [x, y]
      nlinarith [norm_nonneg (x - y)]
    have hTy : sdspnnStep ceSet (1 / 12) ceMetric ceField y = 0 := by
      rw [sdspnnStep_apply, eq_comm,
        eq_sdMetricProj_iff ceSet_nonempty ceSet_isClosed ceSet_convex (ceMetric_posDef y).inv _
          (by simp [ceSet])]
      intro w hw; dsimp [ceSet] at hw
      have hdiff : (0 : EuclideanSpace ℝ (Fin 2)) - sdspnnForwardStep (1 / 12) ceMetric ceField y =
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric y) (!₂[(1 / 12 - s / 2), 0]) := by
        ext i; fin_cases i <;>
          simp [sdspnnForwardStep_apply, ceMetric, ceField, y, Matrix.mulVec, dotProduct]; ring
      rw [hdiff, sdMetricInner_symm_of_posDef (ceMetric_posDef y).inv, sdMetricInner_def,
        toEuclideanCLM_inv_apply_of_posDef (ceMetric_posDef y)]
      simp only [sub_zero, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
      nlinarith
    let a : ℝ := Real.sin s
    have ha_pos : 0 < a := Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [Real.two_le_pi])
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, s + (1 / 2) * s * a]
    have hTx : sdspnnStep ceSet (1 / 12) ceMetric ceField x = z := by
      rw [sdspnnStep_apply, eq_comm,
        eq_sdMetricProj_iff ceSet_nonempty ceSet_isClosed ceSet_convex (ceMetric_posDef x).inv _
          (by dsimp [ceSet, z]; simp)]
      intro w hw; dsimp [ceSet] at hw
      have hdiff : z - sdspnnForwardStep (1 / 12) ceMetric ceField x =
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ceMetric x) (!₂[(1 / 12 - s / 2), 0]) := by
        ext i; fin_cases i <;>
          simp [z, sdspnnForwardStep_apply, ceMetric, ceField, x, a, Matrix.mulVec,
            dotProduct] <;> ring
      rw [hdiff, sdMetricInner_symm_of_posDef (ceMetric_posDef x).inv, sdMetricInner_def,
        toEuclideanCLM_inv_apply_of_posDef (ceMetric_posDef x)]
      simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, z, sub_zero]
      nlinarith
    refine ⟨x, hxU, y, hyU, ?_⟩
    rw [hTx, hTy, sub_zero, hxy_norm]
    have hz_norm : ‖z‖ = s + (1 / 2) * s * a := by
      have hsq : ‖z‖ ^ 2 = (s + (1 / 2) * s * a) ^ 2 := by rw [ce_norm_sq_eq]; simp [z]
      have hz_pos : 0 ≤ s + (1 / 2) * s * a := by positivity
      nlinarith [norm_nonneg z]
    rw [hz_norm]; nlinarith

/-- Sharp repair 1 (constant metric, cocoercive `F`): when `M(x) ≡ Q` with `Q.PosDef`,
`IsUniformMetricBounded S (fun _ ↦ Q) L`, `IsCocoerciveOn S F (1 / K)` with `0 < K`, and
`0 < α ≤ 2 / (L * K)`, `sdspnnStep S α (fun _ ↦ Q) F` is globally nonexpansive on `S` in the
`Q⁻¹`-weighted norm `sdMetricNorm Q⁻¹`. -/
theorem sdMetricNorm_sdspnnStep_sub_le_const_metric
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {L : ℝ}
    (hB : IsUniformMetricBounded S (fun _ ↦ Q) L)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hK : 0 < K) (hF_coc : IsCocoerciveOn S F (1 / K))
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 2 / (L * K))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    sdMetricNorm Q⁻¹
      (sdspnnStep S α (fun _ ↦ Q) F x - sdspnnStep S α (fun _ ↦ Q) F y) ≤
      sdMetricNorm Q⁻¹ (x - y) := by
  have hproj := sdMetricNorm_sdMetricProj_sub_le hS_ne hS_closed hS_conv hQ.inv
    (sdspnnForwardStep α (fun _ ↦ Q) F x) (sdspnnForwardStep α (fun _ ↦ Q) F y)
  let d := α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q (F x - F y)
  have hG : sdspnnForwardStep α (fun _ ↦ Q) F x - sdspnnForwardStep α (fun _ ↦ Q) F y =
      (x - y) - d := by simp only [sdspnnForwardStep_apply, d, map_sub, smul_sub]; abel
  have hsq : sdMetricNorm Q⁻¹ ((x - y) - d) ^ 2 ≤ sdMetricNorm Q⁻¹ (x - y) ^ 2 := by
    rw [sdMetricNorm_sub_sq hQ.inv]
    have hd_inner : sdMetricInner Q⁻¹ (x - y) d = α * ⟪F x - F y, x - y⟫_ℝ := by
      dsimp only [d]; rw [sdMetricInner_smul_right, sdMetricInner_def,
        toEuclideanCLM_inv_apply_of_posDef hQ, real_inner_comm]
    have hd_norm : sdMetricNorm Q⁻¹ d ^ 2 = α ^ 2 * sdMetricNorm Q (F x - F y) ^ 2 := by
      dsimp only [d]; rw [sdMetricNorm_smul, sdMetricNorm_inv_apply_of_posDef hQ, mul_pow, sq_abs]
    have hQ_norm : sdMetricNorm Q (F x - F y) ^ 2 ≤ L * ‖F x - F y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (sdMetricNorm_nonneg Q _)
        (hB.sdMetricNorm_le_sqrt_mul_norm (isStateMetricOn_const_of_posDef S hQ) hx (F x - F y)) 2
      rwa [mul_pow, Real.sq_sqrt hB.pos.le] at h1
    have hcoc := hF_coc.2 x hx y hy
    have hstep_le : α * L * K ≤ 2 := by
      have hLK_pos : 0 < L * K := mul_pos hB.pos hK
      have hmul := mul_le_mul_of_nonneg_right hα_le hLK_pos.le
      rwa [div_mul_cancel₀ _ hLK_pos.ne', ← mul_assoc] at hmul
    have hcoeff : α ^ 2 * L ≤ 2 * α * (1 / K) := by
      have h1 : α ^ 2 * L * K ≤ 2 * α := by nlinarith [hα_pos.le]
      rw [mul_one_div, le_div_iff₀ hK]; linarith
    rw [hd_inner, hd_norm]; nlinarith [sq_nonneg ‖F x - F y‖]
  have hG_le : sdMetricNorm Q⁻¹ ((x - y) - d) ≤ sdMetricNorm Q⁻¹ (x - y) := by
    nlinarith [sdMetricNorm_nonneg Q⁻¹ ((x - y) - d), sdMetricNorm_nonneg Q⁻¹ (x - y)]
  refine hproj.trans ?_; rw [hG]; exact hG_le

/-- Concrete instantiation of Assumption 3 (`IsLocallyNonexpansiveOn`) in the Euclidean metric
`M(x) ≡ 1` when `F` is `(1 / K)`-cocoercive on `S` and `0 < α ≤ 1 / K` (since `L = 2` for `M ≡ 1`).
-/
theorem isLocallyNonexpansiveOn_const_one
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hK : 0 < K) (hF_coc : IsCocoerciveOn S F (1 / K))
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / K)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : GameTheory.IsVariationalInequalitySol S F xbar) :
    IsLocallyNonexpansiveOn S α (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) F xbar S := by
  have h1_pd : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef :=
    isStateMetricOn_const_one S xbar (GameTheory.IsVariationalInequalitySol.mem hxbar)
  have h1_inv : ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) = 1 := by
    have hm := mul_inv_eq_one_of_posDef h1_pd; rwa [Matrix.one_mul] at hm
  have hα_le' : α ≤ 2 / (2 * K) := by rw [show (2 : ℝ) / (2 * K) = 1 / K by ring]; exact hα_le
  refine ⟨hxbar.mem, Subset.rfl, self_mem_nhdsWithin,
    (sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα_pos
      hxbar.mem h1_pd).mpr hxbar, fun x hx y hy ↦ ?_⟩
  simpa [h1_inv] using sdMetricNorm_sdspnnStep_sub_le_const_metric hS_ne hS_closed hS_conv h1_pd
    (isUniformMetricBounded_const_one S) hK hF_coc hα_pos hα_le' hx hy

private lemma sdspnnStep_sub_le_aux
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M R : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M) (hα : 0 < α)
    {x y xbar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hxbar : xbar ∈ S)
    (hR_nn : 0 ≤ R) (hFy_le : ‖F y‖ ≤ R) :
    ‖sdspnnStep S α M F x - sdspnnStep S α M F y‖ ≤
      (L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K * ‖y - xbar‖ +
        L ^ 3 * (L + 1) * (‖y - xbar‖ + α * L * R) * K_M) * ‖x - y‖ := by
  let G := sdspnnForwardStep α M F
  have hsqrt_L : Real.sqrt (L / L⁻¹) = L := by
    rw [div_inv_eq_mul, ← sq, Real.sqrt_sq hB.pos.le]
  have htri : ‖sdspnnStep S α M F x - sdspnnStep S α M F y‖ ≤
      ‖sdMetricProj S (M x)⁻¹ (G x) - sdMetricProj S (M x)⁻¹ (G y)‖ +
        ‖sdMetricProj S (M x)⁻¹ (G y) - sdMetricProj S (M y)⁻¹ (G y)‖ := by
    simpa [sdspnnStep_apply, G, sub_add_sub_cancel] using norm_add_le
      (sdMetricProj S (M x)⁻¹ (G x) - sdMetricProj S (M x)⁻¹ (G y))
      (sdMetricProj S (M x)⁻¹ (G y) - sdMetricProj S (M y)⁻¹ (G y))
  have hterm1 : ‖sdMetricProj S (M x)⁻¹ (G x) - sdMetricProj S (M x)⁻¹ (G y)‖ ≤
      (L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K * ‖y - xbar‖) * ‖x - y‖ := by
    have hproj1 := norm_sdMetricProj_sub_le_of_isMetricOperator hS_ne hS_closed hS_conv
      (hM x hx).inv (hB.isMetricOperator_inv hM hx) (G x) (G y)
    rw [hsqrt_L] at hproj1
    have hmul1 := mul_le_mul_of_nonneg_left
      (norm_sdspnnForwardStep_sub_le hB hα hF.1 hF.2 hM_lip.1 hM_lip.2 hx hy hxbar) hB.pos.le
    nlinarith
  have hGy_xbar : ‖G y - xbar‖ ≤ ‖y - xbar‖ + α * L * R := by
    have hdiff : G y - xbar =
        (y - xbar) - α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M y) (F y) := by
      simp only [G, sdspnnForwardStep_apply]; abel
    have hMyFy : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M y) (F y)‖ ≤ L * R :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact mul_le_mul (hB.norm_le y hy) hFy_le (norm_nonneg _) hB.pos.le
    rw [hdiff]
    calc ‖(y - xbar) - α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M y) (F y)‖
        ≤ ‖y - xbar‖ + α * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M y) (F y)‖ := by
          simpa [norm_smul, Real.norm_of_nonneg hα.le] using norm_sub_le (y - xbar)
            (α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M y) (F y))
      _ ≤ ‖y - xbar‖ + α * L * R := by nlinarith [hα.le]
  have hproj_Gy : ‖sdMetricProj S (M y)⁻¹ (G y) - G y‖ ≤
      (L + 1) * (‖y - xbar‖ + α * L * R) := by
    have h1 : ‖sdMetricProj S (M y)⁻¹ (G y) - xbar‖ ≤ L * ‖G y - xbar‖ := by
      have h := norm_sdMetricProj_sub_le_of_isMetricOperator hS_ne hS_closed hS_conv
        (hM y hy).inv (hB.isMetricOperator_inv hM hy) (G y) xbar
      rwa [sdMetricProj_eq_self_of_mem hS_ne hS_closed hS_conv (hM y hy).inv hxbar, hsqrt_L] at h
    have h2 : ‖sdMetricProj S (M y)⁻¹ (G y) - G y‖ ≤
        ‖sdMetricProj S (M y)⁻¹ (G y) - xbar‖ + ‖xbar - G y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (sdMetricProj S (M y)⁻¹ (G y) - xbar) (xbar - G y)
    rw [norm_sub_rev xbar (G y)] at h2; nlinarith [hB.pos.le]
  have hterm2 : ‖sdMetricProj S (M x)⁻¹ (G y) - sdMetricProj S (M y)⁻¹ (G y)‖ ≤
      L ^ 3 * (L + 1) * (‖y - xbar‖ + α * L * R) * K_M * ‖x - y‖ := by
    have hproj2 := norm_sdMetricProj_sub_sdMetricProj_metric_le hS_ne hS_closed hS_conv
      (hM x hx).inv (hM y hy).inv (hB.isMetricOperator_inv hM hx) (G y)
    rw [div_inv_eq_mul] at hproj2
    have hinv_lip : ‖(M x)⁻¹ - (M y)⁻¹‖ ≤ L ^ 2 * K_M * ‖x - y‖ := by
      have h1 := (hB.norm_inv_sub_inv_le hM hx hy).trans
        (mul_le_mul_of_nonneg_left (hM_lip.2 x hx y hy) (sq_nonneg L))
      linarith
    have hnonneg_mid : 0 ≤ (L + 1) * (‖y - xbar‖ + α * L * R) * L := by
      have := hB.pos; have := norm_nonneg (y - xbar); positivity
    calc ‖sdMetricProj S (M x)⁻¹ (G y) - sdMetricProj S (M y)⁻¹ (G y)‖
        ≤ ‖sdMetricProj S (M y)⁻¹ (G y) - G y‖ * L * ‖(M x)⁻¹ - (M y)⁻¹‖ := hproj2
      _ ≤ ((L + 1) * (‖y - xbar‖ + α * L * R) * L) * (L ^ 2 * K_M * ‖x - y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hproj_Gy hB.pos.le) hinv_lip (norm_nonneg _)
            hnonneg_mid
      _ = L ^ 3 * (L + 1) * (‖y - xbar‖ + α * L * R) * K_M * ‖x - y‖ := by ring
  linarith

private lemma exists_lipschitzOnWith_sdspnnStep_ball
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M δ R : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M) (hα : 0 < α)
    (hδ_pos : 0 < δ) (hR_nn : 0 ≤ R)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S)
    (hF_ball : ∀ y ∈ S ∩ Metric.closedBall xbar δ, ‖F y‖ ≤ R) :
    ∃ U ∈ 𝓝[S] xbar, U ⊆ S ∧
      ∃ (C_nn : ℝ≥0),
        (C_nn : ℝ) = L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K * δ +
          L ^ 3 * (L + 1) * (δ + α * L * R) * K_M ∧
        LipschitzOnWith C_nn (sdspnnStep S α M F) U := by
  let C : ℝ := L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K * δ +
    L ^ 3 * (L + 1) * (δ + α * L * R) * K_M
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; have := hB.pos; have := hF.1; have := hM_lip.1
    have := norm_nonneg (F xbar); positivity
  let C_nn : ℝ≥0 := ⟨C, hC_nn⟩
  refine ⟨S ∩ Metric.closedBall xbar δ,
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds xbar hδ_pos)),
    inter_subset_left, C_nn, rfl, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x ⟨hxS, _⟩ y ⟨hyS, hy_ball⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hy_norm : ‖y - xbar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
  have haux := sdspnnStep_sub_le_aux hS_ne hS_closed hS_conv hM hB hF hM_lip hα hxS hyS hxbar
    hR_nn (hF_ball y ⟨hyS, hy_ball⟩)
  have ht1 : L * α * K_M * K * ‖y - xbar‖ ≤ L * α * K_M * K * δ :=
    mul_le_mul_of_nonneg_left hy_norm
      (by have := hB.pos; have := hF.1; have := hM_lip.1; positivity)
  have ht2 : L ^ 3 * (L + 1) * (‖y - xbar‖ + α * L * R) * K_M ≤
      L ^ 3 * (L + 1) * (δ + α * L * R) * K_M :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by have := hB.pos; positivity)) hM_lip.1.le
  have hC_val : (C_nn : ℝ) = C := rfl
  have hcoeff : L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K * ‖y - xbar‖ +
      L ^ 3 * (L + 1) * (‖y - xbar‖ + α * L * R) * K_M ≤ (C_nn : ℝ) := by
    rw [hC_val]; dsimp only [C]; linarith
  exact haux.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Sharp repair 2 (general state-dependent metrics): under uniform metric boundedness and
global Lipschitz continuity of `F` and `M` on `S`, `sdspnnStep S α M F` is Lipschitz on a
relative neighborhood `U ∈ 𝓝[S] xbar` around any `xbar ∈ S` (and hence `LocallyLipschitzOn S`). -/
theorem exists_lipschitzOnWith_sdspnnStep_nhds
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M) (hα : 0 < α)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) :
    ∃ U ∈ 𝓝[S] xbar, U ⊆ S ∧
      LipschitzOnWith
        ⟨L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K +
          L ^ 3 * (L + 1) * (1 + α * L * (‖F xbar‖ + K)) * K_M,
          by have := hB.pos; have := hF.1; have := hM_lip.1; have := norm_nonneg (F xbar)
             positivity⟩
        (sdspnnStep S α M F) U := by
  have hR_nn : 0 ≤ ‖F xbar‖ + K := by have := norm_nonneg (F xbar); have := hF.1; positivity
  obtain ⟨U, hU_nhds, hU_sub, C_nn, hC_eq, hU_lip⟩ :=
    exists_lipschitzOnWith_sdspnnStep_ball hS_ne hS_closed hS_conv hM hB hF hM_lip hα
      zero_lt_one hR_nn hxbar fun y ⟨hyS, hy_ball⟩ ↦ by
        have hy_norm : ‖y - xbar‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
        have h1 := hF.2 y hyS xbar hxbar
        have h2 : ‖F y‖ ≤ ‖F y - F xbar‖ + ‖F xbar‖ := by
          simpa [sub_add_cancel] using norm_add_le (F y - F xbar) (F xbar)
        nlinarith [hF.1.le]
  have hC_match : C_nn =
      ⟨L * (1 + α * L * K + α * K_M * ‖F xbar‖) + L * α * K_M * K +
        L ^ 3 * (L + 1) * (1 + α * L * (‖F xbar‖ + K)) * K_M,
        by have := hB.pos; have := hF.1; have := hM_lip.1; have := norm_nonneg (F xbar)
           positivity⟩ := by
    ext; rw [hC_eq, mul_one]; rfl
  exact ⟨U, hU_nhds, hU_sub, hC_match ▸ hU_lip⟩

/-- Local Lipschitz continuity of `sdspnnStep S α M F` on `S` under uniform metric boundedness and
Lipschitz continuity of `F` and `M`. -/
theorem locallyLipschitzOn_sdspnnStep_of_isLipschitzOn
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M) (hα : 0 < α) :
    LocallyLipschitzOn S (sdspnnStep S α M F) := fun xbar hxbar ↦ by
  obtain ⟨U, hU_nhds, _, hU_lip⟩ :=
    exists_lipschitzOnWith_sdspnnStep_nhds hS_ne hS_closed hS_conv hM hB hF hM_lip hα hxbar
  exact ⟨_, U, hU_nhds, hU_lip⟩

/-- Sharp local Lipschitz bound `L * (1 + α * L * K) + 1` on a neighborhood `U ∈ 𝓝[S] xbar`
at an unconstrained zero `F xbar = 0` (`xbar ∈ S`), where the metric-variation term
`Δ_M = O(‖y - xbar‖) ‖x - y‖` vanishes to higher order. -/
theorem exists_lipschitzOnWith_sdspnnStep_nhds_of_map_eq_zero
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M : ℝ} (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hF : IsLipschitzOn S F K) (hM_lip : IsLipschitzOn S M K_M) (hα : 0 < α)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) (hFxbar : F xbar = 0) :
    ∃ U ∈ 𝓝[S] xbar, U ⊆ S ∧
      LipschitzOnWith
        ⟨L * (1 + α * L * K) + 1, by have := hB.pos; have := hF.1; positivity⟩
        (sdspnnStep S α M F) U := by
  let A : ℝ := L * α * K_M * K + L ^ 3 * (L + 1) * (1 + α * L * K) * K_M
  have hA_pos : 0 < A := by
    dsimp only [A]; have := hB.pos; have := hF.1; have := hM_lip.1; positivity
  let δ : ℝ := 1 / A
  have hδ_pos : 0 < δ := one_div_pos.mpr hA_pos
  obtain ⟨U, hU_nhds, hU_sub, C_nn, hC_eq, hU_lip⟩ :=
    exists_lipschitzOnWith_sdspnnStep_ball hS_ne hS_closed hS_conv hM hB hF hM_lip hα
      hδ_pos (mul_nonneg hF.1.le hδ_pos.le) hxbar fun y ⟨hyS, hy_ball⟩ ↦ by
        have hy_norm : ‖y - xbar‖ ≤ δ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
        have h1 : ‖F y‖ ≤ K * ‖y - xbar‖ := by simpa [hFxbar] using hF.2 y hyS xbar hxbar
        exact h1.trans (mul_le_mul_of_nonneg_left hy_norm hF.1.le)
  have hC_le : C_nn ≤ ⟨L * (1 + α * L * K) + 1, by have := hB.pos; have := hF.1; positivity⟩ := by
    change (C_nn : ℝ) ≤ L * (1 + α * L * K) + 1
    rw [hC_eq, hFxbar, norm_zero, mul_zero, add_zero]
    have hA_eq : L * α * K_M * K * δ + L ^ 3 * (L + 1) * (δ + α * L * (K * δ)) * K_M = A * δ := by
      dsimp only [A]; ring
    have hA_δ : A * δ = 1 := by dsimp only [δ]; exact mul_one_div_cancel hA_pos.ne'
    linarith
  exact ⟨U, hU_nhds, hU_sub, hU_lip.weaken hC_le⟩

end SufficientConditionsAndCounterexample

end Papers.arxiv_2607_14519
