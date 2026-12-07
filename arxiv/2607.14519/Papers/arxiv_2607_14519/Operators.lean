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

public import Papers.arxiv_2607_14519.MetricProjection

/-!
# Standing Metric Assumptions, SD-SPNN Operators, Equilibria, and Step Dissipation

This module formalizes the standing state-metric assumptions, state-dependent scaled projection
neural network (SD-SPNN) operators and trajectories, equilibrium-solution correspondence,
forward-step regularity, quadratic Lyapunov step dissipation inequalities, and constant-metric
specializations on `EuclideanSpace ℝ (Fin n)` for Mohammed Alshahrani,
*State-Dependent Metric Projection Neural Network for Variational Inequalities*
(`arXiv:2607.14519v1`).

## Main declarations

- **Standing metric assumptions & norm distortion**:
  `IsStateMetricOn`, `isStateMetricOn_def`, `isStateMetricOn_iff`,
  `IsStateMetricOn.posDef`, `IsStateMetricOn.inv`, `IsUniformMetricBounded`,
  `isUniformMetricBounded_iff`, `IsUniformMetricBounded.pos`,
  `IsUniformMetricBounded.inv`, `IsUniformMetricBounded.isMetricOperator`,
  `IsUniformMetricBounded.isMetricOperator_inv`,
  `IsUniformMetricBounded.one_div_sqrt_mul_norm_le_sdMetricNorm`,
  `IsUniformMetricBounded.sdMetricNorm_le_sqrt_mul_norm`,
  `IsUniformMetricBounded.one_div_sqrt_mul_norm_le_sdMetricNorm_inv`,
  `IsUniformMetricBounded.sdMetricNorm_inv_le_sqrt_mul_norm`,
  `IsUniformMetricBounded.norm_inv_sub_inv_le`,
  `locallyLipschitzOn_inv_of_isUniformMetricBounded`,
  `IsUniformMetricBounded.sdMetricNorm_inv_base_sq_le`,
  `IsUniformMetricBounded.sdMetricNorm_inv_sq_le`.
- **SD-SPNN operators, trajectories, equilibria, forward Lipschitzness & step dissipation**:
  `sdspnnForwardStep`, `sdspnnStep`, `sdspnnField`, `sdspnnRHS`, `sdspnnResidual`,
  `IsSDSPNNTrajectoryOn`, `sdspnnStep_eq_self_iff_isVariationalInequalitySol`,
  `sdspnnField_eq_zero_iff_isVariationalInequalitySol`,
  `sdspnnRHS_eq_zero_iff_isVariationalInequalitySol`,
  `sdspnnResidual_eq_zero_iff_isVariationalInequalitySol`,
  `locallyLipschitzOn_sdspnnForwardStep`, `norm_sdspnnForwardStep_sub_le`,
  `isLittleO_sdspnnForwardStep_excess`,
  `sdMetricInner_sdspnnStep_add_alpha_ge_zero`,
  `sdMetricNorm_sdspnnStep_sub_sol_sq_le`.
- **Constant-metric concrete instances**:
  `isStateMetricOn_const_of_posDef`, `isStateMetricOn_const_one`,
  `isUniformMetricBounded_const_of_posDef`, `isUniformMetricBounded_const_one`,
  `sdspnnStep_const_one`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.14519v1`):

- Section 2, Eq. (1) (`main.tex:228-260`): `IsStateMetricOn`.
- Section 2, Assumptions 1–2 (`main.tex:314-336`): `IsUniformMetricBounded`,
  `locallyLipschitzOn_inv_of_isUniformMetricBounded`.
- Section 2, Eq. (4) and Section 4.1, Eq. (8) (`main.tex:343-352, 515-520`):
  `sdspnnForwardStep`, `sdspnnStep`, `sdspnnField`, `sdspnnRHS`, `IsSDSPNNTrajectoryOn`.
- Section 3, Eq. (6) (`main.tex:373-495`):
  `sdspnnResidual`, `sdspnnStep_eq_self_iff_isVariationalInequalitySol`,
  `sdspnnField_eq_zero_iff_isVariationalInequalitySol`,
  `sdspnnRHS_eq_zero_iff_isVariationalInequalitySol`,
  `sdspnnResidual_eq_zero_iff_isVariationalInequalitySol`.
- Section 4.3, Lemma 7 (`main.tex:640-688`): `locallyLipschitzOn_sdspnnForwardStep`,
  `norm_sdspnnForwardStep_sub_le`, `isLittleO_sdspnnForwardStep_excess`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Asymptotics Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2607_14519

/-! ### Standing Assumptions, SD-SPNN Operators, Equilibria, and Dissipation -/

section AssumptionsAndOperators

variable {n : ℕ}

/-- A state-dependent matrix field `M` is a state metric on `S` if `M x` is symmetric positive
definite at every `x ∈ S`. -/
@[expose] def IsStateMetricOn (S : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x ∈ S, (M x).PosDef

theorem isStateMetricOn_def (S : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    IsStateMetricOn S M = (∀ x ∈ S, (M x).PosDef) :=
  rfl

theorem isStateMetricOn_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} :
    IsStateMetricOn S M ↔ ∀ x ∈ S, (M x).PosDef :=
  Iff.rfl

theorem IsStateMetricOn.posDef {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStateMetricOn S M) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    (M x).PosDef :=
  hM x hx

theorem IsStateMetricOn.inv {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStateMetricOn S M) :
    IsStateMetricOn S (fun x ↦ (M x)⁻¹) :=
  fun x hx ↦ (hM x hx).inv

/-- Standing uniform metric boundedness assumption: `1 < L`, `‖M x‖ ≤ L`, and `‖(M x)⁻¹‖ ≤ L`
for all `x ∈ S`. -/
structure IsUniformMetricBounded (S : Set (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (L : ℝ) : Prop where
  one_lt : 1 < L
  norm_le : ∀ x ∈ S, ‖M x‖ ≤ L
  norm_inv_le : ∀ x ∈ S, ‖(M x)⁻¹‖ ≤ L

theorem isUniformMetricBounded_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ} :
    IsUniformMetricBounded S M L ↔
      1 < L ∧ (∀ x ∈ S, ‖M x‖ ≤ L) ∧ (∀ x ∈ S, ‖(M x)⁻¹‖ ≤ L) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem IsUniformMetricBounded.pos {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hB : IsUniformMetricBounded S M L) : 0 < L :=
  lt_trans zero_lt_one hB.one_lt

theorem IsUniformMetricBounded.inv {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L) :
    IsUniformMetricBounded S (fun x ↦ (M x)⁻¹) L := by
  refine ⟨hB.one_lt, hB.norm_inv_le, fun x hx ↦ ?_⟩
  let _ := (hM x hx).isUnit.invertible
  rw [Matrix.inv_inv_of_invertible (M x)]
  exact hB.norm_le x hx

theorem IsUniformMetricBounded.isMetricOperator {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x)) L⁻¹ L :=
  isMetricOperator_of_posDef_of_norm_le (hM x hx) hB.one_lt (hB.norm_le x hx)
    (hB.norm_inv_le x hx)

theorem IsUniformMetricBounded.isMetricOperator_inv {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    MonotoneOperator.IsMetricOperator
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x)⁻¹) L⁻¹ L :=
  isMetricOperator_inv_of_posDef_of_norm_le (hM x hx) hB.one_lt (hB.norm_le x hx)
    (hB.norm_inv_le x hx)

theorem IsUniformMetricBounded.one_div_sqrt_mul_norm_le_sdMetricNorm
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (z : EuclideanSpace ℝ (Fin n)) :
    (1 / Real.sqrt L) * ‖z‖ ≤ sdMetricNorm (M x) z := by
  have h1 := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm (hB.isMetricOperator hM hx) z
  rwa [← sdMetricNorm_eq_metricNorm, Real.sqrt_inv, ← one_div] at h1

theorem IsUniformMetricBounded.sdMetricNorm_le_sqrt_mul_norm
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (z : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm (M x) z ≤ Real.sqrt L * ‖z‖ := by
  have h1 := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm (hB.isMetricOperator hM hx) z
  rwa [← sdMetricNorm_eq_metricNorm] at h1

theorem IsUniformMetricBounded.one_div_sqrt_mul_norm_le_sdMetricNorm_inv
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (z : EuclideanSpace ℝ (Fin n)) :
    (1 / Real.sqrt L) * ‖z‖ ≤ sdMetricNorm (M x)⁻¹ z :=
  (hB.inv hM).one_div_sqrt_mul_norm_le_sdMetricNorm hM.inv hx z

theorem IsUniformMetricBounded.sdMetricNorm_inv_le_sqrt_mul_norm
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (z : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm (M x)⁻¹ z ≤ Real.sqrt L * ‖z‖ :=
  (hB.inv hM).sdMetricNorm_le_sqrt_mul_norm hM.inv hx z

theorem IsUniformMetricBounded.norm_inv_sub_inv_le
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    ‖(M x)⁻¹ - (M y)⁻¹‖ ≤ L ^ 2 * ‖M x - M y‖ := by
  have h1 := norm_inv_sub_inv_le_of_posDef (hM x hx) (hM y hy)
  have hL_nn : 0 ≤ L := hB.pos.le
  calc ‖(M x)⁻¹ - (M y)⁻¹‖
      ≤ ‖(M x)⁻¹‖ * ‖M x - M y‖ * ‖(M y)⁻¹‖ := h1
    _ ≤ L * ‖M x - M y‖ * L :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hB.norm_inv_le x hx) (norm_nonneg _))
          (hB.norm_inv_le y hy) (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))
    _ = L ^ 2 * ‖M x - M y‖ := by ring

/-- Under `IsStateMetricOn S M` and `IsUniformMetricBounded S M L`, local Lipschitz continuity of
`M` on `S` implies local Lipschitz continuity of `x ↦ (M x)⁻¹` on `S`. -/
theorem locallyLipschitzOn_inv_of_isUniformMetricBounded
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    (hM_lip : LocallyLipschitzOn S M) :
    LocallyLipschitzOn S (fun x ↦ (M x)⁻¹) := by
  intro x hx
  obtain ⟨K, t, ht, hKt⟩ := hM_lip hx
  let K' : ℝ≥0 := Real.toNNReal (L ^ 2) * K
  refine ⟨K', S ∩ t, Filter.inter_mem self_mem_nhdsWithin ht, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u ⟨huS, hut⟩ v ⟨hvS, hvt⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hbd := hB.norm_inv_sub_inv_le hM huS hvS
  have hKt_le : ‖M u - M v‖ ≤ (K : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hKt u hut v hvt
  have hK'_coe : (K' : ℝ) = L ^ 2 * (K : ℝ) := by
    dsimp only [K']
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg L)]
  calc ‖(M u)⁻¹ - (M v)⁻¹‖
      ≤ L ^ 2 * ‖M u - M v‖ := hbd
    _ ≤ L ^ 2 * ((K : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left hKt_le (sq_nonneg L)
    _ = (K' : ℝ) * ‖u - v‖ := by rw [hK'_coe]; ring

private lemma sdMetricNorm_inv_sq_distortion_aux
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ S) (hb : b ∈ S)
    {K_M : ℝ} (hKM_nn : 0 ≤ K_M) {d : ℝ} (hd_nn : 0 ≤ d)
    (hM_lip : ‖M a - M b‖ ≤ K_M * d) (v : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm (M a)⁻¹ v ^ 2 ≤ (1 + L ^ 3 * K_M * d) * sdMetricNorm (M b)⁻¹ v ^ 2 := by
  have h1 : sdMetricNorm (M a)⁻¹ v ^ 2 - sdMetricNorm (M b)⁻¹ v ^ 2 =
      sdMetricInner ((M a)⁻¹ - (M b)⁻¹) v v := by
    rw [sdMetricNorm_sq (hM a ha).inv, sdMetricNorm_sq (hM b hb).inv, sdMetricInner_matrix_sub]
  have h2 : sdMetricInner ((M a)⁻¹ - (M b)⁻¹) v v ≤ ‖(M a)⁻¹ - (M b)⁻¹‖ * ‖v‖ ^ 2 := by
    let Dclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((M a)⁻¹ - (M b)⁻¹)
    calc sdMetricInner ((M a)⁻¹ - (M b)⁻¹) v v = ⟪v, Dclm v⟫_ℝ := rfl
      _ ≤ ‖v‖ * ‖Dclm v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Dclm‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Dclm.le_opNorm v) (norm_nonneg v)
      _ = ‖(M a)⁻¹ - (M b)⁻¹‖ * ‖v‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
  have h3 : ‖(M a)⁻¹ - (M b)⁻¹‖ ≤ L ^ 2 * (K_M * d) :=
    (hB.norm_inv_sub_inv_le hM ha hb).trans (mul_le_mul_of_nonneg_left hM_lip (sq_nonneg L))
  have h4 : ‖v‖ ^ 2 ≤ L * sdMetricNorm (M b)⁻¹ v ^ 2 := by
    have hlow := hB.one_div_sqrt_mul_norm_le_sdMetricNorm_inv hM hb v
    have hsq := pow_le_pow_left₀ (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg L))
      (norm_nonneg v)) hlow 2
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hB.pos.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hB.pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hB.pos.ne', one_mul] at hmul
  have hdiff : sdMetricNorm (M a)⁻¹ v ^ 2 - sdMetricNorm (M b)⁻¹ v ^ 2 ≤
      (L ^ 3 * K_M * d) * sdMetricNorm (M b)⁻¹ v ^ 2 := by
    calc sdMetricNorm (M a)⁻¹ v ^ 2 - sdMetricNorm (M b)⁻¹ v ^ 2
        = sdMetricInner ((M a)⁻¹ - (M b)⁻¹) v v := h1
      _ ≤ ‖(M a)⁻¹ - (M b)⁻¹‖ * ‖v‖ ^ 2 := h2
      _ ≤ (L ^ 2 * (K_M * d)) * (L * sdMetricNorm (M b)⁻¹ v ^ 2) :=
          mul_le_mul h3 h4 (sq_nonneg _) (mul_nonneg (sq_nonneg L) (mul_nonneg hKM_nn hd_nn))
      _ = (L ^ 3 * K_M * d) * sdMetricNorm (M b)⁻¹ v ^ 2 := by ring
  linarith

/-- Metric-norm distortion bound at a base point `xbar`:
$\|v\|_{M(\bar x)^{-1}}^2 \le (1 + L^3 K_M \|x - \bar x\|) \|v\|_{M(x)^{-1}}^2$. -/
theorem IsUniformMetricBounded.sdMetricNorm_inv_base_sq_le
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x xbar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hxbar : xbar ∈ S)
    {K_M : ℝ} (hKM_nn : 0 ≤ K_M) (hM_lip : ‖M x - M xbar‖ ≤ K_M * ‖x - xbar‖)
    (v : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm (M xbar)⁻¹ v ^ 2 ≤
      (1 + L ^ 3 * K_M * ‖x - xbar‖) * sdMetricNorm (M x)⁻¹ v ^ 2 :=
  sdMetricNorm_inv_sq_distortion_aux hM hB hxbar hx hKM_nn (norm_nonneg _)
    (by rwa [norm_sub_rev]) v

/-- Symmetric metric-norm distortion bound at `x`:
$\|v\|_{M(x)^{-1}}^2 \le (1 + L^3 K_M \|x - \bar x\|) \|v\|_{M(\bar x)^{-1}}^2$. -/
theorem IsUniformMetricBounded.sdMetricNorm_inv_sq_le
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hM : IsStateMetricOn S M) (hB : IsUniformMetricBounded S M L)
    {x xbar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hxbar : xbar ∈ S)
    {K_M : ℝ} (hKM_nn : 0 ≤ K_M) (hM_lip : ‖M x - M xbar‖ ≤ K_M * ‖x - xbar‖)
    (v : EuclideanSpace ℝ (Fin n)) :
    sdMetricNorm (M x)⁻¹ v ^ 2 ≤
      (1 + L ^ 3 * K_M * ‖x - xbar‖) * sdMetricNorm (M xbar)⁻¹ v ^ 2 :=
  sdMetricNorm_inv_sq_distortion_aux hM hB hx hxbar hKM_nn (norm_nonneg _) hM_lip v

/-- Forward preconditioned step $G(x) := x - \alpha M(x) F(x)$. -/
@[expose] noncomputable def sdspnnForwardStep (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x)

theorem sdspnnForwardStep_def (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnForwardStep α M F x =
      x - α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x) :=
  rfl

@[simp, grind =]
theorem sdspnnForwardStep_apply (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnForwardStep α M F x =
      x - α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x) :=
  rfl

/-- State-dependent scaled projected map $T(x) := P_{S, M(x)^{-1}}(x - \alpha M(x) F(x))$. -/
@[expose] noncomputable def sdspnnStep (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sdMetricProj S (M x)⁻¹ (sdspnnForwardStep α M F x)

theorem sdspnnStep_def (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnStep S α M F x = sdMetricProj S (M x)⁻¹ (sdspnnForwardStep α M F x) :=
  rfl

@[simp, grind =]
theorem sdspnnStep_apply (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnStep S α M F x = sdMetricProj S (M x)⁻¹ (sdspnnForwardStep α M F x) :=
  rfl

theorem sdspnnStep_mem {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStateMetricOn S M) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    sdspnnStep S α M F x ∈ S :=
  sdMetricProj_mem hS_ne hS_closed hS_conv (hM x hx).inv (sdspnnForwardStep α M F x)

/-- State-dependent projection vector field $\Phi(x) := T(x) - x$. -/
@[expose] noncomputable def sdspnnField (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sdspnnStep S α M F x - x

theorem sdspnnField_def (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnField S α M F x = sdspnnStep S α M F x - x :=
  rfl

@[simp, grind =]
theorem sdspnnField_apply (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnField S α M F x = sdspnnStep S α M F x - x :=
  rfl

/-- Right-hand side of the SD-SPNN ODE $\lambda \Phi(x) = \lambda (T(x) - x)$. -/
@[expose] noncomputable def sdspnnRHS (S : Set (EuclideanSpace ℝ (Fin n))) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lam • sdspnnField S α M F x

theorem sdspnnRHS_def (S : Set (EuclideanSpace ℝ (Fin n))) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnRHS S lam α M F x = lam • sdspnnField S α M F x :=
  rfl

@[simp, grind =]
theorem sdspnnRHS_apply (S : Set (EuclideanSpace ℝ (Fin n))) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnRHS S lam α M F x = lam • sdspnnField S α M F x :=
  rfl

/-- State-dependent projection residual $r(x) := \alpha^{-1}(x - T(x))$. -/
@[expose] noncomputable def sdspnnResidual (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  α⁻¹ • (x - sdspnnStep S α M F x)

theorem sdspnnResidual_def (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnResidual S α M F x = α⁻¹ • (x - sdspnnStep S α M F x) :=
  rfl

@[simp, grind =]
theorem sdspnnResidual_apply (S : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnResidual S α M F x = α⁻¹ • (x - sdspnnStep S α M F x) :=
  rfl

/-- A curve `x : ℝ → EuclideanSpace ℝ (Fin n)` is a trajectory of the SD-SPNN ODE on `I : Set ℝ`
if `x t ∈ S` and `HasDerivWithinAt x (sdspnnRHS S lam α M F (x t)) I t` for all `t ∈ I`. -/
@[expose] def IsSDSPNNTrajectoryOn (S : Set (EuclideanSpace ℝ (Fin n))) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, x t ∈ S ∧ HasDerivWithinAt x (sdspnnRHS S lam α M F (x t)) I t

theorem isSDSPNNTrajectoryOn_def (S : Set (EuclideanSpace ℝ (Fin n))) (lam α : ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsSDSPNNTrajectoryOn S lam α M F x I =
      (∀ t ∈ I, x t ∈ S ∧ HasDerivWithinAt x (sdspnnRHS S lam α M F (x t)) I t) :=
  rfl

theorem isSDSPNNTrajectoryOn_iff {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} :
    IsSDSPNNTrajectoryOn S lam α M F x I ↔
      ∀ t ∈ I, x t ∈ S ∧ HasDerivWithinAt x (sdspnnRHS S lam α M F (x t)) I t :=
  Iff.rfl

theorem IsSDSPNNTrajectoryOn.mem {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I) {t : ℝ} (ht : t ∈ I) :
    x t ∈ S :=
  (hx t ht).1

theorem IsSDSPNNTrajectoryOn.hasDerivWithinAt {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt x (sdspnnRHS S lam α M F (x t)) I t :=
  (hx t ht).2

theorem IsSDSPNNTrajectoryOn.mono {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I J : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I) (hJI : J ⊆ I) :
    IsSDSPNNTrajectoryOn S lam α M F x J :=
  fun t ht ↦ ⟨(hx t (hJI ht)).1, (hx t (hJI ht)).2.mono hJI⟩

theorem IsSDSPNNTrajectoryOn.continuousOn {S : Set (EuclideanSpace ℝ (Fin n))} {lam α : ℝ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hx : IsSDSPNNTrajectoryOn S lam α M F x I) :
    ContinuousOn x I :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

/-- Equilibrium–VI solution equivalence: for `xbar ∈ S` with `(M xbar).PosDef` and `0 < α`,
`sdspnnStep S α M F xbar = xbar` if and only if
`GameTheory.IsVariationalInequalitySol S F xbar`. -/
theorem sdspnnStep_eq_self_iff_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S)
    (hMx : (M xbar).PosDef) :
    sdspnnStep S α M F xbar = xbar ↔ GameTheory.IsVariationalInequalitySol S F xbar := by
  rw [sdspnnStep_apply, eq_comm, eq_sdMetricProj_iff hS_ne hS_closed hS_conv hMx.inv _ hxbar,
    GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun h ↦ ⟨hxbar, fun w hw ↦ ?_⟩, fun ⟨_, h⟩ w hw ↦ ?_⟩
  · have hw0 := h w hw
    have hdiff : xbar - sdspnnForwardStep α M F xbar =
        α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M xbar) (F xbar) := by
      rw [sdspnnForwardStep_apply]
      abel
    rw [hdiff, sdMetricInner_smul_left, sdMetricInner_symm_of_posDef hMx.inv, sdMetricInner_def,
      toEuclideanCLM_inv_apply_of_posDef hMx, real_inner_comm] at hw0
    exact (mul_nonneg_iff_of_pos_left hα).mp hw0
  · have hdiff : xbar - sdspnnForwardStep α M F xbar =
        α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M xbar) (F xbar) := by
      rw [sdspnnForwardStep_apply]
      abel
    rw [hdiff, sdMetricInner_smul_left, sdMetricInner_symm_of_posDef hMx.inv, sdMetricInner_def,
      toEuclideanCLM_inv_apply_of_posDef hMx, real_inner_comm]
    exact mul_nonneg hα.le (h w hw)

/-- Zero-field equilibrium equivalence: `sdspnnField S α M F xbar = 0` if and only if
`GameTheory.IsVariationalInequalitySol S F xbar`. -/
theorem sdspnnField_eq_zero_iff_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S)
    (hMx : (M xbar).PosDef) :
    sdspnnField S α M F xbar = 0 ↔ GameTheory.IsVariationalInequalitySol S F xbar := by
  rw [sdspnnField_apply, sub_eq_zero]
  exact sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα hxbar hMx

/-- Zero-ODE-RHS equilibrium equivalence: for `0 < lam`, `sdspnnRHS S lam α M F xbar = 0` if and
only if `GameTheory.IsVariationalInequalitySol S F xbar`. -/
theorem sdspnnRHS_eq_zero_iff_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) (hMx : (M xbar).PosDef) :
    sdspnnRHS S lam α M F xbar = 0 ↔ GameTheory.IsVariationalInequalitySol S F xbar := by
  rw [sdspnnRHS_apply, smul_eq_zero, or_iff_right hlam.ne']
  exact sdspnnField_eq_zero_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα hxbar hMx

/-- Zero-residual equilibrium equivalence: `sdspnnResidual S α M F xbar = 0` if and only if
`GameTheory.IsVariationalInequalitySol S F xbar`. -/
theorem sdspnnResidual_eq_zero_iff_isVariationalInequalitySol
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S)
    (hMx : (M xbar).PosDef) :
    sdspnnResidual S α M F xbar = 0 ↔ GameTheory.IsVariationalInequalitySol S F xbar := by
  rw [sdspnnResidual_apply, smul_eq_zero, inv_eq_zero, or_iff_right hα.ne', sub_eq_zero, eq_comm]
  exact sdspnnStep_eq_self_iff_isVariationalInequalitySol hS_ne hS_closed hS_conv hα hxbar hMx

private lemma norm_sdspnnForwardStep_sub_bound_aux
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M R : ℝ} (hB : IsUniformMetricBounded S M L) (hα : 0 < α)
    (hF_lip : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ K * ‖x - y‖)
    (hKM : 0 < K_M) (hM_lip : ∀ x ∈ S, ∀ y ∈ S, ‖M x - M y‖ ≤ K_M * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hFy_le : ‖F y‖ ≤ R) :
    ‖sdspnnForwardStep α M F x - sdspnnForwardStep α M F y‖ ≤
      (1 + α * L * K + α * K_M * R) * ‖x - y‖ := by
  have hdiff : sdspnnForwardStep α M F x - sdspnnForwardStep α M F y =
      (x - y) - α • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y) +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y)) := by
    simp only [sdspnnForwardStep_apply, map_sub, sub_apply, smul_add, smul_sub]
    abel
  have hterm1 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y)‖ ≤
      L * K * ‖x - y‖ := by
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y)‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x)‖ * ‖F x - F y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖M x‖ * ‖F x - F y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ L * (K * ‖x - y‖) :=
          mul_le_mul (hB.norm_le x hx) (hF_lip x hx y hy) (norm_nonneg _) hB.pos.le
      _ = L * K * ‖x - y‖ := by ring
  have hterm2 : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y)‖ ≤
      K_M * R * ‖x - y‖ := by
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y)‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y)‖ * ‖F y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖M x - M y‖ * ‖F y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (K_M * ‖x - y‖) * R :=
          mul_le_mul (hM_lip x hx y hy) hFy_le (norm_nonneg _) (mul_nonneg hKM.le (norm_nonneg _))
      _ = K_M * R * ‖x - y‖ := by ring
  rw [hdiff]
  calc ‖(x - y) - α • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y) +
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y))‖
      ≤ ‖x - y‖ + ‖α • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F y) +
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x - M y) (F y))‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + α * (L * K * ‖x - y‖ + K_M * R * ‖x - y‖) := by
        rw [norm_smul, Real.norm_of_nonneg hα.le]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = (1 + α * L * K + α * K_M * R) * ‖x - y‖ := by ring

/-- Local Lipschitz continuity of the forward step `sdspnnForwardStep α M F` on `S`. -/
theorem locallyLipschitzOn_sdspnnForwardStep
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M : ℝ} (hB : IsUniformMetricBounded S M L) (hα : 0 < α)
    (hK : 0 < K) (hF_lip : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ K * ‖x - y‖)
    (hKM : 0 < K_M) (hM_lip : ∀ x ∈ S, ∀ y ∈ S, ‖M x - M y‖ ≤ K_M * ‖x - y‖) :
    LocallyLipschitzOn S (sdspnnForwardStep α M F) := by
  intro x₀ hx₀
  let R : ℝ := ‖F x₀‖ + K
  let C : ℝ := 1 + α * L * K + α * K_M * R
  have hL_nn : 0 ≤ L := hB.pos.le
  have hR_nn : 0 ≤ R := by positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let C_nn : ℝ≥0 := ⟨C, hC_nn⟩
  refine ⟨C_nn, S ∩ Metric.closedBall x₀ 1,
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ zero_lt_one)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x ⟨hxS, _⟩ y ⟨hyS, hy_ball⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hy_norm : ‖y - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball
  have hFy_le : ‖F y‖ ≤ R := by
    have h1 : ‖F y - F x₀‖ ≤ K * ‖y - x₀‖ := hF_lip y hyS x₀ hx₀
    have h2 : ‖F y‖ ≤ ‖F y - F x₀‖ + ‖F x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (F y - F x₀) (F x₀)
    have h3 : K * ‖y - x₀‖ ≤ K * 1 := mul_le_mul_of_nonneg_left hy_norm hK.le
    linarith
  exact norm_sdspnnForwardStep_sub_bound_aux hB hα hF_lip hKM hM_lip hxS hyS hFy_le

/-- Explicit forward-step perturbation estimate around `xbar`. -/
theorem norm_sdspnnForwardStep_sub_le
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M : ℝ} (hB : IsUniformMetricBounded S M L) (hα : 0 < α)
    (hK : 0 < K) (hF_lip : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ K * ‖x - y‖)
    (hKM : 0 < K_M) (hM_lip : ∀ x ∈ S, ∀ y ∈ S, ‖M x - M y‖ ≤ K_M * ‖x - y‖)
    {x y xbar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hxbar : xbar ∈ S) :
    ‖sdspnnForwardStep α M F x - sdspnnForwardStep α M F y‖ ≤
      (1 + α * L * K + α * K_M * ‖F xbar‖) * ‖x - y‖ +
        α * K_M * K * ‖y - xbar‖ * ‖x - y‖ := by
  have hFy_le : ‖F y‖ ≤ ‖F xbar‖ + K * ‖y - xbar‖ := by
    have h1 : ‖F y - F xbar‖ ≤ K * ‖y - xbar‖ := hF_lip y hy xbar hxbar
    have h2 : ‖F y‖ ≤ ‖F y - F xbar‖ + ‖F xbar‖ := by
      simpa [sub_add_cancel] using norm_add_le (F y - F xbar) (F xbar)
    linarith
  have h0 := norm_sdspnnForwardStep_sub_bound_aux hB hα hF_lip hKM hM_lip hx hy hFy_le
  have hpos : 0 < K := hK
  linarith [hpos]

/-- Asymptotic $o(\|x - y\|)$ excess bound for the forward step near `xbar`. -/
theorem isLittleO_sdspnnForwardStep_excess
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L α K K_M : ℝ} (hB : IsUniformMetricBounded S M L) (hα : 0 < α)
    (hK : 0 < K) (hF_lip : ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ K * ‖x - y‖)
    (hKM : 0 < K_M) (hM_lip : ∀ x ∈ S, ∀ y ∈ S, ‖M x - M y‖ ≤ K_M * ‖x - y‖)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      max 0 (‖sdspnnForwardStep α M F p.1 - sdspnnForwardStep α M F p.2‖ -
        (1 + α * L * K + α * K_M * ‖F xbar‖) * ‖p.1 - p.2‖)) =o[𝓝[S ×ˢ S] (xbar, xbar)]
      (fun p ↦ ‖p.1 - p.2‖) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hpos : 0 < α * K_M * K := by positivity
  let δ : ℝ := c / (α * K_M * K)
  have hδ : 0 < δ := div_pos hc hpos
  have hnhds : Metric.ball (xbar, xbar) δ ∈ 𝓝 (xbar, xbar) := Metric.ball_mem_nhds _ hδ
  refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds)) ?_
  rintro ⟨x, y⟩ ⟨⟨hxS, hyS⟩, hball⟩
  have hy_dist : ‖y - xbar‖ < δ := by
    have hd : dist (x, y) (xbar, xbar) < δ := Metric.mem_ball.mp hball
    rw [Prod.dist_eq] at hd
    have h2 : dist y xbar < δ := lt_of_le_of_lt (le_max_right _ _) hd
    rwa [dist_eq_norm] at h2
  have hstep := norm_sdspnnForwardStep_sub_le hB hα hK hF_lip hKM hM_lip hxS hyS hxbar
  have hexcess : ‖sdspnnForwardStep α M F x - sdspnnForwardStep α M F y‖ -
      (1 + α * L * K + α * K_M * ‖F xbar‖) * ‖x - y‖ ≤
      α * K_M * K * ‖y - xbar‖ * ‖x - y‖ := by linarith
  have hbound : α * K_M * K * ‖y - xbar‖ * ‖x - y‖ ≤ c * ‖x - y‖ := by
    have hmul : α * K_M * K * ‖y - xbar‖ ≤ c := by
      have hle : α * K_M * K * ‖y - xbar‖ ≤ α * K_M * K * δ :=
        mul_le_mul_of_nonneg_left hy_dist.le hpos.le
      have hcancel : α * K_M * K * δ = c := by dsimp only [δ]; field_simp [hpos.ne']
      linarith
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  have hmax : max 0 (‖sdspnnForwardStep α M F x - sdspnnForwardStep α M F y‖ -
      (1 + α * L * K + α * K_M * ‖F xbar‖) * ‖x - y‖) ≤ c * ‖x - y‖ :=
    max_le (mul_nonneg hc.le (norm_nonneg _)) (hexcess.trans hbound)
  have hnn : 0 ≤ max 0 (‖sdspnnForwardStep α M F x - sdspnnForwardStep α M F y‖ -
      (1 + α * L * K + α * K_M * ‖F xbar‖) * ‖x - y‖) := le_max_left _ _
  change ‖max 0 (‖sdspnnForwardStep α M F x - sdspnnForwardStep α M F y‖ -
      (1 + α * L * K + α * K_M * ‖F xbar‖) * ‖x - y‖)‖ ≤ c * ‖‖x - y‖‖
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (norm_nonneg (x - y))]
  exact hmax

/-- Fundamental variational step inequality for `sdspnnStep`: if `(M x).PosDef`,
`0 < α`, and `xbar` solves `VI(S, F)`, then
$0 \le \langle T(x) - x, \bar x - T(x) \rangle_{M(x)^{-1}} +
\alpha \langle F(x) - F(\bar x), \bar x - T(x) \rangle$. -/
theorem sdMetricInner_sdspnnStep_add_alpha_ge_zero
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {x xbar : EuclideanSpace ℝ (Fin n)}
    (hMx : (M x).PosDef) (hxbar : GameTheory.IsVariationalInequalitySol S F xbar) :
    0 ≤ sdMetricInner (M x)⁻¹ (sdspnnStep S α M F x - x) (xbar - sdspnnStep S α M F x) +
      α * ⟪F x - F xbar, xbar - sdspnnStep S α M F x⟫_ℝ := by
  set T := sdspnnStep S α M F x
  have hT_mem : T ∈ S := sdMetricProj_mem hS_ne hS_closed hS_conv hMx.inv _
  have hproj : 0 ≤ sdMetricInner (M x)⁻¹ (T - sdspnnForwardStep α M F x) (xbar - T) :=
    sdMetricInner_sdMetricProj_ge_zero hS_ne hS_closed hS_conv hMx.inv _ hxbar.mem
  have hsplit : T - sdspnnForwardStep α M F x =
      (T - x) + α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x) := by
    simp only [sdspnnForwardStep_apply]
    abel
  have hterm : sdMetricInner (M x)⁻¹ (xbar - T)
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x)) = ⟪F x, xbar - T⟫_ℝ := by
    rw [sdMetricInner_def, toEuclideanCLM_inv_apply_of_posDef hMx, real_inner_comm]
  rw [hsplit, sdMetricInner_add_left, sdMetricInner_smul_left,
    sdMetricInner_symm_of_posDef hMx.inv (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x)),
    hterm] at hproj
  have hvi : 0 ≤ α * ⟪F xbar, T - xbar⟫_ℝ := mul_nonneg hα.le (hxbar.inner_nonneg hT_mem)
  have hneg : T - xbar = -(xbar - T) := by abel
  rw [hneg, inner_neg_right, mul_neg] at hvi
  have hsub : ⟪F x - F xbar, xbar - T⟫_ℝ = ⟪F x, xbar - T⟫_ℝ - ⟪F xbar, xbar - T⟫_ℝ :=
    inner_sub_left _ _ _
  rw [hsub, mul_sub]
  linarith

/-- Quadratic Lyapunov step dissipation estimate for `sdspnnStep` in the weighted norm
$\|\cdot\|_{M(x)^{-1}}$:
$\|T(x) - \bar x\|_{M(x)^{-1}}^2 \le \|x - \bar x\|_{M(x)^{-1}}^2 -
2\alpha\langle F(x) - F(\bar x), x - \bar x\rangle +
\alpha^2 \|F(x) - F(\bar x)\|_{M(x)}^2$. -/
theorem sdMetricNorm_sdspnnStep_sub_sol_sq_le
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {x xbar : EuclideanSpace ℝ (Fin n)}
    (hMx : (M x).PosDef) (hxbar : GameTheory.IsVariationalInequalitySol S F xbar) :
    sdMetricNorm (M x)⁻¹ (sdspnnStep S α M F x - xbar) ^ 2 ≤
      sdMetricNorm (M x)⁻¹ (x - xbar) ^ 2 - 2 * α * ⟪F x - F xbar, x - xbar⟫_ℝ +
        α ^ 2 * sdMetricNorm (M x) (F x - F xbar) ^ 2 := by
  set T := sdspnnStep S α M F x
  have hpol := two_mul_sdMetricInner_sub_eq hMx.inv.posSemidef T x xbar
  have hstep := sdMetricInner_sdspnnStep_add_alpha_ge_zero hS_ne hS_closed hS_conv hα hMx hxbar
  have hdiff_split : xbar - T = (xbar - x) + (x - T) := by abel
  have hinner_split : ⟪F x - F xbar, xbar - T⟫_ℝ =
      -⟪F x - F xbar, x - xbar⟫_ℝ + ⟪F x - F xbar, x - T⟫_ℝ := by
    rw [hdiff_split, inner_add_right, show xbar - x = -(x - xbar) by abel, inner_neg_right]
  rw [hinner_split, mul_add, mul_neg] at hstep
  let d := α • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (M x) (F x - F xbar)
  have hd_norm_sq : sdMetricNorm (M x)⁻¹ d ^ 2 = α ^ 2 * sdMetricNorm (M x) (F x - F xbar) ^ 2 := by
    dsimp only [d]
    rw [sdMetricNorm_smul, sdMetricNorm_inv_apply_of_posDef hMx, mul_pow, sq_abs]
  have hd_inner : sdMetricInner (M x)⁻¹ (x - T) d = α * ⟪F x - F xbar, x - T⟫_ℝ := by
    dsimp only [d]
    rw [sdMetricInner_smul_right, sdMetricInner_def, toEuclideanCLM_inv_apply_of_posDef hMx,
      real_inner_comm]
  have hsub_sq : 0 ≤ sdMetricNorm (M x)⁻¹ ((x - T) - d) ^ 2 := sq_nonneg _
  rw [sdMetricNorm_sub_sq hMx.inv, hd_norm_sq, hd_inner] at hsub_sq
  rw [sdMetricNorm_sub_comm (M x)⁻¹ xbar x, sdMetricNorm_sub_comm (M x)⁻¹ xbar T,
    sdMetricNorm_sub_comm (M x)⁻¹ T x] at hpol
  change 0 ≤ sdMetricInner (M x)⁻¹ (T - x) (xbar - T) +
    (-(α * ⟪F x - F xbar, x - xbar⟫_ℝ) + α * ⟪F x - F xbar, x - T⟫_ℝ) at hstep
  linarith

section ConcreteInstances

/-- Any constant positive-definite matrix `Q` defines a state metric on `S`. -/
theorem isStateMetricOn_const_of_posDef (S : Set (EuclideanSpace ℝ (Fin n)))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    IsStateMetricOn S (fun _ ↦ Q) :=
  fun _ _ ↦ hQ

/-- The constant identity matrix `1` defines a state metric on `S`. -/
theorem isStateMetricOn_const_one (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsStateMetricOn S (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine fun _ _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  rw [Matrix.one_mulVec, star_trivial, dotProduct]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Any constant matrix `Q` with `1 < L`, `‖Q‖ ≤ L`, and `‖Q⁻¹‖ ≤ L` satisfies
`IsUniformMetricBounded S (fun _ ↦ Q) L`. -/
theorem isUniformMetricBounded_const_of_posDef (S : Set (EuclideanSpace ℝ (Fin n)))
    {Q : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hL : 1 < L) (hQ_le : ‖Q‖ ≤ L) (hQinv_le : ‖Q⁻¹‖ ≤ L) :
    IsUniformMetricBounded S (fun _ ↦ Q) L :=
  ⟨hL, fun _ _ ↦ hQ_le, fun _ _ ↦ hQinv_le⟩

/-- Concrete instantiation of `IsUniformMetricBounded` on the constant Euclidean identity metric
`M(x) ≡ 1` with uniform bound `L = 2`. -/
theorem isUniformMetricBounded_const_one (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsUniformMetricBounded S (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 2 := by
  have hnorm_one : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    have h1 : ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    exact h1.trans (by norm_num)
  have hinv_one : ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) = 1 := by
    have hpd :=
      isStateMetricOn_const_one (Set.univ : Set (EuclideanSpace ℝ (Fin n))) 0 (Set.mem_univ 0)
    have hmul : (1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
      mul_inv_eq_one_of_posDef hpd
    rwa [Matrix.one_mul] at hmul
  refine ⟨by norm_num, fun _ _ ↦ hnorm_one, fun _ _ ↦ ?_⟩
  rw [hinv_one]
  exact hnorm_one

/-- For the constant Euclidean identity metric `M(x) ≡ 1`, `sdspnnStep` reduces to the classical
Euclidean projected dynamical system map `P_S(x - α F(x))`. -/
theorem sdspnnStep_const_one {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (α : ℝ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sdspnnStep S α (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) F x =
      GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv (x - α • F x) := by
  have hinv_one : ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹) = 1 := by
    have hpd :=
      isStateMetricOn_const_one (Set.univ : Set (EuclideanSpace ℝ (Fin n))) 0 (Set.mem_univ 0)
    have hmul : (1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
      mul_inv_eq_one_of_posDef hpd
    rwa [Matrix.one_mul] at hmul
  rw [sdspnnStep_apply, hinv_one, sdMetricProj_one_eq_hilbertProjection hS_ne hS_closed hS_conv]
  simp [sdspnnForwardStep_apply]

end ConcreteInstances

end AssumptionsAndOperators

end Papers.arxiv_2607_14519
