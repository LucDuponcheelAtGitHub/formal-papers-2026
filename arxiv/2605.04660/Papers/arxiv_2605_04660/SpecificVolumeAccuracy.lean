module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04660.EdgeTrapezoidal

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2605_04660.MeshAsymptotics
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Cell Flux Cancellation and Second-Order Specific Volume Accuracy (Appendix A)

Formalization of the $O(h^4)$ cell-flux cancellation, the $O(h^2)$ specific volume rate
accuracy theorem, the non-degenerate curved diffeomorphism witness
`warpDiffeo`, and the exact $O(h^2)$ sharpness witness from Appendix A of Zhang, Wang, Shen, and
Yang, *"A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
accurate 2D nodal solver"* (`main.tex`, lines 2483–2562).

## Main declarations

- **Cell flux cancellation & specific volume accuracy**:
  `Papers.arxiv_2605_04660.LagrangianMCV.cellExactAreaFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.cellTrapAreaFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.cellTrapAreaFlux_eq_gcl`,
  `Papers.arxiv_2605_04660.LagrangianMCV.cellExactAreaFlux_sub_trap_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.eventually_mul_sq_le_abs_signedArea_meshCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.specificVolume_rate_error_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.specificVolume_rate_error_isBigO_constDensity`.
- **Non-degenerate diffeomorphism & sharpness witnesses**:
  `Papers.arxiv_2605_04660.LagrangianMCV.warpDiffeo`,
  `Papers.arxiv_2605_04660.LagrangianMCV.contDiff_warpDiffeo`,
  `Papers.arxiv_2605_04660.LagrangianMCV.warpDiffeoEquiv`,
  `Papers.arxiv_2605_04660.LagrangianMCV.warpDiffeo_mesh_geo_witness`,
  `Papers.arxiv_2605_04660.LagrangianMCV.specificVolume_order_two_sharp`,
  `Papers.arxiv_2605_04660.LagrangianMCV.not_isBigO_specificVolume_rate_error_of_isBigO_mass`.

## Source correspondence

- `main.tex`: Appendix A (lines 2483–2562).

## Formalization Notes

- `main.tex` line 2558 writes $m_i = \int_{\omega^i} \rho\,d\omega = \mathcal{O}(h^2)$ when
  dividing the $\mathcal{O}(h^4)$ flux error by $m_i$; bounding the quotient requires a positive
  lower bound $c h^2 \le |m_i(h)|$, taken explicitly in `specificVolume_rate_error_isBigO`,
  proved for constant positive density $\rho_0 > 0$ in
  `specificVolume_rate_error_isBigO_constDensity`, and shown necessary against `m_i = O(h^2)`
  alone by `not_isBigO_specificVolume_rate_error_of_isBigO_mass`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Asymptotics EuclideanGeometry Filter IsoparametricMCV MeasureTheory Topology
open scoped ContDiff EuclideanGeometry Interval

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_e2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-! ### Cell Flux Cancellation, $O(h^2)$ Specific Volume Accuracy, and Sharpness -/

section SpecificVolumeAccuracy

/-- Exact boundary normal flux over the four straight edges of a quadrilateral cell. -/
def cellExactAreaFlux (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : QuadCell) : ℝ :=
  ∑ r : Fin 4, edgeFlowRateExact v (c r) (c (r + 1)) (quadOutwardNormal c r)

/-- Trapezoidal boundary normal flux over the four straight edges of a quadrilateral cell. -/
def cellTrapAreaFlux (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : QuadCell) : ℝ :=
  ∑ r : Fin 4, edgeFlowRateTrap v (c r) (c (r + 1)) (quadOutwardNormal c r)

theorem cellExactAreaFlux_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : QuadCell) : cellExactAreaFlux v c =
      ∑ r : Fin 4, edgeFlowRateExact v (c r) (c (r + 1)) (quadOutwardNormal c r) := by rfl

theorem cellTrapAreaFlux_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : QuadCell) : cellTrapAreaFlux v c =
      ∑ r : Fin 4, edgeFlowRateTrap v (c r) (c (r + 1)) (quadOutwardNormal c r) := by rfl

/-- Compatibility with `IsoparametricMCV.hasDerivAt_signedArea`: `cellTrapAreaFlux v c` equals
the discrete GCL rate. -/
theorem cellTrapAreaFlux_eq_gcl (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : QuadCell) :
    cellTrapAreaFlux v c = (1 / 2 : ℝ) * ∑ r : Fin 4, c.edgeLength r *
      inner ℝ (v (c r) + v (c (r + 1))) (quadOutwardNormal c r) := by
  rw [cellTrapAreaFlux_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [edgeFlowRateTrap_def, quadCell_edgeLength_eq, quadCell_edgeVec_eq, inner_add_left]; ring

private lemma edge_vec_eq_len_rot90_normal (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    u = ‖u‖ • rot90 (‖u‖⁻¹ • rotNeg90 u) := by
  rw [rot90_smul, rot90_rotNeg90, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

private lemma meshEdgeMid_sub_isBigO {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 1 φ p) (a₁ b₁ a₀ b₀ : ℤ) :
    (fun h ↦ (1 / 2 : ℝ) • (meshNode φ p a₁ b₁ h + meshNode φ p a₀ b₀ h) - φ p) =O[𝓝 (0 : ℝ)]
      id := by
  refine ((meshNode_isBigO_sub hφ a₁ b₁).add (meshNode_isBigO_sub hφ a₀ b₀)).const_smul_left
    (1 / 2 : ℝ) |>.congr_left fun h ↦ ?_
  change (1 / 2 : ℝ) • ((meshNode φ p a₁ b₁ h - φ p) + (meshNode φ p a₀ b₀ h - φ p)) =
    (1 / 2 : ℝ) • (meshNode φ p a₁ b₁ h + meshNode φ p a₀ b₀ h) - φ p
  have hhalf : (1 / 2 : ℝ) • φ p + (1 / 2 : ℝ) • φ p = φ p := by rw [← add_smul]; norm_num
  rw [smul_add, smul_sub, smul_sub]
  calc (1 / 2 : ℝ) • meshNode φ p a₁ b₁ h - (1 / 2 : ℝ) • φ p +
        ((1 / 2 : ℝ) • meshNode φ p a₀ b₀ h - (1 / 2 : ℝ) • φ p)
      = ((1 / 2 : ℝ) • meshNode φ p a₁ b₁ h + (1 / 2 : ℝ) • meshNode φ p a₀ b₀ h) -
          ((1 / 2 : ℝ) • φ p + (1 / 2 : ℝ) • φ p) := by abel
    _ = (1 / 2 : ℝ) • (meshNode φ p a₁ b₁ h + meshNode φ p a₀ b₀ h) - φ p := by
        rw [hhalf, smul_add]

private lemma edgeTrapLeadingCoeff_diff_isBigO
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 3 v p₀) {x₀ x₁ n₀ n₁ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx₀ : Tendsto x₀ (𝓝 0) (𝓝 p₀)) (hn₀ : ∀ᶠ h in 𝓝 0, ‖n₀ h‖ ≤ 1)
    (hx : (fun h ↦ x₁ h - x₀ h) =O[𝓝 0] id) (hn : (fun h ↦ n₁ h - n₀ h) =O[𝓝 0] id) :
    (fun h ↦ edgeTrapLeadingCoeff v (x₁ h) (n₁ h) -
      edgeTrapLeadingCoeff v (x₀ h) (n₀ h)) =O[𝓝 (0 : ℝ)] id := by
  obtain ⟨r, hr, hball⟩ := contDiffAt_nbhd_ball hv
  let F := fderiv ℝ (fderiv ℝ v)
  have hFv : ContDiffOn ℝ 2 (fderiv ℝ v) (Metric.ball p₀ r) :=
    hball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hF_cd : ContDiffOn ℝ 1 F (Metric.ball p₀ r) :=
    hFv.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  let S := Metric.closedBall p₀ (r / 2)
  have hS_sub : S ⊆ Metric.ball p₀ r := Metric.closedBall_subset_ball (half_lt_self hr)
  have hS_conv : Convex ℝ S := convex_closedBall p₀ (r / 2)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall p₀ (r / 2)).exists_bound_of_continuousOn
    (hF_cd.continuousOn.norm.mono hS_sub)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall p₀ (r / 2)).exists_bound_of_continuousOn
    ((hF_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm.mono hS_sub)
  let K₀ := max M₀ 0; let K₁ := max M₁ 0
  have hK₀ : 0 ≤ K₀ := le_max_right M₀ 0; have hK₁ : 0 ≤ K₁ := le_max_right M₁ 0
  have hM₀' : ∀ z ∈ S, ‖F z‖ ≤ K₀ := fun z hz ↦ by
    have h1 := (hM₀ z hz).trans (le_max_left M₀ 0)
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h1)
  have hM₁' : ∀ z ∈ S, ‖fderiv ℝ F z‖ ≤ K₁ := fun z hz ↦ by
    have h1 := (hM₁ z hz).trans (le_max_left M₁ 0)
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h1)
  have hx₁ : Tendsto x₁ (𝓝 0) (𝓝 p₀) := by
    have hsum : (fun h ↦ x₀ h + (x₁ h - x₀ h)) = x₁ := funext fun _ ↦ add_sub_cancel _ _
    simpa [hsum] using hx₀.add (hx.trans_tendsto (continuous_id.tendsto 0))
  have hn₁ : ∀ᶠ h in 𝓝 0, ‖n₁ h‖ ≤ 2 := by
    filter_upwards [hn₀, (hn.trans_tendsto (continuous_id.tendsto 0)).eventually
      (Metric.ball_mem_nhds 0 one_pos)] with h h0 hdiff
    rw [dist_zero_right] at hdiff
    calc ‖n₁ h‖ = ‖n₀ h + (n₁ h - n₀ h)‖ := by congr 1; abel
      _ ≤ ‖n₀ h‖ + ‖n₁ h - n₀ h‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add h0 hdiff.le
      _ = 2 := by norm_num
  have hx₀S : ∀ᶠ h in 𝓝 0, x₀ h ∈ S :=
    hx₀.eventually (Metric.closedBall_mem_nhds p₀ (half_pos hr))
  have hx₁S : ∀ᶠ h in 𝓝 0, x₁ h ∈ S :=
    hx₁.eventually (Metric.closedBall_mem_nhds p₀ (half_pos hr))
  obtain ⟨Cx, hCx⟩ := hx.bound; obtain ⟨Cn, hCn⟩ := hn.bound
  let Cx' := max Cx 0; let Cn' := max Cn 0
  refine isBigO_iff.2 ⟨(1 / 12 : ℝ) * (8 * K₁ * Cx' + 14 * K₀ * Cn'), ?_⟩
  filter_upwards [hx₀S, hx₁S, hn₀, hn₁, hCx, hCn] with h hx0S hx1S hn0 hn1 hCx_h hCn_h
  have hF0 : ‖F (x₀ h)‖ ≤ K₀ := hM₀' _ hx0S
  have hFdiff : ‖F (x₁ h) - F (x₀ h)‖ ≤ K₁ * ‖x₁ h - x₀ h‖ :=
    hS_conv.norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ (hF_cd.differentiableOn one_ne_zero _
      (hS_sub hw)).differentiableAt (Metric.isOpen_ball.mem_nhds (hS_sub hw))) hM₁' hx0S hx1S
  set u₁ := rot90 (n₁ h); set u₀ := rot90 (n₀ h)
  have hu₁ : ‖u₁‖ ≤ 2 := by simpa [u₁, norm_rot90] using hn1
  have hu₀ : ‖u₀‖ ≤ 1 := by simpa [u₀, norm_rot90] using hn0
  have hud : ‖u₁ - u₀‖ = ‖n₁ h - n₀ h‖ := by simp [u₁, u₀, ← rot90_sub]
  have hop : ∀ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)) (a b : EuclideanSpace ℝ (Fin 2)),
      ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ :=
    fun B a b ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have hF_diff_vec : ‖F (x₁ h) u₁ u₁ - F (x₀ h) u₀ u₀‖ ≤
      4 * K₁ * ‖x₁ h - x₀ h‖ + 3 * K₀ * ‖n₁ h - n₀ h‖ := by
    have hsp : F (x₁ h) u₁ u₁ - F (x₀ h) u₀ u₀ =
        (F (x₁ h) - F (x₀ h)) u₁ u₁ + F (x₀ h) (u₁ - u₀) u₁ + F (x₀ h) u₀ (u₁ - u₀) := by
      simp only [sub_apply, map_sub]; abel
    have hA : ‖(F (x₁ h) - F (x₀ h)) u₁ u₁‖ ≤ 4 * K₁ * ‖x₁ h - x₀ h‖ := by
      calc ‖(F (x₁ h) - F (x₀ h)) u₁ u₁‖ ≤ ‖F (x₁ h) - F (x₀ h)‖ * ‖u₁‖ * ‖u₁‖ := hop _ _ _
        _ ≤ K₁ * ‖x₁ h - x₀ h‖ * 2 * 2 := by gcongr
        _ = 4 * K₁ * ‖x₁ h - x₀ h‖ := by ring
    have hB : ‖F (x₀ h) (u₁ - u₀) u₁‖ ≤ 2 * K₀ * ‖n₁ h - n₀ h‖ := by
      calc ‖F (x₀ h) (u₁ - u₀) u₁‖ ≤ ‖F (x₀ h)‖ * ‖u₁ - u₀‖ * ‖u₁‖ := hop _ _ _
        _ ≤ K₀ * ‖n₁ h - n₀ h‖ * 2 := by rw [hud]; gcongr
        _ = 2 * K₀ * ‖n₁ h - n₀ h‖ := by ring
    have hC' : ‖F (x₀ h) u₀ (u₁ - u₀)‖ ≤ K₀ * ‖n₁ h - n₀ h‖ := by
      calc ‖F (x₀ h) u₀ (u₁ - u₀)‖ ≤ ‖F (x₀ h)‖ * ‖u₀‖ * ‖u₁ - u₀‖ := hop _ _ _
        _ ≤ K₀ * 1 * ‖n₁ h - n₀ h‖ := by rw [hud]; gcongr
        _ = K₀ * ‖n₁ h - n₀ h‖ := by ring
    rw [hsp]
    have htri := norm_add_le ((F (x₁ h) - F (x₀ h)) u₁ u₁ + F (x₀ h) (u₁ - u₀) u₁)
      (F (x₀ h) u₀ (u₁ - u₀))
    have htri2 := norm_add_le ((F (x₁ h) - F (x₀ h)) u₁ u₁) (F (x₀ h) (u₁ - u₀) u₁)
    linarith
  have htot :
      |inner ℝ (F (x₁ h) u₁ u₁) (n₁ h) - inner ℝ (F (x₀ h) u₀ u₀) (n₀ h)| ≤
      8 * K₁ * ‖x₁ h - x₀ h‖ + 7 * K₀ * ‖n₁ h - n₀ h‖ := by
    have hsplit : inner ℝ (F (x₁ h) u₁ u₁) (n₁ h) - inner ℝ (F (x₀ h) u₀ u₀) (n₀ h) =
        inner ℝ (F (x₁ h) u₁ u₁ - F (x₀ h) u₀ u₀) (n₁ h) +
        inner ℝ (F (x₀ h) u₀ u₀) (n₁ h - n₀ h) := by rw [inner_sub_left, inner_sub_right]; ring
    have h4 : |inner ℝ (F (x₀ h) u₀ u₀) (n₁ h - n₀ h)| ≤ K₀ * ‖n₁ h - n₀ h‖ := by
      calc |inner ℝ (F (x₀ h) u₀ u₀) (n₁ h - n₀ h)|
          ≤ ‖F (x₀ h) u₀ u₀‖ * ‖n₁ h - n₀ h‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖F (x₀ h)‖ * ‖u₀‖ * ‖u₀‖) * ‖n₁ h - n₀ h‖ := by gcongr; exact hop _ _ _
        _ ≤ K₀ * 1 * 1 * ‖n₁ h - n₀ h‖ := by gcongr
        _ = K₀ * ‖n₁ h - n₀ h‖ := by ring
    have h5 :
        |inner ℝ (F (x₁ h) u₁ u₁ - F (x₀ h) u₀ u₀) (n₁ h)| ≤
          (4 * K₁ * ‖x₁ h - x₀ h‖ + 3 * K₀ * ‖n₁ h - n₀ h‖) * 2 :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hF_diff_vec hn1 (norm_nonneg _) (by positivity))
    rw [hsplit]
    have hab := abs_add_le (inner ℝ (F (x₁ h) u₁ u₁ - F (x₀ h) u₀ u₀) (n₁ h))
      (inner ℝ (F (x₀ h) u₀ u₀) (n₁ h - n₀ h))
    linarith
  have hW_eq : edgeTrapLeadingCoeff v (x₁ h) (n₁ h) - edgeTrapLeadingCoeff v (x₀ h) (n₀ h) =
      -(1 / 12 : ℝ) * (inner ℝ (F (x₁ h) u₁ u₁) (n₁ h) - inner ℝ (F (x₀ h) u₀ u₀) (n₀ h)) := by
    simp only [edgeTrapLeadingCoeff_def, F, u₁, u₀]; ring
  rw [hW_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
  have hCx' : ‖x₁ h - x₀ h‖ ≤ Cx' * ‖id h‖ :=
    hCx_h.trans (mul_le_mul_of_nonneg_right (le_max_left Cx 0) (norm_nonneg _))
  have hCn' : ‖n₁ h - n₀ h‖ ≤ Cn' * ‖id h‖ :=
    hCn_h.trans (mul_le_mul_of_nonneg_right (le_max_left Cn 0) (norm_nonneg _))
  have hcn : 0 ≤ Cn' := le_max_right Cn 0
  have h7 : 7 * K₀ * (Cn' * ‖id h‖) ≤ 14 * K₀ * (Cn' * ‖id h‖) := by
    have : 0 ≤ K₀ * (Cn' * ‖id h‖) := mul_nonneg hK₀ (mul_nonneg hcn (norm_nonneg _)); linarith
  calc (1 / 12 : ℝ) * |inner ℝ (F (x₁ h) u₁ u₁) (n₁ h) - inner ℝ (F (x₀ h) u₀ u₀) (n₀ h)|
      ≤ (1 / 12 : ℝ) * (8 * K₁ * ‖x₁ h - x₀ h‖ + 7 * K₀ * ‖n₁ h - n₀ h‖) := by gcongr
    _ ≤ (1 / 12 : ℝ) * (8 * K₁ * (Cx' * ‖id h‖) + 7 * K₀ * (Cn' * ‖id h‖)) := by gcongr
    _ ≤ (1 / 12 : ℝ) * (8 * K₁ * (Cx' * ‖id h‖) + 14 * K₀ * (Cn' * ‖id h‖)) := by gcongr
    _ = (1 / 12 : ℝ) * (8 * K₁ * Cx' + 14 * K₀ * Cn') * ‖id h‖ := by ring

private lemma cubic_lead_cancel {L₀ L₁ W₀ W₁ : ℝ → ℝ}
    (hL0 : L₀ =O[𝓝 (0 : ℝ)] id) (hL1 : L₁ =O[𝓝 (0 : ℝ)] id)
    (hLdiff : (fun h ↦ L₁ h - L₀ h) =O[𝓝 (0 : ℝ)] (· ^ 2))
    (hW0 : W₀ =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ))
    (hWdiff : (fun h ↦ W₁ h - W₀ h) =O[𝓝 (0 : ℝ)] id) :
    (fun h ↦ L₁ h ^ 3 * W₁ h - L₀ h ^ 3 * W₀ h) =O[𝓝 (0 : ℝ)] (· ^ 4) := by
  have hterm1 : (fun h ↦ L₁ h ^ 3 * (W₁ h - W₀ h)) =O[𝓝 (0 : ℝ)] (· ^ 4) :=
    ((hL1.pow 3).mul hWdiff).congr_right fun h ↦ by simp [pow_succ]
  have hLdiff3 : (fun h ↦ L₁ h ^ 3 - L₀ h ^ 3) =O[𝓝 (0 : ℝ)] (· ^ 4) := by
    have hquad : (fun h ↦ L₁ h ^ 2 + L₁ h * L₀ h + L₀ h ^ 2) =O[𝓝 (0 : ℝ)] (· ^ 2) :=
      ((hL1.pow 2).add ((hL1.mul hL0).congr_right fun h ↦ by simp [sq])).add (hL0.pow 2)
    exact (hLdiff.mul hquad).congr' (Eventually.of_forall fun h ↦ by ring)
      (Eventually.of_forall fun h ↦ by ring)
  have hterm2 : (fun h ↦ (L₁ h ^ 3 - L₀ h ^ 3) * W₀ h) =O[𝓝 (0 : ℝ)] (· ^ 4) :=
    (hLdiff3.mul hW0).congr_right fun h ↦ by simp
  exact (hterm1.add hterm2).congr_left fun h ↦ by ring

private lemma edgeFlowRate_sub_swap (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (a b n : EuclideanSpace ℝ (Fin 2)) :
    edgeFlowRateExact v b a (-n) - edgeFlowRateTrap v b a (-n) =
      -(edgeFlowRateExact v a b n - edgeFlowRateTrap v a b n) := by
  have hint : (∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • b + s • a)) n) =
      ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • a + s • b)) n := by
    let g : ℝ → ℝ := fun t ↦ inner ℝ (v ((1 - t) • a + t • b)) n
    have hcomp := intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := 1) 1
    have h1 : (fun s : ℝ ↦ g (1 - s)) =
        fun s ↦ inner ℝ (v ((1 - s) • b + s • a)) n := by
      ext s; dsimp [g]; congr 2; module
    rw [← h1]; simpa [g] using hcomp
  rw [edgeFlowRateExact_neg_normal, edgeFlowRateTrap_neg_normal, edgeFlowRateExact_def,
    edgeFlowRateTrap_def, edgeFlowRateExact_def, edgeFlowRateTrap_def, norm_sub_rev b a, hint]
  ring

/-- Key $O(h^4)$ cell-flux cancellation (`main.tex` lines 2547–2557): when `φ` is $C^2$ at `p`
with `det(Dφ(p)) ≠ 0` and `v` is $C^4$ at `φ p`, the difference between exact and trapezoidal
boundary fluxes on `meshCell φ p k l h` is `O(h^4)` as `h → 0`. -/
theorem cellExactAreaFlux_sub_trap_isBigO
    {φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (k l : ℤ) :
    (fun h ↦ cellExactAreaFlux v (meshCell φ p k l h) -
        cellTrapAreaFlux v (meshCell φ p k l h)) =O[𝓝 (0 : ℝ)] (· ^ 4) := by
  have hφ1 : ContDiffAt ℝ 1 φ p := hφ.of_le (by norm_num)
  have hnode_lim : ∀ r s : ℤ, Tendsto (meshNode φ p r s) (𝓝 0) (𝓝 (φ p)) := fun r s ↦ by
    have hγ : Tendsto (fun h : ℝ ↦ p + ((r : ℝ) * h) • EuclideanSpace.single 0 1 +
        ((s : ℝ) * h) • EuclideanSpace.single 1 1) (𝓝 0) (𝓝 p) := by
      have hcont : Continuous fun h : ℝ ↦ p + ((r : ℝ) * h) • EuclideanSpace.single 0 1 +
          ((s : ℝ) * h) • EuclideanSpace.single 1 1 := by fun_prop
      simpa using hcont.continuousAt (x := (0 : ℝ)).tendsto
    exact hφ1.continuousAt.tendsto.comp hγ
  have hrotX : ∀ r s : ℤ, ∀ᶠ h in 𝓝 0,
      meshEdgeVecX φ p r s h = meshEdgeLenX φ p r s h • rot90 (meshEdgeNormalX φ p r s h) := by
    intro r s
    have hev_T : ∀ᶠ h in 𝓝 0, meshTangentAvgX φ p r s h ≠ 0 :=
      (continuousAt_meshTangentAvgX hφ r s).eventually_ne (meshTangentAvgX_zero_ne_zero hdet r s)
    filter_upwards [eventually_meshEdgeVecX_eq_smul_tangentAvgX hφ1 r s, hev_T] with h hv hT
    by_cases hh0 : h = 0
    · subst hh0; simp
    · have hne : meshEdgeVecX φ p r s h ≠ 0 := by rw [hv]; exact smul_ne_zero hh0 hT
      simpa [meshEdgeNormalX_def, meshEdgeLenX_def] using edge_vec_eq_len_rot90_normal _ hne
  have hrotY : ∀ r s : ℤ, ∀ᶠ h in 𝓝 0,
      meshEdgeVecY φ p r s h = meshEdgeLenY φ p r s h • rot90 (meshEdgeNormalY φ p r s h) := by
    intro r s
    have hev_T : ∀ᶠ h in 𝓝 0, meshTangentAvgY φ p r s h ≠ 0 :=
      (continuousAt_meshTangentAvgY hφ r s).eventually_ne (meshTangentAvgY_zero_ne_zero hdet r s)
    filter_upwards [eventually_meshEdgeVecY_eq_smul_tangentAvgY hφ1 r s, hev_T] with h hv hT
    by_cases hh0 : h = 0
    · subst hh0; simp
    · have hne : meshEdgeVecY φ p r s h ≠ 0 := by rw [hv]; exact smul_ne_zero hh0 hT
      simpa [meshEdgeNormalY_def, meshEdgeLenY_def] using edge_vec_eq_len_rot90_normal _ hne
  have h4_from_5 : ∀ {f : ℝ → ℝ}, f =O[𝓝 (0 : ℝ)] (· ^ 5) → f =O[𝓝 (0 : ℝ)] (· ^ 4) := fun hf ↦
    hf.trans (isBigO_iff.2 ⟨1,
      Filter.Eventually.mono (Metric.ball_mem_nhds 0 one_pos) fun x hx ↦ by
        rw [Real.dist_eq, sub_zero] at hx
        simp only [one_mul, Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_of_le_one (abs_nonneg x) hx.le (by decide)⟩)
  have he0 := h4_from_5 (edge_trap_asymptotic hv (hnode_lim k l) (mesh_edgeVecX_isBigO hφ1 k l)
    (Eventually.of_forall fun h ↦ norm_meshEdgeNormalX_le_one φ p k l h) (hrotX k l))
  have he1 := h4_from_5 (edge_trap_asymptotic hv (hnode_lim (k + 1) l)
    (mesh_edgeVecY_isBigO hφ1 (k + 1) l)
    (Eventually.of_forall fun h ↦ norm_meshEdgeNormalY_le_one φ p (k + 1) l h)
    (hrotY (k + 1) l))
  have he2 := h4_from_5 (edge_trap_asymptotic hv (hnode_lim k (l + 1))
    (mesh_edgeVecX_isBigO hφ1 k (l + 1))
    (Eventually.of_forall fun h ↦ norm_meshEdgeNormalX_le_one φ p k (l + 1) h)
    (hrotX k (l + 1)))
  have he3 := h4_from_5 (edge_trap_asymptotic hv (hnode_lim k l) (mesh_edgeVecY_isBigO hφ1 k l)
    (Eventually.of_forall fun h ↦ norm_meshEdgeNormalY_le_one φ p k l h) (hrotY k l))
  have hW_bound : ∀ {x n : ℝ → EuclideanSpace ℝ (Fin 2)},
      Tendsto x (𝓝 0) (𝓝 (φ p)) → (∀ᶠ h in 𝓝 0, ‖n h‖ ≤ 1) →
      (fun h ↦ edgeTrapLeadingCoeff v (x h) (n h)) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    intro x n hx hn
    obtain ⟨r, hr, hball⟩ :=
      contDiffAt_nbhd_ball (hv.of_le (by norm_num) : ContDiffAt ℝ 3 v (φ p))
    have hFv : ContDiffOn ℝ 2 (fderiv ℝ v) (Metric.ball (φ p) r) :=
      hball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hF_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ v)) (Metric.ball (φ p) r) :=
      hFv.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hF_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ (fderiv ℝ v) y‖)
        (Metric.closedBall (φ p) (r / 2)) :=
      hF_cd.continuousOn.norm.mono (Metric.closedBall_subset_ball (half_lt_self hr))
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_closedBall (φ p) (r / 2)).exists_bound_of_continuousOn hF_cont
    refine isBigO_iff.2 ⟨(1 / 12 : ℝ) * max M₀ 0, ?_⟩
    filter_upwards [hx.eventually (Metric.closedBall_mem_nhds (φ p) (half_pos hr)), hn]
      with h hxS hn1
    have hF : ‖fderiv ℝ (fderiv ℝ v) (x h)‖ ≤ max M₀ 0 := by
      have h1 := (hM₀ _ hxS).trans (le_max_left M₀ 0)
      exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h1)
    have hrot : ‖rot90 (n h)‖ ≤ 1 := by simpa [norm_rot90] using hn1
    rw [edgeTrapLeadingCoeff_def, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12), norm_one, mul_one]
    have h1 := (ContinuousLinearMap.le_opNorm _ (rot90 (n h))).trans
      (mul_le_mul hF hrot (norm_nonneg _) (le_max_right M₀ 0))
    have hstep := (ContinuousLinearMap.le_opNorm _ (rot90 (n h))).trans
      (mul_le_mul h1 hrot (norm_nonneg _) (by positivity))
    calc (1 / 12 : ℝ) * |inner ℝ (fderiv ℝ (fderiv ℝ v) (x h) (rot90 (n h)) (rot90 (n h))) (n h)|
        ≤ (1 / 12 : ℝ) * (‖fderiv ℝ (fderiv ℝ v) (x h) (rot90 (n h)) (rot90 (n h))‖ * ‖n h‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ (1 / 12 : ℝ) * ((max M₀ 0 * 1 * 1) * 1) := by gcongr
      _ = (1 / 12 : ℝ) * max M₀ 0 := by ring
  have hmid_lim : ∀ a₁ b₁ a₀ b₀ : ℤ,
      Tendsto (fun h ↦ (1 / 2 : ℝ) • (meshNode φ p a₁ b₁ h + meshNode φ p a₀ b₀ h))
        (𝓝 0) (𝓝 (φ p)) := fun a₁ b₁ a₀ b₀ ↦ by
    have hzero := (meshEdgeMid_sub_isBigO hφ1 a₁ b₁ a₀ b₀).trans_tendsto (continuous_id.tendsto 0)
    have ht := tendsto_const_nhds (x := φ p).add hzero
    simpa only [add_sub_cancel, add_zero] using ht
  have hmid_diffX : (fun h ↦ (1 / 2 : ℝ) • (meshNode φ p k (l + 1) h +
        meshNode φ p (k + 1) (l + 1) h) -
      (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p (k + 1) l h)) =O[𝓝 0] id :=
    ((meshEdgeMid_sub_isBigO hφ1 k (l + 1) (k + 1) (l + 1)).sub
      (meshEdgeMid_sub_isBigO hφ1 k l (k + 1) l)).congr_left fun h ↦ by abel
  have hmid_diffY : (fun h ↦ (1 / 2 : ℝ) • (meshNode φ p (k + 1) l h +
        meshNode φ p (k + 1) (l + 1) h) -
      (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p k (l + 1) h)) =O[𝓝 0] id :=
    ((meshEdgeMid_sub_isBigO hφ1 (k + 1) l (k + 1) (l + 1)).sub
      (meshEdgeMid_sub_isBigO hφ1 k l k (l + 1))).congr_left fun h ↦ by abel
  have hv3 : ContDiffAt ℝ 3 v (φ p) := hv.of_le (by norm_num)
  have hleadX := cubic_lead_cancel (mesh_edgeLenX_isBigO hφ1 k l)
    (mesh_edgeLenX_isBigO hφ1 k (l + 1)) (mesh_edgeLenX_diff_isBigO hφ k l)
    (hW_bound (hmid_lim k l (k + 1) l)
      (Eventually.of_forall fun h ↦ norm_meshEdgeNormalX_le_one φ p k l h))
    (edgeTrapLeadingCoeff_diff_isBigO hv3 (hmid_lim k l (k + 1) l)
      (Eventually.of_forall fun h ↦ norm_meshEdgeNormalX_le_one φ p k l h)
      hmid_diffX (mesh_edgeNormalX_diff_isBigO hφ hdet k l))
  have hleadY := cubic_lead_cancel (mesh_edgeLenY_isBigO hφ1 k l)
    (mesh_edgeLenY_isBigO hφ1 (k + 1) l) (mesh_edgeLenY_diff_isBigO hφ k l)
    (hW_bound (hmid_lim k l k (l + 1))
      (Eventually.of_forall fun h ↦ norm_meshEdgeNormalY_le_one φ p k l h))
    (edgeTrapLeadingCoeff_diff_isBigO hv3 (hmid_lim k l k (l + 1))
      (Eventually.of_forall fun h ↦ norm_meshEdgeNormalY_le_one φ p k l h)
      hmid_diffY (mesh_edgeNormalY_diff_isBigO hφ hdet k l))
  refine ((((he0.sub he2).add (he1.sub he3)).sub hleadX).add hleadY).congr_left fun h ↦ ?_
  rw [cellExactAreaFlux_def, cellTrapAreaFlux_def, Fin.sum_univ_four, Fin.sum_univ_four]
  have h01 : (0 : Fin 4) + 1 = 1 := rfl; have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl; have h30 : (3 : Fin 4) + 1 = 0 := rfl
  simp only [h01, h12, h23, h30, meshCell_vertex_zero, meshCell_vertex_one, meshCell_vertex_two,
    meshCell_vertex_three, meshCell_outwardNormal_zero, meshCell_outwardNormal_one,
    meshCell_outwardNormal_two, meshCell_outwardNormal_three]
  have h2 := edgeFlowRate_sub_swap v (meshNode φ p k (l + 1) h)
    (meshNode φ p (k + 1) (l + 1) h) (meshEdgeNormalX φ p k (l + 1) h)
  have h3 := edgeFlowRate_sub_swap v (meshNode φ p k l h)
    (meshNode φ p k (l + 1) h) (meshEdgeNormalY φ p k l h)
  simp only [meshEdgeVecX_def, meshEdgeVecY_def, meshEdgeLenX_def, meshEdgeLenY_def] at *
  linarith

/-- Area lower bound for `meshCell` (`|signedArea| ≥ c * h^2` near `h = 0`) when `φ` is `C^1`
at `p` with `det(Dφ(p)) ≠ 0`. -/
theorem eventually_mul_sq_le_abs_signedArea_meshCell
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 1 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0) (k l : ℤ) :
    ∃ c > 0, ∀ᶠ h in 𝓝 (0 : ℝ),
      c * h ^ 2 ≤ |(meshCell φ p k l h).signedArea stdPlaneOrientation| := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let J : ℝ := (fderiv ℝ φ p e₀) 0 * (fderiv ℝ φ p e₁) 1 -
    (fderiv ℝ φ p e₀) 1 * (fderiv ℝ φ p e₁) 0
  let c : ℝ := |J| / 2
  have hJ_pos : 0 < |J| := abs_pos.mpr hdet
  refine ⟨c, half_pos hJ_pos, ?_⟩
  let q : ℝ → ℝ := fun h ↦
    ((meshTangentAvgX φ p k l h 0 * meshTangentAvgY φ p k l h 1 -
        meshTangentAvgX φ p k l h 1 * meshTangentAvgY φ p k l h 0) +
      (meshTangentAvgX φ p k (l + 1) h 0 * meshTangentAvgY φ p (k + 1) l h 1 -
        meshTangentAvgX φ p k (l + 1) h 1 * meshTangentAvgY φ p (k + 1) l h 0)) / 2
  have hq0 : q 0 = J := by
    simp only [q, J, meshTangentAvgX_zero, meshTangentAvgY_zero, e₀, e₁]; ring
  have hq_cont : ContinuousAt q 0 := by
    have cx : ∀ a b i, ContinuousAt (fun h ↦ meshTangentAvgX φ p a b h i) 0 := fun a b i ↦
      (coordCLM i).continuous.continuousAt.comp
        (continuousAt_meshTangentAvgX_of_contDiffAt_one hφ a b)
    have cy : ∀ a b i, ContinuousAt (fun h ↦ meshTangentAvgY φ p a b h i) 0 := fun a b i ↦
      (coordCLM i).continuous.continuousAt.comp
        (continuousAt_meshTangentAvgY_of_contDiffAt_one hφ a b)
    exact ((((cx k l 0).mul (cy k l 1)).sub ((cx k l 1).mul (cy k l 0))).add
      (((cx k (l + 1) 0).mul (cy (k + 1) l 1)).sub
        ((cx k (l + 1) 1).mul (cy (k + 1) l 0)))).div_const 2
  have hev_q : ∀ᶠ h in 𝓝 (0 : ℝ), c ≤ |q h| := by
    have hlt : c < |q 0| := by rw [hq0]; dsimp [c]; linarith
    exact (hq_cont.abs.tendsto.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
  filter_upwards [hev_q, eventually_meshEdgeVecX_eq_smul_tangentAvgX hφ k l,
    eventually_meshEdgeVecX_eq_smul_tangentAvgX hφ k (l + 1),
    eventually_meshEdgeVecY_eq_smul_tangentAvgY hφ k l,
    eventually_meshEdgeVecY_eq_smul_tangentAvgY hφ (k + 1) l] with h hq hx0 hx1 hy0 hy1
  have harea : (meshCell φ p k l h).signedArea stdPlaneOrientation = h ^ 2 * q h := by
    rw [meshCell_signedArea_eq_cross, hx0, hx1, hy0, hy1]
    simp only [PiLp.smul_apply, smul_eq_mul, q]; ring
  rw [harea, abs_mul, abs_sq, mul_comm (h ^ 2)]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg h)

/-- Main theorem of Appendix A (`(\tau^i_{\mathrm{ref}})_t - (\tau^i)_t = \mathcal{O}(h^2)`,
`main.tex` line 2560): under cell-mass lower bound `c * h^2 ≤ |m_i h|` (`0 < c`), the specific
volume rate error is `O(h^2)` as `h → 0`. -/
theorem specificVolume_rate_error_isBigO
    {φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (k l : ℤ) {m_i : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ h in 𝓝 (0 : ℝ), c * h ^ 2 ≤ |m_i h|) :
    (fun h ↦ cellExactAreaFlux v (meshCell φ p k l h) / m_i h -
        cellTrapAreaFlux v (meshCell φ p k l h) / m_i h) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
  have hflux := cellExactAreaFlux_sub_trap_isBigO hφ hdet hv k l
  obtain ⟨C, hC⟩ := hflux.bound
  let C' : ℝ := max C 0
  refine isBigO_iff.2 ⟨C' / c, ?_⟩
  filter_upwards [hC, hm] with h hflux_h hm_h
  rw [← sub_div, Real.norm_eq_abs, abs_div]
  by_cases hh0 : h = 0
  · subst hh0
    have hnum0 : |cellExactAreaFlux v (meshCell φ p k l 0) -
        cellTrapAreaFlux v (meshCell φ p k l 0)| = 0 := by simpa using hflux_h
    simp [hnum0]
  · have hm_pos : 0 < |m_i h| := lt_of_lt_of_le (mul_pos hc (sq_pos_iff.mpr hh0)) hm_h
    rw [div_le_iff₀ hm_pos]
    have hnum_le : |cellExactAreaFlux v (meshCell φ p k l h) -
        cellTrapAreaFlux v (meshCell φ p k l h)| ≤ C' * h ^ 4 := by
      have hC' : ‖cellExactAreaFlux v (meshCell φ p k l h) -
          cellTrapAreaFlux v (meshCell φ p k l h)‖ ≤ C' * ‖h ^ 4‖ :=
        hflux_h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
      have hev4 : |h| ^ 4 = h ^ 4 := Even.pow_abs (by decide : Even 4) h
      simpa only [Real.norm_eq_abs, abs_pow, hev4] using hC'
    have hmul : C' * h ^ 4 ≤ (C' / c * ‖h ^ 2‖) * |m_i h| := by
      rw [Real.norm_eq_abs, abs_sq]
      calc C' * h ^ 4 = (C' / c) * (c * h ^ 2) * h ^ 2 := by field_simp [hc.ne']
        _ ≤ (C' / c) * |m_i h| * h ^ 2 := by
            have hc' : 0 ≤ C' / c := div_nonneg (le_max_right C 0) hc.le; gcongr
        _ = C' / c * h ^ 2 * |m_i h| := by ring
    exact hnum_le.trans hmul

/-- Constant-density specialization
(`m_i h = ρ₀ * (meshCell φ p k l h).signedArea stdPlaneOrientation`) of
`specificVolume_rate_error_isBigO` with no external mass assumption. -/
theorem specificVolume_rate_error_isBigO_constDensity
    {φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (k l : ℤ) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    (fun h ↦ cellExactAreaFlux v (meshCell φ p k l h) /
          (ρ₀ * (meshCell φ p k l h).signedArea stdPlaneOrientation) -
        cellTrapAreaFlux v (meshCell φ p k l h) /
          (ρ₀ * (meshCell φ p k l h).signedArea stdPlaneOrientation)) =O[𝓝 (0 : ℝ)]
      (· ^ 2) := by
  obtain ⟨c, hc, hm⟩ :=
    eventually_mul_sq_le_abs_signedArea_meshCell (hφ.of_le (by norm_num)) hdet k l
  refine specificVolume_rate_error_isBigO hφ hdet hv k l (c := ρ₀ * c) (mul_pos hρ hc) ?_
  exact hm.mono fun h hh ↦ by
    rw [abs_mul, abs_of_pos hρ]; nlinarith [mul_le_mul_of_nonneg_left hh hρ.le]

/-- Concrete curved smooth global diffeomorphism
`(x, y) ↦ (x + (1/2) sin y, y + (1/2) sin(x + (1/2) sin y))`
providing a non-affine intended-domain witness for Lemma 1 and
`specificVolume_rate_error_isBigO`. -/
def warpDiffeo (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (1 / 2 : ℝ) * Real.sin (x 1),
    x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1))]

theorem warpDiffeo_def (x : EuclideanSpace ℝ (Fin 2)) :
    warpDiffeo x = WithLp.toLp 2 ![x 0 + (1 / 2 : ℝ) * Real.sin (x 1),
      x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1))] := by rfl
@[simp, grind =] theorem warpDiffeo_zero (x : EuclideanSpace ℝ (Fin 2)) :
    warpDiffeo x 0 = x 0 + (1 / 2 : ℝ) * Real.sin (x 1) := by rfl
@[simp, grind =] theorem warpDiffeo_one (x : EuclideanSpace ℝ (Fin 2)) :
    warpDiffeo x 1 = x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1)) := by rfl

/-- `warpDiffeo` is $C^\infty$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_warpDiffeo : ContDiff ℝ ∞ warpDiffeo := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 0 + (1 / 2 : ℝ) * Real.sin (x 1) :=
    (contDiff_coord 0).add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_coord 1)))
  exact contDiff_toLp2 h0
    ((contDiff_coord 1).add (contDiff_const.mul (Real.contDiff_sin.comp h0)))

/-- Global homeomorphism witness `EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)` for
`warpDiffeo`. -/
def warpDiffeoEquiv : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := warpDiffeo
  invFun y := WithLp.toLp 2 ![y 0 - (1 / 2 : ℝ) * Real.sin (y 1 - (1 / 2 : ℝ) * Real.sin (y 0)),
    y 1 - (1 / 2 : ℝ) * Real.sin (y 0)]
  left_inv x := by
    ext i; fin_cases i
    · change warpDiffeo x 0 - 1 / 2 * Real.sin (warpDiffeo x 1 -
        1 / 2 * Real.sin (warpDiffeo x 0)) = x 0
      simp only [warpDiffeo_zero, warpDiffeo_one]; ring_nf
    · change warpDiffeo x 1 - 1 / 2 * Real.sin (warpDiffeo x 0) = x 1
      simp only [warpDiffeo_zero, warpDiffeo_one]; ring
  right_inv y := by
    ext i; fin_cases i
    · change (y 0 - 1 / 2 * Real.sin (y 1 - 1 / 2 * Real.sin (y 0))) +
        1 / 2 * Real.sin (y 1 - 1 / 2 * Real.sin (y 0)) = y 0; ring
    · change (y 1 - 1 / 2 * Real.sin (y 0)) + 1 / 2 * Real.sin ((y 0 -
        1 / 2 * Real.sin (y 1 - 1 / 2 * Real.sin (y 0))) +
        1 / 2 * Real.sin (y 1 - 1 / 2 * Real.sin (y 0))) = y 1; ring_nf
  continuous_toFun := contDiff_warpDiffeo.continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := (coordCLM 0).continuous
    have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := (coordCLM 1).continuous
    have hy1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 1 - (1 / 2 : ℝ) * Real.sin (y 0) :=
      hc1.sub (continuous_const.mul (Real.continuous_sin.comp hc0))
    fin_cases i
    · exact hc0.sub (continuous_const.mul (Real.continuous_sin.comp hy1))
    · exact hy1

/-- Non-degenerate curved witness bundle: `warpDiffeo` satisfies Lemma 1 bounds and the $O(h^2)$
constant-density specific volume rate theorem at `p = 0` for `(x, y) ↦ (x^2, 0)`. -/
theorem warpDiffeo_mesh_geo_witness (k l : ℤ) :
    meshEdgeLenX warpDiffeo 0 k l =O[𝓝 (0 : ℝ)] id ∧
    (fun h ↦ meshEdgeLenX warpDiffeo 0 k (l + 1) h -
        meshEdgeLenX warpDiffeo 0 k l h) =O[𝓝 (0 : ℝ)] (· ^ 2) ∧
    (fun h ↦ meshEdgeNormalX warpDiffeo 0 k (l + 1) h -
        meshEdgeNormalX warpDiffeo 0 k l h) =O[𝓝 (0 : ℝ)] id ∧
    (fun h ↦ cellExactAreaFlux (fun x ↦ WithLp.toLp 2 ![x 0 ^ 2, 0])
          (meshCell warpDiffeo 0 k l h) /
            (meshCell warpDiffeo 0 k l h).signedArea stdPlaneOrientation -
        cellTrapAreaFlux (fun x ↦ WithLp.toLp 2 ![x 0 ^ 2, 0])
          (meshCell warpDiffeo 0 k l h) /
            (meshCell warpDiffeo 0 k l h).signedArea stdPlaneOrientation) =O[𝓝 (0 : ℝ)]
      (· ^ 2) := by
  have hφ : ContDiffAt ℝ 2 warpDiffeo 0 := (contDiff_warpDiffeo.of_le (by simp)).contDiffAt
  let d0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (coordCLM 0) + (1 / 2 : ℝ) • (coordCLM 1)
  let d1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (coordCLM 1) + (1 / 2 : ℝ) • d0
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + (1 / 2 : ℝ) * Real.sin (x 1))
      d0 0 := by
    have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (coordCLM 1 x))
        (Real.cos (coordCLM 1 0) • (coordCLM 1)) 0 :=
      (Real.hasDerivAt_sin (coordCLM 1 0)).comp_hasFDerivAt 0 (coordCLM 1).hasFDerivAt
    have hs' := hs.const_mul (1 / 2 : ℝ)
    simpa [d0, coordCLM_apply] using (coordCLM 0).hasFDerivAt.fun_add hs'
  have hv_map : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1))) d1 0 := by
    have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1)))
        (Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0 +
          (1 / 2 : ℝ) * Real.sin ((0 : EuclideanSpace ℝ (Fin 2)) 1)) • d0) 0 :=
      (Real.hasDerivAt_sin _).comp_hasFDerivAt 0 hu
    simpa [d1, coordCLM_apply] using (coordCLM 1).hasFDerivAt.fun_add (hs.const_mul (1 / 2 : ℝ))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ if i = 0 then d0 else d1)
  have hL : HasFDerivAt warpDiffeo L 0 := by
    have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ![x 0 + (1 / 2 : ℝ) * Real.sin (x 1),
          x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1))])
        (ContinuousLinearMap.pi fun i ↦ if i = 0 then d0 else d1) 0 :=
      hasFDerivAt_pi.2 fun i ↦ by fin_cases i <;> [exact hu; exact hv_map]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp 0 hpi
  have hdet : (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 0 1)) 0 *
      (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 0 1)) 1 *
      (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 1 1)) 0 ≠ 0 := by
    rw [hL.fderiv]
    simp only [L, d0, d1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, WithLp.ofLp_toLp,
      EuclideanSpace.single]
    norm_num
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0 ^ 2, 0]
  have hv4 : ContDiffAt ℝ 4 v (warpDiffeo 0) :=
    ((contDiff_toLp2 ((contDiff_coord 0).pow 2) contDiff_const).of_le (by simp)).contDiffAt
  have hcd := specificVolume_rate_error_isBigO_constDensity hφ hdet hv4 k l (ρ₀ := 1) one_pos
  simp only [one_mul] at hcd
  exact ⟨mesh_edgeLenX_isBigO (hφ.of_le (by norm_num)) k l,
    mesh_edgeLenX_diff_isBigO hφ k l, mesh_edgeNormalX_diff_isBigO hφ hdet k l, hcd⟩

/-- Sharpness witness for `specificVolume_rate_error_isBigO` (`O(h^2)` cannot be improved to
`o(h^2)`): on `φ = id`, cell `(0, 0)`, and cubic velocity `v(x, y) = (0, x^2 * y)`,
`(cellExactAreaFlux v c - cellTrapAreaFlux v c) / c.signedArea stdPlaneOrientation =
-(1 / 6) * h^2` for all `h > 0`. -/
theorem specificVolume_order_two_sharp {h : ℝ} (hh : 0 < h) :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![0, x 0 ^ 2 * x 1]
    let c := meshCell id 0 0 0 h
    cellExactAreaFlux v c / c.signedArea stdPlaneOrientation -
        cellTrapAreaFlux v c / c.signedArea stdPlaneOrientation =
      -(1 / 6 : ℝ) * h ^ 2 := by
  intro v c
  have hnode : ∀ a b : ℤ, meshNode id 0 a b h = WithLp.toLp 2 ![(a : ℝ) * h, (b : ℝ) * h] := by
    intro a b; ext i; fin_cases i <;> simp [meshNode_def, EuclideanSpace.single]
  have hnorm_x : ∀ a : ℝ, ‖WithLp.toLp 2 ![a, (0 : ℝ)]‖ = |a| := fun a ↦ by
    have hsq : ‖WithLp.toLp 2 ![a, (0 : ℝ)]‖ ^ 2 = |a| ^ 2 := by simp [norm_sq_e2, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, (0 : ℝ)]), abs_nonneg a]
  have hnorm_y : ∀ a : ℝ, ‖WithLp.toLp 2 ![(0 : ℝ), a]‖ = |a| := fun a ↦ by
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), a]‖ ^ 2 = |a| ^ 2 := by simp [norm_sq_e2, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), a]), abs_nonneg a]
  have hsub2 : ∀ a₀ a₁ b₀ b₁ : ℝ,
      WithLp.toLp 2 ![a₀, a₁] - WithLp.toLp 2 ![b₀, b₁] = WithLp.toLp 2 ![a₀ - b₀, a₁ - b₁] := by
    intro a₀ a₁ b₀ b₁; ext i; fin_cases i <;> simp
  have hn0 : meshEdgeNormalX id 0 0 0 h = WithLp.toLp 2 ![0, -1] := by
    rw [meshEdgeNormalX_def, meshEdgeLenX_def, meshEdgeVecX_def, hnode, hnode, hsub2]
    simp only [Int.cast_one, Int.cast_zero, zero_add, one_mul, zero_mul, sub_zero]
    rw [hnorm_x h, abs_of_pos hh, rotNeg90_def]; ext i; fin_cases i <;> simp [hh.ne']
  have hn1 : meshEdgeNormalY id 0 1 0 h = WithLp.toLp 2 ![1, 0] := by
    rw [meshEdgeNormalY_def, meshEdgeLenY_def, meshEdgeVecY_def, hnode, hnode, hsub2]
    simp only [Int.cast_one, Int.cast_zero, zero_add, one_mul, zero_mul, sub_self, sub_zero]
    rw [hnorm_y h, abs_of_pos hh, rotNeg90_def]; ext i; fin_cases i <;> simp [hh.ne']
  have hn2 : meshEdgeNormalX id 0 0 1 h = WithLp.toLp 2 ![0, -1] := by
    rw [meshEdgeNormalX_def, meshEdgeLenX_def, meshEdgeVecX_def, hnode, hnode, hsub2]
    simp only [Int.cast_one, Int.cast_zero, zero_add, one_mul, zero_mul, sub_zero, sub_self]
    rw [hnorm_x h, abs_of_pos hh, rotNeg90_def]; ext i; fin_cases i <;> simp [hh.ne']
  have hn3 : meshEdgeNormalY id 0 0 0 h = WithLp.toLp 2 ![1, 0] := by
    rw [meshEdgeNormalY_def, meshEdgeLenY_def, meshEdgeVecY_def, hnode, hnode, hsub2]
    simp only [Int.cast_one, Int.cast_zero, zero_add, one_mul, zero_mul, sub_zero]
    rw [hnorm_y h, abs_of_pos hh, rotNeg90_def]; ext i; fin_cases i <;> simp [hh.ne']
  have harea : c.signedArea stdPlaneOrientation = h ^ 2 := by
    rw [meshCell_signedArea_eq_cross]
    simp only [meshEdgeVecX_def, meshEdgeVecY_def, hnode, PiLp.sub_apply, Int.cast_one,
      Int.cast_zero, zero_add, one_mul, zero_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hflux_diff : cellExactAreaFlux v c - cellTrapAreaFlux v c = -(1 / 6 : ℝ) * h ^ 4 := by
    rw [cellExactAreaFlux_def, cellTrapAreaFlux_def, Fin.sum_univ_four, Fin.sum_univ_four]
    change edgeFlowRateExact v (c 0) (c 1) (quadOutwardNormal c 0) +
        edgeFlowRateExact v (c 1) (c 2) (quadOutwardNormal c 1) +
        edgeFlowRateExact v (c 2) (c 3) (quadOutwardNormal c 2) +
        edgeFlowRateExact v (c 3) (c 0) (quadOutwardNormal c 3) -
      (edgeFlowRateTrap v (c 0) (c 1) (quadOutwardNormal c 0) +
        edgeFlowRateTrap v (c 1) (c 2) (quadOutwardNormal c 1) +
        edgeFlowRateTrap v (c 2) (c 3) (quadOutwardNormal c 2) +
        edgeFlowRateTrap v (c 3) (c 0) (quadOutwardNormal c 3)) = -(1 / 6 : ℝ) * h ^ 4
    simp only [c, meshCell_vertex_zero, meshCell_vertex_one, meshCell_vertex_two,
      meshCell_vertex_three, meshCell_outwardNormal_zero, meshCell_outwardNormal_one,
      meshCell_outwardNormal_two, meshCell_outwardNormal_three, hnode, hn0, hn1, hn2, hn3,
      Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]
    simp only [edgeFlowRateExact_def, edgeFlowRateTrap_def, hsub2, sub_zero, zero_sub, sub_self,
      hnorm_x h, hnorm_x (-h), hnorm_y h, hnorm_y (-h), abs_neg, abs_of_pos hh]
    have hi0 : ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • WithLp.toLp 2 ![0, 0] +
        s • WithLp.toLp 2 ![h, 0])) (WithLp.toLp 2 ![0, -1]) = 0 := by
      rw [show (fun s : ℝ ↦ inner ℝ (v ((1 - s) • WithLp.toLp 2 ![0, 0] +
          s • WithLp.toLp 2 ![h, 0])) (WithLp.toLp 2 ![0, -1])) = fun _ ↦ (0 : ℝ) from by
        ext s; simp [v, inner_e2], intervalIntegral.integral_zero]
    have hi1 : ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • WithLp.toLp 2 ![h, 0] +
        s • WithLp.toLp 2 ![h, h])) (WithLp.toLp 2 ![1, 0]) = 0 := by
      rw [show (fun s : ℝ ↦ inner ℝ (v ((1 - s) • WithLp.toLp 2 ![h, 0] +
          s • WithLp.toLp 2 ![h, h])) (WithLp.toLp 2 ![1, 0])) = fun _ ↦ (0 : ℝ) from by
        ext s; simp [v, inner_e2], intervalIntegral.integral_zero]
    have hi2 : ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • WithLp.toLp 2 ![h, h] +
        s • WithLp.toLp 2 ![0, h])) (-WithLp.toLp 2 ![0, -1]) = h ^ 3 / 3 := by
      have heq : (fun s : ℝ ↦ inner ℝ (v ((1 - s) • WithLp.toLp 2 ![h, h] +
          s • WithLp.toLp 2 ![0, h])) (-WithLp.toLp 2 ![0, -1])) =
          fun s ↦ h ^ 3 * (1 - s) ^ 2 := by
        ext s; simp only [v, inner_e2, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2) (a := (0 : ℝ))
        (b := 1) 1
      have hpow : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
      simp only [sub_zero, sub_self] at hcomp
      rw [hcomp, hpow]; ring
    have hi3 : ∫ s in (0 : ℝ)..1, inner ℝ (v ((1 - s) • WithLp.toLp 2 ![0, h] +
        s • WithLp.toLp 2 ![0, 0])) (-WithLp.toLp 2 ![1, 0]) = 0 := by
      rw [show (fun s : ℝ ↦ inner ℝ (v ((1 - s) • WithLp.toLp 2 ![0, h] +
          s • WithLp.toLp 2 ![0, 0])) (-WithLp.toLp 2 ![1, 0])) = fun _ ↦ (0 : ℝ) from by
        ext s; simp [v, inner_e2], intervalIntegral.integral_zero]
    rw [hi0, hi1, hi2, hi3]
    simp only [v, inner_e2, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [← sub_div, hflux_diff, harea]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  field_simp [hh2]

/-- Counterexample showing that `m_i = O(h^2)` (`main.tex` line 2558) without a lower bound
`c * h^2 ≤ |m_i h|` (`0 < c`) is insufficient for `specificVolume_rate_error_isBigO`: taking
`m_i h = h^3` on the unit square cell `meshCell id 0 0 0 h` with `v(x, y) = (0, x^2 * y)` gives
`m_i = O(h^2)` yet `(cellExactAreaFlux - cellTrapAreaFlux) / m_i` is not `O(h^2)`. -/
theorem not_isBigO_specificVolume_rate_error_of_isBigO_mass :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![0, x 0 ^ 2 * x 1]
    let m_i : ℝ → ℝ := fun h ↦ h ^ 3
    m_i =O[𝓝 (0 : ℝ)] (· ^ 2) ∧
      ¬ (fun h ↦ cellExactAreaFlux v (meshCell id 0 0 0 h) / m_i h -
          cellTrapAreaFlux v (meshCell id 0 0 0 h) / m_i h) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
  intro v m_i
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [m_i, Real.norm_eq_abs, abs_pow, one_mul]
    calc |h| ^ 3 = |h| * |h| ^ 2 := by ring
      _ ≤ 1 * |h| ^ 2 := mul_le_mul_of_nonneg_right hh.le (sq_nonneg _)
      _ = |h| ^ 2 := one_mul _
  · intro hO
    obtain ⟨C, hC⟩ := hO.bound
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
    let h : ℝ := min (δ / 2) (1 / (6 * max C 1 + 1))
    have hpos : 0 < h := lt_min (half_pos hδ) (by positivity)
    have hmem : dist h 0 < δ := by
      rw [dist_zero_right, Real.norm_of_nonneg hpos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hbound := hball hmem
    have harea : (meshCell id 0 0 0 h).signedArea stdPlaneOrientation = h ^ 2 := by
      rw [meshCell_signedArea_eq_cross]
      have hnode : ∀ a b : ℤ,
          meshNode id 0 a b h = WithLp.toLp 2 ![(a : ℝ) * h, (b : ℝ) * h] := fun a b ↦ by
        ext i; fin_cases i <;> simp [meshNode_def, EuclideanSpace.single]
      simp only [meshEdgeVecX_def, meshEdgeVecY_def, hnode, PiLp.sub_apply, Int.cast_one,
        Int.cast_zero, zero_add, one_mul, zero_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hsharp := specificVolume_order_two_sharp hpos
    dsimp only at hsharp
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have hflux_diff :
        cellExactAreaFlux v (meshCell id 0 0 0 h) -
          cellTrapAreaFlux v (meshCell id 0 0 0 h) = -(1 / 6 : ℝ) * h ^ 4 := by
      rw [← sub_div, harea] at hsharp
      calc cellExactAreaFlux v (meshCell id 0 0 0 h) -
            cellTrapAreaFlux v (meshCell id 0 0 0 h)
          = ((cellExactAreaFlux v (meshCell id 0 0 0 h) -
              cellTrapAreaFlux v (meshCell id 0 0 0 h)) / h ^ 2) * h ^ 2 := by
            field_simp [hh2]
        _ = (-(1 / 6 : ℝ) * h ^ 2) * h ^ 2 := by rw [hsharp]
        _ = -(1 / 6 : ℝ) * h ^ 4 := by ring
    have heval : cellExactAreaFlux v (meshCell id 0 0 0 h) / m_i h -
        cellTrapAreaFlux v (meshCell id 0 0 0 h) / m_i h = -(1 / 6 : ℝ) * h := by
      rw [← sub_div, hflux_diff]
      dsimp [m_i]
      have hh3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hpos.ne'
      field_simp [hh3]
    rw [heval, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_pos hpos, Real.norm_eq_abs, abs_pow, abs_of_pos hpos] at hbound
    have hle : (1 / 6 : ℝ) ≤ C * h := by
      nlinarith
    have hC_pos : C ≤ max C 1 := le_max_left C 1
    have hh_le : h ≤ 1 / (6 * max C 1 + 1) := min_le_right _ _
    have hmul : C * h ≤ max C 1 * (1 / (6 * max C 1 + 1)) := by
      have hm1 : C * h ≤ max C 1 * h := mul_le_mul_of_nonneg_right hC_pos hpos.le
      have hm2 : max C 1 * h ≤ max C 1 * (1 / (6 * max C 1 + 1)) :=
        mul_le_mul_of_nonneg_left hh_le (le_trans zero_le_one (le_max_right C 1))
      exact hm1.trans hm2
    have hlt : max C 1 * (1 / (6 * max C 1 + 1)) < 1 / 6 := by
      have hm_nn : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1)
      have hd_pos : 0 < 6 * max C 1 + 1 := by positivity
      rw [mul_one_div, div_lt_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    linarith

end SpecificVolumeAccuracy

end LagrangianMCV

end Papers.arxiv_2605_04660

end
