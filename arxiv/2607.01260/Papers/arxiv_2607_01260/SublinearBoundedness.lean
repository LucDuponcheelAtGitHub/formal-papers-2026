module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehvish Sultan, Amjad Husssain, Babar
   Sultan, Tariq Mahmood, "Atomic decomposition of anisotropic Herz-Amalgam spaces and
   boundedness of sublinear operators", arXiv:2607.01260, https://arxiv.org/abs/2607.01260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01260.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Papers.arxiv_2607_01260.BallEstimates
import Papers.arxiv_2607_01260.AtomicDecomposition

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Boundedness of Sublinear Operators on Anisotropic Herz-Amalgam Spaces

This module formalizes Section 4 (`Theorem 4.1`) of Sultan et al. (`arXiv:2607.01260`), proving
that a sublinear operator $T$ bounded on $(L^p_w, L^q_v)_t(E)$ and satisfying the off-support
anisotropic kernel decay estimate $\|T g(x)\| \le C_0 \int_E \|g(y)\| \rho(x - y)^{-1}\,d\mu(y)$
for $x \notin \overline{\mathrm{supp}\, g}$ extends boundedly to $\dot{K}(L^p_w, L^q_v)_t(E)$ for
$1 < p, q < \infty$, $0 < r < \infty$, and $0 < \alpha < 1/q'$.

## Main declarations

* `Papers.arxiv_2607_01260.closure_ellipsoid_subset_ball_doublingStep`,
  `Papers.arxiv_2607_01260.closure_ball_subset_ball`,
  `Papers.arxiv_2607_01260.notMem_closure_ball_of_mem_shell`,
  `Papers.arxiv_2607_01260.notMem_closure_support_of_mem_shell`,
  `Papers.arxiv_2607_01260.hasCompactSupport_of_support_subset_ball`: geometric separation
  between anisotropic dilation balls $B_j$ ($j \le k - w - 1$) and shells $A_k$, and compactness
  of closed supports inside $B_j$.
* `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_shell_op_le_offDiag`,
  `Papers.arxiv_2607_01260.eWeightedAmalgamNorm_indicator_shell_op_le_diag`: off-diagonal
  ($I_1$) and diagonal/upper-scale ($I_2$) shell estimates for central blocks.
* `Papers.arxiv_2607_01260.eAnisoHerzAmalgamNorm_op_le`,
  `Papers.arxiv_2607_01260.anisoHerzAmalgamNorm_op_le`,
  `Papers.arxiv_2607_01260.memAnisoHerzAmalgam_op_of_memAnisoHerzAmalgam`: Theorem 4.1 in
  both exponent regimes $0 < r \le 1$ and $1 < r < \infty$.
* `Papers.arxiv_2607_01260.exists_joint_witness_sublinear_boundedness`: concrete
  unconditional non-degenerate joint-hypothesis witness on $(\mathbb{R}^2, \mathrm{Leb})$.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

public section

namespace Papers.arxiv_2607_01260

/-! ### 1. Geometric Separation and Compact Support on Anisotropic Balls -/

section GeometricSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closure of the unit ellipsoid `A.ellipsoid` is contained in `A.ball A.doublingStep`. -/
theorem closure_ellipsoid_subset_ball_doublingStep (A : ExpansiveDilation E) :
    closure A.ellipsoid ⊆ A.ball (A.doublingStep : ℤ) := by
  intro z hz
  have h0_ell : (0 : E) ∈ A.ellipsoid := by simpa [A.ball_zero] using A.zero_mem_ball 0
  let V : Set E := (fun x : E ↦ x - z) ⁻¹' A.ellipsoid
  have hzV : z ∈ V := by change z - z ∈ A.ellipsoid; simpa [sub_self] using h0_ell
  obtain ⟨v, hvV, _⟩ :=
    mem_closure_iff.mp hz V (A.isOpen_ellipsoid.preimage (continuous_sub_right z)) hzV
  have hv0 : v ∈ A.ball 0 := by rwa [A.ball_zero]
  have hu0 : v - z ∈ A.ball 0 := by rwa [A.ball_zero]
  simpa [sub_eq_add_neg, add_assoc] using A.ball_add_subset 0 hv0 (A.ball_symmetric 0 hu0)

/-- For every scale `j : ℤ`, `closure (A.ball j) ⊆ A.ball (j + A.doublingStep)`. -/
theorem closure_ball_subset_ball (A : ExpansiveDilation E) (j : ℤ) :
    closure (A.ball j) ⊆ A.ball (j + (A.doublingStep : ℤ)) := by
  let L : E ≃ₜ E := (A.toLinearEquiv ^ j).toContinuousLinearEquiv.toHomeomorph
  rw [A.ball_def j]
  change closure (L '' A.ellipsoid) ⊆ A.ball (j + (A.doublingStep : ℤ))
  rw [← L.image_closure A.ellipsoid]
  rintro _ ⟨z, hz, rfl⟩
  have hz_ball := closure_ellipsoid_subset_ball_doublingStep A hz
  rw [ExpansiveDilation.ball_def] at hz_ball ⊢
  obtain ⟨y, hy, rfl⟩ := hz_ball
  refine ⟨y, hy, ?_⟩
  change (A.toLinearEquiv ^ (j + (A.doublingStep : ℤ))) y =
    (A.toLinearEquiv ^ j) ((A.toLinearEquiv ^ (A.doublingStep : ℤ)) y)
  rw [zpow_add, mul_apply_eq_comp]

/-- If `j ≤ k - A.doublingStep - 1` and `x ∈ A.shell k`, then `x ∉ closure (A.ball j)`. -/
theorem notMem_closure_ball_of_mem_shell {A : ExpansiveDilation E} {j k : ℤ}
    (hjk : j ≤ k - (A.doublingStep : ℤ) - 1) {x : E} (hx : x ∈ A.shell k) :
    x ∉ closure (A.ball j) := fun hx_cl ↦
  (A.mem_shell_iff.mp hx).2
    (A.ball_subset_ball_of_le (by omega) (closure_ball_subset_ball A j hx_cl))

/-- If `Function.support b ⊆ A.ball j`, `j ≤ k - A.doublingStep - 1`, and `x ∈ A.shell k`, then
`x ∉ closure (Function.support b)`. -/
theorem notMem_closure_support_of_mem_shell {F : Type*} [Zero F] {A : ExpansiveDilation E}
    {b : E → F} {j k : ℤ} (hb_supp : Function.support b ⊆ A.ball j)
    (hjk : j ≤ k - (A.doublingStep : ℤ) - 1) {x : E} (hx : x ∈ A.shell k) :
    x ∉ closure (Function.support b) :=
  fun hx_cl ↦ notMem_closure_ball_of_mem_shell hjk hx (closure_mono hb_supp hx_cl)

/-- Any function whose support is contained in `A.ball j` has compact support in
finite-dimensional `E`. -/
theorem hasCompactSupport_of_support_subset_ball {F : Type*} [Zero F] {A : ExpansiveDilation E}
    {b : E → F} {j : ℤ} (hb_supp : Function.support b ⊆ A.ball j) :
    HasCompactSupport b := by
  rw [HasCompactSupport, tsupport]
  have hcl_sub : closure (Function.support b) ⊆ A.ball (j + (A.doublingStep : ℤ)) :=
    (closure_mono hb_supp).trans (closure_ball_subset_ball A j)
  have hball_bdd : Bornology.IsBounded (A.ball (j + (A.doublingStep : ℤ))) := by
    rw [ExpansiveDilation.ball_def]
    let f : E →L[ℝ] E :=
      ((A.toLinearEquiv ^ (j + (A.doublingStep : ℤ))).toContinuousLinearEquiv : E →L[ℝ] E)
    exact f.lipschitzWith.isBounded_image A.isBounded_ellipsoid
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (hball_bdd.subset hcl_sub)

end GeometricSeparation

/-! ### 2. Off-Diagonal and Diagonal Shell Estimates for Central Blocks -/

section ShellOperatorEstimates

/-- Off-diagonal shell estimate (`I₁` term, `j ≤ k - A.doublingStep - 1`): for a central
`(α, (L^p_w, L^q_v)_t)`-block `b` supported in `B_j`, the weighted amalgam norm of
`(T b) χ_{A_k}` is bounded by `C_off * b^{(j - k) / q'} * b^{-j α}`. -/
theorem eWeightedAmalgamNorm_indicator_shell_op_le_offDiag {E F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedAddCommGroup F']
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x ≠ ∞)
    {p p' q q' : ℝ≥0∞} [hpq : p.HolderConjugate p'] [hqq : q.HolderConjugate q']
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    {t : ℝ} {x₀ : E} (hball : ∀ x : E, μ (Metric.ball x t) = μ (Metric.ball x₀ t))
    (hball_pos : 0 < μ (Metric.ball x₀ t)) (hball_top : μ (Metric.ball x₀ t) ≠ ∞)
    {C_w : ℝ≥0}
    (hAp : ∀ x : E,
      (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
        (μ.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^ (1 / p'.toReal) ≤
          C_w * μ (Metric.ball x₀ t))
    {C₁ C₂ : ℝ≥0}
    (hnorm_ball : ∀ l : ℤ,
      eWeightedAmalgamNorm μ w v p q t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
        C₁ * ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)))
    (hnorm_dual_ball : ∀ l : ℤ,
      eWeightedAmalgamNorm μ (fun y ↦ w y ^ (1 - p'.toReal))
        (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
        C₂ * ENNReal.ofReal (A.base ^ ((l : ℝ) / q'.toReal)))
    {T : (E → F) → (E → F')} {C₀ : ℝ≥0} (hdecay : HasAnisoKernelDecay A μ w v p q t T C₀)
    {α : ℝ} {j k : ℤ} (hjk : j ≤ k - (A.doublingStep : ℤ) - 1)
    {b : E → F} (hb : IsCentralBlock A μ w v α p q t j b)
    (hb_meas_op : AEStronglyMeasurable (T b) μ) :
    let c_ker := A.base ^ (-(A.doublingStep : ℤ)) * (1 - 1 / A.base) * A.base ^ (-1 : ℤ)
    let C_off : ℝ≥0 := C₀ * Real.toNNReal c_ker⁻¹ * C_w * C₁ * C₂
    eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T b)) ≤
      (C_off : ℝ≥0∞) * ENNReal.ofReal (A.base ^ (((j - k : ℤ) : ℝ) / q'.toReal)) *
        ENNReal.ofReal (A.base ^ (-(j : ℝ) * α)) := by
  dsimp only
  have hb_meas : AEStronglyMeasurable b μ :=
    aestronglyMeasurable_of_withDensity_pos hw hw_pos hb.1
  have hb_amalg : MemWeightedAmalgam μ w v p q t b :=
    ⟨hb.1, hb.2.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hb_comp : HasCompactSupport b := hasCompactSupport_of_support_subset_ball hb.2.1
  let c_ker : ℝ := A.base ^ (-(A.doublingStep : ℤ)) * (1 - 1 / A.base) * A.base ^ (-1 : ℤ)
  have hc_ker_pos : 0 < c_ker :=
    mul_pos (mul_pos (zpow_pos A.base_pos _)
      (sub_pos.mpr ((div_lt_one A.base_pos).mpr A.one_lt_base))) (zpow_pos A.base_pos _)
  let w' : E → ℝ≥0∞ := fun y ↦ w y ^ (1 - p'.toReal)
  let v' : E → ℝ≥0∞ := fun y ↦ v y ^ (1 - q'.toReal)
  let N'_j : ℝ≥0∞ :=
    eWeightedAmalgamNorm μ w' v' p' q' t ((A.ball j).indicator (fun _ ↦ (1 : ℝ≥0∞)))
  let M : ℝ≥0∞ :=
    (C₀ : ℝ≥0∞) * ENNReal.ofReal c_ker⁻¹ * ENNReal.ofReal (A.base ^ (-k)) *
      (C_w : ℝ≥0∞) * eWeightedAmalgamNorm μ w v p q t b * N'_j
  have hM_top : M ≠ ∞ := by
    have hN'_top : N'_j ≠ ∞ :=
      ((hnorm_dual_ball j).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) (hb.2.2.trans_lt ENNReal.ofReal_lt_top).ne)
      hN'_top
  have hpt_shell : ∀ x ∈ A.shell k, ‖T b x‖ₑ ≤ M := by
    intro x hx
    have hint_eq :
        (∫⁻ y, ‖b y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ∂μ) =
          ∫⁻ y in A.ball j, ‖b y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ∂μ := by
      rw [← lintegral_indicator (A.measurableSet_ball j)]
      congr 1; ext y; by_cases hy : y ∈ A.ball j
      · simp [hy]
      · simp [hy, Function.notMem_support.mp fun h ↦ hy (hb.2.1 h)]
    have hsub_le : ∀ y ∈ A.ball j,
        ‖b y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ≤
          ENNReal.ofReal c_ker⁻¹ * ENNReal.ofReal (A.base ^ (-k)) * ‖b y‖ₑ := by
      intro y hy
      have hq := A.quasiNorm_sub_ge hjk hx hy
      rw [A.quasiNorm_mem_shell hx] at hq
      have hbk1 : A.base ^ (k - 1) = A.base ^ (-1 : ℤ) * A.base ^ k := by
        rw [sub_eq_add_neg, zpow_add₀ A.base_pos.ne', mul_comm]
      have hlow : c_ker * A.base ^ k ≤ A.quasiNorm (x - y) := by
        calc c_ker * A.base ^ k =
              A.base ^ (-(A.doublingStep : ℤ)) * (1 - 1 / A.base) *
                (A.base ^ (-1 : ℤ) * A.base ^ k) := by dsimp only [c_ker]; ring
          _ ≤ A.quasiNorm (x - y) := by rwa [← hbk1]
      calc ‖b y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y))
          ≤ ‖b y‖ₑ / ENNReal.ofReal (c_ker * A.base ^ k) :=
            ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hlow) _
        _ = (ENNReal.ofReal (c_ker * A.base ^ k))⁻¹ * ‖b y‖ₑ := by rw [div_eq_mul_inv, mul_comm]
        _ = ENNReal.ofReal c_ker⁻¹ * ENNReal.ofReal (A.base ^ (-k)) * ‖b y‖ₑ := by
            rw [ENNReal.ofReal_mul hc_ker_pos.le,
              ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc_ker_pos).ne')
                (Or.inl ENNReal.ofReal_ne_top),
              ← ENNReal.ofReal_inv_of_pos hc_ker_pos, zpow_neg,
              ← ENNReal.ofReal_inv_of_pos (zpow_pos A.base_pos k)]
    have hint_bound :
        (∫⁻ y in A.ball j, ‖b y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ∂μ) ≤
          ENNReal.ofReal c_ker⁻¹ * ENNReal.ofReal (A.base ^ (-k)) *
            ∫⁻ y in A.ball j, ‖b y‖ₑ ∂μ :=
      (setLIntegral_mono' (A.measurableSet_ball j) hsub_le).trans_eq
        (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    have hholder := setLIntegral_enorm_le_eWeightedAmalgamNorm (p' := p') (q' := q')
      hw hv hw_pos hw_top hv_pos hv_top hp hp_top hq hq_top hball hball_pos hball_top
      ENNReal.coe_ne_top hAp (A.measurableSet_ball j) hb_meas
    calc ‖T b x‖ₑ ≤ (C₀ : ℝ≥0∞) * ∫⁻ y, ‖b y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ∂μ :=
          hdecay b hb_amalg hb_comp x (notMem_closure_support_of_mem_shell hb.2.1 hjk hx)
      _ ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal c_ker⁻¹ * ENNReal.ofReal (A.base ^ (-k)) *
            ((C_w : ℝ≥0∞) * eWeightedAmalgamNorm μ w v p q t b * N'_j)) := by
          rw [hint_eq]; exact mul_le_mul_right (hint_bound.trans (mul_le_mul_right hholder _)) _
      _ = M := by dsimp only [M]; ring
  have hmono :
      eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T b)) ≤
        eWeightedAmalgamNorm μ w v p q t
          (M.toNNReal • (A.shell k).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    refine eWeightedAmalgamNorm_mono_ae hw v (hb_meas_op.indicator (A.measurableSet_shell k)) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ A.shell k
    · simp only [hx, indicator_of_mem, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one,
        eNorm_eq_self, ENNReal.coe_toNNReal hM_top]
      exact hpt_shell x hx
    · simp [hx]
  have hnorm_ind :
      eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T b)) ≤
        M * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    refine hmono.trans ?_
    rw [eWeightedAmalgamNorm_const_smul_nnreal, NNReal.eNorm_eq_coe, ENNReal.coe_toNNReal hM_top]
  have hprod := anisoBall_dual_norm_product_le_rpow A μ w v w' v' hq t j k
    (hnorm_ball k) (hnorm_dual_ball j)
  calc eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T b))
      ≤ M * eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
        hnorm_ind.trans
          (mul_le_mul_right (eWeightedAmalgamNorm_indicator_shell_le A hw v p q k t) M)
    _ = ((C₀ : ℝ≥0∞) * ENNReal.ofReal c_ker⁻¹ * (C_w : ℝ≥0∞) *
          eWeightedAmalgamNorm μ w v p q t b) *
          (ENNReal.ofReal (A.base ^ (-k)) * N'_j *
            eWeightedAmalgamNorm μ w v p q t ((A.ball k).indicator (fun _ ↦ (1 : ℝ≥0∞)))) := by
        dsimp only [M]; ring
    _ ≤ ((C₀ : ℝ≥0∞) * ENNReal.ofReal c_ker⁻¹ * (C_w : ℝ≥0∞) *
          ENNReal.ofReal (A.base ^ (-(j : ℝ) * α))) *
          ((C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) *
            ENNReal.ofReal (A.base ^ (((j - k : ℤ) : ℝ) / q'.toReal))) := by
        refine mul_le_mul' (mul_le_mul_right hb.2.2 _) ?_
        simpa only [N'_j, w', v', Int.cast_sub] using hprod
    _ = ((C₀ * Real.toNNReal c_ker⁻¹ * C_w * C₁ * C₂ : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (A.base ^ (((j - k : ℤ) : ℝ) / q'.toReal)) *
          ENNReal.ofReal (A.base ^ (-(j : ℝ) * α)) := by
        have hcker : ENNReal.ofReal c_ker⁻¹ = (Real.toNNReal c_ker⁻¹ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hc_ker_pos.le),
            Real.toNNReal_of_nonneg (inv_nonneg.mpr hc_ker_pos.le)]
        rw [hcker]
        push_cast
        ring

/-- Diagonal and upper-scale shell estimate (`I₂` term, `k - A.doublingStep ≤ j`): by weighted
amalgam boundedness of `T`, the weighted amalgam norm of `(T b) χ_{A_k}` is bounded by
`C_T * b^{-j α}`. -/
theorem eWeightedAmalgamNorm_indicator_shell_op_le_diag {E F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedAddCommGroup F']
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) {p q : ℝ≥0∞} {t : ℝ}
    {T : (E → F) → (E → F')} {C_T : ℝ≥0} (hbdd : IsAmalgamBounded μ w v p q t T C_T)
    {α : ℝ} (j k : ℤ) {b : E → F} (hb : IsCentralBlock A μ w v α p q t j b) :
    eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T b)) ≤
      (C_T : ℝ≥0∞) * ENNReal.ofReal (A.base ^ (-(j : ℝ) * α)) := by
  obtain ⟨hTb_meas_w, hTb_norm⟩ := hbdd b ⟨hb.1, hb.2.2.trans_lt ENNReal.ofReal_lt_top⟩
  have hTb_meas : AEStronglyMeasurable (T b) μ :=
    aestronglyMeasurable_of_withDensity_pos hw hw_pos hTb_meas_w
  calc eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T b))
      ≤ eWeightedAmalgamNorm μ w v p q t (T b) :=
        eWeightedAmalgamNorm_mono_ae hw v (hTb_meas.indicator (A.measurableSet_shell k))
          (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A.shell k <;> simp [hx])
    _ ≤ (C_T : ℝ≥0∞) * ENNReal.ofReal (A.base ^ (-(j : ℝ) * α)) :=
        hTb_norm.trans (mul_le_mul_right hb.2.2 _)

end ShellOperatorEstimates

/-! ### 3. Series Estimates and Sublinear Operator Boundedness (Theorem 4.1) -/

section SublinearOperatorBoundedness

private lemma rpow_tsum_le_tsum_rpow {ι : Type*} (u : ι → ℝ≥0∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∑' i : ι, u i) ^ s ≤ ∑' i : ι, u i ^ s := by
  classical
  have hfin : ∀ F : Finset ι, (∑ i ∈ F, u i) ^ s ≤ ∑ i ∈ F, u i ^ s := by
    intro F; induction F using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hs0]
    | @insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hs0.le hs1).trans (add_le_add_right ih _)
  have h1 : ∀ F : Finset ι, ∑ i ∈ F, u i ≤ (∑' i : ι, u i ^ s) ^ (1 / s) := fun F ↦
    calc ∑ i ∈ F, u i = ((∑ i ∈ F, u i) ^ s) ^ s⁻¹ := (ENNReal.rpow_rpow_inv hs0.ne' _).symm
      _ ≤ (∑' i : ι, u i ^ s) ^ (1 / s) := by
        rw [one_div]; exact ENNReal.rpow_le_rpow ((hfin F).trans (sum_le_tsum F)) (by positivity)
  rw [tsum_eq_iSup_sum]
  calc (⨆ F : Finset ι, ∑ i ∈ F, u i) ^ s ≤ ((∑' i : ι, u i ^ s) ^ (1 / s)) ^ s :=
        ENNReal.rpow_le_rpow (iSup_le h1) hs0.le
    _ = ∑' i : ι, u i ^ s := by rw [one_div]; exact ENNReal.rpow_inv_rpow hs0.ne' _

private lemma tsum_mul_le_tsum_rpow_mul_tsum_rpow {ι : Type*} (f g : ι → ℝ≥0∞)
    {s s' : ℝ} (hss : s.HolderConjugate s') :
    ∑' i : ι, f i * g i ≤ (∑' i : ι, f i ^ s) ^ (1 / s) * (∑' i : ι, g i ^ s') ^ (1 / s') := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ (ENNReal.inner_le_Lp_mul_Lq F f g hss).trans ?_
  exact mul_le_mul'
    (ENNReal.rpow_le_rpow (sum_le_tsum F) (one_div_nonneg.mpr hss.pos.le))
    (ENNReal.rpow_le_rpow (sum_le_tsum F) (one_div_nonneg.mpr hss.symm.pos.le))

private lemma rpow_add_le_two_rpow_mul {s : ℝ} (hs : 0 < s) (x y : ℝ≥0∞) :
    (x + y) ^ s ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * (x ^ s + y ^ s) := by
  have hmax : x + y ≤ 2 * max x y := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, two_mul]; exact add_le_add_left hxy y
    · rw [max_eq_left hyx, two_mul]; exact add_le_add_right hyx x
  have h2 : (2 : ℝ≥0∞) ^ s = ENNReal.ofReal ((2 : ℝ) ^ s) := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hs.le]
  calc (x + y) ^ s ≤ (2 * max x y) ^ s := ENNReal.rpow_le_rpow hmax hs.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (max x y) ^ s := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, h2]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * (x ^ s + y ^ s) := by
      refine mul_le_mul_right ?_ _
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]; exact le_add_self
      · rw [max_eq_left hyx]; exact le_self_add

private lemma tsum_base_rpow_upper_le {b : ℝ} (hb : 1 < b) {γ : ℝ} (hγ : 0 < γ) (k₀ : ℤ) :
    ∑' k : ↑{k : ℤ | k₀ ≤ k}, ENNReal.ofReal (b ^ (((k₀ - k.1 : ℤ) : ℝ) * γ)) ≤
      ENNReal.ofReal ((1 - b ^ (-γ))⁻¹) := by
  let e : ℕ ≃ ↑{k : ℤ | k₀ ≤ k} :=
    { toFun := fun m ↦ ⟨k₀ + (m : ℤ), by simp⟩,
      invFun := fun k ↦ (k.1 - k₀).toNat, left_inv := fun m ↦ by simp,
      right_inv := fun k ↦ by ext; dsimp only; have hk : k₀ ≤ k.1 := k.2; omega }
  rw [← e.tsum_eq]
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hρ0 : 0 ≤ b ^ (-γ) := Real.rpow_nonneg hb0.le _
  have hρ1 : b ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr hγ)
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (b ^ (((k₀ - (e m).1 : ℤ) : ℝ) * γ)) = ENNReal.ofReal ((b ^ (-γ)) ^ m) := by
    intro m; congr 1
    have hexp : ((k₀ - (k₀ + (m : ℤ)) : ℤ) : ℝ) * γ = (-γ) * (m : ℝ) := by push_cast; ring
    change b ^ (((k₀ - (k₀ + (m : ℤ)) : ℤ) : ℝ) * γ) = _
    rw [hexp, Real.rpow_mul hb0.le, Real.rpow_natCast]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hρ0 m)
    (summable_geometric_of_lt_one hρ0 hρ1), tsum_geometric_of_lt_one hρ0 hρ1]

private lemma tsum_base_rpow_lower_le {b : ℝ} (hb : 1 < b) {γ : ℝ} (hγ : 0 < γ) (j₀ : ℤ) :
    ∑' k : ↑{k : ℤ | k ≤ j₀}, ENNReal.ofReal (b ^ (((k.1 - j₀ : ℤ) : ℝ) * γ)) ≤
      ENNReal.ofReal ((1 - b ^ (-γ))⁻¹) := by
  let e : ℕ ≃ ↑{k : ℤ | k ≤ j₀} :=
    { toFun := fun m ↦ ⟨j₀ - (m : ℤ), by simp⟩,
      invFun := fun k ↦ (j₀ - k.1).toNat, left_inv := fun m ↦ by simp,
      right_inv := fun k ↦ by ext; dsimp only; have hk : k.1 ≤ j₀ := k.2; omega }
  rw [← e.tsum_eq]
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hρ0 : 0 ≤ b ^ (-γ) := Real.rpow_nonneg hb0.le _
  have hρ1 : b ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr hγ)
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (b ^ ((((e m).1 - j₀ : ℤ) : ℝ) * γ)) = ENNReal.ofReal ((b ^ (-γ)) ^ m) := by
    intro m; congr 1
    have hexp : (((j₀ - (m : ℤ) - j₀ : ℤ) : ℝ) * γ) = (-γ) * (m : ℝ) := by push_cast; ring
    change b ^ ((((j₀ - (m : ℤ) - j₀ : ℤ) : ℝ) * γ)) = _
    rw [hexp, Real.rpow_mul hb0.le, Real.rpow_natCast]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hρ0 m)
    (summable_geometric_of_lt_one hρ0 hρ1), tsum_geometric_of_lt_one hρ0 hρ1]

private lemma ofReal_rpow_mul_rpow {b x s : ℝ} (hb0 : 0 < b) (hs : 0 ≤ s) :
    (ENNReal.ofReal (b ^ x)) ^ s = ENNReal.ofReal (b ^ (x * s)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb0.le x) hs, ← Real.rpow_mul hb0.le]

private lemma tsum_indicator_upper_swap {b : ℝ} (hb : 1 < b) {γ : ℝ} (hγ : 0 < γ) (d : ℤ)
    (a : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, ∑' j : ℤ, {j : ℤ | j ≤ k + d}.indicator
      (fun j ↦ a j * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * γ))) j) ≤
    ENNReal.ofReal (b ^ ((d : ℝ) * γ) * (1 - b ^ (-γ))⁻¹) * ∑' j : ℤ, a j := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  have hcond : ∀ k : ℤ,
      {j : ℤ | j ≤ k + d}.indicator
        (fun j ↦ a j * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * γ))) j =
      a j * {k : ℤ | j - d ≤ k}.indicator
        (fun k ↦ ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * γ))) k := by
    intro k; by_cases hjk : j ≤ k + d
    · have hk' : j - d ≤ k := by omega
      rw [Set.indicator_of_mem (show j ∈ {j : ℤ | j ≤ k + d} from hjk),
        Set.indicator_of_mem (show k ∈ {k : ℤ | j - d ≤ k} from hk')]
    · have hk' : ¬ (j - d ≤ k) := by omega
      rw [Set.indicator_of_notMem (show j ∉ {j : ℤ | j ≤ k + d} from hjk),
        Set.indicator_of_notMem (show k ∉ {k : ℤ | j - d ≤ k} from hk'), mul_zero]
  simp_rw [hcond]
  rw [ENNReal.tsum_mul_left, ← tsum_subtype {k : ℤ | j - d ≤ k} _, mul_comm (a j)]
  gcongr
  have hstep : ∀ k : ↑{k : ℤ | j - d ≤ k},
      ENNReal.ofReal (b ^ (((j - k.1 : ℤ) : ℝ) * γ)) =
        ENNReal.ofReal (b ^ ((d : ℝ) * γ)) *
          ENNReal.ofReal (b ^ ((((j - d) - k.1 : ℤ) : ℝ) * γ)) := fun k ↦ by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _), ← Real.rpow_add hb0]
    congr 2; push_cast; ring
  simp_rw [hstep, ENNReal.tsum_mul_left, ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _)]
  exact mul_le_mul_right (tsum_base_rpow_upper_le hb hγ (j - d)) _

private lemma upper_triangular_series_rpow_le {b : ℝ} (hb : 1 < b) {γ : ℝ} (hγ : 0 < γ) (d : ℤ)
    {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ≥0, ∀ a : ℤ → ℝ≥0∞,
      (∑' k : ℤ,
        (∑' j : ↑{j : ℤ | j ≤ k + d},
          a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * γ))) ^ s) ≤
        (K : ℝ≥0∞) * ∑' j : ℤ, a j ^ s := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  by_cases hs1 : s ≤ 1
  · refine ⟨Real.toNNReal (b ^ ((d : ℝ) * (γ * s)) * (1 - b ^ (-(γ * s)))⁻¹), fun a ↦ ?_⟩
    have hinner : ∀ k : ℤ,
        (∑' j : ↑{j : ℤ | j ≤ k + d},
          a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * γ))) ^ s ≤
          ∑' j : ℤ, {j : ℤ | j ≤ k + d}.indicator
            (fun j ↦ a j ^ s * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * (γ * s)))) j := by
      intro k
      refine (rpow_tsum_le_tsum_rpow _ hs hs1).trans ?_
      have hterm : ∀ j : ↑{j : ℤ | j ≤ k + d},
          (a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * γ))) ^ s =
            a j.1 ^ s * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * (γ * s))) := fun j ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ofReal_rpow_mul_rpow hb0 hs.le, mul_assoc]
      simp_rw [hterm]
      exact le_of_eq (tsum_subtype {j : ℤ | j ≤ k + d}
        (fun j ↦ a j ^ s * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * (γ * s)))))
    have hnonneg : 0 ≤ b ^ ((d : ℝ) * (γ * s)) * (1 - b ^ (-(γ * s)))⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hb0.le _)
        (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb
          (neg_lt_zero.mpr (mul_pos hγ hs))).le))
    refine (tsum_le_tsum hinner).trans
      ((tsum_indicator_upper_swap hb (mul_pos hγ hs) d (fun j ↦ a j ^ s)).trans_eq ?_)
    rw [ENNReal.ofReal_eq_coe_nnreal hnonneg, Real.toNNReal_of_nonneg hnonneg]
  · have hs_gt1 : 1 < s := not_le.mp hs1
    let s' : ℝ := Real.conjExponent s
    have hss : s.HolderConjugate s' := Real.HolderConjugate.conjExponent hs_gt1
    have hγ2 : 0 < γ / 2 := half_pos hγ
    let G₁ : ℝ≥0 := Real.toNNReal
      ((b ^ ((d : ℝ) * (γ / 2 * s')) * (1 - b ^ (-(γ / 2 * s')))⁻¹) ^ (s / s'))
    let G₂ : ℝ≥0 := Real.toNNReal
      (b ^ ((d : ℝ) * (γ / 2 * s)) * (1 - b ^ (-(γ / 2 * s)))⁻¹)
    refine ⟨G₁ * G₂, fun a ↦ ?_⟩
    have hG₁_eq :
        (ENNReal.ofReal (b ^ ((d : ℝ) * (γ / 2 * s')) * (1 - b ^ (-(γ / 2 * s')))⁻¹)) ^
          (s / s') = (G₁ : ℝ≥0∞) := by
      have hlt1 : b ^ (-(γ / 2 * s')) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hb (neg_lt_zero.mpr (mul_pos hγ2 hss.symm.pos))
      have hnonneg : 0 ≤ b ^ ((d : ℝ) * (γ / 2 * s')) * (1 - b ^ (-(γ / 2 * s')))⁻¹ :=
        mul_nonneg (Real.rpow_nonneg hb0.le _) (inv_nonneg.mpr (sub_nonneg.mpr hlt1.le))
      rw [ENNReal.ofReal_rpow_of_nonneg hnonneg (div_nonneg hs.le hss.symm.pos.le),
        ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg hnonneg _)]
      congr 1
      exact (Real.toNNReal_of_nonneg (Real.rpow_nonneg hnonneg _)).symm
    have hinner : ∀ k : ℤ,
        (∑' j : ↑{j : ℤ | j ≤ k + d},
          a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * γ))) ^ s ≤
          (G₁ : ℝ≥0∞) * ∑' j : ℤ, {j : ℤ | j ≤ k + d}.indicator
            (fun j ↦ a j ^ s * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * (γ / 2 * s)))) j := by
      intro k
      let f : ↑{j : ℤ | j ≤ k + d} → ℝ≥0∞ :=
        fun j ↦ a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * (γ / 2)))
      let g : ↑{j : ℤ | j ≤ k + d} → ℝ≥0∞ :=
        fun j ↦ ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * (γ / 2)))
      have hsplit : ∀ j : ↑{j : ℤ | j ≤ k + d},
          a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * γ)) = f j * g j := fun j ↦ by
        dsimp only [f, g]
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _), ← Real.rpow_add hb0]
        congr 3; ring
      simp_rw [hsplit]
      have hG_sum :
          (∑' j : ↑{j : ℤ | j ≤ k + d}, g j ^ s') ≤
            ENNReal.ofReal (b ^ ((d : ℝ) * (γ / 2 * s')) * (1 - b ^ (-(γ / 2 * s')))⁻¹) := by
        have hstep : ∀ j : ↑{j : ℤ | j ≤ k + d},
            g j ^ s' = ENNReal.ofReal (b ^ ((d : ℝ) * (γ / 2 * s'))) *
              ENNReal.ofReal (b ^ (((j.1 - (k + d) : ℤ) : ℝ) * (γ / 2 * s'))) := by
          intro j; dsimp only [g]
          rw [ofReal_rpow_mul_rpow hb0 hss.symm.pos.le, mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _), ← Real.rpow_add hb0]
          congr 2; push_cast; ring
        simp_rw [hstep]
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (Real.rpow_nonneg hb0.le _)]
        exact mul_le_mul_right (tsum_base_rpow_lower_le hb (mul_pos hγ2 hss.symm.pos) (k + d)) _
      calc (∑' j : ↑{j : ℤ | j ≤ k + d}, f j * g j) ^ s
          ≤ ((∑' j, f j ^ s) ^ (1 / s) * (∑' j, g j ^ s') ^ (1 / s')) ^ s :=
            ENNReal.rpow_le_rpow (tsum_mul_le_tsum_rpow_mul_tsum_rpow f g hss) hs.le
        _ = (∑' j, f j ^ s) * (∑' j, g j ^ s') ^ (s / s') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, one_div, one_div,
              ENNReal.rpow_inv_rpow hs.ne', ← ENNReal.rpow_mul, inv_mul_eq_div]
        _ ≤ (∑' j, f j ^ s) * (G₁ : ℝ≥0∞) := by
            rw [← hG₁_eq]
            exact mul_le_mul_right
              (ENNReal.rpow_le_rpow hG_sum (div_nonneg hs.le hss.symm.pos.le)) _
        _ = (G₁ : ℝ≥0∞) * ∑' j : ℤ, {j : ℤ | j ≤ k + d}.indicator
              (fun j ↦ a j ^ s * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * (γ / 2 * s)))) j := by
            rw [mul_comm]; congr 1
            have hfeq : ∀ j : ↑{j : ℤ | j ≤ k + d},
                f j ^ s = a j.1 ^ s * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * (γ / 2 * s))) := by
              intro j; dsimp only [f]
              rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ofReal_rpow_mul_rpow hb0 hs.le, mul_assoc]
            simp_rw [hfeq]
            exact tsum_subtype {j : ℤ | j ≤ k + d}
              (fun j ↦ a j ^ s * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * (γ / 2 * s))))
    calc ∑' k : ℤ,
          (∑' j : ↑{j : ℤ | j ≤ k + d},
            a j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * γ))) ^ s
        ≤ (G₁ : ℝ≥0∞) * ∑' k : ℤ, ∑' j : ℤ, {j : ℤ | j ≤ k + d}.indicator
            (fun j ↦ a j ^ s * ENNReal.ofReal (b ^ (((j - k : ℤ) : ℝ) * (γ / 2 * s)))) j :=
          (tsum_le_tsum hinner).trans_eq ENNReal.tsum_mul_left
      _ ≤ ((G₁ * G₂ : ℝ≥0) : ℝ≥0∞) * ∑' j : ℤ, a j ^ s := by
          refine (mul_le_mul_right
            (tsum_indicator_upper_swap hb (mul_pos hγ2 hs) d (fun j ↦ a j ^ s)) _).trans_eq ?_
          have hnonneg2 : 0 ≤ b ^ ((d : ℝ) * (γ / 2 * s)) * (1 - b ^ (-(γ / 2 * s)))⁻¹ :=
            mul_nonneg (Real.rpow_nonneg hb0.le _)
              (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb
                (neg_lt_zero.mpr (mul_pos hγ2 hs))).le))
          rw [ENNReal.ofReal_eq_coe_nnreal hnonneg2, ← Real.toNNReal_of_nonneg hnonneg2]
          change (G₁ : ℝ≥0∞) * ((G₂ : ℝ≥0∞) * ∑' j : ℤ, a j ^ s) = _
          rw [ENNReal.coe_mul, mul_assoc]

private lemma lower_triangular_series_rpow_le {b : ℝ} (hb : 1 < b) {α : ℝ} (hα : 0 < α) (w : ℕ)
    {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ≥0, ∀ a : ℤ → ℝ≥0∞,
      (∑' k : ℤ,
        (∑' j : ↑{j : ℤ | k - (w : ℤ) ≤ j},
          a j.1 * ENNReal.ofReal (b ^ (((k - j.1 : ℤ) : ℝ) * α))) ^ s) ≤
        (K : ℝ≥0∞) * ∑' j : ℤ, a j ^ s := by
  obtain ⟨K, hK⟩ := upper_triangular_series_rpow_le hb hα (w : ℤ) hs
  refine ⟨K, fun a ↦ ?_⟩
  let a' : ℤ → ℝ≥0∞ := fun j ↦ a (-j)
  have houter :
      (∑' k : ℤ,
        (∑' j : ↑{j : ℤ | k - (w : ℤ) ≤ j},
          a j.1 * ENNReal.ofReal (b ^ (((k - j.1 : ℤ) : ℝ) * α))) ^ s) =
      ∑' k : ℤ,
        (∑' j : ↑{j : ℤ | j ≤ k + (w : ℤ)},
          a' j.1 * ENNReal.ofReal (b ^ (((j.1 - k : ℤ) : ℝ) * α))) ^ s := by
    conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    change (∑' j : ↑{j : ℤ | k - (w : ℤ) ≤ j},
        a j.1 * ENNReal.ofReal (b ^ (((k - j.1 : ℤ) : ℝ) * α))) ^ s =
      (∑' j : ↑{j : ℤ | j ≤ -k + (w : ℤ)},
        a' j.1 * ENNReal.ofReal (b ^ (((j.1 - (-k) : ℤ) : ℝ) * α))) ^ s
    congr 1
    let e : ↑{j : ℤ | j ≤ -k + (w : ℤ)} ≃ ↑{j : ℤ | k - (w : ℤ) ≤ j} :=
      { toFun := fun j ↦ ⟨-j.1, by have := j.2; dsimp at this; simp; omega⟩,
        invFun := fun j ↦ ⟨-j.1, by have := j.2; dsimp at this; simp; omega⟩,
        left_inv := fun j ↦ by ext; simp, right_inv := fun j ↦ by ext; simp }
    rw [← e.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have he : (e j).1 = -j.1 := rfl
    rw [he]; dsimp only [a']; congr 3; push_cast; ring
  rw [houter, ← (Equiv.neg ℤ).tsum_eq (fun j ↦ a j ^ s)]
  exact hK a'

private lemma ae_restrict_eq_zero_of_weightedLocalLpAvg_eq_zero {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace F] [ENormedAddMonoid F]
    {μ : Measure E} {w : E → ℝ≥0∞} {p : ℝ≥0∞} (hp0 : p ≠ 0) {t : ℝ}
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {f : E → F}
    {x : E} (hx_avg : weightedLocalLpAvg μ w p t f x = 0) :
    ∀ᵐ y ∂((μ.withDensity w).restrict (Metric.ball x t)), f y = 0 := by
  rw [weightedLocalLpAvg_apply, mul_eq_zero] at hx_avg
  have hcoeff_ne : (μ.withDensity w (Metric.ball x t)) ^ (-1 / p.toReal) ≠ 0 := by
    rw [ne_eq, ENNReal.rpow_eq_zero_iff]
    rintro (⟨_, hpos⟩ | ⟨htop, _⟩)
    · have hneg : -1 / p.toReal ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) ENNReal.toReal_nonneg
      linarith
    · exact hw_ball_top x htop
  exact (eLpNorm_eq_zero_iff hp0).mp (hx_avg.resolve_left hcoeff_ne)

private lemma ae_eq_zero_of_eWeightedAmalgamNorm_eq_zero_local {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ENormedAddMonoid F]
    {μ : Measure E} [μ.IsOpenPosMeasure] [Nonempty E]
    {w v : E → ℝ≥0∞} (hv : Measurable v) (hv_pos : ∀ᵐ x ∂μ, 0 < v x)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) {t : ℝ} (ht : 0 < t)
    (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    {f : E → F}
    (hnorm : eWeightedAmalgamNorm μ w v p q t f = 0) :
    f =ᵐ[μ.withDensity w] 0 := by
  rw [eWeightedAmalgamNorm_def] at hnorm
  have havg_ae_μ : weightedLocalLpAvg μ w p t f =ᵐ[μ] 0 :=
    (absolutelyContinuous_withDensity_of_ae_pos hv hv_pos) ((eLpNorm_eq_zero_iff hq0).mp hnorm)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  have h_ball : ∀ n : ℕ,
      ∀ᵐ y ∂((μ.withDensity w).restrict (Metric.ball (d n) (t / 2))), f y = 0 := by
    intro n
    have hex : ∃ x ∈ Metric.ball (d n) (t / 2), weightedLocalLpAvg μ w p t f x = 0 := by
      by_contra! hall
      exact (Metric.measure_ball_pos μ (d n) (half_pos ht)).ne'
        (measure_mono_null (fun x hx ↦ hall x hx) (ae_iff.mp havg_ae_μ))
    obtain ⟨x, hx_mem, hx_avg⟩ := hex
    have hsub : Metric.ball (d n) (t / 2) ⊆ Metric.ball x t := by
      intro y hy; rw [Metric.mem_ball] at hy hx_mem ⊢
      calc dist y x ≤ dist y (d n) + dist (d n) x := dist_triangle y (d n) x
        _ < t / 2 + t / 2 := add_lt_add hy (dist_comm x (d n) ▸ hx_mem)
        _ = t := add_halves t
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (ae_restrict_eq_zero_of_weightedLocalLpAvg_eq_zero hp0 hw_ball_top hx_avg)
  rw [Filter.EventuallyEq, ae_iff]
  have hsub_union : {y : E | f y ≠ 0} ⊆ ⋃ n : ℕ, Metric.ball (d n) (t / 2) ∩ {y : E | f y ≠ 0} := by
    intro y hy
    obtain ⟨n, hn⟩ := hd.exists_dist_lt y (half_pos ht)
    exact mem_iUnion.mpr ⟨n, by simpa [Metric.mem_ball, dist_comm] using hn, hy⟩
  refine le_antisymm ((measure_mono hsub_union).trans
    (le_of_eq (measure_iUnion_null fun n ↦ ?_))) bot_le
  have h0 := ae_iff.mp (h_ball n)
  rwa [Measure.restrict_apply' measurableSet_ball, Set.inter_comm] at h0

private lemma exists_shell_centralBlock_decomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ExpansiveDilation E) {μ : Measure E} [μ.IsOpenPosMeasure]
    [NullSingletonClass μ] {w v : E → ℝ≥0∞} (hv : Measurable v) (hv_pos : ∀ᵐ x ∂μ, 0 < v x)
    {t : ℝ} (ht : 0 < t) (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
    (α : ℝ) {p q r : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hr : r ≠ ∞)
    {g : E → F} (hg : MemAnisoHerzAmalgam A μ w v α p q r t g) :
    ∃ (c : ℤ → ℝ) (b : ℤ → E → F),
      (∀ k : ℤ, IsCentralBlock A μ w v α p q t k (b k)) ∧
      (∀ k : ℤ, Function.support (b k) ⊆ A.shell k) ∧
      (g =ᵐ[μ.withDensity w] fun y ↦ ∑' k : ℤ, c k • b k y) ∧
      (∑' k : ℤ, ENNReal.ofReal (|c k| ^ r.toReal) =
        (eAnisoHerzAmalgamNorm A μ w v α p q r t g) ^ r.toReal) := by
  have hs_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  let N : ℤ → ℝ≥0∞ := fun k ↦ eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)
  have hN_top : ∀ k : ℤ, N k ≠ ∞ := by
    intro k
    have hterm_le :
        ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) * N k ≤
          eAnisoHerzAmalgamNorm A μ w v α p q r t g := by
      rw [eAnisoHerzAmalgamNorm_def]
      change _ ≤ eFamLpNorm r _
      exact le_eFamLpNorm (ENNReal.toReal_pos_iff.mp hs_pos).1
        (fun l : ℤ ↦ ENNReal.ofReal (A.base ^ ((l : ℝ) * α)) * N l) k
    have hbase_pos : 0 < ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos A.base_pos _)
    intro hNk
    exact (hterm_le.trans_lt hg.2).ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hbase_pos.ne', hNk⟩))
  let c : ℤ → ℝ := fun k ↦ A.base ^ ((k : ℝ) * α) * (N k).toReal
  let b : ℤ → E → F := fun k ↦
    if N k = 0 then 0 else ((N k).toReal * A.base ^ ((k : ℝ) * α))⁻¹ • (A.shell k).indicator g
  refine ⟨c, b, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [b]; split_ifs
      · exact aestronglyMeasurable_zero
      · exact (hg.1.indicator (A.measurableSet_shell k)).const_smul _
    · dsimp only [b]; split_ifs
      · simp
      · exact (Function.support_const_smul_subset _ _).trans
          (support_indicator_subset.trans (A.shell_subset_ball k))
    · dsimp only [b]; split_ifs with hNk0
      · simp
      · have hNk_pos : 0 < (N k).toReal := ENNReal.toReal_pos hNk0 (hN_top k)
        have hbase_pos : 0 < A.base ^ ((k : ℝ) * α) := Real.rpow_pos_of_pos A.base_pos _
        have hsc_pos : 0 < (N k).toReal * A.base ^ ((k : ℝ) * α) := mul_pos hNk_pos hbase_pos
        rw [eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (inv_pos.mpr hsc_pos), ENNReal.ofReal_inv_of_pos hsc_pos,
          ENNReal.ofReal_mul hNk_pos.le, ENNReal.ofReal_toReal (hN_top k),
          ENNReal.mul_inv (Or.inl hNk0) (Or.inl (hN_top k))]
        change ((N k)⁻¹ * (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)))⁻¹) * N k ≤
          ENNReal.ofReal (A.base ^ (-(k : ℝ) * α))
        rw [mul_comm (N k)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hNk0 (hN_top k), mul_one,
          ← ENNReal.ofReal_inv_of_pos hbase_pos, ← Real.rpow_neg A.base_pos.le, neg_mul]
  · intro k; dsimp only [b]; split_ifs
    · simp
    · exact (Function.support_const_smul_subset _ _).trans support_indicator_subset
  · have hshell_eq : ∀ k : ℤ, c k • b k =ᵐ[μ.withDensity w] (A.shell k).indicator g := by
      intro k; dsimp only [c, b]; split_ifs with hNk0
      · rw [smul_zero]; symm
        exact ae_eq_zero_of_eWeightedAmalgamNorm_eq_zero_local hv hv_pos hp0 hq0 ht
          hw_ball_top hNk0
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        have hNk_pos : 0 < (N k).toReal := ENNReal.toReal_pos hNk0 (hN_top k)
        have hbase_pos : 0 < A.base ^ ((k : ℝ) * α) := Real.rpow_pos_of_pos A.base_pos _
        have hsc_ne : A.base ^ ((k : ℝ) * α) * (N k).toReal ≠ 0 := (mul_pos hbase_pos hNk_pos).ne'
        simp only [Pi.smul_apply, ← mul_smul, mul_comm (N k).toReal]
        rw [mul_inv_cancel₀ hsc_ne, one_smul]
    have hne_zero : ∀ᵐ y ∂(μ.withDensity w), y ≠ 0 := by
      rw [ae_iff]; simp [withDensity_absolutelyContinuous μ w (measure_singleton (0 : E))]
    filter_upwards [ae_all_iff.mpr hshell_eq, hne_zero] with y hy_shell hy0
    have hsum_eq : (∑' k : ℤ, c k • b k y) = ∑' k : ℤ, (A.shell k).indicator g y :=
      tsum_congr fun k ↦ hy_shell k
    rw [hsum_eq]
    have hy_mem : y ∈ ⋃ k : ℤ, A.shell k := by rw [A.iUnion_shell_eq_compl_zero]; exact hy0
    obtain ⟨k₀, hky₀⟩ := Set.mem_iUnion.mp hy_mem
    rw [tsum_eq_single k₀ fun k hk ↦
      Set.indicator_of_notMem (Set.disjoint_right.mp (A.pairwiseDisjoint_shell hk) hky₀) _,
      Set.indicator_of_mem hky₀]
  · rw [eAnisoHerzAmalgamNorm_eq_tsum hr0 hr, one_div, ENNReal.rpow_inv_rpow hs_pos.ne']
    refine tsum_congr fun k ↦ ?_; dsimp only [c]
    have hbase_pos : 0 < A.base ^ ((k : ℝ) * α) := Real.rpow_pos_of_pos A.base_pos _
    have hc_nonneg : 0 ≤ A.base ^ ((k : ℝ) * α) * (N k).toReal :=
      mul_nonneg hbase_pos.le ENNReal.toReal_nonneg
    rw [abs_of_nonneg hc_nonneg, ← ENNReal.ofReal_rpow_of_nonneg hc_nonneg hs_pos.le,
      ENNReal.ofReal_mul hbase_pos.le, ENNReal.ofReal_toReal (hN_top k)]

section Theorem41

variable {E F F' : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ] [μ.IsOpenPosMeasure]
  [NullSingletonClass μ]
  {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
  (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
  (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x ≠ ∞)
  {p p' q q' r : ℝ≥0∞} [hpq : p.HolderConjugate p'] [hqq : q.HolderConjugate q']
  (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
  (hr0 : r ≠ 0) (hr : r ≠ ∞)
  {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / q'.toReal)
  {t : ℝ} (ht : 0 < t) {x₀ : E}
  (hball : ∀ x : E, μ (Metric.ball x t) = μ (Metric.ball x₀ t))
  (hball_pos : 0 < μ (Metric.ball x₀ t)) (hball_top : μ (Metric.ball x₀ t) ≠ ∞)
  (hw_ball_top : ∀ x : E, μ.withDensity w (Metric.ball x t) ≠ ∞)
  {C_w : ℝ≥0}
  (hAp : ∀ x : E,
    (μ.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
      (μ.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^ (1 / p'.toReal) ≤
        C_w * μ (Metric.ball x₀ t))
  {C₁ C₂ : ℝ≥0}
  (hnorm_ball : ∀ l : ℤ,
    eWeightedAmalgamNorm μ w v p q t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₁ * ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal)))
  (hnorm_dual_ball : ∀ l : ℤ,
    eWeightedAmalgamNorm μ (fun y ↦ w y ^ (1 - p'.toReal))
      (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
      C₂ * ENNReal.ofReal (A.base ^ ((l : ℝ) / q'.toReal)))
  {T : (E → F) → (E → F')} {C₀ C_T : ℝ≥0}
  (hdecay : HasAnisoKernelDecay A μ w v p q t T C₀)
  (hbdd : IsAmalgamBounded μ w v p q t T C_T)
  (hsub : IsSublinearSeriesOp μ w v p q t T)

include hw hv hw_pos hw_top hv_pos hv_top hpq hqq hp hp_top hq hq_top hr0 hr hα_pos hα_lt
  ht hball hball_pos hball_top hw_ball_top hAp hnorm_ball hnorm_dual_ball hdecay hbdd hsub in
/-- **Theorem 4.1 (`eAnisoHerzAmalgamNorm_op_le`)**: If `T` is a sublinear operator bounded on
the weighted Wiener amalgam space `(L^p_w, L^q_v)_t(E)` and satisfying the off-support
anisotropic kernel decay condition `HasAnisoKernelDecay A μ w v p q t T C₀`, then for
`1 < p, q < ∞`, `0 < r < ∞`, and `0 < α < 1 / q'`, `T` is bounded on
`\dot{K}(L^p_w, L^q_v)_t(E)` in both exponent regimes `0 < r ≤ 1` and `1 < r < ∞`. -/
theorem eAnisoHerzAmalgamNorm_op_le :
    ∃ C_op : ℝ≥0, ∀ g : E → F,
      MemAnisoHerzAmalgam A μ w v α p q r t g →
      MemWeightedAmalgam μ w v p q t g →
      eAnisoHerzAmalgamNorm A μ w v α p q r t (T g) ≤
        (C_op : ℝ≥0∞) * eAnisoHerzAmalgamNorm A μ w v α p q r t g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hs_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hγ_pos : 0 < 1 / q'.toReal - α := sub_pos.mpr hα_lt
  let c_ker : ℝ := A.base ^ (-(A.doublingStep : ℤ)) * (1 - 1 / A.base) * A.base ^ (-1 : ℤ)
  let C_off : ℝ≥0 := C₀ * Real.toNNReal c_ker⁻¹ * C_w * C₁ * C₂
  obtain ⟨K₁, hK₁⟩ :=
    upper_triangular_series_rpow_le A.one_lt_base hγ_pos (-(A.doublingStep : ℤ) - 1) hs_pos
  obtain ⟨K₂, hK₂⟩ := lower_triangular_series_rpow_le A.one_lt_base hα_pos A.doublingStep hs_pos
  let K_tot : ℝ≥0 :=
    Real.toNNReal ((2 : ℝ) ^ r.toReal) * (C_off ^ r.toReal * K₁ + C_T ^ r.toReal * K₂)
  let C_op : ℝ≥0 := K_tot ^ (1 / r.toReal)
  refine ⟨C_op, fun g hg hg_amalg ↦ ?_⟩
  obtain ⟨c, b, hb_block, hb_shell, hg_sum, hc_sum⟩ :=
    exists_shell_centralBlock_decomp A hv hv_pos ht hw_ball_top α hp0 hq0 hr0 hr hg
  let u : ℤ → E → F := fun j ↦ c j • b j
  have hu_amalg : ∀ j : ℤ, MemWeightedAmalgam μ w v p q t (u j) := fun j ↦
    ⟨(hb_block j).1.const_smul (c j), by
      dsimp only [u]; rw [eWeightedAmalgamNorm_const_smul, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hb_block j).2.2.trans_lt ENNReal.ofReal_lt_top)⟩
  have hu_disj : Pairwise (fun i j ↦ Disjoint (Function.support (u i)) (Function.support (u j))) :=
    fun i j hij ↦ (A.pairwiseDisjoint_shell hij).mono
      ((Function.support_const_smul_subset _ _).trans (hb_shell i))
      ((Function.support_const_smul_subset _ _).trans (hb_shell j))
  have hTg_pt : ∀ᵐ x ∂(μ.withDensity w), ‖T g x‖ₑ ≤
    ∑' j : ℤ, ENNReal.ofReal |c j| * ‖T (b j) x‖ₑ := by
    filter_upwards [hsub.2 g u hg_amalg hu_amalg hg_sum hu_disj] with x hx
    exact hx.trans (tsum_le_tsum fun j ↦ hsub.1 (c j) (b j) x)
  have hTb_meas : ∀ j : ℤ, AEStronglyMeasurable (T (b j)) μ := fun j ↦
    aestronglyMeasurable_of_withDensity_pos hw hw_pos
      (hbdd (b j) ⟨(hb_block j).1, (hb_block j).2.2.trans_lt ENNReal.ofReal_lt_top⟩).1
  have hTg_meas : AEStronglyMeasurable (T g) μ :=
    aestronglyMeasurable_of_withDensity_pos hw hw_pos (hbdd g hg_amalg).1
  let a : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal |c j|
  have hshell_bound : ∀ k : ℤ,
      ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g)) ≤
        (C_off : ℝ≥0∞) *
          (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
            a j.1 * ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) * (1 / q'.toReal - α)))) +
        (C_T : ℝ≥0∞) *
          (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
            a j.1 * ENNReal.ofReal (A.base ^ (((k - j.1 : ℤ) : ℝ) * α))) := by
    intro k
    let term : ℤ → E → ℝ≥0∞ := fun j x ↦ a j * ‖T (b j) x‖ₑ
    have hind_le :
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g)) ≤
          ∑' j : ℤ, a j * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j))) := by
      have h1 :
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g)) ≤
            eWeightedAmalgamNorm μ w v p q t (fun x ↦ ∑' j : ℤ,
              (A.shell k).indicator (term j) x) := by
        refine eWeightedAmalgamNorm_mono_ae hw v (hTg_meas.indicator (A.measurableSet_shell k)) ?_
        filter_upwards [hTg_pt] with x hx
        by_cases hxk : x ∈ A.shell k
        · simp only [hxk, indicator_of_mem, eNorm_eq_self, term]; exact hx
        · simp [hxk]
      have htsum_amalg :
          eWeightedAmalgamNorm μ w v p q t (fun x ↦ ∑' j : ℤ, (A.shell k).indicator (term j) x) ≤
            ∑' j : ℤ, eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (term j)) :=
        eWeightedAmalgamNorm_tsum_le hw v hp.le hq.le t fun j ↦
          ((hTb_meas j).eNorm.const_mul (a j)).aestronglyMeasurable.indicator
            (A.measurableSet_shell k)
      refine h1.trans (htsum_amalg.trans (tsum_le_tsum fun j ↦ ?_))
      have hsmul :
          (A.shell k).indicator (term j) =
            ‖c j‖₊ • fun x ↦ ‖(A.shell k).indicator (T (b j)) x‖ₑ := by
        ext x; by_cases hxk : x ∈ A.shell k
        · simp only [hxk, indicator_of_mem, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
            term, a]
          rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
        · simp [hxk]
      rw [hsmul, eWeightedAmalgamNorm_const_smul_nnreal, NNReal.eNorm_eq_coe]
      dsimp only [a]
      rw [← eNorm_eq_nnNorm (c j), Real.eNorm_eq_ofReal_abs]
      refine mul_le_mul_right (le_of_eq ?_) _
      simp only [eWeightedAmalgamNorm_def, weightedLocalLpAvg_def]
      congr 1; ext x; congr 1
      exact eLpNorm_eNorm ((A.shell k).indicator (T (b j)))
        ((((hTb_meas j).indicator (A.measurableSet_shell k)).mono_ac
          (withDensity_absolutelyContinuous μ w)).restrict)
    have hsplit_sum :
        (∑' j : ℤ, a j * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j)))) =
          (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
            a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1)))) +
          (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
            a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1)))) := by
      let S : Set ℤ := {j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)}
      have hcompl : (Sᶜ : Set ℤ) = {j : ℤ | k - (A.doublingStep : ℤ) ≤ j} := by
        ext j; simp only [S, Set.mem_compl_iff, mem_ofPred_eq]; omega
      rw [← (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable (s := S)),
        hcompl]
    have hI₁_term :
        ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
            a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1)))) ≤
          (C_off : ℝ≥0∞) *
            (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
              a j.1 * ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) * (1 / q'.toReal - α)))) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      have hjk' : j.1 ≤ k - (A.doublingStep : ℤ) - 1 := by
        have := j.2; simp only [mem_ofPred_eq] at this; omega
      have hoff := eWeightedAmalgamNorm_indicator_shell_op_le_offDiag A hw hv hw_pos hw_top
        hv_pos hv_top hp hp_top hq hq_top hball hball_pos hball_top hAp hnorm_ball hnorm_dual_ball
        hdecay hjk' (hb_block j.1) (hTb_meas j.1)
      have hexp :
          (k : ℝ) * α + (((j.1 - k : ℤ) : ℝ) / q'.toReal + -(j.1 : ℝ) * α) =
            ((j.1 - k : ℤ) : ℝ) * (1 / q'.toReal - α) := by push_cast; ring
      calc ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            (a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1))))
          ≤ ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
              (a j.1 * ((C_off : ℝ≥0∞) *
                ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) / q'.toReal)) *
                ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α)))) :=
            mul_le_mul_right (mul_le_mul_right hoff _) _
        _ = (C_off : ℝ≥0∞) * (a j.1 *
              (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
                (ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) / q'.toReal)) *
                  ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α))))) := by ring
        _ = (C_off : ℝ≥0∞) *
              (a j.1 * ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) * (1 / q'.toReal - α)))) := by
            congr 2
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
              ← Real.rpow_add A.base_pos, ← Real.rpow_add A.base_pos, hexp]
    have hI₂_term :
        ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
            a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1)))) ≤
          (C_T : ℝ≥0∞) *
            (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
              a j.1 * ENNReal.ofReal (A.base ^ (((k - j.1 : ℤ) : ℝ) * α))) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      have hdiag := eWeightedAmalgamNorm_indicator_shell_op_le_diag A hw v hw_pos hbdd j.1 k
        (hb_block j.1)
      have hexp : (k : ℝ) * α + -(j.1 : ℝ) * α = ((k - j.1 : ℤ) : ℝ) * α := by push_cast; ring
      calc ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            (a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1))))
          ≤ ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
              (a j.1 * ((C_T : ℝ≥0∞) * ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α)))) :=
            mul_le_mul_right (mul_le_mul_right hdiag _) _
        _ = (C_T : ℝ≥0∞) * (a j.1 *
              (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
                ENNReal.ofReal (A.base ^ (-(j.1 : ℝ) * α)))) := by ring
        _ = (C_T : ℝ≥0∞) *
              (a j.1 * ENNReal.ofReal (A.base ^ (((k - j.1 : ℤ) : ℝ) * α))) := by
            congr 2
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
              ← Real.rpow_add A.base_pos, hexp]
    calc ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g))
        ≤ ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
              a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1)))) +
          ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
              a j.1 * eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T (b j.1)))) := by
          refine (mul_le_mul_right hind_le _).trans_eq ?_; rw [hsplit_sum, mul_add]
      _ ≤ _ := add_le_add hI₁_term hI₂_term
  have ha_sum : ∑' j : ℤ, a j ^ r.toReal =
    (eAnisoHerzAmalgamNorm A μ w v α p q r t g) ^ r.toReal := by
    rw [← hc_sum]
    exact tsum_congr fun j ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs_pos.le
  have hrpow_sum :
      (∑' k : ℤ,
        (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g))) ^ r.toReal) ≤
        (K_tot : ℝ≥0∞) * (eAnisoHerzAmalgamNorm A μ w v α p q r t g) ^ r.toReal := by
    have hstep_k : ∀ k : ℤ,
        (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g))) ^ r.toReal ≤
          ENNReal.ofReal ((2 : ℝ) ^ r.toReal) *
            (((C_off ^ r.toReal : ℝ≥0) : ℝ≥0∞) *
              (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
                a j.1 * ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) * (1 / q'.toReal -
                  α)))) ^ r.toReal +
             ((C_T ^ r.toReal : ℝ≥0) : ℝ≥0∞) *
              (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
                a j.1 * ENNReal.ofReal (A.base ^ (((k - j.1 : ℤ) : ℝ) * α))) ^ r.toReal) := by
      intro k
      refine (ENNReal.rpow_le_rpow (hshell_bound k) hs_pos.le).trans
        ((rpow_add_le_two_rpow_mul hs_pos _ _).trans (mul_le_mul_right ?_ _))
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
        ENNReal.coe_rpow_of_nonneg _ hs_pos.le, ENNReal.coe_rpow_of_nonneg _ hs_pos.le]
    calc ∑' k : ℤ,
          (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g))) ^ r.toReal
        ≤ ENNReal.ofReal ((2 : ℝ) ^ r.toReal) *
            (((C_off ^ r.toReal : ℝ≥0) : ℝ≥0∞) *
              ∑' k : ℤ, (∑' j : ↑{j : ℤ | j ≤ k + (-(A.doublingStep : ℤ) - 1)},
                a j.1 * ENNReal.ofReal (A.base ^ (((j.1 - k : ℤ) : ℝ) * (1 / q'.toReal -
                  α)))) ^ r.toReal +
             ((C_T ^ r.toReal : ℝ≥0) : ℝ≥0∞) *
              ∑' k : ℤ, (∑' j : ↑{j : ℤ | k - (A.doublingStep : ℤ) ≤ j},
                a j.1 * ENNReal.ofReal (A.base ^ (((k - j.1 : ℤ) : ℝ) * α))) ^ r.toReal) := by
          refine (tsum_le_tsum hstep_k).trans_eq ?_
          rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ (K_tot : ℝ≥0∞) * (eAnisoHerzAmalgamNorm A μ w v α p q r t g) ^ r.toReal := by
          refine (mul_le_mul_right (add_le_add (mul_le_mul_right (hK₁ a) _)
            (mul_le_mul_right (hK₂ a) _)) _).trans_eq ?_
          rw [ha_sum]; dsimp only [K_tot]; push_cast
          have h2eq : ENNReal.ofReal ((2 : ℝ) ^ r.toReal) =
              ((Real.toNNReal ((2 : ℝ) ^ r.toReal) : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (by norm_num) _)]
            congr 1; ext; simp [Real.rpow_nonneg]
          rw [h2eq]; ring
  rw [eAnisoHerzAmalgamNorm_eq_tsum hr0 hr]
  calc (∑' k : ℤ,
        (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (T g))) ^ r.toReal) ^
        (1 / r.toReal)
      ≤ ((K_tot : ℝ≥0∞) * (eAnisoHerzAmalgamNorm A μ w v α p q r t g) ^ r.toReal) ^
          (1 / r.toReal) :=
        ENNReal.rpow_le_rpow hrpow_sum (one_div_nonneg.mpr hs_pos.le)
    _ = (C_op : ℝ≥0∞) * eAnisoHerzAmalgamNorm A μ w v α p q r t g := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hs_pos.le), one_div,
          ENNReal.rpow_rpow_inv hs_pos.ne']
        congr 1; dsimp only [C_op]
        rw [ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hs_pos.le), ← one_div]

include hw hv hw_pos hw_top hv_pos hv_top hpq hqq hp hp_top hq hq_top hr0 hr hα_pos hα_lt
  ht hball hball_pos hball_top hw_ball_top hAp hnorm_ball hnorm_dual_ball hdecay hbdd hsub in
/-- Real-valued sublinear operator boundedness on `\dot{K}(L^p_w, L^q_v)_t(E)` (`Theorem 4.1`). -/
theorem anisoHerzAmalgamNorm_op_le :
    ∃ C_op : ℝ≥0, ∀ g : E → F,
      MemAnisoHerzAmalgam A μ w v α p q r t g →
      MemWeightedAmalgam μ w v p q t g →
      anisoHerzAmalgamNorm A μ w v α p q r t (T g) ≤
        (C_op : ℝ) * anisoHerzAmalgamNorm A μ w v α p q r t g := by
  obtain ⟨C_op, hC_op⟩ := eAnisoHerzAmalgamNorm_op_le A hw hv hw_pos hw_top hv_pos hv_top
    hp hp_top hq hq_top hr0 hr hα_pos hα_lt ht hball hball_pos hball_top hw_ball_top
    hAp hnorm_ball hnorm_dual_ball hdecay hbdd hsub
  refine ⟨C_op, fun g hg hg_amalg ↦ ?_⟩
  rw [anisoHerzAmalgamNorm_def, anisoHerzAmalgamNorm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.2.ne)
    (hC_op g hg hg_amalg)).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

include hw hv hw_pos hw_top hv_pos hv_top hpq hqq hp hp_top hq hq_top hr0 hr hα_pos hα_lt
  ht hball hball_pos hball_top hw_ball_top hAp hnorm_ball hnorm_dual_ball hdecay hbdd hsub in
/-- Membership preservation under sublinear operators satisfying the hypotheses of `Theorem 4.1`. -/
theorem memAnisoHerzAmalgam_op_of_memAnisoHerzAmalgam {g : E → F}
    (hg : MemAnisoHerzAmalgam A μ w v α p q r t g)
    (hg_amalg : MemWeightedAmalgam μ w v p q t g) :
    MemAnisoHerzAmalgam A μ w v α p q r t (T g) := by
  obtain ⟨C_op, hC_op⟩ := eAnisoHerzAmalgamNorm_op_le A hw hv hw_pos hw_top hv_pos hv_top
    hp hp_top hq hq_top hr0 hr hα_pos hα_lt ht hball hball_pos hball_top hw_ball_top
    hAp hnorm_ball hnorm_dual_ball hdecay hbdd hsub
  exact ⟨(hbdd g hg_amalg).1,
    (hC_op g hg hg_amalg).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.2)⟩

end Theorem41

end SublinearOperatorBoundedness

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section WitnessTheorem

/-- Concrete unconditional non-degenerate joint-hypothesis witness for `Theorem 4.1` on
`(EuclideanSpace ℝ (Fin 2), volume)` with anisotropic diagonal dilation `A(x₁, x₂) = (2x₁, 3x₂)`
(`A.base = 6`), unit weights `w = v = 1`, `p = q = 2`, `r = 1`, `α = 1 / 4`, `t = 1`,
`T g x = ‖g x‖`, and `g = (A.ball 0).indicator (fun _ ↦ (1 : ℝ))`. -/
theorem exists_joint_witness_sublinear_boundedness :
    ∃ (A : ExpansiveDilation (EuclideanSpace ℝ (Fin 2)))
      (w v : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (p p' q q' r : ℝ≥0∞) (α t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (C_w C₁ C₂ C₀ C_T : ℝ≥0)
      (T : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      p.HolderConjugate p' ∧ q.HolderConjugate q' ∧
      1 < p ∧ p ≠ ∞ ∧ 1 < q ∧ q ≠ ∞ ∧ r ≠ 0 ∧ r ≠ ∞ ∧
      0 < α ∧ α < 1 / q'.toReal ∧ 0 < t ∧
      Measurable w ∧ Measurable v ∧
      (∀ᵐ x ∂volume, 0 < w x) ∧ (∀ᵐ x ∂volume, w x ≠ ∞) ∧
      (∀ᵐ x ∂volume, 0 < v x) ∧ (∀ᵐ x ∂volume, v x ≠ ∞) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), volume (Metric.ball x t) = volume (Metric.ball x₀ t)) ∧
      0 < volume (Metric.ball x₀ t) ∧ volume (Metric.ball x₀ t) ≠ ∞ ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), volume.withDensity w (Metric.ball x t) ≠ ∞) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (volume.withDensity w (Metric.ball x t)) ^ (1 / p.toReal) *
          (volume.withDensity (fun y ↦ w y ^ (1 - p'.toReal)) (Metric.ball x t)) ^
            (1 / p'.toReal) ≤ C_w * volume (Metric.ball x₀ t)) ∧
      (∀ l : ℤ,
        eWeightedAmalgamNorm volume w v p q t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
          C₁ * ENNReal.ofReal (A.base ^ ((l : ℝ) / q.toReal))) ∧
      (∀ l : ℤ,
        eWeightedAmalgamNorm volume (fun y ↦ w y ^ (1 - p'.toReal))
          (fun y ↦ v y ^ (1 - q'.toReal)) p' q' t ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
          C₂ * ENNReal.ofReal (A.base ^ ((l : ℝ) / q'.toReal))) ∧
      HasAnisoKernelDecay A volume w v p q t T C₀ ∧
      IsAmalgamBounded volume w v p q t T C_T ∧
      IsSublinearSeriesOp volume w v p q t T ∧
      MemAnisoHerzAmalgam A volume w v α p q r t g ∧
      MemWeightedAmalgam volume w v p q t g ∧
      0 < eAnisoHerzAmalgamNorm A volume w v α p q r t g ∧
      0 < eAnisoHerzAmalgamNorm A volume w v α p q r t (T g) ∧
      eAnisoHerzAmalgamNorm A volume w v α p q r t (T g) < ∞ := by
  let E₁ := EuclideanSpace ℝ (Fin 2)
  let lam : Fin 2 → ℝ := ![2, 3]
  have hlam : ∀ i : Fin 2, 1 < |lam i| := fun i ↦ by fin_cases i <;> norm_num [lam]
  let A : ExpansiveDilation E₁ := ExpansiveDilation.ofDiagonal lam hlam
  have hbase : A.base = 6 := by
    dsimp only [A]; rw [ExpansiveDilation.ofDiagonal_base]; norm_num [lam, Fin.prod_univ_two]
  have hell : A.ellipsoid = Metric.ball (0 : E₁) 1 :=
    ExpansiveDilation.ofDiagonal_ellipsoid lam hlam
  let w : E₁ → ℝ≥0∞ := fun _ ↦ 1
  let v : E₁ → ℝ≥0∞ := fun _ ↦ 1
  have hw_one : volume.withDensity w = volume := by rw [show w = 1 from rfl, withDensity_one]
  have hv_one : volume.withDensity v = volume := by rw [show v = 1 from rfl, withDensity_one]
  have h22 : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.holderConjugate_iff]; exact ENNReal.inv_two_add_inv_two
  have htwo_real : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  have hw'_eq : (fun y : E₁ ↦ w y ^ (1 - (2 : ℝ≥0∞).toReal)) = w := by ext y; simp [w]
  let C_hi : ℝ≥0 :=
    Real.toNNReal ((A.base ^ A.doublingStep *
      (volume (Metric.ball (0 : E₁) 1)).toReal) ^ (1 / (2 : ℝ≥0∞).toReal))
  let C_lo : ℝ≥0 := ((volume (Metric.ball (0 : E₁) 2)) ^ (1 / (2 : ℝ))).toNNReal
  let C_ball : ℝ≥0 := max C_hi C_lo
  have hball_growth : ∀ l : ℤ,
      eWeightedAmalgamNorm volume w v 2 2 1 ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) ≤
        (C_ball : ℝ≥0∞) * ENNReal.ofReal (A.base ^ ((l : ℝ) / (2 : ℝ≥0∞).toReal)) := by
    intro l
    by_cases hl : 0 ≤ l
    · have hsub0 : Metric.ball (0 : E₁) 1 ⊆ A.ball 0 := by rw [A.ball_zero, hell]
      have hhi := eWeightedAmalgamNorm_ofDiagonal_indicator_anisoBall_le_of_subset hlam
        (p := 2) (q := 2) (by norm_num) ENNReal.coe_ne_top (by norm_num)
        zero_lt_one hsub0 hl
      dsimp only at hhi
      refine hhi.trans (mul_le_mul_left ?_ _)
      have hcoe : (C_hi : ℝ≥0∞) ≤ (C_ball : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_left _ _)
      have hchi :
          ENNReal.ofReal ((A.base ^ A.doublingStep *
            (volume (Metric.ball (0 : E₁) 1)).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)) =
            (C_hi : ℝ≥0∞) := by
        have hnonneg : 0 ≤ (A.base ^ A.doublingStep *
            (volume (Metric.ball (0 : E₁) 1)).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          Real.rpow_nonneg (mul_nonneg (pow_nonneg A.base_pos.le _) ENNReal.toReal_nonneg) _
        rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]
        congr 1
        exact (Real.toNNReal_of_nonneg hnonneg).symm
      exact hchi.trans_le hcoe
    · have hl_neg : l ≤ 0 := by omega
      have hsub_ball1 : A.ball l ⊆ Metric.ball (0 : E₁) 1 :=
        (A.ball_subset_ball_of_le hl_neg).trans (by rw [A.ball_zero, hell])
      have havg_le : ∀ x : E₁,
          weightedLocalLpAvg volume w 2 1 ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) x ≤
            (Metric.ball (0 : E₁) 2).indicator
              (fun _ ↦ ENNReal.ofReal (A.base ^ ((l : ℝ) / (2 : ℝ≥0∞).toReal))) x := by
        intro x
        by_cases hx2 : x ∈ Metric.ball (0 : E₁) 2
        · rw [Set.indicator_of_mem hx2, weightedLocalLpAvg_apply, hw_one, htwo_real]
          have hball_vol : volume (Metric.ball x 1) = volume (Metric.ball (0 : E₁) 1) := by
            simpa using volume.addHaar_ball_of_pos x zero_lt_one
          have hlp_le :
              eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2
                (volume.restrict (Metric.ball x 1)) ≤
                ENNReal.ofReal (A.base ^ ((l : ℝ) / 2)) *
                  (volume (Metric.ball (0 : E₁) 1)) ^ (1 / (2 : ℝ)) := by
            calc eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2
                  (volume.restrict (Metric.ball x 1))
                ≤ eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2 volume :=
                  eLpNorm_mono_measure _ Measure.restrict_le_self
              _ = (volume (A.ball l)) ^ (1 / (2 : ℝ)) := by
                  change eLpNorm _ ((2 : ℝ≥0) : ℝ≥0∞) _ = _
                  rw [eLpNorm_indicator_const (A.measurableSet_ball l).nullMeasurableSet
                    (by norm_num) ENNReal.coe_ne_top]; simp
              _ = ENNReal.ofReal (A.base ^ ((l : ℝ) / 2)) *
                    (volume (Metric.ball (0 : E₁) 1)) ^ (1 / (2 : ℝ)) := by
                  rw [A.volume_ball volume l, hell, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                    ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg A.base_pos.le l) (by norm_num),
                    ← Real.rpow_intCast, ← Real.rpow_mul A.base_pos.le, mul_one_div]
          rw [hball_vol]
          have hb1_pos : volume (Metric.ball (0 : E₁) 1) ≠ 0 :=
            (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
          calc (volume (Metric.ball (0 : E₁) 1)) ^ (-1 / (2 : ℝ)) *
                eLpNorm ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) 2
                  (volume.restrict (Metric.ball x 1))
              ≤ (volume (Metric.ball (0 : E₁) 1)) ^ (-1 / (2 : ℝ)) *
                  (ENNReal.ofReal (A.base ^ ((l : ℝ) / 2)) *
                    (volume (Metric.ball (0 : E₁) 1)) ^ (1 / (2 : ℝ))) :=
                mul_le_mul_right hlp_le _
            _ = ENNReal.ofReal (A.base ^ ((l : ℝ) / 2)) := by
                rw [← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc,
                  ← ENNReal.rpow_add _ _ hb1_pos measure_ball_lt_top.ne,
                  show (-1 / (2 : ℝ) + 1 / (2 : ℝ)) = 0 by ring, ENNReal.rpow_zero, mul_one]
        · rw [Set.indicator_of_notMem hx2, weightedLocalLpAvg_apply, hw_one]
          have hdisj : Disjoint (Metric.ball x 1) (A.ball l) := by
            rw [Set.disjoint_left]; intro y hyx hyl; apply hx2
            have hy1 := hsub_ball1 hyl; rw [Metric.mem_ball] at hyx hy1 ⊢
            calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
              _ < 1 + 1 := add_lt_add (dist_comm y x ▸ hyx) hy1
              _ = 2 := by norm_num
          have hae :
              (A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume.restrict (Metric.ball x 1)]
                (0 : E₁ → ℝ≥0∞) := by
            rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
            exact Filter.Eventually.of_forall fun y hy ↦ by simp [Set.disjoint_left.mp hdisj hy]
          rw [eLpNorm_congr_ae hae, eLpNorm_zero, mul_zero]
      have hf_meas : AEStronglyMeasurable ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞))) volume :=
        (measurable_const.indicator (A.measurableSet_ball l)).aestronglyMeasurable
      have hlo_top : (volume (Metric.ball (0 : E₁) 2)) ^ (1 / (2 : ℝ)) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
      calc eWeightedAmalgamNorm volume w v 2 2 1 ((A.ball l).indicator (fun _ ↦ (1 : ℝ≥0∞)))
          ≤ eLpNorm ((Metric.ball (0 : E₁) 2).indicator
              (fun _ ↦ ENNReal.ofReal (A.base ^ ((l : ℝ) / (2 : ℝ≥0∞).toReal)))) 2
              (volume.withDensity v) := by
            rw [eWeightedAmalgamNorm_def]
            exact eLpNorm_mono_eNorm
              (aestronglyMeasurable_weightedLocalLpAvg measurable_const v 2 1 hf_meas)
              havg_le
        _ ≤ (C_ball : ℝ≥0∞) * ENNReal.ofReal (A.base ^ ((l : ℝ) / (2 : ℝ≥0∞).toReal)) := by
            rw [hv_one]
            change eLpNorm _ ((2 : ℝ≥0) : ℝ≥0∞) _ ≤ _
            rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
              (by norm_num) ENNReal.coe_ne_top, mul_comm, htwo_real]
            refine mul_le_mul_left ?_ _
            have hcoe : (C_lo : ℝ≥0∞) ≤ (C_ball : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_right _ _)
            rwa [ENNReal.coe_toNNReal hlo_top] at hcoe
  let T : (E₁ → ℝ) → (E₁ → ℝ) := fun f x ↦ ‖f x‖
  let g : E₁ → ℝ := (A.ball 0).indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_const.indicator (A.measurableSet_ball 0)
  have hTg_eq : T g = g := by
    ext x; dsimp only [T, g]
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
  have hg_amalg : MemWeightedAmalgam volume w v 2 2 1 g := by
    refine ⟨by rw [hw_one]; exact hg_meas, ?_⟩
    have hnorm_eq :
        eWeightedAmalgamNorm volume w v 2 2 1 g =
          eWeightedAmalgamNorm volume w v 2 2 1 ((A.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
      have hen : (fun y ↦ ‖g y‖ₑ) = (A.ball 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y; dsimp only [g]; by_cases hy : y ∈ A.ball 0
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; simp
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
      simp only [eWeightedAmalgamNorm_def, weightedLocalLpAvg_def, hw_one]
      congr 1; ext x; congr 1
      rw [← eLpNorm_eNorm g hg_meas.restrict, hen]
    rw [hnorm_eq]
    exact (hball_growth 0).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hg_herz_top : eAnisoHerzAmalgamNorm A volume w v (1 / 4) 2 2 1 1 g < ∞ := by
    rw [eAnisoHerzAmalgamNorm_eq_tsum (r := 1) (by norm_num) ENNReal.coe_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
    rw [← (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable
      (s := {k : ℤ | k ≤ 0}))]
    have hpos_zero :
        (∑' k : ↑({k : ℤ | k ≤ 0}ᶜ), ENNReal.ofReal (A.base ^ ((k.1 : ℝ) * (1 / 4))) *
          eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k.1).indicator g)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      have hk1 : 0 ≤ k.1 - 1 := by
        have := k.2; simp only [Set.mem_compl_iff, mem_ofPred_eq] at this; omega
      have hind0 : (A.shell k.1).indicator g = 0 := by
        ext x; by_cases hxk : x ∈ A.shell k.1
        · have hx_not : x ∉ A.ball 0 := fun hx0 ↦
            (A.mem_shell_iff.mp hxk).2 (A.ball_subset_ball_of_le hk1 hx0)
          rw [Set.indicator_of_mem hxk, Pi.zero_apply]; dsimp only [g]
          rw [Set.indicator_of_notMem hx_not]
        · rw [Set.indicator_of_notMem hxk, Pi.zero_apply]
      simp [hind0]
    have hneg_lt :
        (∑' k : ↑{k : ℤ | k ≤ 0}, ENNReal.ofReal (A.base ^ ((k.1 : ℝ) * (1 / 4))) *
          eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k.1).indicator g)) < ∞ := by
      have hterm : ∀ k : ↑{k : ℤ | k ≤ 0},
          ENNReal.ofReal (A.base ^ ((k.1 : ℝ) * (1 / 4))) *
            eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k.1).indicator g) ≤
            (C_ball : ℝ≥0∞) * ENNReal.ofReal (A.base ^ (((k.1 - 0 : ℤ) : ℝ) * (3 / 4))) := by
        intro k
        have hshell_le :
            eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k.1).indicator g) ≤
              eWeightedAmalgamNorm volume w v 2 2 1 ((A.ball k.1).indicator (fun _ ↦ (1 : ℝ≥0∞)))
                := by
          refine eWeightedAmalgamNorm_mono_ae measurable_const v
            (hg_meas.indicator (A.measurableSet_shell k.1)) ?_
          refine Filter.Eventually.of_forall fun x ↦ ?_
          by_cases hxk : x ∈ A.shell k.1
          · rw [Set.indicator_of_mem hxk, Set.indicator_of_mem (A.shell_subset_ball k.1 hxk),
              eNorm_eq_self]
            dsimp only [g]; by_cases hx0 : x ∈ A.ball 0
            · rw [Set.indicator_of_mem hx0]; simp
            · rw [Set.indicator_of_notMem hx0]; simp
          · rw [Set.indicator_of_notMem hxk]; simp
        calc ENNReal.ofReal (A.base ^ ((k.1 : ℝ) * (1 / 4))) *
              eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k.1).indicator g)
            ≤ ENNReal.ofReal (A.base ^ ((k.1 : ℝ) * (1 / 4))) *
                ((C_ball : ℝ≥0∞) * ENNReal.ofReal (A.base ^ ((k.1 : ℝ) / (2 : ℝ≥0∞).toReal))) :=
              mul_le_mul_right (hshell_le.trans (hball_growth k.1)) _
          _ = (C_ball : ℝ≥0∞) * ENNReal.ofReal (A.base ^ (((k.1 - 0 : ℤ) : ℝ) * (3 / 4))) := by
              rw [htwo_real, mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg A.base_pos.le _),
                ← Real.rpow_add A.base_pos, sub_zero]; congr 3; ring
      calc (∑' k : ↑{k : ℤ | k ≤ 0}, ENNReal.ofReal (A.base ^ ((k.1 : ℝ) * (1 / 4))) *
            eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k.1).indicator g))
          ≤ (C_ball : ℝ≥0∞) *
              ∑' k : ↑{k : ℤ | k ≤ 0}, ENNReal.ofReal (A.base ^ (((k.1 - 0 : ℤ) : ℝ) * (3 / 4))) :=
            (tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left
        _ < ∞ :=
            (mul_le_mul_right (tsum_base_rpow_lower_le A.one_lt_base (by norm_num) 0) _).trans_lt
              (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    rw [add_comm, hpos_zero, zero_add]; exact hneg_lt
  have hg_herz_pos : 0 < eAnisoHerzAmalgamNorm A volume w v (1 / 4) 2 2 1 1 g := by
    have h0_le :
        ENNReal.ofReal (A.base ^ (((0 : ℤ) : ℝ) * (1 / 4))) *
          eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell 0).indicator g) ≤
          eAnisoHerzAmalgamNorm A volume w v (1 / 4) 2 2 1 1 g := by
      rw [eAnisoHerzAmalgamNorm_def]
      change _ ≤ eFamLpNorm 1 _
      exact le_eFamLpNorm zero_lt_one (fun k : ℤ ↦ ENNReal.ofReal (A.base ^ ((k : ℝ) * (1 / 4))) *
        eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell k).indicator g)) 0
    have hshell0_ne : eWeightedAmalgamNorm volume w v 2 2 1 ((A.shell 0).indicator g) ≠ 0 := by
      intro hzero
      have hae0 := ae_eq_zero_of_eWeightedAmalgamNorm_eq_zero_local
        measurable_const (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) (by norm_num)
        (by norm_num) zero_lt_one (fun x ↦ by rw [hw_one]; exact measure_ball_lt_top.ne) hzero
      rw [hw_one] at hae0
      have hshell_vol0 : volume (A.shell 0) = 0 := by
        have hsub : A.shell 0 ⊆ {y : E₁ | (A.shell 0).indicator g y ≠ 0} := by
          intro y hy
          have hy0 : y ∈ A.ball 0 := A.shell_subset_ball 0 hy
          rw [mem_ofPred_eq, Set.indicator_of_mem hy]
          dsimp only [g]; rw [Set.indicator_of_mem hy0]; norm_num
        exact le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae0).le) bot_le
      have hvol_shell : 0 < volume (A.shell 0) := by
        rw [ExpansiveDilation.shell_def, show (0 : ℤ) - 1 = -1 by norm_num,
          measure_sdiff (A.ball_subset_ball_of_le (by omega : (-1 : ℤ) ≤ 0))
            (A.measurableSet_ball (-1)).nullMeasurableSet]
        · rw [A.volume_ball volume 0, A.volume_ball volume (-1), hbase]
          have hb1_pos : 0 < volume A.ellipsoid := by
            rw [hell]; exact Metric.measure_ball_pos volume 0 zero_lt_one
          have hb1_top : volume A.ellipsoid ≠ ∞ := by rw [hell]; exact measure_ball_lt_top.ne
          have hsixth : ENNReal.ofReal ((6 : ℝ) ^ (-1 : ℤ)) = ENNReal.ofReal (1 / 6) := by norm_num
          have hsixth_lt : ENNReal.ofReal (1 / 6) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
          rw [zpow_zero, ENNReal.ofReal_one, one_mul, hsixth]
          have hlt : ENNReal.ofReal (1 / 6) * volume A.ellipsoid < volume A.ellipsoid := by
            simpa [mul_comm] using ENNReal.mul_lt_mul_right hb1_pos.ne' hb1_top hsixth_lt
          exact tsub_pos_of_lt hlt
        · rw [A.volume_ball volume (-1), hell]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
      exact hvol_shell.ne' hshell_vol0
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos A.base_pos _)).ne'
      hshell0_ne).trans_le h0_le
  refine ⟨A, w, v, 2, 2, 2, 2, 1, 1 / 4, 1, 0, 1, C_ball, C_ball, 1, 1, T, g,
    h22, h22, by norm_num, ENNReal.coe_ne_top, by norm_num, ENNReal.coe_ne_top,
    by norm_num, ENNReal.coe_ne_top, by norm_num, by rw [htwo_real]; norm_num, zero_lt_one,
    measurable_const, measurable_const,
    Filter.Eventually.of_forall fun _ ↦ zero_lt_one,
    Filter.Eventually.of_forall fun _ ↦ ENNReal.one_ne_top,
    Filter.Eventually.of_forall fun _ ↦ zero_lt_one,
    Filter.Eventually.of_forall fun _ ↦ ENNReal.one_ne_top,
    fun x ↦ by simpa using volume.addHaar_ball_of_pos x zero_lt_one,
    Metric.measure_ball_pos volume 0 zero_lt_one, measure_ball_lt_top.ne,
    fun x ↦ by rw [hw_one]; exact measure_ball_lt_top.ne,
    ?_, hball_growth, fun l ↦ by rw [hw'_eq]; exact hball_growth l,
    ?_, ?_, ?_, ⟨by rw [hw_one]; exact hg_meas, hg_herz_top⟩, hg_amalg,
    hg_herz_pos, by rwa [hTg_eq], by rwa [hTg_eq]⟩
  · intro x; rw [hw'_eq, hw_one, htwo_real]
    have hb_pos : volume (Metric.ball x 1) ≠ 0 :=
      (Metric.measure_ball_pos volume x zero_lt_one).ne'
    rw [← ENNReal.rpow_add _ _ hb_pos measure_ball_lt_top.ne,
      show (1 / (2 : ℝ) + 1 / (2 : ℝ)) = 1 by ring, ENNReal.rpow_one, ENNReal.coe_one, one_mul]
    exact (volume.addHaar_ball_of_pos x zero_lt_one).le.trans (by simp)
  · intro f _ _ x hx_not
    have hfx : f x = 0 := Function.notMem_support.mp fun hx ↦ hx_not (subset_closure hx)
    simp [T, hfx]
  · intro f hf
    have hf_meas : AEStronglyMeasurable f volume := by have h1 := hf.1; rwa [hw_one] at h1
    refine ⟨by rw [hw_one]; exact hf_meas.norm, ?_⟩
    rw [ENNReal.coe_one, one_mul]
    exact eWeightedAmalgamNorm_mono_ae measurable_const v hf_meas.norm
      (Filter.Eventually.of_forall fun x ↦ by simp [T])
  · refine ⟨fun c h x ↦ by simp [T, Real.eNorm_eq_ofReal_abs], ?_⟩
    intro f u _ _ hsum _
    filter_upwards [hsum] with x hx
    simp only [T, eNorm_norm, hx]
    by_cases hs : Summable fun j : ℤ ↦ u j x
    · simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ abs_nonneg _) hs.abs]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs.norm)
    · rw [tsum_eq_zero_of_not_summable hs]; simp

end WitnessTheorem

end Papers.arxiv_2607_01260
