module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BastianiCalculus
public import PaperLib.Geometry.Lie.FrechetManifold
public import Papers.arxiv_2602_10926.BastianiCalculus
public import Papers.arxiv_2602_10926.ConstCoeffGroup
public import Papers.arxiv_2602_10926.FrechetLieDefs

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Regular Fréchet Lie Group $\mathfrak{D}_c$, Lie Algebra $\mathfrak{d}_c$, and Examples

This module completes Chapter 7 of Philipp J. di Dio, *Linear Operators on Polynomials and
$K$-Positivity Preserver -- A journey from analysis to algebra and back* (`arXiv:2602.10926v1`),
under standard Lean axioms:

1. **Coordinate $C^m$ / Bastiani Smoothness & Fréchet Structure**: equivalence between Bastiani
   $C^m$ / $C^\infty$ differentiability (`BastianiDiff.ContDiffOnNat` / `BastianiDiff.ContDiff ⊤`)
   of curves `F : ℝ → ConstCoeffSeries n` (and into `constCoeffLieAlg n`) and `ContDiff ℝ m` /
   `ContDiff ℝ ∞` of every coordinate function `t ↦ MvPowerSeries.coeff α (F t)`, plus Fréchet
   space, metrizability, abelian commutator Lie algebra, and infinite-dimensionality (`[NeZero n]`)
   of `constCoeffLieAlg n`.
2. **Smooth Operations on $\mathfrak{D}_c$ and $\mathfrak{d}_c$**: global Fréchet manifold
   chart `constCoeffGroupManifold` via `constCoeffGroupSubOneHomeomorph` (`A ↦ A.val - 1`),
   smooth transition compatibility with `constCoeffExpHomeomorph.symm` (`constCoeffLog`),
   smoothness of `(A, B) ↦ A * B⁻¹`, `constCoeffExp`, and `constCoeffLog`, tangent derivative
   `(d/dt)|_{t=0} exp(t • u) = u`, and disjointness of $\mathfrak{d}_c$ and $\mathfrak{D}_c$.
3. **Regular Fréchet Lie Group Theorem for $\mathfrak{D}_c$**: exponential-type group structure,
   Omori $C^1$-regularity proved directly via the logarithmic curve $\tilde{f}(t) = \log F(t)$,
   `IsFrechetLieGroup` for all `n : ℕ`, and `IsRegularFrechetLieGroup` for `[NeZero n]`.
4. **Degree-$3$ Univariate Examples ($n = 1, d = 3$) and Chapter 7 Problems**: explicit
   multiplication, inversion, $4 \times 4$ matrix representation in $\{1, x, x^2, x^3\}$,
   nilpotency, truncated exponential and logarithm formulas, and both chapter problems.

## Main declarations

- `Papers.«arxiv-2602.10926».hasIterBastianiDerivOn_constCoeffSeries_iff_forall_coeff_contDiff`,
  `Papers.«arxiv-2602.10926».isBastianiSmooth_constCoeffSeries_iff_forall_coeff_contDiff`,
  `Papers.«arxiv-2602.10926».instIsFrechetSpaceConstCoeffLieAlg`,
  `Papers.«arxiv-2602.10926».not_finiteDimensional_constCoeffLieAlg`
- `Papers.«arxiv-2602.10926».constCoeffGroupSubOneHomeomorph`,
  `Papers.«arxiv-2602.10926».constCoeffGroupManifold`,
  `Papers.«arxiv-2602.10926».smooth_constCoeffGroup_div`,
  `Papers.«arxiv-2602.10926».smooth_constCoeffExp`,
  `Papers.«arxiv-2602.10926».hasTVSDerivAt_constCoeffExp_smul_zero`,
  `Papers.«arxiv-2602.10926».disjoint_constCoeffLieAlg_constCoeffGroupSet`,
  `Papers.«arxiv-2602.10926».smooth_constCoeffLog`
- `Papers.«arxiv-2602.10926».isExponentialTypeGroup_constCoeffGroup`,
  `Papers.«arxiv-2602.10926».isOmoriC1Curve_constCoeffGroup_iff_log_c1`,
  `Papers.«arxiv-2602.10926».omoriC1Space_constCoeffGroup_eq_frechetC1`,
  `Papers.«arxiv-2602.10926».isFrechetLieGroup_constCoeffGroup`,
  `Papers.«arxiv-2602.10926».isRegularFrechetLieGroup_constCoeffGroup`,
  `Papers.«arxiv-2602.10926».main_constCoeff_regularFrechetLieGroup`
- `Papers.«arxiv-2602.10926».exm_n1d3_mul_coeffs`,
  `Papers.«arxiv-2602.10926».exm_n1d3_inv_coeffs`,
  `Papers.«arxiv-2602.10926».matExm3`, `Papers.«arxiv-2602.10926».toMatrix_exm3`,
  `Papers.«arxiv-2602.10926».matExm3_sub_one_pow_four`,
  `Papers.«arxiv-2602.10926».expDeg_op1d3Lie`, `Papers.«arxiv-2602.10926».logDeg_op1d3Group`,
  `Papers.«arxiv-2602.10926».problem_ch7_exp_example`,
  `Papers.«arxiv-2602.10926».problem_ch7_log_example`

## Source correspondence

- Chapter 7, §§7.2–7.4 and Problems of `arXiv:2602.10926v1`:
  Example 97 (Eq. (25)), Example 100 (Eq. (30),
  Eq. (31), Eq. (32)), Corollary 103 (i)–(iii),
  Theorem 104 (Eq. (33)), coordinate $C^m$ remark (L4019–4024),
  and Chapter 7 Problems 1–2 (L4031–4046).

See `README.md#formalization-notes` for notes on Corollary 103 (iii).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open Filter Function MvPolynomial Set Topology
open scoped ContDiff MvPowerSeries.WithPiTopology PiCountable Uniformity

/-! ### 1. Coordinate $C^m$ Smoothness and Fréchet / Metric / Lie Structure -/

section CoordinateSmoothnessAndFrechet

private lemma hasFDerivAt_of_bastianiDeriv_finiteDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {D : E → E →ₗ[ℝ] ℝ}
    (hd : ∀ x v : E, HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (D x v) 0)
    (hc : Continuous (fun p : E × E ↦ D p.1 p.2)) (x : E) :
    HasFDerivAt g (D x).toContinuousLinearMap x := by
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  let L : E →L[ℝ] ℝ := (D x).toContinuousLinearMap
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  let B : ℝ := ∑ i : Fin d, ‖(b.coord i).toContinuousLinearMap‖
  let η : ℝ := ε / (B + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hcont_i : ∀ i : Fin d,
      ∀ᶠ y in 𝓝 x, |D y (b i) - D x (b i)| ≤ η := fun i ↦ by
    have hci : Continuous fun y : E ↦ D y (b i) :=
      hc.comp (continuous_id.prodMk continuous_const)
    have hmem : {r : ℝ | |r - D x (b i)| < η} ∈ 𝓝 (D x (b i)) :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        |>.mem_nhds (by simp [hη])
    exact Filter.eventually_of_mem (hci.continuousAt.preimage_mem_nhds hmem) fun y hy ↦
      le_of_lt hy
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, |D y (b i) - D x (b i)| ≤ η :=
    Filter.eventually_all.mpr hcont_i
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hall
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with h hh_ball
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh_ball
  let γ : ℝ → ℝ := fun s ↦ g (x + s • h) - s * D x h
  have hγ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (D (x + s • h) h - D x h) (Set.Icc 0 1) s := fun s _ ↦ by
    have hshift : HasDerivAt (fun u : ℝ ↦ g (x + u • h)) (D (x + s • h) h) s := by
      have h0 := hd (x + s • h) h
      rw [hasDerivAt_iff_tendsto_slope_zero] at h0 ⊢
      simpa only [zero_add, zero_smul, add_zero, add_smul, add_assoc] using h0
    have hid : HasDerivAt (fun u : ℝ ↦ u * D x h) (D x h) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (D x h)
    exact (hshift.sub hid).hasDerivWithinAt
  have hγ_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1, |D (x + s • h) h - D x h| ≤ (η * B) * ‖h‖ := by
    intro s hs
    have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.le
    have hy_ball : x + s • h ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs_abs).trans_lt hh_norm
    have hbi := hδ_ball hy_ball
    have hrepr : h = ∑ i : Fin d, b.repr h i • b i := (b.sum_repr h).symm
    have hexp : D (x + s • h) h - D x h =
        ∑ i : Fin d, b.repr h i * (D (x + s • h) (b i) - D x (b i)) := by
      calc D (x + s • h) h - D x h
          = D (x + s • h) (∑ i : Fin d, b.repr h i • b i) -
              D x (∑ i : Fin d, b.repr h i • b i) := by rw [← hrepr]
        _ = ∑ i : Fin d, b.repr h i * (D (x + s • h) (b i) - D x (b i)) := by
            rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, mul_sub]
    rw [hexp]
    calc |∑ i : Fin d, b.repr h i * (D (x + s • h) (b i) - D x (b i))|
        ≤ ∑ i : Fin d, |b.repr h i * (D (x + s • h) (b i) - D x (b i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |b.repr h i| * |D (x + s • h) (b i) - D x (b i)| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin d, (‖(b.coord i).toContinuousLinearMap‖ * ‖h‖) * η := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hbi i) (abs_nonneg _) (by positivity)
          simpa only [Real.norm_eq_abs, Module.Basis.coord_apply,
            LinearMap.coe_toContinuousLinearMap'] using
            (b.coord i).toContinuousLinearMap.le_opNorm h
      _ = (η * B) * ‖h‖ := by
          dsimp only [B]; simp_rw [mul_assoc, ← Finset.sum_mul]; ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hγ_deriv fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using hγ_bound s hs
  have hγ10 : γ 1 - γ 0 = g (x + h) - g x - L h := by
    simp [γ, L]; ring
  rw [Real.norm_eq_abs, ← hγ10, ← Real.norm_eq_abs]
  refine hmvt.trans ?_
  have hle : η * B ≤ ε := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg h)

/-- On any finite-dimensional real normed space `E`, global Bastiani differentiability of order
`m : ℕ` for `g : E → ℝ` coincides with `_root_.ContDiff ℝ (m : ℕ) g`. -/
theorem hasIterBastianiDerivOn_univ_finiteDimensional_iff_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {g : E → ℝ} :
    BastianiDiff.ContDiffOnNat m g Set.univ ↔ _root_.ContDiff ℝ (m : ℕ) g := by
  induction m generalizing E with
  | zero =>
    rw [BastianiDiff.contDiffOnNat_zero, continuousOn_univ, Nat.cast_zero, contDiff_zero]
  | succ m ih =>
    have huniv : (Set.univ : Set E) ×ˢ (Set.univ : Set E) = Set.univ := Set.univ_prod_univ
    constructor
    · intro hsucc
      obtain ⟨_, df, hdf_d, hdf_i⟩ := BastianiDiff.contDiffOnNat_succ.mp hsucc
      rw [huniv] at hdf_i
      have hΦ_cd : _root_.ContDiff ℝ (m : ℕ) (fun p : E × E ↦ df p.1 p.2) := ih.mp hdf_i
      have hd : ∀ x v : E, HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (df x v) 0 :=
        fun x v ↦ (BastianiDiff.hasDirectionalDerivAt_iff.mp (hdf_d x (Set.mem_univ x))) v
      have hfderiv : ∀ x : E, HasFDerivAt g (df x) x :=
        hasFDerivAt_of_bastianiDeriv_finiteDim (D := fun x ↦ (df x).toLinearMap) hd
          hΦ_cd.continuous
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x ↦ (hfderiv x).differentiableAt, by simp, fun y ↦ ?_⟩
      have hfun : (fun x : E ↦ fderiv ℝ g x y) = fun x ↦ df x y :=
        _root_.funext fun x ↦ by rw [(hfderiv x).fderiv]
      rw [hfun]
      exact hΦ_cd.comp (contDiff_id.prodMk contDiff_const)
    · intro hg
      exact BastianiDiff.contDiffOn_nat_iff.mp
        (BastianiDiff.contDiff_iff_contDiffOn_univ.mp (BastianiDiff.ContDiff.of_normed hg))

/-- For `f : ℝ → ℝ` and `m : ℕ`, `BastianiDiff.ContDiffOnNat m f Set.univ ↔ ContDiff ℝ (m : ℕ) f`.
-/
theorem hasIterBastianiDerivOn_univ_real_iff_contDiff {m : ℕ} {f : ℝ → ℝ} :
    BastianiDiff.ContDiffOnNat m f Set.univ ↔ _root_.ContDiff ℝ (m : ℕ) f :=
  hasIterBastianiDerivOn_univ_finiteDimensional_iff_contDiff

/-- For `f : ℝ → ℝ`, `BastianiDiff.ContDiff ⊤ f ↔ ContDiff ℝ ∞ f`. -/
theorem isBastianiSmooth_real_iff_contDiff {f : ℝ → ℝ} :
    BastianiDiff.ContDiff ⊤ f ↔ _root_.ContDiff ℝ ∞ f := by
  rw [BastianiDiff.contDiff_iff_contDiffOn_univ, BastianiDiff.contDiffOn_top_iff, contDiff_infty]
  exact forall_congr' fun _ ↦ hasIterBastianiDerivOn_univ_real_iff_contDiff

private theorem contDiff_constCoeffSeries_iff_pi {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {n : ℕ} {k : ℕ∞} {F : E → ConstCoeffSeries n} :
    BastianiDiff.ContDiff k F ↔
      ∀ α : Fin n →₀ ℕ, BastianiDiff.ContDiff k (fun x : E ↦ MvPowerSeries.coeff α (F x)) := by
  let e := (seqEquivMvPowerSeries n ℝ).symm
  have h1 : BastianiDiff.ContDiff k F ↔ BastianiDiff.ContDiff k (fun x : E ↦ e (F x)) := by
    simp_rw [BastianiDiff.contDiff_iff_contDiffOn_univ]
    refine ⟨fun h ↦ h.clm_comp e.toContinuousLinearMap, fun h ↦ ?_⟩
    refine (h.clm_comp e.symm.toContinuousLinearMap).congr isOpen_univ fun x _ ↦ ?_
    exact (e.symm_apply_apply (F x)).symm
  rw [h1, BastianiDiff.contDiff_pi]
  simp_rw [e, seqEquivMvPowerSeries_symm_apply]

/-- A curve `F : ℝ → ConstCoeffSeries n` is Bastiani-$C^m$ (`m : ℕ`) if and only if every
coordinate function `t ↦ MvPowerSeries.coeff α (F t)` is `ContDiff ℝ (m : ℕ)`. -/
theorem hasIterBastianiDerivOn_constCoeffSeries_iff_forall_coeff_contDiff
    {n m : ℕ} {F : ℝ → ConstCoeffSeries n} :
    BastianiDiff.ContDiffOnNat m F Set.univ ↔
      ∀ α : Fin n →₀ ℕ, _root_.ContDiff ℝ (m : ℕ) (fun t : ℝ ↦ MvPowerSeries.coeff α (F t)) := by
  rw [← BastianiDiff.contDiffOn_nat_iff, ← BastianiDiff.contDiff_iff_contDiffOn_univ,
    contDiff_constCoeffSeries_iff_pi]
  refine forall_congr' fun α ↦ ?_
  rw [BastianiDiff.contDiff_iff_contDiffOn_univ, BastianiDiff.contDiffOn_nat_iff,
    hasIterBastianiDerivOn_univ_real_iff_contDiff]

/-- A curve `F : ℝ → ConstCoeffSeries n` is Bastiani-smooth ($C^\infty$) if and only if every
coordinate function `t ↦ MvPowerSeries.coeff α (F t)` is `ContDiff ℝ ∞`. -/
theorem isBastianiSmooth_constCoeffSeries_iff_forall_coeff_contDiff
    {n : ℕ} {F : ℝ → ConstCoeffSeries n} :
    BastianiDiff.ContDiff ⊤ F ↔
      ∀ α : Fin n →₀ ℕ, _root_.ContDiff ℝ ∞ (fun t : ℝ ↦ MvPowerSeries.coeff α (F t)) := by
  rw [contDiff_constCoeffSeries_iff_pi]
  exact forall_congr' fun _ ↦ isBastianiSmooth_real_iff_contDiff

/-- A curve `F : ℝ → constCoeffLieAlg n` is Bastiani-$C^m$ (`m : ℕ`) if and only if every
coordinate function `t ↦ MvPowerSeries.coeff α (F t).1` is `ContDiff ℝ (m : ℕ)`. -/
theorem hasIterBastianiDerivOn_constCoeffLieAlg_iff_forall_coeff_contDiff
    {n m : ℕ} {F : ℝ → constCoeffLieAlg n} :
    BastianiDiff.ContDiffOnNat m F Set.univ ↔
      ∀ α : Fin n →₀ ℕ,
        _root_.ContDiff ℝ (m : ℕ) (fun t : ℝ ↦ MvPowerSeries.coeff α (F t).1) := by
  rw [← BastianiDiff.contDiffOn_nat_iff,
    ← BastianiDiff.contDiffOn_subtypeVal_iff (isClosed_constCoeffLieAlg n) isOpen_univ,
    BastianiDiff.contDiffOn_nat_iff,
    hasIterBastianiDerivOn_constCoeffSeries_iff_forall_coeff_contDiff]

/-- A curve `F : ℝ → constCoeffLieAlg n` is Bastiani-smooth ($C^\infty$) if and only if every
coordinate function `t ↦ MvPowerSeries.coeff α (F t).1` is `ContDiff ℝ ∞`. -/
theorem isBastianiSmooth_constCoeffLieAlg_iff_forall_coeff_contDiff
    {n : ℕ} {F : ℝ → constCoeffLieAlg n} :
    BastianiDiff.ContDiff ⊤ F ↔
      ∀ α : Fin n →₀ ℕ,
        _root_.ContDiff ℝ ∞ (fun t : ℝ ↦ MvPowerSeries.coeff α (F t).1) := by
  rw [BastianiDiff.contDiff_iff_contDiffOn_univ,
    ← BastianiDiff.contDiffOn_subtypeVal_iff (isClosed_constCoeffLieAlg n) isOpen_univ,
    ← BastianiDiff.contDiff_iff_contDiffOn_univ,
    isBastianiSmooth_constCoeffSeries_iff_forall_coeff_contDiff]

/-- A map `F : E → ConstCoeffSeries n` from any real topological vector space `E` is
Bastiani-smooth if and only if every coordinate map `x ↦ MvPowerSeries.coeff α (F x)` is
Bastiani-smooth. -/
theorem isBastianiSmooth_into_constCoeffSeries_iff {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {n : ℕ} {F : E → ConstCoeffSeries n} :
    BastianiDiff.ContDiff ⊤ F ↔
      ∀ α : Fin n →₀ ℕ, BastianiDiff.ContDiff ⊤ (fun x : E ↦ MvPowerSeries.coeff α (F x)) :=
  contDiff_constCoeffSeries_iff_pi

/-- A map `F : E → constCoeffLieAlg n` from any real topological vector space `E` is
Bastiani-smooth if and only if every coordinate map `x ↦ MvPowerSeries.coeff α (F x).1` is
Bastiani-smooth. -/
theorem isBastianiSmooth_into_constCoeffLieAlg_iff {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {n : ℕ} {F : E → constCoeffLieAlg n} :
    BastianiDiff.ContDiff ⊤ F ↔
      ∀ α : Fin n →₀ ℕ,
        BastianiDiff.ContDiff ⊤ (fun x : E ↦ MvPowerSeries.coeff α (F x).1) := by
  rw [BastianiDiff.contDiff_iff_contDiffOn_univ,
    ← BastianiDiff.contDiffOn_subtypeVal_iff (isClosed_constCoeffLieAlg n) isOpen_univ,
    ← BastianiDiff.contDiff_iff_contDiffOn_univ,
    isBastianiSmooth_into_constCoeffSeries_iff]

/-- First-order Bastiani differentiability of a curve `γ : ℝ → E` into a real TVS `E` is
equivalent to admitting a continuous `HasTVSDerivAt` derivative everywhere on `ℝ`. -/
theorem hasIterBastianiDerivOn_one_curve_iff {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {γ : ℝ → E} :
    BastianiDiff.ContDiffOnNat 1 γ Set.univ ↔
      ∃ γ' : ℝ → E, Continuous γ' ∧ ∀ t : ℝ, HasTVSDerivAt γ (γ' t) t := by
  rw [BastianiDiff.contDiffOnNat_succ]
  simp_rw [BastianiDiff.contDiffOnNat_zero, Set.univ_prod_univ, continuousOn_univ]
  constructor
  · rintro ⟨_, df, hdf_d, hdf_c⟩
    refine ⟨fun t ↦ df t 1, hdf_c.comp (continuous_id.prodMk continuous_const), fun t ↦ ?_⟩
    have h0 := (BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mp (hdf_d t trivial)) 1
    rw [hasTVSDerivAt_iff]
    simpa only [smul_eq_mul, mul_one] using h0
  · rintro ⟨γ', hγ'_c, hγ'_d⟩
    have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ'_d t).continuousAt
    refine ⟨hγ_c, fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (γ' t),
      fun t _ ↦ BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mpr fun v ↦ ?_, ?_⟩
    · have haff := hasTVSDerivAt_iff.mp ((hγ'_d (t + v * 0)).comp_affine t v 0)
      simpa only [mul_zero, zero_mul, add_zero, zero_add, smul_eq_mul, mul_comm v,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using haff
    · change Continuous fun p : ℝ × ℝ ↦ p.2 • γ' p.1
      exact continuous_snd.smul (hγ'_c.comp continuous_fst)

/-- The closed subspace `constCoeffLieAlg n` of `ConstCoeffSeries n` is a real Fréchet space. -/
instance instIsFrechetSpaceConstCoeffLieAlg (n : ℕ) :
    IsFrechetSpace ℝ (constCoeffLieAlg n) := by
  let _ : IsFrechetSpace ℝ (ConstCoeffSeries n) := isFrechetSpace_mvPowerSeries n ℝ
  exact IsFrechetSpace.submodule_of_isClosed (isClosed_constCoeffLieAlg n)

instance instIsUniformAddGroupConstCoeffLieAlg (n : ℕ) :
    IsUniformAddGroup (constCoeffLieAlg n) :=
  (instIsFrechetSpaceConstCoeffLieAlg n).isUniformAddGroup

instance instLocallyConvexSpaceConstCoeffLieAlg (n : ℕ) :
    LocallyConvexSpace ℝ (constCoeffLieAlg n) :=
  (instIsFrechetSpaceConstCoeffLieAlg n).locallyConvexSpace

instance instCompleteSpaceConstCoeffLieAlg (n : ℕ) :
    CompleteSpace (constCoeffLieAlg n) :=
  (instIsFrechetSpaceConstCoeffLieAlg n).completeSpace

/-- Commutator Lie bracket `[A, B] = A * B - B * A` on `constCoeffLieAlg n`. -/
@[nolint defsWithUnderscore]
instance instBracketConstCoeffLieAlg (n : ℕ) :
    Bracket (constCoeffLieAlg n) (constCoeffLieAlg n) :=
  ⟨fun x y ↦ ⟨x.1 * y.1 - y.1 * x.1,
    sub_mem (constCoeffLieAlg_mul_mem x.2 y.2) (constCoeffLieAlg_mul_mem y.2 x.2)⟩⟩

@[simp, grind =]
theorem constCoeffLieAlg_bracket_eq_zero {n : ℕ} (x y : constCoeffLieAlg n) :
    ⁅x, y⁆ = 0 :=
  Subtype.ext (by change x.1 * y.1 - y.1 * x.1 = 0; rw [mul_comm, sub_self])

/-- `constCoeffLieAlg n` is a Lie ring under the commutator bracket. -/
@[nolint defsWithUnderscore]
instance instLieRingConstCoeffLieAlg (n : ℕ) : LieRing (constCoeffLieAlg n) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := by simp
  leibniz_lie _ _ _ := by simp

/-- `constCoeffLieAlg n` is a real Lie algebra under the commutator bracket. -/
@[nolint defsWithUnderscore]
instance instLieAlgebraConstCoeffLieAlg (n : ℕ) : LieAlgebra ℝ (constCoeffLieAlg n) where
  lie_smul _ _ _ := by simp

/-- `constCoeffLieAlg n` is an abelian Lie algebra since `ConstCoeffSeries n` is commutative. -/
instance instIsLieAbelianConstCoeffLieAlg (n : ℕ) : IsLieAbelian (constCoeffLieAlg n) :=
  ⟨fun x y ↦ constCoeffLieAlg_bracket_eq_zero x y⟩

/-- Continuity of the Lie bracket on `constCoeffLieAlg n`. -/
theorem continuous_constCoeffLieAlg_lie (n : ℕ) :
    Continuous (fun p : constCoeffLieAlg n × constCoeffLieAlg n ↦ ⁅p.1, p.2⁆) := by
  simpa only [constCoeffLieAlg_bracket_eq_zero] using continuous_const

/-- Topological linear isomorphism between `constCoeffLieAlg n` and the sequence space
`{α : Fin n →₀ ℕ // α ≠ 0} → ℝ` of nonzero multi-index coefficients. -/
@[nolint defsWithUnderscore]
def constCoeffLieAlgEquivPi (n : ℕ) :
    constCoeffLieAlg n ≃L[ℝ] ({α : Fin n →₀ ℕ // α ≠ 0} → ℝ) where
  toFun u α := MvPowerSeries.coeff α.1 u.1
  invFun s := ⟨fun α ↦ if h : α = 0 then 0 else s ⟨α, h⟩,
    show (if h : (0 : Fin n →₀ ℕ) = 0 then (0 : ℝ) else s ⟨0, h⟩) = 0 from dite_eq_left rfl⟩
  left_inv u := Subtype.ext <| MvPowerSeries.ext fun α ↦ by
    by_cases h : α = 0
    · subst h
      change (if h : (0 : Fin n →₀ ℕ) = 0 then (0 : ℝ) else MvPowerSeries.coeff 0 u.1) =
        MvPowerSeries.coeff 0 u.1
      rw [dite_eq_left rfl, coeff_zero_eq_constantCoeff, mem_constCoeffLieAlg_iff.mp u.2]
    · change (if h' : α = 0 then (0 : ℝ) else MvPowerSeries.coeff α u.1) = _
      exact dite_eq_right h
  right_inv s := _root_.funext fun ⟨α, hα⟩ ↦ by
    change (if h : α = 0 then (0 : ℝ) else s ⟨α, h⟩) = s ⟨α, hα⟩
    exact dite_eq_right hα
  map_add' u v := _root_.funext fun α ↦ map_add (MvPowerSeries.coeff α.1) u.1 v.1
  map_smul' c u := _root_.funext fun α ↦ by simp
  continuous_toFun := continuous_pi fun α ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun α ↦ ?_) _
    by_cases h : α = 0
    · subst h; simpa using continuous_const
    · simpa [h] using continuous_apply (⟨α, h⟩ : {β : Fin n →₀ ℕ // β ≠ 0})

/-- For `[NeZero n]`, the Fréchet Lie algebra `constCoeffLieAlg n` is infinite-dimensional. -/
theorem not_finiteDimensional_constCoeffLieAlg (n : ℕ) [NeZero n] :
    ¬ FiniteDimensional ℝ (constCoeffLieAlg n) := by
  intro _
  let e : ℕ → constCoeffLieAlg n := fun k ↦
    ⟨MvPowerSeries.monomial (Finsupp.single (0 : Fin n) (k + 1)) (1 : ℝ), by
      rw [mem_constCoeffLieAlg_iff, ← coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_monomial]
      have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single (0 : Fin n) (k + 1) := fun h ↦ by
        have h0 := congrArg (fun f : Fin n →₀ ℕ ↦ f 0) h
        simp at h0
      exact ite_eq_right hne⟩
  have hli : LinearIndependent ℝ e := by
    refine linearIndependent_iff'.mpr fun s g hg k hk ↦ ?_
    have hcoeff := congrArg
      (fun u : constCoeffLieAlg n ↦
        MvPowerSeries.coeff (Finsupp.single (0 : Fin n) (k + 1)) u.1) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      smul_eq_mul, Submodule.coe_zero, map_zero, e, MvPowerSeries.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single k] at hcoeff
    · simpa using hcoeff
    · intro j _ hjk
      have hne : Finsupp.single (0 : Fin n) (k + 1) ≠ Finsupp.single (0 : Fin n) (j + 1) :=
        fun h ↦ hjk (Nat.succ.inj (by simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f 0) h.symm))
      rw [ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd hk hnot
  exact Infinite.not_finite hli.finite

/-- Compatible metric space structure on `constCoeffLieAlg n` induced from the countable product
metric on `(Fin n →₀ ℕ) → ℝ`, agreeing definitionally with the subspace uniformity. -/
@[nolint defsWithUnderscore]
instance instMetricSpaceConstCoeffLieAlg (n : ℕ) : MetricSpace (constCoeffLieAlg n) :=
  let _ : MetricSpace ((Fin n →₀ ℕ) → ℝ) := PiCountable.metricSpace
  IsUniformEmbedding.comapMetricSpace
    (fun u : constCoeffLieAlg n ↦ (seqEquivMvPowerSeries n ℝ).symm u.1)
    ((seqEquivMvPowerSeries n ℝ).symm.isUniformEmbedding.comp isUniformEmbedding_subtype_val)

/-- Compatible metric space structure on `ConstCoeffGroup n` induced from the countable product
metric on `(Fin n →₀ ℕ) → ℝ`, agreeing definitionally with `instTopologicalSpaceConstCoeffGroup`.
-/
@[nolint defsWithUnderscore]
instance instMetricSpaceConstCoeffGroup (n : ℕ) : MetricSpace (ConstCoeffGroup n) :=
  let _ : MetricSpace ((Fin n →₀ ℕ) → ℝ) := PiCountable.metricSpace
  Topology.IsEmbedding.comapMetricSpace
    (fun A : ConstCoeffGroup n ↦ (seqEquivMvPowerSeries n ℝ).symm A.val)
    ((seqEquivMvPowerSeries n ℝ).symm.toHomeomorph.isEmbedding.comp
      ⟨⟨rfl⟩, fun _ _ h ↦ ConstCoeffGroup.ext h⟩)

end CoordinateSmoothnessAndFrechet

/-! ### 2. Global Fréchet Manifold Atlas and Smoothness of Group Operations, $\exp$, and $\log$ -/

section SmoothOperationsAndCharts

/-- Global affine coordinate homeomorphism `ConstCoeffGroup n ≃ₜ constCoeffLieAlg n` sending
`A ↦ A.val - 1` with inverse `u ↦ 1 + u`. -/
@[nolint defsWithUnderscore]
def constCoeffGroupSubOneHomeomorph (n : ℕ) :
    ConstCoeffGroup n ≃ₜ constCoeffLieAlg n where
  toFun A := ⟨A.val - 1, by
    rw [mem_constCoeffLieAlg_iff, map_sub, A.constantCoeff_eq_one,
      MvPowerSeries.constantCoeff_one, sub_self]⟩
  invFun u := ⟨1 + u.1, by
    rw [map_add, MvPowerSeries.constantCoeff_one, mem_constCoeffLieAlg_iff.mp u.2, add_zero]⟩
  left_inv A := ConstCoeffGroup.ext (add_sub_cancel 1 A.val)
  right_inv u := Subtype.ext (add_sub_cancel_left 1 u.1)
  continuous_toFun := Continuous.subtype_mk
    (continuous_induced_dom.sub continuous_const) _
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_const.add continuous_subtype_val)

@[simp, grind =]
theorem constCoeffGroupSubOneHomeomorph_apply_coe {n : ℕ} (A : ConstCoeffGroup n) :
    (constCoeffGroupSubOneHomeomorph n A).1 = A.val - 1 := by rfl

@[simp, grind =]
theorem constCoeffGroupSubOneHomeomorph_symm_apply_val {n : ℕ} (u : constCoeffLieAlg n) :
    ((constCoeffGroupSubOneHomeomorph n).symm u).val = 1 + u.1 := by rfl

@[simp, grind =]
theorem constCoeffGroupSubOneHomeomorph_one (n : ℕ) :
    constCoeffGroupSubOneHomeomorph n 1 = 0 :=
  Subtype.ext (sub_self (1 : ConstCoeffSeries n))

/-- Global smooth Fréchet manifold `ChartedSpace` on `ConstCoeffGroup n` modeled on
`constCoeffLieAlg n` via `constCoeffGroupSubOneHomeomorph`. -/
@[instance_reducible, nolint defsWithUnderscore]
def constCoeffGroupManifold (n : ℕ) :
    ChartedSpace (constCoeffLieAlg n) (ConstCoeffGroup n) :=
  chartedSpaceOfGlobalHomeomorph (constCoeffGroupSubOneHomeomorph n)

/-- Evaluating the global manifold chart on `ConstCoeffGroup n` at `A`. -/
theorem constCoeffGroupManifold_chartAt_apply {n : ℕ} (p A : ConstCoeffGroup n) :
    @chartAt (constCoeffLieAlg n) _ (ConstCoeffGroup n) _ (constCoeffGroupManifold n) p A =
      constCoeffGroupSubOneHomeomorph n A := by rfl

/-- Global logarithmic `ChartedSpace` on `ConstCoeffGroup n` via
`(constCoeffExpHomeomorph n).symm` (`constCoeffLog`). -/
@[instance_reducible, nolint defsWithUnderscore]
def constCoeffGroupLogManifold (n : ℕ) :
    ChartedSpace (constCoeffLieAlg n) (ConstCoeffGroup n) :=
  chartedSpaceOfGlobalHomeomorph (constCoeffExpHomeomorph n).symm

/-- Continuous linear functional extracting the `α`-th coefficient on `constCoeffLieAlg n`. -/
@[nolint defsWithUnderscore]
def constCoeffLieAlgCoeffCLM (n : ℕ) (α : Fin n →₀ ℕ) : constCoeffLieAlg n →L[ℝ] ℝ where
  toFun u := MvPowerSeries.coeff α u.1
  map_add' u v := map_add (MvPowerSeries.coeff α) u.1 v.1
  map_smul' c u := by simp
  cont := (MvPowerSeries.WithPiTopology.continuous_coeff ℝ α).comp continuous_subtype_val

@[simp, grind =]
theorem constCoeffLieAlgCoeffCLM_apply {n : ℕ} (α : Fin n →₀ ℕ) (u : constCoeffLieAlg n) :
    constCoeffLieAlgCoeffCLM n α u = MvPowerSeries.coeff α u.1 := by rfl

private theorem isBastianiSmooth_coeff_one_add {n : ℕ} (α : Fin n →₀ ℕ) :
    BastianiDiff.ContDiff ⊤ (fun u : constCoeffLieAlg n ↦ MvPowerSeries.coeff α (1 + u.1)) := by
  have heq : (fun u : constCoeffLieAlg n ↦ MvPowerSeries.coeff α (1 + u.1)) =
      fun u ↦ MvPowerSeries.coeff α (1 : ConstCoeffSeries n) +
        constCoeffLieAlgCoeffCLM n α u :=
    _root_.funext fun u ↦ map_add (MvPowerSeries.coeff α) 1 u.1
  rw [heq, BastianiDiff.contDiff_iff_contDiffOn_univ]
  exact (BastianiDiff.ContDiffOn.const _).add
    (BastianiDiff.ContDiffOn.clm (constCoeffLieAlgCoeffCLM n α))

/-- Smoothness of the division map `(A, B) ↦ A * B⁻¹` on `ConstCoeffGroup n`. -/
theorem smooth_constCoeffGroup_div (n : ℕ) :
    @FrechetLie.IsSmooth
      (constCoeffLieAlg n × constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (ConstCoeffGroup n × ConstCoeffGroup n) (ConstCoeffGroup n) _
      (@FrechetLie.prodChartedSpaceDirect
        (constCoeffLieAlg n) _ (constCoeffLieAlg n) _
        (ConstCoeffGroup n) (ConstCoeffGroup n) _
        (constCoeffGroupManifold n) _ (constCoeffGroupManifold n))
      _ (constCoeffGroupManifold n)
      (fun p : ConstCoeffGroup n × ConstCoeffGroup n ↦ p.1 * p.2⁻¹) := by
  rw [constCoeffGroupManifold, isSmooth_prod_ofGlobalHomeomorph_iff,
    isBastianiSmooth_into_constCoeffLieAlg_iff]
  intro γ
  obtain ⟨P, hP⟩ := constCoeffGroup_div_exists_poly (n := n) γ
  have hfun : (fun q : constCoeffLieAlg n × constCoeffLieAlg n ↦
      MvPowerSeries.coeff γ
        (constCoeffGroupSubOneHomeomorph n
          ((constCoeffGroupSubOneHomeomorph n).symm q.1 *
            ((constCoeffGroupSubOneHomeomorph n).symm q.2)⁻¹)).1) =
      fun q ↦ MvPolynomial.eval
        (Sum.elim
          (fun α ↦ MvPowerSeries.coeff α.1 (1 + q.1.1))
          (fun α ↦ MvPowerSeries.coeff α.1 (1 + q.2.1))) P -
        MvPowerSeries.coeff γ (1 : ConstCoeffSeries n) := by
    funext q
    rw [constCoeffGroupSubOneHomeomorph_apply_coe, map_sub, hP]; rfl
  rw [hfun, BastianiDiff.contDiff_iff_contDiffOn_univ]
  refine (BastianiDiff.contDiff_iff_contDiffOn_univ.mp
    (isBastianiSmooth_mvPolynomial_eval P fun s ↦ ?_)).sub (BastianiDiff.ContDiffOn.const _)
  change BastianiDiff.ContDiff ⊤ _
  rw [BastianiDiff.contDiff_iff_contDiffOn_univ]
  cases s with
  | inl α =>
    dsimp only [Sum.elim_inl]
    exact (BastianiDiff.contDiff_iff_contDiffOn_univ.mp
      (isBastianiSmooth_coeff_one_add α.1)).comp_clm
      (ContinuousLinearMap.fst ℝ (constCoeffLieAlg n) (constCoeffLieAlg n))
      (Set.mapsTo_univ _ Set.univ)
  | inr α =>
    dsimp only [Sum.elim_inr]
    exact (BastianiDiff.contDiff_iff_contDiffOn_univ.mp
      (isBastianiSmooth_coeff_one_add α.1)).comp_clm
      (ContinuousLinearMap.snd ℝ (constCoeffLieAlg n) (constCoeffLieAlg n))
      (Set.mapsTo_univ _ Set.univ)

/-- Coordinate Bastiani smoothness of `constCoeffGroupSubOneHomeomorph n ∘ constCoeffExp`. -/
theorem isBastianiSmooth_subOne_comp_constCoeffExp (n : ℕ) :
    BastianiDiff.ContDiff ⊤ (fun u : constCoeffLieAlg n ↦
      constCoeffGroupSubOneHomeomorph n (constCoeffExp u)) := by
  rw [isBastianiSmooth_into_constCoeffLieAlg_iff]
  intro γ
  obtain ⟨P, hP⟩ := constCoeffExp_exists_poly (n := n) γ
  have hfun : (fun u : constCoeffLieAlg n ↦
      MvPowerSeries.coeff γ (constCoeffGroupSubOneHomeomorph n (constCoeffExp u)).1) =
      fun u ↦ MvPolynomial.eval (fun α ↦ constCoeffLieAlgCoeffCLM n α.1 u) P -
        MvPowerSeries.coeff γ (1 : ConstCoeffSeries n) := by
    funext u
    rw [constCoeffGroupSubOneHomeomorph_apply_coe, map_sub, hP]; rfl
  rw [hfun, BastianiDiff.contDiff_iff_contDiffOn_univ]
  exact (BastianiDiff.contDiff_iff_contDiffOn_univ.mp
    (isBastianiSmooth_mvPolynomial_eval P fun α ↦
      BastianiDiff.ContDiff.clm (constCoeffLieAlgCoeffCLM n α.1))).sub
      (BastianiDiff.ContDiffOn.const _)

/-- Smoothness of `constCoeffExp : constCoeffLieAlg n → ConstCoeffGroup n`. -/
theorem smooth_constCoeffExp (n : ℕ) :
    @FrechetLie.IsSmooth (constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (constCoeffLieAlg n) (ConstCoeffGroup n) _ _ _ (constCoeffGroupManifold n)
      (constCoeffExp (n := n)) :=
  (isSmooth_ofGlobalHomeomorph_iff
    (Homeomorph.refl (constCoeffLieAlg n)) (constCoeffGroupSubOneHomeomorph n)).mpr
    (isBastianiSmooth_subOne_comp_constCoeffExp n)

/-- Tangent TVS derivative `(d/dt)|_{t=0} exp(t • u) = u` in `constCoeffGroupManifold n`
coordinates. -/
theorem hasTVSDerivAt_constCoeffExp_smul_zero {n : ℕ} (u : constCoeffLieAlg n) :
    HasTVSDerivAt
      (@chartAt (constCoeffLieAlg n) _ (ConstCoeffGroup n) _
        (constCoeffGroupManifold n) 1 ∘ fun t : ℝ ↦ constCoeffExp (t • u))
      u 0 := by
  rw [hasTVSDerivAt_submodule_iff]
  let e := (seqEquivMvPowerSeries n ℝ).symm
  suffices h : HasTVSDerivAt
      (fun t : ℝ ↦ e ((constCoeffExp (t • u)).val - 1)) (e u.1) 0 by
    have hcomp := h.continuousLinearMap_comp e.symm.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at hcomp
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [Function.comp_apply]
  rw [hasTVSDerivAt_pi_iff]
  intro γ
  rw [hasTVSDerivAt_iff_hasDerivAt]
  have hfun : (fun t : ℝ ↦ e ((constCoeffExp (t • u)).val - 1) γ) =
      fun t : ℝ ↦ MvPowerSeries.coeff γ (constCoeffExp (t • u)).val -
        MvPowerSeries.coeff γ (1 : ConstCoeffSeries n) := by
    funext t
    rw [seqEquivMvPowerSeries_symm_apply, map_sub]
  rw [hfun]
  simpa only [e, seqEquivMvPowerSeries_symm_apply, sub_zero] using
    (hasDerivAt_coeff_constCoeffExp_zero u γ).sub_const
      (MvPowerSeries.coeff γ (1 : ConstCoeffSeries n))

/-- Ambient formal power series derivative `(d/dt)|_{t=0} (exp(t • u)).val = u.1` in
`ConstCoeffSeries n`. -/
theorem hasTVSDerivAt_constCoeffExp_val_smul_zero {n : ℕ} (u : constCoeffLieAlg n) :
    HasTVSDerivAt (fun t : ℝ ↦ (constCoeffExp (t • u)).val) u.1 0 := by
  have h := (hasTVSDerivAt_submodule_iff.mp (hasTVSDerivAt_constCoeffExp_smul_zero u)).add
    (hasTVSDerivAt_const (1 : ConstCoeffSeries n) 0)
  rw [add_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)

/-- Disjointness of `constCoeffLieAlg n` (`a₀ = 0`) and `constCoeffGroupSet n` (`q₀ = 1`) in
`ConstCoeffSeries n`, witnessing that the literal signature
$\log : \mathfrak{d}_c \to \mathfrak{D}_c$ in Corollary 103 (iii) is a
domain/codomain swap typo for $\log : \mathfrak{D}_c \to \mathfrak{d}_c$. -/
theorem disjoint_constCoeffLieAlg_constCoeffGroupSet (n : ℕ) :
    Disjoint (constCoeffLieAlg n : Set (ConstCoeffSeries n)) (constCoeffGroupSet n) := by
  rw [Set.disjoint_left]
  intro q h0 h1
  have hc0 : MvPowerSeries.constantCoeff q = 0 := mem_constCoeffLieAlg_iff.mp h0
  have hc1 : MvPowerSeries.constantCoeff q = 1 := mem_constCoeffGroupSet_iff.mp h1
  exact zero_ne_one (hc0.symm.trans hc1)

/-- Coordinate Bastiani smoothness of `constCoeffLog ∘ (constCoeffGroupSubOneHomeomorph n).symm`.
-/
theorem isBastianiSmooth_constCoeffLog_comp_subOne_symm (n : ℕ) :
    BastianiDiff.ContDiff ⊤ (fun u : constCoeffLieAlg n ↦
      constCoeffLog ((constCoeffGroupSubOneHomeomorph n).symm u)) := by
  rw [isBastianiSmooth_into_constCoeffLieAlg_iff]
  intro γ
  obtain ⟨P, hP⟩ := constCoeffLog_exists_poly (n := n) γ
  have hfun : (fun u : constCoeffLieAlg n ↦
      MvPowerSeries.coeff γ
        (constCoeffLog ((constCoeffGroupSubOneHomeomorph n).symm u)).1) =
      fun u ↦ MvPolynomial.eval (fun α ↦ MvPowerSeries.coeff α.1 (1 + u.1)) P := by
    funext u
    rw [hP ((constCoeffGroupSubOneHomeomorph n).symm u)]; rfl
  rw [hfun]
  exact isBastianiSmooth_mvPolynomial_eval P fun α ↦ isBastianiSmooth_coeff_one_add α.1

/-- Smoothness of `constCoeffLog : ConstCoeffGroup n → constCoeffLieAlg n`. -/
theorem smooth_constCoeffLog (n : ℕ) :
    @FrechetLie.IsSmooth (constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (ConstCoeffGroup n) (constCoeffLieAlg n) _ (constCoeffGroupManifold n) _ _
      (constCoeffLog (n := n)) :=
  (isSmooth_ofGlobalHomeomorph_iff
    (constCoeffGroupSubOneHomeomorph n) (Homeomorph.refl (constCoeffLieAlg n))).mpr
    (isBastianiSmooth_constCoeffLog_comp_subOne_symm n)

/-- Smooth diffeomorphism compatibility from `constCoeffGroupManifold n` (`A ↦ A.val - 1`) to
`constCoeffGroupLogManifold n` (`constCoeffLog`). -/
theorem smooth_id_manifold_to_logManifold (n : ℕ) :
    @FrechetLie.IsSmooth (constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (ConstCoeffGroup n) (ConstCoeffGroup n) _
      (constCoeffGroupManifold n) _ (constCoeffGroupLogManifold n)
      (_root_.id : ConstCoeffGroup n → ConstCoeffGroup n) := by
  rw [constCoeffGroupManifold, constCoeffGroupLogManifold, isSmooth_ofGlobalHomeomorph_iff]
  exact isBastianiSmooth_constCoeffLog_comp_subOne_symm n

/-- Smooth diffeomorphism compatibility from `constCoeffGroupLogManifold n` (`constCoeffLog`) to
`constCoeffGroupManifold n` (`A ↦ A.val - 1`). -/
theorem smooth_id_logManifold_to_manifold (n : ℕ) :
    @FrechetLie.IsSmooth (constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (ConstCoeffGroup n) (ConstCoeffGroup n) _
      (constCoeffGroupLogManifold n) _ (constCoeffGroupManifold n)
      (_root_.id : ConstCoeffGroup n → ConstCoeffGroup n) := by
  rw [constCoeffGroupLogManifold, constCoeffGroupManifold, isSmooth_ofGlobalHomeomorph_iff]
  exact isBastianiSmooth_subOne_comp_constCoeffExp n

/-- A curve `c : ℝ → ConstCoeffGroup n` is a Fréchet-$C^1$ curve in `constCoeffGroupManifold n`
if and only if its logarithmic lift `t ↦ constCoeffLog (c t)` admits a continuous `HasTVSDerivAt`
derivative everywhere on `ℝ`. -/
theorem isFrechetC1Curve_constCoeffGroup_iff_log_c1 {n : ℕ} {c : ℝ → ConstCoeffGroup n} :
    @IsFrechetC1Curve (constCoeffLieAlg n) _ _ _
      (ConstCoeffGroup n) _ (constCoeffGroupManifold n) c ↔
      ∃ f : ℝ → constCoeffLieAlg n, Continuous f ∧
        ∀ t : ℝ, HasTVSDerivAt (fun s ↦ constCoeffLog (c s)) (f t) t := by
  rw [constCoeffGroupManifold, isFrechetC1Curve_ofGlobalHomeomorph_iff,
    ← hasIterBastianiDerivOn_one_curve_iff, ← hasIterBastianiDerivOn_one_curve_iff]
  constructor
  · intro hc
    have h1 : BastianiDiff.ContDiffOn 1 (fun u : constCoeffLieAlg n ↦
        constCoeffLog ((constCoeffGroupSubOneHomeomorph n).symm u)) Set.univ :=
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp
        (isBastianiSmooth_constCoeffLog_comp_subOne_symm n)).of_le le_top
    have hcomp := h1.comp (BastianiDiff.contDiffOn_nat_iff.mpr hc)
      isOpen_univ isOpen_univ (mapsTo_univ _ _)
    refine BastianiDiff.contDiffOn_nat_iff.mp (hcomp.congr isOpen_univ fun t _ ↦ ?_)
    simp [Function.comp_apply]
  · intro hlog
    have h1 : BastianiDiff.ContDiffOn 1 (fun u : constCoeffLieAlg n ↦
        constCoeffGroupSubOneHomeomorph n (constCoeffExp u)) Set.univ :=
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp
        (isBastianiSmooth_subOne_comp_constCoeffExp n)).of_le le_top
    have hcomp := h1.comp (BastianiDiff.contDiffOn_nat_iff.mpr hlog)
      isOpen_univ isOpen_univ (mapsTo_univ _ _)
    refine BastianiDiff.contDiffOn_nat_iff.mp (hcomp.congr isOpen_univ fun t _ ↦ ?_)
    simp [Function.comp_apply]

end SmoothOperationsAndCharts

/-! ### 3. Regular Fréchet Lie Group Theorem for $\mathfrak{D}_c$ -/

section RegularFrechetLieGroup

private theorem tendstoUniformlyOn_mul_of_compact {K : Set ℝ} (hK : IsCompact K)
    {A B : ℕ → ℝ → ℝ} {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a K) (hb_cont : ContinuousOn b K)
    (hA : TendstoUniformlyOn A a atTop K) (hB : TendstoUniformlyOn B b atTop K) :
    TendstoUniformlyOn (fun k s ↦ A k s * B k s) (fun s ↦ a s * b s) atTop K := by
  obtain ⟨Ma, hMa⟩ := (hK.image_of_continuousOn ha_cont.abs).bddAbove
  obtain ⟨Mb, hMb⟩ := (hK.image_of_continuousOn hb_cont.abs).bddAbove
  let M : ℝ := max (max Ma Mb) 0 + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max (max Ma Mb) 0 := le_max_right _ _
    linarith
  have ha_le : ∀ s ∈ K, |a s| ≤ M := fun s hs ↦ by
    have h1 : |a s| ≤ Ma := hMa ⟨s, hs, rfl⟩
    have h2 : Ma ≤ max (max Ma Mb) 0 := (le_max_left Ma Mb).trans (le_max_left _ 0)
    dsimp only [M]; linarith
  have hb_le : ∀ s ∈ K, |b s| ≤ M := fun s hs ↦ by
    have h1 : |b s| ≤ Mb := hMb ⟨s, hs, rfl⟩
    have h2 : Mb ≤ max (max Ma Mb) 0 := (le_max_right Ma Mb).trans (le_max_left _ 0)
    dsimp only [M]; linarith
  rw [Metric.tendstoUniformlyOn_iff] at hA hB ⊢
  intro ε hε
  let δA : ℝ := min 1 (ε / (3 * M))
  let δB : ℝ := ε / (3 * (M + 1))
  filter_upwards [hA δA (lt_min zero_lt_one (div_pos hε (by positivity))),
    hB δB (div_pos hε (by positivity))] with k hkA hkB s hs
  have hAk_lt : |A k s - a s| < δA := by simpa [Real.dist_eq, abs_sub_comm] using hkA s hs
  have hBk_lt : |B k s - b s| < δB := by simpa [Real.dist_eq, abs_sub_comm] using hkB s hs
  have hAk_one : |A k s - a s| ≤ 1 := (hAk_lt.trans_le (min_le_left _ _)).le
  have hAk_bound : |A k s| ≤ M + 1 := by
    have htri : |A k s| ≤ |A k s - a s| + |a s| := by
      simpa using abs_add_le (A k s - a s) (a s)
    linarith [ha_le s hs]
  have hAk_eps : |A k s - a s| ≤ ε / (3 * M) := (hAk_lt.trans_le (min_le_right _ _)).le
  rw [Real.dist_eq]
  have hsplit : a s * b s - A k s * B k s =
      A k s * (b s - B k s) + (a s - A k s) * b s := by ring
  rw [hsplit]
  have hterm1 : |A k s * (b s - B k s)| ≤ ε / 3 := by
    rw [abs_mul, abs_sub_comm]
    calc |A k s| * |B k s - b s| ≤ (M + 1) * δB :=
          mul_le_mul hAk_bound hBk_lt.le (abs_nonneg _) (by positivity)
      _ = ε / 3 := by dsimp only [δB]; field_simp [show M + 1 ≠ 0 by positivity]
  have hterm2 : |(a s - A k s) * b s| ≤ ε / 3 := by
    rw [abs_mul, abs_sub_comm]
    calc |A k s - a s| * |b s| ≤ (ε / (3 * M)) * M :=
          mul_le_mul hAk_eps (hb_le s hs) (abs_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp [hM_pos.ne']
  calc |A k s * (b s - B k s) + (a s - A k s) * b s|
      ≤ |A k s * (b s - B k s)| + |(a s - A k s) * b s| := abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hterm1 hterm2
    _ < ε := by linarith

private theorem tendstoUniformlyOn_mvPoly_comp {ι : Type*} {K : Set ℝ} (hK : IsCompact K)
    (P : MvPolynomial ι ℝ) {F : ℕ → ℝ → ι → ℝ} {f : ℝ → ι → ℝ}
    (hf_cont : ∀ i : ι, ContinuousOn (fun s ↦ f s i) K)
    (hF : ∀ i : ι, TendstoUniformlyOn (fun k s ↦ F k s i) (fun s ↦ f s i) atTop K) :
    TendstoUniformlyOn (fun k s ↦ MvPolynomial.eval (F k s) P)
      (fun s ↦ MvPolynomial.eval (f s) P) atTop K := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C] using
      (tendsto_const_nhds (x := c) (f := atTop (α := ℕ))).tendstoUniformlyOn_const K
  | add p q hp hq =>
    simp_rw [map_add]
    rw [Metric.tendstoUniformlyOn_iff] at hp hq ⊢
    intro ε hε
    filter_upwards [hp (ε / 2) (half_pos hε), hq (ε / 2) (half_pos hε)] with k hkp hkq s hs
    have hkp' := hkp s hs
    have hkq' := hkq s hs
    rw [Real.dist_eq] at hkp' hkq' ⊢
    have hsplit : (MvPolynomial.eval (f s) p + MvPolynomial.eval (f s) q) -
        (MvPolynomial.eval (F k s) p + MvPolynomial.eval (F k s) q) =
        (MvPolynomial.eval (f s) p - MvPolynomial.eval (F k s) p) +
          (MvPolynomial.eval (f s) q - MvPolynomial.eval (F k s) q) := by ring
    rw [hsplit]
    linarith [abs_add_le (MvPolynomial.eval (f s) p - MvPolynomial.eval (F k s) p)
      (MvPolynomial.eval (f s) q - MvPolynomial.eval (F k s) q), hkp', hkq']
  | mul_X p i hp =>
    have hp_cont : ContinuousOn (fun s ↦ MvPolynomial.eval (f s) p) K := by
      clear hF hp
      induction p using MvPolynomial.induction_on with
      | C c => simpa only [eval_C] using continuousOn_const
      | add p₁ p₂ h₁ h₂ =>
        exact (h₁.add h₂).congr fun s _ ↦ map_add (MvPolynomial.eval (f s)) p₁ p₂
      | mul_X p₁ j h₁ =>
        exact (h₁.mul (hf_cont j)).congr fun s _ ↦ by simp
    simpa only [map_mul, eval_X] using
      tendstoUniformlyOn_mul_of_compact hK hp_cont (hf_cont i) hp (hF i)

private theorem tendstoUniformlyOn_constCoeffGroup_iff {n : ℕ} {S : Set ℝ}
    {F : ℕ → ℝ → ConstCoeffGroup n} {f : ℝ → ConstCoeffGroup n} :
    TendstoUniformlyOn F f atTop S ↔
      ∀ γ : Fin n →₀ ℕ,
        TendstoUniformlyOn (fun k s ↦ MvPowerSeries.coeff γ (F k s).val)
          (fun s ↦ MvPowerSeries.coeff γ (f s).val) atTop S := by
  let g : ConstCoeffGroup n → (Fin n →₀ ℕ) → ℝ :=
    fun A ↦ (seqEquivMvPowerSeries n ℝ).symm A.val
  have hunif : 𝓤 (ConstCoeffGroup n) = Filter.comap (Prod.map g g) (𝓤 ((Fin n →₀ ℕ) → ℝ)) := rfl
  rw [tendstoUniformlyOn_iff_tendsto, hunif, Filter.tendsto_comap_iff, Pi.uniformity,
    tendsto_iInf]
  refine forall_congr' fun γ ↦ ?_
  rw [Filter.tendsto_comap_iff, tendstoUniformlyOn_iff_tendsto]
  simp only [g, Function.comp_def, Prod.map_fst, Prod.map_snd, seqEquivMvPowerSeries_symm_apply]

private theorem tendstoUniformlyOn_constCoeffLieAlg_iff {n : ℕ} {S : Set ℝ}
    {F : ℕ → ℝ → constCoeffLieAlg n} {f : ℝ → constCoeffLieAlg n} :
    TendstoUniformlyOn F f atTop S ↔
      ∀ γ : Fin n →₀ ℕ,
        TendstoUniformlyOn (fun k s ↦ MvPowerSeries.coeff γ (F k s).1)
          (fun s ↦ MvPowerSeries.coeff γ (f s).1) atTop S := by
  let g : constCoeffLieAlg n → (Fin n →₀ ℕ) → ℝ :=
    fun u ↦ (seqEquivMvPowerSeries n ℝ).symm u.1
  have hemb : IsUniformEmbedding g :=
    (seqEquivMvPowerSeries n ℝ).symm.isUniformEmbedding.comp isUniformEmbedding_subtype_val
  rw [tendstoUniformlyOn_iff_tendsto, ← hemb.comap_uniformity, Filter.tendsto_comap_iff,
    Pi.uniformity, tendsto_iInf]
  refine forall_congr' fun γ ↦ ?_
  rw [Filter.tendsto_comap_iff, tendstoUniformlyOn_iff_tendsto]
  simp only [g, Function.comp_def, seqEquivMvPowerSeries_symm_apply]

private theorem tendstoUniformlyOn_constCoeffExp_comp {n : ℕ} {K : Set ℝ} (hK : IsCompact K)
    {G : ℕ → ℝ → constCoeffLieAlg n} {g : ℝ → constCoeffLieAlg n}
    (hg : ContinuousOn g K) (hG : TendstoUniformlyOn G g atTop K) :
    TendstoUniformlyOn (fun k s ↦ constCoeffExp (G k s))
      (fun s ↦ constCoeffExp (g s)) atTop K := by
  rw [tendstoUniformlyOn_constCoeffLieAlg_iff] at hG
  rw [tendstoUniformlyOn_constCoeffGroup_iff]
  intro γ
  obtain ⟨P, hP⟩ := constCoeffExp_exists_poly (n := n) γ
  simp_rw [hP]
  refine tendstoUniformlyOn_mvPoly_comp hK P (fun α ↦ ?_) (fun α ↦ hG α.1)
  exact ((MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp
    continuous_subtype_val).comp_continuousOn hg

private theorem tendstoUniformlyOn_constCoeffLog_comp {n : ℕ} {K : Set ℝ} (hK : IsCompact K)
    {H : ℕ → ℝ → ConstCoeffGroup n} {h : ℝ → ConstCoeffGroup n}
    (hh : ContinuousOn h K) (hH : TendstoUniformlyOn H h atTop K) :
    TendstoUniformlyOn (fun k s ↦ constCoeffLog (H k s))
      (fun s ↦ constCoeffLog (h s)) atTop K := by
  rw [tendstoUniformlyOn_constCoeffGroup_iff] at hH
  rw [tendstoUniformlyOn_constCoeffLieAlg_iff]
  intro γ
  obtain ⟨P, hP⟩ := constCoeffLog_exists_poly (n := n) γ
  simp_rw [hP]
  refine tendstoUniformlyOn_mvPoly_comp hK P (fun α ↦ ?_) (fun α ↦ hH α.1)
  exact ((MvPowerSeries.WithPiTopology.continuous_coeff ℝ α.1).comp
    continuous_induced_dom).comp_continuousOn hh

/-- `(ConstCoeffGroup n, constCoeffLieAlg n)` with `constCoeffExp` and trivial adjoint action is a
topological group of exponential type. -/
theorem isExponentialTypeGroup_constCoeffGroup (n : ℕ) :
    IsExponentialTypeGroup (ConstCoeffGroup n) (constCoeffLieAlg n)
      constCoeffExp (fun _ u ↦ u) where
  continuous_exp := continuous_constCoeffExp n
  continuous_Ad := continuous_snd
  exp_zero := ConstCoeffGroup.ext MvPowerSeries.formalExp_zero
  exp_add_smul X s t := by rw [add_smul, constCoeffExp_add]
  eq_iff_forall_exp_smul_eq X Y := by
    refine ⟨by rintro rfl _; rfl, fun h ↦ ?_⟩
    simpa only [one_smul] using (constCoeffExp_bijective n).injective (h 1)
  tendsto_iff_tendstoUniformlyOn_exp u X := by
    have hmult := isExponentialTypeGroup_multiplicative (constCoeffLieAlg n)
      |>.tendsto_iff_tendstoUniformlyOn_exp u X
    rw [hmult]
    constructor
    · intro hunif a b hab
      have hlin_unif : TendstoUniformlyOn (fun k s ↦ s • u k) (fun s ↦ s • X)
          atTop (Set.Icc a b) :=
        uniformContinuous_toAdd.comp_tendstoUniformlyOn (hunif a b hab)
      have hlin_cont : ContinuousOn (fun s : ℝ ↦ s • X) (Set.Icc a b) :=
        (continuous_id.smul continuous_const).continuousOn
      exact tendstoUniformlyOn_constCoeffExp_comp isCompact_Icc hlin_cont hlin_unif
    · intro hunif a b hab
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ constCoeffExp (s • X)) (Set.Icc a b) :=
        ((continuous_constCoeffExp n).comp (continuous_id.smul continuous_const)).continuousOn
      have hlog_unif :=
        tendstoUniformlyOn_constCoeffLog_comp isCompact_Icc hexp_cont (hunif a b hab)
      simp only [constCoeffLog_constCoeffExp] at hlog_unif
      exact uniformContinuous_ofAdd.comp_tendstoUniformlyOn hlog_unif
  conj_exp_smul s h X := by
    rw [mul_right_comm, mul_inv_cancel, one_mul]

/-- One-parameter subgroups `t ↦ constCoeffExp (t • u)` have Omori derivative `u` at `t = 0`. -/
theorem hasOmoriDerivAt_constCoeffExp_smul_zero {n : ℕ} (u : constCoeffLieAlg n) :
    HasOmoriDerivAt constCoeffExp (fun t : ℝ ↦ constCoeffExp (t • u)) u 0 :=
  (isExponentialTypeGroup_constCoeffGroup n).hasOmoriDerivAt_exp_smul u 0

private theorem constCoeffLog_one {n : ℕ} : constCoeffLog (1 : ConstCoeffGroup n) = 0 :=
  (constCoeffExp_bijective n).injective <| by
    rw [constCoeffExp_constCoeffLog]
    exact (ConstCoeffGroup.ext MvPowerSeries.formalExp_zero).symm

private theorem constCoeffLog_inv {n : ℕ} (T : ConstCoeffGroup n) :
    constCoeffLog T⁻¹ = -constCoeffLog T :=
  eq_neg_of_add_eq_zero_left (by rw [← constCoeffLog_mul, inv_mul_cancel, constCoeffLog_one])

private theorem constCoeffLog_pow {n : ℕ} (T : ConstCoeffGroup n) (m : ℕ) :
    constCoeffLog (T ^ m) = m • constCoeffLog T := by
  induction m with
  | zero => simp [constCoeffLog_one]
  | succ m ih => rw [pow_succ', constCoeffLog_mul, ih, succ_nsmul']

/-- Omori differentiability of `F : ℝ → ConstCoeffGroup n` at `t₀` with velocity `v` is equivalent
to Omori differentiability of the additive curve `t ↦ Multiplicative.ofAdd (constCoeffLog (F t))`.
-/
theorem hasOmoriDerivAt_constCoeffGroup_iff_log {n : ℕ} {F : ℝ → ConstCoeffGroup n}
    {v : constCoeffLieAlg n} {t₀ : ℝ} :
    HasOmoriDerivAt constCoeffExp F v t₀ ↔
      HasOmoriDerivAt Multiplicative.ofAdd
        (fun t : ℝ ↦ Multiplicative.ofAdd (constCoeffLog (F t))) v t₀ := by
  rw [hasOmoriDerivAt_iff, hasOmoriDerivAt_iff]
  have hcont_iff : Continuous F ↔
      Continuous (fun t : ℝ ↦ Multiplicative.ofAdd (constCoeffLog (F t))) :=
    ⟨fun hF ↦ continuous_ofAdd.comp ((continuous_constCoeffLog n).comp hF),
      fun hlog ↦ ((continuous_constCoeffExp n).comp (continuous_toAdd.comp hlog)).congr
        fun t ↦ by simp [Function.comp_apply]⟩
  refine and_congr hcont_iff ⟨fun hunif a b hab ↦ ?_, fun hunif a b hab ↦ ?_⟩
  · have hlim_cont : ContinuousOn (fun s : ℝ ↦ constCoeffExp (s • v)) (Set.Icc a b) :=
      ((continuous_constCoeffExp n).comp (continuous_id.smul continuous_const)).continuousOn
    have hlog := tendstoUniformlyOn_constCoeffLog_comp isCompact_Icc hlim_cont (hunif a b hab)
    have hofAdd := uniformContinuous_ofAdd.comp_tendstoUniformlyOn hlog
    refine (hofAdd.congr_right fun s _ ↦ by simp).congr (Eventually.of_forall fun m s _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [constCoeffLog_pow, constCoeffLog_mul, constCoeffLog_inv, ofAdd_nsmul, ofAdd_add, ofAdd_neg]
  · have htoAdd := uniformContinuous_toAdd.comp_tendstoUniformlyOn (hunif a b hab)
    have hlim_cont : ContinuousOn (fun s : ℝ ↦ s • v) (Set.Icc a b) :=
      (continuous_id.smul continuous_const).continuousOn
    have hexp := tendstoUniformlyOn_constCoeffExp_comp isCompact_Icc hlim_cont htoAdd
    refine hexp.congr (Eventually.of_forall fun m s _ ↦ ?_)
    dsimp only [Function.comp_apply]
    have hpow : Multiplicative.toAdd
        ((Multiplicative.ofAdd (constCoeffLog (F (t₀ + s / ((m + 1 : ℕ) : ℝ)))) *
          (Multiplicative.ofAdd (constCoeffLog (F t₀)))⁻¹) ^ (m + 1)) =
        constCoeffLog ((F (t₀ + s / ((m + 1 : ℕ) : ℝ)) * (F t₀)⁻¹) ^ (m + 1)) := by
      rw [constCoeffLog_pow, constCoeffLog_mul, constCoeffLog_inv, toAdd_pow, toAdd_mul,
        toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
    rw [hpow, constCoeffExp_constCoeffLog]

/-- Logarithmic proof of Omori $C^1$-regularity: a curve `F : ℝ → ConstCoeffGroup n` belongs to
`IsOmoriC1Curve constCoeffExp` if and only if $\tilde{f}(t) := \log F(t)$ has a continuous
`HasTVSDerivAt` derivative everywhere on `ℝ`. -/
theorem isOmoriC1Curve_constCoeffGroup_iff_log_c1 {n : ℕ} {F : ℝ → ConstCoeffGroup n} :
    IsOmoriC1Curve constCoeffExp F ↔
      ∃ f : ℝ → constCoeffLieAlg n, Continuous f ∧
        ∀ t : ℝ, HasTVSDerivAt (fun s ↦ constCoeffLog (F s)) (f t) t := by
  have h1 : IsOmoriC1Curve constCoeffExp F ↔
      (fun t : ℝ ↦ Multiplicative.ofAdd (constCoeffLog (F t))) ∈
        omoriC1Space (Multiplicative.ofAdd :
          constCoeffLieAlg n → Multiplicative (constCoeffLieAlg n)) := by
    simp only [mem_omoriC1Space_iff, isOmoriC1Curve_iff, hasOmoriDerivAt_constCoeffGroup_iff_log]
  have hmult := omoriC1Space_multiplicative_eq_frechetC1 (constCoeffLieAlg n)
  rw [h1, hmult, Set.mem_ofPred_eq, isFrechetC1Curve_ofGlobalHomeomorph_iff]
  rfl

/-- Omori $C^1$-regularity of `ConstCoeffGroup n`: `omoriC1Space constCoeffExp` coincides with the
set of all Fréchet-$C^1$ curves in `ConstCoeffGroup n`. -/
theorem omoriC1Space_constCoeffGroup_eq_frechetC1 (n : ℕ) :
    omoriC1Space (constCoeffExp (n := n)) =
      {c : ℝ → ConstCoeffGroup n |
        @IsFrechetC1Curve (constCoeffLieAlg n) _ _ _
          (ConstCoeffGroup n) _ (constCoeffGroupManifold n) c} := by
  ext F
  rw [mem_omoriC1Space_iff, Set.mem_ofPred_eq,
    isOmoriC1Curve_constCoeffGroup_iff_log_c1, isFrechetC1Curve_constCoeffGroup_iff_log_c1]

/-- For every `n : ℕ`, `ConstCoeffGroup n` is a commutative Fréchet Lie group with Lie algebra
`constCoeffLieAlg n` and exponential map `constCoeffExp`. -/
theorem isFrechetLieGroup_constCoeffGroup (n : ℕ) :
    IsFrechetLieGroup (constCoeffLieAlg n) (ConstCoeffGroup n)
      (instChartedSpace := constCoeffGroupManifold n) (constCoeffLieAlg n)
      (ContinuousLinearEquiv.refl ℝ (constCoeffLieAlg n))
      constCoeffExp (fun _ u ↦ u) :=
  let _ : ChartedSpace (constCoeffLieAlg n) (ConstCoeffGroup n) := constCoeffGroupManifold n
  { toIsSmoothFrechetManifold :=
      isSmoothFrechetManifold_ofGlobalHomeomorph (constCoeffGroupSubOneHomeomorph n)
    isSmooth_div := smooth_constCoeffGroup_div n
    isExponentialTypeGroup := isExponentialTypeGroup_constCoeffGroup n
    continuous_lie := continuous_constCoeffLieAlg_lie n
    smooth_exp := smooth_constCoeffExp n
    deriv_exp_smul_zero := hasTVSDerivAt_constCoeffExp_smul_zero
    omoriC1Space_eq_frechetC1 := omoriC1Space_constCoeffGroup_eq_frechetC1 n }

/-- For every positive dimension `[NeZero n]`, `ConstCoeffGroup n` ($\mathfrak{D}_c$) is a
commutative regular Fréchet Lie group with abelian Fréchet Lie algebra `constCoeffLieAlg n`
($\mathfrak{d}_c$), smooth bijective exponential `constCoeffExp`, and smooth bijective inverse
`constCoeffLog`. -/
theorem isRegularFrechetLieGroup_constCoeffGroup (n : ℕ) [NeZero n] :
    IsRegularFrechetLieGroup (constCoeffLieAlg n) (ConstCoeffGroup n)
      (instChartedSpace := constCoeffGroupManifold n) (constCoeffLieAlg n)
      (ContinuousLinearEquiv.refl ℝ (constCoeffLieAlg n))
      constCoeffExp (fun _ u ↦ u) :=
  let _ : ChartedSpace (constCoeffLieAlg n) (ConstCoeffGroup n) := constCoeffGroupManifold n
  ⟨isFrechetLieGroup_constCoeffGroup n, not_finiteDimensional_constCoeffLieAlg n⟩

/-- Bundled statement of the main regular Fréchet Lie group theorem for $\mathfrak{D}_c$ and
$\mathfrak{d}_c$, recording regular Fréchet Lie group structure, commutativity of group and Lie
algebra, and smooth mutual-inverse bijectivity of `constCoeffExp` and `constCoeffLog`. -/
theorem main_constCoeff_regularFrechetLieGroup (n : ℕ) [NeZero n] :
    IsRegularFrechetLieGroup (constCoeffLieAlg n) (ConstCoeffGroup n)
      (instChartedSpace := constCoeffGroupManifold n) (constCoeffLieAlg n)
      (ContinuousLinearEquiv.refl ℝ (constCoeffLieAlg n))
      constCoeffExp (fun _ u ↦ u) ∧
    (∀ A B : ConstCoeffGroup n, A * B = B * A) ∧
    IsLieAbelian (constCoeffLieAlg n) ∧
    Function.Bijective (constCoeffExp (n := n)) ∧
    @FrechetLie.IsSmooth (constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (constCoeffLieAlg n) (ConstCoeffGroup n) _ _ _ (constCoeffGroupManifold n)
      (constCoeffExp (n := n)) ∧
    Function.Bijective (constCoeffLog (n := n)) ∧
    @FrechetLie.IsSmooth (constCoeffLieAlg n) _ _ _ (constCoeffLieAlg n) _ _ _ _
      (ConstCoeffGroup n) (constCoeffLieAlg n) _ (constCoeffGroupManifold n) _ _
      (constCoeffLog (n := n)) ∧
    Function.LeftInverse (constCoeffLog (n := n)) (constCoeffExp (n := n)) ∧
    Function.RightInverse (constCoeffLog (n := n)) (constCoeffExp (n := n)) :=
  ⟨isRegularFrechetLieGroup_constCoeffGroup n, mul_comm, inferInstance,
    constCoeffExp_bijective n, smooth_constCoeffExp n,
    constCoeffLog_bijective n, smooth_constCoeffLog n,
    constCoeffLog_constCoeffExp, constCoeffExp_constCoeffLog⟩

end RegularFrechetLieGroup

/-! ### 4. Examples ($n = 1, d = 3$) and Chapter 7 Problems -/

section ExamplesAndProblems

/-- Univariate degree-$3$ series $1 + a_1 \partial_x + a_2 \partial_x^2 + a_3 \partial_x^3$ in
`ConstCoeffGroup 1`. -/
@[nolint defsWithUnderscore]
def series1d3Group (a₁ a₂ a₃ : ℝ) : ConstCoeffGroup 1 where
  val := fun α ↦ match α 0 with | 0 => 1 | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0
  constantCoeff_eq_one := rfl

/-- Univariate degree-$3$ operator $1 + a_1 \partial_x + a_2 \partial_x^2 + a_3 \partial_x^3$ in
`ConstCoeffGroupDeg 1 3`. -/
@[nolint defsWithUnderscore]
def op1d3Group (a₁ a₂ a₃ : ℝ) : ConstCoeffGroupDeg 1 3 :=
  toConstCoeffGroupDeg 1 3 (series1d3Group a₁ a₂ a₃)

/-- Univariate degree-$3$ series $a_1 \partial_x + a_2 \partial_x^2 + a_3 \partial_x^3$ in
`constCoeffLieAlg 1`. -/
@[nolint defsWithUnderscore]
def series1d3Lie (a₁ a₂ a₃ : ℝ) : constCoeffLieAlg 1 :=
  ⟨fun α ↦ match α 0 with | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0, rfl⟩

/-- Univariate degree-$3$ Lie algebra operator
$a_1 \partial_x + a_2 \partial_x^2 + a_3 \partial_x^3$ in `constCoeffLieAlgDeg 1 3`. -/
@[nolint defsWithUnderscore]
def op1d3Lie (a₁ a₂ a₃ : ℝ) : constCoeffLieAlgDeg 1 3 :=
  ⟨restrictDegOp 1 3 (series1d3Lie a₁ a₂ a₃).1,
    ⟨(series1d3Lie a₁ a₂ a₃).1, (series1d3Lie a₁ a₂ a₃).2, rfl⟩⟩

private lemma coeff_series1d3Group (a₁ a₂ a₃ : ℝ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (series1d3Group a₁ a₂ a₃).val =
      match k with | 0 => 1 | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0 := by
  change (match (Finsupp.single (0 : Fin 1) k) 0 with
    | 0 => 1 | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0) = _
  rw [Finsupp.single_eq_same]

private lemma coeff_series1d3Lie (a₁ a₂ a₃ : ℝ) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (series1d3Lie a₁ a₂ a₃).1 =
      match k with | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0 := by
  change (match (Finsupp.single (0 : Fin 1) k) 0 with | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0) = _
  rw [Finsupp.single_eq_same]

private lemma multiIndex_fin1_eq_single (α : Fin 1 →₀ ℕ) : α = Finsupp.single 0 (α 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma single_sub_fin1 (k j : ℕ) :
    Finsupp.single (0 : Fin 1) k - Finsupp.single 0 j = Finsupp.single 0 (k - j) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma sum_Iic_single_fin1 {R : Type*} [AddCommMonoid R] (k : ℕ) (f : (Fin 1 →₀ ℕ) → R) :
    ∑ α ∈ Finset.Iic (Finsupp.single (0 : Fin 1) k), f α =
      ∑ j ∈ Finset.range (k + 1), f (Finsupp.single 0 j) := by
  have hIic : Finset.Iic (Finsupp.single (0 : Fin 1) k) =
      (Finset.range (k + 1)).image (Finsupp.single (0 : Fin 1)) := by
    ext α; simp only [Finset.mem_Iic, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h ↦ ⟨α 0, Nat.lt_succ_of_le (by simpa using h 0),
        (multiIndex_fin1_eq_single α).symm⟩,
      fun ⟨j, hj, h⟩ i ↦ by rw [← h]; fin_cases i; simp [Nat.le_of_lt_succ hj]⟩
  rw [hIic, Finset.sum_image]
  intro a _ b _ h; simpa using congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h

private lemma op1d3Lie_mul_eq (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (op1d3Lie a₁ a₂ a₃).1 * (op1d3Lie b₁ b₂ b₃).1 =
      (op1d3Lie 0 (a₁ * b₁) (a₁ * b₂ + a₂ * b₁)).1 := by
  change restrictDegOp 1 3 _ * restrictDegOp 1 3 _ = restrictDegOp 1 3 _
  rw [← map_mul, restrictDegOp_eq_iff]; intro α hα
  rw [multiIndex_fin1_eq_single α] at hα ⊢; rw [multiDeg_single] at hα
  rw [constCoeffSeries_coeff_mul, sum_Iic_single_fin1]
  have hmul : ∀ k ≤ 3, (∑ j ∈ Finset.range (k + 1),
      MvPowerSeries.coeff (Finsupp.single 0 j) (series1d3Lie a₁ a₂ a₃).1 *
        MvPowerSeries.coeff (Finsupp.single 0 (k - j)) (series1d3Lie b₁ b₂ b₃).1) =
      MvPowerSeries.coeff (Finsupp.single 0 k)
        (series1d3Lie 0 (a₁ * b₁) (a₁ * b₂ + a₂ * b₁)).1 := fun k hk ↦ by
    simp only [coeff_series1d3Lie]; interval_cases k <;> simp [Finset.sum_range_succ]
  simpa only [single_sub_fin1] using hmul (α 0) hα

/-- Explicit multiplication formula in `ConstCoeffGroupDeg 1 3` for $n = 1, d = 3$. -/
theorem exm_n1d3_mul_coeffs (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    op1d3Group a₁ a₂ a₃ * op1d3Group b₁ b₂ b₃ =
      op1d3Group (a₁ + b₁) (a₂ + a₁ * b₁ + b₂) (a₃ + a₂ * b₁ + a₁ * b₂ + b₃) := by
  apply ConstCoeffGroupDeg.ext
  change restrictDegOp 1 3 _ * restrictDegOp 1 3 _ = restrictDegOp 1 3 _
  rw [← map_mul, restrictDegOp_eq_iff]; intro α hα
  rw [multiIndex_fin1_eq_single α] at hα ⊢; rw [multiDeg_single] at hα
  rw [constCoeffSeries_coeff_mul, sum_Iic_single_fin1]
  have hmul : ∀ k ≤ 3, (∑ j ∈ Finset.range (k + 1),
      MvPowerSeries.coeff (Finsupp.single 0 j) (series1d3Group a₁ a₂ a₃).val *
        MvPowerSeries.coeff (Finsupp.single 0 (k - j)) (series1d3Group b₁ b₂ b₃).val) =
      MvPowerSeries.coeff (Finsupp.single 0 k)
        (series1d3Group (a₁ + b₁) (a₂ + a₁ * b₁ + b₂) (a₃ + a₂ * b₁ + a₁ * b₂ + b₃)).val := by
    intro k hk; simp only [coeff_series1d3Group]
    interval_cases k <;> simp [Finset.sum_range_succ] <;> ring
  simpa only [single_sub_fin1] using hmul (α 0) hα

/-- Explicit inverse formula in `ConstCoeffGroupDeg 1 3` for $n = 1, d = 3$. -/
theorem exm_n1d3_inv_coeffs (a₁ a₂ a₃ : ℝ) :
    (op1d3Group a₁ a₂ a₃)⁻¹ =
      op1d3Group (-a₁) (-a₂ + a₁ ^ 2) (-a₃ + 2 * a₂ * a₁ - a₁ ^ 3) := by
  refine inv_eq_of_mul_eq_one_right ?_; rw [exm_n1d3_mul_coeffs]
  have h1 : op1d3Group 0 0 0 = (1 : ConstCoeffGroupDeg 1 3) := by
    apply ConstCoeffGroupDeg.ext
    change restrictDegOp 1 3 (series1d3Group 0 0 0).val = restrictDegOp 1 3 1
    rw [restrictDegOp_eq_iff]; intro α hα
    rw [multiIndex_fin1_eq_single α] at hα ⊢; rw [multiDeg_single] at hα
    rw [coeff_series1d3Group, MvPowerSeries.coeff_one]
    have hval : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3 := by omega
    rcases hval with h | h | h | h <;> simp [h]
  rw [← h1]; congr 1 <;> ring

/-- The $4 \times 4$ upper-triangular matrix representation in $\{1, x, x^2, x^3\}$. -/
@[nolint defsWithUnderscore]
def matExm3 (a₁ a₂ a₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, a₁, 2 * a₂, 6 * a₃],
              ![0, 1, 2 * a₁, 6 * a₂],
              ![0, 0, 1, 3 * a₁],
              ![0, 0, 0, 1]]

/-- Monomial basis $\{1, x, x^2, x^3\}$ of `mvPolyDegreeLE 1 3`. -/
@[nolint defsWithUnderscore]
def monoBasis1d3 : Module.Basis (Fin 4) ℝ (mvPolyDegreeLE 1 3) :=
  (MvPolynomial.basisRestrictTotalDegree (Fin 1) ℝ 3).reindex
    ⟨fun ⟨α, hα⟩ ↦ ⟨α 0, Nat.lt_succ_of_le (by
        have h : multiDeg α ≤ 3 := multiDeg_eq_finsupp_degree α ▸ hα
        rw [multiDeg_eq_sum] at h; simpa using h)⟩,
      fun k ↦ ⟨Finsupp.single 0 k.1, by
        rw [← multiDeg_eq_finsupp_degree, multiDeg_single]; exact Nat.le_of_lt_succ k.2⟩,
      fun ⟨α, _⟩ ↦ Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i; simp),
      fun ⟨k, _⟩ ↦ Fin.ext (by simp)⟩

/-- Matrix representation of `op1d3Group a₁ a₂ a₃` in the monomial basis $\{1, x, x^2, x^3\}$. -/
theorem toMatrix_exm3 (a₁ a₂ a₃ : ℝ) :
    LinearMap.toMatrix monoBasis1d3 monoBasis1d3 (op1d3Group a₁ a₂ a₃).toEnd =
      matExm3 a₁ a₂ a₃ := by
  ext i j
  rw [LinearMap.toMatrix_apply, monoBasis1d3, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, MvPolynomial.basisRestrictTotalDegree_repr_apply,
    show (op1d3Group a₁ a₂ a₃).toEnd = restrictDegOp 1 3 (series1d3Group a₁ a₂ a₃).val from rfl,
    restrictDegOp_coe_apply, MvPolynomial.coe_basisRestrictTotalDegree]
  simp only [Equiv.coe_fn_symm_mk]
  rw [constCoeffToPolyOp_apply, diffOpOfCoeffs_monomial_one, MvPolynomial.coeff_sum,
    sum_Iic_single_fin1]
  trans ∑ k ∈ Finset.range (j.1 + 1),
    (match k with | 0 => 1 | 1 => a₁ | 2 => a₂ | 3 => a₃ | _ => 0) *
      if j.1 - k = i.1 then ((j.1.choose k * k.factorial : ℕ) : ℝ) else 0
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j.1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hle : Finsupp.single (0 : Fin 1) k ≤ Finsupp.single 0 j.1 := fun x ↦ by
      fin_cases x; simp [hkj]
    have hch : multiChoose (Finsupp.single (0 : Fin 1) j.1) (Finsupp.single 0 k) =
        j.1.choose k := by rw [multiChoose_def]; simp
    rw [iterPDeriv_monomial, ite_eq_left_iff.mpr fun hc ↦ absurd hle hc, single_sub_fin1, hch,
      multiFactorial_single, mul_one, ← smul_eq_C_mul, coeff_smul, coeff_monomial, smul_eq_mul,
      coeff_series1d3Group]
    congr 1
    by_cases h : j.1 - k = i.1
    · have hs : Finsupp.single (0 : Fin 1) i.1 = Finsupp.single 0 (j.1 - k) := by rw [h]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hs.symm hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    · have hs : Finsupp.single (0 : Fin 1) (j.1 - k) ≠ Finsupp.single 0 i.1 := fun heq ↦
        h (by simpa using congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) heq)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hs,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  · fin_cases i <;> fin_cases j <;>
      simp [matExm3, Finset.sum_range_succ, Nat.factorial, Nat.choose] <;> ring

/-- Matrix nilpotency `(matExm3 a₁ a₂ a₃ - 1) ^ 4 = 0`. -/
theorem matExm3_sub_one_pow_four (a₁ a₂ a₃ : ℝ) : (matExm3 a₁ a₂ a₃ - 1) ^ 4 = 0 := by
  rw [show ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M ^ 4 = M * M * M * M from fun M ↦ by
    rw [pow_succ, pow_succ, pow_succ, pow_one]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matExm3, Matrix.mul_apply, Fin.sum_univ_four]

/-- Operator nilpotency `((op1d3Group a₁ a₂ a₃).toEnd - 1) ^ 4 = 0` on `mvPolyDegreeLE 1 3`. -/
theorem op1d3Group_sub_one_pow_four (a₁ a₂ a₃ : ℝ) :
    ((op1d3Group a₁ a₂ a₃).toEnd - 1) ^ 4 = 0 := by
  have h : (1 - (op1d3Group a₁ a₂ a₃).toEnd) ^ 4 = 0 :=
    constCoeffGroupDeg_one_sub_pow_succ_eq_zero (op1d3Group a₁ a₂ a₃)
  have hsq : ∀ A : Module.End ℝ (mvPolyDegreeLE 1 3), (A - 1) ^ 2 = (1 - A) ^ 2 := fun A ↦ by
    have hneg : A - 1 = -(1 - A) := by abel
    rw [hneg, sq, sq, neg_mul, mul_neg, neg_neg]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, ← pow_mul, h]

/-- Nilpotency `(op1d3Lie d₁ d₂ d₃).1 ^ 4 = 0` on `mvPolyDegreeLE 1 3`. -/
theorem op1d3Lie_pow_four (d₁ d₂ d₃ : ℝ) : (op1d3Lie d₁ d₂ d₃).1 ^ 4 = 0 :=
  constCoeffLieAlgDeg_pow_succ_eq_zero (op1d3Lie d₁ d₂ d₃).2

private lemma op1d3Group_eq_one_add_op1d3Lie (a₁ a₂ a₃ : ℝ) :
    (op1d3Group a₁ a₂ a₃).toEnd = 1 + (op1d3Lie a₁ a₂ a₃).1 := by
  change restrictDegOp 1 3 _ = 1 + restrictDegOp 1 3 _
  rw [← map_one (restrictDegOp 1 3), ← map_add, restrictDegOp_eq_iff]; intro α hα
  rw [multiIndex_fin1_eq_single α] at hα ⊢; rw [multiDeg_single] at hα
  rw [map_add, coeff_series1d3Group, coeff_series1d3Lie, MvPowerSeries.coeff_one]
  have hval : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3 := by omega
  rcases hval with h | h | h | h <;> simp [h]

private lemma op1d3Lie_linear_comb (c₁ c₂ c₃ a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃ : ℝ) :
    c₁ • (op1d3Lie a₁ a₂ a₃).1 + c₂ • (op1d3Lie b₁ b₂ b₃).1 + c₃ • (op1d3Lie d₁ d₂ d₃).1 =
      (op1d3Lie (c₁ * a₁ + c₂ * b₁ + c₃ * d₁) (c₁ * a₂ + c₂ * b₂ + c₃ * d₂)
        (c₁ * a₃ + c₂ * b₃ + c₃ * d₃)).1 := by
  change c₁ • restrictDegOp 1 3 _ + c₂ • restrictDegOp 1 3 _ + c₃ • restrictDegOp 1 3 _ =
    restrictDegOp 1 3 _
  simp only [← map_smul, ← map_add]; rw [restrictDegOp_eq_iff]; intro α hα
  rw [multiIndex_fin1_eq_single α] at hα ⊢; rw [multiDeg_single] at hα
  rw [map_add, map_add, map_smul, map_smul, map_smul]; simp only [smul_eq_mul, coeff_series1d3Lie]
  have hval : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3 := by omega
  rcases hval with h | h | h | h <;> simp [h]

/-- Closed-form truncated exponential on `constCoeffLieAlgDeg 1 3`. -/
theorem expDeg_op1d3Lie (d₁ d₂ d₃ : ℝ) :
    expDeg 1 3 (op1d3Lie d₁ d₂ d₃) =
      op1d3Group d₁ (d₂ + d₁ ^ 2 / 2) (d₃ + d₁ * d₂ + d₁ ^ 3 / 6) := by
  apply ConstCoeffGroupDeg.ext
  rw [expDeg_toEnd, op1d3Group_eq_one_add_op1d3Lie, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : (op1d3Lie d₁ d₂ d₃).1 ^ 2 = (op1d3Lie 0 (d₁ ^ 2) (2 * d₁ * d₂)).1 := by
    rw [sq, op1d3Lie_mul_eq]; congr 2 <;> ring
  have h3 : (op1d3Lie d₁ d₂ d₃).1 ^ 3 = (op1d3Lie 0 0 (d₁ ^ 3)).1 := by
    rw [pow_succ, h2, op1d3Lie_mul_eq]; congr 2 <;> ring
  have hf : ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ = 1 ∧ ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ = 1 ∧
      ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ = 2⁻¹ ∧ ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ = 6⁻¹ := by norm_num
  rw [pow_zero, pow_one, h2, h3, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, one_smul, one_smul,
    add_assoc, add_assoc]
  congr 1; rw [← add_assoc]
  have hc := op1d3Lie_linear_comb 1 (2 : ℝ)⁻¹ (6 : ℝ)⁻¹
    d₁ d₂ d₃ 0 (d₁ ^ 2) (2 * d₁ * d₂) 0 0 (d₁ ^ 3)
  rw [one_smul] at hc; rw [hc]; congr 2 <;> ring

/-- Closed-form truncated logarithm on `ConstCoeffGroupDeg 1 3`. -/
theorem logDeg_op1d3Group (a₁ a₂ a₃ : ℝ) :
    logDeg 1 3 (op1d3Group a₁ a₂ a₃) =
      op1d3Lie a₁ (a₂ - a₁ ^ 2 / 2) (a₃ - a₁ * a₂ + a₁ ^ 3 / 3) := by
  apply Subtype.ext; rw [logDeg_val, show Finset.Icc 1 3 = {1, 2, 3} from rfl]
  have h1sub : 1 - (op1d3Group a₁ a₂ a₃).toEnd = (op1d3Lie (-a₁) (-a₂) (-a₃)).1 := by
    rw [op1d3Group_eq_one_add_op1d3Lie]
    have hneg := op1d3Lie_linear_comb (-1) 0 0 a₁ a₂ a₃ 0 0 0 0 0 0
    simp only [zero_smul, add_zero] at hneg
    have hm1 : -(op1d3Lie a₁ a₂ a₃).1 = (-1 : ℝ) • (op1d3Lie a₁ a₂ a₃).1 :=
      LinearMap.ext fun p ↦ by simp
    calc (1 : Module.End ℝ (mvPolyDegreeLE 1 3)) - (1 + (op1d3Lie a₁ a₂ a₃).1)
        = -(op1d3Lie a₁ a₂ a₃).1 := by abel
      _ = (-1 : ℝ) • (op1d3Lie a₁ a₂ a₃).1 := hm1
      _ = (op1d3Lie (-1 * a₁ + 0 * 0 + 0 * 0) (-1 * a₂ + 0 * 0 + 0 * 0)
            (-1 * a₃ + 0 * 0 + 0 * 0)).1 := hneg
      _ = (op1d3Lie (-a₁) (-a₂) (-a₃)).1 := by congr 2 <;> ring
  have h2 : (1 - (op1d3Group a₁ a₂ a₃).toEnd) ^ 2 = (op1d3Lie 0 (a₁ ^ 2) (2 * a₁ * a₂)).1 := by
    rw [sq, h1sub, op1d3Lie_mul_eq]; congr 2 <;> ring
  have h3 : (1 - (op1d3Group a₁ a₂ a₃).toEnd) ^ 3 = (op1d3Lie 0 0 (-(a₁ ^ 3))).1 := by
    rw [pow_succ, h2, h1sub, op1d3Lie_mul_eq]; congr 2 <;> ring
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one,
    Nat.cast_one, inv_one, one_smul, Nat.cast_ofNat]
  rw [h2, h3, h1sub]
  have hcomb := op1d3Lie_linear_comb (-1) (-(2 : ℝ)⁻¹) (-(3 : ℝ)⁻¹)
    (-a₁) (-a₂) (-a₃) 0 (a₁ ^ 2) (2 * a₁ * a₂) 0 0 (-(a₁ ^ 3))
  have hm1 : -(op1d3Lie (-a₁) (-a₂) (-a₃)).1 = (-1 : ℝ) • (op1d3Lie (-a₁) (-a₂) (-a₃)).1 :=
    LinearMap.ext fun p ↦ by simp
  have hm2 : -((2 : ℝ)⁻¹ • (op1d3Lie 0 (a₁ ^ 2) (2 * a₁ * a₂)).1) =
      (-(2 : ℝ)⁻¹) • (op1d3Lie 0 (a₁ ^ 2) (2 * a₁ * a₂)).1 :=
    LinearMap.ext fun p ↦ by simp
  have hm3 : -((3 : ℝ)⁻¹ • (op1d3Lie 0 0 (-(a₁ ^ 3))).1) =
      (-(3 : ℝ)⁻¹) • (op1d3Lie 0 0 (-(a₁ ^ 3))).1 :=
    LinearMap.ext fun p ↦ by simp
  calc -((op1d3Lie (-a₁) (-a₂) (-a₃)).1 +
        ((2 : ℝ)⁻¹ • (op1d3Lie 0 (a₁ ^ 2) (2 * a₁ * a₂)).1 +
          (3 : ℝ)⁻¹ • (op1d3Lie 0 0 (-(a₁ ^ 3))).1))
      = -(op1d3Lie (-a₁) (-a₂) (-a₃)).1 +
          (-((2 : ℝ)⁻¹ • (op1d3Lie 0 (a₁ ^ 2) (2 * a₁ * a₂)).1) +
            -((3 : ℝ)⁻¹ • (op1d3Lie 0 0 (-(a₁ ^ 3))).1)) := by abel
    _ = (-1 : ℝ) • (op1d3Lie (-a₁) (-a₂) (-a₃)).1 +
          (-(2 : ℝ)⁻¹) • (op1d3Lie 0 (a₁ ^ 2) (2 * a₁ * a₂)).1 +
          (-(3 : ℝ)⁻¹) • (op1d3Lie 0 0 (-(a₁ ^ 3))).1 := by
        rw [hm1, hm2, hm3, add_assoc]
    _ = _ := by rw [hcomb]; congr 2 <;> ring

/-- Exponential computation for $A = 2\partial_x - \partial_x^2 + \partial_x^3 \in
\mathfrak{d}_{c,3}$: $\exp_3(A) = 1 + 2\partial_x + \partial_x^2 + \frac{1}{3}\partial_x^3$. -/
theorem problem_ch7_exp_example :
    expDeg 1 3 (op1d3Lie 2 (-1) 1) = op1d3Group 2 1 (1 / 3) := by
  rw [expDeg_op1d3Lie]
  congr 1 <;> norm_num

/-- Logarithm computation for $T = 1 - \partial_x + \partial_x^2 + \partial_x^3 \in
\mathfrak{D}_{c,3}$: $\log_3(T) = -\partial_x + \frac{1}{2}\partial_x^2 +
\frac{5}{3}\partial_x^3$. -/
theorem problem_ch7_log_example :
    logDeg 1 3 (op1d3Group (-1) 1 1) = op1d3Lie (-1) (1 / 2) (5 / 3) := by
  rw [logDeg_op1d3Group]
  congr 1 <;> norm_num

end ExamplesAndProblems

end Papers.arxiv_2602_10926

end
