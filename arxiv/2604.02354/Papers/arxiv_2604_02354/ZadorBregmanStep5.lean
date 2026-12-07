module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.Zador
public import PaperLib.InformationTheory.VectorQuantization.ZadorLower
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.VoronoiHessian
public import Papers.arxiv_2604_02354.ZadorBregmanProxy
public import Papers.arxiv_2604_02354.ZadorBregmanProxyAsymptotics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 2.1 / 4.0 / 5.2 Bridges and Step 5 (`P` versus `P_m` Control)

Formalizes the remaining Section 2.1, Section 4.0, and Section 5.2 bridges together with Step 5 of
Boutoille and Pagès (*Zador Theorem for optimal quantization with respect to Bregman divergences*,
`arXiv:2604.02354`):

1. **Additional bridges**:
   - `hypercubeConstant_eq_iInf_and_tendsto` (`Zador_Article.tex:395`).
   - `le_liminf_regularZador_error_ennreal` & `le_liminf_regularZador_distortion_ennreal`
     (`thm:reg_zador(b)` & `Zador_Article.tex:465`).
   - `integrable_rnDeriv_rpow_of_moment` (`Zador_Article.tex:450`, Graf–Luschgy Remark 6.3).
   - `limsup_bregmanOptQuantError_le_of_lipschitz_gradient` &
     `le_liminf_bregmanOptQuantDistortion_of_coercive_gradient` (`Zador_Article.tex:920-931`).
   - `exists_quadratic_of_bregmanDiv_translation_invariant` (`Zador_Article.tex:1463-1487`).
2. **Step 5 (`P` versus `P_m`)**: fine active subcube padding inside `U` and `L^1`-error control
   between `realBregmanOptQuantDistortion F P U r n` and
   `realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n`
   (`step5_proxy_asymptotic_comparison`).
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Additional Section 2.1, Section 4.0, and Section 5.2 Bridges -/

section AdditionalBridges

variable {d : ℕ}

/-- **Hypercube Quantization Constant Characterization (`Zador_Article.tex:395`)**:
`Q_r([0, 1]^d, N)` is strictly positive, finite, equals the infimum over `n ≥ 1` of
`n^(r/d) * e_{r,n}([0,1]^d, N)^r`, and equals its `n → ∞` limit. -/
theorem hypercubeConstant_eq_iInf_and_tendsto (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) :
    hypercubeConstantENNReal d N r =
        (⨅ (n : ℕ) (_ : 1 ≤ n), ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n) ∧
      0 < hypercubeConstant d N r ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n)
        atTop (𝓝 (hypercubeConstant d N r)) := by
  refine ⟨?_, hypercubeConstant_pos hd N hN hr,
    tendsto_unitCube_realOptQuantizationDistortion hd N hr⟩
  rw [hypercubeConstantENNReal_def]
  exact iInf_congr fun n ↦ iInf_congr fun _ ↦
    congrArg _ (unitCubeOptDistortion_eq_optQuantizationDistortion d N hr.le n)

/-- **Unconditional `ℝ≥0∞` Regular Zador Error Lower Bound (`thm:reg_zador(b)`)**. -/
theorem le_liminf_regularZador_error_ennreal (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    hypercubeConstantENNReal d N r ^ (1 / r) *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
        optQuantizationError (seminormDist N) P Set.univ r n) atTop :=
  le_liminf_optQuantizationError_zador hd N hN hr P

/-- **Unconditional `ℝ≥0∞` Regular Zador Distortion Lower Bound (`Zador_Article.tex:465`)**. -/
theorem le_liminf_regularZador_distortion_ennreal (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    hypercubeConstantENNReal d N r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop :=
  le_liminf_optQuantizationDistortion_zador hd N hN hr P

/-- **Graf–Luschgy Remark 6.3 (`Zador_Article.tex:450`)**: a finite `(r + δ)`-th Euclidean moment
implies `h ∈ L^{d/(d+r)}(λ_d)`, i.e. `ξ ↦ (P.rnDeriv volume ξ).toReal ^ (d / (d + r))` is
Lebesgue integrable. -/
theorem integrable_rnDeriv_rpow_of_moment {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Integrable (fun ξ ↦ (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) volume := by
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg d) (add_nonneg (Nat.cast_nonneg d) hr.le)
  have hlt : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤ := by
    simpa only [p, finrank_euclideanSpace_fin] using
      lintegral_rnDeriv_rpow_lt_top_of_moment P volume hr hδ hmom
  refine ⟨((Measure.measurable_rnDeriv P volume).ennreal_toReal.pow_const p).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ((lintegral_mono fun ξ ↦ ?_).trans_lt hlt)⟩
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_nn]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp_nn

/-- **Preliminary Lipschitz-Gradient Asymptotic Upper Bound (`Zador_Article.tex:920-922`)**:
if `gradient F` is `K`-Lipschitz on open convex `U` and `P` has finite `(r + δ)`-th moment with
`P Uᶜ = 0`, then `limsup n^(1/d) e_{r,n}(P, U, φ_F)` is bounded by `√(K / 2)` times the sharp
Euclidean Zador limit. -/
theorem limsup_bregmanOptQuantError_le_of_lipschitz_gradient (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hUne : U.Nonempty) (hFconv : ConvexOn ℝ U F) (hU : IsOpen U)
    (hFd : DifferentiableOn ℝ F U) (hLip : LipschitzOnWith K (gradient F) U)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realBregmanOptQuantError F P U r n) atTop ≤
      Real.sqrt ((K : ℝ) / 2) *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) := by
  let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin d))
  have hzad := tendsto_realOptQuantizationError_zador_of_enorm hd N
    (fun _ h ↦ norm_eq_zero.mp h) hr hδ P hmom
  have htend_mul := hzad.const_mul (Real.sqrt ((K : ℝ) / 2))
  rw [← mul_assoc] at htend_mul
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n ≤
        Real.sqrt ((K : ℝ) / 2) * ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (seminormDist N) P Set.univ r n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbd := bregmanOptQuantError_le_sqrt_lipschitz_mul_edist_univ hUne hFconv hU hFd hLip
      P hP hr hn
    have hedist_fin : optQuantizationError edist P Set.univ r n ≠ ⊤ := by
      rw [optQuantizationError_def]
      refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le) ?_
      refine ((optQuantizationDistortion_le_of_subset edist P Set.univ r (Set.subset_univ _)
        (Finset.singleton_nonempty 0) (by simpa using hn)).trans_lt ?_).ne
      rw [quantizationDistortion_singleton]
      have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d), edist ξ 0 ^ r ≤ 1 + ‖ξ‖ₑ ^ (r + δ) := fun ξ ↦ by
        rw [edist_zero_right]
        by_cases hle : ‖ξ‖ₑ ≤ 1
        · exact (ENNReal.rpow_le_rpow hle hr.le).trans
            (by rw [ENNReal.one_rpow]; exact self_le_add_right 1 _)
        · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hle) (by linarith)).trans
            le_add_self
      refine (lintegral_mono h1).trans_lt ?_
      rw [lintegral_add_left measurable_const, lintegral_const]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top P _), hmom⟩
    have hreal : realBregmanOptQuantError F P U r n ≤
        Real.sqrt ((K : ℝ) / 2) * realOptQuantizationError (seminormDist N) P Set.univ r n := by
      rw [realBregmanOptQuantError_def, realOptQuantizationError_def,
        seminormDist_normSeminorm_eq_edist]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hedist_fin) hbd).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])
    exact (mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq
      (by ring)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * realBregmanOptQuantError F P U r n) :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (by rw [realBregmanOptQuantError_def]; exact ENNReal.toReal_nonneg))⟩
  exact (Filter.limsup_le_limsup hev_le hcobdd htend_mul.isBoundedUnder_le).trans_eq
    htend_mul.limsup_eq

/-- **Preliminary Coercive-Gradient Asymptotic Lower Bound (`Zador_Article.tex:925-931`)**:
if `gradient F` is `α`-coercive (`α > 0`) on open convex `U` and `P Uᶜ = 0`, then
`liminf n^(r/d) e_{r,n}(P, U, φ_F)^r` is bounded below by `(α / 2)^(r / 2)` times the
Euclidean Zador lower bound. -/
theorem le_liminf_bregmanOptQuantDistortion_of_coercive_gradient (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hFd : DifferentiableOn ℝ F U) (hα : 0 < α)
    (hcoerc : ∀ ξ ∈ U, ∀ x ∈ U, α * ‖ξ - x‖ ^ 2 ≤ ⟪gradient F ξ - gradient F x, ξ - x⟫_ℝ)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hP : P Uᶜ = 0) :
    ENNReal.ofReal ((α / 2) ^ (r / 2)) *
        hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        bregmanOptQuantDistortion F P U r n) atTop := by
  let N := normSeminorm ℝ (EuclideanSpace ℝ (Fin d))
  let c : ℝ≥0∞ := ENNReal.ofReal ((α / 2) ^ (r / 2))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hα) _)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hzad := le_liminf_optQuantizationDistortion_zador hd N (fun _ h ↦ norm_eq_zero.mp h) hr P
  have hpt : ∀ n : ℕ, c * (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      optQuantizationDistortion (seminormDist N) P Set.univ r n) ≤
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) * bregmanOptQuantDistortion F P U r n := fun n ↦ by
    have herr := sqrt_half_coercive_mul_edist_le_bregmanOptQuantError hU hUconv hFd hα hcoerc
      P hP hr n
    have hrpow := ENNReal.rpow_le_rpow herr hr.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, optQuantizationError_def, one_div,
      ENNReal.rpow_inv_rpow hr.ne', bregmanOptQuantError_def, optQuantizationError_def,
      ← bregmanOptQuantDistortion_def, one_div, ENNReal.rpow_inv_rpow hr.ne',
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (half_pos hα).le, show (1 / 2 : ℝ) * r = r / 2 by ring,
      ← seminormDist_normSeminorm_eq_edist] at hrpow
    calc c * (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n)
      _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          (c * optQuantizationDistortion (seminormDist N) P Set.univ r n) := by ring
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          bregmanOptQuantDistortion F P U r n := mul_le_mul_right hrpow _
  rw [mul_assoc]
  refine (mul_le_mul_right hzad c).trans ?_
  have hlim_mul : c * Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop ≤
      Filter.liminf (fun n : ℕ ↦ c * (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n)) atTop := by
    by_contra hlt
    obtain ⟨b, hb_gt, _⟩ := exists_between (not_le.mp hlt)
    have hb_div : b / c < Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop :=
      (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).mpr (by rwa [mul_comm])
    rw [Filter.liminf_eq] at hb_div hb_gt
    obtain ⟨u, hu_ev, hbu⟩ := lt_sSup_iff.mp hb_div
    have hbc : b ≤ c * u :=
      ((ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).mp hbu).le.trans_eq (mul_comm u c)
    exact not_le_of_gt hb_gt (hbc.trans (le_sSup (hu_ev.mono fun n hn ↦ mul_le_mul_right hn c)))
  exact hlim_mul.trans (Filter.liminf_le_liminf (Eventually.of_forall hpt))

/-- **Isotropic Bregman Divergence Characterization (`Zador_Article.tex:1463-1487`)**:
if `F : ℝ^d → ℝ` is `C^2` with positive-definite Hessian everywhere and `bregmanDiv F ξ x =
φ (ξ - x)` for a differentiable function `φ : ℝ^d → ℝ`, then `hessianOp F x h = gradient φ h`
for all `x, h` (so `hessianMatrix F` is constant) and `F x = ⟪x, S.toEuclideanLin x⟫_ℝ +
⟪a, x⟫_ℝ + b` for a positive-definite matrix `S`, vector `a`, and scalar `b`. -/
theorem exists_quadratic_of_bregmanDiv_translation_invariant
    {F φ : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    (hPos : ∀ x, (hessianMatrix F x).PosDef) (hφ : Differentiable ℝ φ)
    (hiso : ∀ ξ x, bregmanDiv F ξ x = φ (ξ - x)) :
    (∀ x h, hessianOp F x h = gradient φ h) ∧
      ∃ (S : Matrix (Fin d) (Fin d) ℝ) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ),
        S.PosDef ∧ ∀ x, F x = ⟪x, S.toEuclideanLin x⟫_ℝ + ⟪a, x⟫_ℝ + b := by
  have hFd : Differentiable ℝ F := hF.differentiable two_ne_zero
  have hhess_eq : ∀ x h, hessianOp F x h = gradient φ h := fun x h ↦ by
    let ξ := x + h
    have hξx : ξ - x = h := add_sub_cancel_left x h
    have hG : HasFDerivAt (gradient F) (hessianOp F x) x :=
      ((hF.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have hsym := isSymmetric_hessianOp isOpen_univ hFd.differentiableOn (Set.mem_univ x)
      hG.differentiableAt
    refine ext_inner_right ℝ fun v ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
    have hγ : HasDerivAt γ v 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x <;> simp
    have hγ0 : γ 0 = x := by simp [γ]
    have hF_t : HasDerivAt (fun t : ℝ ↦ F ξ - F (γ t)) (-⟪gradient F x, v⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ F (γ t)) ⟪gradient F x, v⟫_ℝ 0 := by
        have hF0 : HasFDerivAt F (innerSL ℝ (gradient F x)) (γ 0) :=
          hγ0.symm ▸ (hFd.differentiableAt (x := x)).hasGradientAt.hasFDerivAt
        convert hF0.comp_hasDerivAt 0 hγ <;> simp [innerSL_apply_apply]
      convert (hasDerivAt_const (0 : ℝ) (F ξ)).sub h1; simp
    have hG_t : HasDerivAt (fun t : ℝ ↦ gradient F (γ t)) (hessianOp F x v) 0 := by
      have hG0 : HasFDerivAt (gradient F) (hessianOp F x) (γ 0) := hγ0.symm ▸ hG
      convert hG0.comp_hasDerivAt 0 hγ; rfl
    have hsub_t : HasDerivAt (fun t : ℝ ↦ ξ - γ t) (-v) 0 := by
      convert (hasDerivAt_const (0 : ℝ) ξ).sub hγ; simp
    have hinn_t : HasDerivAt (fun t : ℝ ↦ ⟪gradient F (γ t), ξ - γ t⟫_ℝ)
        (⟪hessianOp F x v, h⟫_ℝ - ⟪gradient F x, v⟫_ℝ) 0 := by
      convert hG_t.inner ℝ hsub_t using 1
      simp only [hγ0, hξx, inner_neg_right]; ring
    have h1 : HasDerivAt (fun t : ℝ ↦ bregmanDiv F ξ (γ t)) (-⟪hessianOp F x v, h⟫_ℝ) 0 := by
      convert hF_t.sub hinn_t using 1
      · ext t; rfl
      · ring
    have h2 : HasDerivAt (fun t : ℝ ↦ φ (ξ - γ t)) (-⟪gradient φ h, v⟫_ℝ) 0 := by
      have hx0 : ξ - γ 0 = h := by simp [hγ0, hξx]
      have hφ0 : HasFDerivAt φ (innerSL ℝ (gradient φ h)) (ξ - γ 0) :=
        hx0.symm ▸ (hφ.differentiableAt (x := h)).hasGradientAt.hasFDerivAt
      convert hφ0.comp_hasDerivAt 0 hsub_t <;> simp [innerSL_apply_apply]
    have h1' : HasDerivAt (fun t : ℝ ↦ φ (ξ - γ t)) (-⟪hessianOp F x v, h⟫_ℝ) 0 := by
      simpa only [hiso ξ] using h1
    have hv : ⟪hessianOp F x v, h⟫_ℝ = ⟪gradient φ h, v⟫_ℝ := neg_inj.mp (h1'.unique h2)
    have hsym_vh : ⟪hessianOp F x v, h⟫_ℝ = ⟪v, hessianOp F x h⟫_ℝ := hsym v h
    rw [← hv, hsym_vh, real_inner_comm]
  refine ⟨hhess_eq, (1 / 2 : ℝ) • hessianMatrix F 0, gradient F 0, F 0, ?_, fun x ↦ ?_⟩
  · exact (hPos 0).smul (by positivity : (0 : ℝ) < 1 / 2)
  · have hconst : ∀ y, hessianOp F y = hessianOp F 0 := fun y ↦
      ContinuousLinearMap.ext fun h ↦ (hhess_eq y h).trans (hhess_eq 0 h).symm
    have hdiv := bregmanDiv_eq_integral_one_sub isOpen_univ convex_univ hF.contDiffOn
      (Set.mem_univ x) (Set.mem_univ 0)
    simp only [sub_zero, hconst] at hdiv
    have hint : (∫ u in (0 : ℝ)..1, (1 - u) * ⟪hessianOp F 0 x, x⟫_ℝ) =
        (1 / 2 : ℝ) * ⟪x, (hessianMatrix F 0).toEuclideanLin x⟫_ℝ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id, inner_toEuclideanLin_hessianMatrix,
        real_inner_comm]
      norm_num
    rw [bregmanDiv_def, sub_zero, hint] at hdiv
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_right]
    linarith

end AdditionalBridges

/-! ### 2. Step 5: `P` versus `P_m` Normalized Distortion Control -/

section Step5ProxyVsTrue

variable {d : ℕ}

private lemma continuousOn_finset_inf'_div {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {A : Set (EuclideanSpace ℝ (Fin d))} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun ξ ↦ s.inf' hs (f · ξ)) A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.mp hs)
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun ξ ↦ (insert a t).inf' hs (f · ξ)) =
          fun ξ ↦ min (f a ξ) (t.inf' ht (f · ξ)) := funext fun ξ ↦ Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).inf
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Measurability of `A.indicator f` when `A` is closed and `f` is continuous on `A`. -/
theorem measurable_indicator_of_continuousOn_isClosed
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsClosed A)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f A) :
    Measurable (A.indicator f) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hcont_sub : Continuous (A.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  by_cases h0 : (0 : ℝ) ∈ V
  · obtain ⟨F_sub, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp
      (hV.isClosed_compl.preimage hcont_sub)
    have hpre : (A.indicator f) ⁻¹' Vᶜ = A ∩ F_sub := by
      ext ξ
      by_cases hξ : ξ ∈ A
      · have hmem : ξ ∈ F_sub ↔ f ξ ∉ V := Set.ext_iff.mp hF_eq ⟨ξ, hξ⟩
        simp [hξ, hmem.symm]
      · simp [hξ, h0]
    rw [← MeasurableSet.compl_iff, ← Set.preimage_compl, hpre]
    exact hA.measurableSet.inter hF_closed.measurableSet
  · obtain ⟨U_sub, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hV.preimage hcont_sub)
    have hpre : (A.indicator f) ⁻¹' V = A ∩ U_sub := by
      ext ξ
      by_cases hξ : ξ ∈ A
      · have hmem : ξ ∈ U_sub ↔ f ξ ∈ V := Set.ext_iff.mp hU_eq ⟨ξ, hξ⟩
        simp [hξ, hmem.symm]
      · simp [hξ, h0]
    rw [hpre]
    exact hA.measurableSet.inter hU_open.measurableSet

private lemma exists_cell_cover_of_mem_boxClosed (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ boxClosed x0 L) :
    ∃ j : Fin d → Fin k, ξ ∈ boxClosed (cellCorner x0 L k j) (L / k) ∧
      ‖ξ - cellCenter x0 L k j‖ ≤ Real.sqrt d * (L / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcoord : ∀ i : Fin d, ∃ ji : Fin k,
      ξ i ∈ Set.Icc (x0 i + ((ji : ℕ) : ℝ) * (L / k))
        (x0 i + ((ji : ℕ) : ℝ) * (L / k) + L / k) ∧
      |ξ i - (x0 i + ((ji : ℕ) : ℝ) * (L / k) + L / (2 * (k : ℝ)))| ≤ L / (2 * (k : ℝ)) := by
    intro i
    have hξi := hξ i; simp only [Set.mem_Icc] at hξi
    let u : ℝ := (ξ i - x0 i) / L
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hξi.1) hL.le
    have hu1 : u ≤ 1 := (div_le_one hL).mpr (by linarith [hξi.2])
    let n0 : ℕ := min (k - 1) (Nat.floor (u * (k : ℝ)))
    refine ⟨⟨n0, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hk zero_lt_one)⟩, ?_⟩
    have hbounds : (n0 : ℝ) ≤ u * (k : ℝ) ∧ u * (k : ℝ) ≤ (n0 : ℝ) + 1 := by
      by_cases hfl : Nat.floor (u * (k : ℝ)) ≤ k - 1
      · have hn0 : n0 = Nat.floor (u * (k : ℝ)) := min_eq_right hfl
        exact ⟨hn0 ▸ Nat.floor_le (mul_nonneg hu0 hk_pos.le),
          (hn0 ▸ Nat.lt_floor_add_one (u * (k : ℝ))).le⟩
      · have hn0 : n0 = k - 1 := min_eq_left (le_of_not_ge hfl)
        have hcast : (n0 : ℝ) = (k : ℝ) - 1 := by rw [hn0, Nat.cast_sub hk, Nat.cast_one]
        have hge : (k : ℝ) ≤ u * (k : ℝ) :=
          (Nat.cast_le (α := ℝ).mpr (by omega : k ≤ Nat.floor (u * (k : ℝ)))).trans
            (Nat.floor_le (mul_nonneg hu0 hk_pos.le))
        exact ⟨by linarith, by nlinarith⟩
    have hlo : x0 i + (n0 : ℝ) * (L / k) ≤ ξ i := by
      have := (div_le_iff₀ hk_pos).mpr hbounds.1
      have huL : u * L = ξ i - x0 i := div_mul_cancel₀ _ hL.ne'
      calc x0 i + (n0 : ℝ) * (L / k) = x0 i + ((n0 : ℝ) / k) * L := by ring
        _ ≤ x0 i + u * L := by nlinarith
        _ = ξ i := by linarith
    have hhi : ξ i ≤ x0 i + (n0 : ℝ) * (L / k) + L / k := by
      have := (le_div_iff₀ hk_pos).mpr hbounds.2
      have huL : u * L = ξ i - x0 i := div_mul_cancel₀ _ hL.ne'
      calc ξ i = x0 i + u * L := by linarith
        _ ≤ x0 i + (((n0 : ℝ) + 1) / k) * L := by nlinarith
        _ = x0 i + (n0 : ℝ) * (L / k) + L / k := by ring
    refine ⟨⟨hlo, hhi⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      have hhalf : 2 * (L / (2 * (k : ℝ))) = L / (k : ℝ) := by ring
    · linarith
    · linarith
  choose j hj_mem hj_abs using hcoord
  refine ⟨j, fun i ↦ by simpa [cellCorner_apply] using hj_mem i, ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖(ξ - cellCenter x0 L k j) i‖ ^ 2 ≤
      ∑ _i : Fin d, (L / (2 * (k : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    have hi : |(ξ - cellCenter x0 L k j) i| ≤ L / (2 * (k : ℝ)) := by
      simpa [cellCenter_apply, PiLp.sub_apply] using hj_abs i
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc Real.sqrt (∑ i : Fin d, ‖(ξ - cellCenter x0 L k j) i‖ ^ 2)
    _ ≤ Real.sqrt ((d : ℝ) * (L / (2 * (k : ℝ))) ^ 2) :=
      Real.sqrt_le_sqrt (hsq.trans_eq (by simp))
    _ = Real.sqrt d * (L / (2 * (k : ℝ))) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

private lemma exists_fine_padding_codebook {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hKenv_ne : (boxClosed x0 L ∩ closure (epsInterior U ε₀)).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃ (k₀ : ℕ) (C_pad : ℝ), 1 ≤ k₀ ∧ 0 ≤ C_pad ∧
      ∀ {k : ℕ}, k₀ ≤ k →
        let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
        let Γ_pad := (activeIdx K_env x0 L k).image (cellCenter x0 L k)
        Γ_pad.Nonempty ∧ Γ_pad.card ≤ k ^ d ∧ (Γ_pad : Set _) ⊆ U ∧
          ∀ ξ ∈ K_env, ∃ a ∈ Γ_pad, bregmanDiv F ξ a ^ (r / 2) ≤ C_pad * (k : ℝ) ^ (-r) := by
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_eps : K_env ⊆ epsInterior U (2 * (ε₀ / 4)) := fun x ⟨_, hxcl⟩ ↦ by
    have hlt : 2 * (ε₀ / 4) < ε₀ := by linarith
    exact closure_epsInterior_subset_of_lt hlt (by positivity) hxcl
  obtain ⟨k₀, hk₀, hk₀_sub⟩ := exists_activeIdx_subset_compact_epsInterior x0 hL
    (by positivity : 0 < ε₀ / 4) hKenv_eps
  let K_pad := boxClosed x0 L ∩ closure (epsInterior U (ε₀ / 4))
  have hKpad_comp : IsCompact K_pad := (isCompact_boxClosed x0 L).inter_right isClosed_closure
  have hKpad_U : K_pad ⊆ U := fun x ⟨_, hxcl⟩ ↦
    (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt
      (by positivity : 0 < ε₀ / 4) (by positivity) hxcl)).1
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  obtain ⟨_, M, _, hM_nn, _, hM_le⟩ := exists_uniform_hessian_bounds hU hF hKpad_comp hKpad_U
    fun y hy ↦ (posDef_hessianMatrix_iff hU hFd (hKpad_U hy)
      (differentiableAt_gradient_of_contDiffOn hU hF (hKpad_U hy))).mp (hPos y (hKpad_U hy))
  let C_pad : ℝ := ((M / 2) * (Real.sqrt d * (L / 2)) ^ 2) ^ (r / 2)
  refine ⟨k₀, C_pad, hk₀, by positivity, fun {k} hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨ξ₀, hξ₀⟩ := hKenv_ne
  obtain ⟨j₀, hj₀_box, _⟩ := exists_cell_cover_of_mem_boxClosed x0 hL hk1 hξ₀.1
  have hj₀_act : j₀ ∈ activeIdx K_env x0 L k := mem_activeIdx_iff.mpr ⟨ξ₀, hj₀_box, hξ₀⟩
  refine ⟨⟨cellCenter x0 L k j₀, Finset.mem_image_of_mem _ hj₀_act⟩,
    (Finset.card_image_le.trans (Finset.card_le_univ _)).trans_eq
      (by simp [Fintype.card_pi, Fintype.card_fin]),
    fun a ha ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨j, hj, rfl⟩
    exact hKpad_U (hk₀_sub hk j hj (cellCenter_mem_boxClosed x0 hL.le hk1 j))
  · obtain ⟨j, hj_box, hj_dist⟩ := exists_cell_cover_of_mem_boxClosed x0 hL hk1 hξ.1
    have hj_act : j ∈ activeIdx K_env x0 L k := mem_activeIdx_iff.mpr ⟨ξ, hj_box, hξ⟩
    let a := cellCenter x0 L k j
    have ha_box : a ∈ boxClosed (cellCorner x0 L k j) (L / k) :=
      cellCenter_mem_boxClosed x0 hL.le hk1 j
    have hsub_pad : boxClosed (cellCorner x0 L k j) (L / k) ⊆ K_pad := hk₀_sub hk j hj_act
    have hdiv_le : bregmanDiv F ξ a ≤ (M / 2) * ‖ξ - a‖ ^ 2 := by
      rw [bregmanDiv_eq_integral_one_sub hU hUconv hF (hKpad_U (hsub_pad hj_box))
        (hKpad_U (hsub_pad ha_box))]
      have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, a + u • (ξ - a) ∈ K_pad := fun u hu ↦ by
        rw [show a + u • (ξ - a) = (1 - u) • a + u • ξ by module]
        exact hsub_pad ((convex_boxClosed _ _) ha_box hj_box
          (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u))
      have hcont : ContinuousOn (fun u : ℝ ↦
          (1 - u) * ⟪hessianOp F (a + u • (ξ - a)) (ξ - a), ξ - a⟫_ℝ) (Set.Icc (0 : ℝ) 1) := by
        have hH : ContinuousOn (fun u : ℝ ↦ hessianOp F (a + u • (ξ - a))) (Set.Icc (0 : ℝ) 1) :=
          ContinuousOn.comp (t := U)
            (fun _ hy ↦ ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient
              le_rfl).continuousWithinAt)
            (by fun_prop : Continuous fun w : ℝ ↦ a + w • (ξ - a)).continuousOn
            fun u hu ↦ hKpad_U (hseg u hu)
        exact (continuousOn_const.sub continuousOn_id).mul (((ContinuousLinearMap.apply ℝ
          (EuclideanSpace ℝ (Fin d)) (ξ - a)).continuous.comp_continuousOn hH).inner
          continuousOn_const)
      have hint_hi : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * (M * ‖ξ - a‖ ^ 2)) volume 0 1 :=
        ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hcont.intervalIntegrable_of_Icc zero_le_one) hint_hi fun u hu ↦
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _)).trans
              ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM_le _ (hseg u hu))
                (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)))))
          (sub_nonneg.mpr hu.2)
      have hval : (∫ u in (0 : ℝ)..1, (1 - u) * (M * ‖ξ - a‖ ^ 2)) = (M / 2) * ‖ξ - a‖ ^ 2 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
          intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1),
          intervalIntegral.integral_const, integral_id]
        ring
      exact hmono.trans_eq hval
    have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
    have hdiv_nn : 0 ≤ bregmanDiv F ξ a := bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd
      (hKpad_U (hsub_pad hj_box)) (hKpad_U (hsub_pad ha_box))
    have hsq_le : (M / 2) * ‖ξ - a‖ ^ 2 ≤
        ((M / 2) * (Real.sqrt d * (L / 2)) ^ 2) * ((k : ℝ) ^ (-2 : ℝ)) := by
      have h1 : ‖ξ - a‖ ^ 2 ≤ (Real.sqrt d * (L / 2)) ^ 2 * ((k : ℝ) ^ (-2 : ℝ)) := by
        calc ‖ξ - a‖ ^ 2
          _ ≤ (Real.sqrt d * (L / (2 * (k : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hj_dist 2
          _ = (Real.sqrt d * (L / 2)) ^ 2 * ((k : ℝ) ^ (-2 : ℝ)) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
              Real.rpow_natCast]
            field_simp [hk_pos.ne']
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    refine ⟨a, Finset.mem_image_of_mem _ hj_act,
      (Real.rpow_le_rpow hdiv_nn (hdiv_le.trans hsq_le) (by positivity)).trans_eq ?_⟩
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le, show (-2 : ℝ) * (r / 2) = -r by ring]

private lemma realBregmanQuantDistortion_eq_integral_mul_density
    {U A : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) (hAcomp : IsCompact A) (hAU : A ⊆ U)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμA : μ Aᶜ = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nn : ∀ ξ, 0 ≤ w ξ) (hw_meas : Measurable w)
    (hw_int : Integrable w volume) (hμ_eq : μ = volume.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {r C : ℝ} (hr : 0 < r) {Γ : Finset (EuclideanSpace ℝ (Fin d))}
    (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U)
    (hbd : ∀ ξ ∈ A, (Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) ^ (r / 2) ≤ C) :
    realBregmanQuantDistortion F μ r Γ =
      ∫ ξ, A.indicator (fun y ↦ (Γ.inf' hΓne fun a ↦ bregmanDiv F y a) ^ (r / 2)) ξ * w ξ := by
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hμU : μ Uᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hAU) hμA
  let g_raw : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ (Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) ^ (r / 2)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator g_raw
  have hg_cont : ContinuousOn g_raw A :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
      (continuousOn_finset_inf'_div hΓne fun a _ ↦ by
        simp_rw [bregmanDiv_def]
        exact ((hF.continuousOn.mono hAU).sub continuousOn_const).sub
          ((innerSL ℝ (gradient F a)).continuous.comp
            (continuous_id.sub continuous_const)).continuousOn)
  have hg_meas : Measurable g :=
    measurable_indicator_of_continuousOn_isClosed hAcomp.isClosed hg_cont
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Set.indicator_nonneg (fun y hy ↦ Real.rpow_nonneg
    (Finset.le_inf' hΓne _ fun a ha ↦
      bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hAU hy) (hΓU ha)) _) ξ
  have hg_le : ∀ ξ, g ξ ≤ max C 0 := fun ξ ↦ by
    by_cases hξ : ξ ∈ A
    · simp only [g, Set.indicator_of_mem hξ]; exact (hbd ξ hξ).trans (le_max_left C 0)
    · simp only [g, Set.indicator_of_notMem hξ]; exact le_max_right C 0
  have hgw_int : Integrable (fun ξ ↦ g ξ * w ξ) volume :=
    (hw_int.const_mul (max C 0)).mono' (hg_meas.mul hw_meas).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn ξ) (hw_nn ξ))]
        exact mul_le_mul_of_nonneg_right (hg_le ξ) (hw_nn ξ))
  have hlint : bregmanQuantDistortion F μ r Γ =
      ∫⁻ ξ, ENNReal.ofReal (g ξ * w ξ) ∂volume := by
    rw [bregmanQuantDistortion_eq_lintegral_rpow_div_two hstrict.convexOn hU hFd μ hμU hr hΓU hΓne]
    have hae : ∀ᵐ ξ ∂μ, ENNReal.ofReal ((Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) ^ (r / 2)) =
        ENNReal.ofReal (g ξ) := (ae_iff.mpr hμA).mono fun ξ hξA ↦ by
      simp only [g, g_raw, Set.indicator_of_mem hξA]
    rw [lintegral_congr_ae hae, hμ_eq,
      lintegral_withDensity_eq_lintegral_mul _ hw_meas.ennreal_ofReal hg_meas.ennreal_ofReal]
    exact lintegral_congr fun ξ ↦ by
      dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hw_nn ξ), mul_comm]
  have hof := ofReal_integral_eq_lintegral_ofReal hgw_int
    (Eventually.of_forall fun ξ ↦ mul_nonneg (hg_nn ξ) (hw_nn ξ))
  rw [realBregmanQuantDistortion_def, hlint, ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun ξ ↦ mul_nonneg (hg_nn ξ) (hw_nn ξ))]

private lemma abs_realBregmanQuantDistortion_sub_proxy_le
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L)
    (hKeps : K ⊆ epsInterior U (2 * ε₀)) (hε₀ : 0 < ε₀) (hKbox : K ⊆ boxClosed x0 L)
    {m : ℕ} (hm : 1 ≤ m)
    (hsub : ∀ j ∈ activeIdx K x0 L m,
      boxClosed (cellCorner x0 L m j) (L / m) ⊆ boxClosed x0 L ∩ closure (epsInterior U ε₀))
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓne : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U)
    (hbound : ∀ ξ ∈ boxClosed x0 L ∩ closure (epsInterior U ε₀),
      ∃ a ∈ Γ, bregmanDiv F ξ a ^ (r / 2) ≤ C) :
    |realBregmanQuantDistortion F P r Γ -
        realBregmanQuantDistortion F (proxyMeasure P x0 L m) r Γ| ≤
      C * ∫ ξ in boxClosed x0 L,
        |cubeAverage (fun y ↦ (P.rnDeriv volume y).toReal) x0 L m ξ -
          (P.rnDeriv volume ξ).toReal| := by
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_comp : IsCompact K_env := (isCompact_boxClosed x0 L).inter_right isClosed_closure
  have hKenv_U : K_env ⊆ U := fun x ⟨_, hxcl⟩ ↦
    (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt hε₀ hε₀ hxcl)).1
  have hK_Kenv : K ⊆ K_env := fun ξ hξ ↦
    ⟨hKbox hξ, subset_closure (epsInterior_anti (by linarith) (hKeps hξ))⟩
  have hPKenv : P K_envᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hPK
  have hPm_Kenv : proxyMeasure P x0 L m K_envᶜ = 0 := proxyMeasure_compl_eq_zero hPK x0 hL hm hsub
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  have : IsProbabilityMeasure (proxyMeasure P x0 L m) :=
    isProbabilityMeasure_proxyMeasure hPac hL hPbox hm
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (P.rnDeriv volume y).toReal
  have hh_nn : ∀ y, 0 ≤ h y := fun _ ↦ ENNReal.toReal_nonneg
  let h_m : EuclideanSpace ℝ (Fin d) → ℝ := cubeAverage h x0 L m
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv P volume).ennreal_toReal
  have hh_int : Integrable h volume :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P volume).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne
  have hP_wd : P = volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ)) := by
    have hae : (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume] P.rnDeriv volume :=
      (Measure.rnDeriv_lt_top P volume).mono fun ξ hξ ↦ ENNReal.ofReal_toReal hξ.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq P volume hPac]
  have hbd_inf : ∀ ξ ∈ K_env, (Γ.inf' hΓne fun a ↦ bregmanDiv F ξ a) ^ (r / 2) ≤ C :=
    fun ξ hξ ↦ by
      obtain ⟨a, ha, ha_le⟩ := hbound ξ hξ
      exact (Real.rpow_le_rpow (Finset.le_inf' hΓne _ fun b hb ↦
        bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hKenv_U hξ) (hΓU hb))
        (Finset.inf'_le (fun b ↦ bregmanDiv F ξ b) ha) (by positivity)).trans ha_le
  have h1 := realBregmanQuantDistortion_eq_integral_mul_density hU hUconv hF hPos hKenv_comp
    hKenv_U hPKenv hh_nn hh_meas hh_int hP_wd hr hΓne hΓU hbd_inf
  have h2 := realBregmanQuantDistortion_eq_integral_mul_density hU hUconv hF hPos hKenv_comp
    hKenv_U hPm_Kenv (cubeAverage_nonneg hh_nn x0 L m)
    (measurable_cubeAverage h x0 L m) (integrable_cubeAverage h x0 L m)
    (proxyMeasure_eq_withDensity_cubeAverage hPac x0 hL hm) hr hΓne hΓU hbd_inf
  let g := K_env.indicator fun y ↦ (Γ.inf' hΓne fun a ↦ bregmanDiv F y a) ^ (r / 2)
  have hg_cont : ContinuousOn (fun y ↦ (Γ.inf' hΓne fun a ↦ bregmanDiv F y a) ^ (r / 2)) K_env :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
      (continuousOn_finset_inf'_div hΓne fun a _ ↦ by
        simp_rw [bregmanDiv_def]
        exact ((hF.continuousOn.mono hKenv_U).sub continuousOn_const).sub
          ((innerSL ℝ (gradient F a)).continuous.comp
            (continuous_id.sub continuous_const)).continuousOn)
  have hg_meas : Measurable g := measurable_indicator_of_continuousOn_isClosed
    hKenv_comp.isClosed hg_cont
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Set.indicator_nonneg (fun y hy ↦ Real.rpow_nonneg
    (Finset.le_inf' hΓne _ fun a ha ↦
      bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hKenv_U hy) (hΓU ha)) _) ξ
  have hg_le : ∀ ξ, g ξ ≤ C := fun ξ ↦ by
    by_cases hξ : ξ ∈ K_env
    · simp only [g, Set.indicator_of_mem hξ]; exact hbd_inf ξ hξ
    · simp only [g, Set.indicator_of_notMem hξ]; exact hC
  have hint_gh : Integrable (fun ξ ↦ g ξ * h ξ) volume :=
    (hh_int.const_mul C).mono' (hg_meas.mul hh_meas).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn ξ) (hh_nn ξ))]
        exact mul_le_mul_of_nonneg_right (hg_le ξ) (hh_nn ξ))
  have hint_ghm : Integrable (fun ξ ↦ g ξ * h_m ξ) volume :=
    ((integrable_cubeAverage h x0 L m).const_mul C).mono'
      (hg_meas.mul (measurable_cubeAverage h x0 L m)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn ξ)
          (cubeAverage_nonneg hh_nn x0 L m ξ))]
        exact mul_le_mul_of_nonneg_right (hg_le ξ) (cubeAverage_nonneg hh_nn x0 L m ξ))
  rw [h1, h2, ← integral_sub hint_gh hint_ghm]
  have hsupp_box : ∀ ξ ∉ boxClosed x0 L, g ξ * h ξ - g ξ * h_m ξ = 0 := fun ξ hξ ↦ by
    have hnot : ξ ∉ K_env := fun hmem ↦ hξ hmem.1
    simp [g, hnot]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_box]
  calc |∫ ξ in boxClosed x0 L, (g ξ * h ξ - g ξ * h_m ξ)|
    _ ≤ ∫ ξ in boxClosed x0 L, ‖g ξ * h ξ - g ξ * h_m ξ‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ ξ in boxClosed x0 L, C * |h_m ξ - h ξ| := by
      refine setIntegral_mono_on (hint_gh.sub hint_ghm).norm.integrableOn
        (((integrable_cubeAverage h x0 L m).sub hh_int).abs.const_mul C).integrableOn
        (measurableSet_boxClosed x0 L) fun ξ _ ↦ ?_
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hg_nn ξ), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hg_le ξ) (abs_nonneg _)
    _ = C * ∫ ξ in boxClosed x0 L, |h_m ξ - h ξ| := integral_const_mul C _

private lemma tendsto_nat_div_floor_rpow_root {d : ℕ} (hd : 1 ≤ d) {ε r : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        ((Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) : ℕ) : ℝ) ^ (-r))
      atTop (𝓝 (ε ^ (-(r / (d : ℝ))))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let k : ℕ → ℕ := fun n ↦ Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
  have hk_atTop : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨m, hm⟩ := exists_nat_gt (max b 0)
    have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨N, hN⟩ := exists_nat_ge ((m : ℝ) ^ d / ε)
    refine ⟨N, fun n hn ↦ (le_max_left b 0).trans (hm.le.trans ?_)⟩
    exact_mod_cast Nat.le_floor (by
      have h1 : (m : ℝ) ^ d ≤ ε * (n : ℝ) :=
        ((div_le_iff₀ hε).mp (hN.trans (Nat.cast_le.mpr hn))).trans_eq (mul_comm _ _)
      calc (m : ℝ) = ((m : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_mul hm_pos, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ = ((m : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hm_pos d) h1 (by positivity))
  have hratio : Tendsto (fun n : ℕ ↦ (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / (k n : ℝ))
      atTop (𝓝 1) := by
    have hhi : Tendsto (fun n : ℕ ↦ 1 + 1 / (k n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hk_atTop)
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hk_atTop.eventually_gt_atTop 0] with n hkn
      exact (one_le_div hkn).mpr (Nat.floor_le (by positivity))
    · filter_upwards [hk_atTop.eventually_gt_atTop 0] with n hkn
      exact (div_le_div_of_nonneg_right (Nat.lt_floor_add_one _).le hkn.le).trans_eq
        (by rw [add_div, div_self hkn.ne'])
  have hpow := (hratio.rpow_const (Or.inl one_ne_zero) (p := r)).const_mul (ε ^ (-(r / (d : ℝ))))
  rw [Real.one_rpow, mul_one] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hk_atTop.eventually_gt_atTop 0] with n hn hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  change ε ^ (-(r / (d : ℝ))) * (((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / (k n : ℝ)) ^ r) =
    (n : ℝ) ^ (r / (d : ℝ)) * (k n : ℝ) ^ (-r)
  rw [Real.div_rpow (by positivity) hkn.le, Real.mul_rpow hε.le hn_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hε.le, ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div,
    div_eq_mul_inv (_ * _) ((k n : ℝ) ^ r), ← Real.rpow_neg hkn.le, ← mul_assoc,
    ← mul_assoc (ε ^ (-(r / (d : ℝ)))), ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero,
    one_mul]

/-- Uniform `O(n^{-r/d})` upper bound on normalized Bregman optimal quantization distortion for
any probability measure supported inside `boxClosed x0 L ∩ closure (epsInterior U ε₀)`. -/
theorem isBoundedUnder_normalized_bregmanOptQuantDistortion {d : ℕ} (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀)
    (hKenv_ne : (boxClosed x0 L ∩ closure (epsInterior U ε₀)).Nonempty)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : μ (boxClosed x0 L ∩ closure (epsInterior U ε₀))ᶜ = 0) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F μ U r n) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_U : K_env ⊆ U := fun x ⟨_, hxcl⟩ ↦
    (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt hε₀ hε₀ hxcl)).1
  have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  obtain ⟨k₀, C_pad, _, hC_nn, hpad⟩ :=
    exists_fine_padding_codebook hU hUconv hF hPos x0 hL hε₀ hKenv_ne hr
  have htend := tendsto_nat_div_floor_rpow_root hd (r := r) zero_lt_one
  rw [Real.one_rpow] at htend
  have hev_t := htend.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine ⟨C_pad * 2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (k₀ ^ d + 1), hev_t] with n hn hle2
  let k := Nat.floor ((1 * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
  have hk_ge : k₀ ≤ k := Nat.le_floor <| by
    have h1 : (k₀ : ℝ) ^ d ≤ 1 * (n : ℝ) := by rw [one_mul]; exact_mod_cast (by omega : k₀ ^ d ≤ n)
    calc (k₀ : ℝ) = ((k₀ : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg k₀), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      _ = ((k₀ : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (1 * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k₀) d) h1 (by positivity)
  have hk_card : k ^ d ≤ n := by
    have hfl : (k : ℝ) ^ d ≤ 1 * (n : ℝ) := by
      calc (k : ℝ) ^ d = (k : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
        _ ≤ ((1 * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) (Nat.floor_le (by positivity)) hd_pos.le
        _ = 1 * (n : ℝ) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [one_mul] at hfl; exact_mod_cast hfl
  obtain ⟨hΓ_ne, hΓ_c, hΓ_U, hΓ_bd⟩ := hpad hk_ge
  let Γ := (activeIdx K_env x0 L k).image (cellCenter x0 L k)
  have hopt_le : bregmanOptQuantDistortion F μ U r n ≤
      ENNReal.ofReal (C_pad * (k : ℝ) ^ (-r)) := by
    refine (bregmanOptQuantDistortion_le_of_subset F μ U r hΓ_U hΓ_ne
      (hΓ_c.trans hk_card)).trans ?_
    rw [bregmanQuantDistortion_eq_lintegral_rpow_div_two hstrict.convexOn hU hFd μ
      (measure_mono_null (Set.compl_subset_compl.mpr hKenv_U) hμ) hr hΓ_U hΓ_ne]
    calc (∫⁻ ξ, ENNReal.ofReal ((Γ.inf' hΓ_ne fun a ↦ bregmanDiv F ξ a) ^ (r / 2)) ∂μ)
      _ ≤ ∫⁻ _ξ, ENNReal.ofReal (C_pad * (k : ℝ) ^ (-r)) ∂μ := by
        refine lintegral_mono_ae ((ae_iff.mpr hμ).mono fun ξ hξ ↦ ?_)
        obtain ⟨a, ha, ha_le⟩ := hΓ_bd ξ hξ
        have hnn := Finset.le_inf' hΓ_ne _ fun b hb ↦
          bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd (hKenv_U hξ) (hΓ_U hb)
        exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hnn
          (Finset.inf'_le (fun b ↦ bregmanDiv F ξ b) ha) (by positivity)).trans ha_le)
      _ = ENNReal.ofReal (C_pad * (k : ℝ) ^ (-r)) := by rw [lintegral_const, measure_univ, mul_one]
  have hreal_le : realBregmanOptQuantDistortion F μ U r n ≤ C_pad * (k : ℝ) ^ (-r) := by
    rw [realBregmanOptQuantDistortion_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hopt_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg k) _)))
  calc (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F μ U r n
    _ ≤ (n : ℝ) ^ (r / (d : ℝ)) * (C_pad * (k : ℝ) ^ (-r)) :=
      mul_le_mul_of_nonneg_left hreal_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k : ℝ) ^ (-r)) := by ring
    _ ≤ C_pad * 2 := mul_le_mul_of_nonneg_left hle2 hC_nn

/-- **Step 5 (`eq:limsupPphir` & `eq:liminfPphir`)**: asymptotic comparison between `P` and
`proxyMeasure P x0 L m` in terms of `∫_{boxClosed x0 L} |h_m - h|`. -/
theorem step5_proxy_asymptotic_comparison {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hPac : P ≪ volume)
    (hPK : P Kᶜ = 0) (x0 : EuclideanSpace ℝ (Fin d)) {L ε₀ : ℝ} (hL : 0 < L)
    (hKeps : K ⊆ epsInterior U (2 * ε₀)) (hε₀ : 0 < ε₀) (hKbox : K ⊆ boxClosed x0 L) :
    ∃ C_pad : ℝ, 0 ≤ C_pad ∧ ∀ {m : ℕ}, 1 ≤ m →
      (∀ j ∈ activeIdx K x0 L m,
        boxClosed (cellCorner x0 L m j) (L / m) ⊆ boxClosed x0 L ∩ closure (epsInterior U ε₀)) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let l1_err := ∫ ξ in boxClosed x0 L,
          |cubeAverage (fun y ↦ (P.rnDeriv volume y).toReal) x0 L m ξ -
            (P.rnDeriv volume ξ).toReal|
        Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realBregmanOptQuantDistortion F P U r n) atTop ≤
          (1 - ε) ^ (-(r / (d : ℝ))) * Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) atTop +
          C_pad * ε ^ (-(r / (d : ℝ))) * l1_err ∧
        (1 - ε) ^ (r / (d : ℝ)) * (Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realBregmanOptQuantDistortion F (proxyMeasure P x0 L m) U r n) atTop -
          C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) ≤
          Filter.liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
            realBregmanOptQuantDistortion F P U r n) atTop := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let K_env := boxClosed x0 L ∩ closure (epsInterior U ε₀)
  have hKenv_comp : IsCompact K_env := (isCompact_boxClosed x0 L).inter_right isClosed_closure
  have hKenv_U : K_env ⊆ U := fun x ⟨_, hxcl⟩ ↦
    (mem_epsInterior_iff.mp (closure_epsInterior_subset_of_lt hε₀ hε₀ hxcl)).1
  have hK_Kenv : K ⊆ K_env := fun ξ hξ ↦
    ⟨hKbox hξ, subset_closure (epsInterior_anti (by linarith) (hKeps hξ))⟩
  have hPKenv : P K_envᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK_Kenv) hPK
  have hKenv_ne : K_env.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPKenv
  obtain ⟨k₀, C_pad, hk₀, hC_nn, hpad⟩ :=
    exists_fine_padding_codebook hU hUconv hF hPos x0 hL hε₀ hKenv_ne hr
  refine ⟨C_pad, hC_nn, fun {m} hm hsub {ε} hε0 hε1 ↦ ?_⟩
  intro l1_err
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hPbox : P (boxClosed x0 L)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKbox) hPK
  let P_m := proxyMeasure P x0 L m
  have : IsProbabilityMeasure P_m := isProbabilityMeasure_proxyMeasure hPac hL hPbox hm
  have hPm_Kenv : P_m K_envᶜ = 0 := proxyMeasure_compl_eq_zero hPK x0 hL hm hsub
  let k_fn : ℕ → ℕ := fun n ↦ Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
  let n1_fn : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * (1 - ε))
  obtain ⟨N_pad, hN_pad⟩ := exists_nat_ge (((k₀ : ℝ) ^ d) / ε)
  obtain ⟨N_1ε, hN_1ε⟩ := exists_nat_ge ((1 : ℝ) / (1 - ε))
  let N₀ := max (max N_pad N_1ε) 1
  have h_step_n : ∀ n ≥ N₀,
      1 ≤ n1_fn n ∧ k₀ ≤ k_fn n ∧ n1_fn n + (k_fn n) ^ d ≤ n ∧
      realBregmanOptQuantDistortion F P U r n ≤
        realBregmanOptQuantDistortion F P_m U r (n1_fn n) +
          C_pad * (k_fn n : ℝ) ^ (-r) * l1_err ∧
      realBregmanOptQuantDistortion F P_m U r n ≤
        realBregmanOptQuantDistortion F P U r (n1_fn n) +
          C_pad * (k_fn n : ℝ) ^ (-r) * l1_err := by
    intro n hn
    have hn1_pos : 1 ≤ n1_fn n := Nat.le_floor <| by
      have hle1 : (1 : ℝ) ≤ (n : ℝ) * (1 - ε) := (div_le_iff₀ h1ε).mp <|
        hN_1ε.trans (Nat.cast_le.mpr (((le_max_right N_pad N_1ε).trans (le_max_left _ 1)).trans hn))
      exact_mod_cast hle1
    have hk_ge : k₀ ≤ k_fn n := Nat.le_floor <| by
      have hle : (k₀ : ℝ) ^ d ≤ ε * (n : ℝ) := ((div_le_iff₀ hε0).mp <| hN_pad.trans
        (Nat.cast_le.mpr (((le_max_left N_pad N_1ε).trans (le_max_left _ 1)).trans hn))).trans_eq
          (mul_comm _ _)
      calc (k₀ : ℝ) = ((k₀ : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg k₀), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ = ((k₀ : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg k₀) d) hle (by positivity)
    have hsum_le : n1_fn n + (k_fn n) ^ d ≤ n := by
      have hfl1 : (n1_fn n : ℝ) ≤ (n : ℝ) * (1 - ε) := Nat.floor_le (by positivity)
      have hfl2 : (k_fn n : ℝ) ^ d ≤ ε * (n : ℝ) := by
        calc (k_fn n : ℝ) ^ d = (k_fn n : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
          _ ≤ ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hd_pos.le
          _ = ε * (n : ℝ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      exact_mod_cast (by linarith : (n1_fn n : ℝ) + (k_fn n : ℝ) ^ d ≤ (n : ℝ))
    obtain ⟨hΓp_ne, hΓp_card, hΓp_U, hΓp_bd⟩ := hpad hk_ge
    let Γ_pad := (activeIdx K_env x0 L (k_fn n)).image (cellCenter x0 L (k_fn n))
    have hC_k_nn : 0 ≤ C_pad * (k_fn n : ℝ) ^ (-r) :=
      mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hswap : ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₁]
        [IsProbabilityMeasure μ₂], μ₁ K_envᶜ = 0 → μ₂ K_envᶜ = 0 →
        (∀ Γ : Finset (EuclideanSpace ℝ (Fin d)), Γ.Nonempty → (Γ : Set _) ⊆ U → Γ_pad ⊆ Γ →
          realBregmanQuantDistortion F μ₁ r Γ ≤
            realBregmanQuantDistortion F μ₂ r Γ + C_pad * (k_fn n : ℝ) ^ (-r) * l1_err) →
        realBregmanOptQuantDistortion F μ₁ U r n ≤
          realBregmanOptQuantDistortion F μ₂ U r (n1_fn n) +
            C_pad * (k_fn n : ℝ) ^ (-r) * l1_err := by
      intro μ₁ μ₂ _ _ hμ₁ hμ₂ hcmp
      have htop₂ := bregmanOptQuantDistortion_proxy_lt_top hU hF hKenv_comp hKenv_U hKenv_ne
        hμ₂ hr.le hn1_pos
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlt : bregmanOptQuantDistortion F μ₂ U r (n1_fn n) <
          bregmanOptQuantDistortion F μ₂ U r (n1_fn n) + ENNReal.ofReal δ :=
        ENNReal.lt_add_right htop₂.ne (ENNReal.ofReal_pos.mpr hδ).ne'
      rw [bregmanOptQuantDistortion_def, optQuantizationDistortion_def] at hlt
      have hex : ∃ Γ₁ : Finset (EuclideanSpace ℝ (Fin d)), (Γ₁ : Set _) ⊆ U ∧ Γ₁.Nonempty ∧
          Γ₁.card ≤ n1_fn n ∧
          bregmanQuantDistortion F μ₂ r Γ₁ <
            bregmanOptQuantDistortion F μ₂ U r (n1_fn n) + ENNReal.ofReal δ := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge (le_iInf fun Γ₁ ↦ le_iInf fun hU₁ ↦ le_iInf fun hne₁ ↦
          le_iInf fun hc₁ ↦ hnone Γ₁ hU₁ hne₁ hc₁) hlt
      obtain ⟨Γ₁, hΓ₁_U, hΓ₁_ne, hΓ₁_card, hΓ₁_lt⟩ := hex
      let Γ := Γ₁ ∪ Γ_pad
      have hΓ_ne : Γ.Nonempty := hΓ₁_ne.mono Finset.subset_union_left
      have hΓ_U : (Γ : Set _) ⊆ U := by
        rw [Finset.coe_union]; exact Set.union_subset hΓ₁_U hΓp_U
      have hΓ_card : Γ.card ≤ n :=
        ((Finset.card_union_le Γ₁ Γ_pad).trans (Nat.add_le_add hΓ₁_card hΓp_card)).trans hsum_le
      have htop_Γ₁ : bregmanQuantDistortion F μ₂ r Γ₁ ≠ ⊤ :=
        (lt_trans hΓ₁_lt (ENNReal.add_lt_top.mpr ⟨htop₂, ENNReal.ofReal_lt_top⟩)).ne
      have htop_Γ_μ₁ : bregmanQuantDistortion F μ₁ r Γ ≠ ⊤ := by
        obtain ⟨a₀, ha₀⟩ := hKenv_ne
        have hstrict := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
        have hcont : ContinuousOn (fun ξ ↦ (Γ.inf' hΓ_ne fun a ↦ bregmanDiv F ξ a) ^ (r / 2))
            K_env :=
          (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn
            (continuousOn_finset_inf'_div hΓ_ne fun a _ ↦ by
              simp_rw [bregmanDiv_def]
              exact ((hF.continuousOn.mono hKenv_U).sub continuousOn_const).sub
                ((innerSL ℝ (gradient F a)).continuous.comp
                  (continuous_id.sub continuous_const)).continuousOn)
        obtain ⟨ξ₁, _, hξ₁_max⟩ := hKenv_comp.exists_isMaxOn ⟨a₀, ha₀⟩ hcont
        rw [bregmanQuantDistortion_eq_lintegral_rpow_div_two hstrict.convexOn hU
          (hF.differentiableOn two_ne_zero) μ₁
          (measure_mono_null (Set.compl_subset_compl.mpr hKenv_U) hμ₁) hr hΓ_U hΓ_ne]
        have hconst_lt : ∫⁻ _ξ, ENNReal.ofReal ((Γ.inf' hΓ_ne fun a ↦ bregmanDiv F ξ₁ a) ^
            (r / 2)) ∂μ₁ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ _)
        exact ((lintegral_mono_ae ((ae_iff.mpr hμ₁).mono fun ξ hξ ↦
          ENNReal.ofReal_le_ofReal (hξ₁_max hξ))).trans_lt hconst_lt).ne
      have h1 : realBregmanOptQuantDistortion F μ₁ U r n ≤
          realBregmanQuantDistortion F μ₁ r Γ := by
        rw [realBregmanOptQuantDistortion_def, realBregmanQuantDistortion_def]
        exact ENNReal.toReal_mono htop_Γ_μ₁
          (bregmanOptQuantDistortion_le_of_subset F μ₁ U r hΓ_U hΓ_ne hΓ_card)
      have h2 := hcmp Γ hΓ_ne hΓ_U Finset.subset_union_right
      have h3 : realBregmanQuantDistortion F μ₂ r Γ ≤ realBregmanQuantDistortion F μ₂ r Γ₁ := by
        rw [realBregmanQuantDistortion_def, realBregmanQuantDistortion_def]
        exact ENNReal.toReal_mono htop_Γ₁ (by
          rw [bregmanQuantDistortion_def, bregmanQuantDistortion_def]
          exact quantizationDistortion_mono_finset (bregmanSqrtDist F) μ₂ hr.le hΓ₁_ne
            Finset.subset_union_left)
      have h4 : realBregmanQuantDistortion F μ₂ r Γ₁ ≤
          realBregmanOptQuantDistortion F μ₂ U r (n1_fn n) + δ := by
        rw [realBregmanQuantDistortion_def, realBregmanOptQuantDistortion_def]
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop₂.ne, ENNReal.ofReal_ne_top⟩)
          hΓ₁_lt.le).trans_eq (by rw [ENNReal.toReal_add htop₂.ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hδ.le])
      linarith
    have hbd_all : ∀ Γ : Finset (EuclideanSpace ℝ (Fin d)), Γ.Nonempty → (Γ : Set _) ⊆ U →
        Γ_pad ⊆ Γ → ∀ ξ ∈ K_env, ∃ a ∈ Γ,
          bregmanDiv F ξ a ^ (r / 2) ≤ C_pad * (k_fn n : ℝ) ^ (-r) :=
      fun Γ _ _ hsub_pad ξ hξ ↦ by
        obtain ⟨a, ha, ha_le⟩ := hΓp_bd ξ hξ
        exact ⟨a, hsub_pad ha, ha_le⟩
    refine ⟨hn1_pos, hk_ge, hsum_le,
      hswap P P_m hPKenv hPm_Kenv fun Γ hne hU_Γ hsub_p ↦ by
        have habs := abs_realBregmanQuantDistortion_sub_proxy_le hU hUconv hF hPos P hPac hPK
          x0 hL hKeps hε₀ hKbox hm hsub hr hC_k_nn hne hU_Γ (hbd_all Γ hne hU_Γ hsub_p)
        linarith [(abs_le.mp habs).2],
      hswap P_m P hPm_Kenv hPKenv fun Γ hne hU_Γ hsub_p ↦ by
        have habs := abs_realBregmanQuantDistortion_sub_proxy_le hU hUconv hF hPos P hPac hPK
          x0 hL hKeps hε₀ hKbox hm hsub hr hC_k_nn hne hU_Γ (hbd_all Γ hne hU_Γ hsub_p)
        linarith [(abs_le.mp habs).1]⟩
  let u_P : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r n
  let u_Pm : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P_m U r n
  have hbdd_P := isBoundedUnder_normalized_bregmanOptQuantDistortion hd hr hU hUconv hF hPos
    x0 hL hε₀ hKenv_ne P hPKenv
  have hbdd_Pm := isBoundedUnder_normalized_bregmanOptQuantDistortion hd hr hU hUconv hF hPos
    x0 hL hε₀ hKenv_ne P_m hPm_Kenv
  have hlow_P : Filter.IsBoundedUnder (· ≥ ·) atTop u_P := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realBregmanOptQuantDistortion_nonneg _ _ _ _ _))⟩
  have hlow_Pm : Filter.IsBoundedUnder (· ≥ ·) atTop u_Pm := ⟨0, Filter.eventually_map.mpr
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realBregmanOptQuantDistortion_nonneg _ _ _ _ _))⟩
  have hn1_atTop : Tendsto n1_fn atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨M, hM⟩ := exists_nat_ge ((b : ℝ) / (1 - ε))
    refine ⟨M, fun n hn ↦ Nat.le_floor <| (div_le_iff₀ h1ε).mp <| hM.trans (Nat.cast_le.mpr hn)⟩
  constructor
  · let L_Pm := Filter.limsup u_Pm atTop
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let η := δ / (2 * (1 - ε) ^ (-(r / (d : ℝ))))
    have hη : 0 < η := by positivity
    have hev_Pm : ∀ᶠ k in atTop, u_Pm k < L_Pm + η :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_Pm
    have htend_up : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * (L_Pm + η) +
          C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err) atTop
        (𝓝 ((1 - ε) ^ (-(r / (d : ℝ))) * (L_Pm + η) +
          C_pad * ε ^ (-(r / (d : ℝ))) * l1_err)) :=
      ((tendsto_nat_div_floor_rpow h1ε).mul_const (L_Pm + η)).add
        (((tendsto_nat_div_floor_rpow_root hd hε0).const_mul C_pad).mul_const l1_err)
    have hlim_lt : (1 - ε) ^ (-(r / (d : ℝ))) * (L_Pm + η) +
        C_pad * ε ^ (-(r / (d : ℝ))) * l1_err <
        (1 - ε) ^ (-(r / (d : ℝ))) * L_Pm + C_pad * ε ^ (-(r / (d : ℝ))) * l1_err + δ := by
      have hmul : (1 - ε) ^ (-(r / (d : ℝ))) * η = δ / 2 := by
        dsimp only [η]; field_simp [(Real.rpow_pos_of_pos h1ε _).ne']
      linarith
    have hev_bound := htend_up.eventually (Iio_mem_nhds hlim_lt)
    refine Filter.limsup_le_of_le hlow_P.isCoboundedUnder_le ?_
    filter_upwards [eventually_ge_atTop N₀, hn1_atTop.eventually hev_Pm, hev_bound] with
      n hn hu_lt hup_lt
    obtain ⟨hn1_pos, _, _, hstep_P, _⟩ := h_step_n n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast ((le_max_right _ 1).trans hn)
    have hn1_cast : (0 : ℝ) < n1_fn n := by exact_mod_cast hn1_pos
    have hmul_step := mul_le_mul_of_nonneg_left hstep_P (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have hsplit : (n : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P_m U r (n1_fn n) =
        ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * u_Pm (n1_fn n) := by
      dsimp only [u_Pm]; rw [Real.div_rpow hn_pos.le hn1_cast.le]
      field_simp [(Real.rpow_pos_of_pos hn1_cast (r / (d : ℝ))).ne']
    have hle1 : u_P n ≤ ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * (L_Pm + η) +
        C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err := by
      calc u_P n
        _ ≤ (n : ℝ) ^ (r / (d : ℝ)) * (realBregmanOptQuantDistortion F P_m U r (n1_fn n) +
            C_pad * (k_fn n : ℝ) ^ (-r) * l1_err) := hmul_step
        _ = ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * u_Pm (n1_fn n) +
            C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err := by
          rw [mul_add, hsplit]; ring
        _ ≤ ((n : ℝ) / (n1_fn n : ℝ)) ^ (r / (d : ℝ)) * (L_Pm + η) +
            C_pad * ((n : ℝ) ^ (r / (d : ℝ)) * (k_fn n : ℝ) ^ (-r)) * l1_err :=
          add_le_add_left (mul_le_mul_of_nonneg_left hu_lt.le
            (Real.rpow_nonneg (div_nonneg hn_pos.le hn1_cast.le) _)) _
    exact hle1.trans hup_lt.le
  · let I_Pm := Filter.liminf u_Pm atTop
    let n_inv : ℕ → ℕ := fun N ↦ Nat.ceil ((N : ℝ) / (1 - ε))
    have hn_inv_eq : ∀ N : ℕ, n1_fn (n_inv N) = N := fun N ↦ by
      refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
      · exact (div_le_iff₀ h1ε).mp (Nat.le_ceil _)
      · by_cases hN0 : N = 0
        · subst hN0; simp [n_inv]
        · have hlt := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg N) h1ε.le)
          have hmul := mul_lt_mul_of_pos_right hlt h1ε
          rw [add_mul, div_mul_cancel₀ _ h1ε.ne', one_mul] at hmul
          linarith
    have hn_inv_atTop : Tendsto n_inv atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b
      refine ⟨b, fun N hN ↦ ?_⟩
      have h1ε_le1 : 1 - ε ≤ 1 := by linarith
      have h1 : (b : ℝ) ≤ (N : ℝ) / (1 - ε) :=
        (Nat.cast_le.mpr hN).trans (le_div_self (Nat.cast_nonneg N) h1ε h1ε_le1)
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    have hratio_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) / (n_inv N : ℝ)) ^ (r / (d : ℝ)))
        atTop (𝓝 ((1 - ε) ^ (r / (d : ℝ)))) := by
      have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) / (n_inv N : ℝ)) atTop (𝓝 (1 - ε)) := by
        have hlo : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) / (1 - ε) + 1)))
            atTop (𝓝 (1 - ε)) := by
          have hev : ∀ᶠ N : ℕ in atTop,
              (N : ℝ) / ((N : ℝ) / (1 - ε) + 1) = (1 - ε) / (1 + (1 - ε) / (N : ℝ)) := by
            filter_upwards [eventually_ge_atTop 1] with N hN
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [h1ε.ne', hN0]
          rw [tendsto_congr' hev]
          have hden : Tendsto (fun N : ℕ ↦ 1 + (1 - ε) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hden
          have hdiv_t : Tendsto (fun N : ℕ ↦ (1 - ε) / (1 + (1 - ε) / (N : ℝ)))
              atTop (𝓝 ((1 - ε) / 1)) := Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
          rwa [div_one] at hdiv_t
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hceil_pos : (0 : ℝ) < n_inv N :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hN) h1ε) (Nat.le_ceil _)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) hceil_pos
            (Nat.ceil_lt_add_one (by positivity)).le
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hceil_pos : (0 : ℝ) < n_inv N :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hN) h1ε) (Nat.le_ceil _)
          exact (div_le_iff₀ hceil_pos).mpr
            (((div_le_iff₀ h1ε).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _))
      exact hbase.rpow_const (Or.inl h1ε.ne')
    change (1 - ε) ^ (r / (d : ℝ)) * (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) ≤
      Filter.liminf u_P atTop
    suffices ∀ δ > 0, (1 - ε) ^ (r / (d : ℝ)) *
        (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) - δ ≤ Filter.liminf u_P atTop by
      by_contra hlt; push Not at hlt
      let δ := ((1 - ε) ^ (r / (d : ℝ)) *
        (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) - Filter.liminf u_P atTop) / 2
      have hδ_le := this δ (by dsimp only [δ]; linarith)
      dsimp only [δ] at hδ_le
      linarith
    intro δ hδ
    let η := δ / (2 * (1 - ε) ^ (r / (d : ℝ)))
    have hη : 0 < η := by positivity
    have hev_Pm : ∀ᶠ n in atTop, I_Pm - η < u_Pm n :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hlow_Pm
    have htend_lo : Tendsto (fun N : ℕ ↦ ((N : ℝ) / (n_inv N : ℝ)) ^ (r / (d : ℝ)) *
        (I_Pm - η - C_pad * ((n_inv N : ℝ) ^ (r / (d : ℝ)) *
          (k_fn (n_inv N) : ℝ) ^ (-r)) * l1_err)) atTop
        (𝓝 ((1 - ε) ^ (r / (d : ℝ)) *
          (I_Pm - η - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err))) :=
      hratio_inv.mul (tendsto_const_nhds.sub
        (((tendsto_nat_div_floor_rpow_root hd hε0).comp hn_inv_atTop).const_mul C_pad
          |>.mul_const l1_err))
    have hlim_gt : (1 - ε) ^ (r / (d : ℝ)) *
        (I_Pm - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) - δ <
        (1 - ε) ^ (r / (d : ℝ)) * (I_Pm - η - C_pad * ε ^ (-(r / (d : ℝ))) * l1_err) := by
      have hmul : (1 - ε) ^ (r / (d : ℝ)) * η = δ / 2 := by
        dsimp only [η]; field_simp [(Real.rpow_pos_of_pos h1ε _).ne']
      linarith
    have hev_lo := htend_lo.eventually (Ioi_mem_nhds hlim_gt)
    refine Filter.le_liminf_of_le hbdd_P.isCoboundedUnder_ge ?_
    filter_upwards [eventually_ge_atTop 1, hn_inv_atTop.eventually (eventually_ge_atTop N₀),
      hn_inv_atTop.eventually hev_Pm, hev_lo] with N hN1 hn_ge hu_gt hlo_gt
    obtain ⟨_, _, _, _, hstep_Pm⟩ := h_step_n (n_inv N) hn_ge
    rw [hn_inv_eq N] at hstep_Pm
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hn_pos : (0 : ℝ) < n_inv N := by exact_mod_cast ((le_max_right _ 1).trans hn_ge)
    have hmul_step := mul_le_mul_of_nonneg_left hstep_Pm
      (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
    have h1 : u_Pm (n_inv N) - C_pad * ((n_inv N : ℝ) ^ (r / (d : ℝ)) *
        (k_fn (n_inv N) : ℝ) ^ (-r)) * l1_err ≤
        ((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N := by
      have hsplit : (n_inv N : ℝ) ^ (r / (d : ℝ)) * realBregmanOptQuantDistortion F P U r N =
          ((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N := by
        dsimp only [u_P]; rw [Real.div_rpow hn_pos.le hN_pos.le]
        field_simp [(Real.rpow_pos_of_pos hN_pos (r / (d : ℝ))).ne']
      linarith [show u_Pm (n_inv N) ≤ ((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N +
        C_pad * ((n_inv N : ℝ) ^ (r / (d : ℝ)) * (k_fn (n_inv N) : ℝ) ^ (-r)) * l1_err by
          calc u_Pm (n_inv N)
            _ ≤ (n_inv N : ℝ) ^ (r / (d : ℝ)) * (realBregmanOptQuantDistortion F P U r N +
                C_pad * (k_fn (n_inv N) : ℝ) ^ (-r) * l1_err) := hmul_step
            _ = _ := by rw [mul_add, hsplit]; ring]
    have h2 := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right hu_gt.le _).trans h1)
      (Real.rpow_nonneg (div_nonneg hN_pos.le hn_pos.le) (r / (d : ℝ)))
    have hcancel : ((N : ℝ) / (n_inv N : ℝ)) ^ (r / (d : ℝ)) *
        (((n_inv N : ℝ) / (N : ℝ)) ^ (r / (d : ℝ)) * u_P N) = u_P N := by
      rw [← mul_assoc, ← Real.mul_rpow (div_nonneg hN_pos.le hn_pos.le)
        (div_nonneg hn_pos.le hN_pos.le), div_mul_div_cancel₀ hn_pos.ne',
        div_self hN_pos.ne', Real.one_rpow, one_mul]
    rw [hcancel] at h2
    exact hlo_gt.le.trans h2

end Step5ProxyVsTrue

end Papers.arxiv_2604_02354

end
