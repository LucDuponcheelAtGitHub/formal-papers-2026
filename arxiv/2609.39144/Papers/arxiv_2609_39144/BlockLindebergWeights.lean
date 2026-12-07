module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.BlockLindebergSetup
public import Papers.arxiv_2609_39144.BlockLinearization
public import Papers.arxiv_2609_39144.GaussianSmoothingBounds
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Lindeberg Hessian Weights, Integrability, and Gaussian Coordinate Identities

Helper definitions and Gaussian-coordinate moment identities for Section 4 Step 3 and
Appendices D.4--D.5 (`main.tex` L948--1056) of Junghoon Seo, *Sharp Stationary Gaussian
Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- `lindebergHessWeight`, `isSymm_lindebergHessWeight`, `measurable_lindebergHessWeight`,
  `opNorm_lindebergHessWeight_le`, and `opNorm_lindebergHessWeight_sub_le`.
- Moment/integrability helpers for `lindebergGaussLaw`, `lindebergHybrid`, `weightedMartSum`,
  and `weightedGaussSum`.
- Coordinate-splitting Gaussian identities `integral_fderiv_gaussianSmoothTarget_gauss_eq_zero`
  and `integral_sndFDeriv_gaussianSmoothTarget_gauss_eq`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

section WeightsAndGaussianMoments

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma measurable_toEuclideanLin_local (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private lemma norm_toEuclideanLin_le_local (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x

private lemma measurable_clm_apply {α E G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    {F : α → (E →L[ℝ] G)} {g : α → E} (hF : Measurable F) (hg : Measurable g) :
    Measurable fun a ↦ F a (g a) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hF.prodMk hg)

private lemma inner_toEuclideanLin_hessianMatrix_eq_local
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (hessianMatrix g x).toEuclideanLin u⟫_ℝ = fderiv ℝ (fderiv ℝ g) x u v := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu : u = ∑ j : Fin d, u j • b j := by
    ext i
    simp [b, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ i : Fin d, v i • b i := by
    ext k
    simp [b, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, b, EuclideanSpace.basisFun_apply]
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_apply]
  ring

/-- Matrix quadratic-form weight `K_r := B_rᵀ ∇²ψ(u) B_r`. -/
def lindebergHessWeight (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (n r : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (blockWeight f α n r)ᵀ * hessianMatrix (gaussianSmoothTarget S h) u * blockWeight f α n r

theorem lindebergHessWeight_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (n r : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    lindebergHessWeight f α S h n r u =
      (blockWeight f α n r)ᵀ * hessianMatrix (gaussianSmoothTarget S h) u *
        blockWeight f α n r := by rfl

theorem isSymm_lindebergHessWeight (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (lindebergHessWeight f α S h n r u).IsSymm := by
  have hH := isSymm_hessianMatrix (contDiff_gaussianSmoothTarget hS hh) u
  rw [lindebergHessWeight_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

private lemma continuous_hessianMatrix_gaussianSmoothTarget {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) :
    Continuous (hessianMatrix (gaussianSmoothTarget S h)) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h))) :=
    ((contDiff_gaussianSmoothTarget hS hh).fderiv_right (m := 1)
      (by norm_num)).continuous_fderiv (by norm_num)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [show ∀ u, hessianMatrix (gaussianSmoothTarget S h) u i j =
      fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) u
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) from
    fun u ↦ hessianMatrix_apply _ u i j]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single j 1)).continuous.comp h2))

theorem measurable_lindebergHessWeight (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    Measurable (lindebergHessWeight f α S h n r) := by
  have hcont : Continuous (lindebergHessWeight f α S h n r) := by
    simp_rw [show lindebergHessWeight f α S h n r = fun u ↦
        (blockWeight f α n r)ᵀ * hessianMatrix (gaussianSmoothTarget S h) u *
          blockWeight f α n r from funext (lindebergHessWeight_def f α S h n r)]
    exact (continuous_const.mul (continuous_hessianMatrix_gaussianSmoothTarget hS hh)).mul
      continuous_const
  exact hcont.measurable

private lemma opNorm_mul3_le {A B C : Matrix (Fin d) (Fin d) ℝ} :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ C).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A B) (norm_nonneg C))

private lemma opNorm_transpose_eq (A : Matrix (Fin d) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

theorem opNorm_lindebergHessWeight_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖lindebergHessWeight f α S h n r u‖ ≤ gaussianSmoothBoundTwo c * α := by
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have hB : ‖blockWeight f α n r‖ ≤ Real.sqrt α := norm_blockWeight_le hf hα0 hαL n r
  have hBt : ‖(blockWeight f α n r)ᵀ‖ ≤ Real.sqrt α := (opNorm_transpose_eq _).trans_le hB
  have hH := opNorm_hessianMatrix_gaussianSmoothTarget_le hc hS hlo hh u
  rw [lindebergHessWeight_def]
  calc ‖(blockWeight f α n r)ᵀ * hessianMatrix (gaussianSmoothTarget S h) u *
          blockWeight f α n r‖
      ≤ ‖(blockWeight f α n r)ᵀ‖ * ‖hessianMatrix (gaussianSmoothTarget S h) u‖ *
          ‖blockWeight f α n r‖ := opNorm_mul3_le
    _ ≤ Real.sqrt α * gaussianSmoothBoundTwo c * Real.sqrt α :=
        mul_le_mul (mul_le_mul hBt hH (norm_nonneg _) (Real.sqrt_nonneg α)) hB
          (norm_nonneg _) (by positivity)
    _ = gaussianSmoothBoundTwo c * (Real.sqrt α * Real.sqrt α) := by ring
    _ = gaussianSmoothBoundTwo c * α := by rw [Real.mul_self_sqrt hα0]

theorem opNorm_lindebergHessWeight_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) {n r : ℕ} (hrn : r < n) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖lindebergHessWeight f α S h n (r + 1) v - lindebergHessWeight f α S h n r u‖ ≤
      2 * gaussianSmoothBoundTwo c * L * α ^ 2 +
        gaussianSmoothBoundThree c * α * ‖v - u‖ := by
  let B₀ := blockWeight f α n r
  let B₁ := blockWeight f α n (r + 1)
  let J₀ := hessianMatrix (gaussianSmoothTarget S h) u
  let J₁ := hessianMatrix (gaussianSmoothTarget S h) v
  have hL0 : 0 ≤ L := hf.hm.le.trans hf.hmL
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have ha3 : 0 ≤ gaussianSmoothBoundThree c := gaussianSmoothBoundThree_nonneg hc.le
  have hB₀ : ‖B₀‖ ≤ Real.sqrt α := norm_blockWeight_le hf hα0 hαL n r
  have hB₁ : ‖B₁‖ ≤ Real.sqrt α := norm_blockWeight_le hf hα0 hαL n (r + 1)
  have hB₀t : ‖B₀ᵀ‖ ≤ Real.sqrt α := (opNorm_transpose_eq B₀).trans_le hB₀
  have hBd : ‖B₁ - B₀‖ ≤ L * α ^ (3 / 2 : ℝ) := norm_blockWeight_sub_le hf hα0 hαL hrn
  have hBdt : ‖(B₁ - B₀)ᵀ‖ ≤ L * α ^ (3 / 2 : ℝ) := (opNorm_transpose_eq _).trans_le hBd
  have hJ₀ : ‖J₀‖ ≤ gaussianSmoothBoundTwo c :=
    opNorm_hessianMatrix_gaussianSmoothTarget_le hc hS hlo hh u
  have hJ₁ : ‖J₁‖ ≤ gaussianSmoothBoundTwo c :=
    opNorm_hessianMatrix_gaussianSmoothTarget_le hc hS hlo hh v
  have hJd : ‖J₁ - J₀‖ ≤ gaussianSmoothBoundThree c * ‖v - u‖ :=
    opNorm_hessianMatrix_gaussianSmoothTarget_sub_le hc hS hlo hh v u
  have hsplit : lindebergHessWeight f α S h n (r + 1) v - lindebergHessWeight f α S h n r u =
      (B₁ - B₀)ᵀ * J₁ * B₁ + B₀ᵀ * (J₁ - J₀) * B₁ + B₀ᵀ * J₀ * (B₁ - B₀) := by
    simp only [lindebergHessWeight_def, B₀, B₁, J₀, J₁, Matrix.transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub]
    abel
  have hpow2 : α ^ (3 / 2 : ℝ) * Real.sqrt α = α ^ 2 := by
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα_pos]; norm_num
  have ht1 : ‖(B₁ - B₀)ᵀ * J₁ * B₁‖ ≤ gaussianSmoothBoundTwo c * L * α ^ 2 := by
    calc ‖(B₁ - B₀)ᵀ * J₁ * B₁‖ ≤ ‖(B₁ - B₀)ᵀ‖ * ‖J₁‖ * ‖B₁‖ := opNorm_mul3_le
      _ ≤ (L * α ^ (3 / 2 : ℝ)) * gaussianSmoothBoundTwo c * Real.sqrt α :=
          mul_le_mul (mul_le_mul hBdt hJ₁ (norm_nonneg _) (by positivity)) hB₁
            (norm_nonneg _) (by positivity)
      _ = gaussianSmoothBoundTwo c * L * (α ^ (3 / 2 : ℝ) * Real.sqrt α) := by ring
      _ = gaussianSmoothBoundTwo c * L * α ^ 2 := by rw [hpow2]
  have ht3 : ‖B₀ᵀ * J₀ * (B₁ - B₀)‖ ≤ gaussianSmoothBoundTwo c * L * α ^ 2 := by
    calc ‖B₀ᵀ * J₀ * (B₁ - B₀)‖ ≤ ‖B₀ᵀ‖ * ‖J₀‖ * ‖B₁ - B₀‖ := opNorm_mul3_le
      _ ≤ Real.sqrt α * gaussianSmoothBoundTwo c * (L * α ^ (3 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul hB₀t hJ₀ (norm_nonneg _) (Real.sqrt_nonneg α)) hBd
            (norm_nonneg _) (by positivity)
      _ = gaussianSmoothBoundTwo c * L * (α ^ (3 / 2 : ℝ) * Real.sqrt α) := by ring
      _ = gaussianSmoothBoundTwo c * L * α ^ 2 := by rw [hpow2]
  have ht2 : ‖B₀ᵀ * (J₁ - J₀) * B₁‖ ≤ gaussianSmoothBoundThree c * α * ‖v - u‖ := by
    calc ‖B₀ᵀ * (J₁ - J₀) * B₁‖ ≤ ‖B₀ᵀ‖ * ‖J₁ - J₀‖ * ‖B₁‖ := opNorm_mul3_le
      _ ≤ Real.sqrt α * (gaussianSmoothBoundThree c * ‖v - u‖) * Real.sqrt α :=
          mul_le_mul (mul_le_mul hB₀t hJd (norm_nonneg _) (Real.sqrt_nonneg α)) hB₁
            (norm_nonneg _) (by positivity)
      _ = gaussianSmoothBoundThree c * (Real.sqrt α * Real.sqrt α) * ‖v - u‖ := by ring
      _ = gaussianSmoothBoundThree c * α * ‖v - u‖ := by rw [Real.mul_self_sqrt hα0]
  rw [hsplit]
  calc ‖(B₁ - B₀)ᵀ * J₁ * B₁ + B₀ᵀ * (J₁ - J₀) * B₁ + B₀ᵀ * J₀ * (B₁ - B₀)‖
      ≤ ‖(B₁ - B₀)ᵀ * J₁ * B₁ + B₀ᵀ * (J₁ - J₀) * B₁‖ + ‖B₀ᵀ * J₀ * (B₁ - B₀)‖ :=
        norm_add_le _ _
    _ ≤ (‖(B₁ - B₀)ᵀ * J₁ * B₁‖ + ‖B₀ᵀ * (J₁ - J₀) * B₁‖) + ‖B₀ᵀ * J₀ * (B₁ - B₀)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (gaussianSmoothBoundTwo c * L * α ^ 2 + gaussianSmoothBoundThree c * α * ‖v - u‖) +
          gaussianSmoothBoundTwo c * L * α ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
    _ = 2 * gaussianSmoothBoundTwo c * L * α ^ 2 + gaussianSmoothBoundThree c * α * ‖v - u‖ := by
        ring

/-- Quadratic form identity rewriting `D²ψ(u)(B_r x, B_r x)` via `lindebergHessWeight`. -/
theorem sndFDeriv_gaussianSmoothTarget_toEuclideanLin
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (n r : ℕ) (u x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) u
        ((blockWeight f α n r).toEuclideanLin x) ((blockWeight f α n r).toEuclideanLin x) =
      ⟪(lindebergHessWeight f α S h n r u).toEuclideanLin x, x⟫_ℝ := by
  let B := blockWeight f α n r
  let H := hessianMatrix (gaussianSmoothTarget S h) u
  have h1 : fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) u
      (B.toEuclideanLin x) (B.toEuclideanLin x) =
      ⟪B.toEuclideanLin x, H.toEuclideanLin (B.toEuclideanLin x)⟫_ℝ :=
    (inner_toEuclideanLin_hessianMatrix_eq_local (gaussianSmoothTarget S h) u _ _).symm
  have h2 : ⟪B.toEuclideanLin x, H.toEuclideanLin (B.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Bᵀ * H * B).toEuclideanLin x⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply B x, ← ContinuousLinearMap.adjoint_inner_right,
      Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [h1, h2, lindebergHessWeight_def, real_inner_comm]

/-- Trace identity `⟪K x, x⟫ = tr(Kᵀ (x ⊗ x))`. -/
theorem inner_toEuclideanLin_eq_trace_vecMulVec (K : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪K.toEuclideanLin x, x⟫_ℝ = (Kᵀ * Matrix.vecMulVec x x).trace := by
  have h1 : ⟪K.toEuclideanLin x, x⟫_ℝ = ⟪x, K.toEuclideanLin x⟫_ℝ := real_inner_comm _ _
  rw [h1, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def traceTransposeMulLeftCLM {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (Mᵀ * X).trace
      map_add' := fun M N ↦ by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c M ↦ by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl }

private lemma integrable_of_meas_bdd_b {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : α → E} (hg : Measurable g) {C : ℝ}
    (hb : ∀ a, ‖g a‖ ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall hb)

/-- Coordinate norms `‖N_r‖ ^ k` are integrable under `lindebergGaussLaw`. -/
theorem integrable_norm_pow_eval_lindebergGaussLaw
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (r k : ℕ) :
    Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦ ‖ν r‖ ^ k) (lindebergGaussLaw P π ξ) := by
  have hmap : (lindebergGaussLaw P π ξ).map (fun ν ↦ ν r) =
      ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ) := by
    rw [lindebergGaussLaw_def]; exact MeasureTheory.Measure.infinitePi_map_eval _ r
  have hint : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ k)
      ((lindebergGaussLaw P π ξ).map (fun ν ↦ ν r)) := by
    rw [hmap]; exact integrable_norm_pow_multivariateGaussian (sigmaM P π ξ) k
  exact (integrable_map_measure
    (((continuous_norm : Continuous fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖).pow k
      ).aestronglyMeasurable)
    (measurable_pi_apply r).aemeasurable).1 hint

/-- Moment transfer `∫ ‖ν r‖^k d(lindebergGaussLaw) = ∫ ‖g‖^k d𝒩(0, Σ_M)`. -/
theorem integral_norm_pow_eval_lindebergGaussLaw
    (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (r k : ℕ) :
    ∫ ν : ℕ → EuclideanSpace ℝ (Fin d), ‖ν r‖ ^ k ∂(lindebergGaussLaw P π ξ) =
      ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ k
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) := by
  have hmap : (lindebergGaussLaw P π ξ).map (fun ν ↦ ν r) =
      ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ) := by
    rw [lindebergGaussLaw_def]; exact MeasureTheory.Measure.infinitePi_map_eval _ r
  rw [← hmap, integral_map (measurable_pi_apply r).aemeasurable
    (((continuous_norm : Continuous fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖).pow k
      ).aestronglyMeasurable)]

/-- Integrability of `‖U_r‖` on `markovChainLaw × lindebergGaussLaw`. -/
theorem integrable_norm_lindebergHybrid {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (n r : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ‖lindebergHybrid f P ξ α n r q.1 q.2‖)
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let C_D : ℝ := (r : ℝ) * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ))
  have hsum_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      ∑ i ∈ Finset.Ioo r (n + 1), Real.sqrt α * ‖ν i‖) μN :=
    integrable_finsetSum _ fun i _ ↦ by
      simpa only [pow_one] using
        (integrable_norm_pow_eval_lindebergGaussLaw P π ξ i 1).const_mul (Real.sqrt α)
  have hdom : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      C_D + ∑ i ∈ Finset.Ioo r (n + 1), Real.sqrt α * ‖q.2 i‖) (μZ.prod μN) :=
    (integrable_const C_D).add (hsum_int.comp_snd μZ)
  refine hdom.mono' ((measurable_lindebergHybrid f hnoise α n r).norm.aestronglyMeasurable)
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), lindebergHybrid_def]
  have h1 : ‖∑ i ∈ Finset.Ico 1 r, (blockWeight f α n i).toEuclideanLin
      (martingaleDiff P ξ q.1 (i - 1))‖ ≤ C_D := by
    calc ‖∑ i ∈ Finset.Ico 1 r, (blockWeight f α n i).toEuclideanLin
              (martingaleDiff P ξ q.1 (i - 1))‖
        ≤ ∑ i ∈ Finset.Ico 1 r, ‖(blockWeight f α n i).toEuclideanLin
              (martingaleDiff P ξ q.1 (i - 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.Ico 1 r, Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) :=
          Finset.sum_le_sum fun i _ ↦ (norm_toEuclideanLin_le_local _ _).trans
            (mul_le_mul (norm_blockWeight_le hf hα0 hαL n i)
              (norm_martingaleDiff_le hnoise q.1 (i - 1)) (norm_nonneg _) (Real.sqrt_nonneg α))
      _ = ((Finset.Ico 1 r).card : ℝ) * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) := by
          simp [nsmul_eq_mul]
      _ ≤ C_D := by
          have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
          have hcard : ((Finset.Ico 1 r).card : ℝ) ≤ (r : ℝ) := by
            simp only [Nat.card_Ico]; exact_mod_cast Nat.sub_le r 1
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have h2 : ‖∑ i ∈ Finset.Ioo r (n + 1), (blockWeight f α n i).toEuclideanLin (q.2 i)‖ ≤
      ∑ i ∈ Finset.Ioo r (n + 1), Real.sqrt α * ‖q.2 i‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ (norm_toEuclideanLin_le_local _ _).trans
      (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n i) (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Integrability of `‖weightedMartSum‖` on `markovChainLaw × lindebergGaussLaw`. -/
theorem integrable_norm_weightedMartSum {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (n : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ‖weightedMartSum f P ξ α n q.1‖)
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  refine integrable_of_meas_bdd_b
    (C := (n : ℝ) * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)))
    ((measurable_weightedMartSum f hnoise α n).comp measurable_fst |>.norm) fun q ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), weightedMartSum_def]
  exact (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun r _ ↦ (norm_toEuclideanLin_le_local _ _).trans
      (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r) (norm_martingaleDiff_le hnoise q.1 (r - 1))
        (norm_nonneg _) (Real.sqrt_nonneg α))).trans_eq (by
      simp [Nat.card_Icc, nsmul_eq_mul])

/-- Integrability of `‖weightedGaussSum‖` on `markovChainLaw × lindebergGaussLaw`. -/
theorem integrable_norm_weightedGaussSum {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    [IsProbabilityMeasure π] (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 ≤ α)
    (hαL : α ≤ L⁻¹) (n : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ‖weightedGaussSum f α n q.2‖)
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  have hsum_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      ∑ r ∈ Finset.Icc 1 n, Real.sqrt α * ‖ν r‖) (lindebergGaussLaw P π ξ) :=
    integrable_finsetSum _ fun r _ ↦ by
      simpa only [pow_one] using
        (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 1).const_mul (Real.sqrt α)
  refine Integrable.mono' (hsum_int.comp_snd (TauCeti.Probability.markovChainLaw π P))
    ((measurable_weightedGaussSum f α n).comp measurable_snd |>.norm.aestronglyMeasurable)
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), weightedGaussSum_def]
  exact (norm_sum_le _ _).trans <|
    Finset.sum_le_sum fun r _ ↦ (norm_toEuclideanLin_le_local _ _).trans
      (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))

private def splitAtEquiv (E : Type*) (r : ℕ) : (ℕ → E) ≃ E × (ℕ → E) where
  toFun ν := (ν r, fun k ↦ if k < r then ν k else ν (k + 1))
  invFun p k := if k < r then p.2 k else if k = r then p.1 else p.2 (k - 1)
  left_inv ν := by
    ext k; dsimp only
    rcases lt_trichotomy k r with hlt | rfl | hgt
    · simp [hlt]
    · simp
    · have h1 : ¬ (k < r) := by omega
      have h2 : k ≠ r := by omega
      have h3 : ¬ (k - 1 < r) := by omega
      simp [h1, h2, h3, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  right_inv p := by
    ext
    · simp
    · rename_i k; dsimp only
      by_cases hk : k < r
      · simp [hk]
      · have hk1 : ¬ (k + 1 < r) := by omega
        have hk2 : k + 1 ≠ r := by omega
        simp [hk, hk1, hk2]

private def splitAtMeasurableEquiv (E : Type*) [MeasurableSpace E] (r : ℕ) :
    (ℕ → E) ≃ᵐ E × (ℕ → E) where
  toEquiv := splitAtEquiv E r
  measurable_toFun := (measurable_pi_apply r).prodMk (measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k < r
    · simpa [splitAtEquiv, hk] using measurable_pi_apply k
    · simpa [splitAtEquiv, hk] using measurable_pi_apply (k + 1))
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : E × (ℕ → E) ↦
      if k < r then p.2 k else if k = r then p.1 else p.2 (k - 1)
    by_cases hk1 : k < r
    · simp only [hk1, ↓reduceIte]
      exact (measurable_pi_apply k : Measurable fun f : ℕ → E ↦ f k).comp measurable_snd
    · simp only [hk1, ↓reduceIte]
      by_cases hk2 : k = r
      · simp only [hk2, ↓reduceIte]
        exact (measurable_fst : Measurable fun p : E × (ℕ → E) ↦ p.1)
      · simp only [hk2, ↓reduceIte]
        exact (measurable_pi_apply (k - 1) : Measurable fun f : ℕ → E ↦ f (k - 1)).comp
          measurable_snd

private lemma splitAtMeasurableEquiv_symm_apply {E : Type*} [MeasurableSpace E] (r : ℕ)
    (x : E) (η : ℕ → E) (k : ℕ) :
    (splitAtMeasurableEquiv E r).symm (x, η) k =
      if k < r then η k else if k = r then x else η (k - 1) := rfl

private lemma map_symm_splitAtMeasurableEquiv_eq {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (r : ℕ) :
    (μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ μ₀)).map (splitAtMeasurableEquiv E r).symm =
      Measure.infinitePi fun _ : ℕ ↦ μ₀ := by
  refine MeasureTheory.Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (splitAtMeasurableEquiv E r).symm.measurable
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
  let shiftDown : ℕ → ℕ := fun i ↦ if i < r then i else i - 1
  let s' : Finset ℕ := (s.erase r).image shiftDown
  let t' : ℕ → Set E := fun k ↦ t (if k < r then k else k + 1)
  let A : Set E := if r ∈ s then t r else Set.univ
  have hpre : (splitAtMeasurableEquiv E r).symm ⁻¹' (Set.pi (s : Set ℕ) t) =
      A ×ˢ Set.pi (s' : Set ℕ) t' := by
    ext ⟨x, η⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, s', t',
      Finset.mem_image, Finset.mem_erase, splitAtMeasurableEquiv_symm_apply]
    constructor
    · intro h
      refine ⟨?_, fun k ⟨i, ⟨hir, his⟩, hik⟩ ↦ ?_⟩
      · by_cases hrs : r ∈ s
        · simpa only [hrs, ↓reduceIte, lt_self_iff_false] using h r hrs
        · simp only [hrs, ↓reduceIte, Set.mem_univ]
      subst hik
      rcases lt_trichotomy i r with hlt | rfl | hgt
      · simpa [shiftDown, hlt] using h i his
      · exact absurd rfl hir
      · have h1 : ¬ (i < r) := by omega
        have h2 : ¬ (i - 1 < r) := by omega
        simpa [shiftDown, h1, h2, hir, Nat.sub_add_cancel (by omega : 1 ≤ i)] using h i his
    · rintro ⟨hx, hη⟩ i his
      rcases lt_trichotomy i r with hlt | rfl | hgt
      · simpa [hlt] using hη i ⟨i, ⟨hlt.ne, his⟩, by simp [shiftDown, hlt]⟩
      · simp only [lt_self_iff_false, ↓reduceIte]
        simp only [his, ↓reduceIte] at hx
        exact hx
      · have h1 : ¬ (i < r) := by omega
        have h2 : ¬ (i - 1 < r) := by omega
        have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel (by omega : 1 ≤ i)
        simpa [h1, hgt.ne', h2, hi1] using
          hη (i - 1) ⟨i, ⟨hgt.ne', his⟩, by simp [shiftDown, h1]⟩
  have hA : MeasurableSet A := by by_cases hrs : r ∈ s <;> simp [A, hrs, ht]
  have ht' : ∀ k ∈ s', MeasurableSet (t' k) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    have his : i ∈ s := (Finset.mem_erase.mp hi).2
    by_cases hlt : i < r
    · simpa [t', shiftDown, hlt] using ht i
    · have h1 : ¬ (i - 1 < r) := by omega
      simpa [t', shiftDown, hlt, h1, Nat.sub_add_cancel (by omega : 1 ≤ i)] using ht i
  rw [hpre, Measure.prod_prod, MeasureTheory.Measure.infinitePi_pi _ ht']
  have hprod_s' : ∏ k ∈ s', μ₀ (t' k) = ∏ i ∈ s.erase r, μ₀ (t i) := by
    refine (Finset.prod_bij (fun i _ ↦ shiftDown i) (fun i hi ↦ Finset.mem_image_of_mem _ hi)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_erase.mp hi₁).1; have h2 := (Finset.mem_erase.mp hi₂).1
        dsimp only [shiftDown] at h; split_ifs at h <;> omega)
      (fun k hk ↦ by rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
      fun i hi ↦ by
        have hir : i ≠ r := (Finset.mem_erase.mp hi).1
        by_cases hlt : i < r
        · simp [t', shiftDown, hlt]
        · have h1 : ¬ (i - 1 < r) := by omega
          simp [t', shiftDown, hlt, h1, Nat.sub_add_cancel (by omega : 1 ≤ i)]).symm
  rw [hprod_s']
  by_cases hrs : r ∈ s
  · simp [A, hrs, Finset.mul_prod_erase s (fun i ↦ μ₀ (t i)) hrs]
  · simp [A, hrs]

private lemma lindebergHybrid_symm_splitAt (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (n r : ℕ) (ω : ℕ → Z)
    (x : EuclideanSpace ℝ (Fin d)) (η : ℕ → EuclideanSpace ℝ (Fin d)) :
    lindebergHybrid f P ξ α n r ω ((splitAtMeasurableEquiv _ r).symm (x, η)) =
      (∑ i ∈ Finset.Ico 1 r, (blockWeight f α n i).toEuclideanLin (martingaleDiff P ξ ω (i - 1))) +
        (∑ i ∈ Finset.Ioo r (n + 1), (blockWeight f α n i).toEuclideanLin (η (i - 1))) := by
  rw [lindebergHybrid_def]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : r < i := (Finset.mem_Ioo.mp hi).1
  have h1 : ¬ (i < r) := by omega
  rw [splitAtMeasurableEquiv_symm_apply]; simp [h1, hir.ne']

/-- First-order Gaussian increment term vanishes in expectation: `𝔼[Dψ(U_r)(B_r N_r)] = 0`. -/
theorem integral_fderiv_gaussianSmoothTarget_gauss_eq_zero
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (gaussianSmoothTarget S h) (lindebergHybrid f P ξ α n r q.1 q.2)
          ((blockWeight f α n r).toEuclideanLin (q.2 r))
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let μ₀ := ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)
  let ψ := gaussianSmoothTarget S h
  have : IsGaussian μ₀ := ProbabilityTheory.isGaussian_multivariateGaussian
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_gaussianSmoothTarget S hh
  have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_gaussianSmoothTarget hS hh
  have hm_deriv : Measurable (fderiv ℝ ψ) := (hψ_c2.continuous_fderiv (by norm_num)).measurable
  let F : (ℕ → Z) → (ℕ → E) → ℝ := fun ω ν ↦
    fderiv ℝ ψ (lindebergHybrid f P ξ α n r ω ν) ((blockWeight f α n r).toEuclideanLin (ν r))
  have hF_meas : Measurable (fun q : (ℕ → Z) × (ℕ → E) ↦ F q.1 q.2) :=
    measurable_clm_apply (hm_deriv.comp (measurable_lindebergHybrid f hnoise α n r))
      ((measurable_toEuclideanLin_local _).comp ((measurable_pi_apply r).comp measurable_snd))
  have hF_bound (ω : ℕ → Z) (ν : ℕ → E) : ‖F ω ν‖ ≤ Real.sqrt α * ‖ν r‖ := by
    rw [Real.norm_eq_abs]
    have hD : ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n r ω ν)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ hψ_lip
    calc |F ω ν| ≤ ‖fderiv ℝ ψ (lindebergHybrid f P ξ α n r ω ν)‖ *
            ‖(blockWeight f α n r).toEuclideanLin (ν r)‖ := (fderiv ℝ ψ _).le_opNorm _
      _ ≤ 1 * (Real.sqrt α * ‖ν r‖) :=
          mul_le_mul hD ((norm_toEuclideanLin_le_local _ _).trans (mul_le_mul_of_nonneg_right
            (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ = Real.sqrt α * ‖ν r‖ := one_mul _
  have hN1_int : Integrable (fun ν : ℕ → E ↦ Real.sqrt α * ‖ν r‖) μN := by
    simpa only [pow_one] using
      (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 1).const_mul (Real.sqrt α)
  have hF_int : Integrable (fun q : (ℕ → Z) × (ℕ → E) ↦ F q.1 q.2) (μZ.prod μN) :=
    (hN1_int.comp_snd μZ).mono'
      hF_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ hF_bound q.1 q.2)
  rw [MeasureTheory.integral_prod _ hF_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hF_ω_meas : Measurable (F ω) := hF_meas.comp (measurable_const.prodMk measurable_id)
  have hmap : μN = (μ₀.prod μN).map (splitAtMeasurableEquiv E r).symm := by
    simpa [μN, μ₀, lindebergGaussLaw_def] using (map_symm_splitAtMeasurableEquiv_eq μ₀ r).symm
  let U_red : (ℕ → E) → E := fun η ↦
    (∑ i ∈ Finset.Ico 1 r, (blockWeight f α n i).toEuclideanLin (martingaleDiff P ξ ω (i - 1))) +
      (∑ i ∈ Finset.Ioo r (n + 1), (blockWeight f α n i).toEuclideanLin (η (i - 1)))
  have hU_red_eq (x : E) (η : ℕ → E) :
      F ω ((splitAtMeasurableEquiv E r).symm (x, η)) =
        fderiv ℝ ψ (U_red η) ((blockWeight f α n r).toEuclideanLin x) := by
    dsimp only [F]
    rw [lindebergHybrid_symm_splitAt, splitAtMeasurableEquiv_symm_apply]
    simp [U_red]
  have hprod_int : Integrable (fun p : E × (ℕ → E) ↦
      fderiv ℝ ψ (U_red p.2) ((blockWeight f α n r).toEuclideanLin p.1)) (μ₀.prod μN) := by
    have hF_ω_int : Integrable (F ω) μN :=
      hN1_int.mono' hF_ω_meas.aestronglyMeasurable (ae_of_all _ fun ν ↦ hF_bound ω ν)
    rw [hmap] at hF_ω_int
    exact ((integrable_map_measure hF_ω_meas.aestronglyMeasurable
      (splitAtMeasurableEquiv E r).symm.measurable.aemeasurable).1 hF_ω_int).congr
      (ae_of_all _ fun p ↦ hU_red_eq p.1 p.2)
  change ∫ y : ℕ → E, F ω y ∂μN = 0
  rw [hmap, integral_map (splitAtMeasurableEquiv E r).symm.measurable.aemeasurable
    hF_ω_meas.aestronglyMeasurable]
  simp_rw [hU_red_eq]
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun η ↦ ?_)
  let L_η : E →L[ℝ] ℝ := (fderiv ℝ ψ (U_red η)).comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockWeight f α n r))
  change ∫ x : E, L_η x ∂μ₀ = 0
  exact (L_η.integral_comp_comm
    (ProbabilityTheory.IsGaussian.integrable_id (μ := μ₀))).trans (by
      rw [show (∫ x : E, id x ∂μ₀) = 0 from
        ProbabilityTheory.integral_id_multivariateGaussian, map_zero])

private lemma integral_inner_toEuclideanLin_multivariateGaussian {d : ℕ}
    {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.PosDef) (K : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.IsSymm) :
    ∫ x : EuclideanSpace ℝ (Fin d), ⟪K.toEuclideanLin x, x⟫_ℝ
        ∂(ProbabilityTheory.multivariateGaussian 0 σ) =
      (Kᵀ * σ).trace := by
  have : IsGaussian (ProbabilityTheory.multivariateGaussian 0 σ) :=
    ProbabilityTheory.isGaussian_multivariateGaussian
  have hmean : ∫ y : EuclideanSpace ℝ (Fin d), y
      ∂(ProbabilityTheory.multivariateGaussian 0 σ) = 0 :=
    ProbabilityTheory.integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix (ProbabilityTheory.multivariateGaussian 0 σ) = σ :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hσ.posSemidef
  have h0 := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (ProbabilityTheory.multivariateGaussian 0 σ)
    (ProbabilityTheory.IsGaussian.memLp_two_id
      (μ := ProbabilityTheory.multivariateGaussian 0 σ)) K
  simp only [hmean, sub_zero, hcov] at h0
  rw [h0, hK.eq]

private lemma integrable_F_sndFDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)
          ((blockWeight f α n r).toEuclideanLin (q.2 r))
          ((blockWeight f α n r).toEuclideanLin (q.2 r)))
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have hψ_c2 : ContDiff ℝ 2 (gaussianSmoothTarget S h) := contDiff_gaussianSmoothTarget hS hh
  have hm_deriv2 : Measurable (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h))) :=
    ((hψ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).measurable
  have hF_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)
        ((blockWeight f α n r).toEuclideanLin (q.2 r))
        ((blockWeight f α n r).toEuclideanLin (q.2 r))) :=
    measurable_clm_apply
      (measurable_clm_apply (hm_deriv2.comp (measurable_lindebergHybrid f hnoise α n r))
        ((measurable_toEuclideanLin_local _).comp
          ((measurable_pi_apply r).comp measurable_snd)))
      ((measurable_toEuclideanLin_local _).comp ((measurable_pi_apply r).comp measurable_snd))
  have hN2_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      gaussianSmoothBoundTwo c * α * ‖ν r‖ ^ 2) (lindebergGaussLaw P π ξ) := by
    simpa only [mul_assoc] using
      (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 2).const_mul
        (gaussianSmoothBoundTwo c * α)
  refine (hN2_int.comp_snd (TauCeti.Probability.markovChainLaw π P)).mono'
    hF_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  have hD2 := norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh
    (lindebergHybrid f P ξ α n r q.1 q.2)
  have hBv : ‖(blockWeight f α n r).toEuclideanLin (q.2 r)‖ ≤ Real.sqrt α * ‖q.2 r‖ :=
    (norm_toEuclideanLin_le_local _ _).trans
      (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))
  calc |fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)
          ((blockWeight f α n r).toEuclideanLin (q.2 r))
          ((blockWeight f α n r).toEuclideanLin (q.2 r))|
      ≤ ‖fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)
            ((blockWeight f α n r).toEuclideanLin (q.2 r))‖ *
          ‖(blockWeight f α n r).toEuclideanLin (q.2 r)‖ :=
        (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) _ _).le_opNorm _
    _ ≤ (‖fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)‖ *
            ‖(blockWeight f α n r).toEuclideanLin (q.2 r)‖) *
          ‖(blockWeight f α n r).toEuclideanLin (q.2 r)‖ :=
        mul_le_mul_of_nonneg_right
          ((fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) _).le_opNorm _) (norm_nonneg _)
    _ ≤ (gaussianSmoothBoundTwo c * (Real.sqrt α * ‖q.2 r‖)) * (Real.sqrt α * ‖q.2 r‖) :=
        mul_le_mul (mul_le_mul hD2 hBv (norm_nonneg _) ha2) hBv (norm_nonneg _) (by positivity)
    _ = gaussianSmoothBoundTwo c * (Real.sqrt α * Real.sqrt α) * ‖q.2 r‖ ^ 2 := by ring
    _ = gaussianSmoothBoundTwo c * α * ‖q.2 r‖ ^ 2 := by rw [Real.mul_self_sqrt hα0]

private lemma integrable_G_sndFDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P]
    {π : Measure Z} [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          sigmaM P π ξ).trace)
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  have hG_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        sigmaM P π ξ).trace) :=
    (traceTransposeMulLeftCLM (sigmaM P π ξ)).continuous.measurable.comp
      ((measurable_lindebergHessWeight f α hS hh n r).comp
        (measurable_lindebergHybrid f hnoise α n r))
  refine integrable_of_meas_bdd_b hG_meas
    (C := gaussianSmoothBoundTwo c * α * Matrix.nuclearNorm (sigmaM P π ξ)) fun q ↦ ?_
  rw [Real.norm_eq_abs]
  exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
      (Matrix.nuclearNorm_nonneg _))

private lemma integral_sndFDeriv_gaussianSmoothTarget_gauss_inner
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hS : S.PosDef) (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) (n r : ℕ) (ω : ℕ → Z) :
    ∫ ν : ℕ → EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)
          ((blockWeight f α n r).toEuclideanLin (ν r))
          ((blockWeight f α n r).toEuclideanLin (ν r))
        ∂(lindebergGaussLaw P π ξ) =
      ∫ ν : ℕ → EuclideanSpace ℝ (Fin d),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν))ᵀ *
          sigmaM P π ξ).trace
        ∂(lindebergGaussLaw P π ξ) := by
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have hψ_c2 : ContDiff ℝ 2 (gaussianSmoothTarget S h) := contDiff_gaussianSmoothTarget hS hh
  have hm_deriv2 : Measurable (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h))) :=
    ((hψ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).measurable
  have hF_ω_meas : Measurable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)
        ((blockWeight f α n r).toEuclideanLin (ν r))
        ((blockWeight f α n r).toEuclideanLin (ν r))) :=
    measurable_clm_apply
      (measurable_clm_apply
        (hm_deriv2.comp ((measurable_lindebergHybrid f hnoise α n r).comp
          (measurable_const.prodMk measurable_id)))
        ((measurable_toEuclideanLin_local _).comp (measurable_pi_apply r)))
      ((measurable_toEuclideanLin_local _).comp (measurable_pi_apply r))
  have hG_ω_meas : Measurable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν))ᵀ *
        sigmaM P π ξ).trace) :=
    (traceTransposeMulLeftCLM (sigmaM P π ξ)).continuous.measurable.comp
      ((measurable_lindebergHessWeight f α hS hh n r).comp
        ((measurable_lindebergHybrid f hnoise α n r).comp (measurable_const.prodMk measurable_id)))
  have hN2_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      gaussianSmoothBoundTwo c * α * ‖ν r‖ ^ 2) (lindebergGaussLaw P π ξ) := by
    simpa only [mul_assoc] using
      (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 2).const_mul
        (gaussianSmoothBoundTwo c * α)
  have hF_ω_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)
        ((blockWeight f α n r).toEuclideanLin (ν r))
        ((blockWeight f α n r).toEuclideanLin (ν r))) (lindebergGaussLaw P π ξ) := by
    refine hN2_int.mono' hF_ω_meas.aestronglyMeasurable (ae_of_all _ fun ν ↦ ?_)
    rw [Real.norm_eq_abs]
    have hD2 := norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh
      (lindebergHybrid f P ξ α n r ω ν)
    have hBv : ‖(blockWeight f α n r).toEuclideanLin (ν r)‖ ≤ Real.sqrt α * ‖ν r‖ :=
      (norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))
    calc |fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)
            ((blockWeight f α n r).toEuclideanLin (ν r))
            ((blockWeight f α n r).toEuclideanLin (ν r))|
        ≤ ‖fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)
              ((blockWeight f α n r).toEuclideanLin (ν r))‖ *
            ‖(blockWeight f α n r).toEuclideanLin (ν r)‖ :=
          (fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) _ _).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)‖ *
              ‖(blockWeight f α n r).toEuclideanLin (ν r)‖) *
            ‖(blockWeight f α n r).toEuclideanLin (ν r)‖ :=
          mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) _).le_opNorm _) (norm_nonneg _)
      _ ≤ (gaussianSmoothBoundTwo c * (Real.sqrt α * ‖ν r‖)) * (Real.sqrt α * ‖ν r‖) :=
          mul_le_mul (mul_le_mul hD2 hBv (norm_nonneg _) ha2) hBv (norm_nonneg _) (by positivity)
      _ = gaussianSmoothBoundTwo c * (Real.sqrt α * Real.sqrt α) * ‖ν r‖ ^ 2 := by ring
      _ = gaussianSmoothBoundTwo c * α * ‖ν r‖ ^ 2 := by rw [Real.mul_self_sqrt hα0]
  have hG_ω_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
      ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν))ᵀ *
        sigmaM P π ξ).trace) (lindebergGaussLaw P π ξ) := by
    refine integrable_of_meas_bdd_b hG_ω_meas
      (C := gaussianSmoothBoundTwo c * α * Matrix.nuclearNorm (sigmaM P π ξ)) fun ν ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
        (Matrix.nuclearNorm_nonneg _))
  have hmap : lindebergGaussLaw P π ξ =
      ((ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)).prod
        (lindebergGaussLaw P π ξ)).map
          (splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm := by
    simpa [lindebergGaussLaw_def] using
      (map_symm_splitAtMeasurableEquiv_eq
        (ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) r).symm
  let U_red : (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun η ↦
    (∑ i ∈ Finset.Ico 1 r,
        (blockWeight f α n i).toEuclideanLin (martingaleDiff P ξ ω (i - 1))) +
      (∑ i ∈ Finset.Ioo r (n + 1), (blockWeight f α n i).toEuclideanLin (η (i - 1)))
  have hU_red_F (p : EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d))) :
      fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h))
          (lindebergHybrid f P ξ α n r ω
            ((splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm p))
          ((blockWeight f α n r).toEuclideanLin
            ((splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm p r))
          ((blockWeight f α n r).toEuclideanLin
            ((splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm p r)) =
        ⟪(lindebergHessWeight f α S h n r (U_red p.2)).toEuclideanLin p.1, p.1⟫_ℝ := by
    rcases p with ⟨x, η⟩
    have hsplit : lindebergHybrid f P ξ α n r ω
        ((splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm (x, η)) = U_red η :=
      lindebergHybrid_symm_splitAt f P ξ α n r ω x η
    have hx : ((splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm (x, η)) r = x := by
      rw [splitAtMeasurableEquiv_symm_apply]
      simp only [lt_self_iff_false, ↓reduceIte]
    rw [hsplit, hx]
    exact sndFDeriv_gaussianSmoothTarget_toEuclideanLin f α n r _ _
  have hU_red_G (p : EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d))) :
      ((lindebergHessWeight f α S h n r
          (lindebergHybrid f P ξ α n r ω
            ((splitAtMeasurableEquiv (EuclideanSpace ℝ (Fin d)) r).symm p)))ᵀ *
        sigmaM P π ξ).trace =
        ((lindebergHessWeight f α S h n r (U_red p.2))ᵀ * sigmaM P π ξ).trace := by
    rcases p with ⟨x, η⟩
    rw [lindebergHybrid_symm_splitAt f P ξ α n r ω x η]
  have hF_prod_int : Integrable (fun p :
      EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ⟪(lindebergHessWeight f α S h n r (U_red p.2)).toEuclideanLin p.1, p.1⟫_ℝ)
      ((ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)).prod
        (lindebergGaussLaw P π ξ)) := by
    have h1 := hF_ω_int; rw [hmap] at h1
    exact ((integrable_map_measure hF_ω_meas.aestronglyMeasurable
      (splitAtMeasurableEquiv _ r).symm.measurable.aemeasurable).1 h1).congr
      (ae_of_all _ hU_red_F)
  have hG_prod_int : Integrable (fun p :
      EuclideanSpace ℝ (Fin d) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (U_red p.2))ᵀ * sigmaM P π ξ).trace)
      ((ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)).prod
        (lindebergGaussLaw P π ξ)) := by
    have h1 := hG_ω_int; rw [hmap] at h1
    exact ((integrable_map_measure hG_ω_meas.aestronglyMeasurable
      (splitAtMeasurableEquiv _ r).symm.measurable.aemeasurable).1 h1).congr
      (ae_of_all _ hU_red_G)
  have hLHS : ∫ ν : ℕ → EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r ω ν)
          ((blockWeight f α n r).toEuclideanLin (ν r))
          ((blockWeight f α n r).toEuclideanLin (ν r))
        ∂(lindebergGaussLaw P π ξ) =
      ∫ η : ℕ → EuclideanSpace ℝ (Fin d), ∫ x : EuclideanSpace ℝ (Fin d),
        ⟪(lindebergHessWeight f α S h n r (U_red η)).toEuclideanLin x, x⟫_ℝ
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
        ∂(lindebergGaussLaw P π ξ) := by
    nth_rw 1 [hmap]
    rw [integral_map (splitAtMeasurableEquiv _ r).symm.measurable.aemeasurable
      hF_ω_meas.aestronglyMeasurable]
    simp_rw [hU_red_F]
    exact MeasureTheory.integral_prod_symm _ hF_prod_int
  have hRHS : ∫ ν : ℕ → EuclideanSpace ℝ (Fin d),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r ω ν))ᵀ *
          sigmaM P π ξ).trace
        ∂(lindebergGaussLaw P π ξ) =
      ∫ η : ℕ → EuclideanSpace ℝ (Fin d), ∫ _x : EuclideanSpace ℝ (Fin d),
        ((lindebergHessWeight f α S h n r (U_red η))ᵀ * sigmaM P π ξ).trace
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
        ∂(lindebergGaussLaw P π ξ) := by
    nth_rw 1 [hmap]
    rw [integral_map (splitAtMeasurableEquiv _ r).symm.measurable.aemeasurable
      hG_ω_meas.aestronglyMeasurable]
    simp_rw [hU_red_G]
    exact MeasureTheory.integral_prod_symm _ hG_prod_int
  rw [hLHS, hRHS]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [integral_inner_toEuclideanLin_multivariateGaussian hpos
      (lindebergHessWeight f α S h n r (U_red η))
      (isSymm_lindebergHessWeight f α hS hh n r (U_red η)),
    integral_const, probReal_univ, one_smul]

/-- Second-order Gaussian increment identity `𝔼[D²ψ(U_r)(B_r N_r, B_r N_r)] = 𝔼[tr(K_rᵀ Σ_M)]`. -/
theorem integral_sndFDeriv_gaussianSmoothTarget_gauss_eq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hS : S.PosDef) (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) (n r : ℕ) :
    ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fderiv ℝ (gaussianSmoothTarget S h)) (lindebergHybrid f P ξ α n r q.1 q.2)
          ((blockWeight f α n r).toEuclideanLin (q.2 r))
          ((blockWeight f α n r).toEuclideanLin (q.2 r))
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) =
      ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          sigmaM P π ξ).trace
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  rw [MeasureTheory.integral_prod _ (integrable_F_sndFDeriv hf hnoise hα0 hαL hc hS hlo hh n r),
    MeasureTheory.integral_prod _ (integrable_G_sndFDeriv hf hnoise hα0 hαL hc hS hlo hh n r)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    integral_sndFDeriv_gaussianSmoothTarget_gauss_inner
      hf hnoise hpos hα0 hαL hc hS hlo hh n r ω)

end WeightsAndGaussianMoments

end Papers.arxiv_2609_39144
