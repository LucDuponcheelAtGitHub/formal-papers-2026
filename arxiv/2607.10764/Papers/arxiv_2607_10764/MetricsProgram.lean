module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2607_10764.GeometryChannel

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial Covariance Operators, SIR Performance Metrics, and Reference SOCP / Canonical SIP

This module formalizes Sections II-B and II-C of `arXiv:2607.10764v1` under standard Lean
axioms, covering spatial
interference covariance operators, mean and peak signal-to-interference ratio (SIR) performance
metrics, global $U(1)$ phase invariance, and the reference second-order cone program (SOCP)
together with its canonical semi-infinite programming (SIP) reformulation:

1. **Spatial Covariance Operators, SIR Metrics, and Global $U(1)$ Invariance (Section II-B)**:
   - Rank-one steering outer product `steeringOuterProd`, measure-indexed steering moment matrix
     `steeringMomentMatrix`, and normalized spatial interference covariance matrix
     `spatialCovarianceMatrix`, with Hermitian symmetry, quadratic-form integral representations,
     and positive semidefiniteness.
   - Mean SIR `meanSIR`, worst-case leakage `peakLeakage`, peak SIR
     `peakSIR`, non-negativity, scale invariance, and the inequality
     `peakSIR_le_meanSIR`.
   - Global $U(1)$ phase rotation `unitPhaseRotate`, invariance of norms, power, and SIR metrics,
     and phase-anchoring representative existence `exists_unitPhaseRotate_im_zero_and_re_eq_norm`.
2. **Reference SOCP and Canonical Hard-Constrained SIP Formulation (Section II-C)**:
   - Reference SOCP feasibility `IsReferenceSOCPFeasible`, penalized objective `referenceSOCPObj`,
     and optimality `IsReferenceSOCPOptimal`.
   - Canonical hard-constrained feasibility `IsCanonicalBeamFeasible`, optimality
     `IsCanonicalBeamOptimal`, optimal value `canonicalBeamOptimalValue`,
     compactness of the canonical feasible region `isCompact_canonicalBeamFeasibleSet`, primal
     attainment `exists_isCanonicalBeamOptimal`, automatic phase alignment at optimality
     `im_dotProduct_eq_zero_and_re_eq_norm_of_isCanonicalBeamOptimal`, bridge `canonicalBeamSIP` to
     `Optimization.SemiInfiniteProgram`, and weighted-sum-to-$\varepsilon$-constraint Pareto
     scalarization `isCanonicalBeamOptimal_of_isReferenceSOCPOptimal` (with the unconditional
     converse proved in `OptimalStructure.lean` via strong semi-infinite duality).

## Main declarations

- `Papers.arxiv_2607_10764.steeringOuterProd`,
  `Papers.arxiv_2607_10764.quadForm_steeringOuterProd`,
  `Papers.arxiv_2607_10764.posSemidef_steeringOuterProd`,
  `Papers.arxiv_2607_10764.steeringMomentMatrix`,
  `Papers.arxiv_2607_10764.quadForm_steeringMomentMatrix`,
  `Papers.arxiv_2607_10764.posSemidef_steeringMomentMatrix`,
  `Papers.arxiv_2607_10764.spatialCovarianceMatrix`,
  `Papers.arxiv_2607_10764.re_quadForm_spatialCovarianceMatrix`,
  `Papers.arxiv_2607_10764.posSemidef_spatialCovarianceMatrix`.
- `Papers.arxiv_2607_10764.meanSIR`, `Papers.arxiv_2607_10764.meanSIR_nonneg`,
  `Papers.arxiv_2607_10764.meanSIR_smul_pos`, `Papers.arxiv_2607_10764.peakLeakage`,
  `Papers.arxiv_2607_10764.peakSIR`, `Papers.arxiv_2607_10764.peakSIR_le_meanSIR`,
  `Papers.arxiv_2607_10764.unitPhaseRotate`, `Papers.arxiv_2607_10764.meanSIR_unitPhaseRotate`,
  `Papers.arxiv_2607_10764.peakSIR_unitPhaseRotate`,
  `Papers.arxiv_2607_10764.exists_unitPhaseRotate_im_zero_and_re_eq_norm`.
- `Papers.arxiv_2607_10764.IsReferenceSOCPFeasible`,
  `Papers.arxiv_2607_10764.referenceSOCPObj`, `Papers.arxiv_2607_10764.IsReferenceSOCPOptimal`,
  `Papers.arxiv_2607_10764.IsCanonicalBeamFeasible`,
  `Papers.arxiv_2607_10764.IsCanonicalBeamOptimal`,
  `Papers.arxiv_2607_10764.canonicalBeamOptimalValue`,
  `Papers.arxiv_2607_10764.isCompact_canonicalBeamFeasibleSet`,
  `Papers.arxiv_2607_10764.exists_isCanonicalBeamOptimal`,
  `Papers.arxiv_2607_10764.im_dotProduct_eq_zero_and_re_eq_norm_of_isCanonicalBeamOptimal`,
  `Papers.arxiv_2607_10764.canonicalBeamSIP`,
  `Papers.arxiv_2607_10764.isFeasible_canonicalBeamSIP_iff`,
  `Papers.arxiv_2607_10764.isOptimal_canonicalBeamSIP_iff`,
  `Papers.arxiv_2607_10764.isCanonicalBeamOptimal_of_isReferenceSOCPOptimal`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:

- Section II-B (lines 1216–1235): `steeringOuterProd`, `steeringMomentMatrix`,
  `spatialCovarianceMatrix`, `meanSIR`, `peakLeakage`, `peakSIR`, `peakSIR_le_meanSIR`,
  `unitPhaseRotate`, `exists_unitPhaseRotate_im_zero_and_re_eq_norm`.
- Section II-C (lines 1236–1347): `IsReferenceSOCPFeasible`, `referenceSOCPObj`,
  `IsReferenceSOCPOptimal`, `IsCanonicalBeamFeasible`, `IsCanonicalBeamOptimal`,
  `canonicalBeamOptimalValue`, `isCompact_canonicalBeamFeasibleSet`,
  `exists_isCanonicalBeamOptimal`, `canonicalBeamSIP`,
  `isCanonicalBeamOptimal_of_isReferenceSOCPOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10764

open MeasureTheory Matrix PaperLib.Optimization Set
open scoped ComplexConjugate ComplexOrder Topology

/-! ### 1. Spatial Covariance Matrix, SIR Metrics, and Global $U(1)$ Invariance (Section II-B) -/

/-- The rank-one outer product matrix $v v^H \in \mathbb{C}^{M \times M}$ of a steering vector
$v \in \mathbb{C}^M$, with entries $(v v^H)_{i, j} = v_i \overline{v_j}$. -/
def steeringOuterProd {M : ℕ} (v : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

theorem steeringOuterProd_def {M : ℕ} (v : Fin M → ℂ) :
    steeringOuterProd v = Matrix.of fun i j ↦ v i * star (v j) := by
  rfl

@[simp, grind =]
theorem steeringOuterProd_apply {M : ℕ} (v : Fin M → ℂ) (i j : Fin M) :
    steeringOuterProd v i j = v i * star (v j) := by
  rfl

/-- The rank-one steering outer product $v v^H$ is Hermitian. -/
theorem isHermitian_steeringOuterProd {M : ℕ} (v : Fin M → ℂ) :
    (steeringOuterProd v).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- The quadratic form $w^H (v v^H) w$ of `steeringOuterProd v` equals $|v^H w|^2$ cast to
$\mathbb{C}$. -/
theorem quadForm_steeringOuterProd {M : ℕ} (v w : Fin M → ℂ) :
    star w ⬝ᵥ (steeringOuterProd v *ᵥ w) = ((‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
  have hfactor : star w ⬝ᵥ (steeringOuterProd v *ᵥ w) =
      star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
    calc
      star w ⬝ᵥ (steeringOuterProd v *ᵥ w)
        = ∑ i : Fin M, (star (w i) * v i) * (∑ j : Fin M, star (v j) * w j) := by
          simp only [dotProduct, mulVec, steeringOuterProd_apply, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ i : Fin M, star (w i) * v i) * (∑ j : Fin M, star (v j) * w j) := by
          rw [← Finset.sum_mul]
      _ = star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
          congr 1
          simp [dotProduct, mul_comm]
  rw [hfactor, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- The real part of the quadratic form $w^H (v v^H) w$ equals $|v^H w|^2$. -/
theorem re_quadForm_steeringOuterProd {M : ℕ} (v w : Fin M → ℂ) :
    (star w ⬝ᵥ (steeringOuterProd v *ᵥ w)).re = ‖star v ⬝ᵥ w‖ ^ 2 := by
  rw [quadForm_steeringOuterProd, Complex.ofReal_re]

/-- The rank-one steering outer product $v v^H$ is positive semidefinite. -/
theorem posSemidef_steeringOuterProd {M : ℕ} (v : Fin M → ℂ) :
    (steeringOuterProd v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_steeringOuterProd v, fun w ↦ ?_⟩
  rw [quadForm_steeringOuterProd]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The steering moment matrix $\int a(q) a(q)^H\, d\mu(q) \in \mathbb{C}^{M \times M}$ integrated
against a measure $\mu$ on the spatial carrier $Q$. -/
noncomputable def steeringMomentMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ : Measure Q) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ∫ q, a q i * star (a q j) ∂μ

theorem steeringMomentMatrix_def {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ : Measure Q) :
    steeringMomentMatrix a μ = Matrix.of fun i j ↦ ∫ q, a q i * star (a q j) ∂μ := by
  rfl

@[simp, grind =]
theorem steeringMomentMatrix_apply {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ : Measure Q) (i j : Fin M) :
    steeringMomentMatrix a μ i j = ∫ q, a q i * star (a q j) ∂μ := by
  rfl

/-- The steering moment matrix $\int a(q) a(q)^H\, d\mu(q)$ is Hermitian for every measure $\mu$. -/
theorem isHermitian_steeringMomentMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ : Measure Q) :
    (steeringMomentMatrix a μ).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, steeringMomentMatrix_apply, steeringMomentMatrix_apply,
    RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp [mul_comm]

private theorem integrable_norm_dotProduct_sq {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ : Measure Q}
    (ha : ∀ i j, Integrable (fun q ↦ a q i * star (a q j)) μ) (w : Fin M → ℂ) :
    Integrable (fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) μ := by
  have hcomplex : Integrable (fun q ↦ ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) μ := by
    have heq : (fun q ↦ ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) =
        fun q ↦ ∑ i : Fin M, ∑ j : Fin M, star (w i) * (a q i * star (a q j)) * w j := by
      ext q
      rw [← quadForm_steeringOuterProd]
      simp only [dotProduct, mulVec, steeringOuterProd_apply, Pi.star_apply, Finset.mul_sum,
        mul_assoc]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((ha i j).const_mul (star (w i))).mul_const (w j)
  exact Complex.reCLM.integrable_comp hcomplex

/-- When all entrywise products $q \mapsto a_i(q) \overline{a_j(q)}$ are $\mu$-integrable, the
quadratic form of `steeringMomentMatrix a μ` equals the integrated leakage
$\int |a(q)^H w|^2\, d\mu(q)$. -/
theorem quadForm_steeringMomentMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ : Measure Q}
    (ha : ∀ i j, Integrable (fun q ↦ a q i * star (a q j)) μ) (w : Fin M → ℂ) :
    star w ⬝ᵥ (steeringMomentMatrix a μ *ᵥ w) = ((∫ q, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ : ℝ) : ℂ) ∧
      (star w ⬝ᵥ (steeringMomentMatrix a μ *ᵥ w)).re = ∫ q, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ := by
  have h : star w ⬝ᵥ (steeringMomentMatrix a μ *ᵥ w) =
      ((∫ q, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    calc
      star w ⬝ᵥ (steeringMomentMatrix a μ *ᵥ w)
        = ∑ i : Fin M, ∑ j : Fin M,
            star (w i) * ((∫ q, a q i * star (a q j) ∂μ) * w j) := by
          simp only [dotProduct, mulVec, steeringMomentMatrix_apply, Pi.star_apply, Finset.mul_sum]
      _ = ∑ i : Fin M, ∑ j : Fin M,
            ∫ q, star (w i) * (a q i * star (a q j) * w j) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_mul_const, ← integral_const_mul]
      _ = ∑ i : Fin M,
            ∫ q, (∑ j : Fin M, star (w i) * (a q i * star (a q j) * w j)) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (integral_finsetSum Finset.univ fun j _ ↦
            ((ha i j).mul_const (w j)).const_mul (star (w i))).symm
      _ = ∫ q, (∑ i : Fin M, ∑ j : Fin M,
            star (w i) * (a q i * star (a q j) * w j)) ∂μ := by
          exact (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((ha i j).mul_const (w j)).const_mul (star (w i))).symm
      _ = ∫ q, ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
          dsimp only
          rw [← quadForm_steeringOuterProd]
          simp only [dotProduct, mulVec, steeringOuterProd_apply, Pi.star_apply, Finset.mul_sum]
      _ = ((∫ q, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  exact ⟨h, by rw [h, Complex.ofReal_re]⟩

/-- The steering moment matrix $\int a(q) a(q)^H\, d\mu(q)$ is positive semidefinite whenever its
entries are integrable. -/
theorem posSemidef_steeringMomentMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ : Measure Q}
    (ha : ∀ i j, Integrable (fun q ↦ a q i * star (a q j)) μ) :
    (steeringMomentMatrix a μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_steeringMomentMatrix a μ, fun w ↦ ?_⟩
  rw [(quadForm_steeringMomentMatrix ha w).1]
  exact RCLike.ofReal_nonneg.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The normalized spatial interference covariance matrix
$R_g = |\mathcal{G}|^{-1} \int_{\mathcal{G}} a(q) a(q)^H\, d\mu_0(q)$ over protection region
$\mathcal{G}$ with respect to base measure $\mu_0$. -/
noncomputable def spatialCovarianceMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ₀ : Measure Q) (G : Set Q) : Matrix (Fin M) (Fin M) ℂ :=
  ((μ₀.real G)⁻¹ : ℝ) • steeringMomentMatrix a (μ₀.restrict G)

theorem spatialCovarianceMatrix_def {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ₀ : Measure Q) (G : Set Q) :
    spatialCovarianceMatrix a μ₀ G =
      ((μ₀.real G)⁻¹ : ℝ) • steeringMomentMatrix a (μ₀.restrict G) := by
  rfl

/-- The normalized spatial covariance matrix $R_g$ is Hermitian. -/
theorem isHermitian_spatialCovarianceMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    (a : Q → Fin M → ℂ) (μ₀ : Measure Q) (G : Set Q) :
    (spatialCovarianceMatrix a μ₀ G).IsHermitian := by
  rw [spatialCovarianceMatrix_def, IsHermitian, conjTranspose_smul, star_trivial,
    (isHermitian_steeringMomentMatrix a (μ₀.restrict G)).eq]

/-- The real part of the quadratic form $w^H R_g w$ of `spatialCovarianceMatrix a μ₀ G` equals the
average leakage $|\mathcal{G}|^{-1} \int_{\mathcal{G}} |a(q)^H w|^2\, d\mu_0(q)$. -/
theorem re_quadForm_spatialCovarianceMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ₀) (w : Fin M → ℂ) :
    (star w ⬝ᵥ (spatialCovarianceMatrix a μ₀ G *ᵥ w)).re =
      (μ₀.real G)⁻¹ * ∫ q in G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ₀ := by
  rw [spatialCovarianceMatrix_def, smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    (quadForm_steeringMomentMatrix ha w).2]

/-- The normalized spatial covariance matrix $R_g$ is positive semidefinite whenever the steering
products are integrable on $\mathcal{G}$. -/
theorem posSemidef_spatialCovarianceMatrix {M : ℕ} {Q : Type*} [MeasurableSpace Q]
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ₀) :
    (spatialCovarianceMatrix a μ₀ G).PosSemidef :=
  (posSemidef_steeringMomentMatrix ha).smul (inv_nonneg.mpr measureReal_nonneg)

/-- The mean signal-to-interference ratio
$\mathrm{SIR}_{\mathrm{mean}}(w) = |a_t^H w|^2 / \mathrm{Re}(w^H R_g w)$ with target steering
vector $a_t$ and spatial interference covariance matrix $R_g$. -/
noncomputable def meanSIR {M : ℕ} (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin M → ℂ) : ℝ :=
  ‖star a_t ⬝ᵥ w‖ ^ 2 / (star w ⬝ᵥ (Rg *ᵥ w)).re

theorem meanSIR_def {M : ℕ} (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ) (w : Fin M → ℂ) :
    meanSIR a_t Rg w = ‖star a_t ⬝ᵥ w‖ ^ 2 / (star w ⬝ᵥ (Rg *ᵥ w)).re := by
  rfl

/-- The mean SIR `meanSIR a_t Rg w` is non-negative whenever $R_g$ is positive semidefinite. -/
theorem meanSIR_nonneg {M : ℕ} (a_t : Fin M → ℂ) {Rg : Matrix (Fin M) (Fin M) ℂ}
    (hRg : Rg.PosSemidef) (w : Fin M → ℂ) :
    0 ≤ meanSIR a_t Rg w := by
  rw [meanSIR_def]
  exact div_nonneg (sq_nonneg _) (RCLike.nonneg_iff.mp (hRg.dotProduct_mulVec_nonneg w)).1

/-- The mean SIR is scale-invariant under any non-zero complex scalar multiple $c \cdot w$
($c \in \mathbb{C} \setminus \{0\}$). -/
theorem meanSIR_smul_pos {M : ℕ} (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin M → ℂ) {c : ℂ} (hc : c ≠ 0) :
    meanSIR a_t Rg (c • w) = meanSIR a_t Rg w := by
  have hnum : ‖star a_t ⬝ᵥ (c • w)‖ ^ 2 = ‖c‖ ^ 2 * ‖star a_t ⬝ᵥ w‖ ^ 2 := by
    rw [dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  have hden : (star (c • w) ⬝ᵥ (Rg *ᵥ (c • w))).re =
      ‖c‖ ^ 2 * (star w ⬝ᵥ (Rg *ᵥ w)).re := by
    have hq : star (c • w) ⬝ᵥ (Rg *ᵥ (c • w)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Rg *ᵥ w)) := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
        RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow, smul_eq_mul]
    rw [hq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc_sq : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [meanSIR_def, meanSIR_def, hnum, hden, mul_div_mul_left _ _ hc_sq]

/-- The worst-case (peak) spatial interference leakage
$\sup_{q \in \mathcal{G}} |a(q)^H w|^2$ over protection region $\mathcal{G}$. -/
noncomputable def peakLeakage {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q)
    (w : Fin M → ℂ) : ℝ :=
  sSup ((fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) '' G)

theorem peakLeakage_def {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q) (w : Fin M → ℂ) :
    peakLeakage a G w = sSup ((fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) '' G) := by
  rfl

/-- The peak signal-to-interference ratio
$\mathrm{SIR}_{\mathrm{peak}}(w) = |a_t^H w|^2 / \sup_{q \in \mathcal{G}} |a(q)^H w|^2$. -/
noncomputable def peakSIR {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (w : Fin M → ℂ) : ℝ :=
  ‖star a_t ⬝ᵥ w‖ ^ 2 / peakLeakage a G w

theorem peakSIR_def {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q)
    (w : Fin M → ℂ) :
    peakSIR a_t a G w = ‖star a_t ⬝ᵥ w‖ ^ 2 / peakLeakage a G w := by
  rfl

/-- The worst-case peak SIR is bounded above by the average mean SIR whenever $\mathcal{G}$ has
strictly positive finite measure $\mu_0(\mathcal{G}) \in (0, \infty)$ and the leakage profile is
bounded above with strictly positive average leakage on $\mathcal{G}$. -/
theorem peakSIR_le_meanSIR {M : ℕ} {Q : Type*} [MeasurableSpace Q] (a_t : Fin M → ℂ)
    {a : Q → Fin M → ℂ} {μ₀ : Measure Q} {G : Set Q} {w : Fin M → ℂ}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ₀)
    (hμG : 0 < μ₀.real G)
    (hbdd : BddAbove ((fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) '' G))
    (hpos : 0 < (star w ⬝ᵥ (spatialCovarianceMatrix a μ₀ G *ᵥ w)).re) :
    peakSIR a_t a G w ≤ meanSIR a_t (spatialCovarianceMatrix a μ₀ G) w := by
  rw [peakSIR_def, meanSIR_def]
  refine div_le_div_of_nonneg_left (sq_nonneg _) hpos ?_
  rw [re_quadForm_spatialCovarianceMatrix ha w]
  have hfin : μ₀ G ≠ ⊤ := by
    intro htop
    exact hμG.ne' (by simp [Measure.real, htop])
  have hint : IntegrableOn (fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) G μ₀ :=
    integrable_norm_dotProduct_sq ha w
  have hconst : IntegrableOn (fun _ : Q ↦ peakLeakage a G w) G μ₀ :=
    integrableOn_const hfin
  have hle : ∫ q in G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ₀ ≤ ∫ _ in G, peakLeakage a G w ∂μ₀ := by
    refine setIntegral_mono_ae_restrict hint hconst ?_
    have hnm : NullMeasurableSet {q | ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ peakLeakage a G w}
        (μ₀.restrict G) :=
      hint.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Iic
    exact (ae_restrict_iff₀ hnm).mpr
      (Filter.Eventually.of_forall fun q hq ↦ le_csSup hbdd (mem_image_of_mem _ hq))
  rw [setIntegral_const, smul_eq_mul] at hle
  exact (inv_mul_le_iff₀ hμG).mpr hle

/-- Global $U(1)$ phase rotation $w \mapsto e^{j \varphi} w$ of a beamforming weight vector
$w \in \mathbb{C}^M$ by phase angle $\varphi \in \mathbb{R}$. -/
noncomputable def unitPhaseRotate {M : ℕ} (φ : ℝ) (w : Fin M → ℂ) : Fin M → ℂ :=
  Complex.exp (Complex.I * (φ : ℂ)) • w

theorem unitPhaseRotate_def {M : ℕ} (φ : ℝ) (w : Fin M → ℂ) :
    unitPhaseRotate φ w = Complex.exp (Complex.I * (φ : ℂ)) • w := by
  rfl

private theorem norm_exp_I_mul_ofReal (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Global $U(1)$ phase rotation preserves the modulus $|v \cdot w|$ of any linear functional. -/
theorem norm_dotProduct_unitPhaseRotate {M : ℕ} (v : Fin M → ℂ) (φ : ℝ) (w : Fin M → ℂ) :
    ‖v ⬝ᵥ unitPhaseRotate φ w‖ = ‖v ⬝ᵥ w‖ := by
  rw [unitPhaseRotate_def, dotProduct_smul, smul_eq_mul, norm_mul, norm_exp_I_mul_ofReal,
    one_mul]

/-- Global $U(1)$ phase rotation preserves total transmit power $\|w\|_2^2$. -/
theorem vecNormSq_unitPhaseRotate {M : ℕ} (φ : ℝ) (w : Fin M → ℂ) :
    vecNormSq (unitPhaseRotate φ w) = vecNormSq w := by
  rw [vecNormSq_def, vecNormSq_def, unitPhaseRotate_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul]

/-- Global $U(1)$ phase rotation leaves `meanSIR` invariant. -/
theorem meanSIR_unitPhaseRotate {M : ℕ} (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (φ : ℝ) (w : Fin M → ℂ) :
    meanSIR a_t Rg (unitPhaseRotate φ w) = meanSIR a_t Rg w :=
  meanSIR_smul_pos a_t Rg w (Complex.exp_ne_zero _)

/-- Global $U(1)$ phase rotation leaves `peakSIR` invariant. -/
theorem peakSIR_unitPhaseRotate {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (φ : ℝ) (w : Fin M → ℂ) :
    peakSIR a_t a G (unitPhaseRotate φ w) = peakSIR a_t a G w := by
  simp only [peakSIR_def, peakLeakage_def, norm_dotProduct_unitPhaseRotate]

/-- For every target steering vector $a_t$ and weight vector $w \in \mathbb{C}^M$, there exists a
global $U(1)$ phase rotation $\varphi \in \mathbb{R}$ aligning $a_t^H (e^{j\varphi} w)$ with the
non-negative real axis: $\mathrm{Im}(a_t^H (e^{j\varphi} w)) = 0$ and
$\mathrm{Re}(a_t^H (e^{j\varphi} w)) = |a_t^H w|$. -/
theorem exists_unitPhaseRotate_im_zero_and_re_eq_norm {M : ℕ} (a_t w : Fin M → ℂ) :
    ∃ φ : ℝ, (star a_t ⬝ᵥ unitPhaseRotate φ w).im = 0 ∧
      (star a_t ⬝ᵥ unitPhaseRotate φ w).re = ‖star a_t ⬝ᵥ w‖ := by
  let z : ℂ := star a_t ⬝ᵥ w
  refine ⟨-Complex.arg z, ?_⟩
  have hrot : star a_t ⬝ᵥ unitPhaseRotate (-Complex.arg z) w = (‖z‖ : ℂ) := by
    rw [unitPhaseRotate_def, dotProduct_smul, smul_eq_mul]
    calc
      Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z
        = Complex.exp (-(Complex.arg z * Complex.I)) *
            ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I z, Complex.ofReal_neg]
          ring_nf
      _ = (‖z‖ : ℂ) * (Complex.exp (-(Complex.arg z * Complex.I)) *
            Complex.exp (Complex.arg z * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z * Complex.I) +
            Complex.arg z * Complex.I) := by rw [← Complex.exp_add]
      _ = (‖z‖ : ℂ) := by simp
  rw [hrot, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, rfl⟩

/-! ### 2. Reference SOCP, Canonical Hard-Constrained SIP, and Scalarization Equivalence
(Section II-C) -/

/-- Feasibility predicate for the reference second-order cone program (SOCP):
$t_g \ge 0$, $\mathrm{Im}(a_t^H w) = 0$, $|a(q)^H w| \le t_g$ for all $q \in \mathcal{G}$, and
$\|w\|_2^2 \le P_{\mathrm{tot}}$. -/
@[expose]
def IsReferenceSOCPFeasible {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot : ℝ) (w : Fin M → ℂ) (t_g : ℝ) : Prop :=
  0 ≤ t_g ∧ (star a_t ⬝ᵥ w).im = 0 ∧ (∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ≤ t_g) ∧ vecNormSq w ≤ P_tot

theorem isReferenceSOCPFeasible_def {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot : ℝ) (w : Fin M → ℂ) (t_g : ℝ) :
    IsReferenceSOCPFeasible a_t a G P_tot w t_g =
      (0 ≤ t_g ∧ (star a_t ⬝ᵥ w).im = 0 ∧ (∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ≤ t_g) ∧
        vecNormSq w ≤ P_tot) := by
  rfl

@[grind =]
theorem isReferenceSOCPFeasible_iff {M : ℕ} {Q : Type*} {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {P_tot : ℝ} {w : Fin M → ℂ} {t_g : ℝ} :
    IsReferenceSOCPFeasible a_t a G P_tot w t_g ↔
      0 ≤ t_g ∧ (star a_t ⬝ᵥ w).im = 0 ∧ (∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ≤ t_g) ∧
        vecNormSq w ≤ P_tot := by
  rfl

/-- Objective function $\mathrm{Re}(a_t^H w) - \beta t_g$ of the reference SOCP with penalty
weight $\beta \in \mathbb{R}$. -/
@[expose]
def referenceSOCPObj {M : ℕ} (a_t : Fin M → ℂ) (β : ℝ) (w : Fin M → ℂ) (t_g : ℝ) : ℝ :=
  (star a_t ⬝ᵥ w).re - β * t_g

theorem referenceSOCPObj_def {M : ℕ} (a_t : Fin M → ℂ) (β : ℝ) (w : Fin M → ℂ) (t_g : ℝ) :
    referenceSOCPObj a_t β w t_g = (star a_t ⬝ᵥ w).re - β * t_g := by
  rfl

/-- Global optimality predicate for the reference SOCP maximizing
$\mathrm{Re}(a_t^H w) - \beta t_g$ over all feasible pairs $(w, t_g)$. -/
@[expose]
def IsReferenceSOCPOptimal {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot β : ℝ) (w_star : Fin M → ℂ) (t_star : ℝ) : Prop :=
  IsReferenceSOCPFeasible a_t a G P_tot w_star t_star ∧
    ∀ w t_g, IsReferenceSOCPFeasible a_t a G P_tot w t_g →
      referenceSOCPObj a_t β w t_g ≤ referenceSOCPObj a_t β w_star t_star

theorem isReferenceSOCPOptimal_def {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot β : ℝ) (w_star : Fin M → ℂ) (t_star : ℝ) :
    IsReferenceSOCPOptimal a_t a G P_tot β w_star t_star =
      (IsReferenceSOCPFeasible a_t a G P_tot w_star t_star ∧
        ∀ w t_g, IsReferenceSOCPFeasible a_t a G P_tot w t_g →
          referenceSOCPObj a_t β w t_g ≤ referenceSOCPObj a_t β w_star t_star) := by
  rfl

@[grind =]
theorem isReferenceSOCPOptimal_iff {M : ℕ} {Q : Type*} {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {P_tot β : ℝ} {w_star : Fin M → ℂ} {t_star : ℝ} :
    IsReferenceSOCPOptimal a_t a G P_tot β w_star t_star ↔
      IsReferenceSOCPFeasible a_t a G P_tot w_star t_star ∧
        ∀ w t_g, IsReferenceSOCPFeasible a_t a G P_tot w t_g →
          referenceSOCPObj a_t β w t_g ≤ referenceSOCPObj a_t β w_star t_star := by
  rfl

/-- Feasibility predicate for the canonical hard-constrained beamforming program:
$|a(q)^H w|^2 \le \tau$ for all $q \in \mathcal{G}$ and $\|w\|_2^2 \le P_{\mathrm{tot}}$. -/
@[expose]
def IsCanonicalBeamFeasible {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q)
    (τ P_tot : ℝ) (w : Fin M → ℂ) : Prop :=
  (∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ) ∧ vecNormSq w ≤ P_tot

theorem isCanonicalBeamFeasible_def {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q)
    (τ P_tot : ℝ) (w : Fin M → ℂ) :
    IsCanonicalBeamFeasible a G τ P_tot w =
      ((∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ) ∧ vecNormSq w ≤ P_tot) := by
  rfl

@[grind =]
theorem isCanonicalBeamFeasible_iff {M : ℕ} {Q : Type*} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} {w : Fin M → ℂ} :
    IsCanonicalBeamFeasible a G τ P_tot w ↔
      (∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ) ∧ vecNormSq w ≤ P_tot := by
  rfl

/-- Global optimality predicate for the canonical hard-constrained beamforming program maximizing
$\mathrm{Re}(a_t^H w)$ subject to $|a(q)^H w|^2 \le \tau$ ($\forall q \in \mathcal{G}$) and
$\|w\|_2^2 \le P_{\mathrm{tot}}$. -/
@[expose]
def IsCanonicalBeamOptimal {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (τ P_tot : ℝ) (w_star : Fin M → ℂ) : Prop :=
  IsCanonicalBeamFeasible a G τ P_tot w_star ∧
    ∀ w, IsCanonicalBeamFeasible a G τ P_tot w →
      (star a_t ⬝ᵥ w).re ≤ (star a_t ⬝ᵥ w_star).re

theorem isCanonicalBeamOptimal_def {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (τ P_tot : ℝ) (w_star : Fin M → ℂ) :
    IsCanonicalBeamOptimal a_t a G τ P_tot w_star =
      (IsCanonicalBeamFeasible a G τ P_tot w_star ∧
        ∀ w, IsCanonicalBeamFeasible a G τ P_tot w →
          (star a_t ⬝ᵥ w).re ≤ (star a_t ⬝ᵥ w_star).re) := by
  rfl

@[grind =]
theorem isCanonicalBeamOptimal_iff {M : ℕ} {Q : Type*} {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ}
    {G : Set Q} {τ P_tot : ℝ} {w_star : Fin M → ℂ} :
    IsCanonicalBeamOptimal a_t a G τ P_tot w_star ↔
      IsCanonicalBeamFeasible a G τ P_tot w_star ∧
        ∀ w, IsCanonicalBeamFeasible a G τ P_tot w →
          (star a_t ⬝ᵥ w).re ≤ (star a_t ⬝ᵥ w_star).re := by
  rfl

/-- Optimal primal value $J^\star = \sup\{\mathrm{Re}(a_t^H w) \mid w \text{ feasible}\}$ of the
canonical hard-constrained beamforming program. -/
noncomputable def canonicalBeamOptimalValue {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ)
    (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ) : ℝ :=
  sSup ((fun w ↦ (star a_t ⬝ᵥ w).re) '' {w | IsCanonicalBeamFeasible a G τ P_tot w})

theorem canonicalBeamOptimalValue_def {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ)
    (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ) :
    canonicalBeamOptimalValue a_t a G τ P_tot =
      sSup ((fun w ↦ (star a_t ⬝ᵥ w).re) '' {w | IsCanonicalBeamFeasible a G τ P_tot w}) := by
  rfl

private theorem continuous_vecNormSq_local {M : ℕ} :
    Continuous (vecNormSq : (Fin M → ℂ) → ℝ) := by
  have heq : (vecNormSq : (Fin M → ℂ) → ℝ) = fun w ↦ ∑ m : Fin M, ‖w m‖ ^ 2 :=
    funext vecNormSq_def
  rw [heq]
  fun_prop

/-- The feasible set `{w | IsCanonicalBeamFeasible a G τ P_tot w}` of the canonical
hard-constrained beamforming program is compact in $\mathbb{C}^M$. -/
theorem isCompact_canonicalBeamFeasibleSet {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ)
    (G : Set Q) (τ P_tot : ℝ) :
    IsCompact {w | IsCanonicalBeamFeasible a G τ P_tot w} := by
  by_cases hP : 0 ≤ P_tot
  · have hclosed_pow : IsClosed {w : Fin M → ℂ | vecNormSq w ≤ P_tot} :=
      isClosed_Iic.preimage continuous_vecNormSq_local
    have hclosed_leak : IsClosed {w : Fin M → ℂ | ∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ} := by
      have heq : {w : Fin M → ℂ | ∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ} =
          ⋂ q ∈ G, {w : Fin M → ℂ | ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ} := by
        ext w
        simp
      rw [heq]
      refine isClosed_biInter fun q _ ↦ isClosed_le ?_ continuous_const
      have hdot : Continuous fun w : Fin M → ℂ ↦ star (a q) ⬝ᵥ w := by
        simp_rw [dotProduct]
        fun_prop
      exact hdot.norm.pow 2
    have hclosed : IsClosed {w | IsCanonicalBeamFeasible a G τ P_tot w} := by
      have heq : {w | IsCanonicalBeamFeasible a G τ P_tot w} =
          {w | ∀ q ∈ G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ≤ τ} ∩ {w | vecNormSq w ≤ P_tot} := by
        ext w
        exact isCanonicalBeamFeasible_iff
      rw [heq]
      exact hclosed_leak.inter hclosed_pow
    refine (isCompact_closedBall (0 : Fin M → ℂ) (Real.sqrt P_tot)).of_isClosed_subset hclosed ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P_tot)]
    intro m
    have hm_sq : ‖w m‖ ^ 2 ≤ (Real.sqrt P_tot) ^ 2 := by
      rw [Real.sq_sqrt hP]
      have hle : ‖w m‖ ^ 2 ≤ vecNormSq w := by
        rw [vecNormSq_def]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) (Finset.mem_univ m)
      exact hle.trans hw.2
    exact (abs_le_of_sq_le_sq' hm_sq (Real.sqrt_nonneg P_tot)).2
  · have hempty : {w | IsCanonicalBeamFeasible a G τ P_tot w} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, isCanonicalBeamFeasible_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro _ hle
      exact hP ((vecNormSq_nonneg w).trans hle)
    rw [hempty]
    exact isCompact_empty

/-- Whenever the canonical feasible set is nonempty, the canonical hard-constrained beamforming
program attains its optimal value `canonicalBeamOptimalValue` at a feasible optimizer $w^\star$. -/
theorem exists_isCanonicalBeamOptimal {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ)
    {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    (hne : {w | IsCanonicalBeamFeasible a G τ P_tot w}.Nonempty) :
    ∃ w_star, IsCanonicalBeamOptimal a_t a G τ P_tot w_star := by
  have hcomp := isCompact_canonicalBeamFeasibleSet a G τ P_tot
  have hcont : Continuous fun w : Fin M → ℂ ↦ (star a_t ⬝ᵥ w).re := by
    have hdot : Continuous fun w : Fin M → ℂ ↦ star a_t ⬝ᵥ w := by
      simp_rw [dotProduct]
      fun_prop
    exact Complex.continuous_re.comp hdot
  obtain ⟨w_star, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨w_star, hw_mem, fun w hw ↦ isMaxOn_iff.mp hw_max w hw⟩

/-- Every global optimizer $w^\star$ of the canonical beamforming program achieves objective value
$\mathrm{Re}(a_t^H w^\star) = J^\star$. -/
theorem re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal {M : ℕ} {Q : Type*}
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ} {w_star : Fin M → ℂ}
    (hopt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) :
    (star a_t ⬝ᵥ w_star).re = canonicalBeamOptimalValue a_t a G τ P_tot := by
  rw [canonicalBeamOptimalValue_def]
  have hbdd : BddAbove ((fun w ↦ (star a_t ⬝ᵥ w).re) ''
      {w | IsCanonicalBeamFeasible a G τ P_tot w}) := by
    refine ⟨(star a_t ⬝ᵥ w_star).re, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hopt.2 w hw
  refine le_antisymm ?_ ?_
  · exact le_csSup hbdd ⟨w_star, hopt.1, rfl⟩
  · refine csSup_le ⟨(star a_t ⬝ᵥ w_star).re, ⟨w_star, hopt.1, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hopt.2 w hw

/-- Every optimizer $w^\star$ of the canonical hard-constrained beamforming program automatically
satisfies the phase-anchoring conditions $\mathrm{Im}(a_t^H w^\star) = 0$ and
$\mathrm{Re}(a_t^H w^\star) = |a_t^H w^\star|$. -/
theorem im_dotProduct_eq_zero_and_re_eq_norm_of_isCanonicalBeamOptimal {M : ℕ} {Q : Type*}
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ} {w_star : Fin M → ℂ}
    (hopt : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) :
    (star a_t ⬝ᵥ w_star).im = 0 ∧ (star a_t ⬝ᵥ w_star).re = ‖star a_t ⬝ᵥ w_star‖ := by
  obtain ⟨φ, _, hre_φ⟩ := exists_unitPhaseRotate_im_zero_and_re_eq_norm a_t w_star
  have hfeas_φ : IsCanonicalBeamFeasible a G τ P_tot (unitPhaseRotate φ w_star) := by
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · rw [norm_dotProduct_unitPhaseRotate]
      exact hopt.1.1 q hq
    · rw [vecNormSq_unitPhaseRotate]
      exact hopt.1.2
  have hle_re : ‖star a_t ⬝ᵥ w_star‖ ≤ (star a_t ⬝ᵥ w_star).re := by
    rw [← hre_φ]
    exact hopt.2 (unitPhaseRotate φ w_star) hfeas_φ
  have hre_eq : (star a_t ⬝ᵥ w_star).re = ‖star a_t ⬝ᵥ w_star‖ :=
    le_antisymm (Complex.re_le_norm (star a_t ⬝ᵥ w_star)) hle_re
  have him_zero : (star a_t ⬝ᵥ w_star).im = 0 := by
    have hnsq := Complex.normSq_apply (star a_t ⬝ᵥ w_star)
    rw [Complex.normSq_eq_norm_sq, hre_eq] at hnsq
    have him_sq : (star a_t ⬝ᵥ w_star).im ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp him_sq
  exact ⟨him_zero, hre_eq⟩

/-- Representation of the canonical hard-constrained beamforming program as an
`Optimization.SemiInfiniteProgram` minimizing $-\mathrm{Re}(a_t^H w)$ over the power ball
$\{w \mid \|w\|_2^2 \le P_{\mathrm{tot}}\}$ subject to $|a(q)^H w|^2 - \tau \le 0$ for all
$q \in \mathcal{G}$. -/
@[expose]
noncomputable def canonicalBeamSIP {M : ℕ} {Q : Type*} (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (τ P_tot : ℝ) : SemiInfiniteProgram (Fin M → ℂ) Q where
  baseSet := {w | vecNormSq w ≤ P_tot}
  indexSet := G
  obj := fun w ↦ -(star a_t ⬝ᵥ w).re
  constraint := fun w q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2 - τ

/-- Equivalence between `SemiInfiniteProgram.IsFeasible` for `canonicalBeamSIP` and
`IsCanonicalBeamFeasible`. -/
theorem isFeasible_canonicalBeamSIP_iff {M : ℕ} {Q : Type*} {a_t : Fin M → ℂ}
    {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ} {w : Fin M → ℂ} :
    (canonicalBeamSIP a_t a G τ P_tot).IsFeasible w ↔ IsCanonicalBeamFeasible a G τ P_tot w := by
  rw [SemiInfiniteProgram.isFeasible_iff, SemiInfiniteProgram.mem_feasibleSet_iff,
    isCanonicalBeamFeasible_iff, and_comm]
  refine and_congr (forall₂_congr fun _ _ ↦ sub_nonpos) Iff.rfl

/-- Equivalence between `SemiInfiniteProgram.IsOptimal` for `canonicalBeamSIP` and
`IsCanonicalBeamOptimal`. -/
theorem isOptimal_canonicalBeamSIP_iff {M : ℕ} {Q : Type*} {a_t : Fin M → ℂ}
    {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ} {w_star : Fin M → ℂ} :
    (canonicalBeamSIP a_t a G τ P_tot).IsOptimal w_star ↔
      IsCanonicalBeamOptimal a_t a G τ P_tot w_star := by
  rw [SemiInfiniteProgram.isOptimal_iff, ← SemiInfiniteProgram.isFeasible_iff,
    isFeasible_canonicalBeamSIP_iff, isCanonicalBeamOptimal_iff, isMinOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw' : w ∈ (canonicalBeamSIP a_t a G τ P_tot).feasibleSet :=
      SemiInfiniteProgram.isFeasible_iff.mp (isFeasible_canonicalBeamSIP_iff.mpr hw)
    exact neg_le_neg_iff.mp (h w hw')
  · have hw' : IsCanonicalBeamFeasible a G τ P_tot w :=
      isFeasible_canonicalBeamSIP_iff.mp (SemiInfiniteProgram.isFeasible_iff.mpr hw)
    exact neg_le_neg (h w hw')

/-- Weighted-sum to $\varepsilon$-constraint scalarization correspondence: if $(w^\star, t^\star)$
is optimal for the reference SOCP with penalty $\beta$, then $w^\star$ is optimal for the canonical
hard-constrained program with threshold $\tau = (t^\star)^2$. -/
theorem isCanonicalBeamOptimal_of_isReferenceSOCPOptimal {M : ℕ} {Q : Type*}
    {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {P_tot β : ℝ}
    {w_star : Fin M → ℂ} {t_star : ℝ}
    (hopt : IsReferenceSOCPOptimal a_t a G P_tot β w_star t_star) :
    IsCanonicalBeamOptimal a_t a G (t_star ^ 2) P_tot w_star := by
  rcases hopt with ⟨⟨ht_star, _, hleak_star, hpow_star⟩, hmax⟩
  refine ⟨⟨fun q hq ↦ ?_, hpow_star⟩, fun w ⟨hleak, hpow⟩ ↦ ?_⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) (hleak_star q hq) 2
  · obtain ⟨φ, him_φ, hre_φ⟩ := exists_unitPhaseRotate_im_zero_and_re_eq_norm a_t w
    have hfeas_φ : IsReferenceSOCPFeasible a_t a G P_tot (unitPhaseRotate φ w) t_star := by
      refine ⟨ht_star, him_φ, fun q hq ↦ ?_, ?_⟩
      · rw [norm_dotProduct_unitPhaseRotate]
        exact nonneg_le_nonneg_of_sq_le_sq ht_star (by simpa [sq] using hleak q hq)
      · rw [vecNormSq_unitPhaseRotate]
        exact hpow
    have hobj := hmax (unitPhaseRotate φ w) t_star hfeas_φ
    simp only [referenceSOCPObj_def, sub_le_sub_iff_right] at hobj
    exact (Complex.re_le_norm (star a_t ⬝ᵥ w)).trans (hre_φ.symm.trans_le hobj)

end Papers.arxiv_2607_10764
