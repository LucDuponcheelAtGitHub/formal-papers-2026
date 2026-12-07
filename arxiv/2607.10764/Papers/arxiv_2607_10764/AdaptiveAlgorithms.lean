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

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.LocalReduction
public import Papers.arxiv_2607_10764.MetricsProgram

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Adaptive Dual-Specialized Beamforming Algorithms: MVDR, LCMV, and Cutting-Plane SOCP

This module formalizes Sections IV-A through IV-D and Section V-D of
`arXiv:2607.10764v1` under standard Lean axioms.

## Main declarations

- MVDR: `mvdrWeight`, `mvdrWeight_ne_zero`, `meanSIR_mvdrWeight`, `meanSIR_le_meanSIR_mvdrWeight`,
  `sampleCovarianceMatrix`, `posSemidef_sampleCovarianceMatrix`, `diagonallyLoadedCovariance`,
  `posDef_diagonallyLoadedCovariance`, `powerNormalizedWeight`, `vecNormSq_powerNormalizedWeight`,
  `meanSIR_powerNormalizedWeight`.
- LCMV & penalty limit: `lcmvWeight`, `lcmvResponseVec`, `lcmvConstraintMatrix`, `lcmvNullMatrix`,
  `conjTranspose_mulVec_lcmvWeight`, `quadForm_lcmvWeight_le_of_constraint`,
  `eq_lcmvWeight_of_constraint_and_quadForm_eq`, `atomicPenalizedCovariance`,
  `atomicPenalizedBeamformer`, `tendsto_atomicPenalizedBeamformer`,
  `tendsto_uniformAtomicPenalizedBeamformer`, `lcmv_target_collapse_of_correlated_null`.
- Cutting-plane SOCP (canonical SIP): `IsCuttingPlaneBeamSeq`,
  `isCuttingPlaneBeamSeq_iff_isLocalReductionSeq`, `cuttingPlaneValue`,
  `cuttingPlaneValue_antitone`, `canonicalBeamOptimalValue_le_cuttingPlaneValue`,
  `tendsto_cuttingPlaneValue`, `exists_finite_eps_termination_cuttingPlane`.
- Cutting-plane SOCP (soft-penalty reference SOCP): `referenceSOCPOptimalValue`,
  `IsCuttingPlaneSOCPSeq`, `cuttingPlaneSOCPValue`, `exists_isReferenceSOCPOptimal`,
  `isCuttingPlaneSOCPSeq_iff_isLocalReductionSeq`, `cuttingPlaneSOCPValue_antitone`,
  `referenceSOCPOptimalValue_le_cuttingPlaneSOCPValue`, `exists_isCuttingPlaneSOCPSeq`,
  `tendsto_cuttingPlaneSOCPValue`, `exists_finite_eps_termination_cuttingPlaneSOCP`.

## Source correspondence

- Section IV-B / Algorithm 1 (lines 2539–2575): MVDR declarations.
- Section IV-C / Algorithm 2 and Remark 7 (lines 2577–2606; Section V-D, lines 2981–2991):
  LCMV and target-collapse declarations.
- Section IV-D / Algorithm 3 and Proposition 6 (lines 2634–2707): canonical SIP and soft-penalty
  reference SOCP cutting-plane convergence declarations.

## Formalization Notes

Formalizes cutting-plane monotonicity, asymptotic value convergence, and finite
$\varepsilon$-termination both for the v1 canonical hard-constrained SIP (`IsCuttingPlaneBeamSeq`)
and for the soft-penalty reference SOCP (`IsCuttingPlaneSOCPSeq`).
-/

public section

namespace Papers.arxiv_2607_10764

open Filter Matrix PaperLib.Optimization Set
open scoped ComplexConjugate ComplexOrder Topology

/-! ### 1. MVDR: Unconstrained Mean-SIR Optimum (Section IV-B) -/

section MVDR

variable {N M : ℕ}

/-- Closed-form MVDR weight $w_{\mathrm{MVDR}} = R_g^{-1} a_t \in \mathbb{C}^M$. -/
noncomputable def mvdrWeight (Rg : Matrix (Fin M) (Fin M) ℂ) (a_t : Fin M → ℂ) : Fin M → ℂ :=
  Rg⁻¹ *ᵥ a_t
theorem mvdrWeight_def (Rg : Matrix (Fin M) (Fin M) ℂ) (a_t : Fin M → ℂ) :
    mvdrWeight Rg a_t = Rg⁻¹ *ᵥ a_t := by rfl

private theorem mulVec_inv_mulVec_of_posDef {Rg : Matrix (Fin M) (Fin M) ℂ}
    (hRg : Rg.PosDef) (v : Fin M → ℂ) : Rg *ᵥ (Rg⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv Rg ((isUnit_iff_isUnit_det Rg).mp hRg.isUnit), one_mulVec]
private theorem inv_mulVec_mulVec_of_posDef {Rg : Matrix (Fin M) (Fin M) ℂ}
    (hRg : Rg.PosDef) (v : Fin M → ℂ) : Rg⁻¹ *ᵥ (Rg *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul Rg ((isUnit_iff_isUnit_det Rg).mp hRg.isUnit), one_mulVec]
private theorem star_star_dotProduct (x y : Fin M → ℂ) :
    star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by simp [dotProduct, mul_comm]
private theorem star_dotProduct_conjTranspose_mulVec {K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ)
    (x : Fin K → ℂ) (y : Fin M → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, star_mulVec]
private theorem star_dotProduct_mulVec_of_isHermitian {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (u v : Fin M → ℂ) :
    star (star v ⬝ᵥ (A *ᵥ u)) = star u ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec]; nth_rw 1 [← hA.eq]; rw [← star_mulVec A v, star_star_dotProduct]
private theorem quadForm_eq_ofReal_re_of_isHermitian {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (v : Fin M → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = ((star v ⬝ᵥ (A *ᵥ v)).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_dotProduct_mulVec_of_isHermitian hA v v)).symm
private theorem re_quadForm_pos_of_posDef {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) {v : Fin M → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (A *ᵥ v)).re :=
  (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hv)).1

private theorem norm_dotProduct_sq_le_quadForm_inv_mul_quadForm {Rg : Matrix (Fin M) (Fin M) ℂ}
    (hRg : Rg.PosDef) (d w : Fin M → ℂ) :
    ‖star d ⬝ᵥ w‖ ^ 2 ≤ (star d ⬝ᵥ (Rg⁻¹ *ᵥ d)).re * (star w ⬝ᵥ (Rg *ᵥ w)).re := by
  by_cases hd : d = 0
  · subst hd; simp
  · let v := Rg⁻¹ *ᵥ d; let A : ℝ := (star d ⬝ᵥ v).re; let z : ℂ := star d ⬝ᵥ w
    have hA_pos : 0 < A := re_quadForm_pos_of_posDef hRg.inv hd
    have hRg_v : Rg *ᵥ v = d := mulVec_inv_mulVec_of_posDef hRg d
    have hA_eq : star v ⬝ᵥ (Rg *ᵥ v) = (A : ℂ) := by
      rw [hRg_v, ← star_star_dotProduct d v]
      change star (star d ⬝ᵥ (Rg⁻¹ *ᵥ d)) = ((star d ⬝ᵥ (Rg⁻¹ *ᵥ d)).re : ℂ)
      rw [star_dotProduct_mulVec_of_isHermitian hRg.inv.isHermitian d d]
      exact quadForm_eq_ofReal_re_of_isHermitian hRg.inv.isHermitian d
    have hwv : star w ⬝ᵥ (Rg *ᵥ v) = star z := by rw [hRg_v, star_star_dotProduct]
    have hvw : star v ⬝ᵥ (Rg *ᵥ w) = z := by
      have hconj := star_dotProduct_mulVec_of_isHermitian hRg.isHermitian v w
      rw [hwv, star_star] at hconj; exact hconj.symm
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hstarA : star (A : ℂ) = (A : ℂ) := Complex.conj_ofReal A
    have hnonneg : 0 ≤ (star ((A : ℂ) • w - z • v) ⬝ᵥ (Rg *ᵥ ((A : ℂ) • w - z • v))).re :=
      (RCLike.nonneg_iff.mp (hRg.posSemidef.dotProduct_mulVec_nonneg ((A : ℂ) • w - z • v))).1
    have hexp : star ((A : ℂ) • w - z • v) ⬝ᵥ (Rg *ᵥ ((A : ℂ) • w - z • v)) =
        ((A : ℂ) ^ 2) * (star w ⬝ᵥ (Rg *ᵥ w)) - (A : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hvw, hwv, hA_eq, hstarA]
      linear_combination -(A : ℂ) * hzz
    rw [hexp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re] at hnonneg
    nlinarith

/-- `mvdrWeight Rg a_t` is non-zero whenever $R_g$ is positive definite and $a_t \neq 0$. -/
theorem mvdrWeight_ne_zero {Rg : Matrix (Fin M) (Fin M) ℂ} (hRg : Rg.PosDef)
    {a_t : Fin M → ℂ} (ha_t : a_t ≠ 0) : mvdrWeight Rg a_t ≠ 0 := by
  rw [mvdrWeight_def]; intro h0
  have ha := mulVec_inv_mulVec_of_posDef hRg a_t; rw [h0, mulVec_zero] at ha; exact ha_t ha.symm

/-- `mvdrWeight Rg a_t` attains $\mathrm{SIR}_{\mathrm{mean}}(w_{\mathrm{MVDR}}) =
\mathrm{Re}(a_t^H R_g^{-1} a_t)$ whenever $R_g$ is positive definite and $a_t \neq 0$. -/
theorem meanSIR_mvdrWeight {Rg : Matrix (Fin M) (Fin M) ℂ} (hRg : Rg.PosDef)
    {a_t : Fin M → ℂ} (ha_t : a_t ≠ 0) :
    meanSIR a_t Rg (mvdrWeight Rg a_t) = (star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t)).re := by
  rw [meanSIR_def, mvdrWeight_def]
  have hpos : 0 < (star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t)).re := re_quadForm_pos_of_posDef hRg.inv ha_t
  have hnum_eq := quadForm_eq_ofReal_re_of_isHermitian hRg.inv.isHermitian a_t
  have hden_eq : star (Rg⁻¹ *ᵥ a_t) ⬝ᵥ (Rg *ᵥ (Rg⁻¹ *ᵥ a_t)) = star a_t ⬝ᵥ (Rg⁻¹ *ᵥ a_t) := by
    rw [mulVec_inv_mulVec_of_posDef hRg a_t, ← star_star_dotProduct a_t (Rg⁻¹ *ᵥ a_t),
      star_dotProduct_mulVec_of_isHermitian hRg.inv.isHermitian a_t a_t]
  rw [hden_eq, hnum_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re, sq,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Global unconstrained mean-SIR optimality of `mvdrWeight`: $\mathrm{SIR}_{\mathrm{mean}}(w) \le
\mathrm{SIR}_{\mathrm{mean}}(w_{\mathrm{MVDR}})$ for every $w \in \mathbb{C}^M$. -/
theorem meanSIR_le_meanSIR_mvdrWeight {Rg : Matrix (Fin M) (Fin M) ℂ} (hRg : Rg.PosDef)
    {a_t : Fin M → ℂ} (ha_t : a_t ≠ 0) (w : Fin M → ℂ) :
    meanSIR a_t Rg w ≤ meanSIR a_t Rg (mvdrWeight Rg a_t) := by
  rw [meanSIR_mvdrWeight hRg ha_t, meanSIR_def]
  by_cases hw : (star w ⬝ᵥ (Rg *ᵥ w)).re ≤ 0
  · rw [le_antisymm hw (RCLike.nonneg_iff.mp (hRg.posSemidef.dotProduct_mulVec_nonneg w)).1,
      div_zero]
    exact (RCLike.nonneg_iff.mp (hRg.inv.posSemidef.dotProduct_mulVec_nonneg a_t)).1
  · push Not at hw
    exact (div_le_iff₀ hw).mpr (norm_dotProduct_sq_le_quadForm_inv_mul_quadForm hRg a_t w)

/-- Empirical sample covariance $\hat{R}_g = N^{-1} A_g^H A_g \in \mathbb{C}^{M \times M}$. -/
noncomputable def sampleCovarianceMatrix (A_g : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ := ((N : ℝ)⁻¹ : ℂ) • (A_gᴴ * A_g)
theorem sampleCovarianceMatrix_def (A_g : Matrix (Fin N) (Fin M) ℂ) :
    sampleCovarianceMatrix A_g = ((N : ℝ)⁻¹ : ℂ) • (A_gᴴ * A_g) := by rfl

/-- `sampleCovarianceMatrix A_g` is positive semidefinite. -/
theorem posSemidef_sampleCovarianceMatrix (A_g : Matrix (Fin N) (Fin M) ℂ) :
    (sampleCovarianceMatrix A_g).PosSemidef := by
  rw [sampleCovarianceMatrix_def, show (((N : ℝ)⁻¹ : ℂ) • (A_gᴴ * A_g)) =
    ((N : ℝ)⁻¹ : ℝ) • (A_gᴴ * A_g) by ext i j; simp [Complex.real_smul]]
  exact (posSemidef_conjTranspose_mul_self A_g).smul (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- `sampleCovarianceMatrix A_g` is Hermitian. -/
theorem isHermitian_sampleCovarianceMatrix (A_g : Matrix (Fin N) (Fin M) ℂ) :
    (sampleCovarianceMatrix A_g).IsHermitian :=
  (posSemidef_sampleCovarianceMatrix A_g).isHermitian

/-- Diagonally loaded covariance
$R_g + (\varepsilon\, \mathrm{Re}(\mathrm{tr}(R_g)) / M) I_M \in \mathbb{C}^{M \times M}$. -/
noncomputable def diagonallyLoadedCovariance (Rg : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    Matrix (Fin M) (Fin M) ℂ := Rg + ((ε * (Rg.trace).re / (M : ℝ)) : ℂ) • 1
theorem diagonallyLoadedCovariance_def (Rg : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    diagonallyLoadedCovariance Rg ε = Rg + ((ε * (Rg.trace).re / (M : ℝ)) : ℂ) • 1 := by rfl

/-- Strict positive definiteness of `diagonallyLoadedCovariance Rg ε` when $M > 0$, $R_g$ is
positive semidefinite with $\mathrm{Re}(\mathrm{tr}(R_g)) > 0$, and $\varepsilon > 0$. -/
theorem posDef_diagonallyLoadedCovariance [NeZero M] {Rg : Matrix (Fin M) (Fin M) ℂ} {ε : ℝ}
    (hRg : Rg.PosSemidef) (htr : 0 < (Rg.trace).re) (hε : 0 < ε) :
    (diagonallyLoadedCovariance Rg ε).PosDef := by
  rw [diagonallyLoadedCovariance_def]
  have hc : 0 < ε * (Rg.trace).re / (M : ℝ) :=
    div_pos (mul_pos hε htr) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  rw [show (((ε * (Rg.trace).re / (M : ℝ)) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      (ε * (Rg.trace).re / (M : ℝ)) • 1 by ext i j; simp [Complex.real_smul],
    Matrix.posDef_iff_dotProduct_mulVec]
  have hOne := (PosDef.one (n := Fin M) (R := ℂ)).smul hc
  refine ⟨hRg.isHermitian.add hOne.isHermitian, fun x hx ↦ ?_⟩
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hRg.dotProduct_mulVec_nonneg x) (hOne.dotProduct_mulVec_pos hx)

/-- Transmit-power normalization $w \mapsto \sqrt{P_{\mathrm{tot}} / \|w\|_2^2}\, w$. -/
noncomputable def powerNormalizedWeight (P_tot : ℝ) (w : Fin M → ℂ) : Fin M → ℂ :=
  (Real.sqrt (P_tot / vecNormSq w) : ℂ) • w
theorem powerNormalizedWeight_def (P_tot : ℝ) (w : Fin M → ℂ) :
    powerNormalizedWeight P_tot w = (Real.sqrt (P_tot / vecNormSq w) : ℂ) • w := by rfl

/-- `powerNormalizedWeight P_tot w` has squared $\ell_2$ norm $P_{\mathrm{tot}}$ whenever
$P_{\mathrm{tot}} \ge 0$ and $w \neq 0$. -/
theorem vecNormSq_powerNormalizedWeight {P_tot : ℝ} (hP : 0 ≤ P_tot) {w : Fin M → ℂ}
    (hw : w ≠ 0) : vecNormSq (powerNormalizedWeight P_tot w) = P_tot := by
  have hpos : 0 < vecNormSq w := vecNormSq_pos_iff.mpr hw
  rw [powerNormalizedWeight_def, vecNormSq_def]
  have hsum : (∑ m : Fin M, ‖((Real.sqrt (P_tot / vecNormSq w) : ℂ) • w) m‖ ^ 2) =
      Real.sqrt (P_tot / vecNormSq w) ^ 2 * vecNormSq w := by
    rw [vecNormSq_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [hsum, Real.sq_sqrt (div_nonneg hP hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Transmit-power normalization preserves `meanSIR` when $P_{\mathrm{tot}} > 0$ and $w \neq 0$. -/
theorem meanSIR_powerNormalizedWeight (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    {P_tot : ℝ} (hP : 0 < P_tot) {w : Fin M → ℂ} (hw : w ≠ 0) :
    meanSIR a_t Rg (powerNormalizedWeight P_tot w) = meanSIR a_t Rg w :=
  meanSIR_smul_pos a_t Rg w
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hP (vecNormSq_pos_iff.mpr hw))).ne')

end MVDR

/-! ### 2. LCMV: Discrete Atomic Measure, Penalty Limit, and Geometric Degeneracy (Section IV-C) -/

section LCMV

variable {M K : ℕ} {Q : Type*}

/-- Linearly constrained minimum-variance (LCMV / Frost) weight vector
$w_{\mathrm{LCMV}} = R_g^{-1} C (C^H R_g^{-1} C)^{-1} f \in \mathbb{C}^M$. -/
noncomputable def lcmvWeight (Rg : Matrix (Fin M) (Fin M) ℂ)
    (C : Matrix (Fin M) (Fin K) ℂ) (f : Fin K → ℂ) : Fin M → ℂ :=
  Rg⁻¹ *ᵥ (C *ᵥ ((Cᴴ * Rg⁻¹ * C)⁻¹ *ᵥ f))
theorem lcmvWeight_def (Rg : Matrix (Fin M) (Fin M) ℂ) (C : Matrix (Fin M) (Fin K) ℂ)
    (f : Fin K → ℂ) : lcmvWeight Rg C f = Rg⁻¹ *ᵥ (C *ᵥ ((Cᴴ * Rg⁻¹ * C)⁻¹ *ᵥ f)) := by rfl

/-- Canonical LCMV response vector $f = [1, 0, \dots, 0]^T \in \mathbb{C}^{K+1}$. -/
def lcmvResponseVec (K : ℕ) : Fin (K + 1) → ℂ := Fin.cases 1 (fun _ ↦ 0)
theorem lcmvResponseVec_def (K : ℕ) : lcmvResponseVec K = Fin.cases 1 (fun _ ↦ 0) := by rfl
@[simp, grind =] theorem lcmvResponseVec_zero (K : ℕ) : lcmvResponseVec K 0 = 1 := by rfl
@[simp, grind =] theorem lcmvResponseVec_succ (i : Fin K) : lcmvResponseVec K i.succ = 0 := by rfl

/-- LCMV constraint matrix $C = [a_t, a(q_1), \dots, a(q_K)] \in \mathbb{C}^{M \times (K+1)}$. -/
def lcmvConstraintMatrix (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (q_atom : Fin K → Q) : Matrix (Fin M) (Fin (K + 1)) ℂ :=
  Matrix.of fun m j ↦ Fin.cases (a_t m) (fun i ↦ a (q_atom i) m) j
theorem lcmvConstraintMatrix_def (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) :
    lcmvConstraintMatrix a_t a q_atom =
      Matrix.of fun m j ↦ Fin.cases (a_t m) (fun i ↦ a (q_atom i) m) j := by rfl
@[simp, grind =]
theorem lcmvConstraintMatrix_apply_zero (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (q_atom : Fin K → Q) (m : Fin M) : lcmvConstraintMatrix a_t a q_atom m 0 = a_t m := by rfl
@[simp, grind =]
theorem lcmvConstraintMatrix_apply_succ (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (q_atom : Fin K → Q) (m : Fin M) (i : Fin K) :
    lcmvConstraintMatrix a_t a q_atom m i.succ = a (q_atom i) m := by rfl

/-- Null-atom steering matrix $B = [a(q_1), \dots, a(q_K)] \in \mathbb{C}^{M \times K}$. -/
def lcmvNullMatrix (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m i ↦ a (q_atom i) m
theorem lcmvNullMatrix_def (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) :
    lcmvNullMatrix a q_atom = Matrix.of fun m i ↦ a (q_atom i) m := by rfl
@[simp, grind =]
theorem lcmvNullMatrix_apply (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (m : Fin M) (i : Fin K) :
    lcmvNullMatrix a q_atom m i = a (q_atom i) m := by rfl

/-- The Gram product $B B^H$ of `lcmvNullMatrix a q_atom` equals $\sum_{i=1}^K a(q_i) a(q_i)^H$. -/
theorem lcmvNullMatrix_mul_conjTranspose (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) :
    lcmvNullMatrix a q_atom * (lcmvNullMatrix a q_atom)ᴴ =
      ∑ i : Fin K, steeringOuterProd (a (q_atom i)) := by
  ext m n; simp [Matrix.mul_apply, Matrix.sum_apply]

/-- Atomic-penalized dual covariance matrix
$R_g(\mu) = R_g + \sum_{i=1}^K \mu_i\, a(q_i) a(q_i)^H \in \mathbb{C}^{M \times M}$. -/
noncomputable def atomicPenalizedCovariance (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (μ : Fin K → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Rg + ∑ i : Fin K, (μ i : ℂ) • steeringOuterProd (a (q_atom i))
theorem atomicPenalizedCovariance_def (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (μ : Fin K → ℝ) :
    atomicPenalizedCovariance Rg a q_atom μ =
      Rg + ∑ i : Fin K, (μ i : ℂ) • steeringOuterProd (a (q_atom i)) := by rfl

/-- Target-normalized dual beamformer
$w_{\mathrm{pen}}(\mu) = (a_t^H R_g(\mu)^{-1} a_t)^{-1} R_g(\mu)^{-1} a_t \in \mathbb{C}^M$. -/
noncomputable def atomicPenalizedBeamformer (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (μ : Fin K → ℝ) : Fin M → ℂ :=
  (star a_t ⬝ᵥ ((atomicPenalizedCovariance Rg a q_atom μ)⁻¹ *ᵥ a_t))⁻¹ •
    ((atomicPenalizedCovariance Rg a q_atom μ)⁻¹ *ᵥ a_t)
theorem atomicPenalizedBeamformer_def (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (μ : Fin K → ℝ) :
    atomicPenalizedBeamformer Rg a_t a q_atom μ =
      (star a_t ⬝ᵥ ((atomicPenalizedCovariance Rg a q_atom μ)⁻¹ *ᵥ a_t))⁻¹ •
        ((atomicPenalizedCovariance Rg a q_atom μ)⁻¹ *ᵥ a_t) := by rfl

section LCMVProps

variable {Rg : Matrix (Fin M) (Fin M) ℂ} {C : Matrix (Fin M) (Fin K) ℂ}
variable {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {q_atom : Fin K → Q}

/-- `lcmvWeight Rg C f` satisfies $C^H w_{\mathrm{LCMV}} = f$ whenever $C^H R_g^{-1} C$ is positive
definite. -/
theorem conjTranspose_mulVec_lcmvWeight (hGram : (Cᴴ * Rg⁻¹ * C).PosDef) (f : Fin K → ℂ) :
    Cᴴ *ᵥ lcmvWeight Rg C f = f := by
  rw [lcmvWeight_def, mulVec_mulVec, mulVec_mulVec]; exact mulVec_inv_mulVec_of_posDef hGram f

/-- Distortionless target response $a_t^H w_{\mathrm{LCMV}} = 1$ under canonical LCMV constraints.
-/
theorem dotProduct_lcmvConstraintMatrix_lcmvWeight_target
    (hGram : ((lcmvConstraintMatrix a_t a q_atom)ᴴ * Rg⁻¹ *
      lcmvConstraintMatrix a_t a q_atom).PosDef) :
    star a_t ⬝ᵥ lcmvWeight Rg (lcmvConstraintMatrix a_t a q_atom) (lcmvResponseVec K) = 1 := by
  have h := congrFun (conjTranspose_mulVec_lcmvWeight hGram (lcmvResponseVec K)) 0
  rw [lcmvResponseVec_zero] at h; rw [← h, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Exact hard nulls $a(q_i)^H w_{\mathrm{LCMV}} = 0$ at every constraint atom $q_i$. -/
theorem dotProduct_lcmvConstraintMatrix_lcmvWeight_null
    (hGram : ((lcmvConstraintMatrix a_t a q_atom)ᴴ * Rg⁻¹ *
      lcmvConstraintMatrix a_t a q_atom).PosDef) (i : Fin K) :
    star (a (q_atom i)) ⬝ᵥ
      lcmvWeight Rg (lcmvConstraintMatrix a_t a q_atom) (lcmvResponseVec K) = 0 := by
  have h := congrFun (conjTranspose_mulVec_lcmvWeight hGram (lcmvResponseVec K)) i.succ
  rw [lcmvResponseVec_succ] at h; rw [← h, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem dotProduct_mulVec_lcmvWeight_of_constraint (hRg : Rg.PosDef) {f : Fin K → ℂ}
    {w : Fin M → ℂ} (hw : Cᴴ *ᵥ w = f) :
    star w ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f) = star f ⬝ᵥ ((Cᴴ * Rg⁻¹ * C)⁻¹ *ᵥ f) := by
  rw [lcmvWeight_def, mulVec_inv_mulVec_of_posDef hRg, ← hw,
    ← star_dotProduct_conjTranspose_mulVec Cᴴ w, conjTranspose_conjTranspose]

/-- Output interference variance $w_{\mathrm{LCMV}}^H R_g w_{\mathrm{LCMV}} =
f^H (C^H R_g^{-1} C)^{-1} f$ whenever $R_g$ and $C^H R_g^{-1} C$ are positive definite. -/
theorem quadForm_lcmvWeight_eq (hRg : Rg.PosDef) (hGram : (Cᴴ * Rg⁻¹ * C).PosDef) (f : Fin K → ℂ) :
    star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f) = star f ⬝ᵥ ((Cᴴ * Rg⁻¹ * C)⁻¹ *ᵥ f) :=
  dotProduct_mulVec_lcmvWeight_of_constraint hRg (conjTranspose_mulVec_lcmvWeight hGram f)

private theorem quadForm_sub_lcmvWeight_eq (hRg : Rg.PosDef) (hGram : (Cᴴ * Rg⁻¹ * C).PosDef)
    {f : Fin K → ℂ} {w : Fin M → ℂ} (hw : Cᴴ *ᵥ w = f) :
    star (w - lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ (w - lcmvWeight Rg C f)) =
      star w ⬝ᵥ (Rg *ᵥ w) - star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f) := by
  have hwL : Cᴴ *ᵥ lcmvWeight Rg C f = f := conjTranspose_mulVec_lcmvWeight hGram f
  have h1 : star w ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f) =
      star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f) := by
    rw [dotProduct_mulVec_lcmvWeight_of_constraint hRg hw,
      dotProduct_mulVec_lcmvWeight_of_constraint hRg hwL]
  have h2 : star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ w) =
      star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f) := by
    have hconj := star_dotProduct_mulVec_of_isHermitian hRg.isHermitian (lcmvWeight Rg C f) w
    rw [h1, star_dotProduct_mulVec_of_isHermitian hRg.isHermitian] at hconj; exact hconj.symm
  simp only [star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, h1, h2]; ring

/-- Minimum-variance optimality of LCMV: among all $w \in \mathbb{C}^M$ satisfying $C^H w = f$,
`lcmvWeight Rg C f` minimizes $\mathrm{Re}(w^H R_g w)$. -/
theorem quadForm_lcmvWeight_le_of_constraint (hRg : Rg.PosDef) (hGram : (Cᴴ * Rg⁻¹ * C).PosDef)
    {f : Fin K → ℂ} {w : Fin M → ℂ} (hw : Cᴴ *ᵥ w = f) :
    (star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f)).re ≤ (star w ⬝ᵥ (Rg *ᵥ w)).re := by
  have h : 0 ≤ (star (w - lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ (w - lcmvWeight Rg C f))).re :=
    (RCLike.nonneg_iff.mp (hRg.posSemidef.dotProduct_mulVec_nonneg (w - lcmvWeight Rg C f))).1
  rw [quadForm_sub_lcmvWeight_eq hRg hGram hw, Complex.sub_re] at h; linarith

/-- Uniqueness of the LCMV minimizer: if $C^H w = f$ and $\mathrm{Re}(w^H R_g w) =
\mathrm{Re}(w_{\mathrm{LCMV}}^H R_g w_{\mathrm{LCMV}})$, then $w = w_{\mathrm{LCMV}}$. -/
theorem eq_lcmvWeight_of_constraint_and_quadForm_eq (hRg : Rg.PosDef)
    (hGram : (Cᴴ * Rg⁻¹ * C).PosDef) {f : Fin K → ℂ} {w : Fin M → ℂ} (hw : Cᴴ *ᵥ w = f)
    (hquad : (star w ⬝ᵥ (Rg *ᵥ w)).re =
      (star (lcmvWeight Rg C f) ⬝ᵥ (Rg *ᵥ lcmvWeight Rg C f)).re) :
    w = lcmvWeight Rg C f := by
  by_contra hne
  have hpos := re_quadForm_pos_of_posDef hRg (sub_ne_zero.mpr hne)
  rw [quadForm_sub_lcmvWeight_eq hRg hGram hw, Complex.sub_re, hquad, sub_self] at hpos
  exact lt_irrefl 0 hpos

/-- Under uniform penalty $\mu_i = t$, `atomicPenalizedCovariance` equals $R_g + t\, B B^H$. -/
theorem atomicPenalizedCovariance_const (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (t : ℝ) :
    atomicPenalizedCovariance Rg a q_atom (fun _ ↦ t) =
      Rg + (t : ℂ) • (lcmvNullMatrix a q_atom * (lcmvNullMatrix a q_atom)ᴴ) := by
  rw [atomicPenalizedCovariance_def, lcmvNullMatrix_mul_conjTranspose, Finset.smul_sum]

private theorem atomicPenalizedCovariance_eq_add_mul_diagonal (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a : Q → Fin M → ℂ) (q_atom : Fin K → Q) (μ : Fin K → ℝ) :
    atomicPenalizedCovariance Rg a q_atom μ = Rg + lcmvNullMatrix a q_atom *
      Matrix.diagonal (fun i ↦ (μ i : ℂ)) * (lcmvNullMatrix a q_atom)ᴴ := by
  rw [atomicPenalizedCovariance_def]; ext m n
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, steeringOuterProd_apply,
    smul_eq_mul, Matrix.mul_apply, diagonal_apply, lcmvNullMatrix_apply, conjTranspose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact congrArg (Rg m n + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem inv_eq_of_mul_eq_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A * B = 1) :
    A⁻¹ = B := by
  have hdet : IsUnit A.det := IsUnit.of_mul_eq_one B.det (by rw [← det_mul, h, det_one])
  rw [← mul_one A⁻¹, ← h, ← Matrix.mul_assoc, nonsing_inv_mul A hdet, one_mul]

private theorem posDef_nullGram_of_posDef_lcmvGram (hRg : Rg.PosDef)
    (hGram : ((lcmvConstraintMatrix a_t a q_atom)ᴴ * Rg⁻¹ *
      lcmvConstraintMatrix a_t a q_atom).PosDef) :
    ((lcmvNullMatrix a q_atom)ᴴ * Rg⁻¹ * lcmvNullMatrix a q_atom).PosDef := by
  let B := lcmvNullMatrix a q_atom; let C := lcmvConstraintMatrix a_t a q_atom
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hRg.inv.isHermitian.eq, Matrix.mul_assoc], fun u hu ↦ ?_⟩
  let v : Fin (K + 1) → ℂ := Fin.cases 0 u
  have hv_ne : v ≠ 0 := fun hv0 ↦ hu (funext fun i ↦ congrFun hv0 i.succ)
  have hCv : C *ᵥ v = B *ᵥ u := by ext m; simp [v, C, B, mulVec, dotProduct, Fin.sum_univ_succ]
  have hB : (Bᴴ * Rg⁻¹ * B) *ᵥ u = Bᴴ *ᵥ (Rg⁻¹ *ᵥ (B *ᵥ u)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hC : (Cᴴ * Rg⁻¹ * C) *ᵥ v = Cᴴ *ᵥ (Rg⁻¹ *ᵥ (C *ᵥ v)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hB, star_dotProduct_conjTranspose_mulVec B, ← hCv,
    ← star_dotProduct_conjTranspose_mulVec C, ← hC]
  exact hGram.dotProduct_mulVec_pos hv_ne

private theorem posSemidef_diagonal_ofReal_nonneg {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, diagonal_conjTranspose]; congr 1; ext i; simp, fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℂ)) *ᵥ x) =
      ∑ i : Fin K, (((d i * ‖x i‖ ^ 2 : ℝ) : ℂ)) by
    rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_diagonal, Pi.star_apply, show star (x i) * ((d i : ℂ) * x i) =
      (d i : ℂ) * (star (x i) * x i) by ring, RCLike.star_def, Complex.conj_mul',
      Complex.ofReal_mul, Complex.ofReal_pow]]
  exact Finset.sum_nonneg fun i _ ↦ RCLike.ofReal_nonneg.mpr (mul_nonneg (hd i) (sq_nonneg _))

private theorem atomicPenalizedCovariance_inv_eq (hRg : Rg.PosDef)
    (hNull : ((lcmvNullMatrix a q_atom)ᴴ * Rg⁻¹ * lcmvNullMatrix a q_atom).PosDef)
    {μ : Fin K → ℝ} (hμ : ∀ i, 0 < μ i) :
    (atomicPenalizedCovariance Rg a q_atom μ)⁻¹ = Rg⁻¹ - Rg⁻¹ * lcmvNullMatrix a q_atom *
      (Matrix.diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) +
        (lcmvNullMatrix a q_atom)ᴴ * Rg⁻¹ * lcmvNullMatrix a q_atom)⁻¹ *
      (lcmvNullMatrix a q_atom)ᴴ * Rg⁻¹ := by
  let B := lcmvNullMatrix a q_atom; let D := Matrix.diagonal (fun i ↦ (μ i : ℂ))
  let D_inv := Matrix.diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)); let G_null := Bᴴ * Rg⁻¹ * B
  let S := D_inv + G_null
  have hD_psd : D_inv.PosSemidef := by
    rw [show D_inv = Matrix.diagonal (fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) by
      ext i j; by_cases hij : i = j <;> simp [D_inv, hij]]
    exact posSemidef_diagonal_ofReal_nonneg fun i ↦ inv_nonneg.mpr (hμ i).le
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hD_psd.isHermitian.add hNull.isHermitian, fun x hx ↦ ?_⟩
    rw [add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hD_psd.dotProduct_mulVec_nonneg x)
      (hNull.dotProduct_mulVec_pos hx)
  have hDD_inv : D * D_inv = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin K) (α := ℂ) with i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ i).ne')
  have hDGS : D * (G_null * S⁻¹) = D - S⁻¹ := by
    rw [show G_null = S - D_inv from (add_sub_cancel_left D_inv G_null).symm, sub_mul,
      mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_pd.isUnit), mul_sub, mul_one,
      ← Matrix.mul_assoc D D_inv S⁻¹, hDD_inv, one_mul]
  rw [atomicPenalizedCovariance_eq_add_mul_diagonal]; refine inv_eq_of_mul_eq_one ?_
  change (Rg + B * D * Bᴴ) * (Rg⁻¹ - Rg⁻¹ * B * S⁻¹ * Bᴴ * Rg⁻¹) = 1
  have ht1 : Rg * Rg⁻¹ = 1 := mul_nonsing_inv Rg ((isUnit_iff_isUnit_det Rg).mp hRg.isUnit)
  have ht2 : Rg * (Rg⁻¹ * B * S⁻¹ * Bᴴ * Rg⁻¹) = B * S⁻¹ * (Bᴴ * Rg⁻¹) := by
    rw [show Rg * (Rg⁻¹ * B * S⁻¹ * Bᴴ * Rg⁻¹) = (Rg * Rg⁻¹) * (B * S⁻¹ * (Bᴴ * Rg⁻¹)) by
      simp only [Matrix.mul_assoc], ht1, one_mul]
  have ht4 : (B * D * Bᴴ) * (Rg⁻¹ * B * S⁻¹ * Bᴴ * Rg⁻¹) =
      B * D * (Bᴴ * Rg⁻¹) - B * S⁻¹ * (Bᴴ * Rg⁻¹) := by
    rw [show (B * D * Bᴴ) * (Rg⁻¹ * B * S⁻¹ * Bᴴ * Rg⁻¹) = B * (D * (G_null * S⁻¹)) * (Bᴴ * Rg⁻¹)
      by dsimp only [G_null]; simp only [Matrix.mul_assoc], hDGS, Matrix.mul_sub B D S⁻¹,
      Matrix.sub_mul]
  rw [add_mul, mul_sub, mul_sub, ht1, ht2, show (B * D * Bᴴ) * Rg⁻¹ = B * D * (Bᴴ * Rg⁻¹) by
    simp only [Matrix.mul_assoc], ht4]; abel

/-- Dual-specialization penalty limit: as each atomic weight $\mu_i \to +\infty$ along any filter
$l$, `atomicPenalizedBeamformer` converges to `lcmvWeight`. -/
theorem tendsto_atomicPenalizedBeamformer {α : Type*} {l : Filter α} (hRg : Rg.PosDef)
    (hGram : ((lcmvConstraintMatrix a_t a q_atom)ᴴ * Rg⁻¹ *
      lcmvConstraintMatrix a_t a q_atom).PosDef)
    {μ : α → Fin K → ℝ} (hμ : ∀ i, Tendsto (fun x ↦ μ x i) l atTop) :
    Tendsto (fun x ↦ atomicPenalizedBeamformer Rg a_t a q_atom (μ x)) l
      (𝓝 (lcmvWeight Rg (lcmvConstraintMatrix a_t a q_atom) (lcmvResponseVec K))) := by
  let B := lcmvNullMatrix a q_atom; let C := lcmvConstraintMatrix a_t a q_atom
  let G_null := Bᴴ * Rg⁻¹ * B
  have hNull : G_null.PosDef := posDef_nullGram_of_posDef_lcmvGram hRg hGram
  have hdet_inv : ContinuousAt Ring.inverse G_null.det := by
    rw [Ring.inverse_eq_inv' (G₀ := ℂ)]
    exact NormedField.continuousAt_inv.mpr fun h0 ↦
      not_isUnit_zero (h0 ▸ (isUnit_iff_isUnit_det G_null).mp hNull.isUnit)
  have hdiag_lim : Tendsto (fun x ↦ Matrix.diagonal (fun i ↦ ((μ x i)⁻¹ : ℂ))) l (𝓝 0) := by
    rw [show (0 : Matrix (Fin K) (Fin K) ℂ) = Matrix.diagonal (fun _ ↦ 0) from diagonal_zero.symm]
    refine (continuous_id.matrix_diagonal.tendsto (fun _ : Fin K ↦ (0 : ℂ))).comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp (hμ i))
  have hSinv_lim : Tendsto
      (fun x ↦ (Matrix.diagonal (fun i ↦ ((μ x i)⁻¹ : ℂ)) + G_null)⁻¹) l (𝓝 G_null⁻¹) :=
    (continuousAt_matrix_inv G_null hdet_inv).tendsto.comp
      (by simpa only [zero_add] using hdiag_lim.add_const G_null)
  let W : α → Matrix (Fin M) (Fin M) ℂ := fun x ↦
    Rg⁻¹ - Rg⁻¹ * B * (Matrix.diagonal (fun i ↦ ((μ x i)⁻¹ : ℂ)) + G_null)⁻¹ * Bᴴ * Rg⁻¹
  let W_inf : Matrix (Fin M) (Fin M) ℂ := Rg⁻¹ - Rg⁻¹ * B * G_null⁻¹ * Bᴴ * Rg⁻¹
  have hmap_cont : Continuous (fun X : Matrix (Fin K) (Fin K) ℂ ↦
      (Rg⁻¹ - Rg⁻¹ * B * X * Bᴴ * Rg⁻¹) *ᵥ a_t) := by fun_prop
  have hu_eq : (fun x ↦ (atomicPenalizedCovariance Rg a q_atom (μ x))⁻¹ *ᵥ a_t) =ᶠ[l]
      fun x ↦ W x *ᵥ a_t :=
    (eventually_all.mpr fun i ↦ (hμ i).eventually_gt_atTop 0).mono fun x hx ↦ by
      dsimp only; rw [atomicPenalizedCovariance_inv_eq hRg hNull hx]
  let u_inf : Fin M → ℂ := W_inf *ᵥ a_t
  have hu_lim : Tendsto
      (fun x ↦ (atomicPenalizedCovariance Rg a q_atom (μ x))⁻¹ *ᵥ a_t) l (𝓝 u_inf) :=
    ((hmap_cont.tendsto G_null⁻¹).comp hSinv_lim).congr' hu_eq.symm
  let z_null : Fin K → ℂ := G_null⁻¹ *ᵥ (Bᴴ *ᵥ (Rg⁻¹ *ᵥ a_t))
  let y : Fin (K + 1) → ℂ := Fin.cases 1 (fun i ↦ -z_null i)
  have hCy : C *ᵥ y = a_t - B *ᵥ z_null := by
    ext m; simp [y, C, B, mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]
  have hu_inf_eq : u_inf = Rg⁻¹ *ᵥ (C *ᵥ y) := by
    rw [hCy, mulVec_sub]; dsimp only [u_inf, W_inf, z_null]
    rw [sub_mulVec]; congr 1; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hBu_inf : Bᴴ *ᵥ u_inf = 0 := by
    rw [hu_inf_eq, hCy, mulVec_sub, mulVec_sub,
      show Bᴴ *ᵥ (Rg⁻¹ *ᵥ (B *ᵥ z_null)) = G_null *ᵥ z_null by
        dsimp only [G_null]; simp only [mulVec_mulVec, Matrix.mul_assoc],
      mulVec_inv_mulVec_of_posDef hNull, sub_self]
  have hCu_zero : (Cᴴ *ᵥ u_inf) 0 = star a_t ⬝ᵥ u_inf := by simp [C, mulVec, dotProduct]
  have hCu_succ : ∀ i : Fin K, (Cᴴ *ᵥ u_inf) i.succ = 0 := fun i ↦ by
    have hBi := congrFun hBu_inf i; rw [Pi.zero_apply] at hBi
    rw [← hBi]; simp [C, B, mulVec, dotProduct]
  have hmul_y : (Cᴴ * Rg⁻¹ * C) *ᵥ y = Cᴴ *ᵥ u_inf := by
    rw [hu_inf_eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hquad_y : star y ⬝ᵥ ((Cᴴ * Rg⁻¹ * C) *ᵥ y) = star a_t ⬝ᵥ u_inf := by
    rw [hmul_y, dotProduct, Fin.sum_univ_succ, hCu_zero]; simp [y, hCu_succ]
  have hα_pos : 0 < (star a_t ⬝ᵥ u_inf).re :=
    hquad_y ▸ re_quadForm_pos_of_posDef hGram (fun hy0 ↦ one_ne_zero (congrFun hy0 0))
  have hα_ne : star a_t ⬝ᵥ u_inf ≠ 0 := fun h0 ↦ by simp [h0] at hα_pos
  have hlcmv_eq : (star a_t ⬝ᵥ u_inf)⁻¹ • u_inf = lcmvWeight Rg C (lcmvResponseVec K) := by
    let α := star a_t ⬝ᵥ u_inf
    have hgram_smul : (Cᴴ * Rg⁻¹ * C) *ᵥ (α⁻¹ • y) = lcmvResponseVec K := by
      rw [mulVec_smul, hmul_y]; ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [α, hCu_zero, inv_mul_cancel₀ hα_ne]
      · simp [hCu_succ i]
    rw [lcmvWeight_def, ← show α⁻¹ • y = (Cᴴ * Rg⁻¹ * C)⁻¹ *ᵥ lcmvResponseVec K by
      rw [← hgram_smul, inv_mulVec_mulVec_of_posDef hGram], mulVec_smul, mulVec_smul, ← hu_inf_eq]
  rw [← hlcmv_eq]
  have hdot_cont : Continuous (fun v : Fin M → ℂ ↦ star a_t ⬝ᵥ v) := by fun_prop
  exact (((hdot_cont.tendsto u_inf).comp hu_lim).inv₀ hα_ne).smul hu_lim

/-- Uniform penalty-limit specialization: as $t \to +\infty$, the target-normalized dual beamformer
with covariance $R_g + t\, B B^H$ converges to `lcmvWeight`. -/
theorem tendsto_uniformAtomicPenalizedBeamformer (hRg : Rg.PosDef)
    (hGram : ((lcmvConstraintMatrix a_t a q_atom)ᴴ * Rg⁻¹ *
      lcmvConstraintMatrix a_t a q_atom).PosDef) :
    let B := lcmvNullMatrix a q_atom
    Tendsto (fun t : ℝ ↦ (star a_t ⬝ᵥ ((Rg + (t : ℂ) • (B * Bᴴ))⁻¹ *ᵥ a_t))⁻¹ •
      ((Rg + (t : ℂ) • (B * Bᴴ))⁻¹ *ᵥ a_t))
      atTop (𝓝 (lcmvWeight Rg (lcmvConstraintMatrix a_t a q_atom) (lcmvResponseVec K))) := by
  dsimp only
  simpa only [atomicPenalizedBeamformer_def, atomicPenalizedCovariance_const] using
    tendsto_atomicPenalizedBeamformer hRg hGram (μ := fun (t : ℝ) (_ : Fin K) ↦ t)
      (fun _ ↦ tendsto_id)

/-- Quantitative LCMV target signal collapse under geometric degeneracy: if
$c_{\mathrm{null}}^H w = 0$, then $|a_t^H w|^2$ and $\mathrm{SIR}_{\mathrm{mean}}(w)$ are bounded
by the residual $R_g^{-1}$-quadratic form of $a_t - \alpha c_{\mathrm{null}}$. -/
theorem lcmv_target_collapse_of_correlated_null (hRg : Rg.PosDef) (a_t : Fin M → ℂ)
    {c_null w : Fin M → ℂ} (hnull : star c_null ⬝ᵥ w = 0) (α : ℂ) :
    ‖star a_t ⬝ᵥ w‖ ^ 2 = ‖star (a_t - α • c_null) ⬝ᵥ w‖ ^ 2 ∧
      ‖star a_t ⬝ᵥ w‖ ^ 2 ≤ (star (a_t - α • c_null) ⬝ᵥ (Rg⁻¹ *ᵥ (a_t - α • c_null))).re *
        (star w ⬝ᵥ (Rg *ᵥ w)).re ∧
      meanSIR a_t Rg w ≤ (star (a_t - α • c_null) ⬝ᵥ (Rg⁻¹ *ᵥ (a_t - α • c_null))).re := by
  have hshift : star (a_t - α • c_null) ⬝ᵥ w = star a_t ⬝ᵥ w := by
    rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hnull, smul_zero, sub_zero]
  have hsq_eq : ‖star a_t ⬝ᵥ w‖ ^ 2 = ‖star (a_t - α • c_null) ⬝ᵥ w‖ ^ 2 := by rw [hshift]
  have hcs := hsq_eq ▸ norm_dotProduct_sq_le_quadForm_inv_mul_quadForm hRg (a_t - α • c_null) w
  refine ⟨hsq_eq, hcs, ?_⟩; rw [meanSIR_def]
  by_cases hw : (star w ⬝ᵥ (Rg *ᵥ w)).re ≤ 0
  · rw [le_antisymm hw (RCLike.nonneg_iff.mp (hRg.posSemidef.dotProduct_mulVec_nonneg w)).1,
      div_zero]
    exact (RCLike.nonneg_iff.mp
      (hRg.inv.posSemidef.dotProduct_mulVec_nonneg (a_t - α • c_null))).1
  · push Not at hw; exact (div_le_iff₀ hw).mpr hcs

end LCMVProps

end LCMV

/-! ### 3. Cutting-Plane SOCP and Convergence (Section IV-D) -/

section CuttingPlane

variable {M : ℕ} {Q : Type*}

/-- Exact 0-indexed cutting-plane sequence `(G_seq, w_seq, q_seq)` for `canonicalBeamSIP`, where
`q_seq k ∈ G` maximizes $|a(q)^H w_k|^2$ over $q \in G$ at iterate `w_seq k` and is adjoined to
`G_seq (k + 1)` whenever $|a(q_k)^H w_k|^2 - \tau > 0$. -/
structure IsCuttingPlaneBeamSeq (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (G_seq : ℕ → Set Q) (w_seq : ℕ → Fin M → ℂ) (q_seq : ℕ → Q) : Prop where
  /-- Monotonicity of the active working sets `G_seq k₁ ⊆ G_seq k₂` for `k₁ ≤ k₂`. -/
  G_mono : Monotone G_seq
  /-- Containment of every active working set in the protection region `G`. -/
  G_subset : ∀ k, G_seq k ⊆ G
  /-- Subproblem optimality of `w_seq k` on the `G_seq k`-relaxed canonical program. -/
  w_opt : ∀ k, (canonicalBeamSIP a_t a G τ P_tot).IsOptimalOn (G_seq k) (w_seq k)
  /-- Worst-violator oracle maximality of `q_seq k ∈ G` at iterate `w_seq k`. -/
  q_worst : ∀ k, (canonicalBeamSIP a_t a G τ P_tot).IsWorstCaseIndex (w_seq k) (q_seq k)
  /-- Cut insertion `q_seq k ∈ G_seq (k + 1)` whenever `|a(q_k)^H w_k|^2 - τ > 0`. -/
  q_mem_of_pos : ∀ k, 0 < ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ ^ 2 - τ → q_seq k ∈ G_seq (k + 1)

/-- Outer-iteration target amplitude value $J_k = \mathrm{Re}(a_t^H w_k)$ along `w_seq`. -/
def cuttingPlaneValue (a_t : Fin M → ℂ) (w_seq : ℕ → Fin M → ℂ) (k : ℕ) : ℝ :=
  (star a_t ⬝ᵥ w_seq k).re
theorem cuttingPlaneValue_def (a_t : Fin M → ℂ) (w_seq : ℕ → Fin M → ℂ) (k : ℕ) :
    cuttingPlaneValue a_t w_seq k = (star a_t ⬝ᵥ w_seq k).re := by rfl

section CuttingPlaneProps

variable {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
variable {G_seq : ℕ → Set Q} {w_seq : ℕ → Fin M → ℂ} {q_seq : ℕ → Q}

/-- Equivalence between `IsCuttingPlaneBeamSeq` and `SemiInfiniteProgram.IsLocalReductionSeq`. -/
theorem isCuttingPlaneBeamSeq_iff_isLocalReductionSeq :
    IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq ↔
      (canonicalBeamSIP a_t a G τ P_tot).IsLocalReductionSeq G_seq w_seq
        (fun k ↦ Nat.casesOn k (q_seq 0) q_seq) :=
  ⟨fun h ↦ ⟨h.G_mono, h.G_subset, h.w_opt, h.q_worst, h.q_mem_of_pos⟩,
   fun h ↦ ⟨h.S_mono, h.S_subset, h.x_opt, h.u_worst, h.u_mem_of_pos⟩⟩

private theorem canonicalBeamSIP_obj (w : Fin M → ℂ) :
    (canonicalBeamSIP a_t a G τ P_tot).obj w = -(star a_t ⬝ᵥ w).re := by rfl
private theorem canonicalBeamSIP_baseSet :
    (canonicalBeamSIP a_t a G τ P_tot).baseSet = {w | vecNormSq w ≤ P_tot} := by rfl
private theorem canonicalBeamSIP_constraint :
    (canonicalBeamSIP a_t a G τ P_tot).constraint = fun w q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2 - τ := by rfl
private theorem zero_mem_canonicalBeamFeasible (hτ : 0 ≤ τ) (hP : 0 ≤ P_tot) :
    IsCanonicalBeamFeasible a G τ P_tot 0 :=
  ⟨fun _ _ ↦ by simpa using hτ, by simpa [vecNormSq_eq_zero_iff.mpr rfl] using hP⟩
private theorem isCompact_baseSet_canonicalBeamSIP (a_t : Fin M → ℂ)
    (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ) :
    IsCompact (canonicalBeamSIP a_t a G τ P_tot).baseSet := by
  rw [canonicalBeamSIP_baseSet, show {w : Fin M → ℂ | vecNormSq w ≤ P_tot} =
    {w | IsCanonicalBeamFeasible a ∅ 0 P_tot w} by ext w; simp [isCanonicalBeamFeasible_iff]]
  exact isCompact_canonicalBeamFeasibleSet a ∅ 0 P_tot

/-- Monotonicity of cutting-plane outer-iteration values: $J_k = \mathrm{Re}(a_t^H w_k)$ is
monotone non-increasing (`Antitone`, so $J_{k_2} \le J_{k_1}$ whenever $k_1 \le k_2$). -/
theorem cuttingPlaneValue_antitone
    (hseq : IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq) :
    Antitone (cuttingPlaneValue a_t w_seq) := fun _ _ hij ↦ by
  have hmono := (isCuttingPlaneBeamSeq_iff_isLocalReductionSeq.mp hseq).mono_obj hij
  dsimp only at hmono; rwa [canonicalBeamSIP_obj, canonicalBeamSIP_obj, neg_le_neg_iff] at hmono

/-- Every cutting-plane iterate value $J_k = \mathrm{Re}(a_t^H w_k)$ upper-bounds
$\mathrm{Re}(a_t^H w^\star)$ for any globally feasible beamformer $w^\star$. -/
theorem le_cuttingPlaneValue_of_isCanonicalBeamFeasible
    (hseq : IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq) (k : ℕ)
    {w_star : Fin M → ℂ} (hw_star : IsCanonicalBeamFeasible a G τ P_tot w_star) :
    (star a_t ⬝ᵥ w_star).re ≤ cuttingPlaneValue a_t w_seq k := by
  have hmem : w_star ∈ (canonicalBeamSIP a_t a G τ P_tot).feasibleSet :=
    SemiInfiniteProgram.isFeasible_iff.mp (isFeasible_canonicalBeamSIP_iff.mpr hw_star)
  have hle := (isCuttingPlaneBeamSeq_iff_isLocalReductionSeq.mp hseq).obj_le_of_mem_feasibleSet
    k hmem
  rwa [canonicalBeamSIP_obj, canonicalBeamSIP_obj, neg_le_neg_iff] at hle

/-- When $\tau \ge 0$ and $P_{\mathrm{tot}} \ge 0$, every cutting-plane value $J_k$ upper-bounds
`canonicalBeamOptimalValue a_t a G τ P_tot`. -/
theorem canonicalBeamOptimalValue_le_cuttingPlaneValue
    (hseq : IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq)
    (hτ : 0 ≤ τ) (hP : 0 ≤ P_tot) (k : ℕ) :
    canonicalBeamOptimalValue a_t a G τ P_tot ≤ cuttingPlaneValue a_t w_seq k := by
  obtain ⟨w_star, hw_star⟩ := exists_isCanonicalBeamOptimal a_t
    ⟨0, zero_mem_canonicalBeamFeasible hτ hP⟩
  rw [← re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hw_star]
  exact le_cuttingPlaneValue_of_isCanonicalBeamFeasible hseq k hw_star.1

private noncomputable def imageCanonicalBeamSIP (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (τ P_tot : ℝ) : SemiInfiniteProgram (Fin M → ℂ) (Fin M → ℂ) :=
  { baseSet := {w | vecNormSq w ≤ P_tot}, indexSet := a '' G,
    obj := fun w ↦ -(star a_t ⬝ᵥ w).re, constraint := fun w v ↦ ‖star v ⬝ᵥ w‖ ^ 2 - τ }
private theorem continuous_uncurry_imageCanonicalBeamSIP_constraint (a_t : Fin M → ℂ)
    (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ) :
    Continuous (Function.uncurry (imageCanonicalBeamSIP a_t a G τ P_tot).constraint) := by
  have hdot : Continuous fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ star p.2 ⬝ᵥ p.1 := by fun_prop
  exact (hdot.norm.pow 2).sub continuous_const
private theorem isLocalReductionSeq_imageCanonicalBeamSIP {u_seq : ℕ → Q}
    (hseq : (canonicalBeamSIP a_t a G τ P_tot).IsLocalReductionSeq G_seq w_seq u_seq) :
    (imageCanonicalBeamSIP a_t a G τ P_tot).IsLocalReductionSeq
      (fun k ↦ a '' G_seq k) w_seq (fun k ↦ a (u_seq k)) where
  S_mono _ _ hij := image_mono (hseq.S_mono hij)
  S_subset k := image_mono (hseq.S_subset k)
  x_opt k := by
    have hfeas_eq : (imageCanonicalBeamSIP a_t a G τ P_tot).feasibleOn (a '' G_seq k) =
        (canonicalBeamSIP a_t a G τ P_tot).feasibleOn (G_seq k) := by
      ext w; simp [SemiInfiniteProgram.mem_feasibleOn_iff, imageCanonicalBeamSIP,
        canonicalBeamSIP_baseSet, canonicalBeamSIP_constraint]
    rw [SemiInfiniteProgram.isOptimalOn_iff, hfeas_eq]
    exact SemiInfiniteProgram.isOptimalOn_iff.mp (hseq.x_opt k)
  u_worst k := by
    obtain ⟨hq_mem, hmax⟩ := SemiInfiniteProgram.isWorstCaseIndex_iff.mp (hseq.u_worst k)
    refine SemiInfiniteProgram.isWorstCaseIndex_iff.mpr ⟨mem_image_of_mem a hq_mem,
      isMaxOn_iff.mpr ?_⟩
    rintro _ ⟨q, hqG, rfl⟩; exact isMaxOn_iff.mp hmax q hqG
  u_mem_of_pos k hpos := mem_image_of_mem a (hseq.u_mem_of_pos k hpos)

section CuttingPlaneTopology

variable [TopologicalSpace Q]

/-- Existence of an exact Algorithm 3 Kelley cutting-plane sequence starting from any initial
working set $G_0 \subseteq \mathcal{G}$ when $\mathcal{G}$ is nonempty and compact, $a$ is
continuous on $\mathcal{G}$, $\tau \ge 0$, and $P_{\mathrm{tot}} \ge 0$. -/
theorem exists_isCuttingPlaneBeamSeq (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {G G₀ : Set Q}
    {τ P_tot : ℝ} (hG_ne : G.Nonempty) (hG : IsCompact G) (ha : ContinuousOn a G)
    (hG₀ : G₀ ⊆ G) (hτ : 0 ≤ τ) (hP : 0 ≤ P_tot) :
    ∃ (G_seq : ℕ → Set Q) (w_seq : ℕ → Fin M → ℂ) (q_seq : ℕ → Q),
      G_seq 0 = G₀ ∧ IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq := by
  classical
  have hex_w : ∀ S : Set Q, ∃ w, (canonicalBeamSIP a_t a G τ P_tot).IsOptimalOn S w := fun S ↦ by
    obtain ⟨w, hw⟩ := exists_isCanonicalBeamOptimal (a := a) (G := S) a_t
      ⟨0, zero_mem_canonicalBeamFeasible hτ hP⟩
    obtain ⟨hfeas, hmin⟩ := SemiInfiniteProgram.isOptimal_iff.mp
      (isOptimal_canonicalBeamSIP_iff.mpr hw)
    have hidx : (canonicalBeamSIP a_t a S τ P_tot).indexSet = S := rfl
    have hfeas_eq : (canonicalBeamSIP a_t a G τ P_tot).feasibleOn S =
        (canonicalBeamSIP a_t a S τ P_tot).feasibleSet := by
      ext v; simp [SemiInfiniteProgram.mem_feasibleOn_iff, SemiInfiniteProgram.mem_feasibleSet_iff,
        canonicalBeamSIP_baseSet, canonicalBeamSIP_constraint, hidx]
    have hobj_eq : (canonicalBeamSIP a_t a G τ P_tot).obj =
        (canonicalBeamSIP a_t a S τ P_tot).obj := by
      ext v; rw [canonicalBeamSIP_obj, canonicalBeamSIP_obj]
    refine ⟨w, SemiInfiniteProgram.isOptimalOn_iff.mpr ⟨hfeas_eq.symm ▸ hfeas, ?_⟩⟩
    rwa [hfeas_eq, hobj_eq]
  have hex_q : ∀ w : Fin M → ℂ, ∃ q, (canonicalBeamSIP a_t a G τ P_tot).IsWorstCaseIndex w q :=
    fun w ↦ by
      have hlin : Continuous fun v : Fin M → ℂ ↦ star v ⬝ᵥ w := by simp_rw [dotProduct]; fun_prop
      have hcont : ContinuousOn ((canonicalBeamSIP a_t a G τ P_tot).constraint w) G := by
        change ContinuousOn (fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2 - τ) G
        exact ((hlin.comp_continuousOn ha).norm.pow 2).sub continuousOn_const
      exact SemiInfiniteProgram.exists_isWorstCaseIndex hG_ne hG hcont
  let chooseW : Set Q → Fin M → ℂ := fun S ↦ Classical.choose (hex_w S)
  let chooseQ : (Fin M → ℂ) → Q := fun w ↦ Classical.choose (hex_q w)
  let step : Set Q → Set Q := fun S ↦
    let w := chooseW S; let q := chooseQ w
    if 0 < ‖star (a q) ⬝ᵥ w‖ ^ 2 - τ then insert q S else S
  let G_seq : ℕ → Set Q := fun k ↦ step^[k] G₀
  let w_seq : ℕ → Fin M → ℂ := fun k ↦ chooseW (G_seq k)
  let q_seq : ℕ → Q := fun k ↦ chooseQ (w_seq k)
  have hG_succ : ∀ k, G_seq (k + 1) =
      if 0 < ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ ^ 2 - τ then insert (q_seq k) (G_seq k)
      else G_seq k := fun k ↦ Function.iterate_succ_apply' step k G₀
  refine ⟨G_seq, w_seq, q_seq, rfl, ?_, ?_, fun k ↦ Classical.choose_spec (hex_w (G_seq k)),
    fun k ↦ Classical.choose_spec (hex_q (w_seq k)), ?_⟩
  · refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [hG_succ k]; split_ifs
    · exact subset_insert _ _
    · exact Subset.rfl
  · intro k; induction k with
    | zero => exact hG₀
    | succ k ih =>
      rw [hG_succ k]; split_ifs
      · exact insert_subset
          (SemiInfiniteProgram.isWorstCaseIndex_iff.mp (Classical.choose_spec (hex_q (w_seq k)))).1
          ih
      · exact ih
  · intro k hpos; rw [hG_succ k]; split_ifs; exact mem_insert _ _

/-- Asymptotic cutting-plane value convergence to $\mathrm{Re}(a_t^H w^\star)$ for any optimal
primal solution $w^\star$ when $\mathcal{G}$ is compact and $a$ is continuous on $\mathcal{G}$. -/
theorem tendsto_cuttingPlaneValue_of_isCanonicalBeamOptimal
    (hseq : IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq) (hG : IsCompact G)
    (ha : ContinuousOn a G) {w_star : Fin M → ℂ}
    (hw_star : IsCanonicalBeamOptimal a_t a G τ P_tot w_star) :
    Tendsto (cuttingPlaneValue a_t w_seq) atTop (𝓝 ((star a_t ⬝ᵥ w_star).re)) := by
  have hC := isCompact_baseSet_canonicalBeamSIP a_t a G τ P_tot
  have hequi_img :=
    (imageCanonicalBeamSIP a_t a G τ P_tot).isEquicontinuousFamilyOn_of_isCompact_prod hC
      (hG.image_of_continuousOn ha)
      (continuous_uncurry_imageCanonicalBeamSIP_constraint a_t a G τ P_tot).continuousOn
  have hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun q w ↦ (canonicalBeamSIP a_t a G τ P_tot).constraint w q)
      (canonicalBeamSIP a_t a G τ P_tot).indexSet (canonicalBeamSIP a_t a G τ P_tot).baseSet := by
    rw [VariationalAnalysis.isEquicontinuousFamilyOn_iff] at hequi_img ⊢
    intro w hw ε hε; obtain ⟨δ, hδ, hball⟩ := hequi_img w hw ε hε
    exact ⟨δ, hδ, fun w' hw' hdist q hq ↦ hball w' hw' hdist (a q) (mem_image_of_mem a hq)⟩
  have hobj_cont : Continuous (canonicalBeamSIP a_t a G τ P_tot).obj := by
    change Continuous fun w : Fin M → ℂ ↦ -(star a_t ⬝ᵥ w).re; fun_prop
  have hneg := ((isCuttingPlaneBeamSeq_iff_isLocalReductionSeq.mp hseq).tendsto_obj hC hequi
    hobj_cont.continuousOn (isOptimal_canonicalBeamSIP_iff.mpr hw_star)).neg
  simp only [canonicalBeamSIP_obj, neg_neg] at hneg; exact hneg

/-- Asymptotic cutting-plane value convergence: when $\mathcal{G}$ is compact, $a$ is continuous on
$\mathcal{G}$, $\tau \ge 0$, and $P_{\mathrm{tot}} \ge 0$, $J_k \to J^\star$ as $k \to \infty$. -/
theorem tendsto_cuttingPlaneValue
    (hseq : IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq)
    (hG : IsCompact G) (ha : ContinuousOn a G) (hτ : 0 ≤ τ) (hP : 0 ≤ P_tot) :
    Tendsto (cuttingPlaneValue a_t w_seq) atTop
      (𝓝 (canonicalBeamOptimalValue a_t a G τ P_tot)) := by
  obtain ⟨w_star, hw_star⟩ := exists_isCanonicalBeamOptimal a_t
    ⟨0, zero_mem_canonicalBeamFeasible hτ hP⟩
  rw [← re_dotProduct_eq_canonicalBeamOptimalValue_of_isCanonicalBeamOptimal hw_star]
  exact tendsto_cuttingPlaneValue_of_isCanonicalBeamOptimal hseq hG ha hw_star

/-- Finite $\varepsilon$-termination of the cutting-plane algorithm: when $\mathcal{G}$ is nonempty
and compact and $a$ is continuous on $\mathcal{G}$, for every $\varepsilon > 0$ there exists
$K_\varepsilon \in \mathbb{N}$ such that $|a(q_k)^H w_k|^2 - \tau \le \varepsilon$ for all
$k \ge K_\varepsilon$. -/
theorem exists_finite_eps_termination_cuttingPlane
    (hseq : IsCuttingPlaneBeamSeq a_t a G τ P_tot G_seq w_seq q_seq)
    (hG_ne : G.Nonempty) (hG : IsCompact G) (ha : ContinuousOn a G) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ε : ℕ, ∀ k ≥ K_ε, ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ ^ 2 - τ ≤ ε := by
  have hLR_img := isLocalReductionSeq_imageCanonicalBeamSIP
    (isCuttingPlaneBeamSeq_iff_isLocalReductionSeq.mp hseq)
  have hlim := hLR_img.tendsto_max_zero_maxViolation
    (isCompact_baseSet_canonicalBeamSIP a_t a G τ P_tot) (hG_ne.image a)
    (hG.image_of_continuousOn ha)
    (continuous_uncurry_imageCanonicalBeamSIP_constraint a_t a G τ P_tot).continuousOn
  obtain ⟨K_ε, hK⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨K_ε, fun k hk ↦ ?_⟩
  have hdist := hK k hk; rw [Real.dist_eq, sub_zero] at hdist
  have hmax_eq : (imageCanonicalBeamSIP a_t a G τ P_tot).maxViolation (w_seq k) =
      ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ ^ 2 - τ :=
    (imageCanonicalBeamSIP a_t a G τ P_tot).maxViolation_eq_of_isWorstCaseIndex (hLR_img.u_worst k)
  have hle_max : ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ ^ 2 - τ ≤
      max 0 ((imageCanonicalBeamSIP a_t a G τ P_tot).maxViolation (w_seq k)) := by
    rw [hmax_eq]; exact le_max_right 0 _
  exact hle_max.trans ((le_abs_self _).trans hdist.le)

end CuttingPlaneTopology
end CuttingPlaneProps

/-- Optimal value
$J_{\mathrm{SOCP}}^\star = \sup\{\mathrm{Re}(a_t^H w) - \beta t_g \mid (w, t_g) \text{ feasible}\}$
of the soft-penalty reference SOCP. -/
noncomputable def referenceSOCPOptimalValue (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q)
    (P_tot β : ℝ) : ℝ :=
  sSup ((fun p : (Fin M → ℂ) × ℝ ↦ referenceSOCPObj a_t β p.1 p.2) ''
    {p | IsReferenceSOCPFeasible a_t a G P_tot p.1 p.2})

theorem referenceSOCPOptimalValue_def (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q)
    (P_tot β : ℝ) :
    referenceSOCPOptimalValue a_t a G P_tot β =
      sSup ((fun p : (Fin M → ℂ) × ℝ ↦ referenceSOCPObj a_t β p.1 p.2) ''
        {p | IsReferenceSOCPFeasible a_t a G P_tot p.1 p.2}) := by
  rfl

/-- Exact 0-indexed cutting-plane sequence `(G_seq, w_seq, t_seq, q_seq)` for the soft-penalty
reference SOCP (Algorithm 3, `_used_paper_TWC_FULL.tex:2643-2657`), where `(w_seq k, t_seq k)`
solves the `G_seq k`-relaxed SOCP, `q_seq k ∈ G` maximizes $|a(q)^H w_k|$ over $q \in G$, and
`q_seq k` is adjoined to `G_seq (k + 1)` whenever $|a(q_k)^H w_k| - t_{g,k} > 0$. -/
structure IsCuttingPlaneSOCPSeq (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q)
    (P_tot β : ℝ) (G_seq : ℕ → Set Q) (w_seq : ℕ → Fin M → ℂ) (t_seq : ℕ → ℝ)
    (q_seq : ℕ → Q) : Prop where
  /-- Monotonicity of the active working sets `G_seq k₁ ⊆ G_seq k₂` for `k₁ ≤ k₂`. -/
  G_mono : Monotone G_seq
  /-- Containment of every active working set in the protection region `G`. -/
  G_subset : ∀ k, G_seq k ⊆ G
  /-- Subproblem optimality of `(w_seq k, t_seq k)` on the `G_seq k`-relaxed reference SOCP. -/
  wt_opt : ∀ k, IsReferenceSOCPOptimal a_t a (G_seq k) P_tot β (w_seq k) (t_seq k)
  /-- Worst-violator oracle maximality of `q_seq k ∈ G` at iterate `w_seq k`. -/
  q_worst : ∀ k, q_seq k ∈ G ∧ IsMaxOn (fun q ↦ ‖star (a q) ⬝ᵥ w_seq k‖) G (q_seq k)
  /-- Cut insertion `q_seq k ∈ G_seq (k + 1)` whenever `|a(q_k)^H w_k| - t_{g,k} > 0`. -/
  q_mem_of_pos : ∀ k, 0 < ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ - t_seq k → q_seq k ∈ G_seq (k + 1)

/-- Outer-iteration soft-penalty SOCP value $J_k = \mathrm{Re}(a_t^H w_k) - \beta t_{g,k}$ along
`(w_seq, t_seq)`. -/
def cuttingPlaneSOCPValue (a_t : Fin M → ℂ) (β : ℝ) (w_seq : ℕ → Fin M → ℂ) (t_seq : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  referenceSOCPObj a_t β (w_seq k) (t_seq k)

theorem cuttingPlaneSOCPValue_def (a_t : Fin M → ℂ) (β : ℝ) (w_seq : ℕ → Fin M → ℂ)
    (t_seq : ℕ → ℝ) (k : ℕ) :
    cuttingPlaneSOCPValue a_t β w_seq t_seq k = (star a_t ⬝ᵥ w_seq k).re - β * t_seq k := by
  rfl

section CuttingPlaneSOCPProps

variable {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {P_tot β : ℝ}
variable {G_seq : ℕ → Set Q} {w_seq : ℕ → Fin M → ℂ} {t_seq : ℕ → ℝ} {q_seq : ℕ → Q}

private theorem norm_dotProduct_le_sqrt_vecNormSq_mul (u v : Fin M → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (vecNormSq u * vecNormSq v) := by
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖star u ⬝ᵥ v‖ ^ 2
      ≤ (∑ m : Fin M, ‖star (u m) * v m‖) ^ 2 := by
        rw [dotProduct]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ m : Fin M, ‖u m‖ * ‖v m‖) ^ 2 := by simp
    _ ≤ (∑ m : Fin M, ‖u m‖ ^ 2) * ∑ m : Fin M, ‖v m‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = vecNormSq u * vecNormSq v := by rw [vecNormSq_def, vecNormSq_def]

/-- Representation of the soft-penalty reference SOCP on `[0, \sqrt{\|a_t\|_2^2 P_{\mathrm{tot}}} /
\beta]` as an `Optimization.SemiInfiniteProgram`. -/
@[expose]
noncomputable def referenceBeamSOCPSIP (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot β : ℝ) : SemiInfiniteProgram ((Fin M → ℂ) × ℝ) Q where
  baseSet := {p | vecNormSq p.1 ≤ P_tot ∧ (star a_t ⬝ᵥ p.1).im = 0 ∧
    0 ≤ p.2 ∧ p.2 ≤ Real.sqrt (vecNormSq a_t * P_tot) / β}
  indexSet := G
  obj := fun p ↦ -referenceSOCPObj a_t β p.1 p.2
  constraint := fun p q ↦ ‖star (a q) ⬝ᵥ p.1‖ - p.2

theorem referenceBeamSOCPSIP_def (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot β : ℝ) :
    referenceBeamSOCPSIP a_t a G P_tot β =
      { baseSet := {p | vecNormSq p.1 ≤ P_tot ∧ (star a_t ⬝ᵥ p.1).im = 0 ∧
          0 ≤ p.2 ∧ p.2 ≤ Real.sqrt (vecNormSq a_t * P_tot) / β}
        indexSet := G
        obj := fun p ↦ -referenceSOCPObj a_t β p.1 p.2
        constraint := fun p q ↦ ‖star (a q) ⬝ᵥ p.1‖ - p.2 } := by
  rfl

private theorem zero_mem_referenceSOCPFeasible (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (S : Set Q)
    (hP : 0 ≤ P_tot) : IsReferenceSOCPFeasible a_t a S P_tot 0 0 :=
  ⟨le_rfl, by simp, fun _ _ ↦ by simp, by simpa [vecNormSq_eq_zero_iff.mpr rfl] using hP⟩

private theorem zero_mem_referenceBeamSOCPSIP_feasibleOn (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G S : Set Q) (hP : 0 ≤ P_tot) (hβ : 0 < β) :
    ((0 : Fin M → ℂ), (0 : ℝ)) ∈ (referenceBeamSOCPSIP a_t a G P_tot β).feasibleOn S := by
  rw [SemiInfiniteProgram.mem_feasibleOn_iff]
  dsimp only [referenceBeamSOCPSIP]
  refine ⟨⟨by simpa [vecNormSq_eq_zero_iff.mpr rfl] using hP, by simp, le_rfl,
    div_nonneg (Real.sqrt_nonneg _) hβ.le⟩, fun _ _ ↦ by simp⟩

private theorem isCompact_baseSet_referenceBeamSOCPSIP (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot β : ℝ) :
    IsCompact (referenceBeamSOCPSIP a_t a G P_tot β).baseSet := by
  have hpow : IsCompact {w : Fin M → ℂ | vecNormSq w ≤ P_tot} := by
    rw [show {w : Fin M → ℂ | vecNormSq w ≤ P_tot} =
      {w | IsCanonicalBeamFeasible a ∅ 0 P_tot w} by ext w; simp [isCanonicalBeamFeasible_iff]]
    exact isCompact_canonicalBeamFeasibleSet a ∅ 0 P_tot
  have him : IsClosed {w : Fin M → ℂ | (star a_t ⬝ᵥ w).im = 0} :=
    isClosed_eq (by
      have hdot : Continuous fun w : Fin M → ℂ ↦ star a_t ⬝ᵥ w := by
        simp_rw [dotProduct]; fun_prop
      exact Complex.continuous_im.comp hdot) continuous_const
  have heq : (referenceBeamSOCPSIP a_t a G P_tot β).baseSet =
      ({w : Fin M → ℂ | vecNormSq w ≤ P_tot} ∩ {w | (star a_t ⬝ᵥ w).im = 0}) ×ˢ
        Set.Icc 0 (Real.sqrt (vecNormSq a_t * P_tot) / β) := by
    ext ⟨w, t⟩
    simp [referenceBeamSOCPSIP, Set.mem_prod, Set.mem_Icc, and_assoc]
  rw [heq]
  exact (hpow.inter_right him).prod isCompact_Icc

private theorem isOptimalOn_referenceBeamSOCPSIP_iff (hP : 0 ≤ P_tot) (hβ : 0 < β)
    (S : Set Q) (w_star : Fin M → ℂ) (t_star : ℝ) :
    (referenceBeamSOCPSIP a_t a G P_tot β).IsOptimalOn S (w_star, t_star) ↔
      IsReferenceSOCPOptimal a_t a S P_tot β w_star t_star := by
  constructor
  · intro hopt
    obtain ⟨hmem, hmin⟩ := SemiInfiniteProgram.isOptimalOn_iff.mp hopt
    rw [SemiInfiniteProgram.mem_feasibleOn_iff] at hmem
    dsimp only [referenceBeamSOCPSIP] at hmem
    refine ⟨⟨hmem.1.2.2.1, hmem.1.2.1, fun q hq ↦ sub_nonpos.mp (hmem.2 q hq), hmem.1.1⟩,
      fun w t hw ↦ ?_⟩
    by_cases ht : t ≤ Real.sqrt (vecNormSq a_t * P_tot) / β
    · have hw_mem : (w, t) ∈ (referenceBeamSOCPSIP a_t a G P_tot β).feasibleOn S :=
        SemiInfiniteProgram.mem_feasibleOn_iff.mpr
          ⟨⟨hw.2.2.2, hw.2.1, hw.1, ht⟩, fun q hq ↦ sub_nonpos.mpr (hw.2.2.1 q hq)⟩
      have hle := isMinOn_iff.mp hmin (w, t) hw_mem
      dsimp only [referenceBeamSOCPSIP] at hle
      linarith
    · push Not at ht
      have h0 := isMinOn_iff.mp hmin (0, 0)
        (zero_mem_referenceBeamSOCPSIP_feasibleOn a_t a G S hP hβ)
      dsimp only [referenceBeamSOCPSIP] at h0
      have h0' : 0 ≤ referenceSOCPObj a_t β w_star t_star := by
        simpa [referenceSOCPObj_def] using h0
      have hre : (star a_t ⬝ᵥ w).re ≤ Real.sqrt (vecNormSq a_t * P_tot) := by
        calc (star a_t ⬝ᵥ w).re ≤ ‖star a_t ⬝ᵥ w‖ := Complex.re_le_norm _
          _ ≤ Real.sqrt (vecNormSq a_t * vecNormSq w) :=
              norm_dotProduct_le_sqrt_vecNormSq_mul a_t w
          _ ≤ Real.sqrt (vecNormSq a_t * P_tot) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw.2.2.2 (vecNormSq_nonneg _))
      have hbt : Real.sqrt (vecNormSq a_t * P_tot) < β * t := (div_lt_iff₀' hβ).mp ht
      rw [referenceSOCPObj_def]
      linarith
  · intro hopt
    have h0 := hopt.2 0 0 (zero_mem_referenceSOCPFeasible a_t a S hP)
    rw [referenceSOCPObj_def, dotProduct_zero, Complex.zero_re, mul_zero, sub_zero,
      referenceSOCPObj_def] at h0
    have hre : (star a_t ⬝ᵥ w_star).re ≤ Real.sqrt (vecNormSq a_t * P_tot) := by
      calc (star a_t ⬝ᵥ w_star).re ≤ ‖star a_t ⬝ᵥ w_star‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (vecNormSq a_t * vecNormSq w_star) :=
            norm_dotProduct_le_sqrt_vecNormSq_mul a_t w_star
        _ ≤ Real.sqrt (vecNormSq a_t * P_tot) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hopt.1.2.2.2 (vecNormSq_nonneg _))
    have ht_le : t_star ≤ Real.sqrt (vecNormSq a_t * P_tot) / β :=
      (le_div_iff₀' hβ).mpr (by linarith)
    refine SemiInfiniteProgram.isOptimalOn_iff.mpr
      ⟨SemiInfiniteProgram.mem_feasibleOn_iff.mpr
        ⟨⟨hopt.1.2.2.2, hopt.1.2.1, hopt.1.1, ht_le⟩,
          fun q hq ↦ sub_nonpos.mpr (hopt.1.2.2.1 q hq)⟩, fun p hp ↦ ?_⟩
    rw [SemiInfiniteProgram.mem_feasibleOn_iff] at hp
    dsimp only [referenceBeamSOCPSIP] at hp ⊢
    have hle := hopt.2 p.1 p.2 ⟨hp.1.2.2.1, hp.1.2.1,
      fun q hq ↦ sub_nonpos.mp (hp.2 q hq), hp.1.1⟩
    exact neg_le_neg hle

/-- Attainment of global optimality for the soft-penalty reference SOCP on any index set $S$ when
$P_{\mathrm{tot}} \ge 0$ and $\beta > 0$. -/
theorem exists_isReferenceSOCPOptimal (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (S : Set Q)
    (hP : 0 ≤ P_tot) (hβ : 0 < β) :
    ∃ w_star t_star, IsReferenceSOCPOptimal a_t a S P_tot β w_star t_star := by
  have hcomp_base := isCompact_baseSet_referenceBeamSOCPSIP a_t a S P_tot β
  have hcl_con : IsClosed {p : (Fin M → ℂ) × ℝ | ∀ q ∈ S, ‖star (a q) ⬝ᵥ p.1‖ - p.2 ≤ 0} := by
    rw [show {p : (Fin M → ℂ) × ℝ | ∀ q ∈ S, ‖star (a q) ⬝ᵥ p.1‖ - p.2 ≤ 0} =
        ⋂ q ∈ S, {p : (Fin M → ℂ) × ℝ | ‖star (a q) ⬝ᵥ p.1‖ - p.2 ≤ 0} by ext p; simp]
    refine isClosed_biInter fun q _ ↦ isClosed_le ?_ continuous_const
    have hdot : Continuous fun p : (Fin M → ℂ) × ℝ ↦ star (a q) ⬝ᵥ p.1 := by
      simp_rw [dotProduct]; fun_prop
    exact hdot.norm.sub continuous_snd
  have hfeas_eq : (referenceBeamSOCPSIP a_t a S P_tot β).feasibleOn S =
      (referenceBeamSOCPSIP a_t a S P_tot β).baseSet ∩
        {p : (Fin M → ℂ) × ℝ | ∀ q ∈ S, ‖star (a q) ⬝ᵥ p.1‖ - p.2 ≤ 0} := by
    ext p; rw [SemiInfiniteProgram.mem_feasibleOn_iff]; simp [referenceBeamSOCPSIP]
  have hcomp : IsCompact ((referenceBeamSOCPSIP a_t a S P_tot β).feasibleOn S) := by
    rw [hfeas_eq]; exact hcomp_base.inter_right hcl_con
  have hcont : Continuous (referenceBeamSOCPSIP a_t a S P_tot β).obj := by
    change Continuous fun p : (Fin M → ℂ) × ℝ ↦ -((star a_t ⬝ᵥ p.1).re - β * p.2)
    have hdot : Continuous fun p : (Fin M → ℂ) × ℝ ↦ star a_t ⬝ᵥ p.1 := by
      simp_rw [dotProduct]; fun_prop
    exact ((Complex.continuous_re.comp hdot).sub (continuous_const.mul continuous_snd)).neg
  obtain ⟨⟨w_star, t_star⟩, hmem, hmin⟩ := hcomp.exists_isMinOn
    ⟨((0 : Fin M → ℂ), (0 : ℝ)), zero_mem_referenceBeamSOCPSIP_feasibleOn a_t a S S hP hβ⟩
    hcont.continuousOn
  refine ⟨w_star, t_star,
    (isOptimalOn_referenceBeamSOCPSIP_iff (G := S) hP hβ S w_star t_star).mp ?_⟩
  exact SemiInfiniteProgram.isOptimalOn_iff.mpr ⟨hmem, fun p hp ↦ isMinOn_iff.mp hmin p hp⟩

/-- Every global optimizer $(w^\star, t^\star)$ of the soft-penalty reference SOCP achieves
`referenceSOCPObj a_t β w_star t_star = referenceSOCPOptimalValue a_t a G P_tot β`. -/
theorem referenceSOCPObj_eq_optimalValue_of_isReferenceSOCPOptimal {w_star : Fin M → ℂ} {t_star : ℝ}
    (hopt : IsReferenceSOCPOptimal a_t a G P_tot β w_star t_star) :
    referenceSOCPObj a_t β w_star t_star = referenceSOCPOptimalValue a_t a G P_tot β := by
  rw [referenceSOCPOptimalValue_def]
  have hbdd : BddAbove ((fun p : (Fin M → ℂ) × ℝ ↦ referenceSOCPObj a_t β p.1 p.2) ''
      {p | IsReferenceSOCPFeasible a_t a G P_tot p.1 p.2}) := by
    refine ⟨referenceSOCPObj a_t β w_star t_star, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hopt.2 p.1 p.2 hp
  refine le_antisymm (le_csSup hbdd ⟨(w_star, t_star), hopt.1, rfl⟩) ?_
  refine csSup_le ⟨referenceSOCPObj a_t β w_star t_star, ⟨(w_star, t_star), hopt.1, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hopt.2 p.1 p.2 hp

/-- Equivalence between `IsCuttingPlaneSOCPSeq` and `SemiInfiniteProgram.IsLocalReductionSeq` for
`referenceBeamSOCPSIP` when $P_{\mathrm{tot}} \ge 0$ and $\beta > 0$. -/
theorem isCuttingPlaneSOCPSeq_iff_isLocalReductionSeq (hP : 0 ≤ P_tot) (hβ : 0 < β) :
    IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq ↔
      (referenceBeamSOCPSIP a_t a G P_tot β).IsLocalReductionSeq G_seq
        (fun k ↦ (w_seq k, t_seq k)) (fun k ↦ Nat.casesOn k (q_seq 0) q_seq) := by
  constructor
  · intro h
    refine ⟨h.G_mono, h.G_subset,
      fun k ↦ (isOptimalOn_referenceBeamSOCPSIP_iff hP hβ (G_seq k) (w_seq k) (t_seq k)).mpr
        (h.wt_opt k),
      fun k ↦ ?_, h.q_mem_of_pos⟩
    obtain ⟨hqG, hmax⟩ := h.q_worst k
    refine SemiInfiniteProgram.isWorstCaseIndex_iff.mpr ⟨hqG, isMaxOn_iff.mpr fun q hq ↦ ?_⟩
    exact sub_le_sub_right (isMaxOn_iff.mp hmax q hq) (t_seq k)
  · intro h
    refine ⟨h.S_mono, h.S_subset,
      fun k ↦ (isOptimalOn_referenceBeamSOCPSIP_iff hP hβ (G_seq k) (w_seq k) (t_seq k)).mp
        (h.x_opt k),
      fun k ↦ ?_, h.u_mem_of_pos⟩
    obtain ⟨hqG, hmax⟩ := SemiInfiniteProgram.isWorstCaseIndex_iff.mp (h.u_worst k)
    refine ⟨hqG, isMaxOn_iff.mpr fun q hq ↦ ?_⟩
    exact (sub_le_sub_iff_right (t_seq k)).mp (isMaxOn_iff.mp hmax q hq)

/-- Monotonicity of soft-penalty cutting-plane SOCP values (Algorithm 3 / Proposition 6(a),
`_used_paper_TWC_FULL.tex:2643-2672`): $J_{k+1} \le J_k$ (`Antitone`). -/
theorem cuttingPlaneSOCPValue_antitone
    (hseq : IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq) :
    Antitone (cuttingPlaneSOCPValue a_t β w_seq t_seq) := fun i j hij ↦
  (hseq.wt_opt i).2 (w_seq j) (t_seq j)
    ⟨(hseq.wt_opt j).1.1, (hseq.wt_opt j).1.2.1,
      fun q hq ↦ (hseq.wt_opt j).1.2.2.1 q (hseq.G_mono hij hq), (hseq.wt_opt j).1.2.2.2⟩

/-- Every soft-penalty SOCP cutting-plane iterate value $J_k$ upper-bounds
`referenceSOCPObj a_t β w_star t_star` for any globally feasible `(w_star, t_star)`. -/
theorem le_cuttingPlaneSOCPValue_of_isReferenceSOCPFeasible
    (hseq : IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq) (k : ℕ)
    {w_star : Fin M → ℂ} {t_star : ℝ}
    (hfeas : IsReferenceSOCPFeasible a_t a G P_tot w_star t_star) :
    referenceSOCPObj a_t β w_star t_star ≤ cuttingPlaneSOCPValue a_t β w_seq t_seq k :=
  (hseq.wt_opt k).2 w_star t_star
    ⟨hfeas.1, hfeas.2.1, fun q hq ↦ hfeas.2.2.1 q (hseq.G_subset k hq), hfeas.2.2.2⟩

/-- When $P_{\mathrm{tot}} \ge 0$ and $\beta > 0$, every soft-penalty cutting-plane iterate value
$J_k$ upper-bounds `referenceSOCPOptimalValue a_t a G P_tot β`. -/
theorem referenceSOCPOptimalValue_le_cuttingPlaneSOCPValue
    (hseq : IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq)
    (hP : 0 ≤ P_tot) (hβ : 0 < β) (k : ℕ) :
    referenceSOCPOptimalValue a_t a G P_tot β ≤ cuttingPlaneSOCPValue a_t β w_seq t_seq k := by
  obtain ⟨w_star, t_star, hopt⟩ := exists_isReferenceSOCPOptimal a_t a G hP hβ
  rw [← referenceSOCPObj_eq_optimalValue_of_isReferenceSOCPOptimal hopt]
  exact le_cuttingPlaneSOCPValue_of_isReferenceSOCPFeasible hseq k hopt.1

private noncomputable def imageReferenceBeamSOCPSIP (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (P_tot β : ℝ) : SemiInfiniteProgram ((Fin M → ℂ) × ℝ) (Fin M → ℂ) where
  baseSet := (referenceBeamSOCPSIP a_t a G P_tot β).baseSet
  indexSet := a '' G
  obj := fun p ↦ -referenceSOCPObj a_t β p.1 p.2
  constraint := fun p v ↦ ‖star v ⬝ᵥ p.1‖ - p.2

private theorem continuous_uncurry_imageReferenceBeamSOCPSIP_constraint (a_t : Fin M → ℂ)
    (a : Q → Fin M → ℂ) (G : Set Q) (P_tot β : ℝ) :
    Continuous
      (Function.uncurry (imageReferenceBeamSOCPSIP a_t a G P_tot β).constraint) := by
  have hdot : Continuous fun x : ((Fin M → ℂ) × ℝ) × (Fin M → ℂ) ↦ star x.2 ⬝ᵥ x.1.1 := by
    simp_rw [dotProduct]; fun_prop
  exact hdot.norm.sub continuous_fst.snd

private theorem isLocalReductionSeq_imageReferenceBeamSOCPSIP {u_seq : ℕ → Q}
    (hseq : (referenceBeamSOCPSIP a_t a G P_tot β).IsLocalReductionSeq
      G_seq (fun k ↦ (w_seq k, t_seq k)) u_seq) :
    (imageReferenceBeamSOCPSIP a_t a G P_tot β).IsLocalReductionSeq
      (fun k ↦ a '' G_seq k) (fun k ↦ (w_seq k, t_seq k)) (fun k ↦ a (u_seq k)) where
  S_mono _ _ hij := image_mono (hseq.S_mono hij)
  S_subset k := image_mono (hseq.S_subset k)
  x_opt k := by
    have hfeas_eq : (imageReferenceBeamSOCPSIP a_t a G P_tot β).feasibleOn (a '' G_seq k) =
        (referenceBeamSOCPSIP a_t a G P_tot β).feasibleOn (G_seq k) := by
      ext p
      simp [SemiInfiniteProgram.mem_feasibleOn_iff, imageReferenceBeamSOCPSIP,
        referenceBeamSOCPSIP]
    rw [SemiInfiniteProgram.isOptimalOn_iff, hfeas_eq]
    exact SemiInfiniteProgram.isOptimalOn_iff.mp (hseq.x_opt k)
  u_worst k := by
    obtain ⟨hq_mem, hmax⟩ := SemiInfiniteProgram.isWorstCaseIndex_iff.mp (hseq.u_worst k)
    refine SemiInfiniteProgram.isWorstCaseIndex_iff.mpr ⟨mem_image_of_mem a hq_mem,
      isMaxOn_iff.mpr ?_⟩
    rintro _ ⟨q, hqG, rfl⟩; exact isMaxOn_iff.mp hmax q hqG
  u_mem_of_pos k hpos := mem_image_of_mem a (hseq.u_mem_of_pos k hpos)

section CuttingPlaneSOCPTopology

variable [TopologicalSpace Q]

/-- Existence of an exact soft-penalty cutting-plane SOCP sequence (Algorithm 3,
`_used_paper_TWC_FULL.tex:2643-2657`) starting from any initial working set $G_0 \subseteq
\mathcal{G}$ when $\mathcal{G}$ is nonempty and compact, $a$ is continuous on $\mathcal{G}$,
$P_{\mathrm{tot}} \ge 0$, and $\beta > 0$. -/
theorem exists_isCuttingPlaneSOCPSeq (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {G G₀ : Set Q}
    {P_tot β : ℝ} (hG_ne : G.Nonempty) (hG : IsCompact G) (ha : ContinuousOn a G)
    (hG₀ : G₀ ⊆ G) (hP : 0 ≤ P_tot) (hβ : 0 < β) :
    ∃ (G_seq : ℕ → Set Q) (w_seq : ℕ → Fin M → ℂ) (t_seq : ℕ → ℝ) (q_seq : ℕ → Q),
      G_seq 0 = G₀ ∧ IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq := by
  classical
  have hex_wt : ∀ S : Set Q, ∃ wt : (Fin M → ℂ) × ℝ,
      IsReferenceSOCPOptimal a_t a S P_tot β wt.1 wt.2 := fun S ↦ by
    obtain ⟨w, t, hwt⟩ := exists_isReferenceSOCPOptimal a_t a S hP hβ
    exact ⟨(w, t), hwt⟩
  have hex_q : ∀ w : Fin M → ℂ,
      ∃ q, q ∈ G ∧ IsMaxOn (fun q' ↦ ‖star (a q') ⬝ᵥ w‖) G q := fun w ↦ by
    have hlin : Continuous fun v : Fin M → ℂ ↦ star v ⬝ᵥ w := by simp_rw [dotProduct]; fun_prop
    exact hG.exists_isMaxOn hG_ne (hlin.norm.comp_continuousOn ha)
  let chooseWT : Set Q → (Fin M → ℂ) × ℝ := fun S ↦ Classical.choose (hex_wt S)
  let chooseQ : (Fin M → ℂ) → Q := fun w ↦ Classical.choose (hex_q w)
  let step : Set Q → Set Q := fun S ↦
    let wt := chooseWT S; let q := chooseQ wt.1
    if 0 < ‖star (a q) ⬝ᵥ wt.1‖ - wt.2 then insert q S else S
  let G_seq : ℕ → Set Q := fun k ↦ step^[k] G₀
  let w_seq : ℕ → Fin M → ℂ := fun k ↦ (chooseWT (G_seq k)).1
  let t_seq : ℕ → ℝ := fun k ↦ (chooseWT (G_seq k)).2
  let q_seq : ℕ → Q := fun k ↦ chooseQ (w_seq k)
  have hG_succ : ∀ k, G_seq (k + 1) =
      if 0 < ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ - t_seq k then insert (q_seq k) (G_seq k)
      else G_seq k := fun k ↦ Function.iterate_succ_apply' step k G₀
  refine ⟨G_seq, w_seq, t_seq, q_seq, rfl, ?_, ?_,
    fun k ↦ Classical.choose_spec (hex_wt (G_seq k)),
    fun k ↦ Classical.choose_spec (hex_q (w_seq k)), ?_⟩
  · refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [hG_succ k]; split_ifs
    · exact subset_insert _ _
    · exact Subset.rfl
  · intro k; induction k with
    | zero => exact hG₀
    | succ k ih =>
      rw [hG_succ k]; split_ifs
      · exact insert_subset (Classical.choose_spec (hex_q (w_seq k))).1 ih
      · exact ih
  · intro k hpos; rw [hG_succ k]; split_ifs; exact mem_insert _ _

/-- Asymptotic cutting-plane convergence for the soft-penalty reference SOCP: when $\mathcal{G}$ is
compact, $a$ is continuous on $\mathcal{G}$, $P_{\mathrm{tot}} \ge 0$, and $\beta > 0$,
$J_k \to J_{\mathrm{SOCP}}^\star$ as $k \to \infty$ (Proposition 6(b),
`_used_paper_TWC_FULL.tex:2665-2674`). -/
theorem tendsto_cuttingPlaneSOCPValue
    (hseq : IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq)
    (hG : IsCompact G) (ha : ContinuousOn a G) (hP : 0 ≤ P_tot) (hβ : 0 < β) :
    Tendsto (cuttingPlaneSOCPValue a_t β w_seq t_seq) atTop
      (𝓝 (referenceSOCPOptimalValue a_t a G P_tot β)) := by
  obtain ⟨w_star, t_star, hw_star⟩ := exists_isReferenceSOCPOptimal a_t a G hP hβ
  rw [← referenceSOCPObj_eq_optimalValue_of_isReferenceSOCPOptimal hw_star]
  have hC := isCompact_baseSet_referenceBeamSOCPSIP a_t a G P_tot β
  have hequi_img :=
    (imageReferenceBeamSOCPSIP a_t a G P_tot β).isEquicontinuousFamilyOn_of_isCompact_prod hC
      (hG.image_of_continuousOn ha)
      (continuous_uncurry_imageReferenceBeamSOCPSIP_constraint a_t a G P_tot β).continuousOn
  have hequi : VariationalAnalysis.IsEquicontinuousFamilyOn
      (fun q p ↦ (referenceBeamSOCPSIP a_t a G P_tot β).constraint p q)
      (referenceBeamSOCPSIP a_t a G P_tot β).indexSet
      (referenceBeamSOCPSIP a_t a G P_tot β).baseSet := by
    rw [VariationalAnalysis.isEquicontinuousFamilyOn_iff] at hequi_img ⊢
    intro p hp ε hε; obtain ⟨δ, hδ, hball⟩ := hequi_img p hp ε hε
    exact ⟨δ, hδ, fun p' hp' hdist q hq ↦ hball p' hp' hdist (a q) (mem_image_of_mem a hq)⟩
  have hobj_cont : Continuous (referenceBeamSOCPSIP a_t a G P_tot β).obj := by
    change Continuous fun p : (Fin M → ℂ) × ℝ ↦ -((star a_t ⬝ᵥ p.1).re - β * p.2)
    have hdot : Continuous fun p : (Fin M → ℂ) × ℝ ↦ star a_t ⬝ᵥ p.1 := by
      simp_rw [dotProduct]; fun_prop
    exact ((Complex.continuous_re.comp hdot).sub (continuous_const.mul continuous_snd)).neg
  have hopt_sip : (referenceBeamSOCPSIP a_t a G P_tot β).IsOptimal (w_star, t_star) := by
    rw [SemiInfiniteProgram.isOptimal_def]
    exact (isOptimalOn_referenceBeamSOCPSIP_iff (a := a) (G := G) hP hβ G w_star t_star).mpr
      hw_star
  have hneg := ((isCuttingPlaneSOCPSeq_iff_isLocalReductionSeq hP hβ).mp hseq).tendsto_obj hC hequi
    hobj_cont.continuousOn hopt_sip |>.neg
  change Tendsto (fun k ↦ referenceSOCPObj a_t β (w_seq k) (t_seq k)) atTop
    (𝓝 (referenceSOCPObj a_t β w_star t_star))
  simpa [referenceBeamSOCPSIP] using hneg

/-- Finite $\varepsilon$-termination of the soft-penalty cutting-plane SOCP (Algorithm 3 /
Proposition 6(c), `_used_paper_TWC_FULL.tex:2643-2680`): when $\mathcal{G}$ is nonempty and
compact, $a$ is continuous on $\mathcal{G}$, $P_{\mathrm{tot}} \ge 0$, and $\beta > 0$, for every
$\varepsilon > 0$ there exists $K_\varepsilon \in \mathbb{N}$ such that
$|a(q_k)^H w_k| - t_{g,k} \le \varepsilon$ for all $k \ge K_\varepsilon$. -/
theorem exists_finite_eps_termination_cuttingPlaneSOCP
    (hseq : IsCuttingPlaneSOCPSeq a_t a G P_tot β G_seq w_seq t_seq q_seq)
    (hP : 0 ≤ P_tot) (hβ : 0 < β) (hG_ne : G.Nonempty) (hG : IsCompact G)
    (ha : ContinuousOn a G) {ε : ℝ} (hε : 0 < ε) :
    ∃ K_ε : ℕ, ∀ k ≥ K_ε, ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ - t_seq k ≤ ε := by
  have hLR_img := isLocalReductionSeq_imageReferenceBeamSOCPSIP
    ((isCuttingPlaneSOCPSeq_iff_isLocalReductionSeq hP hβ).mp hseq)
  have hlim := hLR_img.tendsto_max_zero_maxViolation
    (isCompact_baseSet_referenceBeamSOCPSIP a_t a G P_tot β) (hG_ne.image a)
    (hG.image_of_continuousOn ha)
    (continuous_uncurry_imageReferenceBeamSOCPSIP_constraint a_t a G P_tot β).continuousOn
  obtain ⟨K_ε, hK⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨K_ε, fun k hk ↦ ?_⟩
  have hdist := hK k hk; rw [Real.dist_eq, sub_zero] at hdist
  have hmax_eq : (imageReferenceBeamSOCPSIP a_t a G P_tot β).maxViolation (w_seq k, t_seq k) =
      ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ - t_seq k :=
    (imageReferenceBeamSOCPSIP a_t a G P_tot β).maxViolation_eq_of_isWorstCaseIndex
      (hLR_img.u_worst k)
  have hle_max : ‖star (a (q_seq k)) ⬝ᵥ w_seq k‖ - t_seq k ≤
      max 0 ((imageReferenceBeamSOCPSIP a_t a G P_tot β).maxViolation (w_seq k, t_seq k)) := by
    rw [hmax_eq]; exact le_max_right 0 _
  exact hle_max.trans ((le_abs_self _).trans hdist.le)

end CuttingPlaneSOCPTopology
end CuttingPlaneSOCPProps
end CuttingPlane

end Papers.arxiv_2607_10764
