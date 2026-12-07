module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Nam T. Nguyen, Truong X.
   Nghiem, "Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems",
   arXiv:2604.13297 (v1), https://arxiv.org/abs/2604.13297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2604_13297.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposed Neural Hamiltonian Architecture for Single and Multiple Equilibria

Formalization of the equilibrium-preserving neural Hamiltonian construction from Section III-B
and Section III-D of `arXiv:2604.13297v1`:

1. **Smooth distance proxy $\sigma_\delta(z) = \sqrt{z^2 + \delta^2} - \delta$ and Remark 1**:
   positivity, strict monotonicity on $[0, \infty)$, conjugate identity
   $\sigma_\delta(z)(\sqrt{z^2 + \delta^2} + \delta) = z^2$, $C^1$ regularity, gradient of the
   Euclidean composition $\sigma_\delta(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$, and the
   uniform gradient bound $\|\nabla_{\mathbf{x}} \sigma_\delta(\|\mathbf{x} -
   \mathbf{x}_{\mathrm{eq}}\|_2)\|_2 < 1$ (Remark 1).
2. **The $d$-differentiable step function $h(\sigma)$ (Equation (10)) and ratio
   $g(\sigma)$ (Equation (12))**: polynomial core `stepPoly`, binomial
   identity, exact derivative $h'(\sigma) = (d+1)\binom{2d+1}{d} (\sigma/\sigma_b)^d
   (1 - \sigma/\sigma_b)^d / \sigma_b$ on $(0, \sigma_b)$, positive-coefficient representation
   $P_d(u) = u^{d+1} \sum_{k=0}^d \binom{d+k}{k} (1-u)^k$, $C^1$ boundary matching at $\sigma = 0$
   and $\sigma = \sigma_b$, and the logarithmic derivative factorization
   $h'(\sigma) = g(\sigma) h(\sigma) / \sigma$ with $g(0) = d + 1 > 0$.
3. **Single-equilibrium neural Hamiltonian (Equations (6) & (11)) and Remark 2**:
$\hat{H}(\mathbf{x}) =
   \mathbf{NN}_H(\mathbf{x}) h(\sigma(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2))$, exact zero and
   vanishing gradient at $\mathbf{x}_{\mathrm{eq}}$, strict positivity for $\mathbf{x} \neq
   \mathbf{x}_{\mathrm{eq}}$, exact recovery $\hat{H}(\mathbf{x}) = \mathbf{NN}_H(\mathbf{x})$ for
   $\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2 \ge b$, and the local relaxation architecture of
   Remark 2.
4. **Multi-equilibrium neural Hamiltonian (Equations (15) & (17))**:
$\hat{H}_{\mathrm{mul}}(\mathbf{x}) = \mathbf{NN}_H(\mathbf{x})
   h_\Sigma(\mathbf{x})$ over pairwise disjoint active balls $\Omega_{b_i} =
   \mathcal{B}(\mathbf{x}_{\mathrm{eq}}^{(i)}, b_i)$, global nonnegativity, and local reduction on
   each $\Omega_{b_i}$ to the single-equilibrium neural Hamiltonian and gradient.
-/

public section

namespace Papers.arxiv_2604_13297

open Matrix Filter Topology
open scoped RealInnerProductSpace Gradient

noncomputable section

/-! ### 1. Smooth Distance Proxy $\sigma_\delta(z) = \sqrt{z^2 + \delta^2} - \delta$ and Remark 1 -/

section SmoothDist

/-- Smooth distance proxy $\sigma_\delta(z) = \sqrt{z^2 + \delta^2} - \delta$ from Section III-B
(`3-Data-drivenModelReduction.tex`, line 89). -/
@[expose]
def smoothDist (δ z : ℝ) : ℝ :=
  Real.sqrt (z ^ 2 + δ ^ 2) - δ

theorem smoothDist_def (δ z : ℝ) :
    smoothDist δ z = Real.sqrt (z ^ 2 + δ ^ 2) - δ :=
  rfl

@[simp]
theorem smoothDist_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    smoothDist δ 0 = 0 := by
  simp [smoothDist, Real.sqrt_sq hδ]

theorem smoothDist_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    0 ≤ smoothDist δ z := by
  have hle : Real.sqrt (δ ^ 2) ≤ Real.sqrt (z ^ 2 + δ ^ 2) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg z))
  rw [Real.sqrt_sq hδ] at hle
  linarith [smoothDist_def δ z]

theorem smoothDist_pos {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : z ≠ 0) :
    0 < smoothDist δ z := by
  have hlt : Real.sqrt (δ ^ 2) < Real.sqrt (z ^ 2 + δ ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg δ) (lt_add_of_pos_left (δ ^ 2) (sq_pos_of_ne_zero hz))
  rw [Real.sqrt_sq hδ.le] at hlt
  linarith [smoothDist_def δ z]

theorem smoothDist_eq_zero_iff {δ : ℝ} (hδ : 0 < δ) {z : ℝ} :
    smoothDist δ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact (smoothDist_pos hδ hz).ne' h
  · rintro rfl
    exact smoothDist_zero hδ.le

theorem strictMonoOn_smoothDist {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (smoothDist δ) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  dsimp [smoothDist]
  rw [sub_lt_sub_iff_right]
  apply Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg a) (pow_nonneg hδ.le 2))
  rw [add_lt_add_iff_right]
  exact sq_lt_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])

theorem smoothDist_lt_iff {δ : ℝ} (hδ : 0 < δ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) :
    smoothDist δ z < smoothDist δ b ↔ z < b :=
  (strictMonoOn_smoothDist hδ).lt_iff_lt hz hb

theorem smoothDist_le_iff {δ : ℝ} (hδ : 0 < δ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) :
    smoothDist δ z ≤ smoothDist δ b ↔ z ≤ b :=
  (strictMonoOn_smoothDist hδ).le_iff_le hz hb

/-- Conjugate rationalization identity
$(\sqrt{z^2 + \delta^2} - \delta)(\sqrt{z^2 + \delta^2} + \delta) = z^2$. -/
theorem smoothDist_mul_add_eq_sq {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) :
    smoothDist δ z * (Real.sqrt (z ^ 2 + δ ^ 2) + δ) = z ^ 2 := by
  have hnonneg : 0 ≤ z ^ 2 + δ ^ 2 := add_nonneg (sq_nonneg z) (pow_nonneg hδ 2)
  calc
    smoothDist δ z * (Real.sqrt (z ^ 2 + δ ^ 2) + δ) =
        Real.sqrt (z ^ 2 + δ ^ 2) ^ 2 - δ ^ 2 := by
      unfold smoothDist
      ring
    _ = z ^ 2 + δ ^ 2 - δ ^ 2 := by rw [Real.sq_sqrt hnonneg]
    _ = z ^ 2 := by ring

theorem hasDerivAt_smoothDist {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasDerivAt (smoothDist δ) (z / Real.sqrt (z ^ 2 + δ ^ 2)) z := by
  have hpos : 0 < z ^ 2 + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos hδ)
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2 + δ ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).fun_add (hasDerivAt_const z (δ ^ 2))
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt (w ^ 2 + δ ^ 2))
      (2 * z / (2 * Real.sqrt (z ^ 2 + δ ^ 2))) z :=
    hsq.sqrt hpos.ne'
  have hsub : HasDerivAt (smoothDist δ)
      (2 * z / (2 * Real.sqrt (z ^ 2 + δ ^ 2)) - 0) z :=
    hsqrt.fun_sub (hasDerivAt_const z δ)
  rw [sub_zero, mul_div_mul_left z _ two_ne_zero] at hsub
  exact hsub

@[simp]
theorem deriv_smoothDist_zero {δ : ℝ} (hδ : 0 < δ) :
    deriv (smoothDist δ) 0 = 0 := by
  rw [(hasDerivAt_smoothDist hδ 0).deriv, zero_div]

theorem contDiff_smoothDist {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothDist δ) := by
  unfold smoothDist
  refine (((contDiff_id.pow 2).add contDiff_const).sqrt fun z ↦ ?_).sub contDiff_const
  exact (add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_pos hδ)).ne'

/-- Euclidean smooth distance proxy $\sigma_\delta(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2) =
\sqrt{\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2^2 + \delta^2} - \delta$. -/
@[expose]
def smoothNormDist {n : Type*} [Fintype n] (δ : ℝ) (x_eq x : EuclideanSpace ℝ n) : ℝ :=
  smoothDist δ ‖x - x_eq‖

theorem smoothNormDist_def {n : Type*} [Fintype n] (δ : ℝ) (x_eq x : EuclideanSpace ℝ n) :
    smoothNormDist δ x_eq x = smoothDist δ ‖x - x_eq‖ :=
  rfl

@[simp]
theorem smoothNormDist_self {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 ≤ δ)
    (x_eq : EuclideanSpace ℝ n) :
    smoothNormDist δ x_eq x_eq = 0 := by
  simp [smoothNormDist, hδ]

theorem smoothNormDist_nonneg {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 ≤ δ)
    (x_eq x : EuclideanSpace ℝ n) :
    0 ≤ smoothNormDist δ x_eq x :=
  smoothDist_nonneg hδ ‖x - x_eq‖

theorem smoothNormDist_pos {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 < δ)
    {x_eq x : EuclideanSpace ℝ n} (hx : x ≠ x_eq) :
    0 < smoothNormDist δ x_eq x :=
  smoothDist_pos hδ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

theorem smoothNormDist_eq_zero_iff {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 < δ)
    {x_eq x : EuclideanSpace ℝ n} :
    smoothNormDist δ x_eq x = 0 ↔ x = x_eq := by
  rw [smoothNormDist, smoothDist_eq_zero_iff hδ, norm_eq_zero, sub_eq_zero]

theorem hasGradientAt_smoothNormDist {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 < δ)
    (x_eq x : EuclideanSpace ℝ n) :
    HasGradientAt (smoothNormDist δ x_eq)
      ((Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))⁻¹ • (x - x_eq)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hpos : 0 < ‖x - x_eq‖ ^ 2 + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ y - x_eq)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) x :=
    (hasFDerivAt_id x).sub_const x_eq
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ‖y - x_eq‖ ^ 2 + δ ^ 2)
      ((2 • (innerSL ℝ (x - x_eq)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))) + 0) x :=
    hsub.norm_sq.add (hasFDerivAt_const (δ ^ 2) x)
  have hsqrt := hsq.sqrt hpos.ne'
  have hdist : HasFDerivAt (smoothNormDist δ x_eq)
      ((1 / (2 * Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))) •
        ((2 • (innerSL ℝ (x - x_eq)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))) + 0) -
        0) x :=
    hsqrt.sub (hasFDerivAt_const δ x)
  convert hdist using 1
  ext v
  simp only [map_smul, InnerProductSpace.toDual_apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, add_zero,
    sub_zero, smul_eq_mul, nsmul_eq_mul]
  have hne : Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  ring

theorem gradient_smoothNormDist {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 < δ)
    (x_eq x : EuclideanSpace ℝ n) :
    ∇ (smoothNormDist δ x_eq) x =
      (Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))⁻¹ • (x - x_eq) :=
  (hasGradientAt_smoothNormDist hδ x_eq x).gradient

theorem contDiff_smoothNormDist {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 < δ)
    (x_eq : EuclideanSpace ℝ n) :
    ContDiff ℝ 1 (smoothNormDist δ x_eq) := by
  change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ n ↦ Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) - δ)
  refine ((((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt fun x ↦ ?_).sub
    contDiff_const
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)).ne'

/-- Remark 1 (`3-Data-drivenModelReduction.tex`, lines 123--132): the gradient of
$\sigma_\delta(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$ has Euclidean norm strictly bounded by
$1$ for all $\mathbf{x} \in \mathbb{R}^n$ whenever $\delta > 0$. -/
theorem norm_gradient_smoothNormDist_lt_one {n : Type*} [Fintype n] {δ : ℝ} (hδ : 0 < δ)
    (x_eq x : EuclideanSpace ℝ n) :
    ‖∇ (smoothNormDist δ x_eq) x‖ < 1 := by
  have hpos : 0 < Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ))
  rw [gradient_smoothNormDist hδ, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hpos, inv_mul_lt_iff₀ hpos, mul_one]
  have hlt : Real.sqrt (‖x - x_eq‖ ^ 2) < Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_add_of_pos_right (‖x - x_eq‖ ^ 2) (sq_pos_of_pos hδ))
  rwa [Real.sqrt_sq (norm_nonneg (x - x_eq))] at hlt

end SmoothDist

/-! ### 2. The $d$-Differentiable Step Function $h(\sigma)$ and Ratio $g(\sigma)$ -/

section SmoothStep

/-- Polynomial core of the $d$-differentiable step function (Equation (10)):
$P_d(u) = u^{d+1} \sum_{j=0}^d \binom{d+j}{j} \binom{2d+1}{d-j} (-u)^j$. -/
@[expose]
def stepPoly (d : ℕ) (u : ℝ) : ℝ :=
  u ^ (d + 1) * ∑ j ∈ Finset.range (d + 1),
    (Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) * (-u) ^ j

/-- Binomial coefficient identity underlying the derivative of `stepPoly`:
$(d + j + 1) \binom{d+j}{j} \binom{2d+1}{d-j} = (d + 1) \binom{2d+1}{d} \binom{d}{j}$ for
$0 \le j \le d$. -/
theorem mul_choose_mul_choose_eq (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    (d + j + 1) * Nat.choose (d + j) j * Nat.choose (2 * d + 1) (d - j) =
      (d + 1) * Nat.choose (2 * d + 1) d * Nat.choose d j := by
  have h1 : (d + j + 1) * Nat.choose (d + j) j = (d + 1) * Nat.choose (d + j + 1) (d + 1) := by
    have hmul := Nat.choose_mul_succ_eq (d + j) j
    have hsub : d + j + 1 - j = d + 1 := by omega
    have hsymm : Nat.choose (d + j + 1) j = Nat.choose (d + j + 1) (d + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hsub, hsymm] at hmul
    linarith
  have h2 : Nat.choose (2 * d + 1) (d - j) = Nat.choose (2 * d + 1) (d + j + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h3 : Nat.choose (2 * d + 1) (d + j + 1) * Nat.choose (d + j + 1) (d + 1) =
      Nat.choose (2 * d + 1) d * Nat.choose d j := by
    have hcm := Nat.choose_mul (n := 2 * d + 1) (k := d + j + 1) (s := d + 1) (by omega)
    have hsub1 : 2 * d + 1 - (d + 1) = d := by omega
    have hsub2 : d + j + 1 - (d + 1) = j := by omega
    rw [hsub1, hsub2, Nat.choose_symm_half d] at hcm
    exact hcm
  calc
    (d + j + 1) * Nat.choose (d + j) j * Nat.choose (2 * d + 1) (d - j)
      = (d + 1) * (Nat.choose (2 * d + 1) (d + j + 1) * Nat.choose (d + j + 1) (d + 1)) := by
      rw [h1, h2]
      ring
    _ = (d + 1) * Nat.choose (2 * d + 1) d * Nat.choose d j := by
      rw [h3, mul_assoc]

/-- The derivative of `stepPoly d` is $(d+1)\binom{2d+1}{d} u^d (1 - u)^d$. -/
theorem hasDerivAt_stepPoly (d : ℕ) (u : ℝ) :
    HasDerivAt (stepPoly d)
      ((d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * u ^ d * (1 - u) ^ d) u := by
  have hfun : stepPoly d = fun w : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
      (Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) *
        (-1 : ℝ) ^ j * w ^ (d + j + 1) := by
    ext w
    rw [stepPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul w, mul_pow, pow_add, pow_add]
    ring
  rw [hfun]
  have hsum : HasDerivAt (fun w : ℝ ↦ ∑ j ∈ Finset.range (d + 1),
      (Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) *
        (-1 : ℝ) ^ j * w ^ (d + j + 1))
      (∑ j ∈ Finset.range (d + 1),
        (Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) *
          (-1 : ℝ) ^ j * (((d + j + 1 : ℕ) : ℝ) * u ^ (d + j))) u := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_pow (d + j + 1) u).const_mul
      ((Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) * (-1 : ℝ) ^ j)
  convert hsum using 1
  calc
    (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * u ^ d * (1 - u) ^ d
      = (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * u ^ d * ((-u + 1) ^ d) := by
      ring
    _ = (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * u ^ d *
        ∑ j ∈ Finset.range (d + 1), (-u) ^ j * (1 : ℝ) ^ (d - j) * (Nat.choose d j : ℝ) := by
      rw [add_pow]
    _ = ∑ j ∈ Finset.range (d + 1),
        (Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) *
          (-1 : ℝ) ^ j * (((d + j + 1 : ℕ) : ℝ) * u ^ (d + j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hchoose : ((d + j + 1 : ℕ) : ℝ) * (Nat.choose (d + j) j : ℝ) *
          (Nat.choose (2 * d + 1) (d - j) : ℝ) =
          (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (Nat.choose d j : ℝ) := by
        exact_mod_cast mul_choose_mul_choose_eq d hj'
      rw [one_pow, mul_one, neg_eq_neg_one_mul u, mul_pow, pow_add u d j]
      linear_combination ((-1 : ℝ) ^ j * u ^ d * u ^ j) * hchoose.symm

private theorem hasDerivAt_sum_sub_one_aux (d m : ℕ) (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (d + k) k : ℝ) * w ^ (d + 1) * (1 - w) ^ k)
      ((d + 1 : ℝ) * (Nat.choose (d + m + 1) m : ℝ) * u ^ d * (1 - u) ^ m) u := by
  induction m with
  | zero =>
    have h0 : (fun w : ℝ ↦ ∑ k ∈ Finset.range (0 + 1),
        (Nat.choose (d + k) k : ℝ) * w ^ (d + 1) * (1 - w) ^ k) =
        (fun w : ℝ ↦ w ^ (d + 1)) := by
      ext w
      simp
    rw [h0]
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (d + 1) u
  | succ m ih =>
    have hpow1 : HasDerivAt (fun w : ℝ ↦ w ^ (d + 1)) ((d + 1 : ℝ) * u ^ d) u := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (d + 1) u
    have hpow2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ (m + 1))
        (-((m + 1 : ℝ) * (1 - u) ^ m)) u := by
      have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u :=
        (hasDerivAt_id u).const_sub (1 : ℝ)
      have hp := hsub.pow (m + 1)
      convert hp using 1
      push_cast
      ring
    have hterm : HasDerivAt
        (fun w : ℝ ↦ (Nat.choose (d + (m + 1)) (m + 1) : ℝ) *
          (w ^ (d + 1) * (1 - w) ^ (m + 1)))
        ((Nat.choose (d + (m + 1)) (m + 1) : ℝ) *
          (((d + 1 : ℝ) * u ^ d) * (1 - u) ^ (m + 1) +
            u ^ (d + 1) * (-((m + 1 : ℝ) * (1 - u) ^ m)))) u :=
      (hpow1.fun_mul hpow2).const_mul (Nat.choose (d + (m + 1)) (m + 1) : ℝ)
    have hadd := ih.fun_add hterm
    have hfun : (fun w : ℝ ↦ (∑ k ∈ Finset.range (m + 1),
          (Nat.choose (d + k) k : ℝ) * w ^ (d + 1) * (1 - w) ^ k) +
          (Nat.choose (d + (m + 1)) (m + 1) : ℝ) * (w ^ (d + 1) * (1 - w) ^ (m + 1))) =
        (fun w : ℝ ↦ ∑ k ∈ Finset.range (m + 1 + 1),
          (Nat.choose (d + k) k : ℝ) * w ^ (d + 1) * (1 - w) ^ k) := by
      ext w
      rw [Finset.sum_range_succ _ (m + 1), mul_assoc]
    rw [hfun] at hadd
    convert hadd using 1
    have hbinom_nat : Nat.choose (d + m + 1) (m + 1) * (m + 1) =
        Nat.choose (d + m + 1) m * (d + 1) := by
      have h := Nat.choose_succ_right_eq (d + m + 1) m
      have hsub : d + m + 1 - m = d + 1 := by omega
      rwa [hsub] at h
    have hbinom : (Nat.choose (d + (m + 1)) (m + 1) : ℝ) * (m + 1 : ℝ) =
        (Nat.choose (d + m + 1) m : ℝ) * (d + 1 : ℝ) := by
      rw [← Nat.add_assoc d m 1]
      exact_mod_cast hbinom_nat
    have hpascal_nat : Nat.choose (d + (m + 1) + 1) (m + 1) =
        Nat.choose (d + m + 1) m + Nat.choose (d + (m + 1)) (m + 1) := by
      rw [← Nat.add_assoc d m 1]
      exact Nat.choose_succ_succ (d + m + 1) m
    have hpascal : (Nat.choose (d + (m + 1) + 1) (m + 1) : ℝ) =
        (Nat.choose (d + m + 1) m : ℝ) + (Nat.choose (d + (m + 1)) (m + 1) : ℝ) := by
      exact_mod_cast hpascal_nat
    rw [hpascal, pow_succ (1 - u) m]
    linear_combination (u ^ (d + 1) * (1 - u) ^ m) * hbinom

/-- Positive-coefficient representation of `stepPoly`:
$P_d(u) = u^{d+1} \sum_{k=0}^d \binom{d+k}{k} (1 - u)^k$. -/
theorem stepPoly_eq_sum_sub_one (d : ℕ) (u : ℝ) :
    stepPoly d u =
      u ^ (d + 1) * ∑ k ∈ Finset.range (d + 1), (Nat.choose (d + k) k : ℝ) * (1 - u) ^ k := by
  let g : ℝ → ℝ := fun w ↦
    w ^ (d + 1) * ∑ k ∈ Finset.range (d + 1), (Nat.choose (d + k) k : ℝ) * (1 - w) ^ k
  have hg_deriv : ∀ w : ℝ,
      HasDerivAt g ((d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * w ^ d * (1 - w) ^ d) w := by
    intro w
    have hfun : g = fun z : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
        (Nat.choose (d + k) k : ℝ) * z ^ (d + 1) * (1 - z) ^ k := by
      ext z
      dsimp [g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, show 2 * d + 1 = d + d + 1 by omega]
    exact hasDerivAt_sum_sub_one_aux d d w
  have hdiff_deriv : ∀ w : ℝ, HasDerivAt (fun z ↦ stepPoly d z - g z) (0 : ℝ) w := by
    intro w
    simpa using (hasDerivAt_stepPoly d w).fun_sub (hg_deriv w)
  have hmon : Monotone (fun z ↦ stepPoly d z - g z) :=
    monotone_of_hasDerivAt_nonneg hdiff_deriv le_rfl
  have hant : Antitone (fun z ↦ stepPoly d z - g z) :=
    antitone_of_hasDerivAt_nonpos hdiff_deriv le_rfl
  have h0 : stepPoly d 0 - g 0 = 0 := by
    simp [stepPoly, g]
  rcases le_total u 0 with hle | hge
  · linarith [hmon hle, hant hle]
  · linarith [hmon hge, hant hge]

@[simp]
theorem stepPoly_zero (d : ℕ) : stepPoly d 0 = 0 := by
  simp [stepPoly]

@[simp]
theorem stepPoly_one (d : ℕ) : stepPoly d 1 = 1 := by
  rw [stepPoly_eq_sum_sub_one, one_pow, one_mul, sub_self, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [zero_pow hk0, mul_zero]
  · simp

theorem stepPoly_pos (d : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < stepPoly d u := by
  rw [stepPoly_eq_sum_sub_one]
  refine mul_pos (pow_pos hu0 (d + 1)) ?_
  rw [Finset.sum_range_succ']
  refine add_pos_of_nonneg_of_pos ?_ (by simp)
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

theorem strictMonoOn_stepPoly (d : ℕ) :
    StrictMonoOn (stepPoly d) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun u hu ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_stepPoly d w).continuousAt).continuousOn
  · rw [interior_Icc] at hu
    rw [(hasDerivAt_stepPoly d u).deriv]
    have hchoose : 0 < (Nat.choose (2 * d + 1) d : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hd1 : 0 < (d + 1 : ℝ) := by positivity
    exact mul_pos (mul_pos (mul_pos hd1 hchoose) (pow_pos hu.1 d))
      (pow_pos (sub_pos.mpr hu.2) d)

theorem stepPoly_lt_one (d : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    stepPoly d u < 1 := by
  rw [← stepPoly_one d]
  exact strictMonoOn_stepPoly d ⟨hu0.le, hu1.le⟩ ⟨zero_le_one, le_rfl⟩ hu1

/-- The $d$-differentiable step function $h(\sigma)$ from Equation (10). -/
@[expose]
def smoothStep (d : ℕ) (σ_b σ : ℝ) : ℝ :=
  if σ ≤ 0 then 0 else if σ < σ_b then stepPoly d (σ / σ_b) else 1

/-- Analytical derivative of `smoothStep` on $\mathbb{R}$. -/
@[expose]
def smoothStepDeriv (d : ℕ) (σ_b σ : ℝ) : ℝ :=
  if σ ≤ 0 then 0
  else if σ < σ_b then
    (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (σ / σ_b) ^ d * (1 - σ / σ_b) ^ d / σ_b
  else 0

theorem smoothStep_of_nonpos (d : ℕ) (σ_b : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    smoothStep d σ_b σ = 0 := by
  simp [smoothStep, hσ]

theorem smoothStep_of_mem_Ioo (d : ℕ) {σ_b σ : ℝ} (h0 : 0 < σ) (hb : σ < σ_b) :
    smoothStep d σ_b σ = stepPoly d (σ / σ_b) := by
  have hle : ¬ σ ≤ 0 := not_le.mpr h0
  simp [smoothStep, hle, hb]

theorem smoothStep_of_ge (d : ℕ) {σ_b σ : ℝ} (hσb : 0 < σ_b) (hb : σ_b ≤ σ) :
    smoothStep d σ_b σ = 1 := by
  have h0 : ¬ σ ≤ 0 := not_le.mpr (lt_of_lt_of_le hσb hb)
  have hlt : ¬ σ < σ_b := not_lt.mpr hb
  simp [smoothStep, h0, hlt]

theorem smoothStepDeriv_of_nonpos (d : ℕ) (σ_b : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    smoothStepDeriv d σ_b σ = 0 := by
  simp [smoothStepDeriv, hσ]

theorem smoothStepDeriv_of_mem_Ioo (d : ℕ) {σ_b σ : ℝ} (h0 : 0 < σ) (hb : σ < σ_b) :
    smoothStepDeriv d σ_b σ =
      (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) *
        (σ / σ_b) ^ d * (1 - σ / σ_b) ^ d / σ_b := by
  have hle : ¬ σ ≤ 0 := not_le.mpr h0
  simp [smoothStepDeriv, hle, hb]

theorem smoothStepDeriv_of_ge (d : ℕ) {σ_b σ : ℝ} (hσb : 0 < σ_b) (hb : σ_b ≤ σ) :
    smoothStepDeriv d σ_b σ = 0 := by
  have h0 : ¬ σ ≤ 0 := not_le.mpr (lt_of_lt_of_le hσb hb)
  have hlt : ¬ σ < σ_b := not_lt.mpr hb
  simp [smoothStepDeriv, h0, hlt]

theorem smoothStep_nonneg (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) (σ : ℝ) :
    0 ≤ smoothStep d σ_b σ := by
  unfold smoothStep
  split_ifs with h1 h2
  · exact le_rfl
  · have h0 : 0 < σ := not_le.mp h1
    exact (stepPoly_pos d (div_pos h0 hσb) ((div_lt_one hσb).mpr h2)).le
  · exact zero_le_one

theorem smoothStep_le_one (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) (σ : ℝ) :
    smoothStep d σ_b σ ≤ 1 := by
  unfold smoothStep
  split_ifs with h1 h2
  · exact zero_le_one
  · have h0 : 0 < σ := not_le.mp h1
    exact (stepPoly_lt_one d (div_pos h0 hσb) ((div_lt_one hσb).mpr h2)).le
  · exact le_rfl

theorem smoothStep_pos_of_pos (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) {σ : ℝ} (hσ : 0 < σ) :
    0 < smoothStep d σ_b σ := by
  unfold smoothStep
  split_ifs with h1 h2
  · exfalso
    exact (not_le.mpr hσ) h1
  · exact stepPoly_pos d (div_pos hσ hσb) ((div_lt_one hσb).mpr h2)
  · exact zero_lt_one

theorem smoothStep_eq_zero_iff (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) {σ : ℝ} :
    smoothStep d σ_b σ = 0 ↔ σ ≤ 0 := by
  constructor
  · intro h
    by_contra hpos
    exact (smoothStep_pos_of_pos d hσb (not_le.mp hpos)).ne' h
  · exact smoothStep_of_nonpos d σ_b

theorem smoothStep_eq_one_iff (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) {σ : ℝ} :
    smoothStep d σ_b σ = 1 ↔ σ_b ≤ σ := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    rcases le_or_gt σ 0 with hle | hpos
    · rw [smoothStep_of_nonpos d σ_b hle] at h
      exact zero_ne_one h
    · rw [smoothStep_of_mem_Ioo d hpos hlt] at h
      exact (stepPoly_lt_one d (div_pos hpos hσb) ((div_lt_one hσb).mpr hlt)).ne h
  · exact smoothStep_of_ge d hσb

private theorem hasDerivAt_stepPoly_div (d : ℕ) (σ_b σ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ stepPoly d (s / σ_b))
      ((d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (σ / σ_b) ^ d *
        (1 - σ / σ_b) ^ d / σ_b) σ := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / σ_b) (1 / σ_b) σ :=
    (hasDerivAt_id σ).div_const σ_b
  have hcomp := (hasDerivAt_stepPoly d (σ / σ_b)).comp σ hdiv
  rwa [← div_eq_mul_one_div] at hcomp

theorem hasDerivAt_smoothStep {d : ℕ} (hd : 1 ≤ d) {σ_b : ℝ} (hσb : 0 < σ_b) (σ : ℝ) :
    HasDerivAt (smoothStep d σ_b) (smoothStepDeriv d σ_b σ) σ := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  rcases lt_trichotomy σ 0 with hlt0 | rfl | hgt0
  · have hev : smoothStep d σ_b =ᶠ[𝓝 σ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt0] with s hs
      exact smoothStep_of_nonpos d σ_b hs.le
    rw [smoothStepDeriv_of_nonpos d σ_b hlt0.le]
    exact (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [smoothStepDeriv_of_nonpos d σ_b le_rfl]
    have hIic : HasDerivWithinAt (smoothStep d σ_b) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ smoothStep_of_nonpos d σ_b hs) (smoothStep_of_nonpos d σ_b le_rfl)
    have hIci : HasDerivWithinAt (smoothStep d σ_b) 0 (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ stepPoly d (s / σ_b)) 0 (Set.Ici 0) 0 := by
        have h := (hasDerivAt_stepPoly_div d σ_b 0).hasDerivWithinAt (s := Set.Ici 0)
        simpa [zero_pow hd0] using h
      refine hp.congr_of_eventuallyEq ?_ (by simp [smoothStep])
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [gt_mem_nhds hσb] with s hslt hsge
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hsge) with rfl | hspos
      · simp [smoothStep]
      · exact smoothStep_of_mem_Ioo d hspos hslt
    have hunion := hIic.union hIci
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rcases lt_trichotomy σ σ_b with hltb | rfl | hgtb
    · rw [smoothStepDeriv_of_mem_Ioo d hgt0 hltb]
      have hev : smoothStep d σ_b =ᶠ[𝓝 σ] fun s ↦ stepPoly d (s / σ_b) := by
        filter_upwards [Ioo_mem_nhds hgt0 hltb] with s hs
        exact smoothStep_of_mem_Ioo d hs.1 hs.2
      exact (hasDerivAt_stepPoly_div d σ_b σ).congr_of_eventuallyEq hev
    · rw [smoothStepDeriv_of_ge d hgt0 le_rfl]
      have hIic : HasDerivWithinAt (smoothStep d σ) 0 (Set.Iic σ) σ := by
        have hp : HasDerivWithinAt (fun s : ℝ ↦ stepPoly d (s / σ)) 0 (Set.Iic σ) σ := by
          have h := (hasDerivAt_stepPoly_div d σ σ).hasDerivWithinAt (s := Set.Iic σ)
          simpa [div_self hgt0.ne', zero_pow hd0] using h
        refine hp.congr_of_eventuallyEq ?_
          (by simp [smoothStep_of_ge d hgt0 le_rfl, div_self hgt0.ne'])
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [lt_mem_nhds hgt0] with s hspos hsle
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hsle) with rfl | hslt
        · simp [smoothStep_of_ge d hgt0 le_rfl, div_self hgt0.ne']
        · exact smoothStep_of_mem_Ioo d hspos hslt
      have hIci : HasDerivWithinAt (smoothStep d σ) 0 (Set.Ici σ) σ :=
        (hasDerivWithinAt_const σ (Set.Ici σ) (1 : ℝ)).congr
          (fun s hs ↦ smoothStep_of_ge d hgt0 hs) (smoothStep_of_ge d hgt0 le_rfl)
      have hunion := hIic.union hIci
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · rw [smoothStepDeriv_of_ge d hσb hgtb.le]
      have hev : smoothStep d σ_b =ᶠ[𝓝 σ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hgtb] with s hs
        exact smoothStep_of_ge d hσb hs.le
      exact (hasDerivAt_const σ (1 : ℝ)).congr_of_eventuallyEq hev

theorem deriv_smoothStep {d : ℕ} (hd : 1 ≤ d) {σ_b : ℝ} (hσb : 0 < σ_b) (σ : ℝ) :
    deriv (smoothStep d σ_b) σ = smoothStepDeriv d σ_b σ :=
  (hasDerivAt_smoothStep hd hσb σ).deriv

private theorem stepPoly_one_sub (d : ℕ) (u : ℝ) :
    stepPoly d (1 - u) = 1 - stepPoly d u := by
  let f : ℝ → ℝ := fun w ↦ stepPoly d (1 - w) + stepPoly d w
  have hf : ∀ w : ℝ, HasDerivAt f 0 w := fun w ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ stepPoly d (1 - s))
        (-((d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (1 - w) ^ d *
          (1 - (1 - w)) ^ d)) w := by
      have hcomp := (hasDerivAt_stepPoly d (1 - w)).comp w
        ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w))
      change HasDerivAt (fun s : ℝ ↦ stepPoly d (1 - s)) _ w at hcomp
      convert hcomp using 1
      ring
    have h2 := hasDerivAt_stepPoly d w
    convert h1.add h2 using 1
    simp only [sub_sub_cancel]
    ring
  have hconst : f u = f 0 := is_const_of_deriv_eq_zero
    (fun w ↦ (hf w).differentiableAt) (fun w ↦ (hf w).deriv) u 0
  have hf0 : f 0 = 1 := by simp [f]
  linarith [hconst, hf0]

private theorem contDiff_posPart_pow :
    ∀ k : ℕ, ContDiff ℝ k (fun t : ℝ ↦ (max (0 : ℝ) t) ^ (k + 1))
  | 0 => by
    have hc : Continuous (fun t : ℝ ↦ (max (0 : ℝ) t) ^ (0 + 1)) :=
      ((continuous_const (y := (0 : ℝ))).max continuous_id).pow 1
    exact contDiff_zero.mpr hc
  | k + 1 => by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (max (0 : ℝ) s) ^ (k + 2))
        ((k + 2 : ℝ) * (max (0 : ℝ) t) ^ (k + 1)) t := by
      intro t
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hev : (fun s : ℝ ↦ (max (0 : ℝ) s) ^ (k + 2)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [gt_mem_nhds hlt] with s hs
          simp [max_eq_left hs.le]
        rw [max_eq_left hlt.le, zero_pow (Nat.succ_ne_zero k), mul_zero]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · rw [max_self, zero_pow (Nat.succ_ne_zero k), mul_zero]
        have hIic : HasDerivWithinAt (fun s : ℝ ↦ (max (0 : ℝ) s) ^ (k + 2)) 0 (Set.Iic 0) 0 :=
          (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
            (fun s hs ↦ by simp [max_eq_left hs]) (by simp)
        have hIci : HasDerivWithinAt (fun s : ℝ ↦ (max (0 : ℝ) s) ^ (k + 2)) 0 (Set.Ici 0) 0 := by
          have hp : HasDerivWithinAt (fun s : ℝ ↦ s ^ (k + 2)) 0 (Set.Ici 0) 0 := by
            simpa using (hasDerivAt_pow (k + 2) (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
          exact hp.congr (fun s hs ↦ by simp [max_eq_right (Set.mem_Ici.mp hs)]) (by simp)
        have hunion := hIic.union hIci
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · have hev : (fun s : ℝ ↦ (max (0 : ℝ) s) ^ (k + 2)) =ᶠ[𝓝 t] fun s ↦ s ^ (k + 2) := by
          filter_upwards [lt_mem_nhds hgt] with s hs
          rw [max_eq_right hs.le]
        rw [max_eq_right hgt.le]
        have hp := hasDerivAt_pow (k + 2) t
        have hp' : HasDerivAt (fun s : ℝ ↦ s ^ (k + 2)) ((k + 2 : ℝ) * t ^ (k + 1)) t := by
          convert hp using 1
          push_cast
          ring
        exact hp'.congr_of_eventuallyEq hev
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd t).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
    have hderiv : deriv (fun s : ℝ ↦ (max (0 : ℝ) s) ^ (k + 2)) =
        fun t ↦ (k + 2 : ℝ) * (max (0 : ℝ) t) ^ (k + 1) :=
      funext fun t ↦ (hd t).deriv
    rw [hderiv]
    exact contDiff_const.mul (contDiff_posPart_pow k)

/-- The step function $h(\sigma)$ of Equation (10) (`3-Data-drivenModelReduction.tex`, line 90)
is $d$-times continuously differentiable (`ContDiff ℝ d`) on $\mathbb{R}$. -/
theorem contDiff_smoothStep (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) :
    ContDiff ℝ d (smoothStep d σ_b) := by
  let stepQuot : ℝ → ℝ := fun u ↦ ∑ j ∈ Finset.range (d + 1),
    (Nat.choose (d + j) j : ℝ) * (Nat.choose (2 * d + 1) (d - j) : ℝ) * (-u) ^ j
  have hstepQuot_cd : ContDiff ℝ d stepQuot := by
    refine ContDiff.sum fun j _ ↦ ?_
    exact contDiff_const.mul ((contDiff_id.neg).pow j)
  have hleft_cd : ContDiff ℝ d (fun s : ℝ ↦
      (max (0 : ℝ) (s / σ_b)) ^ (d + 1) * stepQuot (s / σ_b)) := by
    have hdiv : ContDiff ℝ d (fun s : ℝ ↦ s / σ_b) := contDiff_id.div_const σ_b
    exact ((contDiff_posPart_pow d).comp hdiv).mul (hstepQuot_cd.comp hdiv)
  have hright_cd : ContDiff ℝ d (fun s : ℝ ↦
      1 - (max (0 : ℝ) (1 - s / σ_b)) ^ (d + 1) * stepQuot (1 - s / σ_b)) := by
    have hsub : ContDiff ℝ d (fun s : ℝ ↦ 1 - s / σ_b) :=
      contDiff_const.sub (contDiff_id.div_const σ_b)
    exact contDiff_const.sub (((contDiff_posPart_pow d).comp hsub).mul (hstepQuot_cd.comp hsub))
  rw [contDiff_iff_contDiffAt]
  intro σ
  rcases lt_or_ge σ σ_b with hlt | hge
  · have hev : smoothStep d σ_b =ᶠ[𝓝 σ]
        fun s ↦ (max (0 : ℝ) (s / σ_b)) ^ (d + 1) * stepQuot (s / σ_b) := by
      filter_upwards [gt_mem_nhds hlt] with s hs
      rcases le_or_gt s 0 with hs0 | hs0
      · have hdiv0 : s / σ_b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 hσb.le
        rw [smoothStep_of_nonpos d σ_b hs0, max_eq_left hdiv0, zero_pow (Nat.succ_ne_zero d),
          zero_mul]
      · have hdiv0 : 0 ≤ s / σ_b := (div_pos hs0 hσb).le
        rw [smoothStep_of_mem_Ioo d hs0 hs, max_eq_right hdiv0, stepPoly]
    exact (hleft_cd.contDiffAt).congr_of_eventuallyEq hev
  · have hgt0 : 0 < σ := lt_of_lt_of_le hσb hge
    have hev : smoothStep d σ_b =ᶠ[𝓝 σ]
        fun s ↦ 1 - (max (0 : ℝ) (1 - s / σ_b)) ^ (d + 1) * stepQuot (1 - s / σ_b) := by
      filter_upwards [lt_mem_nhds hgt0] with s hs0
      rcases lt_or_ge s σ_b with hsb | hsb
      · have hsub0 : 0 ≤ 1 - s / σ_b := sub_nonneg.mpr ((div_lt_one hσb).mpr hsb).le
        rw [smoothStep_of_mem_Ioo d hs0 hsb, max_eq_right hsub0]
        change stepPoly d (s / σ_b) = 1 - stepPoly d (1 - s / σ_b)
        rw [stepPoly_one_sub]
        ring
      · have hsub0 : 1 - s / σ_b ≤ 0 := sub_nonpos.mpr ((one_le_div hσb).mpr hsb)
        rw [smoothStep_of_ge d hσb hsb, max_eq_left hsub0, zero_pow (Nat.succ_ne_zero d),
          zero_mul, sub_zero]
    exact (hright_cd.contDiffAt).congr_of_eventuallyEq hev

theorem deriv_smoothStep_pos {d : ℕ} (hd : 1 ≤ d) {σ_b : ℝ} (hσb : 0 < σ_b) {σ : ℝ}
    (h0 : 0 < σ) (hb : σ < σ_b) :
    0 < deriv (smoothStep d σ_b) σ := by
  rw [deriv_smoothStep hd hσb σ, smoothStepDeriv_of_mem_Ioo d h0 hb]
  have hu0 : 0 < σ / σ_b := div_pos h0 hσb
  have hu1 : 0 < 1 - σ / σ_b := sub_pos.mpr ((div_lt_one hσb).mpr hb)
  have hchoose : 0 < (Nat.choose (2 * d + 1) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hd1 : 0 < (d + 1 : ℝ) := by positivity
  exact div_pos (mul_pos (mul_pos (mul_pos hd1 hchoose) (pow_pos hu0 d)) (pow_pos hu1 d)) hσb

theorem deriv_smoothStep_eq_zero_of_ge {d : ℕ} (hd : 1 ≤ d) {σ_b : ℝ} (hσb : 0 < σ_b)
    {σ : ℝ} (hb : σ_b ≤ σ) :
    deriv (smoothStep d σ_b) σ = 0 := by
  rw [deriv_smoothStep hd hσb σ, smoothStepDeriv_of_ge d hσb hb]

@[simp]
theorem deriv_smoothStep_zero {d : ℕ} (hd : 1 ≤ d) {σ_b : ℝ} (hσb : 0 < σ_b) :
    deriv (smoothStep d σ_b) 0 = 0 := by
  rw [deriv_smoothStep hd hσb 0, smoothStepDeriv_of_nonpos d σ_b le_rfl]

/-- The ratio $g(\sigma)$ from Equation (12). -/
@[expose]
def stepRatio (d : ℕ) (σ_b σ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ j * (d + j + 1 : ℝ) * (Nat.choose (d + j) j : ℝ) *
        (Nat.choose (2 * d + 1) (d - j) : ℝ) * (σ / σ_b) ^ j) /
    (∑ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ j * (Nat.choose (d + j) j : ℝ) *
        (Nat.choose (2 * d + 1) (d - j) : ℝ) * (σ / σ_b) ^ j)

private theorem stepRatio_num_eq (d : ℕ) (u : ℝ) :
    (∑ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ j * (d + j + 1 : ℝ) * (Nat.choose (d + j) j : ℝ) *
        (Nat.choose (2 * d + 1) (d - j) : ℝ) * u ^ j) =
      (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (1 - u) ^ d := by
  calc
    (∑ j ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ j * (d + j + 1 : ℝ) * (Nat.choose (d + j) j : ℝ) *
          (Nat.choose (2 * d + 1) (d - j) : ℝ) * u ^ j)
      = (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) *
          ∑ j ∈ Finset.range (d + 1), (-u) ^ j * (1 : ℝ) ^ (d - j) * (Nat.choose d j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hchoose : ((d + j + 1 : ℕ) : ℝ) * (Nat.choose (d + j) j : ℝ) *
          (Nat.choose (2 * d + 1) (d - j) : ℝ) =
          (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (Nat.choose d j : ℝ) := by
        exact_mod_cast mul_choose_mul_choose_eq d hj'
      push_cast at hchoose
      rw [one_pow, mul_one, neg_eq_neg_one_mul u, mul_pow]
      linear_combination ((-1 : ℝ) ^ j * u ^ j) * hchoose
    _ = (d + 1 : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * (1 - u) ^ d := by
      rw [← add_pow (-u) 1 d]
      ring

private theorem mul_stepRatio_denom_eq_stepPoly (d : ℕ) (u : ℝ) :
    u ^ (d + 1) * (∑ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ j * (Nat.choose (d + j) j : ℝ) *
        (Nat.choose (2 * d + 1) (d - j) : ℝ) * u ^ j) =
      stepPoly d u := by
  unfold stepPoly
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_eq_neg_one_mul u, mul_pow]
  ring

/-- Factorization $h'(\sigma) = g(\sigma) \frac{h(\sigma)}{\sigma}$ on $(0, \sigma_b)$
(Section III-B, line 111 and Equation (12)). -/
theorem deriv_smoothStep_eq_stepRatio_mul {d : ℕ} (hd : 1 ≤ d) {σ_b : ℝ} (hσb : 0 < σ_b)
    {σ : ℝ} (h0 : 0 < σ) (hb : σ < σ_b) :
    deriv (smoothStep d σ_b) σ = stepRatio d σ_b σ * (smoothStep d σ_b σ / σ) := by
  rw [deriv_smoothStep hd hσb σ, smoothStepDeriv_of_mem_Ioo d h0 hb,
    smoothStep_of_mem_Ioo d h0 hb, stepRatio, stepRatio_num_eq,
    ← mul_stepRatio_denom_eq_stepPoly d (σ / σ_b)]
  set D := ∑ j ∈ Finset.range (d + 1),
    (-1 : ℝ) ^ j * (Nat.choose (d + j) j : ℝ) *
      (Nat.choose (2 * d + 1) (d - j) : ℝ) * (σ / σ_b) ^ j
  have hpoly_pos : 0 < (σ / σ_b) ^ (d + 1) * D := by
    rw [mul_stepRatio_denom_eq_stepPoly]
    exact stepPoly_pos d (div_pos h0 hσb) ((div_lt_one hσb).mpr hb)
  have hD_ne : D ≠ 0 := right_ne_zero_of_mul hpoly_pos.ne'
  have hσ_ne : σ ≠ 0 := h0.ne'
  have hσb_ne : σ_b ≠ 0 := hσb.ne'
  rw [pow_succ (σ / σ_b) d]
  field_simp [hD_ne, hσ_ne, hσb_ne]

@[simp]
theorem stepRatio_zero (d : ℕ) (σ_b : ℝ) :
    stepRatio d σ_b 0 = (d + 1 : ℝ) := by
  rw [stepRatio, zero_div, stepRatio_num_eq]
  have hdenom : (∑ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ j * (Nat.choose (d + j) j : ℝ) *
        (Nat.choose (2 * d + 1) (d - j) : ℝ) * (0 : ℝ) ^ j) =
      (Nat.choose (2 * d + 1) d : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [zero_pow hj0, mul_zero]
    · simp
  rw [hdenom, sub_zero, one_pow, mul_one]
  have hchoose_ne : (Nat.choose (2 * d + 1) d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact mul_div_cancel_right₀ (d + 1 : ℝ) hchoose_ne

theorem stepRatio_zero_pos (d : ℕ) (σ_b : ℝ) :
    0 < stepRatio d σ_b 0 := by
  rw [stepRatio_zero]
  positivity

theorem continuousAt_stepRatio_zero (d : ℕ) {σ_b : ℝ} (hσb : 0 < σ_b) :
    ContinuousAt (stepRatio d σ_b) 0 := by
  have h0 : (0 : ℝ) / σ_b = 0 := by
    calc
      (0 : ℝ) / σ_b = 0 * (σ_b / σ_b) := by ring
      _ = 0 * 1 := by rw [div_self hσb.ne']
      _ = 0 := mul_one 0
  have hdenom0 : (∑ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ j * (Nat.choose (d + j) j : ℝ) *
        (Nat.choose (2 * d + 1) (d - j) : ℝ) * (0 / σ_b) ^ j) ≠ 0 := by
    rw [h0, Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, tsub_zero,
        mul_one]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    · intro j _ hj0
      rw [zero_pow hj0, mul_zero]
    · simp
  unfold stepRatio
  refine ContinuousAt.div ?_ ?_ hdenom0
  · exact (HasDerivAt.fun_sum fun j _ ↦
      (((hasDerivAt_id (0 : ℝ)).div_const σ_b).pow j).const_mul
        ((-1 : ℝ) ^ j * (d + j + 1 : ℝ) * (Nat.choose (d + j) j : ℝ) *
          (Nat.choose (2 * d + 1) (d - j) : ℝ))).continuousAt
  · exact (HasDerivAt.fun_sum fun j _ ↦
      (((hasDerivAt_id (0 : ℝ)).div_const σ_b).pow j).const_mul
        ((-1 : ℝ) ^ j * (Nat.choose (d + j) j : ℝ) *
          (Nat.choose (2 * d + 1) (d - j) : ℝ))).continuousAt

end SmoothStep

/-! ### 3. Single-Equilibrium Proposed Neural Hamiltonian and Remark 2 -/

section SingleEquilibrium

variable {n : Type*} [Fintype n]

private theorem hasGradientAt_comp_hasDerivAt {g : EuclideanSpace ℝ n → ℝ}
    {g' : EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n} {h : ℝ → ℝ} {h' : ℝ}
    (hh : HasDerivAt h h' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ h (g y)) (h' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hh.comp_hasFDerivAt x hg.hasFDerivAt

private theorem hasGradientAt_fun_mul {f g : EuclideanSpace ℝ n → ℝ}
    {f' g' : EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (g x • f' + f x • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, add_comm]
  exact hf.hasFDerivAt.mul hg.hasFDerivAt

private theorem hasGradientAt_fun_add {f g : EuclideanSpace ℝ n → ℝ}
    {f' g' : EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private theorem hasGradientAt_fun_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ n → ℝ} {f' : ι → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

/-- Proposed single-equilibrium neural Hamiltonian (Equation (6)):
$\hat{H}(\mathbf{x}) = \mathbf{NN}_H(\mathbf{x}) h(\sigma(\|\mathbf{x} -
\mathbf{x}_{\mathrm{eq}}\|_2))$. -/
@[expose]
def neuralHamiltonian (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq x : EuclideanSpace ℝ n) : ℝ :=
  nnH x * smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x)

theorem neuralHamiltonian_def (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq x : EuclideanSpace ℝ n) :
    neuralHamiltonian nnH d b δ x_eq x =
      nnH x * smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x) :=
  rfl

theorem neuralHamiltonian_nonneg {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ∀ x, 0 ≤ nnH x)
    (d : ℕ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq x : EuclideanSpace ℝ n) :
    0 ≤ neuralHamiltonian nnH d b δ x_eq x :=
  mul_nonneg (hnnH x) (smoothStep_nonneg d (smoothDist_pos hδ hb.ne') _)

@[simp]
theorem neuralHamiltonian_eq_zero_at_eq (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (x_eq : EuclideanSpace ℝ n) :
    neuralHamiltonian nnH d b δ x_eq x_eq = 0 := by
  rw [neuralHamiltonian, smoothNormDist_self hδ, smoothStep_of_nonpos d _ le_rfl, mul_zero]

theorem neuralHamiltonian_pos_of_ne {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ∀ x, 0 < nnH x)
    (d : ℕ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {x_eq x : EuclideanSpace ℝ n} (hx : x ≠ x_eq) :
    0 < neuralHamiltonian nnH d b δ x_eq x :=
  mul_pos (hnnH x) (smoothStep_pos_of_pos d (smoothDist_pos hδ hb.ne') (smoothNormDist_pos hδ hx))

theorem neuralHamiltonian_eq_nnH_of_ge (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {x_eq x : EuclideanSpace ℝ n} (hge : b ≤ ‖x - x_eq‖) :
    neuralHamiltonian nnH d b δ x_eq x = nnH x := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσge : smoothDist δ b ≤ smoothNormDist δ x_eq x :=
    (smoothDist_le_iff hδ hb.le (norm_nonneg _)).mpr hge
  rw [neuralHamiltonian, smoothStep_of_ge d hσb hσge, mul_one]

/-- Gradient of the proposed single-equilibrium neural Hamiltonian (Equation (11)). -/
theorem hasGradientAt_neuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) {x : EuclideanSpace ℝ n}
    (hnnH : DifferentiableAt ℝ nnH x) :
    HasGradientAt (neuralHamiltonian nnH d b δ x_eq)
      (smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x) • ∇ nnH x +
        (nnH x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) /
          Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2)) • (x - x_eq)) x := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hstep : HasGradientAt
      (fun y ↦ smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq y))
      (deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) •
        ((Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))⁻¹ • (x - x_eq))) x := by
    have hd_step := hasDerivAt_smoothStep hd hσb (smoothNormDist δ x_eq x)
    rw [← deriv_smoothStep hd hσb] at hd_step
    exact hasGradientAt_comp_hasDerivAt hd_step (hasGradientAt_smoothNormDist hδ x_eq x)
  have hprod := hasGradientAt_fun_mul hnnH.hasGradientAt hstep
  change HasGradientAt
    (fun y ↦ nnH y * smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq y)) _ x
  convert hprod using 1
  rw [smul_smul, smul_smul, div_eq_mul_inv]

/-- Closed-form gradient expression for the single-equilibrium neural Hamiltonian
(Equation (11)). -/
theorem gradient_neuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) {x : EuclideanSpace ℝ n}
    (hnnH : DifferentiableAt ℝ nnH x) :
    ∇ (neuralHamiltonian nnH d b δ x_eq) x =
      smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x) • ∇ nnH x +
        (nnH x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) /
          Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2)) • (x - x_eq) :=
  (hasGradientAt_neuralHamiltonian hd hb hδ x_eq hnnH).gradient

theorem contDiff_neuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) (hnnH : ContDiff ℝ 1 nnH) :
    ContDiff ℝ 1 (neuralHamiltonian nnH d b δ x_eq) :=
  hnnH.mul (((contDiff_smoothStep d (smoothDist_pos hδ hb.ne')).of_le
    (by exact_mod_cast hd)).comp (contDiff_smoothNormDist hδ x_eq))

/-- The proposed neural Hamiltonian has exact zero gradient at $\mathbf{x}_{\mathrm{eq}}$. -/
theorem gradient_neuralHamiltonian_at_eq {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n)
    (hnnH : DifferentiableAt ℝ nnH x_eq) :
    ∇ (neuralHamiltonian nnH d b δ x_eq) x_eq = 0 := by
  rw [gradient_neuralHamiltonian hd hb hδ x_eq hnnH, smoothNormDist_self hδ.le,
    smoothStep_of_nonpos d _ le_rfl, zero_smul, sub_self, smul_zero, add_zero]

/-- Outside the active neighborhood ($\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2 \ge b$), the
gradient of $\hat{H}$ coincides with $\nabla_{\mathbf{x}} \mathbf{NN}_H(\mathbf{x})$. -/
theorem gradient_neuralHamiltonian_eq_of_ge {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {x_eq x : EuclideanSpace ℝ n}
    (hnnH : DifferentiableAt ℝ nnH x) (hge : b ≤ ‖x - x_eq‖) :
    ∇ (neuralHamiltonian nnH d b δ x_eq) x = ∇ nnH x := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσge : smoothDist δ b ≤ smoothNormDist δ x_eq x :=
    (smoothDist_le_iff hδ hb.le (norm_nonneg _)).mpr hge
  rw [gradient_neuralHamiltonian hd hb hδ x_eq hnnH, smoothStep_of_ge d hσb hσge,
    deriv_smoothStep_eq_zero_of_ge hd hσb hσge, one_smul, mul_zero, zero_div, zero_smul, add_zero]

/-- Local relaxation term $g(\mathbf{x}) = w(\mathbf{x}) (1 - h(\sigma(\|\mathbf{x} -
\mathbf{x}_{\mathrm{eq}}\|_2)))$ from Remark 2. -/
@[expose]
def relaxationTerm (w : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq x : EuclideanSpace ℝ n) : ℝ :=
  w x * (1 - smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x))

/-- Relaxed neural Hamiltonian $\hat{H}(\mathbf{x}) = \mathbf{NN}_H(\mathbf{x}) h(\sigma) +
w(\mathbf{x})(1 - h(\sigma))$ from Remark 2. -/
@[expose]
def relaxedNeuralHamiltonian (nnH w : EuclideanSpace ℝ n → ℝ) (d : ℕ) (b δ : ℝ)
    (x_eq x : EuclideanSpace ℝ n) : ℝ :=
  neuralHamiltonian nnH d b δ x_eq x + relaxationTerm w d b δ x_eq x

theorem relaxationTerm_eq_zero_of_ge (w : EuclideanSpace ℝ n → ℝ) (d : ℕ)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {x_eq x : EuclideanSpace ℝ n} (hge : b ≤ ‖x - x_eq‖) :
    relaxationTerm w d b δ x_eq x = 0 := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσge : smoothDist δ b ≤ smoothNormDist δ x_eq x :=
    (smoothDist_le_iff hδ hb.le (norm_nonneg _)).mpr hge
  rw [relaxationTerm, smoothStep_of_ge d hσb hσge, sub_self, mul_zero]

private theorem hasGradientAt_relaxationTerm {w : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n) {x : EuclideanSpace ℝ n}
    (hw : DifferentiableAt ℝ w x) :
    HasGradientAt (relaxationTerm w d b δ x_eq)
      ((1 - smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq x)) • ∇ w x +
        (-(w x * deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x) /
          Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))) • (x - x_eq)) x := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hstep : HasGradientAt
      (fun y ↦ 1 - smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq y))
      ((-deriv (smoothStep d (smoothDist δ b)) (smoothNormDist δ x_eq x)) •
        ((Real.sqrt (‖x - x_eq‖ ^ 2 + δ ^ 2))⁻¹ • (x - x_eq))) x := by
    have hd_step := (hasDerivAt_smoothStep hd hσb (smoothNormDist δ x_eq x)).const_sub (1 : ℝ)
    rw [← deriv_smoothStep hd hσb] at hd_step
    exact hasGradientAt_comp_hasDerivAt
      (h := fun s ↦ 1 - smoothStep d (smoothDist δ b) s)
      hd_step (hasGradientAt_smoothNormDist hδ x_eq x)
  have hprod := hasGradientAt_fun_mul hw.hasGradientAt hstep
  change HasGradientAt
    (fun y ↦ w y * (1 - smoothStep d (smoothDist δ b) (smoothNormDist δ x_eq y))) _ x
  convert hprod using 1
  rw [smul_smul, smul_smul]
  congr 2
  ring

theorem gradient_relaxationTerm_eq_zero_of_ge {w : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {x_eq x : EuclideanSpace ℝ n}
    (hw : DifferentiableAt ℝ w x) (hge : b ≤ ‖x - x_eq‖) :
    ∇ (relaxationTerm w d b δ x_eq) x = 0 := by
  have hσb : 0 < smoothDist δ b := smoothDist_pos hδ hb.ne'
  have hσge : smoothDist δ b ≤ smoothNormDist δ x_eq x :=
    (smoothDist_le_iff hδ hb.le (norm_nonneg _)).mpr hge
  rw [(hasGradientAt_relaxationTerm hd hb hδ x_eq hw).gradient, smoothStep_of_ge d hσb hσge,
    deriv_smoothStep_eq_zero_of_ge hd hσb hσge, sub_self, zero_smul, mul_zero, zero_div, neg_zero,
    zero_smul, add_zero]

theorem gradient_relaxedNeuralHamiltonian_at_eq {nnH w : EuclideanSpace ℝ n → ℝ} {d : ℕ}
    (hd : 1 ≤ d) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (x_eq : EuclideanSpace ℝ n)
    (hnnH : DifferentiableAt ℝ nnH x_eq) (hw : DifferentiableAt ℝ w x_eq)
    (hw_grad : ∇ w x_eq = 0) :
    ∇ (relaxedNeuralHamiltonian nnH w d b δ x_eq) x_eq = 0 := by
  have hgrad := (hasGradientAt_fun_add (hasGradientAt_neuralHamiltonian hd hb hδ x_eq hnnH)
    (hasGradientAt_relaxationTerm hd hb hδ x_eq hw)).gradient
  rw [show (fun y ↦ neuralHamiltonian nnH d b δ x_eq y + relaxationTerm w d b δ x_eq y) =
      relaxedNeuralHamiltonian nnH w d b δ x_eq from rfl] at hgrad
  rw [hgrad, smoothNormDist_self hδ.le, smoothStep_of_nonpos d _ le_rfl, hw_grad]
  simp

end SingleEquilibrium

/-! ### 4. Multi-Equilibrium Proposed Neural Hamiltonian (Section III-D) -/

section MultiEquilibrium

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Multi-equilibrium step factor $h_\Sigma(\mathbf{x}) = \sum_{i=1}^{n_{\mathrm{eq}}}
h_i(\sigma_i) - n_{\mathrm{eq}} + 1$ from Equation (15). -/
@[expose]
def multiStepFactor (d : ℕ) (δ : ℝ) (x_eq : ι → EuclideanSpace ℝ n) (b : ι → ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  (∑ i : ι, smoothStep d (smoothDist δ (b i)) (smoothNormDist δ (x_eq i) x)) -
    (Fintype.card ι : ℝ) + 1

/-- Multi-equilibrium proposed neural Hamiltonian $\hat{H}_{\mathrm{mul}}(\mathbf{x}) =
\mathbf{NN}_H(\mathbf{x}) h_\Sigma(\mathbf{x})$ from Equation (15). -/
@[expose]
def multiNeuralHamiltonian (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) (δ : ℝ)
    (x_eq : ι → EuclideanSpace ℝ n) (b : ι → ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  nnH x * multiStepFactor d δ x_eq b x

omit [Fintype ι] in
/-- When the active closed balls $\Omega_{b_i} = \mathcal{B}(\mathbf{x}_{\mathrm{eq}}^{(i)}, b_i)$
are pairwise disjoint, any point $\mathbf{x} \in \Omega_{b_i}$ lies strictly outside $\Omega_{b_j}$
for $j \neq i$, so $h_j(\sigma_j(\mathbf{x})) = 1$ and $h_j'(\sigma_j(\mathbf{x})) = 0$. -/
theorem smoothStep_other_eq_one_of_mem_closedBall {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    {i j : ι} (hij : j ≠ i) {x : EuclideanSpace ℝ n}
    (hx : x ∈ Metric.closedBall (x_eq i) (b i)) :
    b j < ‖x - x_eq j‖ ∧
      smoothStep d (smoothDist δ (b j)) (smoothNormDist δ (x_eq j) x) = 1 ∧
      deriv (smoothStep d (smoothDist δ (b j))) (smoothNormDist δ (x_eq j) x) = 0 := by
  have hlt : b j < ‖x - x_eq j‖ := by
    by_contra hle
    rw [not_lt, ← dist_eq_norm, ← Metric.mem_closedBall] at hle
    exact Set.disjoint_left.mp (hdisj hij.symm) hx hle
  have hσb : 0 < smoothDist δ (b j) := smoothDist_pos hδ (hb j).ne'
  have hσge : smoothDist δ (b j) ≤ smoothNormDist δ (x_eq j) x :=
    (smoothDist_le_iff hδ (hb j).le (norm_nonneg _)).mpr hlt.le
  exact ⟨hlt, smoothStep_of_ge d hσb hσge, deriv_smoothStep_eq_zero_of_ge hd hσb hσge⟩

private theorem multiStepFactor_eq_one_sub_sum (d : ℕ) (δ : ℝ)
    (x_eq : ι → EuclideanSpace ℝ n) (b : ι → ℝ) (x : EuclideanSpace ℝ n) :
    multiStepFactor d δ x_eq b x =
      1 - ∑ j : ι, (1 - smoothStep d (smoothDist δ (b j)) (smoothNormDist δ (x_eq j) x)) := by
  unfold multiStepFactor
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- On the $i$-th active ball $\Omega_{b_i}$, $h_\Sigma(\mathbf{x})$ reduces to the $i$-th step
function $h_i(\sigma_i(\mathbf{x}))$. -/
theorem multiStepFactor_eq_on_closedBall (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    {i : ι} {x : EuclideanSpace ℝ n} (hx : x ∈ Metric.closedBall (x_eq i) (b i)) :
    multiStepFactor d δ x_eq b x =
      smoothStep d (smoothDist δ (b i)) (smoothNormDist δ (x_eq i) x) := by
  rw [multiStepFactor_eq_one_sub_sum, Finset.sum_eq_single i]
  · ring
  · intro j _ hij
    have hlt : b j < ‖x - x_eq j‖ := by
      by_contra hle
      rw [not_lt, ← dist_eq_norm, ← Metric.mem_closedBall] at hle
      exact Set.disjoint_left.mp (hdisj hij.symm) hx hle
    have hσb : 0 < smoothDist δ (b j) := smoothDist_pos hδ (hb j).ne'
    have hσge : smoothDist δ (b j) ≤ smoothNormDist δ (x_eq j) x :=
      (smoothDist_le_iff hδ (hb j).le (norm_nonneg _)).mpr hlt.le
    rw [smoothStep_of_ge d hσb hσge, sub_self]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- On each active ball $\Omega_{b_i}$, the multi-equilibrium neural Hamiltonian coincides with the
single-equilibrium neural Hamiltonian centered at $\mathbf{x}_{\mathrm{eq}}^{(i)}$. -/
theorem multiNeuralHamiltonian_eq_neuralHamiltonian_on_closedBall
    (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    {i : ι} {x : EuclideanSpace ℝ n} (hx : x ∈ Metric.closedBall (x_eq i) (b i)) :
    multiNeuralHamiltonian nnH d δ x_eq b x =
      neuralHamiltonian nnH d (b i) δ (x_eq i) x := by
  rw [multiNeuralHamiltonian, neuralHamiltonian,
    multiStepFactor_eq_on_closedBall d hδ hb hdisj hx]

/-- When the active closed balls $\Omega_{b_i}$ are pairwise disjoint and $\mathbf{NN}_H(\mathbf{x})
\ge 0$, the multi-equilibrium neural Hamiltonian $\hat{H}_{\mathrm{mul}}(\mathbf{x})$ is globally
nonnegative on $\mathbb{R}^n$. -/
theorem multiNeuralHamiltonian_nonneg {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ∀ x, 0 ≤ nnH x)
    (d : ℕ) {δ : ℝ} (hδ : 0 < δ) {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ}
    (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (x : EuclideanSpace ℝ n) :
    0 ≤ multiNeuralHamiltonian nnH d δ x_eq b x := by
  by_cases hmem : ∃ i : ι, x ∈ Metric.closedBall (x_eq i) (b i)
  · rcases hmem with ⟨i, hi⟩
    rw [multiNeuralHamiltonian_eq_neuralHamiltonian_on_closedBall nnH d hδ hb hdisj hi]
    exact neuralHamiltonian_nonneg hnnH d (hb i) hδ (x_eq i) x
  · rw [not_exists] at hmem
    rw [multiNeuralHamiltonian, multiStepFactor_eq_one_sub_sum]
    have hsum0 : (∑ j : ι,
        (1 - smoothStep d (smoothDist δ (b j)) (smoothNormDist δ (x_eq j) x))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : b j < ‖x - x_eq j‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmem j
      have hσb : 0 < smoothDist δ (b j) := smoothDist_pos hδ (hb j).ne'
      have hσge : smoothDist δ (b j) ≤ smoothNormDist δ (x_eq j) x :=
        (smoothDist_le_iff hδ (hb j).le (norm_nonneg _)).mpr hj.le
      rw [smoothStep_of_ge d hσb hσge, sub_self]
    rw [hsum0, sub_zero, mul_one]
    exact hnnH x

theorem multiNeuralHamiltonian_at_eq (nnH : EuclideanSpace ℝ n → ℝ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (i : ι) :
    multiNeuralHamiltonian nnH d δ x_eq b (x_eq i) = 0 := by
  have hmem : x_eq i ∈ Metric.closedBall (x_eq i) (b i) :=
    Metric.mem_closedBall_self (hb i).le
  rw [multiNeuralHamiltonian_eq_neuralHamiltonian_on_closedBall nnH d hδ hb hdisj hmem,
    neuralHamiltonian_eq_zero_at_eq nnH d (b i) hδ.le (x_eq i)]

theorem multiNeuralHamiltonian_pos_on_punctured_closedBall
    {nnH : EuclideanSpace ℝ n → ℝ} (hnnH : ∀ x, 0 < nnH x) (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    {i : ι} {x : EuclideanSpace ℝ n}
    (hx : x ∈ Metric.closedBall (x_eq i) (b i) \ {x_eq i}) :
    0 < multiNeuralHamiltonian nnH d δ x_eq b x := by
  rw [multiNeuralHamiltonian_eq_neuralHamiltonian_on_closedBall nnH d hδ hb hdisj hx.1]
  exact neuralHamiltonian_pos_of_ne hnnH d (hb i) hδ hx.2

theorem contDiff_multiNeuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (x_eq : ι → EuclideanSpace ℝ n) {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hnnH : ContDiff ℝ 1 nnH) :
    ContDiff ℝ 1 (multiNeuralHamiltonian nnH d δ x_eq b) := by
  refine hnnH.mul (((ContDiff.sum fun i _ ↦ ?_).sub contDiff_const).add contDiff_const)
  exact ((contDiff_smoothStep d (smoothDist_pos hδ (hb i).ne')).of_le
    (by exact_mod_cast hd)).comp (contDiff_smoothNormDist hδ (x_eq i))

private theorem hasGradientAt_multiNeuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ}
    (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (x_eq : ι → EuclideanSpace ℝ n) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) {x : EuclideanSpace ℝ n} (hnnH : DifferentiableAt ℝ nnH x) :
    HasGradientAt (multiNeuralHamiltonian nnH d δ x_eq b)
      (multiStepFactor d δ x_eq b x • ∇ nnH x +
        ∑ i : ι, (nnH x * deriv (smoothStep d (smoothDist δ (b i)))
          (smoothNormDist δ (x_eq i) x) /
          Real.sqrt (‖x - x_eq i‖ ^ 2 + δ ^ 2)) • (x - x_eq i)) x := by
  have hsum : HasGradientAt
      (fun y ↦ ∑ i : ι, smoothStep d (smoothDist δ (b i)) (smoothNormDist δ (x_eq i) y))
      (∑ i : ι, deriv (smoothStep d (smoothDist δ (b i))) (smoothNormDist δ (x_eq i) x) •
        ((Real.sqrt (‖x - x_eq i‖ ^ 2 + δ ^ 2))⁻¹ • (x - x_eq i))) x := by
    refine hasGradientAt_fun_sum Finset.univ fun i _ ↦ ?_
    have hσb : 0 < smoothDist δ (b i) := smoothDist_pos hδ (hb i).ne'
    have hd_step := hasDerivAt_smoothStep hd hσb (smoothNormDist δ (x_eq i) x)
    rw [← deriv_smoothStep hd hσb] at hd_step
    exact hasGradientAt_comp_hasDerivAt hd_step (hasGradientAt_smoothNormDist hδ (x_eq i) x)
  have hfactor : HasGradientAt (multiStepFactor d δ x_eq b)
      (∑ i : ι, deriv (smoothStep d (smoothDist δ (b i))) (smoothNormDist δ (x_eq i) x) •
        ((Real.sqrt (‖x - x_eq i‖ ^ 2 + δ ^ 2))⁻¹ • (x - x_eq i))) x := by
    have hfun : multiStepFactor d δ x_eq b =
        fun y ↦ (∑ i : ι, smoothStep d (smoothDist δ (b i)) (smoothNormDist δ (x_eq i) y)) +
          (-(Fintype.card ι : ℝ) + 1) := by
      ext y
      unfold multiStepFactor
      ring
    rw [hfun]
    have hconst : HasGradientAt (fun _ : EuclideanSpace ℝ n ↦ -(Fintype.card ι : ℝ) + 1) 0 x :=
      hasGradientAt_const x (-(Fintype.card ι : ℝ) + 1)
    simpa using hasGradientAt_fun_add hsum hconst
  have hprod := hasGradientAt_fun_mul hnnH.hasGradientAt hfactor
  change HasGradientAt (fun y ↦ nnH y * multiStepFactor d δ x_eq b y) _ x
  convert hprod using 1
  rw [Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, div_eq_mul_inv]

/-- Closed-form gradient expression for the multi-equilibrium neural Hamiltonian
(Equation (17)). -/
theorem gradient_multiNeuralHamiltonian {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (x_eq : ι → EuclideanSpace ℝ n) {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    {x : EuclideanSpace ℝ n} (hnnH : DifferentiableAt ℝ nnH x) :
    ∇ (multiNeuralHamiltonian nnH d δ x_eq b) x =
      multiStepFactor d δ x_eq b x • ∇ nnH x +
        ∑ i : ι, (nnH x * deriv (smoothStep d (smoothDist δ (b i)))
          (smoothNormDist δ (x_eq i) x) /
          Real.sqrt (‖x - x_eq i‖ ^ 2 + δ ^ 2)) • (x - x_eq i) :=
  (hasGradientAt_multiNeuralHamiltonian hd hδ x_eq hb hnnH).gradient

/-- On each active ball $\Omega_{b_i}$, the multi-equilibrium gradient (Equation (17)) reduces to
the single-equilibrium gradient (Equation (11)) centered at $\mathbf{x}_{\mathrm{eq}}^{(i)}$. -/
theorem gradient_multiNeuralHamiltonian_eq_on_closedBall
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    {i : ι} {x : EuclideanSpace ℝ n} (hnnH : DifferentiableAt ℝ nnH x)
    (hx : x ∈ Metric.closedBall (x_eq i) (b i)) :
    ∇ (multiNeuralHamiltonian nnH d δ x_eq b) x =
      smoothStep d (smoothDist δ (b i)) (smoothNormDist δ (x_eq i) x) • ∇ nnH x +
        (nnH x * deriv (smoothStep d (smoothDist δ (b i)))
          (smoothNormDist δ (x_eq i) x) /
          Real.sqrt (‖x - x_eq i‖ ^ 2 + δ ^ 2)) • (x - x_eq i) := by
  rw [gradient_multiNeuralHamiltonian hd hδ x_eq hb hnnH,
    multiStepFactor_eq_on_closedBall d hδ hb hdisj hx]
  congr 1
  rw [Finset.sum_eq_single i]
  · intro j _ hij
    have hderiv0 := (smoothStep_other_eq_one_of_mem_closedBall hd hδ hb hdisj hij hx).2.2
    rw [hderiv0, mul_zero, zero_div, zero_smul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- At each equilibrium $\mathbf{x}_{\mathrm{eq}}^{(i)}$, the gradient of the multi-equilibrium
neural Hamiltonian vanishes:
$\nabla_{\mathbf{x}} \hat{H}_{\mathrm{mul}}(\mathbf{x}_{\mathrm{eq}}^{(i)}) = \mathbf{0}$. -/
theorem gradient_multiNeuralHamiltonian_at_eq
    {nnH : EuclideanSpace ℝ n → ℝ} {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {x_eq : ι → EuclideanSpace ℝ n} {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Metric.closedBall (x_eq i) (b i)) (Metric.closedBall (x_eq j) (b j)))
    (i : ι) (hnnH : DifferentiableAt ℝ nnH (x_eq i)) :
    ∇ (multiNeuralHamiltonian nnH d δ x_eq b) (x_eq i) = 0 := by
  have hmem : x_eq i ∈ Metric.closedBall (x_eq i) (b i) :=
    Metric.mem_closedBall_self (hb i).le
  rw [gradient_multiNeuralHamiltonian_eq_on_closedBall hd hδ hb hdisj hnnH hmem,
    smoothNormDist_self hδ.le, smoothStep_of_nonpos d _ le_rfl, zero_smul, sub_self, smul_zero,
    add_zero]

end MultiEquilibrium

end

end Papers.arxiv_2604_13297
