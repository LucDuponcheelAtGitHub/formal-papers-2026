module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.Applications
public import PaperLib.Analysis.Fourier.WienerAlgebra

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Discrete Bourgain–Morrey Spaces: Linear and Nonlinear Difference Equations

This module formalizes Subsections 7.4, 7.5, and 7.6 of Villegas Acuña (`arXiv:2602.00322v2`)
under standard Lean axioms:

* **Subsection 7.4 (Linear convolution-type difference equations)**:
  - Small-kernel solvability (Proposition 7.6): for $k \in \ell^1(\mathbb{Z})$ with
    $\|k\|_{\ell^1} < 1$, invertibility of $I - T_k$ on $\ell^p_{q, r}(\mathbb{Z})$ via the
    Neumann series $\sum_{m = 0}^\infty T_k^m$ (`isUnit_one_sub_convOp_of_norm_lt_one`,
    `hasSum_pow_convOp_apply`), uniqueness of solutions (`eq_inv_apply_of_one_sub_convOp_apply_eq`),
    and explicit stability estimates under `centeredNorm` and the dyadic norm.
  - Continuous $2\pi$-periodic Fourier symbol $\widehat{k}(\theta) = \sum_{n \in \mathbb{Z}}
    k(n) e^{-i n \theta}$ (`fourierSymbol`, `continuous_fourierSymbol`,
    `fourierSymbol_add_two_pi`, `norm_fourierSymbol_le`).
  - Wiener invertibility on $\ell^p_{q, r}(\mathbb{Z})$ (Theorem 7.7): if
    $1 - \widehat{k}(\theta) \ne 0$ for all $\theta \in [0, 2\pi]$, then there exists a real kernel
    $g \in \ell^1(\mathbb{Z})$ such that $(I - T_k)^{-1} = I + T_g$, yielding unique solvability
    of $(I - T_k) x = f$ for every $f \in \ell^p_{q, r}(\mathbb{Z})$
    (`wiener_invertibility_convOp`).
* **Subsection 7.5 (Explicit example)**:
  - Two-sided geometric kernel $k_\alpha(n) = (1 - \alpha) \alpha^{|n|}$ for $0 < \alpha < 1$
    (`geomKernel`, `norm_geomKernel_eq`), closed-form Fourier symbol
    $\widehat{k_\alpha}(\theta) = \frac{(1 - \alpha)(1 - \alpha^2)}{1 - 2\alpha\cos\theta +
    \alpha^2}$ (`fourierSymbol_geomKernel`), nonvanishing of $1 - \lambda \widehat{k_\alpha}$
    (including for $\lambda \le -(1 + \alpha)^{-1}$ where $\|\lambda k_\alpha\|_{\ell^1} \ge 1$),
    and explicit closed-form inverse kernel `geomInvKernel` with stability constant $C(\lambda,
    \alpha)$.
* **Subsection 7.6 (Nonlinear perturbations)**:
  - Unique solvability of $x = T_k x + F(x) + f$ via Banach's fixed point theorem whenever
    $I - T_k$ is invertible and $L_F \|(I - T_k)^{-1}\| < 1$
    (`nonlinear_difference_eq_existsUnique`).

## Main declarations

* `Papers.arxiv_2602_00322.isUnit_one_sub_convOp_of_norm_lt_one`,
  `Papers.arxiv_2602_00322.hasSum_pow_convOp_apply`,
  `Papers.arxiv_2602_00322.eq_inv_apply_of_one_sub_convOp_apply_eq`,
  `Papers.arxiv_2602_00322.centeredNorm_le_of_one_sub_convOp_apply_eq`,
  `Papers.arxiv_2602_00322.norm_le_of_one_sub_convOp_apply_eq`,
  `Papers.arxiv_2602_00322.smallKernel_solvability`.
* `Papers.arxiv_2602_00322.fourierSymbol`, `Papers.arxiv_2602_00322.continuous_fourierSymbol`,
  `Papers.arxiv_2602_00322.fourierSymbol_add_two_pi`,
  `Papers.arxiv_2602_00322.norm_fourierSymbol_le`,
  `Papers.arxiv_2602_00322.wiener_invertibility_convOp`.
* `Papers.arxiv_2602_00322.geomKernel`, `Papers.arxiv_2602_00322.norm_geomKernel_eq`,
  `Papers.arxiv_2602_00322.fourierSymbol_geomKernel`,
  `Papers.arxiv_2602_00322.geomInvKernel`, `Papers.arxiv_2602_00322.norm_geomInvKernel_eq`,
  `Papers.arxiv_2602_00322.one_sub_convOp_smul_geomKernel_mul_one_add_geomInvKernel`.
* `Papers.arxiv_2602_00322.nonlinear_difference_eq_existsUnique`.

## Source correspondence

* Section 7.4:
  - Proposition 7.6: `isUnit_one_sub_convOp_of_norm_lt_one`,
    `hasSum_pow_convOp_apply`, `eq_inv_apply_of_one_sub_convOp_apply_eq`,
    `centeredNorm_le_of_one_sub_convOp_apply_eq`, `norm_le_of_one_sub_convOp_apply_eq`,
    `norm_le_of_one_sub_convOp_apply_eq_self`, `smallKernel_solvability`.
  - Theorem 7.7: `fourierSymbol`, `continuous_fourierSymbol`,
    `fourierSymbol_add_two_pi`, `norm_fourierSymbol_le`, `wiener_invertibility_convOp`.
* Section 7.5 (Explicit example): `geomKernel`, `norm_geomKernel_eq`, `fourierSymbol_geomKernel`,
  `one_sub_fourierSymbol_smul_geomKernel_ne_zero`, `geomInvKernel`, `norm_geomInvKernel_eq`,
  `one_sub_convOp_smul_geomKernel_mul_one_add_geomInvKernel`,
  `norm_le_of_one_sub_convOp_smul_geomKernel_apply_eq`.
* Section 7.6 (Proposition 7.10): `nonlinear_difference_eq_existsUnique`.
-/

public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 7.4: Small-kernel solvability and Wiener invertibility -/

section SmallKernel

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

private theorem centeredNorm_pow_convOp_apply_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (k : lp (fun _ : ℤ ↦ ℝ) 1) (m : ℕ) (x : BourgainMorreySeq p q r) :
    centeredNorm p q r (((convOp (p := p) (q := q) (r := r) hpq hp k) ^ m) x) ≤
      ‖k‖ ^ m * centeredNorm p q r x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (centeredNorm_convOp_le hpq hp k _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg k))

private theorem norm_pow_convOp_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (k : lp (fun _ : ℤ ↦ ℝ) 1) (m : ℕ) :
    ‖(convOp (p := p) (q := q) (r := r) hpq hp k) ^ m‖ ≤
      (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * 25 * ‖k‖ ^ m := by
  let A : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
    (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hA : 0 ≤ A := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 := norm_le_mul_centeredNorm hpq hp
    (((convOp (p := p) (q := q) (r := r) hpq hp k) ^ m) x)
  have h2 := centeredNorm_pow_convOp_apply_le hpq hp k m x
  have h3 := centeredNorm_le_mul_norm hpq hp x
  calc ‖((convOp (p := p) (q := q) (r := r) hpq hp k) ^ m) x‖
      ≤ A * centeredNorm p q r (((convOp (p := p) (q := q) (r := r) hpq hp k) ^ m) x) := h1
    _ ≤ A * (‖k‖ ^ m * centeredNorm p q r x) := mul_le_mul_of_nonneg_left h2 hA
    _ ≤ A * (‖k‖ ^ m * (25 * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg (norm_nonneg k) m)) hA
    _ = A * 25 * ‖k‖ ^ m * ‖x‖ := by ring

private theorem summable_pow_convOp (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1) :
    Summable fun m : ℕ ↦ (convOp (p := p) (q := q) (r := r) hpq hp k) ^ m := by
  let C : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
    (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * 25
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg k) hk).mul_left C) fun m ↦ ?_
  exact norm_pow_convOp_le hpq hp k m

private theorem isUnit_inv_eq_of_mul_eq_one {M : Type*} [Monoid M] {a b : M}
    (ha : IsUnit a) (hab : a * b = 1) :
    (↑(ha.unit⁻¹) : M) = b := by
  calc (↑(ha.unit⁻¹) : M) = (↑(ha.unit⁻¹) : M) * 1 := (mul_one _).symm
    _ = (↑(ha.unit⁻¹) : M) * (a * b) := by rw [hab]
    _ = ((↑(ha.unit⁻¹) : M) * (↑ha.unit : M)) * b := by rw [← mul_assoc, ha.unit_spec]
    _ = 1 * b := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = b := one_mul b

private theorem isUnit_mul_inv_eq_one {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    a * (↑(ha.unit⁻¹) : M) = 1 := by
  calc a * (↑(ha.unit⁻¹) : M) = (↑(ha.unit : M) * (↑(ha.unit⁻¹) : M)) := by rw [ha.unit_spec]
    _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem isUnit_inv_mul_eq_one {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    (↑(ha.unit⁻¹) : M) * a = 1 := by
  calc (↑(ha.unit⁻¹) : M) * a = (↑(ha.unit⁻¹) : M) * (↑ha.unit : M) := by rw [ha.unit_spec]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- **Proposition (`prop:small_kernel`, Small-kernel invertibility)**: for any
$k \in \ell^1(\mathbb{Z})$ with $\|k\|_{\ell^1} < 1$, the operator $I - T_k$ is invertible on
$\ell^p_{q, r}(\mathbb{Z})$ for all $1 \le p \le q \le \infty$, $p < \infty$, and
$1 \le r \le \infty$, with inverse given by the convergent Neumann series
$\sum_{m = 0}^\infty T_k^m$. -/
theorem isUnit_one_sub_convOp_of_norm_lt_one (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1) :
    IsUnit (1 - convOp (p := p) (q := q) (r := r) hpq hp k) := by
  let T := convOp (p := p) (q := q) (r := r) hpq hp k
  have hsum : Summable fun m : ℕ ↦ T ^ m := summable_pow_convOp hpq hp hk
  let S := ∑' m : ℕ, T ^ m
  have hshift : HasSum (fun m : ℕ ↦ T ^ (m + 1)) (T * S) := by
    simpa only [pow_succ'] using (hsum.hasSum.mul_left T)
  have htail : HasSum (fun m : ℕ ↦ T ^ (m + 1)) (S - 1) := by
    rw [hasSum_nat_add_iff 1]
    simpa using hsum.hasSum
  have hTS : T * S = S - 1 := hshift.unique htail
  have hST : S * T = S - 1 := by
    have hshiftR : HasSum (fun m : ℕ ↦ T ^ (m + 1)) (S * T) := by
      simpa only [pow_succ] using (hsum.hasSum.mul_right T)
    exact hshiftR.unique htail
  refine ⟨⟨1 - T, S, ?_, ?_⟩, rfl⟩
  · calc (1 - T) * S = S - T * S := by rw [sub_mul, one_mul]
      _ = S - (S - 1) := by rw [hTS]
      _ = 1 := sub_sub_cancel S 1
  · calc S * (1 - T) = S - S * T := by rw [mul_sub, mul_one]
      _ = S - (S - 1) := by rw [hST]
      _ = 1 := sub_sub_cancel S 1

/-- Neumann series expansion $(I - T_k)^{-1} f = \sum_{m = 0}^\infty T_k^m f$ in
$\ell^p_{q, r}(\mathbb{Z})$ when $\|k\|_{\ell^1} < 1$ (`prop:small_kernel`). -/
theorem hasSum_pow_convOp_apply (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1)
    (hu : IsUnit (1 - convOp (p := p) (q := q) (r := r) hpq hp k))
    (f : BourgainMorreySeq p q r) :
    HasSum (fun m : ℕ ↦ ((convOp (p := p) (q := q) (r := r) hpq hp k) ^ m) f)
      ((↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) f) := by
  let T := convOp (p := p) (q := q) (r := r) hpq hp k
  have hsum : Summable fun m : ℕ ↦ T ^ m := summable_pow_convOp hpq hp hk
  let S := ∑' m : ℕ, T ^ m
  have hshift : HasSum (fun m : ℕ ↦ T ^ (m + 1)) (T * S) := by
    simpa only [pow_succ'] using (hsum.hasSum.mul_left T)
  have htail : HasSum (fun m : ℕ ↦ T ^ (m + 1)) (S - 1) := by
    rw [hasSum_nat_add_iff 1]
    simpa using hsum.hasSum
  have h1TS : (1 - T) * S = 1 := by
    rw [sub_mul, one_mul, hshift.unique htail, sub_sub_cancel]
  have hinv : (↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) = S :=
    isUnit_inv_eq_of_mul_eq_one hu h1TS
  rw [hinv]
  have hmap := hsum.hasSum.map (ContinuousLinearMap.apply ℝ (BourgainMorreySeq p q r) f)
    (ContinuousLinearMap.apply ℝ (BourgainMorreySeq p q r) f).continuous
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using hmap

/-- Uniqueness of solution to $(I - T_k) x = f$ for any invertible $I - T_k$. -/
theorem eq_inv_apply_of_one_sub_convOp_apply_eq (hpq : p ≤ q) (hp : p ≠ ∞)
    (k : lp (fun _ : ℤ ↦ ℝ) 1)
    (hu : IsUnit (1 - convOp (p := p) (q := q) (r := r) hpq hp k))
    {x f : BourgainMorreySeq p q r}
    (hx : (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x = f) :
    x = (↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) f := by
  have h1 :
      ((↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) *
        (1 - convOp (p := p) (q := q) (r := r) hpq hp k)) x =
      (↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) f :=
    congrArg (↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) hx
  rw [isUnit_inv_mul_eq_one hu, one_apply_eq_self] at h1
  exact h1

/-- Exact constant-$(1 - \|k\|_{\ell^1})^{-1}$ stability bound under the equivalent
`centeredNorm` for any solution to $(I - T_k) x = f$ when $\|k\|_{\ell^1} < 1$
(`prop:small_kernel`). -/
theorem centeredNorm_le_of_one_sub_convOp_apply_eq (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1) {x f : BourgainMorreySeq p q r}
    (hx : (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x = f) :
    centeredNorm p q r x ≤ (1 - ‖k‖)⁻¹ * centeredNorm p q r f := by
  have hxeq : x = f + convOp (p := p) (q := q) (r := r) hpq hp k x := by
    have hsub : x - convOp (p := p) (q := q) (r := r) hpq hp k x = f := hx
    exact eq_add_of_sub_eq hsub
  have hxeq' :
      (x : ℤ → ℝ) = (f : ℤ → ℝ) + (convOp (p := p) (q := q) (r := r) hpq hp k x : ℤ → ℝ) := by
    ext n
    exact DFunLike.congr_fun hxeq n
  have htri : centeredNorm p q r x ≤
      centeredNorm p q r f + ‖k‖ * centeredNorm p q r x := by
    calc centeredNorm p q r x
        = centeredNorm p q r (f + convOp (p := p) (q := q) (r := r) hpq hp k x) := by rw [hxeq']
      _ ≤ centeredNorm p q r f +
            centeredNorm p q r (convOp (p := p) (q := q) (r := r) hpq hp k x) :=
          centeredNorm_add_le hpq hp f _
      _ ≤ centeredNorm p q r f + ‖k‖ * centeredNorm p q r x :=
          add_le_add_right (centeredNorm_convOp_le hpq hp k x) _
  have hpos : 0 < 1 - ‖k‖ := sub_pos.mpr hk
  have hmul : (1 - ‖k‖) * centeredNorm p q r x ≤ centeredNorm p q r f := by linarith
  exact (le_inv_mul_iff₀ hpos).mpr hmul

/-- Exact constant-$(1 - \|k\|_{\ell^1})^{-1}$ stability bound under the dyadic norm when
$r = p$ and $\|k\|_{\ell^1} < 1$. -/
theorem norm_le_of_one_sub_convOp_apply_eq_self (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1) {x f : BourgainMorreySeq p q p}
    (hx : (1 - convOp (p := p) (q := q) (r := p) hpq hp k) x = f) :
    ‖x‖ ≤ (1 - ‖k‖)⁻¹ * ‖f‖ := by
  have hxeq : x = f + convOp (p := p) (q := q) (r := p) hpq hp k x := by
    have hsub : x - convOp (p := p) (q := q) (r := p) hpq hp k x = f := hx
    exact eq_add_of_sub_eq hsub
  have htri : ‖x‖ ≤ ‖f‖ + ‖k‖ * ‖x‖ := by
    calc ‖x‖ = ‖f + convOp (p := p) (q := q) (r := p) hpq hp k x‖ := by rw [← hxeq]
      _ ≤ ‖f‖ + ‖convOp (p := p) (q := q) (r := p) hpq hp k x‖ := norm_add_le f _
      _ ≤ ‖f‖ + ‖convOp (p := p) (q := q) (r := p) hpq hp k‖ * ‖x‖ :=
          add_le_add_right ((convOp (p := p) (q := q) (r := p) hpq hp k).le_opNorm x) _
      _ ≤ ‖f‖ + ‖k‖ * ‖x‖ :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right (norm_convOp_le_self hpq hp k) (norm_nonneg x)) _
  have hpos : 0 < 1 - ‖k‖ := sub_pos.mpr hk
  have hmul : (1 - ‖k‖) * ‖x‖ ≤ ‖f‖ := by linarith
  exact (le_inv_mul_iff₀ hpos).mpr hmul

/-- Explicit dyadic-norm stability bound for $(I - T_k) x = f$ when $\|k\|_{\ell^1} < 1$ for
arbitrary $1 \le r \le \infty$ (`prop:small_kernel`). -/
theorem norm_le_of_one_sub_convOp_apply_eq (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1) {x f : BourgainMorreySeq p q r}
    (hx : (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x = f) :
    ‖x‖ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * 25 * (1 - ‖k‖)⁻¹ * ‖f‖ := by
  let A : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
    (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hA : 0 ≤ A := by positivity
  have hpos : 0 ≤ (1 - ‖k‖)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hk.le)
  have h1 := norm_le_mul_centeredNorm hpq hp x
  have h2 := centeredNorm_le_of_one_sub_convOp_apply_eq hpq hp hk hx
  have h3 := centeredNorm_le_mul_norm hpq hp f
  calc ‖x‖ ≤ A * centeredNorm p q r x := h1
    _ ≤ A * ((1 - ‖k‖)⁻¹ * centeredNorm p q r f) := mul_le_mul_of_nonneg_left h2 hA
    _ ≤ A * ((1 - ‖k‖)⁻¹ * (25 * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hpos) hA
    _ = A * 25 * (1 - ‖k‖)⁻¹ * ‖f‖ := by ring

/-- **Proposition (`prop:small_kernel`, Small-kernel solvability)**: for $k \in \ell^1(\mathbb{Z})$
with $\|k\|_{\ell^1} < 1$ and every $f \in \ell^p_{q, r}(\mathbb{Z})$, the equation
$(I - T_k) x = f$ admits a unique solution $x \in \ell^p_{q, r}(\mathbb{Z})$ given by the
Neumann series $\sum_{m = 0}^\infty T_k^m f$, satisfying
$\|x\|_{\mathrm{centered}} \le (1 - \|k\|_{\ell^1})^{-1} \|f\|_{\mathrm{centered}}$ and the
corresponding dyadic norm estimate. -/
theorem smallKernel_solvability (hpq : p ≤ q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : ‖k‖ < 1) (f : BourgainMorreySeq p q r) :
    ∃! x : BourgainMorreySeq p q r,
      (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x = f ∧
        HasSum (fun m : ℕ ↦ ((convOp (p := p) (q := q) (r := r) hpq hp k) ^ m) f) x ∧
        centeredNorm p q r x ≤ (1 - ‖k‖)⁻¹ * centeredNorm p q r f := by
  have hu := isUnit_one_sub_convOp_of_norm_lt_one (p := p) (q := q) (r := r) hpq hp hk
  let U := (↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)
  have hsol : (1 - convOp (p := p) (q := q) (r := r) hpq hp k) (U f) = f := by
    have hmul :
        ((1 - convOp (p := p) (q := q) (r := r) hpq hp k) * U) f = f := by
      rw [isUnit_mul_inv_eq_one hu, one_apply_eq_self]
    exact hmul
  refine ⟨U f, ⟨hsol, hasSum_pow_convOp_apply hpq hp hk hu f,
    centeredNorm_le_of_one_sub_convOp_apply_eq hpq hp hk hsol⟩, ?_⟩
  rintro y ⟨hy, -, -⟩
  exact eq_inv_apply_of_one_sub_convOp_apply_eq hpq hp k hu hy

end SmallKernel

/-! ### Section 7.4 (continued): Fourier symbol and Wiener invertibility -/

section FourierSymbolAndWiener

/-- Fourier symbol $\widehat{k}(\theta) = \sum_{n \in \mathbb{Z}} k(n) e^{-i n \theta}$ of a
kernel $k \in \ell^1(\mathbb{Z})$ (Subsection 7.4). -/
def fourierSymbol (k : lp (fun _ : ℤ ↦ ℝ) 1) (θ : ℝ) : ℂ :=
  ∑' n : ℤ, (k n : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `fourierSymbol`. -/
theorem fourierSymbol_def (k : lp (fun _ : ℤ ↦ ℝ) 1) (θ : ℝ) :
    fourierSymbol k θ =
      ∑' n : ℤ, (k n : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  simp only [fourierSymbol]

private theorem norm_exp_neg_I_mul_mul (n : ℤ) (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
  have harg : -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of the Fourier symbol $\theta \mapsto \widehat{k}(\theta)$ on $\mathbb{R}$
(Subsection 7.4). -/
theorem continuous_fourierSymbol (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    Continuous (fourierSymbol k) := by
  have hsum : Summable fun n : ℤ ↦ |k n| := by
    simpa [Real.norm_eq_abs] using (lp.memℓp k).summable (by simp)
  rw [show fourierSymbol k =
      fun θ : ℝ ↦ ∑' n : ℤ, (k n : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) from
    funext (fourierSymbol_def k)]
  refine continuous_tsum
    (fun n : ℤ ↦ continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal))))
    hsum fun n θ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_mul, mul_one]

/-- $2\pi$-periodicity of the Fourier symbol: $\widehat{k}(\theta + 2\pi) = \widehat{k}(\theta)$
(Subsection 7.4). -/
theorem fourierSymbol_add_two_pi (k : lp (fun _ : ℤ ↦ ℝ) 1) (θ : ℝ) :
    fourierSymbol k (θ + 2 * Real.pi) = fourierSymbol k θ := by
  rw [fourierSymbol_def, fourierSymbol_def]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have harg :
      -Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (n : ℂ) * (θ : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Uniform bound $\|\widehat{k}(\theta)\| \le \|k\|_{\ell^1}$ for all $\theta \in \mathbb{R}$
(Subsection 7.4). -/
theorem norm_fourierSymbol_le (k : lp (fun _ : ℤ ↦ ℝ) 1) (θ : ℝ) :
    ‖fourierSymbol k θ‖ ≤ ‖k‖ := by
  have hsum : Summable fun n : ℤ ↦ ‖(k n : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ := by
    have hs : Summable fun n : ℤ ↦ |k n| := by
      simpa [Real.norm_eq_abs] using (lp.memℓp k).summable (by simp)
    refine hs.congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_mul, mul_one]
  rw [fourierSymbol_def]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]
  refine le_of_eq (tsum_congr fun n ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_mul, mul_one]

/-- Scalar homogeneity of `fourierSymbol`: $\widehat{c k}(\theta) = c \widehat{k}(\theta)$. -/
theorem fourierSymbol_smul (c : ℝ) (k : lp (fun _ : ℤ ↦ ℝ) 1) (θ : ℝ) :
    fourierSymbol (c • k) θ = (c : ℂ) * fourierSymbol k θ := by
  rw [fourierSymbol_def, fourierSymbol_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private def toComplexLpOne (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    DiscreteConvolution.AddLpOneAlgebra ℤ :=
  DiscreteConvolution.AddLpOneAlgebra.toConv
    ⟨fun n : ℤ ↦ (k n : ℂ), by
      have hk : Memℓp (k : ℤ → ℝ) 1 := lp.memℓp k
      change Memℓp (fun n : ℤ ↦ (k n : ℂ)) 1
      rw [memℓp_gen_iff (by norm_num)] at hk ⊢
      simpa [ENNReal.toReal_one, Real.rpow_one, Complex.norm_real, Real.norm_eq_abs] using hk⟩

private theorem ofConv_toComplexLpOne_apply (k : lp (fun _ : ℤ ↦ ℝ) 1) (n : ℤ) :
    (toComplexLpOne k).ofConv n = (k n : ℂ) := rfl

private theorem fourierSynthesis_toComplexLpOne_coe (k : lp (fun _ : ℤ ↦ ℝ) 1) (θ : ℝ) :
    AddCircle.fourierSynthesis (1 : ℝ) (toComplexLpOne k)
        (((-θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      fourierSymbol k θ := by
  rw [AddCircle.fourierSynthesis_apply, fourierSymbol_def]
  refine tsum_congr fun n ↦ ?_
  rw [ofConv_toComplexLpOne_apply, fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Wiener's $1/f$ invertibility in $\ell^1(\mathbb{Z}; \mathbb{R})$ (Subsection 7.4)**: if
$k \in \ell^1(\mathbb{Z})$ satisfies $1 - \widehat{k}(\theta) \ne 0$ for all
$\theta \in [0, 2\pi]$, then there exists a real kernel $g \in \ell^1(\mathbb{Z})$ such that
$(\delta_0 - k) * (\delta_0 + g) = \delta_0$. -/
theorem exists_lpOneConv_inv_of_forall_one_sub_fourierSymbol_ne_zero
    (k : lp (fun _ : ℤ ↦ ℝ) 1)
    (hne : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 1 - fourierSymbol k θ ≠ 0) :
    ∃ g : lp (fun _ : ℤ ↦ ℝ) 1,
      lpOneConv (lp.single 1 0 1 - k) (lp.single 1 0 1 + g) = lp.single 1 0 1 := by
  let a : DiscreteConvolution.AddLpOneAlgebra ℤ := 1 - toComplexLpOne k
  have ha_ne : ∀ z : UnitAddCircle, AddCircle.fourierSynthesis (1 : ℝ) a z ≠ 0 := by
    intro z
    obtain ⟨⟨t, ht⟩, htz⟩ := (AddCircle.equivIoc (1 : ℝ) (0 : ℝ)).symm.surjective z
    have hz_eq : (t : UnitAddCircle) = z := htz
    rw [← hz_eq]
    rw [zero_add] at ht
    let θ : ℝ := 2 * Real.pi * (1 - t)
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        exact mul_nonneg (by positivity) this
      · have : 1 - t ≤ 1 := by linarith [ht.1]
        nlinarith [Real.pi_pos]
    have hcoe_eq : (((-θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) = (t : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      refine ⟨(1 : ℤ), ?_⟩
      dsimp [θ]
      simp only [one_zsmul]
      field_simp [Real.pi_ne_zero]
      ring
    have hmap : AddCircle.fourierSynthesis (1 : ℝ) a (t : UnitAddCircle) =
        1 - fourierSymbol k θ := by
      rw [← hcoe_eq]
      have hsub : AddCircle.fourierSynthesis (1 : ℝ) (1 - toComplexLpOne k)
          (((-θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        AddCircle.fourierSynthesis (1 : ℝ) 1
            (((-θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) -
          AddCircle.fourierSynthesis (1 : ℝ) (toComplexLpOne k)
            (((-θ / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
        have h1 := AddCircle.fourierSynthesis_add (T := (1 : ℝ))
          (1 : DiscreteConvolution.AddLpOneAlgebra ℤ) (-toComplexLpOne k)
        have h2 := AddCircle.fourierSynthesis_smul (T := (1 : ℝ)) (-1 : ℂ) (toComplexLpOne k)
        simp only [neg_one_smul, sub_eq_add_neg] at h1 h2 ⊢
        rw [h1, h2]
        simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply]
      rw [hsub, AddCircle.fourierSynthesis_one, ContinuousMap.one_apply,
        fourierSynthesis_toComplexLpOne_coe]
    rw [hmap]
    exact hne θ hθ_mem
  have hunit : IsUnit a :=
    (AddCircle.isUnit_iff_forall_fourierSynthesis_ne_zero (1 : ℝ)).mpr ha_ne
  obtain ⟨u, hu⟩ := hunit
  let b : DiscreteConvolution.AddLpOneAlgebra ℤ := ↑(u⁻¹) - 1
  let g : lp (fun _ : ℤ ↦ ℝ) 1 :=
    ⟨fun n : ℤ ↦ (b.ofConv n).re, by
      have hb : Memℓp (b.ofConv : ℤ → ℂ) 1 := lp.memℓp b.ofConv
      change Memℓp (fun n : ℤ ↦ (b.ofConv n).re) 1
      rw [memℓp_gen_iff (by norm_num)] at hb ⊢
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hb ⊢
      refine hb.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
      exact Complex.abs_re_le_norm (b.ofConv n)⟩
  refine ⟨g, ?_⟩
  have hprod_one : a * (1 + b) = 1 := by
    have h1b : (1 : DiscreteConvolution.AddLpOneAlgebra ℤ) + b = ↑(u⁻¹) := add_sub_cancel 1 _
    rw [h1b, ← hu]
    exact Units.mul_inv u
  have hcoeff_re : ∀ m : ℤ,
      ((a * (1 + b)).ofConv m).re =
        lpOneConv (lp.single 1 0 1 - k) (lp.single 1 0 1 + g) m := by
    intro m
    rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply]
    have hsum_c : Summable fun n : ℤ ↦ a.ofConv n * (1 + b).ofConv (m - n) :=
      DiscreteConvolution.AddLpOneAlgebra.summable_ofConv_mul_sub a (1 + b) m
    have hre_tsum :
        (∑' n : ℤ, a.ofConv n * (1 + b).ofConv (m - n)).re =
          ∑' n : ℤ, (a.ofConv n * (1 + b).ofConv (m - n)).re :=
      Complex.reCLM.map_tsum hsum_c
    rw [hre_tsum, lpOneConv_comm, lpOneConv_apply]
    refine tsum_congr fun n ↦ ?_
    have ha_n :
        a.ofConv n =
          (((lp.single 1 (0 : ℤ) (1 : ℝ) - k : lp (fun _ : ℤ ↦ ℝ) 1) n : ℝ) : ℂ) := by
      simp only [a, DiscreteConvolution.AddLpOneAlgebra.ofConv_sub_apply,
        DiscreteConvolution.AddLpOneAlgebra.ofConv_one_apply, ofConv_toComplexLpOne_apply,
        lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_apply]
      split_ifs <;> simp
    have hb_mn :
        ((1 + b).ofConv (m - n)).re =
          (lp.single 1 (0 : ℤ) (1 : ℝ) + g : lp (fun _ : ℤ ↦ ℝ) 1) (m - n) := by
      simp only [DiscreteConvolution.AddLpOneAlgebra.ofConv_add_apply,
        DiscreteConvolution.AddLpOneAlgebra.ofConv_one_apply, Complex.add_re, lp.coeFn_add,
        Pi.add_apply, lp.single_apply, Pi.single_apply, g]
      split_ifs <;> simp
    rw [Complex.mul_re, ha_n, hb_mn]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_comm _ _
  ext m
  rw [← hcoeff_re m, hprod_one, DiscreteConvolution.AddLpOneAlgebra.ofConv_one_apply]
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem one_add_mul_one_sub_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (hc : B ∘SL A = A ∘SL B) :
    (1 + B) * (1 - A) = (1 - A) * (1 + B) := by
  simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one,
    ContinuousLinearMap.mul_def, hc]
  abel

/-- **Theorem (`thm:wiener`, Wiener invertibility on $\ell^p_{q, r}(\mathbb{Z})$)**:
assume $k \in \ell^1(\mathbb{Z})$ satisfies $1 - \widehat{k}(\theta) \ne 0$ for all
$\theta \in [0, 2\pi]$. Then there exists $g \in \ell^1(\mathbb{Z})$ such that
$(I - T_k)^{-1} = I + T_g$ on $\ell^p_{q, r}(\mathbb{Z})$ for all
$1 \le p \le q \le \infty$, $p < \infty$, and $1 \le r \le \infty$; consequently $I - T_k$ is a
unit with $\|(I - T_k)^{-1}\|_{\mathcal{L}(\ell^p_{q, r})} \le 1 + \|T_g\|$ (and
$\le 1 + \|g\|_{\ell^1}$ when $r = p$), and $(I - T_k) x = f$ admits a unique solution
$x \in \ell^p_{q, r}(\mathbb{Z})$ for every $f \in \ell^p_{q, r}(\mathbb{Z})$. -/
theorem wiener_invertibility_convOp {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1)
    (hne : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 1 - fourierSymbol k θ ≠ 0) :
    ∃ (g : lp (fun _ : ℤ ↦ ℝ) 1)
      (hu : IsUnit (1 - convOp (p := p) (q := q) (r := r) hpq hp k)),
      (1 - convOp (p := p) (q := q) (r := r) hpq hp k) * (1 + convOp hpq hp g) = 1 ∧
      (1 + convOp (p := p) (q := q) (r := r) hpq hp g) * (1 - convOp hpq hp k) = 1 ∧
      ‖(↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)‖ ≤
        1 + ‖convOp (p := p) (q := q) (r := r) hpq hp g‖ ∧
      ∀ f : BourgainMorreySeq p q r,
        ∃! x : BourgainMorreySeq p q r,
          (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x = f := by
  obtain ⟨g, hg⟩ := exists_lpOneConv_inv_of_forall_one_sub_fourierSymbol_ne_zero k hne
  let e₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 0 1
  have hconv_id :
      convOp (p := p) (q := q) (r := r) hpq hp (lpOneConv (e₀ - k) (e₀ + g)) = 1 := by
    rw [hg]
    exact convOp_single_zero hpq hp
  have hmul₁ :
      (1 - convOp (p := p) (q := q) (r := r) hpq hp k) * (1 + convOp hpq hp g) = 1 := by
    have h1 :
        convOp (p := p) (q := q) (r := r) hpq hp (e₀ - k) =
          1 - convOp hpq hp k := by
      rw [convOp_sub, convOp_single_zero]
      rfl
    have h2 :
        convOp (p := p) (q := q) (r := r) hpq hp (e₀ + g) =
          1 + convOp hpq hp g := by
      rw [convOp_add, convOp_single_zero]
      rfl
    rw [← h1, ← h2]
    exact (convOp_lpOneConv hpq hp (e₀ - k) (e₀ + g)).symm.trans hconv_id
  have hmul₂ :
      (1 + convOp (p := p) (q := q) (r := r) hpq hp g) *
        (1 - convOp (p := p) (q := q) (r := r) hpq hp k) = 1 := by
    have hc := BourgainMorreySeq.convCLM_comm (p := p) (q := q) (r := r) hpq hp g k
    have hconv_g : convOp (p := p) (q := q) (r := r) hpq hp g =
        BourgainMorreySeq.convCLM (p := p) (q := q) (r := r) hpq hp g :=
      convOp_def hpq hp g
    have hconv_k : convOp (p := p) (q := q) (r := r) hpq hp k =
        BourgainMorreySeq.convCLM (p := p) (q := q) (r := r) hpq hp k :=
      convOp_def hpq hp k
    rw [hconv_g, hconv_k, one_add_mul_one_sub_comm _ _ hc, ← hconv_g, ← hconv_k]
    exact hmul₁
  let u : (BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)ˣ :=
    ⟨1 - convOp (p := p) (q := q) (r := r) hpq hp k,
      1 + convOp (p := p) (q := q) (r := r) hpq hp g, hmul₁, hmul₂⟩
  have hu : IsUnit (1 - convOp (p := p) (q := q) (r := r) hpq hp k) := ⟨u, rfl⟩
  have hinv_eq :
      (↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) =
        1 + convOp hpq hp g :=
    isUnit_inv_eq_of_mul_eq_one hu hmul₁
  refine ⟨g, hu, hmul₁, hmul₂, ?_, ?_⟩
  · rw [hinv_eq]
    calc ‖(1 : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) +
          convOp (p := p) (q := q) (r := r) hpq hp g‖
        ≤ ‖(1 : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)‖ +
            ‖convOp (p := p) (q := q) (r := r) hpq hp g‖ := norm_add_le _ _
      _ ≤ 1 + ‖convOp (p := p) (q := q) (r := r) hpq hp g‖ :=
          add_le_add ContinuousLinearMap.norm_id_le le_rfl
  · intro f
    refine ⟨(1 + convOp hpq hp g) f, ?_, ?_⟩
    · have happly := DFunLike.congr_fun hmul₁ f
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using happly
    · intro y hy
      rw [eq_inv_apply_of_one_sub_convOp_apply_eq hpq hp k hu hy, hinv_eq]

end FourierSymbolAndWiener

/-! ### Section 7.5: Explicit geometric-kernel example and closed-form inverse -/

section GeometricExample

private theorem summable_rpow_natAbs {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable fun n : ℤ ↦ β ^ n.natAbs := by
  have hnat : Summable fun m : ℕ ↦ β ^ m := summable_geometric_of_lt_one hβ0 hβ1
  have hiff := (summable_int_iff_summable_nat_and_neg (f := fun n : ℤ ↦ β ^ n.natAbs)).mpr
  refine hiff ⟨?_, ?_⟩
  · exact hnat.congr fun m ↦ by simp
  · exact hnat.congr fun m ↦ by simp

private theorem tsum_rpow_natAbs {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∑' n : ℤ, β ^ n.natAbs) = (1 + β) / (1 - β) := by
  have hnat : (∑' m : ℕ, β ^ m) = (1 - β)⁻¹ := tsum_geometric_of_lt_one hβ0 hβ1
  have hneg : (∑' m : ℕ, β ^ (m + 1)) = β * (1 - β)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, hnat]
  have hpos_eq : (∑' n : ℕ, β ^ ((n : ℤ) + 1).natAbs) = β * (1 - β)⁻¹ := by
    rw [← hneg]
    refine tsum_congr fun n ↦ ?_
    have : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [this]
  have hneg_eq : (∑' n : ℕ, β ^ (-((n : ℤ) + 1)).natAbs) = β * (1 - β)⁻¹ := by
    rw [← hneg]
    refine tsum_congr fun n ↦ ?_
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]
  have hs1 : Summable fun n : ℕ ↦ β ^ ((n : ℤ) + 1).natAbs := by
    refine ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hβ0 hβ1)).congr fun n ↦ ?_
    have : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [this]
  have hs2 : Summable fun n : ℕ ↦ β ^ (-((n : ℤ) + 1)).natAbs := by
    refine ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hβ0 hβ1)).congr fun n ↦ ?_
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]
  have hsplit :
      (∑' n : ℤ, β ^ n.natAbs) =
        (∑' n : ℕ, β ^ ((n : ℤ) + 1).natAbs) + β ^ (0 : ℤ).natAbs +
          (∑' n : ℕ, β ^ (-((n : ℤ) + 1)).natAbs) :=
    tsum_of_add_one_of_neg_add_one (f := fun n : ℤ ↦ β ^ n.natAbs) hs1 hs2
  rw [hsplit, hpos_eq, hneg_eq]
  simp only [Int.natAbs_zero, pow_zero]
  have hsub : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  calc β * (1 - β)⁻¹ + 1 + β * (1 - β)⁻¹
      = (2 * β + (1 - β)) * (1 - β)⁻¹ := by
          rw [add_mul, mul_inv_cancel₀ hsub]
          ring
    _ = (1 + β) * (1 - β)⁻¹ := by ring
    _ = (1 + β) / (1 - β) := (div_eq_mul_inv (1 + β) (1 - β)).symm

/-- Two-sided geometric kernel $k_\alpha(n) = (1 - \alpha) \alpha^{|n|}$ on $\mathbb{Z}$ for
$0 < \alpha < 1$ (Subsection 7.5). -/
def geomKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : lp (fun _ : ℤ ↦ ℝ) 1 :=
  ⟨fun n : ℤ ↦ (1 - α) * α ^ n.natAbs, by
    change Memℓp (fun n : ℤ ↦ (1 - α) * α ^ n.natAbs) 1
    rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine ((summable_rpow_natAbs hα0.le hα1).mul_left (1 - α)).congr fun n ↦ ?_
    rw [abs_mul, abs_of_pos (sub_pos.mpr hα1), abs_of_pos (pow_pos hα0 _)]⟩

/-- Coordinate formula `geomKernel α hα0 hα1 n = (1 - α) * α ^ |n|`. -/
@[simp, grind =]
theorem geomKernel_apply (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (n : ℤ) :
    geomKernel α hα0 hα1 n = (1 - α) * α ^ |n| := by
  change (1 - α) * α ^ n.natAbs = (1 - α) * α ^ |n|
  rw [← Int.natCast_natAbs, zpow_natCast]

/-- Exact $\ell^1(\mathbb{Z})$-norm `‖geomKernel α hα0 hα1‖ = 1 + α` (Subsection 7.5). -/
theorem norm_geomKernel_eq (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ‖geomKernel α hα0 hα1‖ = 1 + α := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]
  have hcongr :
      (∑' n : ℤ, |geomKernel α hα0 hα1 n|) = (1 - α) * ∑' n : ℤ, α ^ n.natAbs := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    change |(1 - α) * α ^ n.natAbs| = (1 - α) * α ^ n.natAbs
    rw [abs_mul, abs_of_pos (sub_pos.mpr hα1), abs_of_pos (pow_pos hα0 _)]
  rw [hcongr, tsum_rpow_natAbs hα0.le hα1]
  have hsub : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  field_simp [hsub]

private theorem fourierSymbol_geomKernel_alg (α w w' c : ℂ)
    (h1w : 1 - w ≠ 0) (h1w' : 1 - w' ≠ 0)
    (hww' : w * w' = α ^ 2) (hadd : w + w' = 2 * α * c) :
    (1 - α) * (w * (1 - w)⁻¹) + (1 - α) + (1 - α) * (w' * (1 - w')⁻¹) =
      (1 - α) * (1 - α ^ 2) / (1 - 2 * α * c + α ^ 2) := by
  have hden12 : (1 - w) * (1 - w') = 1 - 2 * α * c + α ^ 2 := by
    linear_combination -hadd + hww'
  have hsum3 :
      1 + w * (1 - w)⁻¹ + w' * (1 - w')⁻¹ = (1 - α ^ 2) / (1 - 2 * α * c + α ^ 2) := by
    rw [← hden12]
    have hne12 : (1 - w) * (1 - w') ≠ 0 := mul_ne_zero h1w h1w'
    field_simp [h1w, h1w', hne12]
    linear_combination -hww'
  calc (1 - α) * (w * (1 - w)⁻¹) + (1 - α) + (1 - α) * (w' * (1 - w')⁻¹)
      = (1 - α) * (1 + w * (1 - w)⁻¹ + w' * (1 - w')⁻¹) := by ring
    _ = (1 - α) * ((1 - α ^ 2) / (1 - 2 * α * c + α ^ 2)) := by rw [hsum3]
    _ = (1 - α) * (1 - α ^ 2) / (1 - 2 * α * c + α ^ 2) := by ring

/-- Closed-form Fourier symbol of the geometric kernel (Subsection 7.5):
$\widehat{k_\alpha}(\theta) = \frac{(1 - \alpha)(1 - \alpha^2)}{1 - 2\alpha\cos\theta +
\alpha^2}$. -/
theorem fourierSymbol_geomKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    fourierSymbol (geomKernel α hα0 hα1) θ =
      (((1 - α) * (1 - α ^ 2) / (1 - 2 * α * Real.cos θ + α ^ 2) : ℝ) : ℂ) := by
  let w : ℂ := (α : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let w' : ℂ := (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hw_norm : ‖w‖ = α := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
    have harg : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw'_norm : ‖w'‖ = α := by
    dsimp [w']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
    have harg : Complex.I * (θ : ℂ) = (((θ : ℝ) : ℂ) * Complex.I) := by ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_lt : ‖w‖ < 1 := hw_norm ▸ hα1
  have hw'_lt : ‖w'‖ < 1 := hw'_norm ▸ hα1
  let f : ℤ → ℂ := fun n ↦
    ((1 - α : ℝ) : ℂ) * ((α : ℂ) ^ n.natAbs * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
  have hf_sum : Summable f := by
    have hs : Summable fun n : ℤ ↦ (1 - α) * α ^ n.natAbs :=
      (summable_rpow_natAbs hα0.le hα1).mul_left (1 - α)
    refine Summable.of_norm_bounded hs fun n ↦ ?_
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hα1),
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0, norm_exp_neg_I_mul_mul,
      mul_one]
  have hsym_eq : fourierSymbol (geomKernel α hα0 hα1) θ = ∑' n : ℤ, f n := by
    rw [fourierSymbol_def]
    refine tsum_congr fun n ↦ ?_
    dsimp [f]
    have hkn : ((geomKernel α hα0 hα1 n : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ n.natAbs := by
      change (((1 - α) * α ^ n.natAbs : ℝ) : ℂ) = _
      push_cast
      rfl
    rw [hkn, mul_assoc]
  rw [hsym_eq, tsum_of_add_one_of_neg_add_one
    (hf_sum.comp_injective fun _ _ h ↦ by omega)
    (hf_sum.comp_injective fun _ _ h ↦ by omega)]
  have hf0 : f 0 = ((1 - α : ℝ) : ℂ) := by simp [f]
  have hf_pos : (∑' n : ℕ, f ((n : ℤ) + 1)) = ((1 - α : ℝ) : ℂ) * (w * (1 - w)⁻¹) := by
    have hterm : ∀ n : ℕ, f ((n : ℤ) + 1) = ((1 - α : ℝ) : ℂ) * (w * w ^ n) := fun n ↦ by
      dsimp [f, w]
      have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      have hexp :
          Complex.exp (-Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * (θ : ℂ)) =
            Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (-Complex.I * (θ : ℂ))) ^ n := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [habs, hexp, mul_pow, pow_succ']
      ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hw_lt]
  have hf_neg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ((1 - α : ℝ) : ℂ) * (w' * (1 - w')⁻¹) := by
    have hterm : ∀ n : ℕ, f (-((n : ℤ) + 1)) = ((1 - α : ℝ) : ℂ) * (w' * w' ^ n) := fun n ↦ by
      dsimp [f, w']
      have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      have hexp :
          Complex.exp (-Complex.I * ((-((n : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ))) ^ n := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [habs, hexp, mul_pow, pow_succ']
      ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hw'_lt]
  rw [hf0, hf_pos, hf_neg]
  have h1w : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have h1w' : (1 : ℂ) - w' ≠ 0 := by
    intro h0
    have : ‖w'‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  have hww' : w * w' = (α : ℂ) ^ 2 := by
    dsimp [w, w']
    calc (α : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
            ((α : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        = ((α : ℂ) ^ 2) *
            (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by
            ring
      _ = ((α : ℂ) ^ 2) * Complex.exp (-Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ)) := by
            rw [← Complex.exp_add]
      _ = (α : ℂ) ^ 2 := by
            simp
  have hw_plus_w' : w + w' = 2 * (α : ℂ) * (Real.cos θ : ℂ) := by
    dsimp [w, w']
    have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
        2 * Complex.cos (θ : ℂ) := by
      rw [Complex.cos, mul_comm Complex.I (θ : ℂ)]
      ring
    calc (α : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) +
            (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        = (α : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) +
            Complex.exp (-Complex.I * (θ : ℂ))) := by
            ring
      _ = (α : ℂ) * (2 * Complex.cos (θ : ℂ)) := by rw [hcos]
      _ = 2 * (α : ℂ) * (Real.cos θ : ℂ) := by
            rw [Complex.ofReal_cos]
            ring
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  exact fourierSymbol_geomKernel_alg (α : ℂ) w w' (Real.cos θ : ℂ) h1w h1w' hww' hw_plus_w'

/-- Nonvanishing of $1 - \lambda \widehat{k_\alpha}(\theta)$ whenever
$|\lambda| < (1 + \alpha)^{-1}$ (Subsection 7.5). -/
theorem one_sub_fourierSymbol_smul_geomKernel_ne_zero_of_abs_lt_inv
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : |lam| < (1 + α)⁻¹) (θ : ℝ) :
    1 - fourierSymbol (lam • geomKernel α hα0 hα1) θ ≠ 0 := by
  intro h0
  have h1 : fourierSymbol (lam • geomKernel α hα0 hα1) θ = 1 := (sub_eq_zero.mp h0).symm
  have hbd : ‖fourierSymbol (lam • geomKernel α hα0 hα1) θ‖ < 1 := by
    calc ‖fourierSymbol (lam • geomKernel α hα0 hα1) θ‖
        ≤ ‖lam • geomKernel α hα0 hα1‖ := norm_fourierSymbol_le _ θ
      _ = |lam| * (1 + α) := by
          rw [norm_smul, Real.norm_eq_abs, norm_geomKernel_eq]
      _ < (1 + α)⁻¹ * (1 + α) := mul_lt_mul_of_pos_right hlam (by linarith)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  rw [h1, norm_one] at hbd
  exact lt_irrefl 1 hbd

/-- Nonvanishing of $1 - \lambda \widehat{k_\alpha}(\theta)$ whenever
$|\lambda| < (1 - \alpha) / (1 + \alpha)$ (Subsection 7.5). -/
theorem one_sub_fourierSymbol_smul_geomKernel_ne_zero
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : |lam| < (1 - α) / (1 + α)) (θ : ℝ) :
    1 - fourierSymbol (lam • geomKernel α hα0 hα1) θ ≠ 0 := by
  have hlt : (1 - α) / (1 + α) < (1 + α)⁻¹ := by
    rw [div_lt_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
    linarith
  exact one_sub_fourierSymbol_smul_geomKernel_ne_zero_of_abs_lt_inv α hα0 hα1 (hlam.trans hlt) θ

/-- Nonvanishing of $1 - \lambda \widehat{k_\alpha}(\theta)$ for every $\lambda \le 0$
(including $\lambda \le -(1 + \alpha)^{-1}$, where $\|\lambda k_\alpha\|_{\ell^1} \ge 1$ so
small-kernel contraction fails while Wiener invertibility still holds). -/
theorem one_sub_fourierSymbol_smul_geomKernel_ne_zero_of_nonpos
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : lam ≤ 0) (θ : ℝ) :
    1 - fourierSymbol (lam • geomKernel α hα0 hα1) θ ≠ 0 := by
  rw [fourierSymbol_smul, fourierSymbol_geomKernel]
  have hnum : 0 < (1 - α) * (1 - α ^ 2) := mul_pos (by linarith) (by nlinarith)
  have hden : 0 < 1 - 2 * α * Real.cos θ + α ^ 2 := by
    have := Real.cos_le_one θ
    nlinarith [sq_nonneg (1 - α)]
  have hpos : 0 < (1 - α) * (1 - α ^ 2) / (1 - 2 * α * Real.cos θ + α ^ 2) :=
    div_pos hnum hden
  have hreal : 0 < 1 - lam * ((1 - α) * (1 - α ^ 2) / (1 - 2 * α * Real.cos θ + α ^ 2)) := by
    nlinarith
  let q : ℝ := (1 - α) * (1 - α ^ 2) / (1 - 2 * α * Real.cos θ + α ^ 2)
  have hcast : (1 : ℂ) - (lam : ℂ) * (q : ℂ) = ((1 - lam * q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hreal.ne'

/-- Decay rate $\beta(\lambda, \alpha) = \frac{B - \sqrt{B^2 - 4\alpha^2}}{2\alpha} \in (0, 1)$,
where $B = 1 + \alpha^2 - \lambda(1 - \alpha)(1 - \alpha^2)$, governing the explicit closed-form
inverse of $I - T_{\lambda k_\alpha}$ for $\lambda < (1 + \alpha)^{-1}$ (Subsection 7.5). -/
def geomInvRate (α lam : ℝ) : ℝ :=
  let B := 1 + α ^ 2 - lam * (1 - α) * (1 - α ^ 2)
  (B - Real.sqrt (B ^ 2 - 4 * α ^ 2)) / (2 * α)

private theorem geomInvRate_props (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    {lam : ℝ} (hlam : lam < (1 + α)⁻¹) :
    0 < geomInvRate α lam ∧ geomInvRate α lam < 1 ∧
      α * (1 + (geomInvRate α lam) ^ 2) =
        (1 + α ^ 2 - lam * (1 - α) * (1 - α ^ 2)) * geomInvRate α lam := by
  let B : ℝ := 1 + α ^ 2 - lam * (1 - α) * (1 - α ^ 2)
  have h1α_pos : 0 < 1 + α := by linarith
  have hlam1 : lam * (1 + α) < 1 := by
    calc lam * (1 + α) < (1 + α)⁻¹ * (1 + α) := mul_lt_mul_of_pos_right hlam h1α_pos
      _ = 1 := inv_mul_cancel₀ h1α_pos.ne'
  have hB_gt : 2 * α < B := by
    dsimp [B]
    have hfac : (1 - α) * (1 - α ^ 2) = (1 - α) ^ 2 * (1 + α) := by ring
    have hsq : 0 < (1 - α) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα1)
    nlinarith
  have hdisc_pos : 0 < B ^ 2 - 4 * α ^ 2 := by nlinarith
  have hsqrt_sq : Real.sqrt (B ^ 2 - 4 * α ^ 2) ^ 2 = B ^ 2 - 4 * α ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  have hsqrt_lt_B : Real.sqrt (B ^ 2 - 4 * α ^ 2) < B := by
    nlinarith [Real.sqrt_nonneg (B ^ 2 - 4 * α ^ 2)]
  have hB2_lt_sqrt : B - 2 * α < Real.sqrt (B ^ 2 - 4 * α ^ 2) := by
    have hsq_lt : (B - 2 * α) ^ 2 < Real.sqrt (B ^ 2 - 4 * α ^ 2) ^ 2 := by
      rw [hsqrt_sq]
      nlinarith
    nlinarith [Real.sqrt_nonneg (B ^ 2 - 4 * α ^ 2)]
  have hpos : 0 < geomInvRate α lam := by
    dsimp [geomInvRate]
    exact div_pos (sub_pos.mpr hsqrt_lt_B) (by positivity)
  have hlt1 : geomInvRate α lam < 1 := by
    dsimp [geomInvRate]
    rw [div_lt_one (by positivity)]
    linarith
  have hquad : α * (1 + (geomInvRate α lam) ^ 2) = B * geomInvRate α lam := by
    change α * (1 + ((B - Real.sqrt (B ^ 2 - 4 * α ^ 2)) / (2 * α)) ^ 2) =
      B * ((B - Real.sqrt (B ^ 2 - 4 * α ^ 2)) / (2 * α))
    field_simp [hα0.ne']
    have h4 : B ^ 2 - α ^ 2 * 4 = B ^ 2 - 4 * α ^ 2 := by ring
    rw [h4]
    linear_combination hsqrt_sq
  exact ⟨hpos, hlt1, hquad⟩

/-- Explicit closed-form inverse kernel $g_{\lambda, \alpha} \in \ell^1(\mathbb{Z})$ satisfying
$(I - T_{\lambda k_\alpha})^{-1} = I + T_{g_{\lambda, \alpha}}$ for $\lambda < (1 + \alpha)^{-1}$,
given by $g_{\lambda, \alpha}(n) =
\frac{\lambda(1 - \alpha)(1 - \alpha^2)\beta}{\alpha(1 - \beta^2)} \beta^{|n|}$ with
$\beta = \mathrm{geomInvRate}(\alpha, \lambda)$ (Subsection 7.5). -/
def geomInvKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : lam < (1 + α)⁻¹) :
    lp (fun _ : ℤ ↦ ℝ) 1 :=
  let β := geomInvRate α lam
  let c := lam * (1 - α) * (1 - α ^ 2) * β / (α * (1 - β ^ 2))
  ⟨fun n : ℤ ↦ c * β ^ n.natAbs, by
    obtain ⟨hβ0, hβ1, -⟩ := geomInvRate_props α hα0 hα1 hlam
    change Memℓp (fun n : ℤ ↦ c * β ^ n.natAbs) 1
    rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine ((summable_rpow_natAbs hβ0.le hβ1).mul_left |c|).congr fun n ↦ ?_
    rw [abs_mul, abs_of_pos (pow_pos hβ0 _)]⟩

/-- Coordinate formula for `geomInvKernel`. -/
@[simp, grind =]
theorem geomInvKernel_apply (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : lam < (1 + α)⁻¹) (n : ℤ) :
    geomInvKernel α hα0 hα1 hlam n =
      (lam * (1 - α) * (1 - α ^ 2) * geomInvRate α lam /
          (α * (1 - (geomInvRate α lam) ^ 2))) *
        (geomInvRate α lam) ^ |n| := by
  change (lam * (1 - α) * (1 - α ^ 2) * geomInvRate α lam /
      (α * (1 - (geomInvRate α lam) ^ 2))) *
      (geomInvRate α lam) ^ n.natAbs =
    (lam * (1 - α) * (1 - α ^ 2) * geomInvRate α lam /
      (α * (1 - (geomInvRate α lam) ^ 2))) *
      (geomInvRate α lam) ^ |n|
  rw [← Int.natCast_natAbs, zpow_natCast]

/-- Exact $\ell^1(\mathbb{Z})$-norm of `geomInvKernel` (Subsection 7.5):
$\|g_{\lambda, \alpha}\|_{\ell^1} =
\frac{|\lambda|(1 - \alpha)(1 - \alpha^2)\beta}{\alpha(1 - \beta)^2}$. -/
theorem norm_geomInvKernel_eq (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : lam < (1 + α)⁻¹) :
    ‖geomInvKernel α hα0 hα1 hlam‖ =
      |lam| * (1 - α) * (1 - α ^ 2) * geomInvRate α lam / (α * (1 - geomInvRate α lam) ^ 2) := by
  obtain ⟨hβ0, hβ1, -⟩ := geomInvRate_props α hα0 hα1 hlam
  let β := geomInvRate α lam
  let c := lam * (1 - α) * (1 - α ^ 2) * β / (α * (1 - β ^ 2))
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]
  have hcongr :
      (∑' n : ℤ, |geomInvKernel α hα0 hα1 hlam n|) = |c| * ∑' n : ℤ, β ^ n.natAbs := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    change |c * β ^ n.natAbs| = |c| * β ^ n.natAbs
    rw [abs_mul, abs_of_pos (pow_pos hβ0 _)]
  rw [hcongr, tsum_rpow_natAbs hβ0.le hβ1]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have hc_abs : |c| = |lam| * (1 - α) * (1 - α ^ 2) * β / (α * (1 - β ^ 2)) := by
    dsimp [c]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos h1α, abs_of_pos h1α2,
      abs_of_pos hβ0, abs_of_pos hα0, abs_of_pos h1β2]
  rw [hc_abs]
  have hβ2 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [hβ2]
  have h1pβ : 1 + β ≠ 0 := by linarith
  field_simp [hα0.ne', h1β.ne', h1pβ]
  ring

private theorem tsum_geom_prod_at (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℤ) :
    (∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs) * ((α - β) * (1 - α * β)) =
      α * (1 - β ^ 2) * α ^ n.natAbs - β * (1 - α ^ 2) * β ^ n.natAbs := by
  wlog hn : 0 ≤ n with H
  · push Not at hn
    have hneg_n : 0 ≤ -n := by linarith
    have hsym :
        (∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs) =
          ∑' m : ℤ, α ^ (-n - m).natAbs * β ^ m.natAbs := by
      refine ((Equiv.neg ℤ).tsum_eq (fun m ↦ α ^ (n - m).natAbs * β ^ m.natAbs)).symm.trans ?_
      refine tsum_congr fun m ↦ ?_
      have ha1 : (n - (Equiv.neg ℤ m)).natAbs = (-n - m).natAbs := by
        simp only [Equiv.neg_apply]
        omega
      have ha2 : (Equiv.neg ℤ m).natAbs = m.natAbs := by
        simp only [Equiv.neg_apply, Int.natAbs_neg]
      rw [ha1, ha2]
    have habs_neg : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    rw [hsym, ← habs_neg]
    exact H α β hα0 hα1 hβ0 hβ1 (-n) hneg_n
  · have hαβ1 : α * β < 1 := by nlinarith
    have h1αβ : 1 - α * β ≠ 0 := (sub_pos.mpr hαβ1).ne'
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hsum : Summable fun m : ℤ ↦ α ^ ((N : ℤ) - m).natAbs * β ^ m.natAbs := by
      refine (summable_rpow_natAbs hβ0.le hβ1).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hle1 : α ^ ((N : ℤ) - m).natAbs ≤ 1 := pow_le_one₀ hα0.le hα1.le
      nlinarith [pow_pos hβ0 m.natAbs]
    have hs1 :
        Summable fun k : ℕ ↦ α ^ ((N : ℤ) - ((k : ℤ) + 1)).natAbs * β ^ ((k : ℤ) + 1).natAbs :=
      hsum.comp_injective fun _ _ h ↦ by omega
    have hs2 :
        Summable fun k : ℕ ↦ α ^ ((N : ℤ) - -((k : ℤ) + 1)).natAbs * β ^ (-((k : ℤ) + 1)).natAbs :=
      hsum.comp_injective fun _ _ h ↦ by omega
    have h0 : α ^ ((N : ℤ) - 0).natAbs * β ^ (0 : ℤ).natAbs = α ^ N := by simp
    have hneg_sum :
        (∑' k : ℕ, α ^ ((N : ℤ) - -((k : ℤ) + 1)).natAbs * β ^ (-((k : ℤ) + 1)).natAbs) =
          (α ^ (N + 1) * β) * (1 - α * β)⁻¹ := by
      have hterm : ∀ k : ℕ,
          α ^ ((N : ℤ) - -((k : ℤ) + 1)).natAbs * β ^ (-((k : ℤ) + 1)).natAbs =
            (α ^ (N + 1) * β) * (α * β) ^ k := fun k ↦ by
        have ha1 : ((N : ℤ) - -((k : ℤ) + 1)).natAbs = N + 1 + k := by omega
        have ha2 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
        rw [ha1, ha2, pow_add, pow_succ', mul_pow]
        ring
      simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hαβ1]
    have hpos_sum :
        (∑' k : ℕ, α ^ ((N : ℤ) - ((k : ℤ) + 1)).natAbs * β ^ ((k : ℤ) + 1).natAbs) =
          (∑ k ∈ Finset.range N, α ^ (N - 1 - k) * β ^ (k + 1)) +
            (α * β ^ (N + 1)) * (1 - α * β)⁻¹ := by
      rw [← hs1.sum_add_tsum_nat_add N]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have ha1 : ((N : ℤ) - ((k : ℤ) + 1)).natAbs = N - 1 - k := by omega
        have ha2 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
        rw [ha1, ha2]
      · have hterm : ∀ k : ℕ,
            α ^ ((N : ℤ) - (((k + N : ℕ) : ℤ) + 1)).natAbs *
              β ^ (((k + N : ℕ) : ℤ) + 1).natAbs =
            (α * β ^ (N + 1)) * (α * β) ^ k := fun k ↦ by
          have ha1 : ((N : ℤ) - (((k + N : ℕ) : ℤ) + 1)).natAbs = k + 1 := by omega
          have ha2 : (((k + N : ℕ) : ℤ) + 1).natAbs = N + 1 + k := by omega
          rw [ha1, ha2, pow_succ', pow_add, mul_pow]
          ring
        simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hαβ1]
    have htsum_eq :
        (∑' m : ℤ, α ^ ((N : ℤ) - m).natAbs * β ^ m.natAbs) =
          ((∑ k ∈ Finset.range N, α ^ (N - 1 - k) * β ^ (k + 1)) +
            (α * β ^ (N + 1)) * (1 - α * β)⁻¹) +
          α ^ N +
          (α ^ (N + 1) * β) * (1 - α * β)⁻¹ := by
      calc (∑' m : ℤ, α ^ ((N : ℤ) - m).natAbs * β ^ m.natAbs)
          = (∑' k : ℕ, α ^ ((N : ℤ) - ((k : ℤ) + 1)).natAbs * β ^ ((k : ℤ) + 1).natAbs) +
              α ^ ((N : ℤ) - 0).natAbs * β ^ (0 : ℤ).natAbs +
              (∑' k : ℕ, α ^ ((N : ℤ) - -((k : ℤ) + 1)).natAbs * β ^ (-((k : ℤ) + 1)).natAbs) :=
            tsum_of_add_one_of_neg_add_one hs1 hs2
        _ = ((∑ k ∈ Finset.range N, α ^ (N - 1 - k) * β ^ (k + 1)) +
              (α * β ^ (N + 1)) * (1 - α * β)⁻¹) +
            α ^ N +
            (α ^ (N + 1) * β) * (1 - α * β)⁻¹ := by
            rw [hpos_sum, h0, hneg_sum]
    rw [htsum_eq]
    have hfin_id :
        (α ^ N + ∑ k ∈ Finset.range N, α ^ (N - 1 - k) * β ^ (k + 1)) * (α - β) =
          α ^ (N + 1) - β ^ (N + 1) := by
      clear hn hsum hs1 hs2 h0 hneg_sum hpos_sum htsum_eq
      induction N with
      | zero => simp [pow_one]
      | succ M ih =>
        have hsub0 : M + 1 - 1 - M = 0 := by omega
        rw [Finset.sum_range_succ, hsub0, pow_zero]
        simp only [Nat.add_sub_cancel]
        have hstep :
            (α ^ (M + 1) +
                ((∑ k ∈ Finset.range M, α ^ (M - k) * β ^ (k + 1)) +
                  1 * β ^ (M + 1))) * (α - β) =
              α * ((α ^ M + ∑ k ∈ Finset.range M, α ^ (M - 1 - k) * β ^ (k + 1)) * (α - β)) +
                β ^ (M + 1) * (α - β) := by
          have hsum_shift :
              (∑ k ∈ Finset.range M, α ^ (M - k) * β ^ (k + 1)) =
                α * ∑ k ∈ Finset.range M, α ^ (M - 1 - k) * β ^ (k + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            have hexp : M - k = (M - 1 - k) + 1 := by omega
            rw [hexp, pow_succ']
            ring
          rw [hsum_shift, pow_succ']
          ring
        rw [hstep, ih]
        ring
    simp only [Int.natAbs_natCast]
    calc
      (((∑ k ∈ Finset.range N, α ^ (N - 1 - k) * β ^ (k + 1)) +
          (α * β ^ (N + 1)) * (1 - α * β)⁻¹) + α ^ N +
        (α ^ (N + 1) * β) * (1 - α * β)⁻¹) * ((α - β) * (1 - α * β))
          = ((α ^ N + ∑ k ∈ Finset.range N, α ^ (N - 1 - k) * β ^ (k + 1)) * (α - β)) *
              (1 - α * β) +
            (α * β ^ (N + 1) + α ^ (N + 1) * β) * (α - β) * ((1 - α * β) * (1 - α * β)⁻¹) := by
              ring
      _ = (α ^ (N + 1) - β ^ (N + 1)) * (1 - α * β) +
            (α * β ^ (N + 1) + α ^ (N + 1) * β) * (α - β) := by
              rw [hfin_id, mul_inv_cancel₀ h1αβ, mul_one]
      _ = α * (1 - β ^ 2) * α ^ N - β * (1 - α ^ 2) * β ^ N := by
              rw [pow_succ', pow_succ']
              ring

/-- Exact algebraic convolution identity $(\delta_0 - \lambda k_\alpha) * (\delta_0 +
g_{\lambda, \alpha}) = \delta_0$ in $\ell^1(\mathbb{Z})$ for $\lambda < (1 + \alpha)^{-1}$
(Subsection 7.5). -/
theorem lpOneConv_one_sub_smul_geomKernel_one_add_geomInvKernel
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : lam < (1 + α)⁻¹) :
    lpOneConv (lp.single 1 0 1 - lam • geomKernel α hα0 hα1)
        (lp.single 1 0 1 + geomInvKernel α hα0 hα1 hlam) =
      lp.single 1 0 1 := by
  obtain ⟨hβ0, hβ1, hquad⟩ := geomInvRate_props α hα0 hα1 hlam
  let β := geomInvRate α lam
  let c := lam * (1 - α) * (1 - α ^ 2) * β / (α * (1 - β ^ 2))
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have h1αβ : 0 < 1 - α * β := by nlinarith
  have hconv_coord : ∀ n : ℤ,
      lpOneConv (geomKernel α hα0 hα1) (geomInvKernel α hα0 hα1 hlam) n =
        (1 - α) * c * (∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs) := by
    intro n
    rw [lpOneConv_apply, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    change ((1 - α) * α ^ (n - m).natAbs) * (c * β ^ m.natAbs) = _
    ring
  ext n
  have hlhs :
      lpOneConv (lp.single 1 0 1 - lam • geomKernel α hα0 hα1)
          (lp.single 1 0 1 + geomInvKernel α hα0 hα1 hlam) n =
        (lp.single 1 (0 : ℤ) (1 : ℝ) : lp (fun _ : ℤ ↦ ℝ) 1) n +
          geomInvKernel α hα0 hα1 hlam n -
          lam * geomKernel α hα0 hα1 n -
          lam * lpOneConv (geomKernel α hα0 hα1) (geomInvKernel α hα0 hα1 hlam) n := by
    simp only [lpOneConv_sub_left, lpOneConv_add_right, lpOneConv_single_zero_left,
      lpOneConv_smul_left, lpOneConv_single_zero_right, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlhs, hconv_coord n]
  have hcancel :
      geomInvKernel α hα0 hα1 hlam n - lam * geomKernel α hα0 hα1 n -
        lam * ((1 - α) * c * (∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs)) = 0 := by
    have h1 :
        (geomInvKernel α hα0 hα1 hlam n - lam * geomKernel α hα0 hα1 n -
            lam * ((1 - α) * c * (∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs))) *
          ((α - β) * (1 - α * β)) = 0 := by
      have hgk : geomKernel α hα0 hα1 n = (1 - α) * α ^ n.natAbs := rfl
      have hgi : geomInvKernel α hα0 hα1 hlam n = c * β ^ n.natAbs := rfl
      rw [hgk, hgi]
      calc (c * β ^ n.natAbs - lam * ((1 - α) * α ^ n.natAbs) -
              lam * ((1 - α) * c * (∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs))) *
            ((α - β) * (1 - α * β))
          = (c * ((α - β) * (1 - α * β))) * β ^ n.natAbs -
              lam * (1 - α) * ((α - β) * (1 - α * β)) * α ^ n.natAbs -
              lam * (1 - α) * c *
                ((∑' m : ℤ, α ^ (n - m).natAbs * β ^ m.natAbs) * ((α - β) * (1 - α * β))) := by
              ring
        _ = (c * ((α - β) * (1 - α * β))) * β ^ n.natAbs -
              lam * (1 - α) * ((α - β) * (1 - α * β)) * α ^ n.natAbs -
              lam * (1 - α) * c *
                (α * (1 - β ^ 2) * α ^ n.natAbs - β * (1 - α ^ 2) * β ^ n.natAbs) := by
              rw [tsum_geom_prod_at α β hα0 hα1 hβ0 hβ1 n]
        _ = 0 := by
              have hden : α * (1 - β ^ 2) ≠ 0 := (mul_pos hα0 h1β2).ne'
              have hquad_rel' :
                  (α - β) * (1 - α * β) = -lam * (1 - α) * (1 - α ^ 2) * β := by
                linarith
              dsimp [c]
              rw [hquad_rel']
              field_simp [hden]
              ring
    by_cases hab : α = β
    · have hab' : geomInvRate α lam = α := hab.symm
      have hlam0 : lam = 0 := by
        have hq := hquad
        rw [hab'] at hq
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
        have hzero : lam * ((1 - α) * (1 - α ^ 2) * α) = 0 := by linarith
        have hpos_fac : 0 < (1 - α) * (1 - α ^ 2) * α := mul_pos (mul_pos h1α h1α2) hα0
        exact (mul_eq_zero.mp hzero).resolve_right hpos_fac.ne'
      have hc0 : c = 0 := by simp [c, hlam0]
      have hgk : geomKernel α hα0 hα1 n = (1 - α) * α ^ n.natAbs := rfl
      have hgi : geomInvKernel α hα0 hα1 hlam n = c * β ^ n.natAbs := rfl
      rw [hgk, hgi, hc0, hlam0]
      ring
    · have hne1 : α - β ≠ 0 := sub_ne_zero.mpr hab
      have hne2 : 1 - α * β ≠ 0 := h1αβ.ne'
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hne1 hne2)
  linarith

/-- Explicit operator-inverse identity
$(I - T_{\lambda k_\alpha})(I + T_{g_{\lambda, \alpha}}) = I$ on $\ell^p_{q, r}(\mathbb{Z})$
(Subsection 7.5). -/
theorem one_sub_convOp_smul_geomKernel_mul_one_add_geomInvKernel
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p ≤ q) (hp : p ≠ ∞)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : lam < (1 + α)⁻¹) :
    (1 - convOp (p := p) (q := q) (r := r) hpq hp (lam • geomKernel α hα0 hα1)) *
      (1 + convOp (p := p) (q := q) (r := r) hpq hp (geomInvKernel α hα0 hα1 hlam)) = 1 := by
  let e₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 0 1
  have h1 :
      convOp (p := p) (q := q) (r := r) hpq hp (e₀ - lam • geomKernel α hα0 hα1) =
        1 - convOp hpq hp (lam • geomKernel α hα0 hα1) := by
    rw [convOp_sub, convOp_single_zero]
    rfl
  have h2 :
      convOp (p := p) (q := q) (r := r) hpq hp (e₀ + geomInvKernel α hα0 hα1 hlam) =
        1 + convOp hpq hp (geomInvKernel α hα0 hα1 hlam) := by
    rw [convOp_add, convOp_single_zero]
    rfl
  rw [← h1, ← h2, ContinuousLinearMap.mul_def, ← convOp_lpOneConv,
    lpOneConv_one_sub_smul_geomKernel_one_add_geomInvKernel α hα0 hα1 hlam]
  exact convOp_single_zero hpq hp

/-- Explicit quantitative stability estimate
$\|x\|_{\ell^p_{q, r}} \le C(\lambda, \alpha) \|f\|_{\ell^p_{q, r}}$ for the geometric
convolution equation $(I - T_{\lambda k_\alpha}) x = f$ (Subsection 7.5). -/
theorem norm_le_of_one_sub_convOp_smul_geomKernel_apply_eq
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p ≤ q) (hp : p ≠ ∞)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : lam < (1 + α)⁻¹)
    {x f : BourgainMorreySeq p q r}
    (hx : (1 - convOp (p := p) (q := q) (r := r) hpq hp (lam • geomKernel α hα0 hα1)) x = f) :
    ‖x‖ ≤
      (1 + 25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) *
          (|lam| * (1 - α) * (1 - α ^ 2) * geomInvRate α lam /
            (α * (1 - geomInvRate α lam) ^ 2))) *
        ‖f‖ := by
  let g := geomInvKernel α hα0 hα1 hlam
  have hcomm :
      (1 + convOp (p := p) (q := q) (r := r) hpq hp g) *
        (1 - convOp (p := p) (q := q) (r := r) hpq hp (lam • geomKernel α hα0 hα1)) = 1 := by
    have hc := BourgainMorreySeq.convCLM_comm (p := p) (q := q) (r := r) hpq hp g
      (lam • geomKernel α hα0 hα1)
    have hconv_g : convOp (p := p) (q := q) (r := r) hpq hp g =
        BourgainMorreySeq.convCLM (p := p) (q := q) (r := r) hpq hp g :=
      convOp_def hpq hp g
    have hconv_k : convOp (p := p) (q := q) (r := r) hpq hp (lam • geomKernel α hα0 hα1) =
        BourgainMorreySeq.convCLM (p := p) (q := q) (r := r) hpq hp (lam • geomKernel α hα0 hα1) :=
      convOp_def hpq hp (lam • geomKernel α hα0 hα1)
    have hmul := one_sub_convOp_smul_geomKernel_mul_one_add_geomInvKernel
      (p := p) (q := q) (r := r) hpq hp α hα0 hα1 hlam
    rw [hconv_g, hconv_k, one_add_mul_one_sub_comm _ _ hc, ← hconv_g, ← hconv_k]
    exact hmul
  have hxeq : x = (1 + convOp (p := p) (q := q) (r := r) hpq hp g) f := by
    have h1 := congrArg
      (1 + convOp (p := p) (q := q) (r := r) hpq hp g :
        BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)
      hx
    change ((1 + convOp (p := p) (q := q) (r := r) hpq hp g) *
        (1 - convOp (p := p) (q := q) (r := r) hpq hp (lam • geomKernel α hα0 hα1))) x =
      (1 + convOp (p := p) (q := q) (r := r) hpq hp g) f at h1
    rw [hcomm, one_apply_eq_self] at h1
    exact h1
  rw [hxeq]
  have hop :
      ‖(1 + convOp (p := p) (q := q) (r := r) hpq hp g) f‖ ≤
        ‖(1 + convOp (p := p) (q := q) (r := r) hpq hp g)‖ * ‖f‖ :=
    (1 + convOp (p := p) (q := q) (r := r) hpq hp g).le_opNorm f
  have hnorm_op :
      ‖1 + convOp (p := p) (q := q) (r := r) hpq hp g‖ ≤
        1 + 25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
          (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) *
            (|lam| * (1 - α) * (1 - α ^ 2) * geomInvRate α lam /
              (α * (1 - geomInvRate α lam) ^ 2)) := by
    calc ‖1 + convOp (p := p) (q := q) (r := r) hpq hp g‖
        ≤ ‖(1 : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)‖ +
            ‖convOp (p := p) (q := q) (r := r) hpq hp g‖ := norm_add_le _ _
      _ ≤ 1 + 25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
            (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖g‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (norm_convOp_le hpq hp g)
      _ = _ := by
          dsimp [g]
          rw [norm_geomInvKernel_eq]
  exact hop.trans (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg f))

end GeometricExample

/-! ### Section 7.6: Nonlinear perturbations via Banach's fixed point theorem -/

section NonlinearPerturbations

/-- **Proposition (Nonlinear fixed point, Subsection 7.6)**: let $k \in \ell^1(\mathbb{Z})$ be
such that $I - T_k$ is invertible on $\ell^p_{q, r}(\mathbb{Z})$ ($1 \le p \le q \le \infty$,
$p < \infty$, $1 \le r \le \infty$), and let $F : \ell^p_{q, r}(\mathbb{Z}) \to
\ell^p_{q, r}(\mathbb{Z})$ be Lipschitz with constant $L_F$ satisfying
$L_F \|(I - T_k)^{-1}\|_{\mathcal{L}(\ell^p_{q, r})} < 1$. Then for every
$f \in \ell^p_{q, r}(\mathbb{Z})$ the nonlinear difference equation
$x = T_k x + F(x) + f$ admits a unique solution $x \in \ell^p_{q, r}(\mathbb{Z})$ obtained by
Banach's fixed point theorem, satisfying the explicit a priori bound
$\|x\| \le (1 - L_F \|(I - T_k)^{-1}\|)^{-1} \|(I - T_k)^{-1}\| \|F(0) + f\|$. -/
theorem nonlinear_difference_eq_existsUnique {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1)
    (hu : IsUnit (1 - convOp (p := p) (q := q) (r := r) hpq hp k))
    (F : BourgainMorreySeq p q r → BourgainMorreySeq p q r)
    (L_F : ℝ≥0) (hF : LipschitzWith L_F F)
    (hsmall :
      (L_F : ℝ) *
        ‖(↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)‖ < 1)
    (f : BourgainMorreySeq p q r) :
    ∃! x : BourgainMorreySeq p q r,
      x = convOp (p := p) (q := q) (r := r) hpq hp k x + F x + f ∧
        ‖x‖ ≤
          (1 - (L_F : ℝ) *
            ‖(↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)‖)⁻¹ *
            ‖(↑(hu.unit⁻¹) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)‖ *
            ‖F 0 + f‖ := by
  let U : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r := ↑(hu.unit⁻¹)
  let Φ : BourgainMorreySeq p q r → BourgainMorreySeq p q r := fun x ↦ U (F x + f)
  let K : ℝ≥0 := L_F * ‖U‖₊
  have hK_coe : (K : ℝ) = (L_F : ℝ) * ‖U‖ := rfl
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, hK_coe]
    exact hsmall
  have hΦ_lip : LipschitzWith K Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp [Φ]
    rw [dist_eq_norm, ← map_sub, add_sub_add_right_eq_sub, hK_coe]
    calc ‖U (F x - F y)‖ ≤ ‖U‖ * ‖F x - F y‖ := U.le_opNorm (F x - F y)
      _ ≤ ‖U‖ * ((L_F : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (dist_eq_norm (F x) (F y) ▸ hF.dist_le_mul x y) (norm_nonneg U)
      _ = (L_F : ℝ) * ‖U‖ * dist x y := by ring
  have hcontr : ContractingWith K Φ := ⟨hK_lt, hΦ_lip⟩
  have hiff : ∀ x : BourgainMorreySeq p q r,
      x = convOp (p := p) (q := q) (r := r) hpq hp k x + F x + f ↔ IsFixedPt Φ x := by
    intro x
    rw [IsFixedPt]
    constructor
    · intro hx
      have hsub : (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x = F x + f := by
        change x - convOp hpq hp k x = F x + f
        rw [sub_eq_iff_eq_add', ← add_assoc]
        exact hx
      exact (eq_inv_apply_of_one_sub_convOp_apply_eq hpq hp k hu hsub).symm
    · intro hfix
      have h1 :
          (1 - convOp (p := p) (q := q) (r := r) hpq hp k) (Φ x) =
            (1 - convOp (p := p) (q := q) (r := r) hpq hp k) x :=
        congrArg
          (1 - convOp (p := p) (q := q) (r := r) hpq hp k :
            BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)
          hfix
      have hlhs :
          (1 - convOp (p := p) (q := q) (r := r) hpq hp k) (Φ x) = F x + f := by
        have hcomp :
            ((1 - convOp (p := p) (q := q) (r := r) hpq hp k :
              BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) * U) (F x + f) =
              F x + f := by
          rw [isUnit_mul_inv_eq_one hu, one_apply_eq_self]
        exact hcomp
      rw [hlhs] at h1
      change F x + f = x - convOp hpq hp k x at h1
      rw [eq_sub_iff_add_eq', ← add_assoc] at h1
      exact h1.symm
  let x₀ := hcontr.fixedPoint Φ
  have hx₀_fix : IsFixedPt Φ x₀ := hcontr.fixedPoint_isFixedPt
  have hx₀_norm :
      ‖x₀‖ ≤ (1 - (L_F : ℝ) * ‖U‖)⁻¹ * ‖U‖ * ‖F 0 + f‖ := by
    have hd := hcontr.dist_fixedPoint_le 0
    rw [dist_zero_left] at hd
    have h0 : dist (0 : BourgainMorreySeq p q r) (Φ 0) ≤ ‖U‖ * ‖F 0 + f‖ := by
      rw [dist_zero_left]
      exact U.le_opNorm (F 0 + f)
    have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr (by rw [hK_coe]; exact hsmall)
    calc ‖x₀‖ ≤ dist 0 (Φ 0) / (1 - (K : ℝ)) := hd
      _ ≤ (‖U‖ * ‖F 0 + f‖) / (1 - (K : ℝ)) :=
          div_le_div_of_nonneg_right h0 hpos.le
      _ = (1 - (L_F : ℝ) * ‖U‖)⁻¹ * ‖U‖ * ‖F 0 + f‖ := by
          rw [hK_coe, div_eq_inv_mul, ← mul_assoc]
  refine ⟨x₀, ⟨(hiff x₀).mpr hx₀_fix, hx₀_norm⟩, ?_⟩
  rintro y ⟨hy, -⟩
  exact hcontr.fixedPoint_unique ((hiff y).mp hy)

end NonlinearPerturbations

end Papers.arxiv_2602_00322
