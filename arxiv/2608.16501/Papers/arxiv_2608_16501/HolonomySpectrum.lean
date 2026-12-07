module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.MetricSpace.Basic

/-!
# Twisted Torus Spectra, Deep Holes, and Imaginary-Quadratic Optimizers

This module formalizes Sections 1–2 of Michel Planat's paper *Symmetry-Fixed Holonomies and
Spectral Isolation in Two-Cycle Photonic Geometries: A Square Parent Manifold for a Qubit and a
Hexagonal Qutrit Manifold* (`arXiv:2608.16501v1`).

For a complex modulus $\tau = x + i y \in \mathbb{H}$ ($y > 0$) with period lattice
$\Gamma_\tau = \mathbb{Z} + \tau \mathbb{Z}$, a flat unitary line bundle on the complex torus
$E_\tau = \mathbb{C}/\Gamma_\tau$ is parameterized by two commuting holonomies
$a = (u,v) \in \mathbb{R}^2/\mathbb{Z}^2$. Its twisted scalar Laplacian has eigenvalues
$\lambda_{m,n}(a) = \kappa^2 Q_\tau((m,n) + a)$ ($\kappa = 2\pi$), where
$Q_\tau(q) = q^T G_\tau^{-1} q$ is the dual-lattice quadratic form associated with the period
Gram matrix $G_\tau$.

## Main declarations

- `Papers.arxiv_2608_16501.HolonomyTorus`, `Papers.arxiv_2608_16501.toHolonomyTorus`:
  the holonomy torus $\mathbb{R}^2/\mathbb{Z}^2$ modeled on `Fin 2 → AddCircle (1 : ℝ)`.
- `Papers.arxiv_2608_16501.gramMatrix`, `Papers.arxiv_2608_16501.invGramMatrix`,
  `Papers.arxiv_2608_16501.dualQuadForm`, `Papers.arxiv_2608_16501.torusEigenvalue`:
  the period Gram matrix $G_\tau$, dual metric $G_\tau^{-1}$, dual quadratic form $Q_\tau$, and
  twisted Laplacian eigenvalues $\lambda_{m,n}(a)$.
- `Papers.arxiv_2608_16501.minDualQuad`, `Papers.arxiv_2608_16501.IsDeepHole`:
  the lowest dual quadratic value $\delta_\tau(a) = \inf_{k \in \mathbb{Z}^2} Q_\tau(k + a)$ and
  global maximizers (deep holes).
- `Papers.arxiv_2608_16501.minDualQuad_imaginary_axis`,
  `Papers.arxiv_2608_16501.isDeepHole_imaginary_axis_iff`:
  exact formula
  $\delta_{it}(u,v) = \mathrm{dist}(u,\mathbb{Z})^2 + \mathrm{dist}(v,\mathbb{Z})^2 / t^2$
  and uniqueness of the antiperiodic maximizer $(1/2, 1/2)$ modulo $\mathbb{Z}^2$ for all $t > 0$.
- `Papers.arxiv_2608_16501.IsImaginaryQuadratic`,
  `Papers.arxiv_2608_16501.gramMatrix_rat_of_isImaginaryQuadratic`,
  `Papers.arxiv_2608_16501.isDeepHole_rat_of_isImaginaryQuadratic`,
  `Papers.arxiv_2608_16501.isDeepHole_torsion_of_isImaginaryQuadratic`:
  rationality of $G_\tau$, $G_\tau^{-1}$, and all deep holes (hence torsion in
  $\mathbb{R}^2/\mathbb{Z}^2$) when $\tau$ is imaginary quadratic, plus the non-CM counterexample
  for $\tau = i\sqrt{\pi}$.

## Source correspondence

- `SymmetryFixedHolonomiesarxiv.tex` (`arXiv:2608.16501v1`):
  - Eq.: `HolonomyTorus`, `toHolonomyTorus`
  - Eq.: `gramMatrix`, `invGramMatrix`, `dualQuadForm`,
    `torusEigenvalue`, `minDualQuad`, `IsDeepHole`
  - Proposition: `minDualQuad_imaginary_axis`,
    `isDeepHole_imaginary_axis_iff`
  - Proposition: `gramMatrix_rat_of_isImaginaryQuadratic`,
    `isDeepHole_rat_of_isImaginaryQuadratic`, `isDeepHole_torsion_of_isImaginaryQuadratic`
  - Remark:
    `not_isImaginaryQuadratic_imaginaryModulus_of_irrational_sq`,
    `not_isImaginaryQuadratic_I_mul_sqrt_pi`, `isDeepHole_I_mul_sqrt_pi_half`

## Formalization Notes

None.
-/

public section

open Complex Matrix UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Holonomy Torus, Period Gram Matrix, and Dual Quadratic Form -/

/-- The two-torus $\mathbb{R}^2/\mathbb{Z}^2$ of commuting holonomies $a = (u,v)$. -/
abbrev HolonomyTorus : Type := Fin 2 → AddCircle (1 : ℝ)

/-- Canonical projection $\mathbb{R}^2 \to \mathbb{R}^2/\mathbb{Z}^2$ from holonomy coordinates to
the holonomy torus. -/
@[expose] noncomputable def toHolonomyTorus (a : Fin 2 → ℝ) : HolonomyTorus :=
  fun i ↦ (a i : AddCircle (1 : ℝ))

@[simp]
lemma toHolonomyTorus_apply (a : Fin 2 → ℝ) (i : Fin 2) :
    toHolonomyTorus a i = (a i : AddCircle (1 : ℝ)) := by unfold toHolonomyTorus; rfl

lemma toHolonomyTorus_eq_iff (a b : Fin 2 → ℝ) :
    toHolonomyTorus a = toHolonomyTorus b ↔ ∀ i : Fin 2, ∃ k : ℤ, a i - b i = k := by
  simp only [funext_iff, toHolonomyTorus_apply, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h i
    exact ⟨-k, by push_cast; linarith⟩
  · obtain ⟨k, hk⟩ := h i
    exact ⟨-k, by push_cast; linarith⟩

/-- Torsion points of `HolonomyTorus` are precisely the images of rational coordinate pairs
`a : Fin 2 → ℚ`. -/
lemma isOfFinAddOrder_toHolonomyTorus_iff (a : Fin 2 → ℝ) :
    IsOfFinAddOrder (toHolonomyTorus a) ↔ ∀ i : Fin 2, ∃ q : ℚ, (q : ℝ) = a i := by
  constructor
  · intro h i
    obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    have hi : IsOfFinAddOrder (a i : AddCircle (1 : ℝ)) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, congrFun hn i⟩
    simpa using (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ))).mp hi
  · intro h
    have h0 : IsOfFinAddOrder (a 0 : AddCircle (1 : ℝ)) :=
      (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ))).mpr (by simpa using h 0)
    have h1 : IsOfFinAddOrder (a 1 : AddCircle (1 : ℝ)) :=
      (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ))).mpr (by simpa using h 1)
    obtain ⟨n₀, hn₀_pos, hn₀⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h0
    obtain ⟨n₁, hn₁_pos, hn₁⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h1
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n₀ * n₁, Nat.mul_pos hn₀_pos hn₁_pos, ?_⟩
    ext i; fin_cases i
    · simp only [Pi.smul_apply, Pi.zero_apply, toHolonomyTorus]
      erw [mul_nsmul, hn₀, smul_zero]
    · simp only [Pi.smul_apply, Pi.zero_apply, toHolonomyTorus]
      erw [mul_nsmul', hn₁, smul_zero]

/-- Helper constructing a `2 × 2` real matrix from its entries. -/
@[expose] def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ match i, j with
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

@[simp] lemma mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp] lemma mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp] lemma mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp] lemma mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- The period Gram matrix $G_\tau = \begin{pmatrix} 1 & x \\ x & |\tau|^2 \end{pmatrix}$ of the
basis $(1, \tau)$ for $\tau = x + i y \in \mathbb{H}$. -/
def gramMatrix (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 1 (τ : ℂ).re (τ : ℂ).re (Complex.normSq (τ : ℂ))

/-- The dual metric matrix
$G_\tau^{-1} = \frac{1}{y^2} \begin{pmatrix} |\tau|^2 & -x \\ -x & 1 \end{pmatrix}$ for
$\tau = x + i y \in \mathbb{H}$. -/
noncomputable def invGramMatrix (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let y2 := (τ : ℂ).im ^ 2
  mat2 (Complex.normSq (τ : ℂ) / y2) (-(τ : ℂ).re / y2) (-(τ : ℂ).re / y2) (1 / y2)

lemma invGramMatrix_def (τ : ℍ) :
    invGramMatrix τ =
      let y2 := (τ : ℂ).im ^ 2
      mat2 (Complex.normSq (τ : ℂ) / y2) (-(τ : ℂ).re / y2) (-(τ : ℂ).re / y2) (1 / y2) := by
  unfold invGramMatrix; rfl

lemma gramMatrix_isSymm (τ : ℍ) : (gramMatrix τ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gramMatrix]

lemma invGramMatrix_isSymm (τ : ℍ) : (invGramMatrix τ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invGramMatrix]

lemma det_gramMatrix (τ : ℍ) : (gramMatrix τ).det = (τ : ℂ).im ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [gramMatrix, mat2_00, mat2_01, mat2_10, mat2_11, Complex.normSq_apply]
  ring

lemma gramMatrix_mul_invGramMatrix (τ : ℍ) : gramMatrix τ * invGramMatrix τ = 1 := by
  have hy : (τ : ℂ).im ^ 2 ≠ 0 := pow_ne_zero 2 τ.im_pos.ne'
  apply mat2_ext <;>
  · simp [Matrix.mul_apply, Fin.sum_univ_two, gramMatrix, invGramMatrix, Complex.normSq_apply]
    field_simp
    ring

lemma invGramMatrix_mul_gramMatrix (τ : ℍ) : invGramMatrix τ * gramMatrix τ = 1 := by
  have h := congrArg Matrix.transpose (gramMatrix_mul_invGramMatrix τ)
  rwa [Matrix.transpose_mul, (gramMatrix_isSymm τ).eq, (invGramMatrix_isSymm τ).eq,
    Matrix.transpose_one] at h

/-- Explicit closed form of the dual-lattice quadratic form $Q_\tau(q) = q^T G_\tau^{-1} q$ in
terms of $\tau = x + i y$ and $q = (q_0, q_1)$. -/
noncomputable def dualQuadEval (τ : ℍ) (q : Fin 2 → ℝ) : ℝ :=
  ((q 0 * (τ : ℂ).re - q 1) ^ 2 + (q 0 * (τ : ℂ).im) ^ 2) / (τ : ℂ).im ^ 2

lemma dualQuadEval_def (τ : ℍ) (q : Fin 2 → ℝ) :
    dualQuadEval τ q =
      ((q 0 * (τ : ℂ).re - q 1) ^ 2 + (q 0 * (τ : ℂ).im) ^ 2) / (τ : ℂ).im ^ 2 := by
  unfold dualQuadEval; rfl

/-- The dual-lattice quadratic form $Q_\tau(q) = q^T G_\tau^{-1} q$ as a Mathlib
`QuadraticForm ℝ (Fin 2 → ℝ)`. -/
noncomputable def dualQuadForm (τ : ℍ) : QuadraticForm ℝ (Fin 2 → ℝ) :=
  (Matrix.toBilin' (invGramMatrix τ)).toQuadraticMap

theorem dualQuadForm_apply (τ : ℍ) (q : Fin 2 → ℝ) :
    dualQuadForm τ q = star q ⬝ᵥ (invGramMatrix τ *ᵥ q) := by
  simp [dualQuadForm, Matrix.toBilin'_apply']

theorem dualQuadForm_eq_eval (τ : ℍ) (q : Fin 2 → ℝ) :
    dualQuadForm τ q = dualQuadEval τ q := by
  have hy : (τ : ℂ).im ^ 2 ≠ 0 := pow_ne_zero 2 τ.im_pos.ne'
  rw [dualQuadForm_apply]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, invGramMatrix, dualQuadEval, mat2_00, mat2_01,
    mat2_10, mat2_11, star_trivial, Complex.normSq_apply]
  field_simp
  ring

lemma dualQuadForm_nonneg (τ : ℍ) (q : Fin 2 → ℝ) : 0 ≤ dualQuadForm τ q := by
  rw [dualQuadForm_eq_eval, dualQuadEval]
  positivity

lemma dualQuadForm_eq_zero_iff (τ : ℍ) (q : Fin 2 → ℝ) : dualQuadForm τ q = 0 ↔ q = 0 := by
  rw [dualQuadForm_eq_eval, dualQuadEval]
  have hy2 : 0 < (τ : ℂ).im ^ 2 := sq_pos_of_pos τ.im_pos
  rw [div_eq_zero_iff, or_iff_left hy2.ne']
  constructor
  · intro h
    have h1 : (q 0 * (τ : ℂ).re - q 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0 * (τ : ℂ).im)]
    have h2 : (q 0 * (τ : ℂ).im) ^ 2 = 0 := by
      nlinarith [sq_nonneg (q 0 * (τ : ℂ).re - q 1)]
    have hq0 : q 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp h2)).resolve_right τ.im_pos.ne'
    have hq1 : q 1 = 0 := by
      have := sq_eq_zero_iff.mp h1
      rw [hq0, zero_mul, zero_sub, neg_eq_zero] at this
      exact this
    ext i; fin_cases i <;> simp [hq0, hq1]
  · rintro rfl; simp

lemma dualQuadForm_pos (τ : ℍ) {q : Fin 2 → ℝ} (hq : q ≠ 0) : 0 < dualQuadForm τ q :=
  lt_of_le_of_ne (dualQuadForm_nonneg τ q) (Ne.symm ((dualQuadForm_eq_zero_iff τ q).not.mpr hq))

lemma invGramMatrix_posDef (τ : ℍ) : (invGramMatrix τ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (invGramMatrix_isSymm τ) fun x hx ↦ ?_
  have h := dualQuadForm_pos τ hx
  rwa [dualQuadForm_apply, star_trivial] at h

lemma gramMatrix_posDef (τ : ℍ) : (gramMatrix τ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrix_isSymm τ) fun x hx ↦ ?_
  have hval : x ⬝ᵥ (gramMatrix τ *ᵥ x) =
      (x 0 + x 1 * (τ : ℂ).re) ^ 2 + (x 1 * (τ : ℂ).im) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_two, mulVec, gramMatrix, mat2_00, mat2_01, mat2_10,
      mat2_11, Complex.normSq_apply]
    ring
  rw [star_trivial, hval]
  by_contra hle
  push Not at hle
  have ha : (x 0 + x 1 * (τ : ℂ).re) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 * (τ : ℂ).im)]
  have hb : (x 1 * (τ : ℂ).im) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 * (τ : ℂ).re)]
  have hx1 : x 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hb)).resolve_right τ.im_pos.ne'
  have hx0 : x 0 = 0 := by
    have := sq_eq_zero_iff.mp ha
    rw [hx1, zero_mul, add_zero] at this
    exact this
  apply hx
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- Lower coercive bound $Q_\tau(q) \ge c_\tau (q_0^2 + q_1^2)$ with $c_\tau > 0$. -/
lemma exists_pos_mul_normSq_le_dualQuadForm (τ : ℍ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Fin 2 → ℝ, c * (q 0 ^ 2 + q 1 ^ 2) ≤ dualQuadForm τ q := by
  have hy : 0 < (τ : ℂ).im := τ.im_pos
  let y := (τ : ℂ).im
  let x := (τ : ℂ).re
  let C := 2 * y ^ 2 + 2 * x ^ 2 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / C, by positivity, fun q ↦ ?_⟩
  rw [dualQuadForm_eq_eval, dualQuadEval]
  change (1 / C) * (q 0 ^ 2 + q 1 ^ 2) ≤
    ((q 0 * x - q 1) ^ 2 + (q 0 * y) ^ 2) / y ^ 2
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq1 : q 1 ^ 2 ≤ 2 * (q 0 * x - q 1) ^ 2 + 2 * x ^ 2 * q 0 ^ 2 := by
    nlinarith [sq_nonneg (2 * (q 0 * x) - q 1)]
  have hsum : y ^ 2 * (q 0 ^ 2 + q 1 ^ 2) ≤
      C * ((q 0 * x - q 1) ^ 2 + (q 0 * y) ^ 2) := by
    have hq1y : y ^ 2 * q 1 ^ 2 ≤
        2 * y ^ 2 * (q 0 * x - q 1) ^ 2 + 2 * x ^ 2 * (q 0 * y) ^ 2 := by
      calc y ^ 2 * q 1 ^ 2
        _ ≤ y ^ 2 * (2 * (q 0 * x - q 1) ^ 2 + 2 * x ^ 2 * q 0 ^ 2) :=
          mul_le_mul_of_nonneg_left hq1 (sq_nonneg y)
        _ = 2 * y ^ 2 * (q 0 * x - q 1) ^ 2 + 2 * x ^ 2 * (q 0 * y) ^ 2 := by ring
    have hnonneg : 0 ≤ (2 * x ^ 2 + 1) * (q 0 * x - q 1) ^ 2 +
        (2 * y ^ 2) * (q 0 * y) ^ 2 := by positivity
    dsimp [C]
    linarith
  nlinarith

/-- The twisted scalar Laplacian eigenvalue
$\lambda_{m,n}(a) = \kappa^2 Q_\tau((m,n) + a)$ with $\kappa = 2\pi$ (`eq:torus-spectrum`). -/
noncomputable def torusEigenvalue (τ : ℍ) (m n : ℤ) (a : Fin 2 → ℝ) : ℝ :=
  (2 * π) ^ 2 * dualQuadForm τ ![m + a 0, n + a 1]

lemma torusEigenvalue_def (τ : ℍ) (m n : ℤ) (a : Fin 2 → ℝ) :
    torusEigenvalue τ m n a = (2 * π) ^ 2 * dualQuadForm τ ![m + a 0, n + a 1] := by
  unfold torusEigenvalue; rfl

/-- The lowest dual-lattice quadratic value
$\delta_\tau(a) = \inf_{k \in \mathbb{Z}^2} Q_\tau(k + a)$ (`sec:spectra`). -/
noncomputable def minDualQuad (τ : ℍ) (a : Fin 2 → ℝ) : ℝ :=
  ⨅ k : Fin 2 → ℤ, dualQuadForm τ (fun i ↦ (k i : ℝ) + a i)

lemma minDualQuad_def (τ : ℍ) (a : Fin 2 → ℝ) :
    minDualQuad τ a = ⨅ k : Fin 2 → ℤ, dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) := by
  unfold minDualQuad; rfl

/-- The set of integer lattice vectors $\{k \in \mathbb{Z}^2 \mid Q_\tau(k + a) \le B\}$ is finite
for every bound $B \in \mathbb{R}$. -/
lemma finite_int_dualQuadForm_le (τ : ℍ) (a : Fin 2 → ℝ) (B : ℝ) :
    {k : Fin 2 → ℤ | dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≤ B}.Finite := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_normSq_le_dualQuadForm τ
  let R : ℝ := Real.sqrt (max B 0 / c)
  have hsub : {k : Fin 2 → ℤ | dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≤ B} ⊆
      {k : Fin 2 → ℤ | ∀ i : Fin 2, |(k i : ℝ) + a i| ≤ R} := by
    intro k hk i
    have h1 : c * (((k 0 : ℝ) + a 0) ^ 2 + ((k 1 : ℝ) + a 1) ^ 2) ≤ max B 0 :=
      (hbound _).trans (hk.trans (le_max_left B 0))
    have h20 : ((k 0 : ℝ) + a 0) ^ 2 ≤ max B 0 / c := by
      rw [le_div_iff₀ hc]
      nlinarith [sq_nonneg ((k 1 : ℝ) + a 1)]
    have h21 : ((k 1 : ℝ) + a 1) ^ 2 ≤ max B 0 / c := by
      rw [le_div_iff₀ hc]
      nlinarith [sq_nonneg ((k 0 : ℝ) + a 0)]
    have h2 : ((k i : ℝ) + a i) ^ 2 ≤ max B 0 / c := by
      fin_cases i
      · exact h20
      · exact h21
    calc |(k i : ℝ) + a i| = Real.sqrt (((k i : ℝ) + a i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (max B 0 / c) := Real.sqrt_le_sqrt h2
  refine Set.Finite.subset ?_ hsub
  have hcoord (i : Fin 2) : {m : ℤ | |(m : ℝ) + a i| ≤ R}.Finite := by
    refine Set.Finite.subset (Set.finite_Icc ⌈-R - a i⌉ ⌊R - a i⌋) fun m hm ↦ ?_
    simp only [Set.mem_ofPred_eq, abs_le] at hm
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  refine (((hcoord 0).prod (hcoord 1)).image (fun p : ℤ × ℤ ↦ ![p.1, p.2])).subset ?_
  intro k hk
  refine ⟨(k 0, k 1), ⟨hk 0, hk 1⟩, ?_⟩
  ext i; fin_cases i <;> rfl

/-- The infimum defining $\delta_\tau(a)$ is attained at some integer vector
$k \in \mathbb{Z}^2$. -/
theorem exists_minDualQuad_eq (τ : ℍ) (a : Fin 2 → ℝ) :
    ∃ k : Fin 2 → ℤ, dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) = minDualQuad τ a := by
  let B := dualQuadForm τ a
  let S := {k : Fin 2 → ℤ | dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≤ B}
  have hS_ne : S.Nonempty := ⟨0, by simp [S, B]⟩
  have hS_fin : S.Finite := finite_int_dualQuadForm_le τ a B
  obtain ⟨k₀, hk₀S, hk₀min⟩ := hS_fin.exists_minimalFor
    (fun k : Fin 2 → ℤ ↦ dualQuadForm τ (fun i ↦ (k i : ℝ) + a i)) S hS_ne
  refine ⟨k₀, le_antisymm ?_ (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
    dualQuadForm_nonneg τ _⟩ k₀)⟩
  refine le_ciInf fun k ↦ ?_
  by_cases hk : k ∈ S
  · exact not_lt.mp fun hlt ↦ not_lt_of_ge (hk₀min hk hlt.le) hlt
  · simp only [S, Set.mem_ofPred_eq, not_le] at hk
    exact hk₀S.trans hk.le

lemma minDualQuad_le (τ : ℍ) (a : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    minDualQuad τ a ≤ dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dualQuadForm_nonneg τ _⟩ k

lemma minDualQuad_nonneg (τ : ℍ) (a : Fin 2 → ℝ) : 0 ≤ minDualQuad τ a := by
  obtain ⟨k, hk⟩ := exists_minDualQuad_eq τ a
  rw [← hk]
  exact dualQuadForm_nonneg τ _

/-- $\delta_\tau(a)$ is invariant under integer shifts $a \mapsto a + m$ ($m \in \mathbb{Z}^2$). -/
theorem minDualQuad_add_int (τ : ℍ) (a : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    minDualQuad τ (fun i ↦ a i + (m i : ℝ)) = minDualQuad τ a := by
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.addRight (-m)
  rw [minDualQuad, minDualQuad, ← e.iInf_congr]
  intro k
  congr 1 with i
  simp only [e, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
  push_cast
  ring

/-- A point $a \in \mathbb{R}^2$ is a *deep hole* of $Q_\tau$ if it globally maximizes
$\delta_\tau(a)$ over $\mathbb{R}^2$. -/
@[expose] def IsDeepHole (τ : ℍ) (a : Fin 2 → ℝ) : Prop :=
  ∀ b : Fin 2 → ℝ, minDualQuad τ b ≤ minDualQuad τ a

/-! ### 2. Rectangular Tori (`prop:rectangular`) -/

/-- One-dimensional distance to the integers
$\mathrm{dist}(u, \mathbb{Z}) = \inf_{m \in \mathbb{Z}} |u - m|$. -/
@[expose] noncomputable def distInt (u : ℝ) : ℝ :=
  ⨅ m : ℤ, |u - (m : ℝ)|

lemma distInt_nonneg (u : ℝ) : 0 ≤ distInt u :=
  Real.iInf_nonneg fun _ ↦ abs_nonneg _

lemma distInt_le_abs_add (u : ℝ) (m : ℤ) : distInt u ≤ |(m : ℝ) + u| := by
  have h : |(m : ℝ) + u| = |u - ((-m : ℤ) : ℝ)| := by
    congr 1; push_cast; ring
  rw [h]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩ (-m)

lemma exists_distInt_eq (u : ℝ) : ∃ m : ℤ, |(m : ℝ) + u| = distInt u := by
  let m₀ : ℤ := ⌊-u + 1 / 2⌋
  refine ⟨m₀, le_antisymm ?_ (distInt_le_abs_add u m₀)⟩
  refine le_ciInf fun k ↦ ?_
  have h1 : (-u + 1 / 2) - 1 < (m₀ : ℝ) := Int.sub_one_lt_floor _
  have h2 : (m₀ : ℝ) ≤ -u + 1 / 2 := Int.floor_le _
  have hm0 : |(m₀ : ℝ) + u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hk : k = -m₀
  · subst hk
    refine le_of_eq ?_
    congr 1; push_cast; ring
  · have hne : (k : ℝ) + m₀ ≠ 0 := by
      intro h0
      apply hk
      have : (k + m₀ : ℤ) = 0 := Int.cast_eq_zero.mp (by push_cast; exact h0)
      omega
    have hge1 : (1 : ℝ) ≤ |(k : ℝ) + m₀| := by
      have hpos : 0 < |k + m₀| := abs_pos.mpr (by omega)
      have : (1 : ℤ) ≤ |k + m₀| := hpos
      exact_mod_cast this
    have htri : |(k : ℝ) + m₀| ≤ |(m₀ : ℝ) + u| + |u - (k : ℝ)| := by
      have : (k : ℝ) + m₀ = ((m₀ : ℝ) + u) - (u - (k : ℝ)) := by ring
      rw [this]
      exact abs_sub _ _
    linarith

lemma distInt_le_half (u : ℝ) : distInt u ≤ 1 / 2 := by
  have h1 : (-u + 1 / 2) - 1 < (⌊-u + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor _
  have h2 : (⌊-u + 1 / 2⌋ : ℝ) ≤ -u + 1 / 2 := Int.floor_le _
  have h0 : |(⌊-u + 1 / 2⌋ : ℝ) + u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (distInt_le_abs_add u ⌊-u + 1 / 2⌋).trans h0

lemma distInt_half : distInt (1 / 2) = 1 / 2 := by
  refine le_antisymm (distInt_le_half _) (le_ciInf fun m ↦ ?_)
  have hne : 2 * m - 1 ≠ 0 := by omega
  have h1 : (1 : ℝ) ≤ |(2 * m - 1 : ℤ)| := by
    have : (1 : ℤ) ≤ |2 * m - 1| := abs_pos.mpr hne
    exact_mod_cast this
  have h2 : |(1 / 2 : ℝ) - (m : ℝ)| = |(2 * m - 1 : ℤ)| / 2 := by
    rw [abs_sub_comm]
    have hdiv : ((2 * m - 1 : ℤ) : ℝ) / 2 = (m : ℝ) - 1 / 2 := by push_cast; ring
    rw [← hdiv, abs_div, abs_two, Int.cast_abs]
  linarith

lemma distInt_eq_half_iff (u : ℝ) : distInt u = 1 / 2 ↔ ∃ m : ℤ, u - 1 / 2 = m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_distInt_eq u
    rw [h] at hm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hm with hpos | hneg
    · exact ⟨-m, by push_cast; linarith⟩
    · exact ⟨-m - 1, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    have hu : u = 1 / 2 + (m : ℝ) := by linarith
    rw [hu]
    refine le_antisymm (distInt_le_half _) (le_ciInf fun k ↦ ?_)
    have hdiff : (1 / 2 + (m : ℝ)) - (k : ℝ) = (1 / 2 : ℝ) - ((k - m : ℤ) : ℝ) := by
      push_cast; ring
    rw [hdiff]
    exact distInt_half.symm.trans_le
      (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _⟩ (k - m))

/-- Purely imaginary modulus $\tau = i t \in \mathbb{H}$ for $t > 0$. -/
noncomputable def imaginaryModulus {t : ℝ} (ht : 0 < t) : ℍ :=
  ⟨Complex.I * t, by simp [ht]⟩

lemma imaginaryModulus_def {t : ℝ} (ht : 0 < t) :
    imaginaryModulus ht = ⟨Complex.I * t, by simp [ht]⟩ := by unfold imaginaryModulus; rfl

@[simp] lemma imaginaryModulus_re {t : ℝ} (ht : 0 < t) :
    (imaginaryModulus ht).re = 0 := by simp [imaginaryModulus]

@[simp] lemma imaginaryModulus_im {t : ℝ} (ht : 0 < t) :
    (imaginaryModulus ht).im = t := by simp [imaginaryModulus]

/-- **Proposition 2.1 (`prop:rectangular`, separation formula)**: For every rectangular torus
$\tau = i t$ ($t > 0$),
$\delta_{it}(u,v) = \mathrm{dist}(u,\mathbb{Z})^2 + \mathrm{dist}(v,\mathbb{Z})^2 / t^2$. -/
theorem minDualQuad_imaginary_axis {t : ℝ} (ht : 0 < t) (a : Fin 2 → ℝ) :
    minDualQuad (imaginaryModulus ht) a = distInt (a 0) ^ 2 + distInt (a 1) ^ 2 / t ^ 2 := by
  have heval (k : Fin 2 → ℤ) :
      dualQuadForm (imaginaryModulus ht) (fun i ↦ (k i : ℝ) + a i) =
        ((k 0 : ℝ) + a 0) ^ 2 + ((k 1 : ℝ) + a 1) ^ 2 / t ^ 2 := by
    rw [dualQuadForm_eq_eval, dualQuadEval]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, imaginaryModulus_re,
      imaginaryModulus_im, mul_zero, zero_sub, neg_sq]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring
  obtain ⟨m₀, hm₀⟩ := exists_distInt_eq (a 0)
  obtain ⟨m₁, hm₁⟩ := exists_distInt_eq (a 1)
  refine le_antisymm ?_ ?_
  · calc minDualQuad (imaginaryModulus ht) a
      _ ≤ dualQuadForm (imaginaryModulus ht) (fun i ↦ (![m₀, m₁] i : ℝ) + a i) :=
        minDualQuad_le _ _ _
      _ = ((m₀ : ℝ) + a 0) ^ 2 + ((m₁ : ℝ) + a 1) ^ 2 / t ^ 2 := heval _
      _ = distInt (a 0) ^ 2 + distInt (a 1) ^ 2 / t ^ 2 := by
        rw [← sq_abs ((m₀ : ℝ) + a 0), ← sq_abs ((m₁ : ℝ) + a 1), hm₀, hm₁]
  · refine le_ciInf fun k ↦ ?_
    rw [heval]
    have h0 : distInt (a 0) ^ 2 ≤ ((k 0 : ℝ) + a 0) ^ 2 := by
      have := distInt_le_abs_add (a 0) (k 0)
      nlinarith [distInt_nonneg (a 0), abs_nonneg ((k 0 : ℝ) + a 0), sq_abs ((k 0 : ℝ) + a 0)]
    have h1 : distInt (a 1) ^ 2 ≤ ((k 1 : ℝ) + a 1) ^ 2 := by
      have := distInt_le_abs_add (a 1) (k 1)
      nlinarith [distInt_nonneg (a 1), abs_nonneg ((k 1 : ℝ) + a 1), sq_abs ((k 1 : ℝ) + a 1)]
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    exact add_le_add h0 (div_le_div_of_nonneg_right h1 ht2.le)

/-- **Proposition 2.1 (`prop:rectangular`, unique maximizer)**: For every rectangular torus
$\tau = i t$ ($t > 0$), the unique maximizer of $\delta_{it}$ modulo $\mathbb{Z}^2$ is the
antiperiodic point $a = (1/2, 1/2)$. -/
theorem isDeepHole_imaginary_axis_iff {t : ℝ} (ht : 0 < t) (a : Fin 2 → ℝ) :
    IsDeepHole (imaginaryModulus ht) a ↔
      toHolonomyTorus a = toHolonomyTorus (fun _ ↦ 1 / 2) := by
  have hhalf : minDualQuad (imaginaryModulus ht) (fun _ ↦ 1 / 2) =
      (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 / t ^ 2 := by
    rw [minDualQuad_imaginary_axis, distInt_half]
  have hle (b : Fin 2 → ℝ) :
      minDualQuad (imaginaryModulus ht) b ≤ (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 / t ^ 2 := by
    rw [minDualQuad_imaginary_axis]
    have h0 : distInt (b 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have := distInt_le_half (b 0)
      nlinarith [distInt_nonneg (b 0)]
    have h1 : distInt (b 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have := distInt_le_half (b 1)
      nlinarith [distInt_nonneg (b 1)]
    exact add_le_add h0 (div_le_div_of_nonneg_right h1 (sq_pos_of_pos ht).le)
  constructor
  · intro hdeep
    have hge : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 / t ^ 2 ≤ minDualQuad (imaginaryModulus ht) a :=
      hhalf ▸ hdeep (fun _ ↦ 1 / 2)
    have heq := le_antisymm (hle a) hge
    rw [minDualQuad_imaginary_axis] at heq
    have h0le : distInt (a 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have := distInt_le_half (a 0)
      nlinarith [distInt_nonneg (a 0)]
    have h1le : distInt (a 1) ^ 2 / t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 / t ^ 2 := by
      have := distInt_le_half (a 1)
      have hsq : distInt (a 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [distInt_nonneg (a 1)]
      exact div_le_div_of_nonneg_right hsq (sq_pos_of_pos ht).le
    have h0eq : distInt (a 0) = 1 / 2 := by
      have hsq : distInt (a 0) ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
      nlinarith [distInt_nonneg (a 0)]
    have h1eq : distInt (a 1) = 1 / 2 := by
      have hdiv : distInt (a 1) ^ 2 / t ^ 2 = (1 / 2 : ℝ) ^ 2 / t ^ 2 := by linarith
      have hsq : distInt (a 1) ^ 2 = (1 / 2 : ℝ) ^ 2 :=
        (div_left_inj₀ (sq_pos_of_pos ht).ne').mp hdiv
      nlinarith [distInt_nonneg (a 1)]
    rw [toHolonomyTorus_eq_iff]
    intro i; fin_cases i
    · exact (distInt_eq_half_iff (a 0)).mp h0eq
    · exact (distInt_eq_half_iff (a 1)).mp h1eq
  · intro htor b
    obtain ⟨m, hm⟩ : ∃ m : Fin 2 → ℤ, ∀ i, a i = (1 / 2 : ℝ) + (m i : ℝ) := by
      rw [toHolonomyTorus_eq_iff] at htor
      exact ⟨fun i ↦ (htor i).choose, fun i ↦ by linarith [(htor i).choose_spec]⟩
    have ha : a = fun i ↦ (1 / 2 : ℝ) + (m i : ℝ) := funext hm
    rw [ha, minDualQuad_add_int, hhalf]
    exact hle b

/-! ### 3. CM / Imaginary-Quadratic Tori (`prop:rational` and `rem:not-detectable`) -/

/-- A complex modulus $\tau \in \mathbb{H}$ is *imaginary quadratic* if it is a root of a nonzero
integer quadratic polynomial $A \tau^2 + B \tau + C = 0$ ($A, B, C \in \mathbb{Z}$, $A \ne 0$). -/
@[expose] def IsImaginaryQuadratic (τ : ℍ) : Prop :=
  ∃ A B C : ℤ, A ≠ 0 ∧
    (A : ℂ) * (τ : ℂ) ^ 2 + (B : ℂ) * (τ : ℂ) + (C : ℂ) = 0

/-- **Proposition 2.2 (`prop:rational`, Part 1)**: If $\tau \in \mathbb{H}$ is imaginary quadratic,
then $\mathrm{Re}\,\tau \in \mathbb{Q}$, $|\tau|^2 \in \mathbb{Q}$, and both $G_\tau$ and
$G_\tau^{-1}$ have rational entries. -/
theorem gramMatrix_rat_of_isImaginaryQuadratic {τ : ℍ} (hτ : IsImaginaryQuadratic τ) :
    (∃ qx : ℚ, (qx : ℝ) = (τ : ℂ).re) ∧
    (∃ qn : ℚ, (qn : ℝ) = Complex.normSq (τ : ℂ)) ∧
    (∀ i j : Fin 2, ∃ q : ℚ, (q : ℝ) = gramMatrix τ i j) ∧
    (∀ i j : Fin 2, ∃ q : ℚ, (q : ℝ) = invGramMatrix τ i j) := by
  obtain ⟨A, B, C, hA, hquad⟩ := hτ
  have hA_real : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hy_ne : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
  have him : (A : ℝ) * (2 * (τ : ℂ).re * (τ : ℂ).im) + (B : ℝ) * (τ : ℂ).im = 0 := by
    have h0 := congrArg Complex.im hquad
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, zero_im, sq] at h0
    linarith
  have hre : (-B / (2 * A) : ℚ) = (τ : ℂ).re := by
    push_cast
    have h1 : (τ : ℂ).im * ((A : ℝ) * (2 * (τ : ℂ).re) + (B : ℝ)) = 0 := by linarith
    have h2 : (A : ℝ) * (2 * (τ : ℂ).re) + (B : ℝ) = 0 :=
      (mul_eq_zero.mp h1).resolve_left hy_ne
    field_simp
    linarith
  have hre_eq : (τ : ℂ).re = -(B : ℝ) / (2 * (A : ℝ)) := by
    rw [← hre]; push_cast; ring
  have hre_part : (A : ℝ) * ((τ : ℂ).re ^ 2 - (τ : ℂ).im ^ 2) +
      (B : ℝ) * (τ : ℂ).re + (C : ℝ) = 0 := by
    have h0 := congrArg Complex.re hquad
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, zero_re, sq] at h0
    linarith
  have hnorm : (C / A : ℚ) = Complex.normSq (τ : ℂ) := by
    push_cast
    rw [Complex.normSq_apply]
    have hsub : (A : ℝ) * ((τ : ℂ).re ^ 2 + (τ : ℂ).im ^ 2) = (C : ℝ) := by
      rw [hre_eq] at hre_part ⊢
      field_simp at hre_part ⊢
      linarith
    field_simp
    linarith
  have hy2 : ((C / A - (-B / (2 * A)) ^ 2 : ℚ) : ℝ) = (τ : ℂ).im ^ 2 := by
    rw [Rat.cast_sub, Rat.cast_pow, hre, hnorm, Complex.normSq_apply]
    ring
  refine ⟨⟨-B / (2 * A), hre⟩, ⟨C / A, hnorm⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp [gramMatrix]⟩
    · exact ⟨-B / (2 * A), by simpa [gramMatrix] using hre⟩
    · exact ⟨-B / (2 * A), by simpa [gramMatrix] using hre⟩
    · exact ⟨C / A, by simpa [gramMatrix] using hnorm⟩
  · let qy2 : ℚ := C / A - (-B / (2 * A)) ^ 2
    have hqy2_real : (qy2 : ℝ) = (τ : ℂ).im ^ 2 := hy2
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨(C / A) / qy2, ?_⟩
      rw [Rat.cast_div, hnorm, hqy2_real]; simp [invGramMatrix]
    · refine ⟨-(-B / (2 * A)) / qy2, ?_⟩
      rw [Rat.cast_div, Rat.cast_neg, hre, hqy2_real]; simp [invGramMatrix]
    · refine ⟨-(-B / (2 * A)) / qy2, ?_⟩
      rw [Rat.cast_div, Rat.cast_neg, hre, hqy2_real]; simp [invGramMatrix]
    · refine ⟨1 / qy2, ?_⟩
      rw [Rat.cast_div, Rat.cast_one, hqy2_real]; simp [invGramMatrix]

/-- Expansion of $Q_\tau(x + y)$ via the symmetric bilinear form associated with $G_\tau^{-1}$. -/
private lemma dualQuadForm_add (τ : ℍ) (x y : Fin 2 → ℝ) :
    dualQuadForm τ (x + y) =
      dualQuadForm τ x + 2 * (x ⬝ᵥ (invGramMatrix τ *ᵥ y)) + dualQuadForm τ y := by
  rw [dualQuadForm_apply, dualQuadForm_apply, dualQuadForm_apply]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply, star_trivial,
    (invGramMatrix_isSymm τ).apply 0 1]
  ring

private lemma dualQuadForm_smul (τ : ℍ) (r : ℝ) (v : Fin 2 → ℝ) :
    dualQuadForm τ (r • v) = r ^ 2 * dualQuadForm τ v := by
  rw [dualQuadForm_eq_eval, dualQuadForm_eq_eval, dualQuadEval, dualQuadEval]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma dualQuadForm_add_smul (τ : ℍ) (x v : Fin 2 → ℝ) (r : ℝ) :
    dualQuadForm τ (x + r • v) =
      dualQuadForm τ x + 2 * (r * (x ⬝ᵥ (invGramMatrix τ *ᵥ v))) + r ^ 2 * dualQuadForm τ v := by
  rw [dualQuadForm_add, dualQuadForm_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- At any deep hole $a$ of $Q_\tau$, the nearest lattice vectors cannot all lie on a single
affine line (Voronoi-vertex condition: at least three non-collinear nearest lattice vectors). -/
private lemma exists_three_noncollinear_nearest {τ : ℍ} {a : Fin 2 → ℝ} (ha : IsDeepHole τ a) :
    ∃ k₀ k₁ k₂ : Fin 2 → ℤ,
      dualQuadForm τ (fun i ↦ (k₀ i : ℝ) + a i) = minDualQuad τ a ∧
      dualQuadForm τ (fun i ↦ (k₁ i : ℝ) + a i) = minDualQuad τ a ∧
      dualQuadForm τ (fun i ↦ (k₂ i : ℝ) + a i) = minDualQuad τ a ∧
      ((k₁ 0 - k₀ 0 : ℝ) * (k₂ 1 - k₀ 1 : ℝ) -
        (k₁ 1 - k₀ 1 : ℝ) * (k₂ 0 - k₀ 0 : ℝ)) ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_minDualQuad_eq τ a
  by_contra hcol
  push Not at hcol
  obtain ⟨v, hv_ne, hv_orth, hv_pos⟩ :
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        (∀ k : Fin 2 → ℤ, dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) = minDualQuad τ a →
          ((fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ (invGramMatrix τ *ᵥ v)) = 0) ∧
        0 ≤ ((fun i ↦ (k₀ i : ℝ) + a i) ⬝ᵥ (invGramMatrix τ *ᵥ v)) := by
    by_cases hex1 : ∃ k₁ : Fin 2 → ℤ,
        dualQuadForm τ (fun i ↦ (k₁ i : ℝ) + a i) = minDualQuad τ a ∧ k₁ ≠ k₀
    · obtain ⟨k₁, hk₁, hk₁_ne⟩ := hex1
      let d : Fin 2 → ℝ := fun i ↦ (k₁ i : ℝ) - (k₀ i : ℝ)
      have hd_ne : d ≠ 0 := by
        intro hd0
        apply hk₁_ne
        ext i
        have := congrFun hd0 i
        simp only [d, Pi.zero_apply, sub_eq_zero, Int.cast_inj] at this
        exact this
      let w : Fin 2 → ℝ := invGramMatrix τ *ᵥ d
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hpos := dualQuadForm_pos τ hd_ne
        rw [dualQuadForm_apply, star_trivial] at hpos
        change d ⬝ᵥ w > 0 at hpos
        rw [hw0, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      let v₀ : Fin 2 → ℝ := ![-w 1, w 0]
      have hv₀_ne : v₀ ≠ 0 := by
        intro hv0
        apply hw_ne
        ext i; fin_cases i
        · have := congrFun hv0 1; simpa [v₀] using this
        · have := congrFun hv0 0; simpa [v₀] using this
      have hv₀_orth' (k : Fin 2 → ℤ)
          (hk : dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) = minDualQuad τ a) :
          ((fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ (invGramMatrix τ *ᵥ v₀)) = 0 := by
        have hdet := hcol k₀ k₁ k hk₀ hk₁ hk
        have hsym := (invGramMatrix_isSymm τ).apply 0 1
        simp only [dotProduct, Fin.sum_univ_two, mulVec, w, v₀, d, Matrix.cons_val_zero,
          Matrix.cons_val_one, hsym]
        linear_combination
          hdet * (invGramMatrix τ 0 0 * invGramMatrix τ 1 1 - invGramMatrix τ 0 1 ^ 2)
      let p0 : Fin 2 → ℝ := fun i ↦ (k₀ i : ℝ) + a i
      by_cases hp : 0 ≤ p0 ⬝ᵥ (invGramMatrix τ *ᵥ v₀)
      · exact ⟨v₀, hv₀_ne, hv₀_orth', hp⟩
      · refine ⟨-v₀, neg_ne_zero.mpr hv₀_ne, fun k hk ↦ ?_, ?_⟩
        · rw [Matrix.mulVec_neg, dotProduct_neg, hv₀_orth' k hk, neg_zero]
        · rw [Matrix.mulVec_neg, dotProduct_neg]
          linarith
    · push Not at hex1
      let v₀ : Fin 2 → ℝ := ![1, 0]
      have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simpa [v₀] using congrFun h 0
      let p0 : Fin 2 → ℝ := fun i ↦ (k₀ i : ℝ) + a i
      by_cases hp : 0 ≤ p0 ⬝ᵥ (invGramMatrix τ *ᵥ v₀)
      · refine ⟨v₀, hv₀_ne, fun k hk ↦ ?_, hp⟩
        rw [hex1 k hk]; simp
      · refine ⟨-v₀, neg_ne_zero.mpr hv₀_ne, fun k hk ↦ ?_, ?_⟩
        · rw [hex1 k hk]; simp
        · rw [Matrix.mulVec_neg, dotProduct_neg]; linarith
  -- Choose cutoff `B = 2 * minDualQuad τ a + 2` so `(1/2) * B - 1/2 = minDualQuad τ a + 1/2`.
  let B := 2 * minDualQuad τ a + 2
  let F := {k : Fin 2 → ℤ | dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≤ B ∧
    dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≠ minDualQuad τ a}
  have hF_fin : F.Finite :=
    (finite_int_dualQuadForm_le τ a B).subset fun _ hk ↦ hk.1
  obtain ⟨η, hη_pos, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ k : Fin 2 → ℤ,
      dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≠ minDualQuad τ a →
      minDualQuad τ a + η ≤ dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) := by
    by_cases hFe : F.Nonempty
    · obtain ⟨k_min, hk_minF, hk_min⟩ := hF_fin.exists_minimalFor
        (fun k : Fin 2 → ℤ ↦ dualQuadForm τ (fun i ↦ (k i : ℝ) + a i)) F hFe
      have hgt : minDualQuad τ a < dualQuadForm τ (fun i ↦ (k_min i : ℝ) + a i) :=
        lt_of_le_of_ne (minDualQuad_le τ a k_min) (Ne.symm hk_minF.2)
      refine ⟨dualQuadForm τ (fun i ↦ (k_min i : ℝ) + a i) - minDualQuad τ a, by linarith,
        fun k hk ↦ ?_⟩
      by_cases hkB : dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≤ B
      · have hnotlt : ¬ (dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) <
            dualQuadForm τ (fun i ↦ (k_min i : ℝ) + a i)) := fun hlt ↦
          not_lt_of_ge (hk_min ⟨hkB, hk⟩ hlt.le) hlt
        linarith
      · push Not at hkB
        have hmin_nonneg : 0 ≤ minDualQuad τ a := minDualQuad_nonneg τ a
        have hk_min_le := hk_minF.1
        dsimp [B] at hkB hk_min_le
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hFe
      refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hmin_nonneg : 0 ≤ minDualQuad τ a := minDualQuad_nonneg τ a
      have hkF : k ∈ F := ⟨by dsimp [B]; linarith, hk⟩
      rw [hFe] at hkF
      exact hkF
  let G := {k : Fin 2 → ℤ | dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) ≤ B}
  have hG_fin : G.Finite := finite_int_dualQuadForm_le τ a B
  let Lmax := ∑ k ∈ hG_fin.toFinset,
    |2 * ((fun i ↦ (k i : ℝ) + a i) ⬝ᵥ (invGramMatrix τ *ᵥ v))|
  have hLmax_nonneg : 0 ≤ Lmax := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hqv_pos : 0 < dualQuadForm τ v := dualQuadForm_pos τ hv_ne
  have hhalf_ineq (x : Fin 2 → ℝ) (ε : ℝ) :
      (1 / 2 : ℝ) * dualQuadForm τ x - ε ^ 2 * dualQuadForm τ v ≤
        dualQuadForm τ (x + ε • v) := by
    have h1 := dualQuadForm_nonneg τ (x + (2 * ε) • v)
    rw [dualQuadForm_add_smul] at h1
    have h2 := dualQuadForm_add_smul τ x v ε
    linarith
  let ε : ℝ := min 1 (min (Real.sqrt (1 / (2 * dualQuadForm τ v)))
    (η / (2 * (Lmax + 1))))
  have hε_pos : 0 < ε := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact Real.sqrt_pos.mpr (by positivity)
    · positivity
  have hε_sq : ε ^ 2 * dualQuadForm τ v ≤ 1 / 2 := by
    have hle : ε ≤ Real.sqrt (1 / (2 * dualQuadForm τ v)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hsq : ε ^ 2 ≤ (Real.sqrt (1 / (2 * dualQuadForm τ v))) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 / (2 * dualQuadForm τ v))]
    calc ε ^ 2 * dualQuadForm τ v
      _ ≤ (Real.sqrt (1 / (2 * dualQuadForm τ v))) ^ 2 * dualQuadForm τ v :=
        mul_le_mul_of_nonneg_right hsq hqv_pos.le
      _ = (1 / (2 * dualQuadForm τ v)) * dualQuadForm τ v := by
        rw [Real.sq_sqrt (by positivity)]
      _ = 1 / 2 := by field_simp
  have hε_eta : ε * Lmax ≤ η / 2 := by
    have hle : ε ≤ η / (2 * (Lmax + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * Lmax
      _ ≤ (η / (2 * (Lmax + 1))) * Lmax := mul_le_mul_of_nonneg_right hle hLmax_nonneg
      _ ≤ η / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hstrict : minDualQuad τ a + min (ε ^ 2 * dualQuadForm τ v) (η / 2) ≤
      minDualQuad τ (a + ε • v) := by
    refine le_ciInf fun k ↦ ?_
    let x : Fin 2 → ℝ := fun i ↦ (k i : ℝ) + a i
    have hx_eq : (fun i ↦ (k i : ℝ) + (a + ε • v) i) = x + ε • v := by
      ext i; simp [x, add_assoc]
    rw [hx_eq]
    by_cases hnear : dualQuadForm τ x = minDualQuad τ a
    · rw [dualQuadForm_add_smul, hnear]
      have horth := hv_orth k hnear
      have hsplit : x ⬝ᵥ (invGramMatrix τ *ᵥ v) =
          ((fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ (invGramMatrix τ *ᵥ v)) +
          ((fun i ↦ (k₀ i : ℝ) + a i) ⬝ᵥ (invGramMatrix τ *ᵥ v)) := by
        simp only [dotProduct, Fin.sum_univ_two, x]; ring
      rw [hsplit, horth, zero_add]
      have hlin_nonneg : 0 ≤ 2 * (ε * ((fun i ↦ (k₀ i : ℝ) + a i) ⬝ᵥ (invGramMatrix τ *ᵥ v))) :=
        mul_nonneg (by norm_num) (mul_nonneg hε_pos.le hv_pos)
      linarith [min_le_left (ε ^ 2 * dualQuadForm τ v) (η / 2)]
    · by_cases hkB : dualQuadForm τ x ≤ B
      · rw [dualQuadForm_add_smul]
        have hk_mem : k ∈ hG_fin.toFinset := hG_fin.mem_toFinset.mpr hkB
        have hlin_le : |2 * (x ⬝ᵥ (invGramMatrix τ *ᵥ v))| ≤ Lmax :=
          Finset.single_le_sum
            (f := fun m : Fin 2 → ℤ ↦ |2 * ((fun i ↦ (m i : ℝ) + a i) ⬝ᵥ (invGramMatrix τ *ᵥ v))|)
            (fun _ _ ↦ abs_nonneg _) hk_mem
        have hlin_bound : -(ε * Lmax) ≤ 2 * (ε * (x ⬝ᵥ (invGramMatrix τ *ᵥ v))) := by
          have habs := abs_le.mp hlin_le
          nlinarith
        have hfar := hη k hnear
        have hqv_nonneg : 0 ≤ ε ^ 2 * dualQuadForm τ v := mul_nonneg (sq_nonneg _) hqv_pos.le
        linarith [min_le_right (ε ^ 2 * dualQuadForm τ v) (η / 2)]
      · push Not at hkB
        have h1 := hhalf_ineq x ε
        dsimp [B] at hkB
        have hmin_le : min (ε ^ 2 * dualQuadForm τ v) (η / 2) ≤ ε ^ 2 * dualQuadForm τ v :=
          min_le_left _ _
        linarith
  have hgain : 0 < min (ε ^ 2 * dualQuadForm τ v) (η / 2) :=
    lt_min (mul_pos (sq_pos_of_pos hε_pos) hqv_pos) (by linarith)
  have hcontra := ha (a + ε • v)
  linarith

/-- **Proposition 2.2 (`prop:rational`, Part 2)**: If $\tau \in \mathbb{H}$ is imaginary
quadratic, then every deep hole $a \in \mathbb{R}^2$ of $Q_\tau$ has rational coordinates
$a \in \mathbb{Q}^2$. -/
theorem isDeepHole_rat_of_isImaginaryQuadratic {τ : ℍ} (hτ : IsImaginaryQuadratic τ)
    {a : Fin 2 → ℝ} (ha : IsDeepHole τ a) : ∀ i : Fin 2, ∃ q : ℚ, (q : ℝ) = a i := by
  obtain ⟨_, _, _, hinv_rat⟩ := gramMatrix_rat_of_isImaginaryQuadratic hτ
  let Q : Matrix (Fin 2) (Fin 2) ℚ := fun i j ↦ (hinv_rat i j).choose
  have hQ_cast : Q.map (Rat.cast : ℚ → ℝ) = invGramMatrix τ := by
    ext i j; exact (hinv_rat i j).choose_spec
  obtain ⟨k₀, k₁, k₂, hk₀, hk₁, hk₂, hdet⟩ := exists_three_noncollinear_nearest ha
  have hequidist (k : Fin 2 → ℤ)
      (hk : dualQuadForm τ (fun i ↦ (k i : ℝ) + a i) = minDualQuad τ a) :
      2 * ((fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ
        (invGramMatrix τ *ᵥ (fun i ↦ (k₀ i : ℝ) + a i))) =
      -dualQuadForm τ (fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) := by
    have hdecomp : (fun i ↦ (k i : ℝ) + a i) =
        (fun i ↦ (k₀ i : ℝ) + a i) + (fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) := by
      ext i; simp only [Pi.add_apply]; ring
    have hexp := dualQuadForm_add τ (fun i ↦ (k₀ i : ℝ) + a i) (fun i ↦ (k i : ℝ) - (k₀ i : ℝ))
    rw [← hdecomp, hk, hk₀] at hexp
    have hsym : ((fun i ↦ (k₀ i : ℝ) + a i) ⬝ᵥ
        (invGramMatrix τ *ᵥ (fun i ↦ (k i : ℝ) - (k₀ i : ℝ)))) =
      ((fun i ↦ (k i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ
        (invGramMatrix τ *ᵥ (fun i ↦ (k₀ i : ℝ) + a i))) := by
      simp only [dotProduct, Fin.sum_univ_two, mulVec, (invGramMatrix_isSymm τ).apply 0 1]
      ring
    linarith
  let d₁ : Fin 2 → ℚ := fun i ↦ (k₁ i - k₀ i : ℚ)
  let d₂ : Fin 2 → ℚ := fun i ↦ (k₂ i - k₀ i : ℚ)
  let r₁ : ℚ := -(d₁ ⬝ᵥ (Q *ᵥ d₁)) / 2
  let r₂ : ℚ := -(d₂ ⬝ᵥ (Q *ᵥ d₂)) / 2
  let M : Matrix (Fin 2) (Fin 2) ℚ :=
    ![![(d₁ ⬝ᵥ (Q *ᵥ ![1, 0])), (d₁ ⬝ᵥ (Q *ᵥ ![0, 1]))],
      ![(d₂ ⬝ᵥ (Q *ᵥ ![1, 0])), (d₂ ⬝ᵥ (Q *ᵥ ![0, 1]))]]
  have hM_det : M.det ≠ 0 := by
    intro hM0
    have hM0_real : (M.det : ℝ) = 0 := by exact_mod_cast hM0
    have hdet_inv : (invGramMatrix τ).det ≠ 0 := by
      have h1 : (gramMatrix τ * invGramMatrix τ).det = (1 : Matrix (Fin 2) (Fin 2) ℝ).det :=
        congrArg Matrix.det (gramMatrix_mul_invGramMatrix τ)
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact right_ne_zero_of_mul_eq_one h1
    have hM_factor : (M.det : ℝ) =
        ((k₁ 0 - k₀ 0 : ℝ) * (k₂ 1 - k₀ 1 : ℝ) -
          (k₁ 1 - k₀ 1 : ℝ) * (k₂ 0 - k₀ 0 : ℝ)) * (invGramMatrix τ).det := by
      have hQ00 : (Q 0 0 : ℝ) = invGramMatrix τ 0 0 := congrFun (congrFun hQ_cast 0) 0
      have hQ01 : (Q 0 1 : ℝ) = invGramMatrix τ 0 1 := congrFun (congrFun hQ_cast 0) 1
      have hQ10 : (Q 1 0 : ℝ) = invGramMatrix τ 1 0 := congrFun (congrFun hQ_cast 1) 0
      have hQ11 : (Q 1 1 : ℝ) = invGramMatrix τ 1 1 := congrFun (congrFun hQ_cast 1) 1
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [M, dotProduct, Fin.sum_univ_two, mulVec, d₁, d₂, Matrix.cons_val_zero,
        Matrix.cons_val_one, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_intCast,
        Rat.cast_one, Rat.cast_zero, hQ00, hQ01, hQ10, hQ11]
      ring
    rw [hM_factor, mul_eq_zero] at hM0_real
    rcases hM0_real with h1 | h2
    · exact hdet h1
    · exact hdet_inv h2
  let rhs : Fin 2 → ℚ := ![r₁, r₂]
  let sol : Fin 2 → ℚ := (M.det)⁻¹ • (M.adjugate *ᵥ rhs)
  have hsol_real : (fun i ↦ (sol i : ℝ)) = (fun i ↦ (k₀ i : ℝ) + a i) := by
    have hM_sol : M *ᵥ sol = rhs := by
      dsimp [sol]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      ext i
      exact inv_mul_cancel_left₀ hM_det (rhs i)
    have hQ00 : (Q 0 0 : ℝ) = invGramMatrix τ 0 0 := congrFun (congrFun hQ_cast 0) 0
    have hQ01 : (Q 0 1 : ℝ) = invGramMatrix τ 0 1 := congrFun (congrFun hQ_cast 0) 1
    have hQ10 : (Q 1 0 : ℝ) = invGramMatrix τ 1 0 := congrFun (congrFun hQ_cast 1) 0
    have hQ11 : (Q 1 1 : ℝ) = invGramMatrix τ 1 1 := congrFun (congrFun hQ_cast 1) 1
    have hrow0 : (M 0 0 : ℝ) * (sol 0 : ℝ) + (M 0 1 : ℝ) * (sol 1 : ℝ) = (r₁ : ℝ) := by
      have := congrArg (Rat.cast : ℚ → ℝ) (congrFun hM_sol 0)
      simpa [mulVec, Fin.sum_univ_two, rhs] using this
    have hrow1 : (M 1 0 : ℝ) * (sol 0 : ℝ) + (M 1 1 : ℝ) * (sol 1 : ℝ) = (r₂ : ℝ) := by
      have := congrArg (Rat.cast : ℚ → ℝ) (congrFun hM_sol 1)
      simpa [mulVec, Fin.sum_univ_two, rhs] using this
    have heq1 := hequidist k₁ hk₁
    have heq2 := hequidist k₂ hk₂
    rw [dualQuadForm_apply, star_trivial] at heq1 heq2
    have hr1_cast : (r₁ : ℝ) =
        -((fun i ↦ (k₁ i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ
          (invGramMatrix τ *ᵥ (fun i ↦ (k₁ i : ℝ) - (k₀ i : ℝ)))) / 2 := by
      simp only [r₁, d₁, dotProduct, Fin.sum_univ_two, mulVec, Rat.cast_div, Rat.cast_neg,
        Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_ofNat,
        hQ00, hQ01, hQ10, hQ11]
    have hr2_cast : (r₂ : ℝ) =
        -((fun i ↦ (k₂ i : ℝ) - (k₀ i : ℝ)) ⬝ᵥ
          (invGramMatrix τ *ᵥ (fun i ↦ (k₂ i : ℝ) - (k₀ i : ℝ)))) / 2 := by
      simp only [r₂, d₂, dotProduct, Fin.sum_univ_two, mulVec, Rat.cast_div, Rat.cast_neg,
        Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_ofNat,
        hQ00, hQ01, hQ10, hQ11]
    -- Both `sol` and `k₀ + a` satisfy the same invertible linear system `(d_j^T G_τ⁻¹) x = r_j`.
    let e0 := (sol 0 : ℝ) - ((k₀ 0 : ℝ) + a 0)
    let e1 := (sol 1 : ℝ) - ((k₀ 1 : ℝ) + a 1)
    have hsys0 : (M 0 0 : ℝ) * e0 + (M 0 1 : ℝ) * e1 = 0 := by
      have hM0_real : (M 0 0 : ℝ) * ((k₀ 0 : ℝ) + a 0) + (M 0 1 : ℝ) * ((k₀ 1 : ℝ) + a 1) =
          (r₁ : ℝ) := by
        rw [hr1_cast]
        simp only [M, d₁, dotProduct, Fin.sum_univ_two, mulVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast,
          Rat.cast_one, Rat.cast_zero, hQ00, hQ01, hQ10, hQ11] at heq1 ⊢
        linarith
      dsimp [e0, e1]; linarith
    have hsys1 : (M 1 0 : ℝ) * e0 + (M 1 1 : ℝ) * e1 = 0 := by
      have hM1_real : (M 1 0 : ℝ) * ((k₀ 0 : ℝ) + a 0) + (M 1 1 : ℝ) * ((k₀ 1 : ℝ) + a 1) =
          (r₂ : ℝ) := by
        rw [hr2_cast]
        simp only [M, d₂, dotProduct, Fin.sum_univ_two, mulVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast,
          Rat.cast_one, Rat.cast_zero, hQ00, hQ01, hQ10, hQ11] at heq2 ⊢
        linarith
      dsimp [e0, e1]; linarith
    have hdetM_real : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) ≠ 0 := by
      have hcast : ((M.det : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hM_det
      rw [Matrix.det_fin_two] at hcast
      simpa using hcast
    have he0 : e0 = 0 := by
      have : ((M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ)) * e0 = 0 := by
        linear_combination (M 1 1 : ℝ) * hsys0 - (M 0 1 : ℝ) * hsys1
      exact (mul_eq_zero.mp this).resolve_left hdetM_real
    have he1 : e1 = 0 := by
      have : ((M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ)) * e1 = 0 := by
        linear_combination -(M 1 0 : ℝ) * hsys0 + (M 0 0 : ℝ) * hsys1
      exact (mul_eq_zero.mp this).resolve_left hdetM_real
    have h0 : (sol 0 : ℝ) = (k₀ 0 : ℝ) + a 0 := sub_eq_zero.mp he0
    have h1 : (sol 1 : ℝ) = (k₀ 1 : ℝ) + a 1 := sub_eq_zero.mp he1
    ext i; fin_cases i
    · exact h0
    · exact h1
  intro i
  refine ⟨sol i - (k₀ i : ℚ), ?_⟩
  have hi := congrFun hsol_real i
  push_cast
  linarith

/-- **Proposition 2.2 (`prop:rational`, torsion conclusion)**: If $\tau \in \mathbb{H}$ is
imaginary quadratic, then every deep hole of $Q_\tau$ projects to a torsion point of the holonomy
torus $\mathbb{R}^2/\mathbb{Z}^2$. -/
theorem isDeepHole_torsion_of_isImaginaryQuadratic {τ : ℍ} (hτ : IsImaginaryQuadratic τ)
    {a : Fin 2 → ℝ} (ha : IsDeepHole τ a) :
    IsOfFinAddOrder (toHolonomyTorus a) :=
  (isOfFinAddOrder_toHolonomyTorus_iff a).mpr (isDeepHole_rat_of_isImaginaryQuadratic hτ ha)

/-- **Remark 2.3 (`rem:not-detectable`)**: The converse to `prop:rational` fails on the
rectangular family: whenever $t > 0$ has $t^2 \notin \mathbb{Q}$, $\tau = i t$ is not imaginary
quadratic, yet its unique deep hole modulo $\mathbb{Z}^2$ is $(1/2, 1/2)$. -/
theorem not_isImaginaryQuadratic_imaginaryModulus_of_irrational_sq {t : ℝ} (ht : 0 < t)
    (hirr : Irrational (t ^ 2)) :
    ¬ IsImaginaryQuadratic (imaginaryModulus ht) := by
  intro hcm
  obtain ⟨_, ⟨qn, hqn⟩, _, _⟩ := gramMatrix_rat_of_isImaginaryQuadratic hcm
  have ht2 : Complex.normSq ((imaginaryModulus ht : ℍ) : ℂ) = t ^ 2 := by
    simp [imaginaryModulus, Complex.normSq_apply, sq]
  rw [ht2] at hqn
  exact hirr ⟨qn, hqn⟩

theorem not_isImaginaryQuadratic_I_mul_sqrt_pi :
    ¬ IsImaginaryQuadratic (imaginaryModulus (Real.sqrt_pos.mpr Real.pi_pos)) := by
  refine not_isImaginaryQuadratic_imaginaryModulus_of_irrational_sq _ ?_
  rw [Real.sq_sqrt Real.pi_pos.le]
  exact irrational_pi

theorem isDeepHole_I_mul_sqrt_pi_half :
    IsDeepHole (imaginaryModulus (Real.sqrt_pos.mpr Real.pi_pos)) (fun _ ↦ 1 / 2) :=
  (isDeepHole_imaginary_axis_iff _ (fun _ ↦ 1 / 2)).mpr rfl

end Papers.arxiv_2608_16501
