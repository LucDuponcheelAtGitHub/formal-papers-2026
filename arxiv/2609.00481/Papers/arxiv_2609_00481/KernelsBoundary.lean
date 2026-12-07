module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stangl, Christina Frederick, "The
   frameset of the second-order B-Spline along $ab=1/q$", arXiv:2609.00481,
   https://arxiv.org/abs/2609.00481v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Papers.arxiv_2609_00481.ZakFormula

/-!
# Dirichlet/Fejér Kernels and Boundary Roots of $Z_{1/b} Q_2$

Formalization of the real-valued Dirichlet kernel $D_N$, Fejér kernel $F_N$, and difference kernel
$G_N(\gamma) = (N + 1) F_{N+1}(\gamma) - D_N(\gamma)$ connected directly to
`AddCircle.circleDirichletKernel` and `AddCircle.circleFejerKernel` on `AddCircle (1 : ℝ)`,
together with the non-simultaneous vanishing lemma (`lem:noTwoZero`), the boundary-region root
characterization (`prop:boundary`), and the half-integer boundary corollary (`cor:zerosZak12`).

## Main declarations

- Real-valued kernels (`Papers.arxiv_2609_00481`): `dirichletKernelReal`, `fejerKernelReal`,
  `diffKernelG` (with `_def` and `@[simp, grind =]` `_apply` API),
  `dirichletKernelReal_ofReal_eq_sum`, `dirichletKernelReal_eq_cos_sum`,
  `fejerKernelReal_eq_cesaro`, `diffKernelG_eq_mul_fejerKernelReal`, `sin_sq_mul_diffKernelG`,
  `diffKernelG_of_sin_ne_zero` (`eq:GNpos`), `fejerKernelReal_nonneg`, `diffKernelG_nonneg`, and
  `sum_mul_cos_eq_dirichlet_sub_fejer` (`eq:Fn1cos`).
- Zero sets and strict positivity: `dirichletKernelReal_eq_zero_iff`,
  `fejerKernelReal_eq_zero_iff`, `fejerKernelReal_succ_eq_zero_iff`, `diffKernelG_eq_zero_iff`,
  `noTwoZero_dirichlet_fejer_diffKernelG` (`lem:noTwoZero`),
  `mul_dirichlet_add_diffKernelG_pos_of_mem_Ioo`, `mul_dirichlet_add_diffKernelG_pos_of_mem_Ico`.
- Boundary root characterization (`prop:boundary`): `zakDenom_leftBoundary_ne_zero`,
  `zakDenom_rightBoundary_ne_zero`, `not_zakOmega_zpow_and_succ_eq_one`, `boundaryPolyQ`,
  `boundaryPolyQ_zakOmega_eq`, `zakAffineRoot_leftBoundary_sub_conj`,
  `zakAffineRoot_rightBoundary_eq_one_sub_conj`, `zakAffineRoot_leftBoundary_im_eq_zero_iff`,
  `exists_ofReal_eq_zakAffineRoot_leftBoundary_iff`,
  `zakAffineRoot_leftBoundary_of_zpow_floor_eq_one`,
  `zakAffineRoot_leftBoundary_of_zpow_floor_add_one_eq_one`,
  `zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_leftBoundary_iff`,
  `zakParam_cardinalBSplineTwo_eq_zero_on_leftBoundary_iff`, and the symmetric right-boundary
  theorems.
- Half-integer corollary (`cor:zerosZak12`): `zakParam_cardinalBSplineTwo_half_eq_zero_iff`.

## Source correspondence

From `arXiv:2609.00481`:
- `main.tex:272-278` (Definition, Dirichlet and Fejér kernels): `dirichletKernelReal`,
  `fejerKernelReal`, `dirichletKernelReal_ofReal_eq_sum`, `fejerKernelReal_eq_cesaro`.
- `main.tex:281-292`: `diffKernelG`, `sin_sq_mul_diffKernelG`,
  `diffKernelG_of_sin_ne_zero`, `diffKernelG_nonneg`, `sum_mul_cos_eq_dirichlet_sub_fejer`.
- `main.tex:322-335`: `dirichletKernelReal_eq_zero_iff`,
  `fejerKernelReal_succ_eq_zero_iff`, `diffKernelG_eq_zero_iff`,
  `noTwoZero_dirichlet_fejer_diffKernelG`.
- `main.tex:340-397`: `boundaryPolyQ`, `boundaryPolyQ_zakOmega_eq`,
  `zakAffineRoot_leftBoundary_im_eq_zero_iff`, `zakAffineRoot_rightBoundary_im_eq_zero_iff`,
  `zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_leftBoundary_iff`,
  `zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_rightBoundary_iff`.
- `main.tex:399-408`: `zakParam_cardinalBSplineTwo_half_eq_zero_iff`.

## Formalization Notes

None for the items formalized in this module. All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open Complex

namespace Papers.arxiv_2609_00481

/-! ### 1. Dirichlet, Fejér, and $G_N$ kernels (`eq:GNpos`, `eq:Fn1cos`) -/

/-- Real-valued Dirichlet kernel `D_N(γ)` obtained from `AddCircle.circleDirichletKernel` on
`AddCircle (1 : ℝ)`. -/
def dirichletKernelReal (N : ℕ) (gamma : ℝ) : ℝ :=
  (AddCircle.circleDirichletKernel N (gamma : AddCircle (1 : ℝ))).re

/-- Function-level definitional equation for `dirichletKernelReal`. -/
theorem dirichletKernelReal_def (N : ℕ) :
    dirichletKernelReal N = fun gamma : ℝ ↦
      (AddCircle.circleDirichletKernel N (gamma : AddCircle (1 : ℝ))).re := by rfl

/-- Evaluation formula for `dirichletKernelReal`. -/
@[simp, grind =] theorem dirichletKernelReal_apply (N : ℕ) (gamma : ℝ) :
    dirichletKernelReal N gamma =
      (AddCircle.circleDirichletKernel N (gamma : AddCircle (1 : ℝ))).re := by rfl

/-- Real-valued Fejér kernel `F_N(γ)` obtained from `AddCircle.circleFejerKernel` on
`AddCircle (1 : ℝ)`. -/
def fejerKernelReal (N : ℕ) (gamma : ℝ) : ℝ :=
  (AddCircle.circleFejerKernel N (gamma : AddCircle (1 : ℝ))).re

/-- Function-level definitional equation for `fejerKernelReal`. -/
theorem fejerKernelReal_def (N : ℕ) :
    fejerKernelReal N = fun gamma : ℝ ↦
      (AddCircle.circleFejerKernel N (gamma : AddCircle (1 : ℝ))).re := by rfl

/-- Evaluation formula for `fejerKernelReal`. -/
@[simp, grind =] theorem fejerKernelReal_apply (N : ℕ) (gamma : ℝ) :
    fejerKernelReal N gamma =
      (AddCircle.circleFejerKernel N (gamma : AddCircle (1 : ℝ))).re := by rfl

/-- Difference kernel `G_N(γ) = (N + 1) F_{N+1}(γ) - D_N(γ)` (Eq. (9), `main.tex:283-285`). -/
def diffKernelG (N : ℕ) (gamma : ℝ) : ℝ :=
  ((N : ℝ) + 1) * fejerKernelReal (N + 1) gamma - dirichletKernelReal N gamma

/-- Function-level definitional equation for `diffKernelG`. -/
theorem diffKernelG_def (N : ℕ) :
    diffKernelG N = fun gamma ↦
      ((N : ℝ) + 1) * fejerKernelReal (N + 1) gamma - dirichletKernelReal N gamma := by rfl

/-- Evaluation formula for `diffKernelG`. -/
@[simp, grind =] theorem diffKernelG_apply (N : ℕ) (gamma : ℝ) :
    diffKernelG N gamma =
      ((N : ℝ) + 1) * fejerKernelReal (N + 1) gamma - dirichletKernelReal N gamma := by rfl

/-- Coercion of `dirichletKernelReal N γ` to `ℂ` recovers `AddCircle.circleDirichletKernel`. -/
theorem ofReal_dirichletKernelReal (N : ℕ) (gamma : ℝ) :
    (dirichletKernelReal N gamma : ℂ) =
      AddCircle.circleDirichletKernel N (gamma : AddCircle (1 : ℝ)) :=
  AddCircle.ofReal_re_circleDirichletKernel N (gamma : AddCircle (1 : ℝ))

/-- Coercion of `fejerKernelReal N γ` to `ℂ` recovers `AddCircle.circleFejerKernel`. -/
theorem ofReal_fejerKernelReal (N : ℕ) (gamma : ℝ) :
    (fejerKernelReal N gamma : ℂ) =
      AddCircle.circleFejerKernel N (gamma : AddCircle (1 : ℝ)) :=
  AddCircle.ofReal_re_circleFejerKernel N (gamma : AddCircle (1 : ℝ))

/-- Exponential-sum formula `D_N(γ) = ∑_{k=-N}^N e^{2π i k γ}` (`main.tex:275`). -/
theorem dirichletKernelReal_ofReal_eq_sum (N : ℕ) (gamma : ℝ) :
    (dirichletKernelReal N gamma : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * k * gamma) := by
  rw [ofReal_dirichletKernelReal, AddCircle.circleDirichletKernel_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]

/-- Cosine-sum representation `D_N(γ) = 1 + 2 ∑_{k=1}^N cos(2π k γ)`. -/
theorem dirichletKernelReal_eq_cos_sum (N : ℕ) (gamma : ℝ) :
    dirichletKernelReal N gamma =
      1 + 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * gamma) := by
  induction N with
  | zero =>
    simp [dirichletKernelReal_apply]
  | succ k ih =>
    have hset : Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm₁ : -((k + 1 : ℕ) : ℤ) ∉
        insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm₂ : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) k := by
      simp only [Finset.mem_Icc]; omega
    have hstep : dirichletKernelReal (k + 1) gamma =
        dirichletKernelReal k gamma +
          2 * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * gamma) := by
      have hC := dirichletKernelReal_ofReal_eq_sum (k + 1) gamma
      have hCk := dirichletKernelReal_ofReal_eq_sum k gamma
      rw [hset, Finset.sum_insert hm₁, Finset.sum_insert hm₂, ← hCk] at hC
      have hre := congrArg Complex.re hC
      simp only [Complex.ofReal_re, Complex.add_re] at hre
      have hpos :
          (Complex.exp (2 * Real.pi * Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * gamma)).re =
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * gamma) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * (gamma : ℂ) =
            ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * gamma : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      have hneg :
          (Complex.exp (2 * Real.pi * Complex.I *
              (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ)) * gamma)).re =
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * gamma) := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I *
              (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ)) * (gamma : ℂ) =
            ((-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) * gamma) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [hpos, hneg] at hre
      linarith
    rw [hstep, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

/-- Cesàro-average representation `F_N(γ) = (1 / N) ∑_{k=0}^{N-1} D_k(γ)` (`main.tex:275`). -/
theorem fejerKernelReal_eq_cesaro (N : ℕ) (gamma : ℝ) :
    fejerKernelReal N gamma =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, dirichletKernelReal k gamma := by
  apply Complex.ofReal_injective
  rw [ofReal_fejerKernelReal, AddCircle.circleFejerKernel_eq_cesaro_dirichlet]
  simp_rw [← ofReal_dirichletKernelReal]
  push_cast
  rw [one_div]

private lemma coe_int_addCircle_one (m : ℤ) : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)
  rw [show (m : ℝ) = m • (1 : ℝ) by simp, AddCircle.coe_zsmul, h1, smul_zero]

/-- Integer-point value `D_N(m) = 2 N + 1` for `m : ℤ`. -/
theorem dirichletKernelReal_int (N : ℕ) (m : ℤ) :
    dirichletKernelReal N (m : ℝ) = 2 * (N : ℝ) + 1 := by
  rw [dirichletKernelReal_apply, coe_int_addCircle_one, AddCircle.circleDirichletKernel_zero_right]
  simp

/-- Integer-point value `F_N(m) = N` for `m : ℤ`. -/
theorem fejerKernelReal_int (N : ℕ) (m : ℤ) :
    fejerKernelReal N (m : ℝ) = (N : ℝ) := by
  rw [fejerKernelReal_apply, coe_int_addCircle_one, AddCircle.circleFejerKernel_zero_right]
  simp

/-- Identity `G_N(γ) = N F_N(γ)` valid for all `N : ℕ` and `γ : ℝ`. -/
theorem diffKernelG_eq_mul_fejerKernelReal (N : ℕ) (gamma : ℝ) :
    diffKernelG N gamma = (N : ℝ) * fejerKernelReal N gamma := by
  rw [diffKernelG_apply, fejerKernelReal_eq_cesaro (N + 1) gamma, fejerKernelReal_eq_cesaro N gamma]
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_one_div_cancel hN1, one_mul,
    Finset.sum_range_succ, add_sub_cancel_right]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [← mul_assoc, mul_one_div_cancel hN0, one_mul]

/-- Integer-point value `G_N(m) = N ^ 2` for `m : ℤ`. -/
theorem diffKernelG_int (N : ℕ) (m : ℤ) :
    diffKernelG N (m : ℝ) = (N : ℝ) ^ 2 := by
  rw [diffKernelG_eq_mul_fejerKernelReal, fejerKernelReal_int, sq]

/-- Cleared-denominator trigonometric identity `sin(π γ) D_N(γ) = sin((2N + 1) π γ)`. -/
theorem sin_mul_dirichletKernelReal (N : ℕ) (gamma : ℝ) :
    Real.sin (Real.pi * gamma) * dirichletKernelReal N gamma =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * gamma) := by
  apply Complex.ofReal_injective
  have h := AddCircle.sin_mul_circleDirichletKernel_coe (T := (1 : ℝ)) N gamma
  rw [← ofReal_dirichletKernelReal] at h
  simpa only [div_one, Complex.ofReal_mul] using h

/-- Closed-form quotient `D_N(γ) = sin((2N + 1) π γ) / sin(π γ)` when `sin(π γ) ≠ 0`. -/
theorem dirichletKernelReal_of_sin_ne_zero (N : ℕ) {gamma : ℝ}
    (hsin : Real.sin (Real.pi * gamma) ≠ 0) :
    dirichletKernelReal N gamma =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * gamma) / Real.sin (Real.pi * gamma) := by
  rw [eq_div_iff hsin, mul_comm, sin_mul_dirichletKernelReal]

/-- Cleared-denominator trigonometric identity `N sin(π γ)^2 F_N(γ) = sin(N π γ)^2`. -/
theorem mul_sin_sq_fejerKernelReal (N : ℕ) (gamma : ℝ) :
    (N : ℝ) * Real.sin (Real.pi * gamma) ^ 2 * fejerKernelReal N gamma =
      Real.sin ((N : ℝ) * Real.pi * gamma) ^ 2 := by
  apply Complex.ofReal_injective
  have h := AddCircle.mul_sin_sq_circleFejerKernel_coe (T := (1 : ℝ)) N gamma
  rw [← ofReal_fejerKernelReal] at h
  simpa only [div_one, Complex.ofReal_mul] using h

/-- Cleared-denominator form of Eq. (9) valid for all `N : ℕ` and `γ : ℝ`:
`sin(π γ)^2 G_N(γ) = sin(N π γ)^2`. -/
theorem sin_sq_mul_diffKernelG (N : ℕ) (gamma : ℝ) :
    Real.sin (Real.pi * gamma) ^ 2 * diffKernelG N gamma =
      Real.sin ((N : ℝ) * Real.pi * gamma) ^ 2 := by
  rw [diffKernelG_eq_mul_fejerKernelReal]
  have h := mul_sin_sq_fejerKernelReal N gamma
  linarith

/-- Guarded quotient form of Eq. (9) (`main.tex:284-285`): when `sin(π γ) ≠ 0`,
`G_N(γ) = (sin(N π γ) / sin(π γ))^2`. -/
theorem diffKernelG_of_sin_ne_zero (N : ℕ) {gamma : ℝ}
    (hsin : Real.sin (Real.pi * gamma) ≠ 0) :
    diffKernelG N gamma =
      (Real.sin ((N : ℝ) * Real.pi * gamma) / Real.sin (Real.pi * gamma)) ^ 2 := by
  have hsq : Real.sin (Real.pi * gamma) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [div_pow, eq_div_iff hsq, mul_comm, sin_sq_mul_diffKernelG]

private lemma sin_pi_mul_eq_zero_iff (gamma : ℝ) :
    Real.sin (Real.pi * gamma) = 0 ↔ ∃ m : ℤ, gamma = (m : ℝ) := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, mul_comm (m : ℝ) Real.pi⟩

/-- Global nonnegativity `0 ≤ F_N(γ)` for all `N : ℕ` and `γ : ℝ`. -/
theorem fejerKernelReal_nonneg (N : ℕ) (gamma : ℝ) : 0 ≤ fejerKernelReal N gamma := by
  by_cases hsin : Real.sin (Real.pi * gamma) = 0
  · obtain ⟨m, rfl⟩ := (sin_pi_mul_eq_zero_iff gamma).mp hsin
    rw [fejerKernelReal_int]
    exact Nat.cast_nonneg N
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [fejerKernelReal_apply]
    · have hfac : 0 < (N : ℝ) * Real.sin (Real.pi * gamma) ^ 2 :=
        mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_ne_zero hsin)
      have hmul : 0 ≤ (N : ℝ) * Real.sin (Real.pi * gamma) ^ 2 * fejerKernelReal N gamma := by
        rw [mul_sin_sq_fejerKernelReal]
        exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hmul hfac

/-- Global nonnegativity `0 ≤ G_N(γ)` for all `N : ℕ` and `γ : ℝ` (Eq. (9)). -/
theorem diffKernelG_nonneg (N : ℕ) (gamma : ℝ) : 0 ≤ diffKernelG N gamma := by
  rw [diffKernelG_eq_mul_fejerKernelReal]
  exact mul_nonneg (Nat.cast_nonneg N) (fejerKernelReal_nonneg N gamma)

/-- Cosine expansion of `(N + 1) F_{N+1}(γ)` (`main.tex:297,315`). -/
theorem mul_fejerKernelReal_succ_eq_cos_sum (N : ℕ) (gamma : ℝ) :
    ((N : ℝ) + 1) * fejerKernelReal (N + 1) gamma =
      (N : ℝ) + 1 +
        2 * ∑ k ∈ Finset.Icc 1 N,
          ((N : ℝ) + 1 - (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * gamma) := by
  induction N with
  | zero =>
    simp [fejerKernelReal_apply]
  | succ m ih =>
    have hrec : ((m + 1 : ℕ) + 1 : ℝ) * fejerKernelReal (m + 2) gamma =
        ((m : ℝ) + 1) * fejerKernelReal (m + 1) gamma + dirichletKernelReal (m + 1) gamma := by
      have hG := diffKernelG_eq_mul_fejerKernelReal (m + 1) gamma
      rw [diffKernelG_apply] at hG
      push_cast at hG ⊢
      linarith
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
    rw [hcast, hrec, ih, dirichletKernelReal_eq_cos_sum (m + 1) gamma,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hsum :
        ∑ k ∈ Finset.Icc 1 m,
            (((m + 1 : ℕ) : ℝ) + 1 - (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * gamma) =
          (∑ k ∈ Finset.Icc 1 m,
              ((m : ℝ) + 1 - (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * gamma)) +
            ∑ k ∈ Finset.Icc 1 m, Real.cos (2 * Real.pi * (k : ℝ) * gamma) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hsum]
    push_cast
    ring

/-- Weighted cosine identity Eq. (10) (`main.tex:289-290`):
`∑_{k=1}^N k cos(2π k γ) = ((N + 1) / 2) (D_N(γ) - F_{N+1}(γ))`. -/
theorem sum_mul_cos_eq_dirichlet_sub_fejer (N : ℕ) (gamma : ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * gamma) =
      (((N : ℝ) + 1) / 2) * (dirichletKernelReal N gamma - fejerKernelReal (N + 1) gamma) := by
  have h1 := dirichletKernelReal_eq_cos_sum N gamma
  have h2 := mul_fejerKernelReal_succ_eq_cos_sum N gamma
  have hdiff :
      ((N : ℝ) + 1) * dirichletKernelReal N gamma -
          ((N : ℝ) + 1) * fejerKernelReal (N + 1) gamma =
        2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * gamma) := by
    rw [h1, h2]
    have hsum :
        ((N : ℝ) + 1) * ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * gamma) -
            ∑ k ∈ Finset.Icc 1 N,
              ((N : ℝ) + 1 - (k : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * gamma) =
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * gamma) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  linarith

/-! ### 2. Zero sets and Lemma `lem:noTwoZero` -/

private lemma sin_mul_pi_mul_eq_zero_iff {n : ℕ} (hn : 0 < n) (gamma : ℝ) :
    Real.sin ((n : ℝ) * Real.pi * gamma) = 0 ↔ ∃ k : ℤ, gamma = (k : ℝ) / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero hnR Real.pi_ne_zero
    field_simp [hnR]
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp [hnR]

private lemma not_dvd_iff_sin_pi_ne_zero_of_eq_div {n : ℕ} (hn : 0 < n) {k : ℤ} {gamma : ℝ}
    (hγ : gamma = (k : ℝ) / (n : ℝ)) :
    ¬ ((n : ℤ) ∣ k) ↔ Real.sin (Real.pi * gamma) ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [not_iff_not, sin_pi_mul_eq_zero_iff, hγ]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by field_simp [hnR]; exact_mod_cast hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hR : (k : ℝ) = (n : ℝ) * (m : ℝ) := by field_simp [hnR] at hm; linarith
    exact_mod_cast hR

/-- Zero-set characterization of `D_N` (`main.tex:329`):
`D_N(γ) = 0 ↔ ∃ k : ℤ, ¬ ((2N + 1 : ℤ) ∣ k) ∧ γ = k / (2N + 1)`. -/
theorem dirichletKernelReal_eq_zero_iff (N : ℕ) (gamma : ℝ) :
    dirichletKernelReal N gamma = 0 ↔
      ∃ k : ℤ, ¬ ((2 * (N : ℤ) + 1) ∣ k) ∧ gamma = (k : ℝ) / (2 * (N : ℝ) + 1) := by
  have hpos : 0 < 2 * N + 1 := by omega
  constructor
  · intro h0
    have hsin : Real.sin (Real.pi * gamma) ≠ 0 := by
      intro hs
      obtain ⟨m, rfl⟩ := (sin_pi_mul_eq_zero_iff gamma).mp hs
      rw [dirichletKernelReal_int] at h0
      have : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      linarith
    have hsinN : Real.sin (((2 * N + 1 : ℕ) : ℝ) * Real.pi * gamma) = 0 := by
      push_cast
      rw [← sin_mul_dirichletKernelReal, h0, mul_zero]
    obtain ⟨k, hk⟩ := (sin_mul_pi_mul_eq_zero_iff hpos gamma).mp hsinN
    have hndvd : ¬ (((2 * N + 1 : ℕ) : ℤ) ∣ k) :=
      (not_dvd_iff_sin_pi_ne_zero_of_eq_div hpos hk).mpr hsin
    refine ⟨k, ?_, ?_⟩
    · exact_mod_cast hndvd
    · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hk
  · rintro ⟨k, hndvd, hγ⟩
    have hγ' : gamma = (k : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hγ
    have hndvd' : ¬ (((2 * N + 1 : ℕ) : ℤ) ∣ k) := by exact_mod_cast hndvd
    have hsin : Real.sin (Real.pi * gamma) ≠ 0 :=
      (not_dvd_iff_sin_pi_ne_zero_of_eq_div hpos hγ').mp hndvd'
    have hsinN : Real.sin (((2 * N + 1 : ℕ) : ℝ) * Real.pi * gamma) = 0 :=
      (sin_mul_pi_mul_eq_zero_iff hpos gamma).mpr ⟨k, hγ'⟩
    have hmul : Real.sin (Real.pi * gamma) * dirichletKernelReal N gamma = 0 := by
      rw [sin_mul_dirichletKernelReal]
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hsinN
    exact (mul_eq_zero.mp hmul).resolve_left hsin

/-- Zero-set characterization of `F_N` for `0 < N`. -/
theorem fejerKernelReal_eq_zero_iff {N : ℕ} (hN : 0 < N) (gamma : ℝ) :
    fejerKernelReal N gamma = 0 ↔
      ∃ k : ℤ, ¬ ((N : ℤ) ∣ k) ∧ gamma = (k : ℝ) / (N : ℝ) := by
  constructor
  · intro h0
    have hsin : Real.sin (Real.pi * gamma) ≠ 0 := by
      intro hs
      obtain ⟨m, rfl⟩ := (sin_pi_mul_eq_zero_iff gamma).mp hs
      rw [fejerKernelReal_int] at h0
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      linarith
    have hsinN : Real.sin ((N : ℝ) * Real.pi * gamma) = 0 := by
      have hsq : Real.sin ((N : ℝ) * Real.pi * gamma) ^ 2 = 0 := by
        rw [← mul_sin_sq_fejerKernelReal, h0, mul_zero]
      exact pow_eq_zero_iff two_ne_zero |>.mp hsq
    obtain ⟨k, hk⟩ := (sin_mul_pi_mul_eq_zero_iff hN gamma).mp hsinN
    exact ⟨k, (not_dvd_iff_sin_pi_ne_zero_of_eq_div hN hk).mpr hsin, hk⟩
  · rintro ⟨k, hndvd, hγ⟩
    have hsin : Real.sin (Real.pi * gamma) ≠ 0 :=
      (not_dvd_iff_sin_pi_ne_zero_of_eq_div hN hγ).mp hndvd
    have hsinN : Real.sin ((N : ℝ) * Real.pi * gamma) = 0 :=
      (sin_mul_pi_mul_eq_zero_iff hN gamma).mpr ⟨k, hγ⟩
    have hmul : (N : ℝ) * Real.sin (Real.pi * gamma) ^ 2 * fejerKernelReal N gamma = 0 := by
      rw [mul_sin_sq_fejerKernelReal, hsinN, zero_pow two_ne_zero]
    have hfac : (N : ℝ) * Real.sin (Real.pi * gamma) ^ 2 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero 2 hsin)
    exact (mul_eq_zero.mp hmul).resolve_left hfac

/-- Zero-set characterization of `F_{N+1}` (`main.tex:330`). -/
theorem fejerKernelReal_succ_eq_zero_iff (N : ℕ) (gamma : ℝ) :
    fejerKernelReal (N + 1) gamma = 0 ↔
      ∃ k : ℤ, ¬ (((N : ℤ) + 1) ∣ k) ∧ gamma = (k : ℝ) / ((N : ℝ) + 1) := by
  simpa [Nat.cast_add, Nat.cast_one] using fejerKernelReal_eq_zero_iff (Nat.succ_pos N) gamma

/-- Zero-set characterization of `G_N` for `1 ≤ N` (`main.tex:331`). -/
theorem diffKernelG_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (gamma : ℝ) :
    diffKernelG N gamma = 0 ↔
      ∃ k : ℤ, ¬ ((N : ℤ) ∣ k) ∧ gamma = (k : ℝ) / (N : ℝ) := by
  have hNpos : 0 < N := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [diffKernelG_eq_mul_fejerKernelReal, mul_eq_zero, or_iff_right hNR,
    fejerKernelReal_eq_zero_iff hNpos]

private lemma not_eq_div_of_isCoprime {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime a b) {k₁ k₂ : ℤ} (h1 : ¬ a ∣ k₁) {gamma : ℝ}
    (hg1 : gamma = (k₁ : ℝ) / (a : ℝ)) (hg2 : gamma = (k₂ : ℝ) / (b : ℝ)) : False := by
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have heqR : (k₁ : ℝ) * (b : ℝ) = (k₂ : ℝ) * (a : ℝ) := by
    have hdiv : (k₁ : ℝ) / (a : ℝ) = (k₂ : ℝ) / (b : ℝ) := hg1.symm.trans hg2
    field_simp [haR, hbR] at hdiv
    linarith
  have heqZ : k₁ * b = k₂ * a := by exact_mod_cast heqR
  have hdvd : a ∣ k₁ * b := ⟨k₂, by linarith⟩
  exact h1 (hcop.dvd_of_dvd_mul_right hdvd)

/-- **Lemma `lem:noTwoZero`** (`main.tex:322-335`): for `1 ≤ N` (hence in particular for `N > 1`),
no two of `D_N(γ)`, `F_{N+1}(γ)`, and `G_N(γ)` vanish simultaneously at any `γ : ℝ`. -/
theorem noTwoZero_dirichlet_fejer_diffKernelG {N : ℕ} (hN : 1 ≤ N) (gamma : ℝ) :
    ¬ (dirichletKernelReal N gamma = 0 ∧ fejerKernelReal (N + 1) gamma = 0) ∧
      ¬ (dirichletKernelReal N gamma = 0 ∧ diffKernelG N gamma = 0) ∧
      ¬ (fejerKernelReal (N + 1) gamma = 0 ∧ diffKernelG N gamma = 0) := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hN1 : (N : ℤ) + 1 ≠ 0 := by omega
  have h2N1 : 2 * (N : ℤ) + 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hD, hF⟩
    obtain ⟨k₁, hk₁, hg₁⟩ := (dirichletKernelReal_eq_zero_iff N gamma).mp hD
    obtain ⟨k₂, hk₂, hg₂⟩ := (fejerKernelReal_succ_eq_zero_iff N gamma).mp hF
    exact not_eq_div_of_isCoprime h2N1 hN1 ⟨-1, 2, by ring⟩ hk₁
      (by push_cast; exact hg₁) (by push_cast; exact hg₂)
  · rintro ⟨hD, hG⟩
    obtain ⟨k₁, hk₁, hg₁⟩ := (dirichletKernelReal_eq_zero_iff N gamma).mp hD
    obtain ⟨k₂, hk₂, hg₂⟩ := (diffKernelG_eq_zero_iff hN gamma).mp hG
    exact not_eq_div_of_isCoprime h2N1 hN0 ⟨1, -2, by ring⟩ hk₁
      (by push_cast; exact hg₁) (by push_cast; exact hg₂)
  · rintro ⟨hF, hG⟩
    obtain ⟨k₁, hk₁, hg₁⟩ := (fejerKernelReal_succ_eq_zero_iff N gamma).mp hF
    obtain ⟨k₂, hk₂, hg₂⟩ := (diffKernelG_eq_zero_iff hN gamma).mp hG
    exact not_eq_div_of_isCoprime hN1 hN0 ⟨1, -1, by ring⟩ hk₁
      (by push_cast; exact hg₁) (by push_cast; exact hg₂)

/-- On `(0, 1)`, vanishing of `G_M(γ)` (`1 ≤ M`) is equivalent to `ω(γ)^M = 1`. -/
theorem diffKernelG_eq_zero_iff_zakOmega_zpow_eq_one {M : ℕ} (hM : 1 ≤ M) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    diffKernelG M gamma = 0 ↔ zakOmega gamma ^ (M : ℤ) = 1 := by
  have hM0 : (M : ℤ) ≠ 0 := by omega
  rw [diffKernelG_eq_zero_iff hM, zakOmega_zpow_eq_one_iff hM0]
  constructor
  · rintro ⟨k, _, hγ⟩
    exact ⟨k, by simpa using hγ⟩
  · rintro ⟨k, hγ⟩
    refine ⟨k, ?_, by simpa using hγ⟩
    intro ⟨q, hq⟩
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hγq : gamma = (q : ℝ) := by
      have hqR : (k : ℝ) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
      rw [hγ]
      push_cast
      rw [hqR, mul_div_cancel_left₀ _ hMR]
    have hq0 : 0 < q := by exact_mod_cast (hγq ▸ hgamma.1)
    have hq1 : q < 1 := by exact_mod_cast (hγq ▸ hgamma.2)
    omega

/-- Strict positivity `t D_M(γ) + G_M(γ) > 0` for `1 ≤ M`, `t ∈ (0, 1)`, and all `γ : ℝ`
(`main.tex:383-386`). -/
theorem mul_dirichlet_add_diffKernelG_pos_of_mem_Ioo {M : ℕ} (hM : 1 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (gamma : ℝ) :
    0 < t * dirichletKernelReal M gamma + diffKernelG M gamma := by
  rcases le_or_gt 0 (dirichletKernelReal M gamma) with hD | hD
  · have htD : 0 ≤ t * dirichletKernelReal M gamma := mul_nonneg ht.1.le hD
    have hG : 0 ≤ diffKernelG M gamma := diffKernelG_nonneg M gamma
    by_contra hle
    push Not at hle
    have hG0 : diffKernelG M gamma = 0 := by linarith
    have htD0 : t * dirichletKernelReal M gamma = 0 := by linarith
    have hD0 : dirichletKernelReal M gamma = 0 := (mul_eq_zero.mp htD0).resolve_left ht.1.ne'
    exact (noTwoZero_dirichlet_fejer_diffKernelG hM gamma).2.1 ⟨hD0, hG0⟩
  · have hDG : 0 ≤ dirichletKernelReal M gamma + diffKernelG M gamma := by
      have hsum : dirichletKernelReal M gamma + diffKernelG M gamma =
          ((M : ℝ) + 1) * fejerKernelReal (M + 1) gamma := by
        rw [diffKernelG_apply]; ring
      rw [hsum]
      exact mul_nonneg (by positivity) (fejerKernelReal_nonneg (M + 1) gamma)
    have hpos : 0 < (t - 1) * dirichletKernelReal M gamma :=
      mul_pos_of_neg_of_neg (by linarith [ht.2]) hD
    linarith

/-- Strict positivity `t D_M(γ) + G_M(γ) > 0` for `1 ≤ M`, `t ∈ [0, 1)`, and `γ ∈ (0, 1)` with
`ω(γ)^M ≠ 1` (covering both non-integer and integer `b > 1`). -/
theorem mul_dirichlet_add_diffKernelG_pos_of_mem_Ico {M : ℕ} (hM : 1 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) {gamma : ℝ} (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1)
    (hωM : zakOmega gamma ^ (M : ℤ) ≠ 1) :
    0 < t * dirichletKernelReal M gamma + diffKernelG M gamma := by
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · rw [zero_mul, zero_add]
    have hG0 : diffKernelG M gamma ≠ 0 :=
      mt (diffKernelG_eq_zero_iff_zakOmega_zpow_eq_one hM hgamma).mp hωM
    exact lt_of_le_of_ne (diffKernelG_nonneg M gamma) hG0.symm
  · exact mul_dirichlet_add_diffKernelG_pos_of_mem_Ioo hM ⟨htpos, ht.2⟩ gamma

/-! ### 3. Boundary-region root characterization (`prop:boundary`) -/

/-- Nondegeneracy `zakDenom (-M) (M + 1) (ω(γ)) ≠ 0` for `1 ≤ M` and `γ ∈ (0, 1)`. -/
theorem zakDenom_leftBoundary_ne_zero {M : ℤ} (hM : 1 ≤ M) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakDenom (-M) (M + 1) (zakOmega gamma) ≠ 0 := by
  refine zakDenom_ne_zero_of_coprime (norm_zakOmega gamma) (zakOmega_ne_one_of_mem_Ioo hgamma) ?_
  have h1 : (-M).natAbs = M.toNat := by omega
  have h2 : (M + 1).natAbs = M.toNat + 1 := by omega
  rw [h1, h2]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

/-- Nondegeneracy `zakDenom (-(M + 1)) M (ω(γ)) ≠ 0` for `1 ≤ M` and `γ ∈ (0, 1)`. -/
theorem zakDenom_rightBoundary_ne_zero {M : ℤ} (hM : 1 ≤ M) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakDenom (-(M + 1)) M (zakOmega gamma) ≠ 0 := by
  refine zakDenom_ne_zero_of_coprime (norm_zakOmega gamma) (zakOmega_ne_one_of_mem_Ioo hgamma) ?_
  have h1 : (-(M + 1)).natAbs = M.toNat + 1 := by omega
  have h2 : M.natAbs = M.toNat := by omega
  rw [h1, h2]
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm

/-- Mutual exclusivity: for `γ ∈ (0, 1)`, `ω(γ)` cannot simultaneously be an `M`-th and an
`(M + 1)`-th root of unity. -/
theorem not_zakOmega_zpow_and_succ_eq_one (M : ℤ) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (zakOmega gamma ^ M = 1 ∧ zakOmega gamma ^ (M + 1) = 1) := by
  rintro ⟨hM, hM1⟩
  have hω : zakOmega gamma = 1 := by
    have h := hM1
    rw [zpow_add₀ (zakOmega_ne_zero gamma), hM, one_mul, zpow_one] at h
    exact h
  exact zakOmega_ne_one_of_mem_Ioo hgamma hω

/-- Polynomial factor `Q(ω)` appearing in the proof of `prop:boundary` (`main.tex:377`). -/
def boundaryPolyQ (b : ℝ) (M : ℕ) (omega : ℂ) : ℂ :=
  ((b - (M : ℝ) : ℝ) : ℂ) * (omega ^ (2 * M + 2) + 1) +
    (((M : ℝ) + 1 - b : ℝ) : ℂ) * omega * (omega ^ (2 * M) + 1) - 2 * omega ^ (M + 1)

/-- Function-level definitional equation for `boundaryPolyQ`. -/
theorem boundaryPolyQ_def (b : ℝ) (M : ℕ) :
    boundaryPolyQ b M = fun omega ↦
      ((b - (M : ℝ) : ℝ) : ℂ) * (omega ^ (2 * M + 2) + 1) +
        (((M : ℝ) + 1 - b : ℝ) : ℂ) * omega * (omega ^ (2 * M) + 1) - 2 * omega ^ (M + 1) := by
  rfl

/-- Evaluation formula for `boundaryPolyQ`. -/
@[simp, grind =] theorem boundaryPolyQ_apply (b : ℝ) (M : ℕ) (omega : ℂ) :
    boundaryPolyQ b M omega =
      ((b - (M : ℝ) : ℝ) : ℂ) * (omega ^ (2 * M + 2) + 1) +
        (((M : ℝ) + 1 - b : ℝ) : ℂ) * omega * (omega ^ (2 * M) + 1) - 2 * omega ^ (M + 1) := by
  rfl

private lemma conj_zakOmega (gamma : ℝ) : starRingEnd ℂ (zakOmega gamma) = (zakOmega gamma)⁻¹ := by
  have hmul : zakOmega gamma * starRingEnd ℂ (zakOmega gamma) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zakOmega]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

private lemma conj_zakOmega_zpow (gamma : ℝ) (k : ℤ) :
    starRingEnd ℂ (zakOmega gamma ^ k) = zakOmega gamma ^ (-k) := by
  rw [map_zpow₀, conj_zakOmega, inv_zpow', zpow_neg]

private lemma zakOmega_pow_mul_sub_one_mul_dirichlet (M : ℕ) (gamma : ℝ) :
    zakOmega gamma ^ M * (zakOmega gamma - 1) * (dirichletKernelReal M gamma : ℂ) =
      zakOmega gamma ^ (2 * M + 1) - 1 := by
  set ω : ℂ := zakOmega gamma
  have hω0 : ω ≠ 0 := zakOmega_ne_zero gamma
  have hD : (dirichletKernelReal M gamma : ℂ) = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ω ^ k := by
    rw [dirichletKernelReal_ofReal_eq_sum]
    refine Finset.sum_nbij (fun k ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩
    · intro k _
      rw [zakOmega_zpow]
      congr 1; push_cast; ring
  have hshift : ω ^ M * (dirichletKernelReal M gamma : ℂ) =
      ∑ j ∈ Finset.range (2 * M + 1), ω ^ j := by
    rw [hD, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨(j : ℤ) - (M : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hkm : ((k + (M : ℤ)).toNat : ℤ) = k + (M : ℤ) := by omega
      rw [← zpow_natCast ω M, ← zpow_add₀ hω0, ← zpow_natCast ω (k + (M : ℤ)).toNat, hkm, add_comm]
  calc ω ^ M * (ω - 1) * (dirichletKernelReal M gamma : ℂ)
      = (ω ^ M * (dirichletKernelReal M gamma : ℂ)) * (ω - 1) := by ring
    _ = (∑ j ∈ Finset.range (2 * M + 1), ω ^ j) * (ω - 1) := by rw [hshift]
    _ = ω ^ (2 * M + 1) - 1 := geom_sum_mul ω (2 * M + 1)

private lemma exp_neg_two_mul_I_sub_one_sq (theta : ℝ) :
    (Complex.exp (-(2 * (theta : ℂ) * Complex.I)) - 1) ^ 2 =
      -4 * Complex.exp (-(2 * (theta : ℂ) * Complex.I)) * (Real.sin theta : ℂ) ^ 2 := by
  rw [Complex.ofReal_sin, Complex.sin]
  have he1 : Complex.exp (-(2 * (theta : ℂ) * Complex.I)) =
      Complex.exp (-(theta : ℂ) * Complex.I) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have he2 :
      Complex.exp (-(theta : ℂ) * Complex.I) * Complex.exp ((theta : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  rw [he1]
  set z : ℂ := Complex.exp (-(theta : ℂ) * Complex.I)
  set w : ℂ := Complex.exp ((theta : ℂ) * Complex.I)
  have h4 : ((2 : ℂ) ^ 2) ≠ 0 := by norm_num
  apply mul_right_cancel₀ h4
  rw [mul_assoc (-4 * z ^ 2), div_pow, div_mul_cancel₀ _ h4, mul_pow, Complex.I_sq]
  linear_combination 4 * (2 * z ^ 2 - z * w - 1) * he2

private lemma zakOmega_pow_mul_sub_one_sq_mul_diffKernelG (M : ℕ) (gamma : ℝ) :
    zakOmega gamma ^ M * (zakOmega gamma - 1) ^ 2 * (diffKernelG M gamma : ℂ) =
      zakOmega gamma * (zakOmega gamma ^ M - 1) ^ 2 := by
  have h1 : (zakOmega gamma - 1) ^ 2 =
      -4 * zakOmega gamma * (Real.sin (Real.pi * gamma) : ℂ) ^ 2 := by
    have h := exp_neg_two_mul_I_sub_one_sq (Real.pi * gamma)
    have hexp : Complex.exp (-(2 * ((Real.pi * gamma : ℝ) : ℂ) * Complex.I)) = zakOmega gamma := by
      rw [zakOmega_apply]; congr 1; push_cast; ring
    rwa [hexp] at h
  have hM : (zakOmega gamma ^ M - 1) ^ 2 =
      -4 * zakOmega gamma ^ M * (Real.sin ((M : ℝ) * Real.pi * gamma) : ℂ) ^ 2 := by
    have h := exp_neg_two_mul_I_sub_one_sq ((M : ℝ) * Real.pi * gamma)
    have hexp : Complex.exp (-(2 * (((M : ℝ) * Real.pi * gamma : ℝ) : ℂ) * Complex.I)) =
        zakOmega gamma ^ M := by
      rw [zakOmega_pow]; congr 1; push_cast; ring
    rwa [hexp] at h
  have hG : (Real.sin (Real.pi * gamma) : ℂ) ^ 2 * (diffKernelG M gamma : ℂ) =
      (Real.sin ((M : ℝ) * Real.pi * gamma) : ℂ) ^ 2 := by
    exact_mod_cast sin_sq_mul_diffKernelG M gamma
  rw [h1, hM]
  calc zakOmega gamma ^ M * (-4 * zakOmega gamma * (Real.sin (Real.pi * gamma) : ℂ) ^ 2) *
          (diffKernelG M gamma : ℂ)
      = -4 * zakOmega gamma * zakOmega gamma ^ M *
          ((Real.sin (Real.pi * gamma) : ℂ) ^ 2 * (diffKernelG M gamma : ℂ)) := by ring
    _ = -4 * zakOmega gamma * zakOmega gamma ^ M *
          (Real.sin ((M : ℝ) * Real.pi * gamma) : ℂ) ^ 2 := by rw [hG]
    _ = zakOmega gamma *
          (-4 * zakOmega gamma ^ M * (Real.sin ((M : ℝ) * Real.pi * gamma) : ℂ) ^ 2) := by ring

/-- Exact factorization of `boundaryPolyQ` (`main.tex:377-380`):
`Q(ω) = ω^M (ω - 1)^2 ((b - M) D_M(γ) + G_M(γ))`. -/
theorem boundaryPolyQ_zakOmega_eq (b : ℝ) (M : ℕ) (gamma : ℝ) :
    boundaryPolyQ b M (zakOmega gamma) =
      zakOmega gamma ^ M * (zakOmega gamma - 1) ^ 2 *
        (((b - (M : ℝ)) * dirichletKernelReal M gamma + diffKernelG M gamma : ℝ) : ℂ) := by
  set ω : ℂ := zakOmega gamma
  have hD : ω ^ M * (ω - 1) ^ 2 * (dirichletKernelReal M gamma : ℂ) =
      (ω - 1) * (ω ^ (2 * M + 1) - 1) := by
    calc ω ^ M * (ω - 1) ^ 2 * (dirichletKernelReal M gamma : ℂ)
        = (ω - 1) * (ω ^ M * (ω - 1) * (dirichletKernelReal M gamma : ℂ)) := by ring
      _ = (ω - 1) * (ω ^ (2 * M + 1) - 1) := by
            rw [zakOmega_pow_mul_sub_one_mul_dirichlet]
  have hG := zakOmega_pow_mul_sub_one_sq_mul_diffKernelG M gamma
  have hpow1 : ω ^ (2 * M) = (ω ^ M) ^ 2 := by rw [← pow_mul, mul_comm]
  have hpow2 : ω ^ (2 * M + 1) = ω * (ω ^ M) ^ 2 := by rw [pow_succ', hpow1]
  have hpow3 : ω ^ (2 * M + 2) = ω ^ 2 * (ω ^ M) ^ 2 := by
    rw [show 2 * M + 2 = (2 * M + 1) + 1 by omega, pow_succ', hpow2]; ring
  have hpow4 : ω ^ (M + 1) = ω * ω ^ M := by rw [pow_succ']
  rw [Complex.ofReal_add, Complex.ofReal_mul, mul_add]
  have h1 : ω ^ M * (ω - 1) ^ 2 * (((b - (M : ℝ) : ℝ) : ℂ) * (dirichletKernelReal M gamma : ℂ)) =
      ((b - (M : ℝ) : ℝ) : ℂ) * ((ω - 1) * (ω ^ (2 * M + 1) - 1)) := by
    rw [← hD]; ring
  rw [h1, hG, boundaryPolyQ_apply, hpow1, hpow2, hpow3, hpow4]
  push_cast
  ring

/-- Exact imaginary-part factorization (`main.tex:373-380`) for `(ℓ, n) = (-M, M + 1)`:
`x' - conj x' = 2 (ω^M - 1) (ω^{M+1} - 1) Q(ω) / (ω^{2M+1} (ω - 1) D conj D)`. -/
theorem zakAffineRoot_leftBoundary_sub_conj (b : ℝ) {M : ℕ} (hM : 1 ≤ M) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma -
        starRingEnd ℂ (zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma) =
      2 * (zakOmega gamma ^ M - 1) * (zakOmega gamma ^ (M + 1) - 1) *
          boundaryPolyQ b M (zakOmega gamma) /
        (zakOmega gamma ^ (2 * M + 1) * (zakOmega gamma - 1) *
          zakDenom (-(M : ℤ)) ((M : ℤ) + 1) (zakOmega gamma) *
          starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) (zakOmega gamma))) := by
  set ω : ℂ := zakOmega gamma
  set u : ℂ := ω ^ M
  set t : ℂ := ((b - (M : ℝ) : ℝ) : ℂ)
  have hω0 : ω ≠ 0 := zakOmega_ne_zero gamma
  have hu0 : u ≠ 0 := pow_ne_zero M hω0
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma)
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma).symm
  have hD : zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω ≠ 0 :=
    zakDenom_leftBoundary_ne_zero (by omega : 1 ≤ (M : ℤ)) hgamma
  have hDbar : starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hD
  have h1ωbar : 1 - ω⁻¹ ≠ 0 := by
    intro h
    have h0 : ω * (1 - ω⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hω0] at h0
    exact hω1 h0
  have hzpow_negM : ω ^ (-(M : ℤ)) = u⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hzpow_M1 : ω ^ ((M : ℤ) + 1) = ω * u := by
    rw [zpow_add₀ hω0, zpow_natCast, zpow_one, mul_comm]
  have hzpow_negM1 : ω ^ (-((M : ℤ) + 1)) = ω⁻¹ * u⁻¹ := by
    rw [zpow_neg, hzpow_M1, mul_inv_rev, mul_comm]
  have hzpow_M : ω ^ (M : ℤ) = u := zpow_natCast ω M
  have hD_prod : u * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω = 1 - 2 * u + ω * u ^ 2 := by
    rw [zakDenom_apply, hzpow_negM, hzpow_M1, mul_add, mul_sub, mul_inv_cancel₀ hu0]; ring
  have hDbar_prod :
      ω * u * starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) =
        ω * u ^ 2 - 2 * ω * u + 1 := by
    rw [zakDenom_apply, map_add, map_sub, conj_zakOmega_zpow, conj_zakOmega_zpow, neg_neg,
      map_ofNat, hzpow_M, hzpow_negM1]
    calc ω * u * (u - 2 + ω⁻¹ * u⁻¹)
        = ω * u ^ 2 - 2 * ω * u + (ω * ω⁻¹) * (u * u⁻¹) := by ring
      _ = ω * u ^ 2 - 2 * ω * u + 1 := by rw [mul_inv_cancel₀ hω0, mul_inv_cancel₀ hu0, mul_one]
  have hconj_root :
      starRingEnd ℂ (zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma) =
        -1 / (ω - 1) -
          (t * ω * u ^ 2 - (t - 1)) /
            (ω * u * starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω)) := by
    rw [zakAffineRoot_apply, map_sub, map_neg, map_div₀, map_div₀, map_sub, map_sub, map_one,
      map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_zakOmega,
      conj_zakOmega_zpow, conj_zakOmega_zpow, neg_neg, hzpow_M, hzpow_negM1]
    have h1 : -(ω⁻¹ / (1 - ω⁻¹)) = -1 / (ω - 1) := by
      field_simp [hω0, h1ωbar, hω1]
    have h2 :
        (((b + (-(M : ℤ) : ℝ) : ℝ) : ℂ) * u -
            ((b - (((M : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ) * (ω⁻¹ * u⁻¹)) /
            starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) =
          (t * ω * u ^ 2 - (t - 1)) /
            (ω * u * starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω)) := by
      have ht1 : ((b + (-(M : ℤ) : ℝ) : ℝ) : ℂ) = t := by simp only [t]; push_cast; ring
      have ht2 : ((b - (((M : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ) = t - 1 := by
        simp only [t]; push_cast; ring
      rw [ht1, ht2]
      field_simp [hω0, hu0, hDbar]
    rw [h1,
      show ((b + (-(M : ℤ) : ℤ) : ℝ) : ℂ) = ((b + (-(M : ℤ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      h2]
  have hroot :
      zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma =
        ω / (ω - 1) -
          (t - (t - 1) * ω * u ^ 2) / (u * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) := by
    rw [zakAffineRoot_apply, hzpow_negM, hzpow_M1]
    have h1 : -(ω / (1 - ω)) = ω / (ω - 1) := by field_simp [h1ω, hω1]; ring
    have h2 :
        (((b + (-(M : ℤ) : ℤ) : ℝ) : ℂ) * u⁻¹ - ((b - ((M : ℤ) + 1 : ℤ) : ℝ) : ℂ) * (ω * u)) /
            zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω =
          (t - (t - 1) * ω * u ^ 2) / (u * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) := by
      have ht1 : ((b + (-(M : ℤ) : ℤ) : ℝ) : ℂ) = t := by simp only [t]; push_cast; ring
      have ht2 : ((b - ((M : ℤ) + 1 : ℤ) : ℝ) : ℂ) = t - 1 := by simp only [t]; push_cast; ring
      rw [ht1, ht2]
      field_simp [hu0, hD]
    rw [h1, h2]
  have hQ : boundaryPolyQ b M ω =
      t * (ω ^ 2 * u ^ 2 + 1) + (1 - t) * ω * (u ^ 2 + 1) - 2 * ω * u := by
    rw [boundaryPolyQ_apply, show ω ^ (2 * M) = u ^ 2 by rw [← pow_mul, mul_comm],
      show ω ^ (2 * M + 2) = ω ^ 2 * u ^ 2 by
        rw [pow_add, show ω ^ (2 * M) = u ^ 2 by rw [← pow_mul, mul_comm]]; ring,
      show ω ^ (M + 1) = ω * u by rw [pow_succ']]
    simp only [t]; push_cast; ring
  have h2M1 : ω ^ (2 * M + 1) = ω * u ^ 2 := by
    rw [pow_succ', show ω ^ (2 * M) = u ^ 2 by rw [← pow_mul, mul_comm]]
  have hM1 : ω ^ (M + 1) = ω * u := by rw [pow_succ']
  rw [hconj_root, hroot, hQ, h2M1, hM1]
  have hden_all :
      ω * u ^ 2 * (ω - 1) * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω *
          starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) =
        (ω - 1) * (u * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) *
          (ω * u * starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω)) := by
    ring
  rw [hden_all]
  set P₁ : ℂ := u * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω
  set P₂ : ℂ := ω * u * starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω)
  have hP₁ : P₁ ≠ 0 := mul_ne_zero hu0 hD
  have hP₂ : P₂ ≠ 0 := mul_ne_zero (mul_ne_zero hω0 hu0) hDbar
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hω1 hP₁) hP₂)
  rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hω1 hP₁) hP₂)]
  have hlhs :
      (ω / (ω - 1) - (t - (t - 1) * ω * u ^ 2) / P₁ -
          (-1 / (ω - 1) - (t * ω * u ^ 2 - (t - 1)) / P₂)) * ((ω - 1) * P₁ * P₂) =
        (ω + 1) * P₁ * P₂ - (t - (t - 1) * ω * u ^ 2) * (ω - 1) * P₂ +
          (t * ω * u ^ 2 - (t - 1)) * (ω - 1) * P₁ := by
    field_simp [hω1, hP₁, hP₂]; ring
  rw [hlhs, show P₁ = 1 - 2 * u + ω * u ^ 2 from hD_prod,
    show P₂ = ω * u ^ 2 - 2 * ω * u + 1 from hDbar_prod]
  ring

/-- Reflection symmetry connecting the two boundary-region affine roots (`main.tex:369,396`):
`x'(b, -(M+1), M, γ) = 1 - conj (x'(b, -M, M+1, γ))`. -/
theorem zakAffineRoot_rightBoundary_eq_one_sub_conj (b : ℝ) (M : ℤ) {gamma : ℝ}
    (hω : zakOmega gamma ≠ 1) :
    zakAffineRoot b (-(M + 1)) M gamma =
      1 - starRingEnd ℂ (zakAffineRoot b (-M) (M + 1) gamma) := by
  set ω : ℂ := zakOmega gamma
  have hω0 : ω ≠ 0 := zakOmega_ne_zero gamma
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω.symm
  have h1ωbar : 1 - ω⁻¹ ≠ 0 := by
    intro h
    have h0 : ω * (1 - ω⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hω0] at h0
    exact sub_ne_zero.mpr hω h0
  have hfirst : -(ω / (1 - ω)) = 1 + ω⁻¹ / (1 - ω⁻¹) := by
    field_simp [hω0, h1ω, h1ωbar]; ring
  have hden : starRingEnd ℂ (zakDenom (-M) (M + 1) ω) = zakDenom (-(M + 1)) M ω := by
    rw [zakDenom_apply, zakDenom_apply, map_add, map_sub, conj_zakOmega_zpow,
      conj_zakOmega_zpow, neg_neg, map_ofNat]
    ring
  rw [zakAffineRoot_apply, zakAffineRoot_apply, map_sub, map_neg, map_div₀, map_div₀, map_sub,
    map_sub, map_one, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_zakOmega,
    conj_zakOmega_zpow, conj_zakOmega_zpow, neg_neg, hden]
  change -(ω / (1 - ω)) -
      (((b + (-(M + 1) : ℤ) : ℝ) : ℂ) * ω ^ (-(M + 1)) - ((b - (M : ℤ) : ℝ) : ℂ) * ω ^ M) /
        zakDenom (-(M + 1)) M ω =
    1 - (-(ω⁻¹ / (1 - ω⁻¹)) -
      (((b + (-M : ℤ) : ℝ) : ℂ) * ω ^ M - ((b - (M + 1 : ℤ) : ℝ) : ℂ) * ω ^ (-(M + 1))) /
        zakDenom (-(M + 1)) M ω)
  rw [hfirst]
  have hnum :
      (((b + (-(M + 1) : ℤ) : ℝ) : ℂ) * ω ^ (-(M + 1)) - ((b - (M : ℤ) : ℝ) : ℂ) * ω ^ M) =
        -(((b + (-M : ℤ) : ℝ) : ℂ) * ω ^ M - ((b - (M + 1 : ℤ) : ℝ) : ℂ) * ω ^ (-(M + 1))) := by
    push_cast; ring
  rw [hnum, neg_div]
  ring

/-- **Proposition `prop:boundary`(a), reality criterion** (`main.tex:343`): for all `b > 1`
(including integer `b`) and `γ ∈ (0, 1)`, `x'(b, -⌊b⌋, ⌊b⌋ + 1, γ)` is real if and only if
`ω(γ)^⌊b⌋ = 1` or `ω(γ)^{⌊b⌋ + 1} = 1`. -/
theorem zakAffineRoot_leftBoundary_im_eq_zero_iff {b gamma : ℝ} (hb : 1 < b)
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    (zakAffineRoot b (-⌊b⌋) (⌊b⌋ + 1) gamma).im = 0 ↔
      zakOmega gamma ^ ⌊b⌋ = 1 ∨ zakOmega gamma ^ (⌊b⌋ + 1) = 1 := by
  have hM_ge : 1 ≤ ⌊b⌋ := Int.le_floor.mpr (by exact_mod_cast hb.le)
  set M : ℕ := ⌊b⌋.toNat
  have hM_pos : 1 ≤ M := by omega
  have hM_eq : (M : ℤ) = ⌊b⌋ := Int.toNat_of_nonneg (by omega)
  have hM_eqR : (M : ℝ) = (⌊b⌋ : ℝ) := by exact_mod_cast hM_eq
  rw [← hM_eq, ← Complex.conj_eq_iff_im]
  have hsub_iff :
      starRingEnd ℂ (zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma) =
          zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma ↔
        zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma -
          starRingEnd ℂ (zakAffineRoot b (-(M : ℤ)) ((M : ℤ) + 1) gamma) = 0 := by
    rw [sub_eq_zero, eq_comm]
  rw [hsub_iff, zakAffineRoot_leftBoundary_sub_conj b hM_pos hgamma, boundaryPolyQ_zakOmega_eq]
  set ω : ℂ := zakOmega gamma
  have hω0 : ω ≠ 0 := zakOmega_ne_zero gamma
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma)
  have hD : zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω ≠ 0 :=
    zakDenom_leftBoundary_ne_zero (by omega) hgamma
  have hDbar : starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hD
  have hdenom :
      ω ^ (2 * M + 1) * (ω - 1) * zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω *
          starRingEnd ℂ (zakDenom (-(M : ℤ)) ((M : ℤ) + 1) ω) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hω0) hω1) hD) hDbar
  rw [div_eq_zero_iff, or_iff_left hdenom]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, pow_eq_zero_iff', hω0, hω1, ne_eq,
    false_and, or_false]
  rw [sub_eq_zero, sub_eq_zero, Complex.ofReal_eq_zero]
  have hpowM : ω ^ M = ω ^ (M : ℤ) := (zpow_natCast ω M).symm
  have hpowM1 : ω ^ (M + 1) = ω ^ ((M : ℤ) + 1) := by
    rw [← zpow_natCast ω (M + 1), Nat.cast_add, Nat.cast_one]
  rw [hpowM, hpowM1]
  have ht : b - (M : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    rw [hM_eqR, Set.mem_Ico]
    exact ⟨sub_nonneg.mpr (Int.floor_le b), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one b)⟩
  constructor
  · rintro ((h1 | h2) | h3)
    · exact Or.inl h1
    · exact Or.inr h2
    · by_cases h1 : ω ^ (M : ℤ) = 1
      · exact Or.inl h1
      · exact absurd h3 (mul_dirichlet_add_diffKernelG_pos_of_mem_Ico hM_pos ht hgamma h1).ne'
  · rintro (h1 | h2)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)

/-- Equivalent existential form of `prop:boundary`(a): `zakAffineRoot` equals a real number iff
`ω(γ)^⌊b⌋ = 1` or `ω(γ)^{⌊b⌋ + 1} = 1`. -/
theorem exists_ofReal_eq_zakAffineRoot_leftBoundary_iff {b gamma : ℝ} (hb : 1 < b)
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ x' : ℝ, (x' : ℂ) = zakAffineRoot b (-⌊b⌋) (⌊b⌋ + 1) gamma) ↔
      zakOmega gamma ^ ⌊b⌋ = 1 ∨ zakOmega gamma ^ (⌊b⌋ + 1) = 1 := by
  rw [← zakAffineRoot_leftBoundary_im_eq_zero_iff hb hgamma]
  constructor
  · rintro ⟨x', hx'⟩; rw [← hx', Complex.ofReal_im]
  · intro him
    exact ⟨(zakAffineRoot b (-⌊b⌋) (⌊b⌋ + 1) gamma).re,
      Complex.ext rfl (by rw [Complex.ofReal_im, him])⟩

/-- **Proposition `prop:boundary`(a), `M`-th root value** (`main.tex:345`): when `ω(γ)^⌊b⌋ = 1`,
`x'(b, -⌊b⌋, ⌊b⌋ + 1, γ) = b - ⌊b⌋`. -/
theorem zakAffineRoot_leftBoundary_of_zpow_floor_eq_one (b : ℝ) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) (hω : zakOmega gamma ^ ⌊b⌋ = 1) :
    zakAffineRoot b (-⌊b⌋) (⌊b⌋ + 1) gamma = ((b - (⌊b⌋ : ℝ) : ℝ) : ℂ) := by
  set ω : ℂ := zakOmega gamma
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma).symm
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma)
  have hneg : ω ^ (-⌊b⌋) = 1 := by rw [zpow_neg, hω, inv_one]
  have hsucc : ω ^ (⌊b⌋ + 1) = ω := by
    rw [zpow_add₀ (zakOmega_ne_zero gamma), hω, one_mul, zpow_one]
  rw [zakAffineRoot_apply, zakDenom_apply]
  change -(ω / (1 - ω)) -
      (((b + (-⌊b⌋ : ℤ) : ℝ) : ℂ) * ω ^ (-⌊b⌋) - ((b - (⌊b⌋ + 1 : ℤ) : ℝ) : ℂ) * ω ^ (⌊b⌋ + 1)) /
        (ω ^ (-⌊b⌋) - 2 + ω ^ (⌊b⌋ + 1)) =
    ((b - (⌊b⌋ : ℝ) : ℝ) : ℂ)
  rw [hneg, hsucc, show (1 : ℂ) - 2 + ω = ω - 1 by ring]
  push_cast
  field_simp [h1ω, hω1]
  ring

/-- **Proposition `prop:boundary`(a), `(M + 1)`-th root value** (`main.tex:345`): when
`ω(γ)^{⌊b⌋ + 1} = 1`, `x'(b, -⌊b⌋, ⌊b⌋ + 1, γ) = 1 - (b - ⌊b⌋)`. -/
theorem zakAffineRoot_leftBoundary_of_zpow_floor_add_one_eq_one (b : ℝ) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) (hω : zakOmega gamma ^ (⌊b⌋ + 1) = 1) :
    zakAffineRoot b (-⌊b⌋) (⌊b⌋ + 1) gamma = ((1 - (b - (⌊b⌋ : ℝ)) : ℝ) : ℂ) := by
  set ω : ℂ := zakOmega gamma
  have hω0 : ω ≠ 0 := zakOmega_ne_zero gamma
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma).symm
  have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (zakOmega_ne_one_of_mem_Ioo hgamma)
  have hneg : ω ^ (-⌊b⌋) = ω := by
    have h1 : ω ^ (-⌊b⌋) = ω ^ (-(⌊b⌋ + 1) + 1) := by congr 1; omega
    rw [h1, zpow_add₀ hω0, zpow_neg, hω, inv_one, one_mul, zpow_one]
  rw [zakAffineRoot_apply, zakDenom_apply]
  change -(ω / (1 - ω)) -
      (((b + (-⌊b⌋ : ℤ) : ℝ) : ℂ) * ω ^ (-⌊b⌋) - ((b - (⌊b⌋ + 1 : ℤ) : ℝ) : ℂ) * ω ^ (⌊b⌋ + 1)) /
        (ω ^ (-⌊b⌋) - 2 + ω ^ (⌊b⌋ + 1)) =
    ((1 - (b - (⌊b⌋ : ℝ)) : ℝ) : ℂ)
  rw [hneg, hω, show ω - 2 + 1 = ω - 1 by ring]
  push_cast
  field_simp [h1ω, hω1]
  ring

/-- **Proposition `prop:boundary`(a), genuine zero characterization** (`main.tex:343-347`): when
`(ℓ(x), n(x)) = (-⌊b⌋, ⌊b⌋ + 1)` on `[0, 1) × (0, 1)` and `b > 1`, `(Z_{1/b} Q_2)(x, γ) = 0` iff
`(ω^⌊b⌋ = 1 ∧ x = b - ⌊b⌋) ∨ (ω^{⌊b⌋ + 1} = 1 ∧ x = 1 - (b - ⌊b⌋))`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_leftBoundary_iff {b x gamma : ℝ}
    (hb : 1 < b) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1)
    (hl : ellIdx b x = -⌊b⌋) (hn : nIdx b x = ⌊b⌋ + 1) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      (zakOmega gamma ^ ⌊b⌋ = 1 ∧ x = b - (⌊b⌋ : ℝ)) ∨
        (zakOmega gamma ^ (⌊b⌋ + 1) = 1 ∧ x = 1 - (b - (⌊b⌋ : ℝ))) := by
  have hM : 1 ≤ ⌊b⌋ := Int.le_floor.mpr (by exact_mod_cast hb.le)
  have hden : zakDenom (ellIdx b x) (nIdx b x) (zakOmega gamma) ≠ 0 := by
    rw [hl, hn]; exact zakDenom_leftBoundary_ne_zero hM hgamma
  rw [zakParam_cardinalBSplineTwo_eq_zero_iff_eq_zakAffineRoot hb hx hgamma hden, hl, hn]
  constructor
  · intro hx_eq
    have hroots := (exists_ofReal_eq_zakAffineRoot_leftBoundary_iff hb hgamma).mp ⟨x, hx_eq⟩
    rcases hroots with h1 | h2
    · rw [zakAffineRoot_leftBoundary_of_zpow_floor_eq_one b hgamma h1] at hx_eq
      exact Or.inl ⟨h1, Complex.ofReal_injective hx_eq⟩
    · rw [zakAffineRoot_leftBoundary_of_zpow_floor_add_one_eq_one b hgamma h2] at hx_eq
      exact Or.inr ⟨h2, Complex.ofReal_injective hx_eq⟩
  · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
    · exact (zakAffineRoot_leftBoundary_of_zpow_floor_eq_one b hgamma h1).symm
    · exact (zakAffineRoot_leftBoundary_of_zpow_floor_add_one_eq_one b hgamma h2).symm

/-- **Proposition `prop:boundary`(a)** specialized to `x ∈ leftBoundaryRegion b = I_ε^-`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_on_leftBoundary_iff {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ leftBoundaryRegion b) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      (zakOmega gamma ^ ⌊b⌋ = 1 ∧ x = b - (⌊b⌋ : ℝ)) ∨
        (zakOmega gamma ^ (⌊b⌋ + 1) = 1 ∧ x = 1 - (b - (⌊b⌋ : ℝ))) := by
  obtain ⟨hl, hn⟩ := ellIdx_nIdx_eq_on_leftBoundaryRegion hx
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [mem_leftBoundaryRegion_iff] at hx
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith [Gabor.abs_signedFract_le b])⟩
  exact zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_leftBoundary_iff hb hxIco hgamma hl hn

/-- **Proposition `prop:boundary`(b), reality criterion** (`main.tex:349`): for all `b > 1`
(including integer `b`) and `γ ∈ (0, 1)`, `x'(b, -(⌊b⌋ + 1), ⌊b⌋, γ)` is real if and only if
`ω(γ)^⌊b⌋ = 1` or `ω(γ)^{⌊b⌋ + 1} = 1`. -/
theorem zakAffineRoot_rightBoundary_im_eq_zero_iff {b gamma : ℝ} (hb : 1 < b)
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    (zakAffineRoot b (-(⌊b⌋ + 1)) ⌊b⌋ gamma).im = 0 ↔
      zakOmega gamma ^ ⌊b⌋ = 1 ∨ zakOmega gamma ^ (⌊b⌋ + 1) = 1 := by
  rw [zakAffineRoot_rightBoundary_eq_one_sub_conj b ⌊b⌋ (zakOmega_ne_one_of_mem_Ioo hgamma)]
  simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, sub_neg_eq_add, zero_add]
  exact zakAffineRoot_leftBoundary_im_eq_zero_iff hb hgamma

/-- Equivalent existential form of `prop:boundary`(b): `zakAffineRoot` equals a real number iff
`ω(γ)^⌊b⌋ = 1` or `ω(γ)^{⌊b⌋ + 1} = 1`. -/
theorem exists_ofReal_eq_zakAffineRoot_rightBoundary_iff {b gamma : ℝ} (hb : 1 < b)
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ x' : ℝ, (x' : ℂ) = zakAffineRoot b (-(⌊b⌋ + 1)) ⌊b⌋ gamma) ↔
      zakOmega gamma ^ ⌊b⌋ = 1 ∨ zakOmega gamma ^ (⌊b⌋ + 1) = 1 := by
  rw [← zakAffineRoot_rightBoundary_im_eq_zero_iff hb hgamma]
  constructor
  · rintro ⟨x', hx'⟩; rw [← hx', Complex.ofReal_im]
  · intro him
    exact ⟨(zakAffineRoot b (-(⌊b⌋ + 1)) ⌊b⌋ gamma).re,
      Complex.ext rfl (by rw [Complex.ofReal_im, him])⟩

/-- **Proposition `prop:boundary`(b), `M`-th root value** (`main.tex:351`): when `ω(γ)^⌊b⌋ = 1`,
`x'(b, -(⌊b⌋ + 1), ⌊b⌋, γ) = 1 - (b - ⌊b⌋)`. -/
theorem zakAffineRoot_rightBoundary_of_zpow_floor_eq_one (b : ℝ) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) (hω : zakOmega gamma ^ ⌊b⌋ = 1) :
    zakAffineRoot b (-(⌊b⌋ + 1)) ⌊b⌋ gamma = ((1 - (b - (⌊b⌋ : ℝ)) : ℝ) : ℂ) := by
  rw [zakAffineRoot_rightBoundary_eq_one_sub_conj b ⌊b⌋ (zakOmega_ne_one_of_mem_Ioo hgamma),
    zakAffineRoot_leftBoundary_of_zpow_floor_eq_one b hgamma hω, Complex.conj_ofReal]
  push_cast; ring

/-- **Proposition `prop:boundary`(b), `(M + 1)`-th root value** (`main.tex:351`): when
`ω(γ)^{⌊b⌋ + 1} = 1`, `x'(b, -(⌊b⌋ + 1), ⌊b⌋, γ) = b - ⌊b⌋`. -/
theorem zakAffineRoot_rightBoundary_of_zpow_floor_add_one_eq_one (b : ℝ) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) (hω : zakOmega gamma ^ (⌊b⌋ + 1) = 1) :
    zakAffineRoot b (-(⌊b⌋ + 1)) ⌊b⌋ gamma = ((b - (⌊b⌋ : ℝ) : ℝ) : ℂ) := by
  rw [zakAffineRoot_rightBoundary_eq_one_sub_conj b ⌊b⌋ (zakOmega_ne_one_of_mem_Ioo hgamma),
    zakAffineRoot_leftBoundary_of_zpow_floor_add_one_eq_one b hgamma hω, Complex.conj_ofReal]
  push_cast; ring

/-- **Proposition `prop:boundary`(b), genuine zero characterization** (`main.tex:349-353`): when
`(ℓ(x), n(x)) = (-(⌊b⌋ + 1), ⌊b⌋)` on `[0, 1) × (0, 1)` and `b > 1`, `(Z_{1/b} Q_2)(x, γ) = 0` iff
`(ω^⌊b⌋ = 1 ∧ x = 1 - (b - ⌊b⌋)) ∨ (ω^{⌊b⌋ + 1} = 1 ∧ x = b - ⌊b⌋)`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_rightBoundary_iff {b x gamma : ℝ}
    (hb : 1 < b) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1)
    (hl : ellIdx b x = -(⌊b⌋ + 1)) (hn : nIdx b x = ⌊b⌋) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      (zakOmega gamma ^ ⌊b⌋ = 1 ∧ x = 1 - (b - (⌊b⌋ : ℝ))) ∨
        (zakOmega gamma ^ (⌊b⌋ + 1) = 1 ∧ x = b - (⌊b⌋ : ℝ)) := by
  have hM : 1 ≤ ⌊b⌋ := Int.le_floor.mpr (by exact_mod_cast hb.le)
  have hden : zakDenom (ellIdx b x) (nIdx b x) (zakOmega gamma) ≠ 0 := by
    rw [hl, hn]; exact zakDenom_rightBoundary_ne_zero hM hgamma
  rw [zakParam_cardinalBSplineTwo_eq_zero_iff_eq_zakAffineRoot hb hx hgamma hden, hl, hn]
  constructor
  · intro hx_eq
    have hroots := (exists_ofReal_eq_zakAffineRoot_rightBoundary_iff hb hgamma).mp ⟨x, hx_eq⟩
    rcases hroots with h1 | h2
    · rw [zakAffineRoot_rightBoundary_of_zpow_floor_eq_one b hgamma h1] at hx_eq
      exact Or.inl ⟨h1, Complex.ofReal_injective hx_eq⟩
    · rw [zakAffineRoot_rightBoundary_of_zpow_floor_add_one_eq_one b hgamma h2] at hx_eq
      exact Or.inr ⟨h2, Complex.ofReal_injective hx_eq⟩
  · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
    · exact (zakAffineRoot_rightBoundary_of_zpow_floor_eq_one b hgamma h1).symm
    · exact (zakAffineRoot_rightBoundary_of_zpow_floor_add_one_eq_one b hgamma h2).symm

/-- **Proposition `prop:boundary`(b)** specialized to `x ∈ rightBoundaryRegion b = I_ε^+`. -/
theorem zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary_iff {b x gamma : ℝ} (hb : 1 < b)
    (hx : x ∈ rightBoundaryRegion b) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakParamCardinalBSplineTwo b x gamma = 0 ↔
      (zakOmega gamma ^ ⌊b⌋ = 1 ∧ x = 1 - (b - (⌊b⌋ : ℝ))) ∨
        (zakOmega gamma ^ (⌊b⌋ + 1) = 1 ∧ x = b - (⌊b⌋ : ℝ)) := by
  obtain ⟨hl, hn⟩ := ellIdx_nIdx_eq_on_rightBoundaryRegion hx
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [mem_rightBoundaryRegion_iff] at hx
    exact ⟨le_trans (by linarith [Gabor.abs_signedFract_le b]) hx.1, hx.2⟩
  exact zakParam_cardinalBSplineTwo_eq_zero_of_ellIdx_nIdx_rightBoundary_iff hb hxIco hgamma hl hn

/-! ### 4. Half-integer boundary corollary (`cor:zerosZak12`) -/

private lemma zakOmega_zpow_eq_one_iff_not_dvd_of_mem_Ioo {m : ℤ} (hm : m ≠ 0) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakOmega gamma ^ m = 1 ↔ ∃ k : ℤ, ¬ (m ∣ k) ∧ gamma = (k : ℝ) / (m : ℝ) := by
  rw [zakOmega_zpow_eq_one_iff hm]
  constructor
  · rintro ⟨k, hγ⟩
    refine ⟨k, ?_, hγ⟩
    intro ⟨q, hq⟩
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hγq : gamma = (q : ℝ) := by
      have hqR : (k : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
      rw [hγ, hqR, mul_div_cancel_left₀ _ hmR]
    have hq0 : 0 < q := by exact_mod_cast (hγq ▸ hgamma.1)
    have hq1 : q < 1 := by exact_mod_cast (hγq ▸ hgamma.2)
    omega
  · rintro ⟨k, _, hγ⟩
    exact ⟨k, hγ⟩

/-- **Corollary `cor:zerosZak12`** (`main.tex:399-408`): for `b ≥ 3 / 2` with
`Gabor.signedFract b = -1 / 2` and `γ ∈ (0, 1)`, `(Z_{1/b} Q_2)(1/2, γ) = 0` if and only if
`γ = k / (N - 1)` with `N - 1 ∤ k` or `γ = k / N` with `N ∤ k`, where `N = Gabor.roundInt b`. -/
theorem zakParam_cardinalBSplineTwo_half_eq_zero_iff {b gamma : ℝ} (hb : 3 / 2 ≤ b)
    (hε : Gabor.signedFract b = -(1 / 2 : ℝ)) (hgamma : gamma ∈ Set.Ioo (0 : ℝ) 1) :
    zakParamCardinalBSplineTwo b (1 / 2) gamma = 0 ↔
      (∃ k : ℤ, ¬ ((Gabor.roundInt b - 1) ∣ k) ∧
          gamma = (k : ℝ) / ((Gabor.roundInt b : ℝ) - 1)) ∨
        (∃ k : ℤ, ¬ (Gabor.roundInt b ∣ k) ∧
          gamma = (k : ℝ) / (Gabor.roundInt b : ℝ)) := by
  have hb_gt1 : 1 < b := by linarith
  have hN_ge : 2 ≤ Gabor.roundInt b := by
    rw [Gabor.roundInt_apply, Int.le_floor]; push_cast; linarith
  have hb_eq : b = (Gabor.roundInt b : ℝ) - 1 / 2 := by
    have h := (Gabor.roundInt_add_signedFract b).symm
    linarith
  have hfl : ⌊b⌋ = Gabor.roundInt b - 1 := by
    refine Int.floor_eq_iff.mpr ?_
    push_cast; constructor <;> linarith
  have hfrac : b - (⌊b⌋ : ℝ) = 1 / 2 := by
    rw [hfl]; push_cast; linarith
  have hhalf_mem : (1 / 2 : ℝ) ∈ rightBoundaryRegion b := by
    rw [mem_rightBoundaryRegion_iff, hε]
    norm_num
  rw [zakParam_cardinalBSplineTwo_eq_zero_on_rightBoundary_iff hb_gt1 hhalf_mem hgamma, hfrac,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, and_iff_left rfl, and_iff_left rfl, hfl,
    sub_add_cancel,
    zakOmega_zpow_eq_one_iff_not_dvd_of_mem_Ioo (by omega : Gabor.roundInt b - 1 ≠ 0) hgamma,
    zakOmega_zpow_eq_one_iff_not_dvd_of_mem_Ioo (by omega : Gabor.roundInt b ≠ 0) hgamma]
  simp only [Int.cast_sub, Int.cast_one]

end Papers.arxiv_2609_00481
