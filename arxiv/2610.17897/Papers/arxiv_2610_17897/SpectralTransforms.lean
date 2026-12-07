module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueying Lou, Youle Xu, Qichun Wang, "The
   Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116", arXiv:2610.17897 (v2),
   https://arxiv.org/abs/2610.17897v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Autocorrelation
public import Papers.arxiv_2610_17897.BoolFunBasics

/-!
# Spectral Preliminaries: Fourier–Hadamard, Walsh Transform, Balancedness, and Bent Functions

This module bridges the paper's spectral definitions (Section 2, lines 86–116) to the canonical
shared Boolean-function spectral theory in `PaperLib.Analysis.BooleanFunction.Autocorrelation`:

* `BooleanFunction.zmod2Sign`, `BooleanFunction.zmodFourier`, `BooleanFunction.zmodWalshTransform`,
* `BooleanFunction.IsZModBalanced`, `BooleanFunction.IsResilient`, and `BooleanFunction.IsZModBent`.

## Main declarations

* `Papers.arxiv_2610_17897.zmod2SignInt`, `Papers.arxiv_2610_17897.fourierHadamardReal`,
  `Papers.arxiv_2610_17897.innerProdReal`, `Papers.arxiv_2610_17897.fourierHadamard`,
  `Papers.arxiv_2610_17897.innerProdInt`, `Papers.arxiv_2610_17897.walshTransform`.
* `Papers.arxiv_2610_17897.fourierHadamardReal_fourierHadamardReal`,
  `Papers.arxiv_2610_17897.innerProdReal_fourierHadamardReal_left`,
  `Papers.arxiv_2610_17897.sum_fourierHadamardReal_sq`,
  `Papers.arxiv_2610_17897.errata_fourierHadamardReal_not_int_valued`.
* `Papers.arxiv_2610_17897.fourierHadamard_fourierHadamard`,
  `Papers.arxiv_2610_17897.innerProdInt_fourierHadamard_left`,
  `Papers.arxiv_2610_17897.sum_fourierHadamard_sq`,
  `Papers.arxiv_2610_17897.sum_walshTransform_sq`.
* `Papers.arxiv_2610_17897.isZModBalanced_iff_walshTransform_zero`,
  `Papers.arxiv_2610_17897.isZModBalanced_iff_hammingNorm`,
  `Papers.arxiv_2610_17897.isResilient_iff_walshTransform`,
  `Papers.arxiv_2610_17897.isZModBent_iff_walshTransform_sq`,
  `Papers.arxiv_2610_17897.maxAbsWalsh`,
  `Papers.arxiv_2610_17897.two_mul_reedMullerNonlinearity_add_maxAbsWalsh`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_eq_two_pow_sub_half_maxAbsWalsh`,
  `Papers.arxiv_2610_17897.two_pow_le_maxAbsWalsh_sq`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_of_even`,
  `Papers.arxiv_2610_17897.isZModBent_two_mul_iff_reedMullerNonlinearity_eq`,
  `Papers.arxiv_2610_17897.reedMullerCoveringRadius_one_two_mul_eq`.

## Source correspondence

* Section 1 (lines 40, 50–51) and Section 2 ("Preliminaries", lines 86–116) of
  `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

* Section 2, line 106 of
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`
  states that for a real function $f$ on $\mathbb{F}_2^n$, the Fourier–Hadamard transform $H_n f$ is
  an integer-valued function. This is false for general real-valued $f$ (witnessed by
  `errata_fourierHadamardReal_not_int_valued`); see `README.md#formalization-notes`. We formalize
  both the real-valued
  `fourierHadamardReal` (matching the formula for real $f$) and its integer specialization
  `fourierHadamard` for integer-valued $F : \mathbb{F}_2^n \to \mathbb{Z}$.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Integer sign character $(-1)^z$ and bridge to `BooleanFunction.zmod2Sign` -/

/-- The additive sign character $z \mapsto (-1)^z$ from $\mathbb{F}_2$ to $\mathbb{Z}$, sending
$0 \mapsto 1$ and $1 \mapsto -1$. -/
def zmod2SignInt (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- Definitional formula for `zmod2SignInt`. -/
theorem zmod2SignInt_def (z : ZMod 2) : zmod2SignInt z = if z = 0 then 1 else -1 := by rfl

/-- `zmod2SignInt 0 = 1`. -/
@[simp] theorem zmod2SignInt_zero : zmod2SignInt 0 = 1 := by rfl

/-- `zmod2SignInt 1 = -1`. -/
@[simp] theorem zmod2SignInt_one : zmod2SignInt 1 = -1 := by rfl

/-- `zmod2SignInt` converts addition in `ZMod 2` into multiplication in `ℤ`. -/
theorem zmod2SignInt_add (a b : ZMod 2) :
    zmod2SignInt (a + b) = zmod2SignInt a * zmod2SignInt b := by
  fin_cases a <;> fin_cases b <;> decide

/-- The square of `zmod2SignInt a` is always `1`. -/
@[simp] theorem zmod2SignInt_sq (a : ZMod 2) : zmod2SignInt a ^ 2 = 1 := by
  fin_cases a <;> decide

/-- Multiplying `zmod2SignInt a` by itself yields `1`. -/
@[simp] theorem zmod2SignInt_mul_self (a : ZMod 2) : zmod2SignInt a * zmod2SignInt a = 1 := by
  fin_cases a <;> decide

/-- The absolute value of `zmod2SignInt a` is always `1`. -/
@[simp] theorem abs_zmod2SignInt (a : ZMod 2) : |zmod2SignInt a| = 1 := by
  fin_cases a <;> decide

/-- Linear representation `zmod2SignInt a = 1 - 2 * (a.val : ℤ)` for `a : ZMod 2`. -/
theorem zmod2SignInt_eq_one_sub_two_mul_val (a : ZMod 2) :
    zmod2SignInt a = 1 - 2 * (a.val : ℤ) := by
  fin_cases a <;> decide

/-- Coercion from `zmod2SignInt` (`ℤ`) to `BooleanFunction.zmod2Sign` (`ℝ`). -/
@[simp] theorem coe_zmod2SignInt (a : ZMod 2) :
    (zmod2SignInt a : ℝ) = BooleanFunction.zmod2Sign a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Multiplicative homomorphism over a `Finset` for `zmod2SignInt`. -/
theorem zmod2SignInt_sum {α : Type*} (T : Finset α) (g : α → ZMod 2) :
    zmod2SignInt (∑ i ∈ T, g i) = ∏ i ∈ T, zmod2SignInt (g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, zmod2SignInt_add, ih, Finset.prod_insert ha]

/-! ### 2. Real-valued Fourier–Hadamard transform and erratum on Section 2, line 106 -/

/-- The real-valued Fourier–Hadamard transform
$(H_n F)(\omega) = \sum_{x \in \mathbb{F}_2^n} F(x)(-1)^{\omega \cdot x}$ of a real function
$F : \mathbb{F}_2^n \to \mathbb{R}$. -/
def fourierHadamardReal (n : ℕ) (F : (Fin n → ZMod 2) → ℝ) (ω : Fin n → ZMod 2) : ℝ :=
  ∑ x : Fin n → ZMod 2, F x * BooleanFunction.zmod2Sign (dotProduct ω x)

/-- Definitional formula for `fourierHadamardReal`. -/
theorem fourierHadamardReal_def (n : ℕ) (F : (Fin n → ZMod 2) → ℝ) (ω : Fin n → ZMod 2) :
    fourierHadamardReal n F ω =
      ∑ x : Fin n → ZMod 2, F x * BooleanFunction.zmod2Sign (dotProduct ω x) := by rfl

/-- The standard Euclidean inner product $(F_1, F_2) = \sum_{x \in \mathbb{F}_2^n} F_1(x) F_2(x)$
on real-valued functions $\mathbb{F}_2^n \to \mathbb{R}$. -/
def innerProdReal {n : ℕ} (F₁ F₂ : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ x : Fin n → ZMod 2, F₁ x * F₂ x

/-- Definitional formula for `innerProdReal`. -/
theorem innerProdReal_def {n : ℕ} (F₁ F₂ : (Fin n → ZMod 2) → ℝ) :
    innerProdReal F₁ F₂ = ∑ x : Fin n → ZMod 2, F₁ x * F₂ x := by rfl

/-- Scaling relation `fourierHadamardReal n F ω = 2^n * BooleanFunction.zmodFourier F ω`. -/
theorem fourierHadamardReal_eq_two_pow_mul_zmodFourier (n : ℕ) (F : (Fin n → ZMod 2) → ℝ)
    (ω : Fin n → ZMod 2) :
    fourierHadamardReal n F ω = (2 : ℝ) ^ n * BooleanFunction.zmodFourier F ω := by
  rw [fourierHadamardReal_def, BooleanFunction.zmodFourier_apply, Fintype.card_fin]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  convert Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset (Fin n → ZMod 2))) ↦
    congrArg (F x * BooleanFunction.zmod2Sign ·) (dotProduct_comm ω x)

/-- **Real Fourier–Hadamard involution ($H_n^2 = 2^n I$)**: derived from
`BooleanFunction.zmodFourier_inversion`. -/
theorem fourierHadamardReal_fourierHadamardReal (n : ℕ) (F : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) :
    fourierHadamardReal n (fourierHadamardReal n F) x = (2 : ℝ) ^ n * F x := by
  have hfun : fourierHadamardReal n F = fun ω ↦ (2 : ℝ) ^ n * BooleanFunction.zmodFourier F ω :=
    funext (fourierHadamardReal_eq_two_pow_mul_zmodFourier n F)
  rw [fourierHadamardReal_def, hfun]
  have hsum :
      (∑ ω : Fin n → ZMod 2,
        ((2 : ℝ) ^ n * BooleanFunction.zmodFourier F ω) *
          BooleanFunction.zmod2Sign (dotProduct x ω)) =
      (2 : ℝ) ^ n * ∑ ω : Fin n → ZMod 2,
        BooleanFunction.zmodFourier F ω * BooleanFunction.zmod2Sign (dotProduct x ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    ring
  rw [hsum]
  congr 1
  convert BooleanFunction.zmodFourier_inversion F x

/-- Self-adjointness of `fourierHadamardReal`: $(H_n F_1, F_2) = (F_1, H_n F_2)$. -/
theorem innerProdReal_fourierHadamardReal_left {n : ℕ} (F₁ F₂ : (Fin n → ZMod 2) → ℝ) :
    innerProdReal (fourierHadamardReal n F₁) F₂ =
      innerProdReal F₁ (fourierHadamardReal n F₂) := by
  simp only [innerProdReal_def, fourierHadamardReal_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [dotProduct_comm ω x]; ring

/-- **Parseval's identity for `fourierHadamardReal`**: derived from
`BooleanFunction.sum_zmodFourier_mul`. -/
theorem sum_fourierHadamardReal_sq (n : ℕ) (F : (Fin n → ZMod 2) → ℝ) :
    (∑ ω : Fin n → ZMod 2, fourierHadamardReal n F ω ^ 2) =
      (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, F x ^ 2 := by
  simp_rw [fourierHadamardReal_eq_two_pow_mul_zmodFourier, mul_pow, ← Finset.mul_sum, sq]
  have hparseval :
      (∑ ω : Fin n → ZMod 2, BooleanFunction.zmodFourier F ω * BooleanFunction.zmodFourier F ω) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, F x * F x := by
    have h := BooleanFunction.sum_zmodFourier_mul F F
    rw [Fintype.card_fin] at h
    convert h
  rw [hparseval]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc
    ((2 : ℝ) ^ n * (2 : ℝ) ^ n) *
        (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod 2, F x * F x)
      = (2 : ℝ) ^ n * (((2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹) * ∑ x : Fin n → ZMod 2, F x * F x) := by
        ring
    _ = (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, F x * F x := by
        rw [mul_inv_cancel₀ hne, one_mul]

/-- **Erratum 2 (Section 2, line 106)**: for a general real function $F : \mathbb{F}_2^n \to
\mathbb{R}$, $(H_n F)(\omega)$ is not necessarily integer-valued. Witnessed at $n = 1$,
$\omega = 0$, and $F(x) = \tfrac{1}{2}$ on $x = 0$ and $0$ otherwise, giving $(H_1 F)(0) =
\tfrac{1}{2} \notin \mathbb{Z}$. -/
theorem errata_fourierHadamardReal_not_int_valued :
    ∃ (F : (Fin 1 → ZMod 2) → ℝ) (ω : Fin 1 → ZMod 2),
      ¬ ∃ k : ℤ, fourierHadamardReal 1 F ω = (k : ℝ) := by
  refine ⟨fun x ↦ if x = 0 then (1 / 2 : ℝ) else 0, 0, ?_⟩
  have hval :
      fourierHadamardReal 1 (fun x ↦ if x = 0 then (1 / 2 : ℝ) else 0) 0 = (1 / 2 : ℝ) := by
    rw [fourierHadamardReal_def, Fintype.sum_eq_single (0 : Fin 1 → ZMod 2)]
    · simp [BooleanFunction.zmod2Sign_zero]
    · intro x hx; simp [hx]
  rintro ⟨k, hk⟩
  rw [hval] at hk
  have h2k : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hk_eq : 2 * k = 1 := Int.cast_injective h2k
  omega

/-! ### 3. Integer Fourier–Hadamard, Walsh transform, and character orthogonality -/

/-- The integer-valued Fourier–Hadamard transform
$(H_n F)(\omega) = \sum_{x \in \mathbb{F}_2^n} F(x)(-1)^{\omega \cdot x}$ of an integer-valued
function $F : \mathbb{F}_2^n \to \mathbb{Z}$. -/
def fourierHadamard (n : ℕ) (F : (Fin n → ZMod 2) → ℤ) (ω : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, F x * zmod2SignInt (dotProduct ω x)

/-- Definitional formula for `fourierHadamard`. -/
theorem fourierHadamard_def (n : ℕ) (F : (Fin n → ZMod 2) → ℤ) (ω : Fin n → ZMod 2) :
    fourierHadamard n F ω = ∑ x : Fin n → ZMod 2, F x * zmod2SignInt (dotProduct ω x) := by rfl

/-- The standard Euclidean inner product $(F_1, F_2) = \sum_{x \in \mathbb{F}_2^n} F_1(x) F_2(x)$
on integer-valued functions $\mathbb{F}_2^n \to \mathbb{Z}$. -/
def innerProdInt {n : ℕ} (F₁ F₂ : (Fin n → ZMod 2) → ℤ) : ℤ :=
  ∑ x : Fin n → ZMod 2, F₁ x * F₂ x

/-- Definitional formula for `innerProdInt`. -/
theorem innerProdInt_def {n : ℕ} (F₁ F₂ : (Fin n → ZMod 2) → ℤ) :
    innerProdInt F₁ F₂ = ∑ x : Fin n → ZMod 2, F₁ x * F₂ x := by rfl

/-- Cast of `fourierHadamard` to `fourierHadamardReal`. -/
theorem coe_fourierHadamard (n : ℕ) (F : (Fin n → ZMod 2) → ℤ) (ω : Fin n → ZMod 2) :
    (fourierHadamard n F ω : ℝ) = fourierHadamardReal n (fun x ↦ (F x : ℝ)) ω := by
  rw [fourierHadamard_def, fourierHadamardReal_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Int.cast_mul, coe_zmod2SignInt]

/-- **Fourier–Hadamard involution ($H_n^2 = 2^n I$)** on integer-valued functions. -/
theorem fourierHadamard_fourierHadamard {n : ℕ} (F : (Fin n → ZMod 2) → ℤ)
    (x : Fin n → ZMod 2) :
    fourierHadamard n (fourierHadamard n F) x = (2 : ℤ) ^ n * F x := by
  have hreal := fourierHadamardReal_fourierHadamardReal n (fun y ↦ (F y : ℝ)) x
  have hL : (fourierHadamard n (fourierHadamard n F) x : ℝ) =
      fourierHadamardReal n (fourierHadamardReal n (fun y ↦ (F y : ℝ))) x := by
    rw [coe_fourierHadamard]
    congr 1
    ext ω
    exact coe_fourierHadamard n F ω
  have hcast : ((fourierHadamard n (fourierHadamard n F) x : ℤ) : ℝ) =
      (((2 : ℤ) ^ n * F x : ℤ) : ℝ) := by
    rw [hL, hreal]
    push_cast
    rfl
  exact Int.cast_injective hcast

/-- Self-adjointness of `fourierHadamard`: $(H_n F_1, F_2) = (F_1, H_n F_2)$. -/
theorem innerProdInt_fourierHadamard_left {n : ℕ} (F₁ F₂ : (Fin n → ZMod 2) → ℤ) :
    innerProdInt (fourierHadamard n F₁) F₂ = innerProdInt F₁ (fourierHadamard n F₂) := by
  simp only [innerProdInt_def, fourierHadamard_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [dotProduct_comm ω x]; ring

/-- **Parseval's identity for `fourierHadamard`**:
$\sum_{\omega \in \mathbb{F}_2^n} (H_n F)(\omega)^2 = 2^n \sum_{x \in \mathbb{F}_2^n} F(x)^2$. -/
theorem sum_fourierHadamard_sq {n : ℕ} (F : (Fin n → ZMod 2) → ℤ) :
    (∑ ω : Fin n → ZMod 2, fourierHadamard n F ω ^ 2) =
      (2 : ℤ) ^ n * ∑ x : Fin n → ZMod 2, F x ^ 2 := by
  have h1 : (∑ ω : Fin n → ZMod 2, fourierHadamard n F ω ^ 2) =
      innerProdInt (fourierHadamard n F) (fourierHadamard n F) := by
    simp [innerProdInt_def, sq]
  rw [h1, innerProdInt_fourierHadamard_left, innerProdInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fourierHadamard_fourierHadamard, sq]; ring

/-- **Character orthogonality on $\mathbb{F}_2^n$**:
$\sum_{x \in \mathbb{F}_2^n} (-1)^{\omega \cdot x}$ equals $2^n$ if $\omega = 0$ and $0$ if
$\omega \neq 0$. -/
theorem sum_zmod2SignInt_dotProduct {n : ℕ} (ω : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2SignInt (dotProduct ω x)) =
      if ω = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hω : ω = 0
  · subst hω; simp [Finset.card_univ]
  · rw [ite_eq_right hω]
    have hreal : ((∑ x : Fin n → ZMod 2, zmod2SignInt (dotProduct ω x) : ℤ) : ℝ) =
        ∑ x : Fin n → ZMod 2,
          BooleanFunction.zmod2Sign (BooleanFunction.dotProductDualEquiv n ω x) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [coe_zmod2SignInt, BooleanFunction.dotProductDualEquiv_apply]
    have hne : BooleanFunction.dotProductDualEquiv n ω ≠ 0 := by
      intro h0
      exact hω ((BooleanFunction.dotProductDualEquiv n).injective (h0.trans (map_zero _).symm))
    rw [BooleanFunction.sum_zmod2Sign_eq_zero_of_ne hne] at hreal
    exact Int.cast_injective (hreal.trans Int.cast_zero.symm)

/-- The integer-valued Walsh transform
$W_f(\omega) = \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x) + \omega \cdot x}$ of an $n$-variable
Boolean function $f \in B_n$ at $\omega \in \mathbb{F}_2^n$. -/
def walshTransform {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct ω x)

/-- Definitional formula for `walshTransform`. -/
theorem walshTransform_def {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    walshTransform f ω = ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct ω x) := by rfl

/-- The Walsh transform $W_f(\omega)$ equals the Fourier–Hadamard transform of the sign function
$x \mapsto (-1)^{f(x)}$. -/
theorem walshTransform_eq_fourierHadamard {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    walshTransform f ω = fourierHadamard n (fun x ↦ zmod2SignInt (f x)) ω := by
  rw [walshTransform_def, fourierHadamard_def]
  exact Finset.sum_congr rfl fun x _ ↦ zmod2SignInt_add (f x) (dotProduct ω x)

/-- Scaling relation linking `walshTransform` (`ℤ`) and canonical
`BooleanFunction.zmodWalshTransform` (`ℝ`). -/
theorem coe_walshTransform {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    (walshTransform f ω : ℝ) = (2 : ℝ) ^ n * BooleanFunction.zmodWalshTransform f ω := by
  have hfun : (fun x ↦ (zmod2SignInt (f x) : ℝ)) = fun x ↦ BooleanFunction.zmod2Sign (f x) :=
    funext fun x ↦ coe_zmod2SignInt (f x)
  rw [walshTransform_eq_fourierHadamard, coe_fourierHadamard,
    fourierHadamardReal_eq_two_pow_mul_zmodFourier, hfun, BooleanFunction.zmodWalshTransform_apply]

private lemma zmod2SignInt_eq_one_sub_two_ite (a : ZMod 2) :
    zmod2SignInt a = 1 - 2 * (if a = 1 then (1 : ℤ) else 0) := by fin_cases a <;> decide

private lemma sum_zmod2SignInt_eq_two_pow_sub_two_mul_hammingNorm {n : ℕ} (g : BoolFun n) :
    (∑ x : Fin n → ZMod 2, zmod2SignInt (g x)) = (2 : ℤ) ^ n - 2 * (hammingNorm g : ℤ) := by
  simp_rw [zmod2SignInt_eq_one_sub_two_ite]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  congr 1
  · simp
  · congr 1
    rw [← card_boolSupp_eq_hammingNorm, boolSupp_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- Identity connecting $W_f(\omega)$ to the Hamming distance between $f$ and the linear
function $x \mapsto \omega \cdot x$: $W_f(\omega) = 2^n - 2\,d(f, \omega \cdot x)$. -/
theorem walshTransform_eq_two_pow_sub_two_mul_hammingDist {n : ℕ} (f : BoolFun n)
    (ω : Fin n → ZMod 2) :
    walshTransform f ω = (2 : ℤ) ^ n - 2 * (hammingDist f (affineBoolFun ω 0) : ℤ) := by
  rw [walshTransform_def, hammingDist_eq_hammingNorm_add,
    ← sum_zmod2SignInt_eq_two_pow_sub_two_mul_hammingNorm (f + affineBoolFun ω 0)]
  exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- Identity connecting $-W_f(\omega)$ to the Hamming distance between $f$ and the affine function
$x \mapsto \omega \cdot x + 1$: $-W_f(\omega) = 2^n - 2\,d(f, \omega \cdot x + 1)$. -/
theorem neg_walshTransform_eq_two_pow_sub_two_mul_hammingDist {n : ℕ} (f : BoolFun n)
    (ω : Fin n → ZMod 2) :
    -walshTransform f ω = (2 : ℤ) ^ n - 2 * (hammingDist f (affineBoolFun ω 1) : ℤ) := by
  rw [walshTransform_def, hammingDist_eq_hammingNorm_add,
    ← sum_zmod2SignInt_eq_two_pow_sub_two_mul_hammingNorm (f + affineBoolFun ω 1),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : (f + affineBoolFun ω 1) x = (f x + dotProduct ω x) + 1 := by
    simp [add_assoc]
  rw [h1, zmod2SignInt_add (f x + dotProduct ω x) 1, zmod2SignInt_one, mul_neg_one]

/-- At $\omega = 0$, the Walsh transform satisfies $W_f(0) = 2^n - 2\,\mathrm{wt}(f)$. -/
theorem walshTransform_zero_eq {n : ℕ} (f : BoolFun n) :
    walshTransform f 0 = (2 : ℤ) ^ n - 2 * (hammingNorm f : ℤ) := by
  rw [walshTransform_eq_two_pow_sub_two_mul_hammingDist]
  have h0 : affineBoolFun (0 : Fin n → ZMod 2) 0 = 0 := by ext x; simp
  rw [h0, hammingDist_eq_hammingNorm_add, add_zero]

/-- **Parseval's identity for the Walsh transform**:
$\sum_{\omega \in \mathbb{F}_2^n} W_f(\omega)^2 = 2^{2n}$. -/
theorem sum_walshTransform_sq {n : ℕ} (f : BoolFun n) :
    (∑ ω : Fin n → ZMod 2, walshTransform f ω ^ 2) = (2 : ℤ) ^ (2 * n) := by
  simp_rw [walshTransform_eq_fourierHadamard]; rw [sum_fourierHadamard_sq]
  simp_rw [zmod2SignInt_sq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [two_mul, pow_add]

/-! ### 4. Canonical bridges for balancedness, resiliency, bentness, and Walsh peak -/

/-- Canonical balancedness `BooleanFunction.IsZModBalanced f` holds if and only if
`walshTransform f 0 = 0`. -/
theorem isZModBalanced_iff_walshTransform_zero {n : ℕ} (f : BoolFun n) :
    BooleanFunction.IsZModBalanced f ↔ walshTransform f 0 = 0 := by
  rw [BooleanFunction.isZModBalanced_iff]
  have hcoe := coe_walshTransform f 0
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor
  · intro h0
    rw [h0, mul_zero] at hcoe
    exact Int.cast_eq_zero.mp hcoe
  · intro h0
    rw [h0, Int.cast_zero] at hcoe
    exact (mul_eq_zero.mp hcoe.symm).resolve_left hpos

/-- Canonical balancedness `BooleanFunction.IsZModBalanced f` holds if and only if
`2 * hammingNorm f = 2 ^ n`. -/
theorem isZModBalanced_iff_two_mul_hammingNorm {n : ℕ} (f : BoolFun n) :
    BooleanFunction.IsZModBalanced f ↔ 2 * hammingNorm f = 2 ^ n := by
  rw [isZModBalanced_iff_walshTransform_zero, walshTransform_zero_eq]
  have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  omega

/-- For $n \ge 1$, `BooleanFunction.IsZModBalanced f` holds if and only if
$\mathrm{wt}(f) = 2^{n - 1}$. -/
theorem isZModBalanced_iff_hammingNorm {n : ℕ} (hn : 1 ≤ n) (f : BoolFun n) :
    BooleanFunction.IsZModBalanced f ↔ hammingNorm f = 2 ^ (n - 1) := by
  rw [isZModBalanced_iff_two_mul_hammingNorm]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  omega

/-- Canonical resiliency `BooleanFunction.IsResilient t f` holds if and only if
$W_f(\omega) = 0$ for every $\omega \in \mathbb{F}_2^n$ with $\mathrm{wt}(\omega) \le t$. -/
theorem isResilient_iff_walshTransform {n : ℕ} (t : ℕ) (f : BoolFun n) :
    BooleanFunction.IsResilient t f ↔
      ∀ ω : Fin n → ZMod 2, hammingNorm ω ≤ t → walshTransform f ω = 0 := by
  rw [BooleanFunction.isResilient_iff]
  refine forall_congr' fun ω ↦ ?_
  have hnorm : hammingDist ω 0 = hammingNorm ω := by
    rw [hammingDist_zero_right]
  have hcoe := coe_walshTransform f ω
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hnorm]
  constructor
  · intro h hω
    have hz := h hω
    rw [hz, mul_zero] at hcoe
    exact Int.cast_eq_zero.mp hcoe
  · intro h hω
    have hz := h hω
    rw [hz, Int.cast_zero] at hcoe
    exact (mul_eq_zero.mp hcoe.symm).resolve_left hpos

/-- Canonical bentness `BooleanFunction.IsZModBent f` holds if and only if
$W_f(\omega)^2 = 2^n$ for every $\omega \in \mathbb{F}_2^n$. -/
theorem isZModBent_iff_walshTransform_sq {n : ℕ} (f : BoolFun n) :
    BooleanFunction.IsZModBent f ↔
      ∀ ω : Fin n → ZMod 2, walshTransform f ω ^ 2 = (2 : ℤ) ^ n := by
  rw [BooleanFunction.isZModBent_iff]
  simp_rw [Fintype.card_fin]
  refine forall_congr' fun ω ↦ ?_
  have hcoe := coe_walshTransform f ω
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_sq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num)]
    congr 1; push_cast; ring
  have hnorm_sq : ∀ x : ℝ, |x| = (2 : ℝ) ^ (-(n : ℝ) / 2) ↔ x ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    intro x
    rw [← sq_eq_sq₀ (abs_nonneg x) (by positivity), sq_abs, hpow_sq]
  rw [hnorm_sq]
  have hrel : (walshTransform f ω : ℝ) ^ 2 =
      ((2 : ℝ) ^ n) ^ 2 * BooleanFunction.zmodWalshTransform f ω ^ 2 := by
    rw [hcoe, mul_pow]
  have hne : (2 : ℝ) ^ n ≠ 0 := hpos.ne'
  constructor
  · intro hsq
    have hreal : ((walshTransform f ω ^ 2 : ℤ) : ℝ) = (((2 : ℤ) ^ n : ℤ) : ℝ) := by
      push_cast
      rw [hrel, hsq, sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    exact Int.cast_injective hreal
  · intro hsq
    have hreal : ((2 : ℝ) ^ n) ^ 2 * BooleanFunction.zmodWalshTransform f ω ^ 2 =
        (2 : ℝ) ^ n := by
      rw [← hrel]
      exact_mod_cast hsq
    have hne2 : ((2 : ℝ) ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    calc
      BooleanFunction.zmodWalshTransform f ω ^ 2
        = (((2 : ℝ) ^ n) ^ 2)⁻¹ *
            (((2 : ℝ) ^ n) ^ 2 * BooleanFunction.zmodWalshTransform f ω ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
      _ = (((2 : ℝ) ^ n) ^ 2)⁻¹ * (2 : ℝ) ^ n := by rw [hreal]
      _ = ((2 : ℝ) ^ n)⁻¹ := by field_simp

/-- Bent $n$-variable Boolean functions exist only when $n$ is even (re-export of
`BooleanFunction.IsZModBent.even_card`). -/
theorem even_of_isZModBent {n : ℕ} {f : BoolFun n} (hf : BooleanFunction.IsZModBent f) :
    Even n := by
  simpa [Fintype.card_fin] using BooleanFunction.IsZModBent.even_card hf

/-- A $2k$-variable Boolean function $f \in B_{2k}$ is bent if and only if
$|W_f(\omega)| = 2^k$ for all $\omega \in \mathbb{F}_2^{2k}$. -/
theorem isZModBent_two_mul_iff_abs_walshTransform_eq {k : ℕ} (f : BoolFun (2 * k)) :
    BooleanFunction.IsZModBent f ↔
      ∀ ω : Fin (2 * k) → ZMod 2, |walshTransform f ω| = (2 : ℤ) ^ k := by
  rw [isZModBent_iff_walshTransform_sq]
  refine forall_congr' fun ω ↦ ?_
  have hpow : (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
  have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
  rw [hpow, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hnonneg]

/-- No bent $n$-variable Boolean function is balanced. -/
theorem not_isZModBalanced_of_isZModBent {n : ℕ} {f : BoolFun n}
    (hf : BooleanFunction.IsZModBent f) : ¬ BooleanFunction.IsZModBalanced f := by
  rw [isZModBalanced_iff_walshTransform_zero]
  intro h0
  have hsq := (isZModBent_iff_walshTransform_sq f).mp hf 0
  rw [h0] at hsq
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  norm_num at hsq
  omega

/-- The Walsh peak $\max_{\omega \in \mathbb{F}_2^n} |W_f(\omega)|$ of an $n$-variable Boolean
function $f \in B_n$. -/
def maxAbsWalsh {n : ℕ} (f : BoolFun n) : ℕ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    (fun ω : Fin n → ZMod 2 ↦ (walshTransform f ω).natAbs)

/-- Definitional formula for `maxAbsWalsh`. -/
theorem maxAbsWalsh_def {n : ℕ} (f : BoolFun n) :
    maxAbsWalsh f = Finset.sup' Finset.univ Finset.univ_nonempty
      (fun ω : Fin n → ZMod 2 ↦ (walshTransform f ω).natAbs) := by rfl

/-- Pointwise bound: $|W_f(\omega)|_{\mathbb{N}} \le \mathrm{maxAbsWalsh}(f)$. -/
theorem natAbs_walshTransform_le_maxAbsWalsh {n : ℕ} (f : BoolFun n) (ω : Fin n → ZMod 2) :
    (walshTransform f ω).natAbs ≤ maxAbsWalsh f :=
  Finset.le_sup' (fun ω : Fin n → ZMod 2 ↦ (walshTransform f ω).natAbs) (Finset.mem_univ ω)

private lemma two_pow_le_two_mul_hammingDist_add_natAbs_walshTransform {n : ℕ} (f : BoolFun n)
    (ω : Fin n → ZMod 2) (c : ZMod 2) :
    2 ^ n ≤ 2 * hammingDist f (affineBoolFun ω c) + (walshTransform f ω).natAbs := by
  have h0 :
      walshTransform f ω = ((2 ^ n : ℕ) : ℤ) - 2 * (hammingDist f (affineBoolFun ω 0) : ℤ) := by
    simpa using walshTransform_eq_two_pow_sub_two_mul_hammingDist f ω
  have h1 :
      -walshTransform f ω = ((2 ^ n : ℕ) : ℤ) - 2 * (hammingDist f (affineBoolFun ω 1) : ℤ) := by
    simpa using neg_walshTransform_eq_two_pow_sub_two_mul_hammingDist f ω
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> omega

private lemma exists_two_mul_hammingDist_add_natAbs_walshTransform_eq {n : ℕ} (f : BoolFun n)
    (ω : Fin n → ZMod 2) :
    ∃ c : ZMod 2, 2 * hammingDist f (affineBoolFun ω c) + (walshTransform f ω).natAbs = 2 ^ n := by
  have h0 :
      walshTransform f ω = ((2 ^ n : ℕ) : ℤ) - 2 * (hammingDist f (affineBoolFun ω 0) : ℤ) := by
    simpa using walshTransform_eq_two_pow_sub_two_mul_hammingDist f ω
  have h1 :
      -walshTransform f ω = ((2 ^ n : ℕ) : ℤ) - 2 * (hammingDist f (affineBoolFun ω 1) : ℤ) := by
    simpa using neg_walshTransform_eq_two_pow_sub_two_mul_hammingDist f ω
  have hd0 : hammingDist f (affineBoolFun ω 0) ≤ 2 ^ n := by
    rw [hammingDist_eq_hammingNorm_add]; exact hammingNorm_le_two_pow _
  have hd1 : hammingDist f (affineBoolFun ω 1) ≤ 2 ^ n := by
    rw [hammingDist_eq_hammingNorm_add]; exact hammingNorm_le_two_pow _
  by_cases hw : 0 ≤ walshTransform f ω
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

/-- Fundamental identity relating the nonlinearity `ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f`
and the Walsh peak `maxAbsWalsh f`:
$2\,\mathrm{nl}(f) + \max_{\omega} |W_f(\omega)| = 2^n$. -/
theorem two_mul_reedMullerNonlinearity_add_maxAbsWalsh {n : ℕ} (f : BoolFun n) :
    2 * ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f + maxAbsWalsh f = 2 ^ n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ω : Fin n → ZMod 2 ↦ (walshTransform f ω).natAbs)
    obtain ⟨c₀, hc₀⟩ := exists_two_mul_hammingDist_add_natAbs_walshTransform_eq f ω₀
    have hnl := reedMullerNonlinearity_one_le_hammingDist_affineBoolFun f ω₀ c₀
    rw [← maxAbsWalsh_def] at hω₀
    omega
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : (Fin n → ZMod 2) × ZMod 2 ↦ hammingDist f (affineBoolFun p.1 p.2))
    rw [← reedMullerNonlinearity_one_eq_inf_affineBoolFun] at hp
    have hge := two_pow_le_two_mul_hammingDist_add_natAbs_walshTransform f p.1 p.2
    have hle := natAbs_walshTransform_le_maxAbsWalsh f p.1
    omega

/-- For $n \ge 1$, the nonlinearity of $f \in B_n$ satisfies
$\mathrm{nl}(f) = 2^{n - 1} - \frac{1}{2} \max_{\omega \in \mathbb{F}_2^n} |W_f(\omega)|$. -/
theorem reedMullerNonlinearity_eq_two_pow_sub_half_maxAbsWalsh {n : ℕ} (hn : 1 ≤ n)
    (f : BoolFun n) :
    (ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f : ℤ) =
      (2 : ℤ) ^ (n - 1) - (maxAbsWalsh f : ℤ) / 2 := by
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow] at hrel
  have hrel_int :
      2 * (ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f : ℤ) + (maxAbsWalsh f : ℤ) =
        2 * (2 : ℤ) ^ (n - 1) := by
    exact_mod_cast hrel
  omega

/-- Parseval lower bound on the Walsh peak:
$\big(\max_{\omega \in \mathbb{F}_2^n} |W_f(\omega)|\big)^2 \ge 2^n$. -/
theorem two_pow_le_maxAbsWalsh_sq {n : ℕ} (f : BoolFun n) :
    2 ^ n ≤ (maxAbsWalsh f) ^ 2 := by
  have hterm : ∀ ω ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
      walshTransform f ω ^ 2 ≤ ((maxAbsWalsh f : ℤ) ^ 2) := by
    intro ω _
    rw [← Int.natAbs_sq]
    have hle : ((walshTransform f ω).natAbs : ℤ) ≤ (maxAbsWalsh f : ℤ) :=
      Int.ofNat_le.mpr (natAbs_walshTransform_le_maxAbsWalsh f ω)
    exact pow_le_pow_left₀ (Int.natCast_nonneg _) hle 2
  have hsum := Finset.sum_le_sum hterm
  rw [sum_walshTransform_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hsum
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  rw [two_mul, pow_add] at hsum
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hle_int : (2 : ℤ) ^ n ≤ (maxAbsWalsh f : ℤ) ^ 2 := le_of_mul_le_mul_left hsum hpos
  exact_mod_cast hle_int

/-- Upper bound on the nonlinearity of a $2k$-variable Boolean function ($k \ge 1$):
$\mathrm{nl}(f) \le 2^{2k - 1} - 2^{k - 1}$. -/
theorem reedMullerNonlinearity_le_of_even {k : ℕ} (hk : 1 ≤ k) (f : BoolFun (2 * k)) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  have hsq : (2 ^ k) ^ 2 ≤ (maxAbsWalsh f) ^ 2 := by
    rw [← pow_mul, mul_comm k 2]; exact two_pow_le_maxAbsWalsh_sq f
  have hpeak : 2 ^ k ≤ maxAbsWalsh f := (Nat.pow_le_pow_iff_left (by omega)).mp hsq
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  have hpow2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * k by omega), pow_succ']
  have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  omega

/-- For $k \ge 1$, a $2k$-variable Boolean function $f \in B_{2k}$ is bent if and only if it
achieves the maximum nonlinearity $\mathrm{nl}(f) = 2^{2k - 1} - 2^{k - 1}$. -/
theorem isZModBent_two_mul_iff_reedMullerNonlinearity_eq {k : ℕ} (hk : 1 ≤ k)
    (f : BoolFun (2 * k)) :
    BooleanFunction.IsZModBent f ↔
      ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  have hrel := two_mul_reedMullerNonlinearity_add_maxAbsWalsh f
  have hpow2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * k by omega), pow_succ']
  have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hge_2k : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpeak_iff :
      ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔
        maxAbsWalsh f = 2 ^ k := by
    omega
  rw [hpeak_iff]
  constructor
  · intro hf
    rw [maxAbsWalsh_def]
    have hall : ∀ ω : Fin (2 * k) → ZMod 2, (walshTransform f ω).natAbs = 2 ^ k := by
      intro ω
      have habs := (isZModBent_two_mul_iff_abs_walshTransform_eq f).mp hf ω
      rw [← Int.natCast_natAbs] at habs
      exact_mod_cast habs
    simp [hall]
  · intro hmax
    rw [isZModBent_iff_walshTransform_sq]
    have hle : ∀ ω ∈ (Finset.univ : Finset (Fin (2 * k) → ZMod 2)),
        walshTransform f ω ^ 2 ≤ (2 : ℤ) ^ (2 * k) := by
      intro ω _
      rw [← Int.natAbs_sq]
      have hω : (walshTransform f ω).natAbs ≤ 2 ^ k :=
        hmax ▸ natAbs_walshTransform_le_maxAbsWalsh f ω
      have hsq : (walshTransform f ω).natAbs ^ 2 ≤ 2 ^ (2 * k) := by
        calc
          (walshTransform f ω).natAbs ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hω 2
          _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
      exact_mod_cast hsq
    have hsum_eq : (∑ ω : Fin (2 * k) → ZMod 2, walshTransform f ω ^ 2) =
        ∑ _ω : Fin (2 * k) → ZMod 2, (2 : ℤ) ^ (2 * k) := by
      rw [sum_walshTransform_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add, ← two_mul]
    intro ω
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq ω (Finset.mem_univ ω)

/-- For $k \ge 1$, the covering radius of $\mathrm{RM}(1, 2k)$ equals
$2^{2k - 1} - 2^{k - 1}$ (Section 1, lines 40 and 50–51). -/
theorem reedMullerCoveringRadius_one_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    ReedMuller.reedMullerCoveringRadius (ZMod 2) 1 (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  rw [reedMullerCoveringRadius_one_eq_max_reedMullerNonlinearity]
  obtain ⟨f₀, hf₀⟩ := (BooleanFunction.exists_isZModBent_fin_iff_even (2 * k)).mpr (even_two_mul k)
  refine le_antisymm (Finset.sup'_le _ _ fun f _ ↦ reedMullerNonlinearity_le_of_even hk f) ?_
  rw [← (isZModBent_two_mul_iff_reedMullerNonlinearity_eq hk f₀).mp hf₀]
  exact Finset.le_sup' (fun g : BoolFun (2 * k) ↦ ReedMuller.reedMullerNonlinearity (ZMod 2) 1 g)
    (Finset.mem_univ f₀)

end Papers.arxiv_2610_17897
