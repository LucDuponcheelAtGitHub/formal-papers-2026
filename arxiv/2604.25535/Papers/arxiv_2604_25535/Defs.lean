module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Activations, Matrix Norms, and Variance-Profile Assumptions

Shifted hyperbolic tangent activations, matrix and normalized Euclidean norms, deterministic
variance-profile matrices, sparsity scales, and Assumptions 1, 2, and 3 for the sparse
variance-profile Sherrington--Kirkpatrick (SK) model at high temperature.

## Main declarations

- `Papers.arxiv_2604_25535.skTanh`, `skTanhDeriv`: shifted activation $\mathrm{Tanh}(x) =
  \tanh(x + h)$ and its derivative $\mathrm{Tanh}'(x) = 1 - \tanh(x + h)^2$.
- `Papers.arxiv_2604_25535.rowSumNorm`, `spectralNorm`, `normN`: max-row-sum norm
  $\lvert\!\lvert\!\lvert S \rvert\!\rvert\!\rvert$, Euclidean operator norm $\|W\|$, and
  normalized vector norm $\|v\|_n = \|v\|_2 / \sqrt{n}$.
- `Papers.arxiv_2604_25535.IsVarianceProfile`, `IsVarianceProfileSeq`, `IsSparsityScale`, `cRow`:
  deterministic variance-profile matrices and sparsity scale $(K_n)$.
- `Papers.arxiv_2604_25535.SatisfiesAssK`, `SatisfiesAssHT`, `SatisfiesAssHTNonneg`,
  `SatisfiesAssCard`: Assumptions 1, 2, and 3 of `arXiv:2604.25535v2`.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 1:
  - Model variance profile and norms (`arxiv.tex`, lines 223--262, 448--450):
    `IsVarianceProfile`, `IsVarianceProfileSeq`, `IsSparsityScale`, `rowSumNorm`,
    `spectralNorm`, `normN`.
  - Assumption 1 (`arxiv.tex`, lines 253--262): `SatisfiesAssK`, `cRow`.
  - Assumption 2 (`arxiv.tex`, lines 276--279): `SatisfiesAssHT`, `SatisfiesAssHTNonneg`.
  - Assumption 3 (`arxiv.tex`, lines 428--441): `SatisfiesAssCard`,
    `SatisfiesAssCard.satisfiesAssK`, `SatisfiesAssCard.cRow_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Shifted hyperbolic tangent activation `\Tanh` -/

/-- The shifted hyperbolic tangent activation $\mathrm{Tanh}(x) = \tanh(x + h)$. -/
noncomputable def skTanh (h x : ℝ) : ℝ :=
  Real.tanh (x + h)

/-- Derivative $\mathrm{Tanh}'(x) = 1 - \tanh(x + h)^2 = \mathrm{sech}^2(x + h)$ of `skTanh h`. -/
noncomputable def skTanhDeriv (h x : ℝ) : ℝ :=
  1 - Real.tanh (x + h) ^ 2

theorem skTanh_def (h x : ℝ) : skTanh h x = Real.tanh (x + h) := by rfl

@[simp]
theorem skTanh_apply (h x : ℝ) : skTanh h x = Real.tanh (x + h) := by rfl

theorem skTanhDeriv_def (h x : ℝ) : skTanhDeriv h x = 1 - Real.tanh (x + h) ^ 2 := by rfl

@[simp]
theorem skTanhDeriv_eq_one_sub_sq (h x : ℝ) : skTanhDeriv h x = 1 - skTanh h x ^ 2 := by rfl

theorem skTanh_neg_field (h : ℝ) : skTanh h (-h) = 0 := by
  simp [skTanh]

theorem skTanh_zero (h : ℝ) : skTanh h 0 = Real.tanh h := by
  simp [skTanh]

private lemma tanh_sq_lt_one (z : ℝ) : Real.tanh z ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcosh : 0 < Real.cosh z ^ 2 := sq_pos_of_pos (Real.cosh_pos z)
  rw [div_lt_one hcosh]
  linarith [Real.cosh_sq_sub_sinh_sq z]

private lemma one_sub_tanh_sq_eq_inv_cosh_sq (z : ℝ) :
    1 - Real.tanh z ^ 2 = (Real.cosh z ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcosh : Real.cosh z ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos z)).ne'
  field_simp [hcosh]
  linarith [Real.cosh_sq_sub_sinh_sq z]

theorem abs_skTanh_lt_one (h x : ℝ) : |skTanh h x| < 1 := by
  have hsq : |skTanh h x| ^ 2 < 1 ^ 2 := by
    simpa [sq_abs, skTanh] using tanh_sq_lt_one (x + h)
  nlinarith [abs_nonneg (skTanh h x)]

theorem abs_skTanh_le_one (h x : ℝ) : |skTanh h x| ≤ 1 :=
  (abs_skTanh_lt_one h x).le

theorem skTanhDeriv_pos (h x : ℝ) : 0 < skTanhDeriv h x := by
  simp only [skTanhDeriv]
  linarith [tanh_sq_lt_one (x + h)]

theorem skTanhDeriv_le_one (h x : ℝ) : skTanhDeriv h x ≤ 1 := by
  simp only [skTanhDeriv]
  nlinarith [sq_nonneg (Real.tanh (x + h))]

theorem abs_skTanhDeriv_le_one (h x : ℝ) : |skTanhDeriv h x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [skTanhDeriv_pos h x], skTanhDeriv_le_one h x⟩

theorem hasDerivAt_skTanh (h x : ℝ) : HasDerivAt (skTanh h) (skTanhDeriv h x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + h) 1 x := (hasDerivAt_id x).add_const h
  have h2 : HasDerivAt Real.tanh (Real.cosh (x + h) ^ 2)⁻¹ (x + h) := by
    have hc := Real.hasDerivAt_cosh (x + h)
    have hs := Real.hasDerivAt_sinh (x + h)
    have hne : Real.cosh (x + h) ≠ 0 := (Real.cosh_pos (x + h)).ne'
    have hq := hs.div hc hne
    convert hq using 1
    · ext z; exact Real.tanh_eq_sinh_div_cosh z
    · field_simp [hne]; linarith [Real.cosh_sq_sub_sinh_sq (x + h)]
  have hcomp := h2.comp x h1
  change HasDerivAt (skTanh h) ((Real.cosh (x + h) ^ 2)⁻¹ * 1) x at hcomp
  rw [mul_one, ← one_sub_tanh_sq_eq_inv_cosh_sq] at hcomp
  exact hcomp

@[simp]
theorem deriv_skTanh (h : ℝ) : deriv (skTanh h) = skTanhDeriv h := by
  ext x
  exact (hasDerivAt_skTanh h x).deriv

theorem continuous_skTanh (h : ℝ) : Continuous (skTanh h) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_skTanh h x).continuousAt

theorem continuous_skTanhDeriv (h : ℝ) : Continuous (skTanhDeriv h) := by
  have heq : skTanhDeriv h = fun x ↦ 1 - skTanh h x ^ 2 := by rfl
  rw [heq]
  exact continuous_const.sub ((continuous_skTanh h).pow 2)

theorem measurable_skTanh (h : ℝ) : Measurable (skTanh h) :=
  (continuous_skTanh h).measurable

theorem measurable_skTanhDeriv (h : ℝ) : Measurable (skTanhDeriv h) :=
  (continuous_skTanhDeriv h).measurable

theorem lipschitzWith_skTanh (h : ℝ) : LipschitzWith 1 (skTanh h) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_skTanh h x).differentiableAt) ?_
  intro x
  rw [deriv_skTanh, Real.nnNorm_of_nonneg (skTanhDeriv_pos h x).le]
  exact_mod_cast skTanhDeriv_le_one h x

theorem abs_skTanh_sub_le (h x y : ℝ) : |skTanh h x - skTanh h y| ≤ |x - y| := by
  simpa [Real.dist_eq] using (lipschitzWith_skTanh h).dist_le_mul x y

/-! ### Matrix and normalized vector norms -/

/-- Max-row-sum norm $\lvert\!\lvert\!\lvert M \rvert\!\rvert\!\rvert = \max_i \sum_j |M_{ij}|$,
realized via Mathlib's $\ell^\infty$ operator norm `Matrix.Norms.Operator`. -/
noncomputable def rowSumNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  open scoped Matrix.Norms.Operator in ‖M‖

theorem rowSumNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    rowSumNorm M = (open scoped Matrix.Norms.Operator in ‖M‖) := by rfl

theorem rowSumNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ rowSumNorm M := by
  open scoped Matrix.Norms.Operator in exact norm_nonneg M

@[simp]
theorem rowSumNorm_zero (n : ℕ) : rowSumNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  open scoped Matrix.Norms.Operator in exact norm_zero

theorem rowSumNorm_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    rowSumNorm (c • M) = |c| * rowSumNorm M := by
  open scoped Matrix.Norms.Operator in
  rw [rowSumNorm_def, rowSumNorm_def, norm_smul, Real.norm_eq_abs]

theorem norm_mulVec_le_rowSumNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖M *ᵥ v‖ ≤ rowSumNorm M * ‖v‖ := by
  open scoped Matrix.Norms.Operator in
  rw [rowSumNorm_def]
  exact Matrix.linfty_opNorm_mulVec M v

theorem sum_abs_row_le_rowSumNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, |M i j| ≤ rowSumNorm M := by
  open scoped Matrix.Norms.Operator in
  rw [rowSumNorm_def, Matrix.linfty_opNorm_def]
  have hle : (∑ j : Fin n, ‖M i j‖₊) ≤
      (Finset.univ : Finset (Fin n)).sup fun r : Fin n ↦ ∑ j : Fin n, ‖M r j‖₊ :=
    Finset.le_sup (f := fun r : Fin n ↦ ∑ j : Fin n, ‖M r j‖₊) (Finset.mem_univ i)
  have hle_real : ((∑ j : Fin n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
      (((Finset.univ : Finset (Fin n)).sup fun r : Fin n ↦ ∑ j : Fin n, ‖M r j‖₊ : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hle_real

theorem sum_row_le_rowSumNorm_of_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (i : Fin n) :
    ∑ j : Fin n, M i j ≤ rowSumNorm M := by
  calc ∑ j : Fin n, M i j
      = ∑ j : Fin n, |M i j| := Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hM i j)).symm
    _ ≤ rowSumNorm M := sum_abs_row_le_rowSumNorm M i

theorem rowSumNorm_le_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) :
    rowSumNorm M ≤ C ↔ ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ C := by
  open scoped Matrix.Norms.Operator in
  rw [rowSumNorm_def, Matrix.linfty_opNorm_def]
  lift C to ℝ≥0 using hC
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
    simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hi
  · rw [← NNReal.coe_le_coe]
    simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using h i

/-- Euclidean operator (spectral) norm $\|M\|$ of a real $n \times n$ matrix, realized via
Mathlib's `Matrix.Norms.L2Operator`. -/
noncomputable def spectralNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖M‖

theorem spectralNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm M = (open scoped Matrix.Norms.L2Operator in ‖M‖) := by rfl

theorem spectralNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ spectralNorm M := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg M

theorem norm_toLp_mulVec_le_spectralNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ spectralNorm M * ‖WithLp.toLp 2 v‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_def, Matrix.l2_opNorm_def]
  have h := (M.toEuclideanLin.toContinuousLinearMap).le_opNorm (WithLp.toLp 2 v)
  have happ : M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) :=
    rfl
  rwa [happ] at h

/-- Normalized Euclidean vector norm $\|v\|_n = \|v\|_2 / \sqrt{n}$. -/
noncomputable def normN {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖ / Real.sqrt (n : ℝ)

theorem normN_def {n : ℕ} (v : Fin n → ℝ) :
    normN v = ‖WithLp.toLp 2 v‖ / Real.sqrt (n : ℝ) := by rfl

theorem normN_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ normN v :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem normN_zero (n : ℕ) : normN (0 : Fin n → ℝ) = 0 := by
  simp [normN]

theorem normN_neg {n : ℕ} (v : Fin n → ℝ) : normN (-v) = normN v := by
  simp [normN]

theorem normN_sq {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    normN v ^ 2 = (∑ i : Fin n, (v i) ^ 2) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [normN_def, div_pow, Real.sq_sqrt hn'.le, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem normN_add_le {n : ℕ} (u v : Fin n → ℝ) : normN (u + v) ≤ normN u + normN v := by
  rw [normN_def, normN_def, normN_def, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v))
    (Real.sqrt_nonneg _)

theorem normN_sub_le {n : ℕ} (u v : Fin n → ℝ) : normN (u - v) ≤ normN u + normN v := by
  simpa [sub_eq_add_neg, normN_neg] using normN_add_le u (-v)

theorem normN_le_sup_norm {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : normN v ≤ ‖v‖ := by
  refine (sq_le_sq₀ (normN_nonneg v) (norm_nonneg v)).mp ?_
  rw [normN_sq hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn']
  calc ∑ i : Fin n, (v i) ^ 2
      ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) 2
    _ = ‖v‖ ^ 2 * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem normN_mulVec_le_spectralNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    normN (M *ᵥ v) ≤ spectralNorm M * normN v := by
  rw [normN_def, normN_def, mul_div_assoc']
  exact div_le_div_of_nonneg_right (norm_toLp_mulVec_le_spectralNorm M v) (Real.sqrt_nonneg _)

theorem normN_diagonal_mulVec_le {n : ℕ} (d v : Fin n → ℝ) :
    normN (Matrix.diagonal d *ᵥ v) ≤ ‖d‖ * normN v := by
  calc normN (Matrix.diagonal d *ᵥ v)
      ≤ spectralNorm (Matrix.diagonal d) * normN v :=
        normN_mulVec_le_spectralNorm (Matrix.diagonal d) v
    _ = ‖d‖ * normN v := by
        open scoped Matrix.Norms.L2Operator in
        rw [spectralNorm_def, Matrix.l2_opNorm_diagonal]

/-! ### Variance-profile conditions and Assumptions 1, 2, 3 -/

/-- A single deterministic $n \times n$ variance-profile matrix: symmetric, entrywise nonnegative,
and zero on the diagonal. -/
def IsVarianceProfile {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.IsSymm ∧ (∀ i j : Fin n, 0 ≤ S i j) ∧ ∀ i : Fin n, S i i = 0

theorem isVarianceProfile_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsVarianceProfile S = (S.IsSymm ∧ (∀ i j : Fin n, 0 ≤ S i j) ∧ ∀ i : Fin n, S i i = 0) := by
  rfl

@[simp]
theorem isVarianceProfile_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    IsVarianceProfile S ↔ S.IsSymm ∧ (∀ i j : Fin n, 0 ≤ S i j) ∧ ∀ i : Fin n, S i i = 0 := by
  rfl

theorem IsVarianceProfile.isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsVarianceProfile S) : S.IsSymm := hS.1

theorem IsVarianceProfile.nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsVarianceProfile S) (i j : Fin n) : 0 ≤ S i j := hS.2.1 i j

theorem IsVarianceProfile.diag_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsVarianceProfile S) (i : Fin n) : S i i = 0 := hS.2.2 i

/-- Standing deterministic assumptions on the sequence $(S^{(n)})_{n > 0}$ of variance-profile
matrices. -/
def IsVarianceProfileSeq (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → IsVarianceProfile (S n)

theorem isVarianceProfileSeq_def (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) :
    IsVarianceProfileSeq S = ∀ n : ℕ, 0 < n → IsVarianceProfile (S n) := by rfl

@[simp]
theorem isVarianceProfileSeq_iff {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} :
    IsVarianceProfileSeq S ↔ ∀ n : ℕ, 0 < n → IsVarianceProfile (S n) := by rfl

/-- Standing conditions on the sparsity scale $(K_n)_{n > 0}$: $0 < K_n \le n$ for every $n > 0$,
and $K_n \to \infty$ as $n \to \infty$. -/
def IsSparsityScale (K : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < n → 0 < K n ∧ K n ≤ (n : ℝ)) ∧ Tendsto K atTop atTop

theorem isSparsityScale_def (K : ℕ → ℝ) :
    IsSparsityScale K =
      ((∀ n : ℕ, 0 < n → 0 < K n ∧ K n ≤ (n : ℝ)) ∧ Tendsto K atTop atTop) := by rfl

@[simp]
theorem isSparsityScale_iff {K : ℕ → ℝ} :
    IsSparsityScale K ↔
      (∀ n : ℕ, 0 < n → 0 < K n ∧ K n ≤ (n : ℝ)) ∧ Tendsto K atTop atTop := by rfl

theorem IsSparsityScale.pos {K : ℕ → ℝ} (hK : IsSparsityScale K) {n : ℕ} (hn : 0 < n) :
    0 < K n := (hK.1 n hn).1

theorem IsSparsityScale.le_natCast {K : ℕ → ℝ} (hK : IsSparsityScale K) {n : ℕ} (hn : 0 < n) :
    K n ≤ (n : ℝ) := (hK.1 n hn).2

theorem IsSparsityScale.tendsto_atTop {K : ℕ → ℝ} (hK : IsSparsityScale K) :
    Tendsto K atTop atTop := hK.2

/-- Every sparsity scale $(K_n)$ with $K_n > 0$ for all $n > 0$ and $K_n \to \infty$ admits a
uniform strictly positive lower bound over all $n > 0$. -/
theorem IsSparsityScale.exists_pos_lower_bound {K : ℕ → ℝ} (hK : IsSparsityScale K) :
    ∃ m > 0, ∀ n : ℕ, 0 < n → m ≤ K n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hK.tendsto_atTop.eventually_ge_atTop (1 : ℝ))
  let S : Finset ℕ := Finset.Ico 1 (max 1 N)
  by_cases hS : S.Nonempty
  · obtain ⟨n₀, hn₀, hmin⟩ := S.exists_min_image K hS
    have hn₀_pos : 0 < n₀ := (Finset.mem_Ico.mp hn₀).1
    refine ⟨min 1 (K n₀), lt_min zero_lt_one (hK.pos hn₀_pos), fun n hn ↦ ?_⟩
    by_cases hlt : n < max 1 N
    · exact (min_le_right _ _).trans (hmin n (Finset.mem_Ico.mpr ⟨hn, hlt⟩))
    · exact (min_le_left _ _).trans (hN n (le_of_max_le_right (not_lt.mp hlt)))
  · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    have hge : max 1 N ≤ n := by
      by_contra hlt
      exact hS ⟨n, Finset.mem_Ico.mpr ⟨hn, not_le.mp hlt⟩⟩
    exact hN n (le_of_max_le_right hge)

/-- Supremum $\boldsymbol{C}_{\mathrm{row}} = \sup_{n > 0} \lvert\!\lvert\!\lvert S^{(n)}
\rvert\!\rvert\!\rvert$ of the max-row-sum norms across $n > 0$. -/
noncomputable def cRow (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ n : {n : ℕ // 0 < n}, rowSumNorm (S n.1)

theorem cRow_def (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) :
    cRow S = ⨆ n : {n : ℕ // 0 < n}, rowSumNorm (S n.1) := by rfl

/-- **Assumption 1**: $(S^{(n)})$ is a variance-profile sequence, $(K_n)$ is a
sparsity scale, $s^{(n)}_{ij} \le \boldsymbol{C}_s K_n^{-1}$ for all $n > 0$ and $i, j \in [n]$,
and $\boldsymbol{C}_{\mathrm{row}} = \sup_{n > 0} \lvert\!\lvert\!\lvert S^{(n)}
\rvert\!\rvert\!\rvert < \infty$. -/
def SatisfiesAssK (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (K : ℕ → ℝ) (Cs : ℝ) : Prop :=
  IsVarianceProfileSeq S ∧ IsSparsityScale K ∧ 0 < Cs ∧
    (∀ n : ℕ, 0 < n → ∀ i j : Fin n, S n i j ≤ Cs * (K n)⁻¹) ∧
    BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦ rowSumNorm (S n.1))

theorem satisfiesAssK_def (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (K : ℕ → ℝ) (Cs : ℝ) :
    SatisfiesAssK S K Cs =
      (IsVarianceProfileSeq S ∧ IsSparsityScale K ∧ 0 < Cs ∧
        (∀ n : ℕ, 0 < n → ∀ i j : Fin n, S n i j ≤ Cs * (K n)⁻¹) ∧
        BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦ rowSumNorm (S n.1))) := by rfl

@[simp]
theorem satisfiesAssK_iff {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs : ℝ} :
    SatisfiesAssK S K Cs ↔
      IsVarianceProfileSeq S ∧ IsSparsityScale K ∧ 0 < Cs ∧
        (∀ n : ℕ, 0 < n → ∀ i j : Fin n, S n i j ≤ Cs * (K n)⁻¹) ∧
        BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦ rowSumNorm (S n.1)) := by rfl

theorem SatisfiesAssK.isVarianceProfileSeq {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) : IsVarianceProfileSeq S := hA.1

theorem SatisfiesAssK.isVarianceProfile {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) {n : ℕ} (hn : 0 < n) :
    IsVarianceProfile (S n) := hA.1 n hn

theorem SatisfiesAssK.isSparsityScale {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) : IsSparsityScale K := hA.2.1

theorem SatisfiesAssK.cs_pos {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) : 0 < Cs := hA.2.2.1

theorem SatisfiesAssK.entry_le {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    S n i j ≤ Cs * (K n)⁻¹ := hA.2.2.2.1 n hn i j

theorem SatisfiesAssK.bddAbove {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) :
    BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦ rowSumNorm (S n.1)) := hA.2.2.2.2

theorem SatisfiesAssK.rowSumNorm_le_cRow {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) {n : ℕ} (hn : 0 < n) :
    rowSumNorm (S n) ≤ cRow S :=
  le_ciSup hA.2.2.2.2 ⟨n, hn⟩

theorem SatisfiesAssK.cRow_nonneg {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs : ℝ} (hA : SatisfiesAssK S K Cs) :
    0 ≤ cRow S :=
  (rowSumNorm_nonneg (S 1)).trans (hA.rowSumNorm_le_cRow zero_lt_one)

/-- **Assumption 2** together with the standing positivity condition $t > 0$:
high-temperature regime $t \boldsymbol{C}_{\mathrm{row}} < \log 2$ (written in multiplication form
so that the degenerate $\boldsymbol{C}_{\mathrm{row}} = 0$ case does not divide by zero). -/
def SatisfiesAssHT (t : ℝ) (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < t ∧ t * cRow S < Real.log 2

theorem satisfiesAssHT_def (t : ℝ) (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesAssHT t S = (0 < t ∧ t * cRow S < Real.log 2) := by rfl

@[simp]
theorem satisfiesAssHT_iff {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} :
    SatisfiesAssHT t S ↔ 0 < t ∧ t * cRow S < Real.log 2 := by rfl

theorem SatisfiesAssHT.pos {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (ht : SatisfiesAssHT t S) : 0 < t := ht.1

theorem SatisfiesAssHT.mul_cRow_lt {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (ht : SatisfiesAssHT t S) : t * cRow S < Real.log 2 := ht.2

/-- Equivalence of `SatisfiesAssHT t S` with $0 < t < \frac{\log 2}{\boldsymbol{C}_{\mathrm{row}}}$
whenever $\boldsymbol{C}_{\mathrm{row}} > 0$. -/
theorem satisfiesAssHT_iff_lt_div {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hc : 0 < cRow S) :
    SatisfiesAssHT t S ↔ 0 < t ∧ t < Real.log 2 / cRow S := by
  rw [satisfiesAssHT_iff, lt_div_iff₀ hc]

/-- Nonnegative-temperature variant $t \in [0, \log 2 / \boldsymbol{C}_{\mathrm{row}})$ used in
Lemmas 6, 7, and 8. -/
def SatisfiesAssHTNonneg (t : ℝ) (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 ≤ t ∧ t * cRow S < Real.log 2

theorem satisfiesAssHTNonneg_def (t : ℝ) (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesAssHTNonneg t S = (0 ≤ t ∧ t * cRow S < Real.log 2) := by rfl

@[simp]
theorem satisfiesAssHTNonneg_iff {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} :
    SatisfiesAssHTNonneg t S ↔ 0 ≤ t ∧ t * cRow S < Real.log 2 := by rfl

theorem SatisfiesAssHTNonneg.nonneg {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (ht : SatisfiesAssHTNonneg t S) : 0 ≤ t := ht.1

theorem SatisfiesAssHTNonneg.mul_cRow_lt {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (ht : SatisfiesAssHTNonneg t S) : t * cRow S < Real.log 2 := ht.2

theorem SatisfiesAssHT.toNonneg {t : ℝ} {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (ht : SatisfiesAssHT t S) : SatisfiesAssHTNonneg t S :=
  ⟨ht.1.le, ht.2⟩

/-- **Assumption 3**: bounded entries $s^{(n)}_{ij} \le \boldsymbol{C}_s
K_n^{-1}$ together with row-support sparsity $|\{j \in [n] : s^{(n)}_{ij} > 0\}| \le
\boldsymbol{C}_{\mathrm{card}} K_n$ for all $n > 0$ and $i \in [n]$. -/
def SatisfiesAssCard (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (K : ℕ → ℝ) (Cs Ccard : ℝ) : Prop :=
  IsVarianceProfileSeq S ∧ IsSparsityScale K ∧ 0 < Cs ∧ 0 < Ccard ∧
    (∀ n : ℕ, 0 < n → ∀ i j : Fin n, S n i j ≤ Cs * (K n)⁻¹) ∧
    (∀ n : ℕ, 0 < n → ∀ i : Fin n,
      (((Finset.univ.filter fun j : Fin n ↦ 0 < S n i j).card : ℕ) : ℝ) ≤ Ccard * K n)

theorem satisfiesAssCard_def (S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (K : ℕ → ℝ)
    (Cs Ccard : ℝ) :
    SatisfiesAssCard S K Cs Ccard =
      (IsVarianceProfileSeq S ∧ IsSparsityScale K ∧ 0 < Cs ∧ 0 < Ccard ∧
        (∀ n : ℕ, 0 < n → ∀ i j : Fin n, S n i j ≤ Cs * (K n)⁻¹) ∧
        (∀ n : ℕ, 0 < n → ∀ i : Fin n,
          (((Finset.univ.filter fun j : Fin n ↦ 0 < S n i j).card : ℕ) : ℝ) ≤
            Ccard * K n)) := by rfl

@[simp]
theorem satisfiesAssCard_iff {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs Ccard : ℝ} :
    SatisfiesAssCard S K Cs Ccard ↔
      IsVarianceProfileSeq S ∧ IsSparsityScale K ∧ 0 < Cs ∧ 0 < Ccard ∧
        (∀ n : ℕ, 0 < n → ∀ i j : Fin n, S n i j ≤ Cs * (K n)⁻¹) ∧
        (∀ n : ℕ, 0 < n → ∀ i : Fin n,
          (((Finset.univ.filter fun j : Fin n ↦ 0 < S n i j).card : ℕ) : ℝ) ≤
            Ccard * K n) := by rfl

theorem SatisfiesAssCard.isVarianceProfileSeq {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) :
    IsVarianceProfileSeq S := hC.1

theorem SatisfiesAssCard.isVarianceProfile {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) {n : ℕ} (hn : 0 < n) :
    IsVarianceProfile (S n) := hC.1 n hn

theorem SatisfiesAssCard.isSparsityScale {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) :
    IsSparsityScale K := hC.2.1

theorem SatisfiesAssCard.cs_pos {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) : 0 < Cs := hC.2.2.1

theorem SatisfiesAssCard.ccard_pos {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) : 0 < Ccard := hC.2.2.2.1

theorem SatisfiesAssCard.entry_le {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard)
    {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    S n i j ≤ Cs * (K n)⁻¹ := hC.2.2.2.2.1 n hn i j

theorem SatisfiesAssCard.card_le {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard)
    {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (((Finset.univ.filter fun j : Fin n ↦ 0 < S n i j).card : ℕ) : ℝ) ≤ Ccard * K n :=
  hC.2.2.2.2.2 n hn i

private lemma rowSumNorm_le_mul_of_assCard {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) {n : ℕ} (hn : 0 < n) :
    rowSumNorm (S n) ≤ Cs * Ccard := by
  have hVP := hC.1 n hn
  have hKpos : 0 < K n := hC.2.1.pos hn
  have hCs : 0 < Cs := hC.2.2.1
  have hCc : 0 < Ccard := hC.2.2.2.1
  rw [rowSumNorm_le_iff (S n) (by positivity)]
  intro i
  let supp : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 0 < S n i j
  have hsum_eq : ∑ j : Fin n, |S n i j| = ∑ j ∈ supp, S n i j := by
    rw [← Finset.sum_subset (Finset.subset_univ supp)]
    · refine Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hVP.2.1 i j)
    · intro j _ hj
      have hle : S n i j ≤ 0 :=
        not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      have h0 : S n i j = 0 := le_antisymm hle (hVP.2.1 i j)
      simp [h0]
  rw [hsum_eq]
  calc ∑ j ∈ supp, S n i j
      ≤ ∑ _j ∈ supp, Cs * (K n)⁻¹ := Finset.sum_le_sum fun j _ ↦ hC.2.2.2.2.1 n hn i j
    _ = (supp.card : ℝ) * (Cs * (K n)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ccard * K n) * (Cs * (K n)⁻¹) :=
        mul_le_mul_of_nonneg_right (hC.2.2.2.2.2 n hn i) (by positivity)
    _ = Cs * Ccard := by field_simp [hKpos.ne']

/-- Assumption 3 implies Assumption 1. -/
theorem SatisfiesAssCard.satisfiesAssK {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) :
    SatisfiesAssK S K Cs := by
  refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.2.1, ⟨Cs * Ccard, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact rowSumNorm_le_mul_of_assCard hC n.2

/-- Under Assumption 3, $\boldsymbol{C}_{\mathrm{row}} \le \boldsymbol{C}_s
\boldsymbol{C}_{\mathrm{card}}$. -/
theorem SatisfiesAssCard.cRow_le {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs Ccard : ℝ} (hC : SatisfiesAssCard S K Cs Ccard) :
    cRow S ≤ Cs * Ccard := by
  exact ciSup_le fun n ↦ rowSumNorm_le_mul_of_assCard hC n.2


end Papers.arxiv_2604_25535
