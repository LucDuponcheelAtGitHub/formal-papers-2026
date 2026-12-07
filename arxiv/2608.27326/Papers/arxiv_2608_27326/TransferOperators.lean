module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Transfer Operators and Lasota–Yorke Estimates

Inverse branches, untwisted and twisted transfer operators, Perron–Frobenius–Ruelle mixing,
Lasota–Yorke `C¹` bounds, and base-`λ` reduction of Weierstrass oscillatory integrals under
standard Lean axioms (`CCrystals.tex` §2.1–2.2: Eq. (2.1)–(2.3), Lemma 2.1, Eq. (2.4)–(2.5),
`L²` expansion).
-/

public section
namespace Papers.arxiv_2608_27326
open MeasureTheory intervalIntegral Set

/-! ### 1. Inverse branches and word branches -/

/-- Inverse branch `g_a(θ) = (a + θ) / λ` of multiplication by `λ` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def invBranch (lam : ℕ) (a : Fin lam) (θ : ℝ) : ℝ := ((a : ℝ) + θ) / (lam : ℝ)
theorem invBranch_def (lam : ℕ) (a : Fin lam) :
    invBranch lam a = fun θ ↦ ((a : ℝ) + θ) / (lam : ℝ) := by rfl
theorem invBranch_apply (lam : ℕ) (a : Fin lam) (θ : ℝ) :
    invBranch lam a θ = ((a : ℝ) + θ) / (lam : ℝ) := by rfl
theorem invBranch_mem_Icc (lam : ℕ) (hlam : 0 < lam) (a : Fin lam) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : invBranch lam a θ ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam; rw [invBranch_apply]
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hθ.1) h0.le,
    (div_le_one h0).mpr (by linarith [(by exact_mod_cast a.2 : (a : ℝ) + 1 ≤ lam), hθ.2])⟩
theorem hasDerivAt_invBranch (lam : ℕ) (a : Fin lam) (θ : ℝ) :
    HasDerivAt (invBranch lam a) ((lam : ℝ)⁻¹) θ := by
  simpa [invBranch_def, one_div] using ((hasDerivAt_const θ _).add (hasDerivAt_id θ)).div_const _
theorem contDiff_invBranch (lam : ℕ) (a : Fin lam) {m : WithTop ℕ∞} :
    ContDiff ℝ m (invBranch lam a) :=
  invBranch_def lam a ▸ (contDiff_const.add contDiff_id).div_const _
/-- Prefix of length `j ≤ n` of a word `a : Fin n → Fin lam`. -/
@[nolint defsWithUnderscore]
def wordPrefix {lam n : ℕ} (a : Fin n → Fin lam) (j : ℕ) (hj : j ≤ n) : Fin j → Fin lam :=
  fun i ↦ a ⟨i.1, lt_of_lt_of_le i.2 hj⟩
theorem wordPrefix_def {lam n : ℕ} (a : Fin n → Fin lam) (j : ℕ) (hj : j ≤ n) :
    wordPrefix a j hj = fun i ↦ a ⟨i.1, lt_of_lt_of_le i.2 hj⟩ := by rfl
@[simp] theorem wordPrefix_apply {lam n : ℕ} (a : Fin n → Fin lam) (j : ℕ) (hj : j ≤ n)
    (i : Fin j) : wordPrefix a j hj i = a ⟨i.1, lt_of_lt_of_le i.2 hj⟩ := by rfl
/-- Iterated inverse branch `g_{a_n ... a_1}(θ)` (`a 0` first, `a (n-1)` last). -/
@[nolint defsWithUnderscore]
noncomputable def wordBranch (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) (θ : ℝ) : ℝ :=
  (∑ i : Fin n, (a i : ℝ) * (lam : ℝ) ^ (i : ℕ) + θ) / (lam : ℝ) ^ n
theorem wordBranch_def (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) : wordBranch lam a =
    fun θ ↦ (∑ i : Fin n, (a i : ℝ) * (lam : ℝ) ^ (i : ℕ) + θ) / (lam : ℝ) ^ n := by rfl
theorem wordBranch_apply (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) (θ : ℝ) : wordBranch lam a θ =
    (∑ i : Fin n, (a i : ℝ) * (lam : ℝ) ^ (i : ℕ) + θ) / (lam : ℝ) ^ n := by rfl
@[simp] theorem wordBranch_zero (lam : ℕ) (a : Fin 0 → Fin lam) (θ : ℝ) :
    wordBranch lam a θ = θ := by simp [wordBranch_apply]
theorem wordBranch_one (lam : ℕ) (a : Fin 1 → Fin lam) (θ : ℝ) :
    wordBranch lam a θ = invBranch lam (a 0) θ := by simp [wordBranch_apply, invBranch_apply]
theorem wordBranch_cons (lam : ℕ) {n : ℕ} (b : Fin lam) (a : Fin n → Fin lam) (θ : ℝ) :
    wordBranch lam (Fin.cons b a) θ = wordBranch lam a (invBranch lam b θ) := by
  have hlam : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.pos)
  rw [wordBranch_apply, wordBranch_apply, invBranch_apply, Fin.sum_univ_succ]; simp [pow_succ',
    mul_left_comm _ (lam : ℝ), ← Finset.mul_sum]; field_simp; ring
theorem wordBranch_append (lam : ℕ) (hlam : 0 < lam) {m n : ℕ} (u : Fin m → Fin lam)
    (v : Fin n → Fin lam) (θ : ℝ) : wordBranch lam (Fin.append u v) θ =
      wordBranch lam v (wordBranch lam u θ) := by
  have hlam0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlam)
  simp only [wordBranch_apply, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Fin.append_left,
    Fin.append_right, pow_add, mul_left_comm _ ((lam : ℝ) ^ m), ← Finset.mul_sum]
  field_simp; ring
theorem wordBranch_eq_add (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) (θ : ℝ) :
    wordBranch lam a θ = wordBranch lam a 0 + θ / (lam : ℝ) ^ n := by
  rw [wordBranch_apply, wordBranch_apply, add_zero, add_div]
theorem wordBranch_mem_Icc (lam : ℕ) (hlam : 0 < lam) {n : ℕ} (a : Fin n → Fin lam) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : wordBranch lam a θ ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing θ with | zero => simpa using hθ | succ n ih =>
    rw [← Fin.cons_self_tail a, wordBranch_cons]; exact ih _ (invBranch_mem_Icc lam hlam _ hθ)
theorem hasDerivAt_wordBranch (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) (θ : ℝ) :
    HasDerivAt (wordBranch lam a) (((lam : ℝ) ^ n)⁻¹) θ := by
  simpa [wordBranch_def, one_div] using ((hasDerivAt_const θ _).add (hasDerivAt_id θ)).div_const _
theorem contDiff_wordBranch (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) {m : WithTop ℕ∞} :
    ContDiff ℝ m (wordBranch lam a) :=
  wordBranch_def lam a ▸ (contDiff_const.add contDiff_id).div_const _
theorem hasDerivAt_comp_wordBranch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) {f : ℝ → E} {f' : E} {θ : ℝ}
    (hf : HasDerivAt f f' (wordBranch lam a θ)) : HasDerivAt (fun x ↦ f (wordBranch lam a x))
      (((lam : ℝ) ^ n)⁻¹ • f') θ := hf.scomp θ (hasDerivAt_wordBranch lam a θ)
theorem deriv_comp_wordBranch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) {f : ℝ → E} {θ : ℝ}
    (hf : DifferentiableAt ℝ f (wordBranch lam a θ)) : deriv (fun x ↦ f (wordBranch lam a x)) θ =
      ((lam : ℝ) ^ n)⁻¹ • deriv f (wordBranch lam a θ) :=
  (hasDerivAt_comp_wordBranch lam a hf.hasDerivAt).deriv
theorem iteratedDeriv_comp_wordBranch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) {k : ℕ} {f : ℝ → E} (hf : ContDiff ℝ k f)
    (θ : ℝ) : iteratedDeriv k (fun x ↦ f (wordBranch lam a x)) θ =
      ((lam : ℝ) ^ (n * k))⁻¹ • iteratedDeriv k f (wordBranch lam a θ) := by
  rw [show (fun x ↦ f (wordBranch lam a x)) = fun x ↦ (fun y ↦ f (wordBranch lam a 0 + y))
      (((lam : ℝ) ^ n)⁻¹ * x) from funext fun x ↦ by rw [wordBranch_eq_add, div_eq_mul_inv,
    mul_comm], congrFun (iteratedDeriv_comp_const_smul (show ContDiff ℝ k (fun y : ℝ ↦
      f (wordBranch lam a 0 + y)) from hf.comp (contDiff_const.add contDiff_id))
    ((lam : ℝ) ^ n)⁻¹) θ, congrFun (iteratedDeriv_comp_const_add k f (wordBranch lam a 0))
    (((lam : ℝ) ^ n)⁻¹ * θ), inv_pow, ← pow_mul, ← div_eq_inv_mul, ← wordBranch_eq_add]
theorem iteratedDeriv_wordBranch_comp (lam : ℕ) {n : ℕ} (a : Fin n → Fin lam) {k : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (θ : ℝ) : iteratedDeriv k (fun x ↦ f (wordBranch lam a x)) θ
      = ((lam : ℝ) ^ (n * k))⁻¹ * iteratedDeriv k f (wordBranch lam a θ) :=
  iteratedDeriv_comp_wordBranch lam a hf θ
/-- Mod-1 shift identity: `λ^k * g_a(θ) = g_{a_{n-k}...a_1}(θ) + z` for some `z : ℤ`. -/
theorem mul_wordBranch_eq_wordPrefix_add_int (lam : ℕ) (hlam : 0 < lam) {n : ℕ}
    (a : Fin n → Fin lam) {k : ℕ} (hk : k ≤ n) (θ : ℝ) : ∃ z : ℤ, (lam : ℝ) ^ k *
      wordBranch lam a θ = wordBranch lam (wordPrefix a (n - k) (Nat.sub_le n k)) θ + z := by
  have hlam0 : (lam : ℝ) ≠ 0 := by positivity
  refine ⟨∑ j : Fin k, (a ⟨n - k + j.1, by omega⟩ : ℤ) * (lam : ℤ) ^ (j : ℕ), ?_⟩
  have hsum : ∑ i : Fin n, (a i : ℝ) * (lam : ℝ) ^ (i : ℕ) = (∑ j : Fin (n - k),
      (wordPrefix a (n - k) (Nat.sub_le n k) j : ℝ) * (lam : ℝ) ^ (j : ℕ)) +
      ∑ j : Fin k, (a ⟨n - k + j.1, by omega⟩ : ℝ) * (lam : ℝ) ^ (n - k + j.1) := by
    rw [← (finCongr (Nat.sub_add_cancel hk)).sum_comp, Fin.sum_univ_add]; rfl
  rw [wordBranch_apply, wordBranch_apply, show (lam : ℝ) ^ n = (lam : ℝ) ^ k * (lam : ℝ) ^ (n - k)
    by rw [← pow_add, Nat.add_sub_cancel' hk], mul_div_assoc', mul_div_mul_left _ _
    (pow_ne_zero _ hlam0), hsum, add_right_comm, add_div]
  congr 1; push_cast; rw [Finset.sum_div]; simp_rw [pow_add, mul_comm ((lam : ℝ) ^ (n - k)),
    ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hlam0)]
theorem periodic_comp_mul_wordBranch {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    (lam : ℕ) (hlam : 0 < lam) {n : ℕ} (a : Fin n → Fin lam) {k : ℕ} (hk : k ≤ n) (θ : ℝ) :
    f ((lam : ℝ) ^ k * wordBranch lam a θ) = f (wordBranch lam (wordPrefix a (n - k)
      (Nat.sub_le n k)) θ) :=
  let ⟨z, hz⟩ := mul_wordBranch_eq_wordPrefix_add_int lam hlam a hk θ
  hz ▸ by simpa using hf.int_mul z _

/-! ### 2. Untwisted transfer operator and Perron–Frobenius–Ruelle mixing -/

private lemma norm_inv_pow_mul_sum_le {lam n : ℕ} (hlam : 1 ≤ lam) {f : (Fin n → Fin lam) → ℂ}
    {B : ℝ} (hB : ∀ a, ‖f a‖ ≤ B) :
    ‖(((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ * ∑ a : Fin n → Fin lam, f a‖ ≤ B := by
  have hlam0 : (lam : ℝ) ≠ 0 := by positivity
  have hs : ‖∑ a : Fin n → Fin lam, f a‖ ≤ (lam : ℝ) ^ n * B :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦ hB a).trans_eq (by simp)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp)
private lemma lipschitz_of_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {L : ℝ} (hf : ContDiff ℝ 1 f) (hL : ∀ θ ∈ Icc (0 : ℝ) 1, ‖deriv f θ‖ ≤ L)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖f x - f y‖ ≤ L * |x - y| := by
  simpa [Real.norm_eq_abs] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf.differentiable one_ne_zero z) hL hy hx
/-- Untwisted transfer operator `L_λ h(θ) = λ⁻¹ ∑_{a < λ} h(g_a(θ))`. -/
@[nolint defsWithUnderscore]
noncomputable def transferOp (lam : ℕ) (h : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((lam : ℝ) : ℂ)⁻¹ * ∑ a : Fin lam, h (invBranch lam a θ)
theorem transferOp_def (lam : ℕ) (h : ℝ → ℂ) : transferOp lam h =
    fun θ ↦ ((lam : ℝ) : ℂ)⁻¹ * ∑ a : Fin lam, h (invBranch lam a θ) := by rfl
theorem transferOp_apply (lam : ℕ) (h : ℝ → ℂ) (θ : ℝ) :
    transferOp lam h θ = ((lam : ℝ) : ℂ)⁻¹ * ∑ a : Fin lam, h (invBranch lam a θ) := by rfl
/-- Iterated untwisted transfer operator `L_λ^n h(θ) = λ⁻ⁿ ∑_{a ∈ A^n} h(g_a(θ))`. -/
@[nolint defsWithUnderscore]
noncomputable def iterTransferOp (lam n : ℕ) (h : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ * ∑ a : Fin n → Fin lam, h (wordBranch lam a θ)
theorem iterTransferOp_def (lam n : ℕ) (h : ℝ → ℂ) : iterTransferOp lam n h =
    fun θ ↦ (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ * ∑ a : Fin n → Fin lam, h (wordBranch lam a θ) := by rfl
theorem iterTransferOp_apply (lam n : ℕ) (h : ℝ → ℂ) (θ : ℝ) : iterTransferOp lam n h θ =
    (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ * ∑ a : Fin n → Fin lam, h (wordBranch lam a θ) := by rfl
@[simp] theorem iterTransferOp_zero (lam : ℕ) (h : ℝ → ℂ) :
    iterTransferOp lam 0 h = h := by ext θ; simp [iterTransferOp_apply]
theorem iterTransferOp_one (lam : ℕ) (h : ℝ → ℂ) : iterTransferOp lam 1 h = transferOp lam h := by
  ext θ; rw [iterTransferOp_apply, transferOp_apply, pow_one]
  exact congrArg _ (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin lam)) _ _ fun a ↦
    by rw [wordBranch_one]; rfl)
theorem iterTransferOp_succ (lam n : ℕ) (h : ℝ → ℂ) :
    iterTransferOp lam (n + 1) h = transferOp lam (iterTransferOp lam n h) := by
  ext θ; rw [iterTransferOp_apply, transferOp_apply]; by_cases hlam : lam = 0; · subst hlam; simp
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin lam)).sum_comp, Fintype.sum_prod_type,
    show (((lam : ℝ) ^ (n + 1) : ℝ) : ℂ)⁻¹ = ((lam : ℝ) : ℂ)⁻¹ * (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ by
      push_cast; rw [pow_succ', mul_inv], mul_assoc, Finset.mul_sum]
  simp_rw [Fin.consEquiv_apply, wordBranch_cons, iterTransferOp_apply]
theorem iterTransferOp_add (lam m n : ℕ) (h : ℝ → ℂ) :
    iterTransferOp lam (m + n) h = iterTransferOp lam n (iterTransferOp lam m h) := by
  induction n with | zero => simp | succ n ih =>
    rw [← Nat.add_assoc, iterTransferOp_succ, ih, iterTransferOp_succ]
/-- Real-valued untwisted transfer operator `L_λ h`. -/
@[nolint defsWithUnderscore]
noncomputable def transferOpReal (lam : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (lam : ℝ)⁻¹ * ∑ a : Fin lam, h (invBranch lam a θ)
theorem transferOpReal_def (lam : ℕ) (h : ℝ → ℝ) :
    transferOpReal lam h = fun θ ↦ (lam : ℝ)⁻¹ * ∑ a : Fin lam, h (invBranch lam a θ) := by rfl
theorem transferOpReal_apply (lam : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    transferOpReal lam h θ = (lam : ℝ)⁻¹ * ∑ a : Fin lam, h (invBranch lam a θ) := by rfl
/-- Real-valued iterated untwisted transfer operator `L_λ^n h`. -/
@[nolint defsWithUnderscore]
noncomputable def iterTransferOpReal (lam n : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ((lam : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin lam, h (wordBranch lam a θ)
theorem iterTransferOpReal_def (lam n : ℕ) (h : ℝ → ℝ) : iterTransferOpReal lam n h =
    fun θ ↦ ((lam : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin lam, h (wordBranch lam a θ) := by rfl
theorem iterTransferOpReal_apply (lam n : ℕ) (h : ℝ → ℝ) (θ : ℝ) : iterTransferOpReal lam n h θ =
    ((lam : ℝ) ^ n)⁻¹ * ∑ a : Fin n → Fin lam, h (wordBranch lam a θ) := by rfl
@[simp] theorem iterTransferOpReal_zero (lam : ℕ) (h : ℝ → ℝ) :
    iterTransferOpReal lam 0 h = h := by ext θ; simp [iterTransferOpReal_apply]
theorem ofReal_iterTransferOpReal (lam n : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    (iterTransferOpReal lam n h θ : ℂ) = iterTransferOp lam n (fun x ↦ (h x : ℂ)) θ := by
  simp [iterTransferOpReal_apply, iterTransferOp_apply]
theorem iterTransferOpReal_one (lam : ℕ) (h : ℝ → ℝ) :
    iterTransferOpReal lam 1 h = transferOpReal lam h := by
  ext θ; refine Complex.ofReal_inj.mp ?_; rw [ofReal_iterTransferOpReal, iterTransferOp_one]
  simp [transferOp_apply, transferOpReal_apply]
theorem iterTransferOpReal_succ (lam n : ℕ) (h : ℝ → ℝ) :
    iterTransferOpReal lam (n + 1) h = transferOpReal lam (iterTransferOpReal lam n h) := by
  ext θ; refine Complex.ofReal_inj.mp ?_; rw [ofReal_iterTransferOpReal, iterTransferOp_succ]
  simp [transferOp_apply, transferOpReal_apply, ofReal_iterTransferOpReal]
theorem iterTransferOpReal_add (lam m n : ℕ) (h : ℝ → ℝ) :
    iterTransferOpReal lam (m + n) h = iterTransferOpReal lam n (iterTransferOpReal lam m h) := by
  induction n with | zero => simp | succ n ih =>
    rw [← Nat.add_assoc, iterTransferOpReal_succ, ih, iterTransferOpReal_succ]
theorem iterTransferOpReal_nonneg (lam n : ℕ) (hlam : 0 < lam) {h : ℝ → ℝ}
    (hh : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 ≤ iterTransferOpReal lam n h θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ hh _ (wordBranch_mem_Icc lam hlam a hθ))
private theorem continuousOn_transferOp (lam : ℕ) (hlam : 0 < lam) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) : ContinuousOn (transferOp lam h) (Icc 0 1) :=
  transferOp_def lam h ▸ continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ ↦
    hh.comp (contDiff_invBranch lam a (m := 1)).continuous.continuousOn
      fun _ hθ ↦ invBranch_mem_Icc lam hlam a hθ)
private theorem continuousOn_iterTransferOp (lam n : ℕ) (hlam : 0 < lam) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) : ContinuousOn (iterTransferOp lam n h) (Icc 0 1) := by
  induction n with | zero => simpa using hh | succ n ih =>
    rw [iterTransferOp_succ]; exact continuousOn_transferOp lam hlam ih
private theorem continuousOn_of_lipschitz {h : ℝ → ℂ} {L : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖h x - h y‖ ≤ L * |x - y|) :
    ContinuousOn h (Icc (0 : ℝ) 1) :=
  ((lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L)).mpr fun x hx y hy ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal] using (hL x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))).continuousOn
/-- Transfer operator duality: `∫₀¹ h₁(λ θ) h₂(θ) dθ = ∫₀¹ h₁(θ) (L_λ h₂)(θ) dθ`. -/
theorem integral_mul_comp_mul_eq_integral_mul_transferOp (lam : ℕ) (hlam : 1 ≤ lam)
    {h₁ h₂ : ℝ → ℂ} (h₁_per : Function.Periodic h₁ 1) (h₁_cont : Continuous h₁)
    (h₂_cont : ContinuousOn h₂ (Icc (0 : ℝ) 1)) : ∫ θ in (0 : ℝ)..1, h₁ ((lam : ℝ) * θ) *
      h₂ θ = ∫ θ in (0 : ℝ)..1, h₁ θ * transferOp lam h₂ θ := by
  have hpos : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam; have hlam0 : (lam : ℝ) ≠ 0 := hpos.ne'
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) / lam
  have hsum := sum_integral_adjacent_intervals (μ := volume)
    (f := fun θ ↦ h₁ ((lam : ℝ) * θ) * h₂ θ) (a := pt) (n := lam) fun k hk ↦
    ((h₁_cont.comp (continuous_const.mul continuous_id)).continuousOn.mul (h₂_cont.mono
      (Icc_subset_Icc (by positivity) ((div_le_one hpos).mpr (by exact_mod_cast hk)))))
      |>.intervalIntegrable_of_Icc (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
        hpos.le)
  rw [show pt 0 = 0 by simp [pt], show pt lam = 1 by simp [pt, div_self hlam0],
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ θ in pt k..pt (k + 1), _)] at hsum
  have hterm (a : Fin lam) : (∫ θ in pt a.1..pt (a.1 + 1), h₁ ((lam : ℝ) * θ) * h₂ θ) =
      ((lam : ℝ) : ℂ)⁻¹ * ∫ u in (0 : ℝ)..1, h₁ u * h₂ (invBranch lam a u) := by
    have hch := integral_comp_add_div (fun θ ↦ h₁ ((lam : ℝ) * θ) * h₂ θ) (a := (0 : ℝ))
      (b := 1) hlam0 (pt a.1)
    rw [zero_div, add_zero, show pt a.1 + 1 / (lam : ℝ) = pt (a.1 + 1) by simp [pt, add_div],
      Complex.real_smul, integral_congr (g := fun u ↦ h₁ u * h₂ (invBranch lam a u)) fun u _ ↦ by
        rw [show pt a.1 + u / (lam : ℝ) = invBranch lam a u by simp [invBranch_apply, pt, add_div],
          (show h₁ ((lam : ℝ) * invBranch lam a u) = h₁ u by
            rw [invBranch_apply, mul_div_cancel₀ _ hlam0, add_comm]
            simpa using h₁_per.nsmul a.1 u)]] at hch
    rw [hch, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlam0), one_mul]
  rw [← hsum]; simp_rw [hterm, ← Finset.mul_sum]
  rw [← integral_finsetSum (f := fun a u ↦ h₁ u * h₂ (invBranch lam a u)) fun a _ ↦
      (h₁_cont.continuousOn.mul (h₂_cont.comp (contDiff_invBranch lam a
        (m := 1)).continuous.continuousOn fun _ ↦
        invBranch_mem_Icc lam hlam a)).intervalIntegrable_of_Icc zero_le_one,
    ← intervalIntegral.integral_const_mul]
  exact integral_congr fun u _ ↦ by rw [transferOp_apply, ← Finset.mul_sum, mul_left_comm]
theorem integral_iterTransferOp (lam n : ℕ) (hlam : 1 ≤ lam) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ∫ θ in (0 : ℝ)..1, iterTransferOp lam n h θ = ∫ θ in (0 : ℝ)..1, h θ := by
  induction n with | zero => simp | succ n ih =>
    rw [iterTransferOp_succ, ← ih]; symm
    simpa using integral_mul_comp_mul_eq_integral_mul_transferOp lam hlam (h₁ := fun _ ↦ 1)
      (fun _ ↦ rfl) continuous_const (continuousOn_iterTransferOp lam n hlam hh)
theorem integral_iterTransferOpReal (lam n : ℕ) (hlam : 1 ≤ lam) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ∫ θ in (0 : ℝ)..1, iterTransferOpReal lam n h θ = ∫ θ in (0 : ℝ)..1, h θ :=
  Complex.ofReal_inj.mp <| by
    simpa [← ofReal_iterTransferOpReal, integral_ofReal] using integral_iterTransferOp lam n hlam
      (h := fun x ↦ (h x : ℂ)) (Complex.continuous_ofReal.continuousOn.comp hh (mapsTo_univ _ _))
/-- Perron–Frobenius–Ruelle mixing for Lipschitz maps on `[0, 1]`. -/
theorem norm_iterTransferOp_sub_integral_le (lam n : ℕ) (hlam : 1 ≤ lam) {h : ℝ → ℂ} {L : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖h x - h y‖ ≤ L * |x - y|)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖iterTransferOp lam n h θ - ∫ x in (0 : ℝ)..1, h x‖ ≤ L / (lam : ℝ) ^ n := by
  have hh := continuousOn_of_lipschitz hL
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 0 (by simp) 1 (by simp))
  rw [← integral_iterTransferOp lam n hlam hh, show iterTransferOp lam n h θ =
      ∫ _ in (0 : ℝ)..1, iterTransferOp lam n h θ by simp, ← integral_sub intervalIntegrable_const
      ((continuousOn_iterTransferOp lam n hlam hh).intervalIntegrable_of_Icc zero_le_one)]
  refine (norm_integral_le_of_norm_le_const (C := L / (lam : ℝ) ^ n) fun x hx ↦ ?_).trans_eq
    (by simp)
  rw [uIoc_of_le zero_le_one] at hx
  rw [iterTransferOp_apply, iterTransferOp_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine norm_inv_pow_mul_sum_le hlam fun a ↦ (hL _ (wordBranch_mem_Icc lam hlam a hθ)
    _ (wordBranch_mem_Icc lam hlam a ⟨hx.1.le, hx.2⟩)).trans ?_
  rw [wordBranch_eq_add lam a θ, wordBranch_eq_add lam a x, add_sub_add_left_eq_sub, ← sub_div,
    abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (lam : ℝ) ^ n), mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hL0
    (abs_le.mpr ⟨by linarith [hθ.1, hx.2], by linarith [hθ.2, hx.1]⟩)) (by positivity)
theorem norm_iterTransferOp_sub_integral_le_of_deriv (lam n : ℕ) (hlam : 1 ≤ lam)
    {h : ℝ → ℂ} {L : ℝ} (hh : ContDiff ℝ 1 h)
    (hL : ∀ θ ∈ Icc (0 : ℝ) 1, ‖deriv h θ‖ ≤ L) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ‖iterTransferOp lam n h θ - ∫ x in (0 : ℝ)..1, h x‖ ≤ L / (lam : ℝ) ^ n :=
  norm_iterTransferOp_sub_integral_le lam n hlam (lipschitz_of_deriv_le hh hL) hθ
theorem abs_iterTransferOpReal_sub_integral_le (lam n : ℕ) (hlam : 1 ≤ lam) {h : ℝ → ℝ}
    {L : ℝ} (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |h x - h y| ≤ L * |x - y|)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |iterTransferOpReal lam n h θ - ∫ x in (0 : ℝ)..1, h x| ≤ L / (lam : ℝ) ^ n := by
  simpa [← ofReal_iterTransferOpReal, integral_ofReal, ← Complex.ofReal_sub, Complex.norm_real]
    using norm_iterTransferOp_sub_integral_le lam n hlam (h := fun x ↦ (h x : ℂ)) (fun x hx y hy ↦
      by simpa [← Complex.ofReal_sub, Complex.norm_real] using hL x hx y hy) hθ
theorem abs_iterTransferOpReal_sub_integral_le_of_deriv (lam n : ℕ) (hlam : 1 ≤ lam)
    {h : ℝ → ℝ} {L : ℝ} (hh : ContDiff ℝ 1 h)
    (hL : ∀ θ ∈ Icc (0 : ℝ) 1, |deriv h θ| ≤ L) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |iterTransferOpReal lam n h θ - ∫ x in (0 : ℝ)..1, h x| ≤ L / (lam : ℝ) ^ n :=
  abs_iterTransferOpReal_sub_integral_le lam n hlam (lipschitz_of_deriv_le hh hL) hθ
/-- Exponential mixing with an explicit sup bound `M` on `‖h₁‖`. -/
theorem norm_integral_comp_mul_sub_mul_le_of_bound (lam n : ℕ) (hlam : 1 ≤ lam)
    {h₁ h₂ : ℝ → ℂ} (h₁_per : Function.Periodic h₁ 1) (h₁_cont : Continuous h₁)
    {M L : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖h₁ x‖ ≤ M)
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖h₂ x - h₂ y‖ ≤ L * |x - y|) :
    ‖(∫ θ in (0 : ℝ)..1, h₁ ((lam : ℝ) ^ n * θ) * h₂ θ) - (∫ x in (0 : ℝ)..1, h₁ x) *
        (∫ x in (0 : ℝ)..1, h₂ x)‖ ≤ M * L / (lam : ℝ) ^ n := by
  have hpow : ∀ {n : ℕ} {g : ℝ → ℂ}, ContinuousOn g (Icc 0 1) → ∫ θ in (0 : ℝ)..1,
      h₁ ((lam : ℝ) ^ n * θ) * g θ = ∫ θ in (0 : ℝ)..1, h₁ θ * iterTransferOp lam n g θ := by
    intro m; induction m with | zero => intro _ _; simp | succ m ih =>
      intro g hg
      have hp : Function.Periodic (fun x ↦ h₁ ((lam : ℝ) ^ m * x)) 1 := fun x ↦ by
        dsimp only; rw [mul_add, mul_one, ← Nat.cast_pow, ← nsmul_one, h₁_per.nsmul]
      rw [show (fun θ ↦ h₁ ((lam : ℝ) ^ (m + 1) * θ) * g θ) = fun θ ↦ h₁ ((lam : ℝ) ^ m *
          ((lam : ℝ) * θ)) * g θ from funext fun θ ↦ by rw [pow_succ', mul_assoc, mul_left_comm],
        integral_mul_comp_mul_eq_integral_mul_transferOp lam hlam hp
          (h₁_cont.comp (continuous_const.mul continuous_id)) hg,
        ih (continuousOn_transferOp lam hlam hg), ← iterTransferOp_one, ← iterTransferOp_add,
        Nat.add_comm 1 m]
  have hh₂ := continuousOn_of_lipschitz hL
  rw [hpow hh₂, ← intervalIntegral.integral_mul_const (∫ x in (0 : ℝ)..1, h₂ x) h₁, ← integral_sub
    (f := fun θ ↦ h₁ θ * iterTransferOp lam n h₂ θ) (g := fun θ ↦ h₁ θ * ∫ x in (0 : ℝ)..1, h₂ x)
    ((h₁_cont.continuousOn.mul (continuousOn_iterTransferOp lam n hlam
      hh₂)).intervalIntegrable_of_Icc zero_le_one)
    ((h₁_cont.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
  refine (norm_integral_le_of_norm_le_const (C := M * L / (lam : ℝ) ^ n) fun θ hθ ↦ ?_).trans_eq
    (by simp)
  rw [uIoc_of_le zero_le_one] at hθ; rw [← mul_sub, norm_mul, mul_div_assoc]
  exact mul_le_mul (hM θ ⟨hθ.1.le, hθ.2⟩) (norm_iterTransferOp_sub_integral_le lam n hlam hL
    ⟨hθ.1.le, hθ.2⟩) (norm_nonneg _) (le_trans (norm_nonneg _) (hM 0 (by simp)))

/-! ### 3. Twisted transfer operators and norms -/

/-- Twisted transfer operator `L_{λ, i φ} h(θ) = L_λ(e^{i φ} h)(θ)`. -/
@[nolint defsWithUnderscore]
noncomputable def twistedTransferOp (lam : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) (θ : ℝ) : ℂ :=
  transferOp lam (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ)) * h x) θ
theorem twistedTransferOp_def (lam : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) : twistedTransferOp lam φ h =
    transferOp lam (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ)) * h x) := by rfl
theorem twistedTransferOp_apply (lam : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) (θ : ℝ) : twistedTransferOp
    lam φ h θ = transferOp lam (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ)) * h x) θ := by rfl
/-- Birkhoff phase `S_n Φ(θ) = ∑_{k < n} Φ_k(λ^k θ)`. -/
@[nolint defsWithUnderscore]
noncomputable def birkhoffPhase (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, Φ k ((lam : ℝ) ^ k * θ)
theorem birkhoffPhase_def (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) :
    birkhoffPhase lam Φ n = fun θ ↦ ∑ k ∈ Finset.range n, Φ k ((lam : ℝ) ^ k * θ) := by rfl
theorem birkhoffPhase_apply (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    birkhoffPhase lam Φ n θ = ∑ k ∈ Finset.range n, Φ k ((lam : ℝ) ^ k * θ) := by rfl
@[simp] theorem birkhoffPhase_zero (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (θ : ℝ) :
    birkhoffPhase lam Φ 0 θ = 0 := by simp [birkhoffPhase_apply]
theorem birkhoffPhase_succ (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    birkhoffPhase lam Φ (n + 1) θ = birkhoffPhase lam Φ n θ + Φ n ((lam : ℝ) ^ n * θ) := by
  simp [birkhoffPhase_apply, Finset.sum_range_succ]
/-- Word Birkhoff phase `∑_{j=1}^n Φ_{n-j}(g_{a_j ... a_1}(θ))`. -/
@[nolint defsWithUnderscore]
noncomputable def wordBirkhoffPhase (lam : ℕ) (Φ : ℕ → ℝ → ℝ) {n : ℕ}
    (a : Fin n → Fin lam) (θ : ℝ) : ℝ :=
  ∑ k : Fin n, Φ (n - 1 - k.1) (wordBranch lam (wordPrefix a (k.1 + 1) (by omega)) θ)
theorem wordBirkhoffPhase_def (lam : ℕ) (Φ : ℕ → ℝ → ℝ) {n : ℕ} (a : Fin n → Fin lam) :
    wordBirkhoffPhase lam Φ a = fun θ ↦ ∑ k : Fin n,
      Φ (n - 1 - k.1) (wordBranch lam (wordPrefix a (k.1 + 1) (by omega)) θ) := by rfl
theorem wordBirkhoffPhase_apply (lam : ℕ) (Φ : ℕ → ℝ → ℝ) {n : ℕ} (a : Fin n → Fin lam) (θ : ℝ) :
    wordBirkhoffPhase lam Φ a θ = ∑ k : Fin n,
      Φ (n - 1 - k.1) (wordBranch lam (wordPrefix a (k.1 + 1) (by omega)) θ) := by rfl
@[simp] theorem wordBirkhoffPhase_zero (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (a : Fin 0 → Fin lam) (θ : ℝ) :
    wordBirkhoffPhase lam Φ a θ = 0 := by simp [wordBirkhoffPhase_apply]
theorem wordBirkhoffPhase_cons (lam : ℕ) (Φ : ℕ → ℝ → ℝ) {n : ℕ}
    (b : Fin lam) (a : Fin n → Fin lam) (θ : ℝ) : wordBirkhoffPhase lam Φ (Fin.cons b a) θ =
      Φ n (invBranch lam b θ) + wordBirkhoffPhase lam Φ a (invBranch lam b θ) := by
  rw [wordBirkhoffPhase_apply, wordBirkhoffPhase_apply, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) (by simp [wordBranch_one]; rfl) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hp : wordPrefix (Fin.cons b a) ((i.succ : ℕ) + 1) (by omega) =
      Fin.cons b (wordPrefix a (i.1 + 1) (by omega)) := by ext ⟨j, hj⟩; cases j <;> rfl
  rw [show n + 1 - 1 - (i.succ : ℕ) = n - 1 - i.1 by simp; omega, hp, wordBranch_cons]
theorem exp_birkhoffPhase_wordBranch (lam : ℕ) (hlam : 1 ≤ lam) (Φ : ℕ → ℝ → ℝ) {n : ℕ}
    (a : Fin n → Fin lam)
    (hper : ∀ k < n, Function.Periodic (fun x ↦ Complex.exp (Complex.I * (Φ k x : ℂ))) 1)
    (θ : ℝ) : Complex.exp (Complex.I * (birkhoffPhase lam Φ n (wordBranch lam a θ) : ℂ)) =
      Complex.exp (Complex.I * (wordBirkhoffPhase lam Φ a θ : ℂ)) := by
  rw [birkhoffPhase_apply, wordBirkhoffPhase_apply]; push_cast
  simp_rw [Finset.mul_sum, Complex.exp_sum]; rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun i _ ↦ ?_
  rw [Fin.revPerm_apply, periodic_comp_mul_wordBranch (hper i.1 i.2) lam hlam a i.2.le θ,
    show n - 1 - (Fin.rev i).1 = i.1 by rw [Fin.val_rev]; omega]
  have hm : n - i.1 = (Fin.rev i).1 + 1 := by rw [Fin.val_rev]; omega
  generalize_proofs h₁ h₂; clear hper; revert h₁ h₂; rw [hm]; intros; rfl
/-- Iterated twisted transfer operator `L_{λ, i Φ}^{⟨n⟩}`. -/
@[nolint defsWithUnderscore]
noncomputable def iterTwistedTransferOp (lam : ℕ) (Φ : ℕ → ℝ → ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, h => h | n + 1, h => twistedTransferOp lam (Φ n) (iterTwistedTransferOp lam Φ n h)
@[simp] theorem iterTwistedTransferOp_zero (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (h : ℝ → ℂ) :
    iterTwistedTransferOp lam Φ 0 h = h := by rfl
theorem iterTwistedTransferOp_succ (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (n : ℕ) (h : ℝ → ℂ) :
    iterTwistedTransferOp lam Φ (n + 1) h =
      twistedTransferOp lam (Φ n) (iterTwistedTransferOp lam Φ n h) := by rfl
theorem iterTwistedTransferOp_one (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (h : ℝ → ℂ) :
    iterTwistedTransferOp lam Φ 1 h = twistedTransferOp lam (Φ 0) h := by rfl
theorem iterTwistedTransferOp_add (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (m n : ℕ) (h : ℝ → ℂ) :
    iterTwistedTransferOp lam Φ (m + n) h =
      iterTwistedTransferOp lam (fun k ↦ Φ (k + m)) n (iterTwistedTransferOp lam Φ m h) := by
  induction n with | zero => simp | succ n ih =>
    rw [← Nat.add_assoc, iterTwistedTransferOp_succ, ih, iterTwistedTransferOp_succ, Nat.add_comm]
theorem iterTwistedTransferOp_eq_sum (lam : ℕ) (_hlam : 1 ≤ lam) (Φ : ℕ → ℝ → ℝ) (n : ℕ)
    (h : ℝ → ℂ) (θ : ℝ) : iterTwistedTransferOp lam Φ n h θ = (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ *
      ∑ a : Fin n → Fin lam, Complex.exp (Complex.I * (wordBirkhoffPhase lam Φ a θ : ℂ)) *
        h (wordBranch lam a θ) := by
  induction n generalizing θ with | zero => simp | succ n ih =>
    rw [iterTwistedTransferOp_succ, twistedTransferOp_apply, transferOp_apply]
    simp_rw [ih, mul_left_comm _ (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹, ← Finset.mul_sum]
    rw [← mul_assoc, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin lam)).sum_comp,
      Fintype.sum_prod_type, show ((lam : ℝ) : ℂ)⁻¹ * (((lam : ℝ) ^ n : ℝ) : ℂ)⁻¹ =
        (((lam : ℝ) ^ (n + 1) : ℝ) : ℂ)⁻¹ by push_cast; rw [pow_succ', mul_inv]]
    refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).trans <|
      Finset.sum_congr rfl fun a _ ↦ by
        simp only [Fin.consEquiv_apply, wordBirkhoffPhase_cons, wordBranch_cons]
        push_cast; rw [mul_add, Complex.exp_add]; ring)
private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
/-- Pointwise Cauchy–Schwarz bound: `‖L_{λ, iΦ}^{⟨n⟩} h(θ)‖² ≤ L_λ^n(|h|²)(θ)`. -/
theorem norm_sq_iterTwistedTransferOp_le_iterTransferOpReal (lam : ℕ) (hlam : 1 ≤ lam)
    (Φ : ℕ → ℝ → ℝ) (n : ℕ) (h : ℝ → ℂ) (θ : ℝ) : ‖iterTwistedTransferOp lam Φ n h θ‖ ^ 2 ≤
      iterTransferOpReal lam n (fun x ↦ ‖h x‖ ^ 2) θ := by
  have hlam0 : (lam : ℝ) ≠ 0 := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Fin lam))
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖h (wordBranch lam a θ)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at hcs
  rw [iterTwistedTransferOp_eq_sum lam hlam, iterTransferOpReal_apply, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun a _ ↦ by rw [norm_mul, norm_exp_I_mul_real, one_mul])) 2).trans hcs)
    (by positivity)).trans_eq (by field_simp)
/-- Sup norm `‖h‖_{∞,[0,1]}` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def supNormIcc (h : ℝ → ℂ) : ℝ := sSup ((fun θ ↦ ‖h θ‖) '' Icc (0 : ℝ) 1)
theorem supNormIcc_def (h : ℝ → ℂ) : supNormIcc h = sSup ((fun θ ↦ ‖h θ‖) '' Icc 0 1) := by rfl
theorem supNormIcc_nonneg (h : ℝ → ℂ) : 0 ≤ supNormIcc h :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
theorem norm_le_supNormIcc {h : ℝ → ℂ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖h θ‖ ≤ supNormIcc h :=
  supNormIcc_def h ▸ le_csSup (isCompact_Icc.bddAbove_image hh.norm) ⟨θ, hθ, rfl⟩
theorem supNormIcc_le {h : ℝ → ℂ} {M : ℝ} (hM : ∀ θ ∈ Icc (0 : ℝ) 1, ‖h θ‖ ≤ M) :
    supNormIcc h ≤ M := supNormIcc_def h ▸ csSup_le ⟨‖h 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  (by rintro y ⟨θ, hθ, rfl⟩; exact hM θ hθ)
@[simp] theorem supNormIcc_const (c : ℂ) : supNormIcc (fun _ ↦ c) = ‖c‖ := le_antisymm
  (supNormIcc_le fun _ _ ↦ le_rfl) (norm_le_supNormIcc continuousOn_const ⟨le_rfl, zero_le_one⟩)
/-- `C¹` norm `‖h‖_{C¹} = ‖h‖_∞ + ‖h'‖_∞` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def c1NormIcc (h : ℝ → ℂ) : ℝ := supNormIcc h + supNormIcc (deriv h)
theorem c1NormIcc_def (h : ℝ → ℂ) : c1NormIcc h = supNormIcc h + supNormIcc (deriv h) := by rfl
theorem c1NormIcc_nonneg (h : ℝ → ℂ) : 0 ≤ c1NormIcc h :=
  add_nonneg (supNormIcc_nonneg h) (supNormIcc_nonneg (deriv h))
/-- Frequency-weighted norm `‖h‖_{1,t} = ‖h‖_∞ + ‖h'‖_∞ / t` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def c1WeightedNorm (t : ℝ) (h : ℝ → ℂ) : ℝ :=
  supNormIcc h + supNormIcc (deriv h) / t
theorem c1WeightedNorm_def (t : ℝ) (h : ℝ → ℂ) :
    c1WeightedNorm t h = supNormIcc h + supNormIcc (deriv h) / t := by rfl
theorem c1WeightedNorm_nonneg {t : ℝ} (ht : 0 ≤ t) (h : ℝ → ℂ) : 0 ≤ c1WeightedNorm t h :=
  add_nonneg (supNormIcc_nonneg h) (div_nonneg (supNormIcc_nonneg (deriv h)) ht)
/-- Sup of `C¹` derivatives across a phase sequence `Φ`. -/
@[nolint defsWithUnderscore]
noncomputable def phaseDerivSup (Φ : ℕ → ℝ → ℝ) : ℝ :=
  ⨆ n : ℕ, sSup ((fun θ ↦ |deriv (Φ n) θ|) '' Icc (0 : ℝ) 1)
theorem phaseDerivSup_def (Φ : ℕ → ℝ → ℝ) : phaseDerivSup Φ =
    ⨆ n : ℕ, sSup ((fun θ ↦ |deriv (Φ n) θ|) '' Icc (0 : ℝ) 1) := by rfl
theorem abs_deriv_le_phaseDerivSup {Φ : ℕ → ℝ → ℝ} (hΦ : ∀ k, ContDiff ℝ 1 (Φ k))
    (hbdd : BddAbove (Set.range fun k ↦ sSup ((fun θ ↦ |deriv (Φ k) θ|) '' Icc (0 : ℝ) 1)))
    (k : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : |deriv (Φ k) θ| ≤ phaseDerivSup Φ :=
  (le_csSup (isCompact_Icc.bddAbove_image ((hΦ k).continuous_deriv le_rfl).abs.continuousOn)
    ⟨θ, hθ, rfl⟩).trans (le_ciSup hbdd k)
theorem norm_integral_comp_mul_sub_mul_le (lam n : ℕ) (hlam : 1 ≤ lam)
    {h₁ h₂ : ℝ → ℂ} (h₁_per : Function.Periodic h₁ 1) (h₁_cont : Continuous h₁) {L : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖h₂ x - h₂ y‖ ≤ L * |x - y|) :
    ‖(∫ θ in (0 : ℝ)..1, h₁ ((lam : ℝ) ^ n * θ) * h₂ θ) - (∫ x in (0 : ℝ)..1, h₁ x) *
        (∫ x in (0 : ℝ)..1, h₂ x)‖ ≤ supNormIcc h₁ * L / (lam : ℝ) ^ n :=
  norm_integral_comp_mul_sub_mul_le_of_bound lam n hlam h₁_per h₁_cont
    (fun _ hx ↦ norm_le_supNormIcc h₁_cont.continuousOn hx) hL

/-! ### 4. Lasota–Yorke estimates -/

theorem contDiff_iterTwistedTransferOp (lam : ℕ) (Φ : ℕ → ℝ → ℝ) (n : ℕ)
    (hΦ : ∀ k, ContDiff ℝ 1 (Φ k)) {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (iterTwistedTransferOp lam Φ n h) := by
  induction n with | zero => exact hh | succ n ih =>
    rw [iterTwistedTransferOp_succ, twistedTransferOp_def, transferOp_def]
    exact contDiff_const.mul (ContDiff.sum fun a _ ↦ ((Complex.contDiff_exp.of_le le_top).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((hΦ n).comp
        (contDiff_invBranch lam a))))).mul (ih.comp (contDiff_invBranch lam a)))
theorem norm_iterTwistedTransferOp_le (lam : ℕ) (hlam : 1 ≤ lam) (Φ : ℕ → ℝ → ℝ) (n : ℕ)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖iterTwistedTransferOp lam Φ n h θ‖ ≤ supNormIcc h :=
  (iterTwistedTransferOp_eq_sum lam hlam Φ n h θ).symm ▸ norm_inv_pow_mul_sum_le hlam fun a ↦ by
    rw [norm_mul, norm_exp_I_mul_real, one_mul]
    exact norm_le_supNormIcc hh (wordBranch_mem_Icc lam hlam a hθ)
theorem hasDerivAt_wordBirkhoffPhase (lam : ℕ) (Φ : ℕ → ℝ → ℝ) {n : ℕ}
    (hΦ : ∀ k < n, Differentiable ℝ (Φ k)) (a : Fin n → Fin lam) (θ : ℝ) :
    HasDerivAt (wordBirkhoffPhase lam Φ a) (∑ k : Fin n, deriv (Φ (n - 1 - k.1))
      (wordBranch lam (wordPrefix a (k.1 + 1) (by omega)) θ) * ((lam : ℝ) ^ (k.1 + 1))⁻¹) θ :=
  wordBirkhoffPhase_def lam Φ a ▸ HasDerivAt.fun_sum fun k _ ↦ by
    simpa [Function.comp_def] using ((hΦ (n - 1 - k.1) (by omega) _).hasDerivAt).comp θ
      (hasDerivAt_wordBranch lam (wordPrefix a (k.1 + 1) (by omega)) θ)
theorem iteratedDeriv_wordBirkhoffPhase (lam : ℕ) (Φ : ℕ → ℝ → ℝ) {n : ℕ} (k : ℕ)
    (hΦ : ∀ j < n, ContDiff ℝ k (Φ j)) (a : Fin n → Fin lam) (θ : ℝ) :
    iteratedDeriv k (wordBirkhoffPhase lam Φ a) θ = ∑ r : Fin n, ((lam : ℝ) ^ ((r.1 + 1) * k))⁻¹
      * iteratedDeriv k (Φ (n - 1 - r.1))
        (wordBranch lam (wordPrefix a (r.1 + 1) (by omega)) θ) := by
  rw [wordBirkhoffPhase_def, _root_.iteratedDeriv_fun_sum fun r _ ↦
    ((hΦ (n - 1 - r.1) (by omega)).comp (contDiff_wordBranch lam _)).contDiffAt]
  exact Finset.sum_congr rfl fun r _ ↦ iteratedDeriv_wordBranch_comp lam _ (hΦ _ (by omega)) θ
private lemma geom_inv_sum_le {lam n : ℕ} (hlam : 2 ≤ lam) :
    ∑ k : Fin n, ((lam : ℝ) ^ (k.1 + 1))⁻¹ ≤ 2 / (lam : ℝ) := by
  have h2 : (2 : ℝ) ≤ lam := Nat.cast_le.mpr hlam
  have htel : ∀ m : ℕ, ((lam : ℝ) - 1) * ∑ k ∈ Finset.range m, ((lam : ℝ) ^ (k + 1))⁻¹ =
      1 - ((lam : ℝ) ^ m)⁻¹ := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; field_simp; ring
  have hS : 0 ≤ ∑ k : Fin n, ((lam : ℝ) ^ (k.1 + 1))⁻¹ := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith [htel n, Fin.sum_univ_eq_sum_range (fun k ↦ ((lam : ℝ) ^ (k + 1))⁻¹) (n := n),
    inv_nonneg.mpr (pow_nonneg (by positivity : (0 : ℝ) ≤ lam) n)]
/-- Lasota–Yorke estimate for `iterTwistedTransferOp` on `C¹([0, 1], ℂ)`. -/
theorem lasota_yorke (lam : ℕ) (hlam : 2 ≤ lam) (Φ : ℕ → ℝ → ℝ) (n : ℕ) {M : ℝ}
    (hΦ : ∀ k, ContDiff ℝ 1 (Φ k))
    (hM : ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1, |deriv (Φ k) θ| ≤ M) {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (iterTwistedTransferOp lam Φ n h) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖iterTwistedTransferOp lam Φ n h θ‖ ≤ supNormIcc h) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖deriv (iterTwistedTransferOp lam Φ n h) θ‖ ≤
        (2 / (lam : ℝ)) * M * supNormIcc h + ((lam : ℝ) ^ n)⁻¹ * supNormIcc (deriv h)) := by
  have hlam1 : 1 ≤ lam := by omega
  refine ⟨contDiff_iterTwistedTransferOp lam Φ n hΦ hh,
    fun _ ↦ norm_iterTwistedTransferOp_le lam hlam1 Φ n hh.continuous.continuousOn, fun θ hθ ↦ ?_⟩
  rw [funext (iterTwistedTransferOp_eq_sum lam hlam1 Φ n h), (HasDerivAt.const_mul _
    (HasDerivAt.fun_sum fun a _ ↦ (((hasDerivAt_wordBirkhoffPhase lam Φ (fun k _ ↦
    (hΦ k).differentiable one_ne_zero) a θ).ofReal_comp.const_mul Complex.I).cexp.fun_mul
    (hasDerivAt_comp_wordBranch lam a (hh.differentiable one_ne_zero _).hasDerivAt)))).deriv]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0 (by simp))
  refine norm_inv_pow_mul_sum_le hlam1 fun a ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hdP : |∑ k : Fin n, deriv (Φ (n - 1 - k.1)) (wordBranch lam (wordPrefix a (k.1 + 1)
        (by omega)) θ) * ((lam : ℝ) ^ (k.1 + 1))⁻¹| ≤ 2 / (lam : ℝ) * M := by
      calc |∑ k : Fin n, deriv (Φ (n - 1 - k.1)) (wordBranch lam (wordPrefix a (k.1 + 1)
            (by omega)) θ) * ((lam : ℝ) ^ (k.1 + 1))⁻¹|
          ≤ ∑ k : Fin n, |deriv (Φ (n - 1 - k.1)) (wordBranch lam (wordPrefix a (k.1 + 1)
              (by omega)) θ) * ((lam : ℝ) ^ (k.1 + 1))⁻¹| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin n, M * ((lam : ℝ) ^ (k.1 + 1))⁻¹ := Finset.sum_le_sum fun k _ ↦ by
            have hinv : (0 : ℝ) ≤ ((lam : ℝ) ^ (k.1 + 1))⁻¹ := by positivity
            rw [abs_mul, abs_of_nonneg hinv]
            exact mul_le_mul_of_nonneg_right
              (hM _ _ (wordBranch_mem_Icc lam hlam1 _ hθ)) hinv
        _ = (∑ k : Fin n, ((lam : ℝ) ^ (k.1 + 1))⁻¹) * M := by
            rw [← Finset.mul_sum, mul_comm]
        _ ≤ 2 / (lam : ℝ) * M := mul_le_mul_of_nonneg_right (geom_inv_sum_le hlam) hM0
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, norm_exp_I_mul_real, one_mul]
    exact mul_le_mul hdP (norm_le_supNormIcc hh.continuous.continuousOn
      (wordBranch_mem_Icc lam hlam1 a hθ)) (norm_nonneg _) (by positivity)
  · simpa [norm_mul, norm_exp_I_mul_real, norm_smul, Real.norm_of_nonneg (by positivity :
        (0 : ℝ) ≤ ((lam : ℝ) ^ n)⁻¹)] using mul_le_mul_of_nonneg_left (norm_le_supNormIcc
      (hh.continuous_deriv le_rfl).continuousOn (wordBranch_mem_Icc lam hlam1 a hθ))
      (by positivity)
theorem lasota_yorke_of_phaseDerivSup (lam : ℕ) (hlam : 2 ≤ lam) (Φ : ℕ → ℝ → ℝ) (n : ℕ)
    (hΦ : ∀ k, ContDiff ℝ 1 (Φ k))
    (hbdd : BddAbove (Set.range fun k ↦ sSup ((fun θ ↦ |deriv (Φ k) θ|) '' Icc (0 : ℝ) 1)))
    {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (iterTwistedTransferOp lam Φ n h) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖iterTwistedTransferOp lam Φ n h θ‖ ≤ supNormIcc h) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, ‖deriv (iterTwistedTransferOp lam Φ n h) θ‖ ≤
        (2 / (lam : ℝ)) * phaseDerivSup Φ * supNormIcc h +
          ((lam : ℝ) ^ n)⁻¹ * supNormIcc (deriv h)) :=
  lasota_yorke lam hlam Φ n hΦ (fun k _ hθ ↦ abs_deriv_le_phaseDerivSup hΦ hbdd k hθ) hh
theorem c1WeightedNorm_iterTwistedTransferOp_le (lam : ℕ) (hlam : 2 ≤ lam) (Φ : ℕ → ℝ → ℝ)
    (n : ℕ) {M t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) (hΦ : ∀ k, ContDiff ℝ 1 (Φ k))
    (hM : ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1, |deriv (Φ k) θ| ≤ M) {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h) :
    c1WeightedNorm (t * μ ^ n) (iterTwistedTransferOp lam Φ n h) ≤
      (1 + (2 / (lam : ℝ)) * M / (t * μ ^ n)) * supNormIcc h +
        (μ ^ n * (lam : ℝ) ^ n)⁻¹ * (supNormIcc (deriv h) / t) := by
  have ⟨_, h0, h1⟩ := lasota_yorke lam hlam Φ n hΦ hM hh
  have hs0 : 0 < t * μ ^ n := mul_pos ht (pow_pos hμ n)
  exact c1WeightedNorm_def _ _ ▸ (add_le_add (supNormIcc_le h0)
    (div_le_div_of_nonneg_right (supNormIcc_le h1) hs0.le)).trans_eq (by field_simp; ring)

/-! ### 5. Base-`λ` decomposition and oscillatory integral reduction -/

/-- Successive Euclidean quotients `m^{(k)}` of `m : ℤ` in base `λ`. -/
@[nolint defsWithUnderscore]
def baseQuot (lam : ℕ) (m : ℤ) : ℕ → ℤ | 0 => m | k + 1 => baseQuot lam m k / (lam : ℤ)
@[simp] theorem baseQuot_zero (lam : ℕ) (m : ℤ) : baseQuot lam m 0 = m := by rfl
theorem baseQuot_succ (lam : ℕ) (m : ℤ) (k : ℕ) :
    baseQuot lam m (k + 1) = baseQuot lam m k / (lam : ℤ) := by rfl
theorem baseQuot_add (lam : ℕ) (m : ℤ) (k j : ℕ) :
    baseQuot lam m (k + j) = baseQuot lam (baseQuot lam m k) j := by
  induction j with | zero => rfl | succ j ih => rw [← Nat.add_assoc, baseQuot_succ, ih]; rfl
/-- `k`-th base-`λ` Euclidean digit `m_k = m^{(k)} mod λ` of `m : ℤ`. -/
@[nolint defsWithUnderscore]
def baseDigit (lam : ℕ) (m : ℤ) (k : ℕ) : ℤ := baseQuot lam m k % (lam : ℤ)
theorem baseDigit_def (lam : ℕ) (m : ℤ) :
    baseDigit lam m = fun k ↦ baseQuot lam m k % (lam : ℤ) := by rfl
theorem baseDigit_apply (lam : ℕ) (m : ℤ) (k : ℕ) :
    baseDigit lam m k = baseQuot lam m k % (lam : ℤ) := by rfl
theorem baseQuot_eq_digit_add_mul (lam : ℕ) (m : ℤ) (k : ℕ) :
    baseQuot lam m k = baseDigit lam m k + (lam : ℤ) * baseQuot lam m (k + 1) :=
  baseDigit_apply lam m k ▸ baseQuot_succ lam m k ▸ (Int.emod_add_mul_ediv _ _).symm
theorem baseDigit_nonneg (lam : ℕ) (hlam : 1 ≤ lam) (m : ℤ) (k : ℕ) : 0 ≤ baseDigit lam m k :=
  Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (by omega))
theorem baseDigit_lt (lam : ℕ) (hlam : 1 ≤ lam) (m : ℤ) (k : ℕ) :
    baseDigit lam m k < (lam : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hlam)
theorem abs_baseDigit_le (lam : ℕ) (hlam : 1 ≤ lam) (m : ℤ) (k : ℕ) :
    |baseDigit lam m k| ≤ (lam : ℤ) - 1 := by
  rw [abs_of_nonneg (baseDigit_nonneg lam hlam m k)]; have := baseDigit_lt lam hlam m k; omega
theorem baseDigit_add (lam : ℕ) (m : ℤ) (k j : ℕ) :
    baseDigit lam m (k + j) = baseDigit lam (baseQuot lam m k) j := by
  simp [baseDigit_apply, baseQuot_add]
/-- Phase sequence `Φ(t, m)_k(θ) = t μ^k φ(θ) + 2π m_k θ`. -/
@[nolint defsWithUnderscore]
noncomputable def weierstrassPhaseSeq (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ)
    (k : ℕ) (θ : ℝ) : ℝ := t * μ ^ k * φ θ + 2 * Real.pi * (baseDigit lam m k : ℝ) * θ
theorem weierstrassPhaseSeq_def (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ) (k : ℕ) :
    weierstrassPhaseSeq φ μ lam t m k =
      fun θ ↦ t * μ ^ k * φ θ + 2 * Real.pi * (baseDigit lam m k : ℝ) * θ := by rfl
theorem weierstrassPhaseSeq_apply (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ) (k : ℕ)
    (θ : ℝ) : weierstrassPhaseSeq φ μ lam t m k θ =
      t * μ ^ k * φ θ + 2 * Real.pi * (baseDigit lam m k : ℝ) * θ := by rfl
theorem weierstrassPhaseSeq_shift (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ) (k j : ℕ) :
    weierstrassPhaseSeq φ μ lam t m (k + j) =
      weierstrassPhaseSeq φ μ lam (t * μ ^ j) (baseQuot lam m j) k := by
  ext θ; simp only [weierstrassPhaseSeq_apply, Nat.add_comm k j, baseDigit_add, pow_add]; ring
theorem weierstrassPhaseSeq_contDiff (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ)
    {r : WithTop ℕ∞} (hφ : ContDiff ℝ r φ) (k : ℕ) :
    ContDiff ℝ r (weierstrassPhaseSeq φ μ lam t m k) :=
  weierstrassPhaseSeq_def φ μ lam t m k ▸
    (contDiff_const.mul hφ).add (contDiff_const.mul contDiff_id)
theorem weierstrassPhaseSeq_deriv_le (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : 1 ≤ lam) (ht : 0 ≤ t) (hφ : ContDiff ℝ 1 φ)
    {supDeriv : ℝ} (hsup : ∀ θ ∈ Icc (0 : ℝ) 1, |deriv φ θ| ≤ supDeriv)
    (k : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |deriv (weierstrassPhaseSeq φ μ lam t m k) θ| ≤ t * supDeriv + 2 * Real.pi * lam := by
  rw [weierstrassPhaseSeq_def, (((hφ.differentiable one_ne_zero θ).hasDerivAt.const_mul
    (t * μ ^ k)).fun_add ((hasDerivAt_id' θ).const_mul _)).deriv, mul_one]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg ht (pow_nonneg hμ0 k))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hμ0 hμ1) ht) (hsup θ hθ)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg
      (by exact_mod_cast baseDigit_nonneg lam hlam m k)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (baseDigit_lt lam hlam m k).le)
      (by positivity)
theorem iteratedDeriv_weierstrassPhaseSeq (φ : ℝ → ℝ) (μ : ℝ) (lam : ℕ) (t : ℝ) (m : ℤ)
    (j : ℕ) {k : ℕ} (hk : 2 ≤ k) (hφ : ContDiff ℝ k φ) (θ : ℝ) :
    iteratedDeriv k (weierstrassPhaseSeq φ μ lam t m j) θ = t * μ ^ j * iteratedDeriv k φ θ := by
  rcases Nat.exists_eq_add_of_le hk with ⟨r, rfl⟩
  rw [weierstrassPhaseSeq_def, _root_.iteratedDeriv_fun_add (f := fun x ↦ t * μ ^ j * φ x)
    (g := fun x ↦ 2 * Real.pi * (baseDigit lam m j : ℝ) * x) (contDiff_const.mul hφ).contDiffAt
    (contDiff_const.mul contDiff_id).contDiffAt, iteratedDeriv_const_mul _ hφ.contDiffAt,
    iteratedDeriv_const_mul _ contDiffAt_id, show iteratedDeriv (2 + r) (fun x : ℝ ↦ x) θ = 0 by
      rw [Nat.add_comm 2 r, iteratedDeriv_succ', iteratedDeriv_succ']; simp, mul_zero, add_zero]
theorem iteratedDeriv_wordBirkhoffPhase_weierstrass (φ : ℝ → ℝ) (μ : ℝ) (hμ : μ ≠ 0)
    (lam : ℕ) (t : ℝ) (m : ℤ) {n k : ℕ} (hk : 2 ≤ k) (hφ : ContDiff ℝ k φ)
    (a : Fin n → Fin lam) (θ : ℝ) :
    iteratedDeriv k (wordBirkhoffPhase lam (weierstrassPhaseSeq φ μ lam t m) a) θ =
      t * μ ^ n * ∑ r : Fin n, iteratedDeriv k φ (wordBranch lam
        (wordPrefix a (r.1 + 1) (by omega)) θ) / (μ * (lam : ℝ) ^ k) ^ (r.1 + 1) := by
  rw [iteratedDeriv_wordBirkhoffPhase lam _ k (fun j _ ↦
    weierstrassPhaseSeq_contDiff φ μ lam t m hφ j) a θ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by
    rw [iteratedDeriv_weierstrassPhaseSeq φ μ lam t m (n - 1 - r.1) hk hφ, mul_pow,
      show μ ^ n = μ ^ (n - 1 - r.1) * μ ^ (r.1 + 1) by rw [← pow_add]; congr 1; omega,
      show (lam : ℝ) ^ ((r.1 + 1) * k) = ((lam : ℝ) ^ k) ^ (r.1 + 1) by rw [mul_comm, pow_mul]]
    field_simp
private lemma continuous_weierstrass_iter (lam : ℕ) (φ : ℝ → ℝ) (μ t : ℝ) (m : ℤ) (n : ℕ)
    (hφ : Continuous φ) :
    Continuous (iterTwistedTransferOp lam (weierstrassPhaseSeq φ μ lam t m) n (fun _ ↦ 1)) := by
  induction n with | zero => exact continuous_const | succ n ih =>
    rw [iterTwistedTransferOp_succ, twistedTransferOp_def, transferOp_def]
    simp_rw [invBranch_def, weierstrassPhaseSeq_def]; fun_prop
private lemma norm_exp_two_pi_I_mul (z : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (z : ℂ) * (x : ℂ) =
    Complex.I * ((2 * Real.pi * (z : ℝ) * x : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_real]
/-- Reduction of the Weierstrass oscillatory integral to an `n`-step twisted transfer operator. -/
theorem oscIntegral_eq_integral_iterTwisted (lam : ℕ) (hlam : 1 ≤ lam) (φ W : ℝ → ℝ) (μ : ℝ)
    (hW_per : Function.Periodic W 1) (hW_cont : Continuous W) (hφ_cont : Continuous φ)
    (hauto : ∀ θ, W θ = φ θ + μ * W ((lam : ℝ) * θ)) (t : ℝ) (m : ℤ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * W θ : ℂ)) * Complex.exp (2 * Real.pi *
        Complex.I * (m : ℂ) * (θ : ℂ)) = ∫ θ in (0 : ℝ)..1, iterTwistedTransferOp lam
        (weierstrassPhaseSeq φ μ lam t m) n (fun _ ↦ 1) θ * Complex.exp (Complex.I * (t * μ ^ n *
        W θ : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (baseQuot lam m n : ℂ) * (θ : ℂ)) := by
  induction n with | zero => simp | succ n ih =>
    let Φ := weierstrassPhaseSeq φ μ lam t m; let g := iterTwistedTransferOp lam Φ n (fun _ ↦ 1)
    let h₁ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (t * μ ^ (n + 1) * W x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (baseQuot lam m (n + 1) : ℂ) * x)
    let h₂ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (Φ n x : ℂ)) * g x
    have hΦ : Continuous (Φ n) := by simp only [Φ, weierstrassPhaseSeq_def]; fun_prop
    have hg := continuous_weierstrass_iter lam φ μ t m n hφ_cont
    rw [ih, integral_congr (μ := volume) fun θ _ ↦ show g θ * Complex.exp (Complex.I *
        (t * μ ^ n * W θ : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (baseQuot lam m n : ℂ) *
        θ) = h₁ ((lam : ℝ) * θ) * h₂ θ by
        dsimp only [h₁, h₂, Φ]; rw [hauto θ, baseQuot_eq_digit_add_mul lam m n,
          weierstrassPhaseSeq_apply, mul_assoc (g θ), ← Complex.exp_add, mul_comm (g θ),
          ← mul_assoc _ _ (g θ), ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; rw [pow_succ']; ring,
      integral_mul_comp_mul_eq_integral_mul_transferOp lam hlam (fun x ↦ by
        dsimp only [h₁]; rw [hW_per x, show 2 * Real.pi * Complex.I * (baseQuot lam m (n + 1) : ℂ)
          * ((x + 1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (baseQuot lam m (n + 1) : ℂ) * x +
          (baseQuot lam m (n + 1) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
        (by dsimp only [h₁]; fun_prop) (by dsimp only [h₂]; fun_prop : Continuous h₂).continuousOn]
    exact integral_congr (μ := volume) fun θ _ ↦ by
      change h₁ θ * iterTwistedTransferOp lam Φ (n + 1) (fun _ ↦ 1) θ = _; ring
private lemma intervalIntegral_sq_le_integral_sq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ θ in (0 : ℝ)..1, f θ) ^ 2 ≤ ∫ θ in (0 : ℝ)..1, (f θ) ^ 2 := by
  let c : ℝ := ∫ θ in (0 : ℝ)..1, f θ
  have hf1 : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hf2 : IntervalIntegrable (fun θ ↦ (f θ) ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..1, ((f θ) ^ 2 - 2 * c * f θ + c ^ 2) :=
    integral_nonneg zero_le_one fun θ _ ↦
      (by ring : (f θ) ^ 2 - 2 * c * f θ + c ^ 2 = (f θ - c) ^ 2) ▸ sq_nonneg _
  rw [integral_add (hf2.sub (hf1.const_mul _)) intervalIntegrable_const,
    integral_sub hf2 (hf1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul] at hnn; linarith
/-- Cauchy–Schwarz reduction of the Weierstrass oscillatory integral to the `L²` norm. -/
theorem norm_oscIntegral_le_L2_iterTwisted (lam : ℕ) (hlam : 1 ≤ lam) (φ W : ℝ → ℝ) (μ : ℝ)
    (hW_per : Function.Periodic W 1) (hW_cont : Continuous W) (hφ_cont : Continuous φ)
    (hauto : ∀ θ, W θ = φ θ + μ * W ((lam : ℝ) * θ)) (t : ℝ) (m : ℤ) (n : ℕ) :
    ‖∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * W θ : ℂ)) * Complex.exp (2 * Real.pi *
        Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ Real.sqrt (∫ θ in (0 : ℝ)..1,
        ‖iterTwistedTransferOp lam (weierstrassPhaseSeq φ μ lam t m) n (fun _ ↦ 1) θ‖ ^ 2) := by
  rw [oscIntegral_eq_integral_iterTwisted lam hlam φ W μ hW_per hW_cont hφ_cont hauto t m n]
  refine Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (norm_nonneg _)
    ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq (integral_congr
      fun θ _ ↦ by simp only [norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        norm_exp_I_mul_real, norm_exp_two_pi_I_mul, mul_one])) 2).trans
    (intervalIntegral_sq_le_integral_sq
      (continuous_weierstrass_iter lam φ μ t m n hφ_cont).norm.continuousOn))
theorem norm_oscIntegral_le_supNorm_iterTwisted (lam : ℕ) (hlam : 1 ≤ lam) (φ W : ℝ → ℝ) (μ : ℝ)
    (hW_per : Function.Periodic W 1) (hW_cont : Continuous W) (hφ_cont : Continuous φ)
    (hauto : ∀ θ, W θ = φ θ + μ * W ((lam : ℝ) * θ)) (t : ℝ) (m : ℤ) (n : ℕ) :
    ‖∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * W θ : ℂ)) * Complex.exp (2 * Real.pi *
        Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ supNormIcc (iterTwistedTransferOp lam
        (weierstrassPhaseSeq φ μ lam t m) n (fun _ ↦ 1)) := by
  rw [oscIntegral_eq_integral_iterTwisted lam hlam φ W μ hW_per hW_cont hφ_cont hauto t m n]
  refine (norm_integral_le_of_norm_le_const (C := supNormIcc (iterTwistedTransferOp lam
      (weierstrassPhaseSeq φ μ lam t m) n (fun _ ↦ 1))) fun θ hθ ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hθ
  simpa only [norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, norm_exp_I_mul_real,
    norm_exp_two_pi_I_mul, mul_one] using norm_le_supNormIcc
    (continuous_weierstrass_iter lam φ μ t m n hφ_cont).continuousOn ⟨hθ.1.le, hθ.2⟩
/-- Complex triple-sum `L²` expansion of `iterTwistedTransferOp` at depth `k : ℕ`. -/
theorem integral_norm_sq_iterTwistedTransferOp_eq_sum_complex (lam : ℕ) (hlam : 1 ≤ lam)
    (Φ : ℕ → ℝ → ℝ) (n k : ℕ) {h : ℝ → ℂ} (hΦ : ∀ j < n, ContinuousOn (Φ j) (Icc 0 1))
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ((∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam Φ n h θ‖ ^ 2 : ℝ) : ℂ) =
      (((lam : ℝ) ^ (2 * n + k) : ℝ)⁻¹ : ℂ) * ∑ a : Fin n → Fin lam, ∑ b : Fin n → Fin lam,
        ∑ c : Fin k → Fin lam, ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((wordBirkhoffPhase
          lam Φ a (wordBranch lam c θ) - wordBirkhoffPhase lam Φ b (wordBranch lam c θ) : ℝ) :
          ℂ)) * h (wordBranch lam (Fin.append c a) θ) *
          starRingEnd ℂ (h (wordBranch lam (Fin.append c b) θ)) := by
  let I : Set ℝ := Icc 0 1
  let F (a : Fin n → Fin lam) (x : ℝ) : ℂ :=
    Complex.exp (Complex.I * (wordBirkhoffPhase lam Φ a x : ℂ)) * h (wordBranch lam a x)
  have hwb {m} (w : Fin m → Fin lam) : ContinuousOn (wordBranch lam w) I :=
    (contDiff_wordBranch lam w (m := 1)).continuous.continuousOn
  have hwm {m} (w : Fin m → Fin lam) : MapsTo (wordBranch lam w) I I :=
    fun _ hθ ↦ wordBranch_mem_Icc lam hlam w hθ
  have hF (a) : ContinuousOn (F a) I := (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (wordBirkhoffPhase_def lam Φ a ▸
      continuousOn_finsetSum Finset.univ fun r _ ↦ (hΦ _ (by omega)).comp (hwb _)
        (hwm _)))).cexp.mul (hh.comp (hwb a) (hwm a))
  let G (x : ℝ) : ℂ := (((lam : ℝ) ^ (2 * n) : ℝ) : ℂ)⁻¹ *
    ∑ a : Fin n → Fin lam, ∑ b : Fin n → Fin lam, F a x * starRingEnd ℂ (F b x)
  have hG_eq : (fun x ↦ ((‖iterTwistedTransferOp lam Φ n h x‖ ^ 2 : ℝ) : ℂ)) = G := by
    ext x; rw [iterTwistedTransferOp_eq_sum lam hlam, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (lam : ℝ) ^ n), mul_pow, inv_pow, ← pow_mul,
      mul_comm n 2, Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]; dsimp only [G, F]; rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hG : ContinuousOn G I := continuousOn_const.mul (continuousOn_finsetSum Finset.univ
    fun a _ ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      (hF a).mul (Complex.continuous_conj.comp_continuousOn (hF b)))
  let H (p : (Fin n → Fin lam) × (Fin n → Fin lam) × (Fin k → Fin lam)) (θ : ℝ) : ℂ :=
    F p.1 (wordBranch lam p.2.2 θ) * starRingEnd ℂ (F p.2.1 (wordBranch lam p.2.2 θ))
  have hH (p) : ContinuousOn (H p) I := ((hF p.1).comp (hwb p.2.2) (hwm p.2.2)).mul
    (Complex.continuous_conj.comp_continuousOn ((hF p.2.1).comp (hwb p.2.2) (hwm p.2.2)))
  have hbody (θ : ℝ) : iterTransferOp lam k G θ = (((lam : ℝ) ^ (2 * n + k) : ℝ)⁻¹ : ℂ) *
      ∑ p, H p θ := by
    rw [iterTransferOp_apply]; dsimp only [G, H]; rw [← Finset.mul_sum, ← mul_assoc,
      show (((lam : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (((lam : ℝ) ^ (2 * n) : ℝ) : ℂ)⁻¹ =
        (((lam : ℝ) ^ (2 * n + k) : ℝ)⁻¹ : ℂ) by push_cast; rw [add_comm, pow_add, mul_inv]]
    congr 1; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [← integral_ofReal, hG_eq, ← integral_iterTransferOp lam k hlam hG,
    integral_congr fun θ _ ↦ hbody θ, intervalIntegral.integral_const_mul,
    integral_finsetSum fun p _ ↦ (hH p).intervalIntegrable_of_Icc zero_le_one]
  congr 1; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ integral_congr fun θ _ ↦ by
      dsimp only [H, F]; rw [wordBranch_append lam hlam, wordBranch_append lam hlam, map_mul,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      push_cast; rw [mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
/-- Real `L²` triple-sum expansion of `iterTwistedTransferOp` at depth `2 * frakN`. -/
theorem integral_norm_sq_iterTwistedTransferOp_eq_sum (lam : ℕ) (hlam : 1 ≤ lam)
    (Φ : ℕ → ℝ → ℝ) (n frakN : ℕ) {h : ℝ → ℂ} (hΦ : ∀ j < n, ContinuousOn (Φ j) (Icc 0 1))
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    ∫ θ in (0 : ℝ)..1, ‖iterTwistedTransferOp lam Φ n h θ‖ ^ 2 =
      ((lam : ℝ) ^ (2 * n + 2 * frakN))⁻¹ * (∑ a : Fin n → Fin lam, ∑ b : Fin n → Fin lam,
        ∑ c : Fin (2 * frakN) → Fin lam, ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I *
          ((wordBirkhoffPhase lam Φ a (wordBranch lam c θ) - wordBirkhoffPhase lam Φ b
            (wordBranch lam c θ) : ℝ) : ℂ)) * h (wordBranch lam (Fin.append c a) θ) *
          starRingEnd ℂ (h (wordBranch lam (Fin.append c b) θ))).re := by
  have hc := congrArg Complex.re
    (integral_norm_sq_iterTwistedTransferOp_eq_sum_complex lam hlam Φ n (2 * frakN) hΦ hh)
  rw [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at hc; exact hc

end Papers.arxiv_2608_27326
