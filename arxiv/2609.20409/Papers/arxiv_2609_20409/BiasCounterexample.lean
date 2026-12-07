module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.BiasRecursion
public import Papers.arxiv_2609_20409.MSEDecayExamples
public import Papers.arxiv_2609_20409.PoissonBias

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Erratum 3 Counterexamples to the Fast Transient Decay Exponent in Theorem 3

This module constructs an explicit one-dimensional deterministic smooth nonlinear two-time-scale
stochastic approximation (TTSA) system satisfying all standing assumptions (`A.1`--`A.4` and `B.1`)
and refutes the fast transient decay exponent `e^{-\alpha \hat{c} (k - 1)} \|\hat{x}_0\|^2`
stated in Theorem 3 (Eq. (7), `Sections/bias.tex:28`) and Appendix D
(`Sections/Appendix_Sections/proof_thm_bias.tex:1360`) of Djamel
Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic
Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- **Deterministic smooth nonlinear TTSA instance**: `Papers.arxiv_2609_20409.erratum3SpaceX`,
  `Papers.arxiv_2609_20409.erratum3SpaceY`, `Papers.arxiv_2609_20409.erratum3K`,
  `Papers.arxiv_2609_20409.erratum3F`, `Papers.arxiv_2609_20409.erratum3G`,
  `Papers.arxiv_2609_20409.erratum3H`, `Papers.arxiv_2609_20409.erratum3YStar`,
  `Papers.arxiv_2609_20409.erratum3X`, `Papers.arxiv_2609_20409.erratum3Y`,
  `Papers.arxiv_2609_20409.erratum3Noise`.
- **Verification of standing assumptions and equilibrium linearizations**:
  `Papers.arxiv_2609_20409.erratum3_assumptionA1`--
  `Papers.arxiv_2609_20409.erratum3_assumptionB1`,
  `Papers.arxiv_2609_20409.erratum3_isTTSARecursion`,
  `Papers.arxiv_2609_20409.erratum3_jacobianXX`--`Papers.arxiv_2609_20409.erratum3_jacobianYY`,
  `Papers.arxiv_2609_20409.erratum3_riccati_unique`,
  `Papers.arxiv_2609_20409.erratum3_sylvester_unique`.
- **Erratum 3 refutation theorems**:
  `Papers.arxiv_2609_20409.erratum3_bias_transient_counterexample` and
  `Papers.arxiv_2609_20409.erratum3_sequence_sum_mse_counterexample`.

## Source correspondence

- Theorem 3 (`Sections/bias.tex:28`, Eq. (7)):
  `erratum3_bias_transient_counterexample`.
- Appendix D (`Sections/Appendix_Sections/proof_thm_bias.tex:1360`):
  `erratum3_sequence_sum_mse_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Elementary Nonlinearity, Calculus, and Bernoulli Helpers -/

section Helpers

private def nlPhi (t : ℝ) : ℝ := t ^ 2 / (2 * (1 + t ^ 2))

private lemma nlPhi_nonneg (t : ℝ) : 0 ≤ nlPhi t := div_nonneg (sq_nonneg t) (by positivity)

private lemma nlPhi_le_half (t : ℝ) : nlPhi t ≤ 1 / 2 :=
  (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith [sq_nonneg t])

private lemma nlPhi_ge_sixteenth {t : ℝ} (ht : 1 / 2 ≤ t) : 1 / 16 ≤ nlPhi t :=
  (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg t])

private lemma abs_nlPhi_sub_le (t s : ℝ) : |nlPhi t - nlPhi s| ≤ |t - s| := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have hdiff : nlPhi t - nlPhi s = (t + s) * (t - s) / (2 * (1 + t ^ 2) * (1 + s ^ 2)) := by
    dsimp only [nlPhi]; field_simp [ht, hs]; ring
  have hden_pos : 0 < 2 * (1 + t ^ 2) * (1 + s ^ 2) := by positivity
  have hsq : (t + s) ^ 2 ≤ (2 * (1 + t ^ 2) * (1 + s ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (t - s), sq_nonneg t, sq_nonneg s, sq_nonneg (t * s)]
  have habs := abs_le.mpr (abs_le_of_sq_le_sq' hsq hden_pos.le)
  rw [hdiff, abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |t + s| * |t - s|
      ≤ (2 * (1 + t ^ 2) * (1 + s ^ 2)) * |t - s| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ = |t - s| * (2 * (1 + t ^ 2) * (1 + s ^ 2)) := by ring

private lemma nlPhi_eq_half_sub (t : ℝ) : nlPhi t = 1 / 2 - (1 / 2) * (1 + t ^ 2)⁻¹ := by
  dsimp only [nlPhi]
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [ht]; ring

private lemma hasDerivAt_nlPhi (t : ℝ) : HasDerivAt nlPhi (t / (1 + t ^ 2) ^ 2) t := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_add (1 : ℝ) using 1; ring
  have hsub := (hasDerivAt_const t (1 / 2 : ℝ)).sub ((hu.inv ht).const_mul (1 / 2 : ℝ))
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall nlPhi_eq_half_sub)).congr_deriv ?_
  field_simp [ht]; ring

private lemma deriv_nlPhi_eq : deriv nlPhi = fun t : ℝ ↦ t / (1 + t ^ 2) ^ 2 :=
  funext fun t ↦ (hasDerivAt_nlPhi t).deriv

private lemma hasDerivAt_deriv_nlPhi (t : ℝ) :
    HasDerivAt (deriv nlPhi) ((1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3) t := by
  rw [deriv_nlPhi_eq]
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hu : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_add (1 : ℝ) using 1; ring
  have hv : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
    convert hu.pow 2 using 1; ring
  have hdiv := (hasDerivAt_id t).div hv (by positivity : (1 + t ^ 2) ^ 2 ≠ 0)
  change HasDerivAt (fun s : ℝ ↦ s / (1 + s ^ 2) ^ 2) _ t at hdiv
  refine hdiv.congr_deriv ?_
  simp only [id_eq]; field_simp [ht]; ring

private lemma contDiff_two_nlPhi : ContDiff ℝ 2 nlPhi :=
  (contDiff_id.pow 2).div (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2)))
    fun _ ↦ by positivity

private lemma norm_iteratedFDeriv_two_nlPhi_le (t : ℝ) : ‖iteratedFDeriv ℝ 2 nlPhi t‖ ≤ 4 := by
  have hpos : 0 < (1 + t ^ 2) ^ 3 := by positivity
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Function.iterate_succ_apply', Function.iterate_one, (hasDerivAt_deriv_nlPhi t).deriv,
    Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact abs_le.mpr
    ⟨by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)], by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]⟩

private lemma iteratedFDeriv_two_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (p : E) :
    iteratedFDeriv ℝ 2 L p = 0 := by
  have h1 : iteratedFDeriv ℝ 1 L = fun _ : E ↦ (continuousMultilinearCurryFin1 ℝ E F).symm L := by
    ext x m; rw [iteratedFDeriv_one_apply]; simp only [L.fderiv]; rfl
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h1, fderiv_const_apply, map_zero]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_neg_mul_nat_le {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-r * (n : ℝ)) ≤ 4 / (r ^ 2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let u : ℝ := r * (n : ℝ) / 2
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hsq : (r ^ 2 * (n : ℝ) ^ 2) / 4 ≤ Real.exp (r * (n : ℝ)) := by
    calc (r ^ 2 * (n : ℝ) ^ 2) / 4 = u ^ 2 := by dsimp only [u]; ring
      _ ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
      _ = Real.exp u * Real.exp u := sq (Real.exp u)
      _ = Real.exp (u + u) := (Real.exp_add u u).symm
      _ = Real.exp (r * (n : ℝ)) := by dsimp only [u]; ring_nf
  have hden_pos : 0 < (r ^ 2 * (n : ℝ) ^ 2) / 4 := by positivity
  rw [show -r * (n : ℝ) = -(r * (n : ℝ)) by ring, Real.exp_neg]
  exact (inv_anti₀ hden_pos hsq).trans_eq (by field_simp)

private lemma one_sub_inv_pow_ge_half {n j : ℕ} (hn : 2 ≤ n) (hj : j < n ^ 2 / 2) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (n : ℝ) ^ 2) ^ j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2j_real : 2 * (j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by omega : 2 * j ≤ n ^ 2)
  have hle1 : 1 / (n : ℝ) ^ 2 ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (n : ℝ) ^ 2)) j
  rw [show 1 + -(1 / (n : ℝ) ^ 2) = 1 - 1 / (n : ℝ) ^ 2 by ring, mul_neg] at hbern
  have hfrac : (j : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hn_pos) zero_lt_two]; linarith
  linarith

private lemma one_sub_inv_pow_succ_ge_eighth {m : ℕ} (hm : 8 ≤ m) :
    (1 / 8 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ge : (7 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hrewrite : 1 - 1 / (m : ℝ) = (1 + 1 / ((m : ℝ) - 1))⁻¹ := by
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    field_simp [hm_ne, hm1_ne]; ring
  have hbase_nn : 0 ≤ 1 + 1 / ((m : ℝ) - 1) := by positivity
  have hpow1 : (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) ≤ 4 := by
    have hexp_le : 1 + 1 / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
    calc (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1)
        ≤ (Real.exp (1 / ((m : ℝ) - 1))) ^ (m - 1) := pow_le_pow_left₀ hbase_nn hexp_le _
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          exact mul_one_div_cancel hm1_pos.ne'
      _ ≤ 4 := exp_one_le_four
  have hpow2 : (1 + 1 / ((m : ℝ) - 1)) ^ 2 ≤ 2 := by
    have hfrac : 1 / ((m : ℝ) - 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hm1_ge
    have hle : 1 + 1 / ((m : ℝ) - 1) ≤ 8 / 7 := by linarith
    exact (pow_le_pow_left₀ hbase_nn hle 2).trans (by norm_num)
  have hden_le : (1 + 1 / ((m : ℝ) - 1)) ^ (m + 1) ≤ 8 := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
    exact (mul_le_mul hpow1 hpow2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have hden_pos : 0 < (1 + 1 / ((m : ℝ) - 1)) ^ (m + 1) := pow_pos (by positivity) _
  rw [hrewrite, inv_pow]
  exact (by norm_num : (1 / 8 : ℝ) = (8 : ℝ)⁻¹).trans_le (inv_anti₀ hden_pos hden_le)

private lemma single_fin1_ofLp (a : ℝ) : (EuclideanSpace.single (0 : Fin 1) a).ofLp 0 = a := by
  simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte]

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs]

end Helpers

/-! ### 2. Explicit 1D Deterministic Smooth Nonlinear TTSA Instance -/

section CounterexampleSystem

open scoped Matrix.Norms.L2Operator

/-- Compact fast state space `𝒳 = {x ∈ ℝ^1 | x_0 ∈ [0, 1]}`. -/
def erratum3SpaceX : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3SpaceX`. -/
theorem erratum3SpaceX_def :
    erratum3SpaceX = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `Papers.arxiv_2609_20409.erratum3SpaceX`. -/
@[simp, grind =]
theorem mem_erratum3SpaceX_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ erratum3SpaceX ↔ x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Compact slow state space `𝒴 = {y ∈ ℝ^1 | y_0 ∈ [0, 1]}`. -/
def erratum3SpaceY : Set (EuclideanSpace ℝ (Fin 1)) := {y | y.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3SpaceY`. -/
theorem erratum3SpaceY_def :
    erratum3SpaceY = {y : EuclideanSpace ℝ (Fin 1) | y.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `Papers.arxiv_2609_20409.erratum3SpaceY`. -/
@[simp, grind =]
theorem mem_erratum3SpaceY_iff (y : EuclideanSpace ℝ (Fin 1)) :
    y ∈ erratum3SpaceY ↔ y.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Compactness of `erratum3SpaceX` via continuous coordinate embedding of `[0, 1]`. -/
theorem erratum3SpaceX_isCompact : IsCompact erratum3SpaceX := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
  have hemb_cont : Continuous emb :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1) |>.continuous.congr
      fun t ↦ by
        ext i; fin_cases i
        change t * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 =
          (EuclideanSpace.single (0 : Fin 1) t).ofLp 0
        rw [single_fin1_ofLp, single_fin1_ofLp, mul_one]
  have himg : erratum3SpaceX = emb '' Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [mem_erratum3SpaceX_iff, Set.mem_image]
    constructor
    · intro hx; refine ⟨x.ofLp 0, hx, ?_⟩; ext i; fin_cases i; exact single_fin1_ofLp (x.ofLp 0)
    · rintro ⟨t, ht, rfl⟩; simpa only [emb, single_fin1_ofLp] using ht
  rw [himg]; exact isCompact_Icc.image hemb_cont

/-- Compactness of `erratum3SpaceY`. -/
theorem erratum3SpaceY_isCompact : IsCompact erratum3SpaceY := erratum3SpaceX_isCompact

/-- Deterministic one-state transition kernel `K(x, y) = 1` on `Unit`. -/
def erratum3K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix Unit Unit ℝ :=
  fun _ _ ↦ 1

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3K`. -/
theorem erratum3K_def : erratum3K = fun _ _ ↦ (1 : Matrix Unit Unit ℝ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_20409.erratum3K`. -/
@[simp, grind =]
theorem erratum3K_apply (x y : EuclideanSpace ℝ (Fin 1)) : erratum3K x y = 1 := by rfl

/-- The one-state transition kernel `erratum3K` is unichain everywhere. -/
theorem erratum3K_isUnichain (x y : EuclideanSpace ℝ (Fin 1)) : (erratum3K x y).IsUnichain := by
  have hstoch : ProbabilityTheory.IsStochasticMatrix (erratum3K x y) := by
    refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [erratum3K_apply, Matrix.one_apply_eq, zero_le_one]
    · simp only [erratum3K_apply, Fintype.sum_unique, Matrix.one_apply_eq]
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hstoch]
  exact ⟨(), fun _ ↦ ⟨1, by simp only [pow_one, erratum3K_apply, Matrix.one_apply_eq, zero_lt_one]⟩⟩

/-- Fast vector field `f(x, y, ()) = x`. -/
def erratum3F (x : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) :
    EuclideanSpace ℝ (Fin 1) := x

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3F`. -/
theorem erratum3F_def : erratum3F = fun x _ _ ↦ x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_20409.erratum3F`. -/
@[simp, grind =]
theorem erratum3F_apply (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Unit) : erratum3F x y ξ = x := by rfl

/-- Slow nonlinear vector field `g(x, y, ()) = y - (x_0^2 / (2(1 + x_0^2))) • e_0`. -/
def erratum3G (x y : EuclideanSpace ℝ (Fin 1)) (_ : Unit) : EuclideanSpace ℝ (Fin 1) :=
  y - (x.ofLp 0 ^ 2 / (2 * (1 + x.ofLp 0 ^ 2))) • EuclideanSpace.single 0 1

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3G`. -/
theorem erratum3G_def :
    erratum3G =
      fun x y _ ↦ y - (x.ofLp 0 ^ 2 / (2 * (1 + x.ofLp 0 ^ 2))) • EuclideanSpace.single 0 1 := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_20409.erratum3G`. -/
@[simp, grind =]
theorem erratum3G_apply (x y : EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    erratum3G x y ξ =
      y - (x.ofLp 0 ^ 2 / (2 * (1 + x.ofLp 0 ^ 2))) • EuclideanSpace.single 0 1 := by rfl

/-- Fast equilibrium map `h(y) = 0`. -/
def erratum3H (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := 0

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3H`. -/
theorem erratum3H_def : erratum3H = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_20409.erratum3H`. -/
@[simp, grind =]
theorem erratum3H_apply (y : EuclideanSpace ℝ (Fin 1)) : erratum3H y = 0 := by rfl

/-- Slow equilibrium point `y^* = 0`. -/
def erratum3YStar : EuclideanSpace ℝ (Fin 1) := 0

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3YStar`. -/
theorem erratum3YStar_def : erratum3YStar = (0 : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Deterministic noise process `ξ_k(ω) = ()`. -/
def erratum3Noise (_ : ℕ) (ω : Unit) : Unit := ω

/-- Definitional expansion of `Papers.arxiv_2609_20409.erratum3Noise`. -/
theorem erratum3Noise_def : erratum3Noise = fun _ _ ↦ () := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_20409.erratum3Noise`. -/
@[simp, grind =]
theorem erratum3Noise_apply (k : ℕ) (ω : Unit) : erratum3Noise k ω = () := by rfl

private def erratum3XSeq (α : ℝ) : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => EuclideanSpace.single 0 1
  | k + 1 => (1 - α) • erratum3XSeq α k

private def erratum3YSeq (α β : ℝ) : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | k + 1 => erratum3YSeq α β k - β • erratum3G (erratum3XSeq α k) (erratum3YSeq α β k) ()

/-- Fast iterate sequence `x_k` initialized at `x_0 = e_0` with update `x_{k+1} = (1 - α) • x_k`. -/
def erratum3X (α : ℝ) (k : ℕ) (_ : Unit) : EuclideanSpace ℝ (Fin 1) := erratum3XSeq α k

/-- Initial fast iterate `erratum3X α 0 ω = EuclideanSpace.single 0 1`. -/
@[simp]
theorem erratum3X_zero (α : ℝ) (ω : Unit) :
    erratum3X α 0 ω = EuclideanSpace.single 0 1 := by rfl

/-- Recursive fast update `erratum3X α (k + 1) ω = (1 - α) • erratum3X α k ω`. -/
@[simp]
theorem erratum3X_succ (α : ℝ) (k : ℕ) (ω : Unit) :
    erratum3X α (k + 1) ω = (1 - α) • erratum3X α k ω := by rfl

/-- Slow iterate sequence `y_k` initialized at `y_0 = 0` with update
`y_{k+1} = y_k - β • g(x_k, y_k, ())`. -/
def erratum3Y (α β : ℝ) (k : ℕ) (_ : Unit) : EuclideanSpace ℝ (Fin 1) := erratum3YSeq α β k

/-- Initial slow iterate `erratum3Y α β 0 ω = 0`. -/
@[simp]
theorem erratum3Y_zero (α β : ℝ) (ω : Unit) : erratum3Y α β 0 ω = 0 := by rfl

/-- Recursive slow update `erratum3Y α β (k + 1) ω = y_k - β • g(x_k, y_k, ())`. -/
@[simp]
theorem erratum3Y_succ (α β : ℝ) (k : ℕ) (ω : Unit) :
    erratum3Y α β (k + 1) ω =
      erratum3Y α β k ω - β • erratum3G (erratum3X α k ω) (erratum3Y α β k ω) () := by rfl

/-- Closed-form coordinate formula `(x_k)_0 = (1 - α)^k`. -/
theorem erratum3X_ofLp (α : ℝ) (k : ℕ) (ω : Unit) : (erratum3X α k ω).ofLp 0 = (1 - α) ^ k := by
  induction k with
  | zero => rw [erratum3X_zero, single_fin1_ofLp, pow_zero]
  | succ k ih => simp only [erratum3X_succ, PiLp.smul_apply, smul_eq_mul, ih, pow_succ']

/-- Averaged fast field identity `avgFastField erratum3F erratum3K _ x y = x`. -/
theorem avgFastField_erratum3F (x y : EuclideanSpace ℝ (Fin 1)) :
    avgFastField erratum3F erratum3K erratum3K_isUnichain x y = x := by
  rw [avgFastField_def, Fintype.sum_unique, erratum3F_apply]
  have hstat := (erratum3K_isUnichain x y).isProbDist_stationary.sum_eq_one
  rw [Fintype.sum_unique] at hstat; rw [hstat, one_smul]

/-- Averaged slow field identity `avgSlowField erratum3G erratum3K _ x y = g(x, y, ())`. -/
theorem avgSlowField_erratum3G (x y : EuclideanSpace ℝ (Fin 1)) :
    avgSlowField erratum3G erratum3K erratum3K_isUnichain x y =
      y - (x.ofLp 0 ^ 2 / (2 * (1 + x.ofLp 0 ^ 2))) • EuclideanSpace.single 0 1 := by
  rw [avgSlowField_def, Fintype.sum_unique, erratum3G_apply]
  have hstat := (erratum3K_isUnichain x y).isProbDist_stationary.sum_eq_one
  rw [Fintype.sum_unique] at hstat; rw [hstat, one_smul]

/-- Fast iterates remain in `erratum3SpaceX` for `0 < α ≤ 1`. -/
theorem erratum3X_mem_spaceX {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) (ω : Unit) :
    erratum3X α k ω ∈ erratum3SpaceX := by
  rw [mem_erratum3SpaceX_iff, erratum3X_ofLp]
  exact ⟨pow_nonneg (by linarith) k, pow_le_one₀ (by linarith) (by linarith)⟩

private lemma erratum3Y_ofLp_mem_half {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    (erratum3Y α β k ()).ofLp 0 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  induction k with
  | zero => simp only [erratum3Y_zero, PiLp.zero_apply, Set.mem_Icc, le_refl, true_and]; norm_num
  | succ k ih =>
    rcases ih with ⟨hk0, hk1⟩
    have hstep : (erratum3Y α β (k + 1) ()).ofLp 0 =
        (1 - β) * (erratum3Y α β k ()).ofLp 0 + β * nlPhi ((erratum3X α k ()).ofLp 0) := by
      simp only [erratum3Y_succ, erratum3G_apply, PiLp.sub_apply, PiLp.smul_apply,
        single_fin1_ofLp, smul_eq_mul, mul_one]
      dsimp only [nlPhi]; ring
    rw [hstep]
    refine ⟨add_nonneg (mul_nonneg (by linarith) hk0) (mul_nonneg hβ0.le (nlPhi_nonneg _)), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ 1 - β)
    have h2 := mul_le_mul_of_nonneg_left (nlPhi_le_half ((erratum3X α k ()).ofLp 0)) hβ0.le
    linarith

/-- Slow iterates remain in `erratum3SpaceY` for `0 < β ≤ 1`. -/
theorem erratum3Y_mem_spaceY {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) (ω : Unit) :
    erratum3Y α β k ω ∈ erratum3SpaceY := by
  cases ω; rw [mem_erratum3SpaceY_iff]
  rcases erratum3Y_ofLp_mem_half (α := α) hβ0 hβ1 k with ⟨h0, h1⟩; exact ⟨h0, by linarith⟩

/-- The deterministic iterates `(erratum3X α, erratum3Y α β)` form a TTSA recursion. -/
theorem erratum3_isTTSARecursion (α β : ℝ) :
    IsTTSARecursion erratum3F erratum3G α β (erratum3X α) (erratum3Y α β) erratum3Noise := by
  intro k ω; refine ⟨?_, rfl⟩
  simp only [erratum3X_succ, erratum3F_apply, erratum3Noise_apply, sub_smul, one_smul]

/-- Standing Assumption `A.1` holds for `0 < α ≤ 1` and `0 < β ≤ 1`. -/
theorem erratum3_assumptionA1 {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    AssumptionA1 (Measure.dirac ()) erratum3SpaceX erratum3SpaceY (erratum3X α) (erratum3Y α β) :=
  ⟨erratum3SpaceX_isCompact, erratum3SpaceY_isCompact, fun k ↦
    ⟨Filter.Eventually.of_forall (erratum3X_mem_spaceX hα0 hα1 k),
      Filter.Eventually.of_forall (erratum3Y_mem_spaceY hβ0 hβ1 k)⟩⟩

/-- Standing Assumption `A.2` holds with `L_K = 0`. -/
theorem erratum3_assumptionA2 (α β : ℝ) :
    AssumptionA2 (Measure.dirac ()) (erratum3X α) (erratum3Y α β) erratum3Noise erratum3K 0 := by
  refine ⟨le_rfl, erratum3K_isUnichain,
    fun _ _ _ _ _ _ ↦ by simp only [erratum3K_apply, sub_self, abs_zero, zero_mul, le_refl], ?_⟩
  intro k _ ξ'
  have hind : Set.indicator {ω : Unit | erratum3Noise (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := by ext ω; cases ξ'; exact Set.indicator_of_mem rfl _
  have hle : stepSigmaAlgebra (erratum3X α) (erratum3Y α β) erratum3Noise k ≤
      (inferInstance : MeasurableSpace Unit) :=
    stepSigmaAlgebra_le (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_id) k
  rw [hind, MeasureTheory.condExp_const hle (1 : ℝ)]
  exact Filter.Eventually.of_forall fun _ ↦ by
    cases ξ'; simp only [erratum3Noise_apply, erratum3K_apply, Matrix.one_apply_eq]

/-- Standing Assumption `A.3` holds with `h = 0`, `L_f = 1`, `μ_f = 1`. -/
theorem erratum3_assumptionA3 :
    AssumptionA3 erratum3F (avgFastField erratum3F erratum3K erratum3K_isUnichain)
      erratum3SpaceX erratum3SpaceY erratum3H 1 1 := by
  refine ⟨zero_le_one, zero_lt_one, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ _; simp only [erratum3F_apply, one_mul]; linarith [norm_nonneg (y₁ - y₂)]
  · intro x₁ _ x₂ _ y _
    rw [avgFastField_erratum3F, avgFastField_erratum3F, real_inner_self_eq_norm_sq, one_mul]
  · intro y _
    exact ⟨by simp only [erratum3H_apply, mem_erratum3SpaceX_iff, PiLp.zero_apply, Set.mem_Icc,
      le_refl, zero_le_one, and_self], by rw [avgFastField_erratum3F, erratum3H_apply]⟩

/-- Standing Assumption `A.4` holds with `y^* = 0`, `L_g = 1`, `μ_g = 1`. -/
theorem erratum3_assumptionA4 :
    AssumptionA4 erratum3G (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
      erratum3SpaceY erratum3H erratum3YStar 1 1 := by
  refine ⟨zero_le_one, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ _
    have he : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
      rw [norm_fin1_eq_abs, single_fin1_ofLp, abs_one]
    have hsplit : erratum3G x₁ y₁ () - erratum3G x₂ y₂ () =
        (y₁ - y₂) - (nlPhi (x₁.ofLp 0) - nlPhi (x₂.ofLp 0)) • EuclideanSpace.single 0 1 := by
      simp only [erratum3G_apply]; dsimp only [nlPhi]; rw [sub_smul]; abel
    have hphi_le := abs_nlPhi_sub_le (x₁.ofLp 0) (x₂.ofLp 0)
    rw [one_mul, hsplit]
    calc ‖(y₁ - y₂) - (nlPhi (x₁.ofLp 0) - nlPhi (x₂.ofLp 0)) • EuclideanSpace.single 0 1‖
        ≤ ‖y₁ - y₂‖ + ‖(nlPhi (x₁.ofLp 0) - nlPhi (x₂.ofLp 0)) • EuclideanSpace.single 0 1‖ :=
          norm_sub_le _ _
      _ = ‖y₁ - y₂‖ + |nlPhi (x₁.ofLp 0) - nlPhi (x₂.ofLp 0)| := by
          rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ ≤ ‖y₁ - y₂‖ + |x₁.ofLp 0 - x₂.ofLp 0| := by linarith
      _ = ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by rw [norm_fin1_eq_abs (x₁ - x₂), add_comm]; rfl
  · simp only [erratum3YStar_def, mem_erratum3SpaceY_iff, PiLp.zero_apply, Set.mem_Icc,
      le_refl, zero_le_one, and_self]
  · rw [avgSlowField_erratum3G, erratum3H_apply, erratum3YStar_def]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_smul, sub_zero]
  · intro y _
    rw [avgSlowField_erratum3G, erratum3H_apply, erratum3YStar_def]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_smul, sub_zero, real_inner_self_eq_norm_sq, one_mul]
    exact le_rfl

private lemma isHurwitzStable_neg_one_fin1 :
    (-(1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  have hent := congrFun heig 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply_eq,
    map_neg, map_one, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hent
  rw [mul_right_cancel₀ hv0 (by linear_combination -hent : z * v 0 = -1 * v 0)]
  norm_num

/-- Fast partial Jacobian `J_xx = 1` at the equilibrium `(h(y^*), y^*) = (0, 0)`. -/
theorem erratum3_jacobianXX :
    jacobianXX (avgFastField erratum3F erratum3K erratum3K_isUnichain)
      (erratum3H erratum3YStar) erratum3YStar = 1 := by
  have hfun : (fun x' ↦ avgFastField erratum3F erratum3K erratum3K_isUnichain x' erratum3YStar) =
      id := funext fun x' ↦ avgFastField_erratum3F x' erratum3YStar
  rw [jacobianXX_def, partialFDerivFst_def, hfun, fderiv_id, clmToMatrix_id]

/-- Fast cross-Jacobian `J_xy = 0` at the equilibrium `(h(y^*), y^*) = (0, 0)`. -/
theorem erratum3_jacobianXY :
    jacobianXY (avgFastField erratum3F erratum3K erratum3K_isUnichain)
      (erratum3H erratum3YStar) erratum3YStar = 0 := by
  have hfun : (fun y' ↦ avgFastField erratum3F erratum3K erratum3K_isUnichain
      (erratum3H erratum3YStar) y') = fun _ ↦ erratum3H erratum3YStar :=
    funext fun y' ↦ avgFastField_erratum3F _ y'
  rw [jacobianXY_def, partialFDerivSnd_def, hfun, fderiv_const_apply]
  ext i j; simp only [clmToMatrix_apply, zero_apply, PiLp.zero_apply, Matrix.zero_apply]

/-- Slow cross-Jacobian `J_yx = 0` at the equilibrium `(h(y^*), y^*) = (0, 0)`. -/
theorem erratum3_jacobianYX :
    jacobianYX (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
      (erratum3H erratum3YStar) erratum3YStar = 0 := by
  let projX0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let embedY : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) 1)
  have hfun : (fun x' ↦ avgSlowField erratum3G erratum3K erratum3K_isUnichain x' erratum3YStar) =
      fun x' ↦ -(embedY (nlPhi (projX0 x'))) := by
    ext x'; rw [avgSlowField_erratum3G, erratum3YStar_def, zero_sub]; rfl
  have hd0 : HasDerivAt nlPhi 0 (projX0 (erratum3H erratum3YStar)) := by
    have hp : projX0 (erratum3H erratum3YStar) = 0 := rfl
    rw [hp]; simpa only [zero_div] using hasDerivAt_nlPhi 0
  have hfd0 : HasFDerivAt nlPhi (0 : ℝ →L[ℝ] ℝ) (projX0 (erratum3H erratum3YStar)) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hd0.hasFDerivAt
  have hcomp : HasFDerivAt (fun x' ↦ -(embedY (nlPhi (projX0 x'))))
      (-(embedY.comp ((0 : ℝ →L[ℝ] ℝ).comp projX0))) (erratum3H erratum3YStar) :=
    (embedY.hasFDerivAt.comp (erratum3H erratum3YStar)
      (hfd0.comp (erratum3H erratum3YStar) projX0.hasFDerivAt)).neg
  have hzero : -(embedY.comp ((0 : ℝ →L[ℝ] ℝ).comp projX0)) = 0 := by
    ext v i; simp only [neg_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, neg_zero]
  rw [jacobianYX_def, partialFDerivFst_def, hfun, hcomp.fderiv, hzero]
  ext i j; simp only [clmToMatrix_apply, zero_apply, PiLp.zero_apply, Matrix.zero_apply]

/-- Slow partial Jacobian `J_yy = 1` at the equilibrium `(h(y^*), y^*) = (0, 0)`. -/
theorem erratum3_jacobianYY :
    jacobianYY (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
      (erratum3H erratum3YStar) erratum3YStar = 1 := by
  have hfun : (fun y' ↦ avgSlowField erratum3G erratum3K erratum3K_isUnichain
      (erratum3H erratum3YStar) y') = id := by
    ext y'; rw [avgSlowField_erratum3G]
    have hx : (erratum3H erratum3YStar).ofLp 0 = 0 := rfl
    rw [hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_smul, sub_zero, id_eq]
  rw [jacobianYY_def, partialFDerivSnd_def, hfun, fderiv_id, clmToMatrix_id]

/-- Standing Assumption `B.1` holds with `M_2f = 0` and `M_2g = 4`. -/
theorem erratum3_assumptionB1 :
    AssumptionB1 (avgFastField erratum3F erratum3K erratum3K_isUnichain)
      (avgSlowField erratum3G erratum3K erratum3K_isUnichain) erratum3H erratum3YStar 0 4 := by
  let fstCLM : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let sndCLM : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let projX : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp fstCLM
  let embedY : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) 1)
  have hf_eq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      avgFastField erratum3F erratum3K erratum3K_isUnichain p.1 p.2) = fstCLM :=
    funext fun p ↦ avgFastField_erratum3F p.1 p.2
  have hg_eq : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      avgSlowField erratum3G erratum3K erratum3K_isUnichain p.1 p.2) =
      (sndCLM : _ → _) - (embedY ∘ (nlPhi ∘ projX)) := by
    ext p; rw [avgSlowField_erratum3G]; rfl
  have hproj_norm : ‖projX‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    have hpx : projX p = p.1.ofLp 0 := rfl
    rw [one_mul, Real.norm_eq_abs, hpx, ← norm_fin1_eq_abs p.1]; exact norm_fst_le p
  have hembed_norm : ‖embedY‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
    rw [one_mul, norm_fin1_eq_abs]
    change |t * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0| ≤ ‖t‖
    rw [single_fin1_ofLp, mul_one, Real.norm_eq_abs]
  have hcomp_cd : ContDiff ℝ 2 (nlPhi ∘ projX) :=
    contDiff_two_nlPhi.comp_continuousLinearMap (g := projX)
  refine ⟨le_rfl, by norm_num, hf_eq ▸ fstCLM.contDiff,
    hg_eq ▸ sndCLM.contDiff.sub (embedY.contDiff.comp hcomp_cd), ?_, ?_, ?_, ?_⟩
  · intro p; rw [hf_eq, iteratedFDeriv_two_clm fstCLM p, norm_zero]
  · intro p
    rw [hg_eq, iteratedFDeriv_sub sndCLM.contDiff (embedY.contDiff.comp hcomp_cd), Pi.sub_apply,
      iteratedFDeriv_two_clm sndCLM p, zero_sub, norm_neg]
    have h1 := embedY.norm_iteratedFDeriv_comp_left (hcomp_cd.contDiffAt (x := p)) le_rfl
    have h2 : iteratedFDeriv ℝ 2 (nlPhi ∘ projX) p =
        (iteratedFDeriv ℝ 2 nlPhi (projX p)).compContinuousLinearMap fun _ : Fin 2 ↦ projX :=
      projX.iteratedFDeriv_comp_right contDiff_two_nlPhi p le_rfl
    have h3 : ‖iteratedFDeriv ℝ 2 (nlPhi ∘ projX) p‖ ≤ 4 := by
      rw [h2]
      calc ‖(iteratedFDeriv ℝ 2 nlPhi (projX p)).compContinuousLinearMap
              fun _ : Fin 2 ↦ projX‖
          ≤ ‖iteratedFDeriv ℝ 2 nlPhi (projX p)‖ * ∏ _ : Fin 2, ‖projX‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ 2 nlPhi (projX p)‖ * ‖projX‖ ^ 2 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ 4 * 1 ^ 2 :=
            mul_le_mul (norm_iteratedFDeriv_two_nlPhi_le _)
              (pow_le_pow_left₀ (norm_nonneg _) hproj_norm 2) (sq_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    calc ‖iteratedFDeriv ℝ 2 (embedY ∘ (nlPhi ∘ projX)) p‖
        ≤ ‖embedY‖ * ‖iteratedFDeriv ℝ 2 (nlPhi ∘ projX) p‖ := h1
      _ ≤ 1 * 4 := mul_le_mul hembed_norm h3 (norm_nonneg _) zero_le_one
      _ = 4 := one_mul 4
  · rw [erratum3_jacobianXX]; exact isHurwitzStable_neg_one_fin1
  · rw [schurComplementDelta_def, erratum3_jacobianXX, erratum3_jacobianXY, erratum3_jacobianYX,
      erratum3_jacobianYY]
    simp only [inv_one, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    exact isHurwitzStable_neg_one_fin1

private def ceJxx : Matrix (Fin 1) (Fin 1) ℝ :=
  jacobianXX (avgFastField erratum3F erratum3K erratum3K_isUnichain)
    (erratum3H erratum3YStar) erratum3YStar

private def ceJxy : Matrix (Fin 1) (Fin 1) ℝ :=
  jacobianXY (avgFastField erratum3F erratum3K erratum3K_isUnichain)
    (erratum3H erratum3YStar) erratum3YStar

private def ceJyx : Matrix (Fin 1) (Fin 1) ℝ :=
  jacobianYX (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
    (erratum3H erratum3YStar) erratum3YStar

private def ceJyy : Matrix (Fin 1) (Fin 1) ℝ :=
  jacobianYY (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
    (erratum3H erratum3YStar) erratum3YStar

private lemma erratum3_hurwitz :
    (-ceJxx).IsHurwitzStable ∧ (-(ceJyy - ceJyx * ceJxx⁻¹ * ceJxy)).IsHurwitzStable := by
  refine ⟨?_, ?_⟩
  · dsimp only [ceJxx]; rw [erratum3_jacobianXX]; exact isHurwitzStable_neg_one_fin1
  · dsimp only [ceJxx, ceJxy, ceJyx, ceJyy]
    rw [erratum3_jacobianXX, erratum3_jacobianXY, erratum3_jacobianYX, erratum3_jacobianYY]
    simp only [inv_one, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    exact isHurwitzStable_neg_one_fin1

private lemma erratum3_riccati_sylvester_unique {α β : ℝ} (hβα_nn : 0 ≤ β / α)
    (hω : β / α < biasOmegaStar ceJxx ceJxy ceJyx ceJyy) :
    ((0 : Matrix (Fin 1) (Fin 1) ℝ) ∈
        Metric.closedBall (riccatiInit ceJxx ceJxy) (biasRadiusU ceJxx ceJxy ceJyx ceJyy) ∧
      IsRiccatiSolution (β / α) ceJxx ceJxy ceJyx ceJyy 0 ∧
      ∀ U' ∈ Metric.closedBall (riccatiInit ceJxx ceJxy) (biasRadiusU ceJxx ceJxy ceJyx ceJyy),
        IsRiccatiSolution (β / α) ceJxx ceJxy ceJyx ceJyy U' → U' = 0) ∧
    ((0 : Matrix (Fin 1) (Fin 1) ℝ) ∈
        Metric.closedBall 0 ((β / α) * sylvesterRadius ceJxx ceJyx) ∧
      IsSylvesterSolution (β / α) ceJxx ceJyx ceJyy 0 0 ∧
      ∀ X' ∈ Metric.closedBall 0 ((β / α) * sylvesterRadius ceJxx ceJyx),
        IsSylvesterSolution (β / α) ceJxx ceJyx ceJyy 0 X' → X' = 0) := by
  have hJxx : ceJxx = 1 := erratum3_jacobianXX
  have hJxy : ceJxy = 0 := erratum3_jacobianXY
  have hJyx : ceJyx = 0 := erratum3_jacobianYX
  have hJyy : ceJyy = 1 := erratum3_jacobianYY
  have hDelta : (-(1 - 0 * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 0)).IsHurwitzStable := by
    simp only [inv_one, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    exact isHurwitzStable_neg_one_fin1
  have hRU : 0 < biasRadiusU (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 := biasRadiusU_pos 1 0 0 1 hDelta
  have hinit : riccatiInit (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    simp only [riccatiInit_def, Matrix.mul_zero]
  rw [biasOmegaStar_def] at hω; rw [hJxx, hJxy, hJyx, hJyy] at hω ⊢
  have hω_ric : β / α < min
      (riccatiEps0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 (biasRadiusU 1 0 0 1))
      (riccatiEps1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 (biasRadiusU 1 0 0 1)) :=
    lt_min (lt_min_iff.mp (lt_min_iff.mp hω).2).1
      (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hω).2).2).1
  have hω_syl : β / α < min
      (sylvesterEps2 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 (biasRadiusU 1 0 0 1))
      (sylvesterEps3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 (biasRadiusU 1 0 0 1)) :=
    lt_min (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hω).2).2).2).1
      (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
        (lt_min_iff.mp hω).2).2).2).2).1
  have h0_ric_mem : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Metric.closedBall
      (riccatiInit (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (biasRadiusU (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hinit]; exact Metric.mem_closedBall_self hRU.le
  have h0_ric_sol : IsRiccatiSolution (β / α)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
    simp only [isRiccatiSolution_iff, Matrix.zero_mul, smul_zero, Matrix.mul_zero, add_zero,
      sub_zero]
  obtain ⟨U, _, _, hU_uniq⟩ := uniform_bound_riccati isUnit_one
    (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) hRU.le hβα_nn hω_ric
  have hU_eq : 0 = U := hU_uniq 0 h0_ric_mem h0_ric_sol
  have hU_norm : ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤
      biasRadiusU (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      ‖riccatiInit (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
    rw [norm_zero]; positivity
  have h0_syl_mem : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈
      Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((β / α) * sylvesterRadius (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    Metric.mem_closedBall_self (mul_nonneg hβα_nn
      (sylvesterRadius_nonneg (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)))
  have h0_syl_sol : IsSylvesterSolution (β / α)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    simp only [isSylvesterSolution_iff, Matrix.zero_mul, smul_zero, add_zero, Matrix.mul_zero,
      sub_zero]
  obtain ⟨X, _, _, hX_uniq⟩ := uniform_bound_sylvester isUnit_one
    (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) hU_norm hβα_nn hω_syl
  have hX_eq : 0 = X := hX_uniq 0 h0_syl_mem h0_syl_sol
  exact ⟨⟨h0_ric_mem, h0_ric_sol, fun U' h1 h2 ↦ hU_eq ▸ hU_uniq U' h1 h2⟩,
    ⟨h0_syl_mem, h0_syl_sol, fun X' h1 h2 ↦ hX_eq ▸ hX_uniq X' h1 h2⟩⟩

/-- Uniqueness of `U = 0` as the Riccati solution in `Metric.closedBall (riccatiInit ...) R_U`
whenever `0 ≤ β / α < biasOmegaStar ...`. -/
theorem erratum3_riccati_unique {α β : ℝ} (hβα_nn : 0 ≤ β / α)
    (hω : β / α < biasOmegaStar
      (jacobianXX (avgFastField erratum3F erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)
      (jacobianXY (avgFastField erratum3F erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)
      (jacobianYX (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)
      (jacobianYY (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)) :
    let f_bar := avgFastField erratum3F erratum3K erratum3K_isUnichain
    let g_bar := avgSlowField erratum3G erratum3K erratum3K_isUnichain
    let J_xx := jacobianXX f_bar (erratum3H erratum3YStar) erratum3YStar
    let J_xy := jacobianXY f_bar (erratum3H erratum3YStar) erratum3YStar
    let J_yx := jacobianYX g_bar (erratum3H erratum3YStar) erratum3YStar
    let J_yy := jacobianYY g_bar (erratum3H erratum3YStar) erratum3YStar
    let R_U := biasRadiusU J_xx J_xy J_yx J_yy
    (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U ∧
      IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy 0 ∧
      ∀ U' ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U,
        IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U' → U' = 0 :=
  (erratum3_riccati_sylvester_unique hβα_nn hω).1

/-- Uniqueness of `X = 0` as the Sylvester solution in `Metric.closedBall 0 ((β / α) * R_X)`
whenever `0 ≤ β / α < biasOmegaStar ...`. -/
theorem erratum3_sylvester_unique {α β : ℝ} (hβα_nn : 0 ≤ β / α)
    (hω : β / α < biasOmegaStar
      (jacobianXX (avgFastField erratum3F erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)
      (jacobianXY (avgFastField erratum3F erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)
      (jacobianYX (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)
      (jacobianYY (avgSlowField erratum3G erratum3K erratum3K_isUnichain)
        (erratum3H erratum3YStar) erratum3YStar)) :
    let f_bar := avgFastField erratum3F erratum3K erratum3K_isUnichain
    let g_bar := avgSlowField erratum3G erratum3K erratum3K_isUnichain
    let J_xx := jacobianXX f_bar (erratum3H erratum3YStar) erratum3YStar
    let _J_xy := jacobianXY f_bar (erratum3H erratum3YStar) erratum3YStar
    let J_yx := jacobianYX g_bar (erratum3H erratum3YStar) erratum3YStar
    let J_yy := jacobianYY g_bar (erratum3H erratum3YStar) erratum3YStar
    let rad := (β / α) * sylvesterRadius J_xx J_yx
    (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Metric.closedBall 0 rad ∧
      IsSylvesterSolution (β / α) J_xx J_yx J_yy 0 0 ∧
      ∀ X' ∈ Metric.closedBall 0 rad,
        IsSylvesterSolution (β / α) J_xx J_yx J_yy 0 X' → X' = 0 :=
  (erratum3_riccati_sylvester_unique hβα_nn hω).2

/-- At `U = 0`, the fast Sylvester-transformed bias vector equals `x_k()`. -/
theorem erratum3_sylvesterBiasFast_zero (α β : ℝ) (k : ℕ) :
    sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
      (erratum3X α) (erratum3Y α β) k = erratum3X α k () := by
  rw [sylvesterBiasFast_def, biasX_def, integral_dirac, erratum3H_apply, erratum3YStar_def,
    sub_zero]
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
      (biasY (Measure.dirac ()) 0 (erratum3Y α β) k) = 0 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.zero_mulVec, PiLp.zero_apply]
    rfl
  rw [h0, add_zero]

/-- At `U = 0, X = 0`, the slow Sylvester-transformed bias vector equals `y_k()`. -/
theorem erratum3_sylvesterBiasSlow_zero (α β : ℝ) (k : ℕ) :
    sylvesterBiasSlow 0 0 (Measure.dirac ()) erratum3H erratum3YStar
      (erratum3X α) (erratum3Y α β) k = erratum3Y α β k () := by
  rw [sylvesterBiasSlow_def, biasY_def, integral_dirac, erratum3YStar_def, sub_zero]
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
      (biasX (Measure.dirac ()) erratum3H 0 (erratum3X α) k) = 0 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.zero_mulVec, PiLp.zero_apply]
    rfl
  have h1 : ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0 + 1).toEuclideanLin (erratum3Y α β k ()) =
      erratum3Y α β k () := by
    rw [Matrix.zero_mul, zero_add]; ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
  rw [h0, zero_add, h1]

end CounterexampleSystem

/-! ### 3. Trajectory Lower Bounds and Erratum 3 Refutation Theorems -/

section CounterexampleProofs

open scoped Matrix.Norms.L2Operator

private lemma erratum3_mseX_zero (α β : ℝ) :
    mseX (Measure.dirac ()) erratum3H (erratum3X α) (erratum3Y α β) 0 = 1 := by
  rw [mseX_def, integral_dirac, erratum3H_apply, sub_zero, erratum3X_zero, norm_fin1_eq_abs,
    single_fin1_ofLp, abs_one, one_pow]

private lemma erratum3_mseY_zero (α β : ℝ) :
    mseY (Measure.dirac ()) erratum3YStar (erratum3Y α β) 0 = 0 := by
  rw [mseY_def, integral_dirac, erratum3YStar_def, erratum3Y_zero, sub_zero, norm_zero]; norm_num

private lemma erratum3Y_ofLp_eq_sum (α β : ℝ) (m : ℕ) :
    (erratum3Y α β m ()).ofLp 0 =
      β * ∑ j ∈ Finset.range m, (1 - β) ^ (m - 1 - j) * nlPhi ((1 - α) ^ j) := by
  induction m with
  | zero =>
    simp only [erratum3Y_zero, PiLp.zero_apply, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ m ih =>
    have hstep : (erratum3Y α β (m + 1) ()).ofLp 0 =
        (1 - β) * (erratum3Y α β m ()).ofLp 0 + β * nlPhi ((1 - α) ^ m) := by
      rw [← erratum3X_ofLp α m ()]
      simp only [erratum3Y_succ, erratum3G_apply, PiLp.sub_apply, PiLp.smul_apply,
        single_fin1_ofLp, smul_eq_mul, mul_one]
      dsimp only [nlPhi]; ring
    rw [hstep, ih, Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul,
      mul_add, ← mul_assoc, mul_comm (1 - β) β, mul_assoc, Finset.mul_sum]
    refine congr_arg (· + β * nlPhi ((1 - α) ^ m)) (congr_arg (β * ·) ?_)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ', mul_assoc]

private lemma erratum3Y_ofLp_ge_of_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    1 / (384 * (n : ℝ)) ≤
      (erratum3Y (1 / (n : ℝ) ^ 2) (1 / (n : ℝ) ^ 3) (n ^ 3 + 1) ()).ofLp 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 1 / (n : ℝ) ^ 2
  let β : ℝ := 1 / (n : ℝ) ^ 3
  have hβ_pos : 0 < β := by positivity
  have hβ_le_one : β ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have h1β_nn : 0 ≤ 1 - β := sub_nonneg.mpr hβ_le_one
  have h1β_le_one : 1 - β ≤ 1 := sub_le_self 1 hβ_pos.le
  have hsub_range : Finset.range (n ^ 2 / 2) ⊆ Finset.range (n ^ 3 + 1) := by
    intro j hj; rw [Finset.mem_range] at hj ⊢
    have hmul : n ^ 2 * 1 < n ^ 2 * n :=
      Nat.mul_lt_mul_of_pos_left (by omega : 1 < n) (Nat.pow_pos (by omega : 0 < n))
    rw [mul_one, ← pow_succ] at hmul
    exact (hj.trans_le (Nat.div_le_self _ _)).trans (Nat.lt_succ_of_lt hmul)
  have hpow_ge : (1 / 8 : ℝ) ≤ (1 - β) ^ (n ^ 3 + 1) := by
    have h8 : 8 ≤ n ^ 3 := (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_left hn 3)
    simpa only [β, Nat.cast_pow] using one_sub_inv_pow_succ_ge_eighth h8
  have hterm_ge : ∀ j ∈ Finset.range (n ^ 2 / 2),
      (1 / 128 : ℝ) ≤ (1 - β) ^ (n ^ 3 + 1 - 1 - j) * nlPhi ((1 - α) ^ j) := by
    intro j hj
    have hphi := nlPhi_ge_sixteenth (one_sub_inv_pow_ge_half hn (Finset.mem_range.mp hj))
    have hpow_j : (1 / 8 : ℝ) ≤ (1 - β) ^ (n ^ 3 + 1 - 1 - j) :=
      hpow_ge.trans (pow_le_pow_of_le_one h1β_nn h1β_le_one
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    exact (by norm_num : (1 / 128 : ℝ) = (1 / 8) * (1 / 16)).trans_le
      (mul_le_mul hpow_j hphi (by norm_num) (by linarith))
  have hsum_ge : ((n ^ 2 / 2 : ℕ) : ℝ) * (1 / 128) ≤
      ∑ j ∈ Finset.range (n ^ 3 + 1), (1 - β) ^ (n ^ 3 + 1 - 1 - j) * nlPhi ((1 - α) ^ j) := by
    calc ((n ^ 2 / 2 : ℕ) : ℝ) * (1 / 128)
        = ∑ _j ∈ Finset.range (n ^ 2 / 2), (1 / 128 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (n ^ 2 / 2),
            (1 - β) ^ (n ^ 3 + 1 - 1 - j) * nlPhi ((1 - α) ^ j) := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ j ∈ Finset.range (n ^ 3 + 1),
            (1 - β) ^ (n ^ 3 + 1 - 1 - j) * nlPhi ((1 - α) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun j _ _ ↦
            mul_nonneg (pow_nonneg h1β_nn _) (nlPhi_nonneg _)
  have hcard_ge : (n : ℝ) ^ 2 ≤ 3 * ((n ^ 2 / 2 : ℕ) : ℝ) := by
    have hnat : n ^ 2 ≤ 3 * (n ^ 2 / 2) := by
      have h4 : 4 ≤ n ^ 2 := (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_left hn 2)
      omega
    exact_mod_cast hnat
  rw [erratum3Y_ofLp_eq_sum]
  calc 1 / (384 * (n : ℝ))
      = β * (((n : ℝ) ^ 2 / 3) * (1 / 128)) := by dsimp only [β]; field_simp [hn_pos.ne']; ring
    _ ≤ β * (((n ^ 2 / 2 : ℕ) : ℝ) * (1 / 128)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hβ_pos.le
    _ ≤ β * ∑ j ∈ Finset.range (n ^ 3 + 1),
          (1 - β) ^ (n ^ 3 + 1 - 1 - j) * nlPhi ((1 - α) ^ j) :=
        mul_le_mul_of_nonneg_left hsum_ge hβ_pos.le

private def ceB1 : ℝ := mseConstB1 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 1
private def ceB2 : ℝ :=
  mseConstB2 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1
private def ceB3 : ℝ :=
  mseConstB3 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1
private def ceB4 : ℝ :=
  mseConstB4 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1
private def ceD2 : ℝ := mseConstD2 erratum3K erratum3SpaceX erratum3SpaceY erratum3G 0 1 1
private def ceD3 : ℝ := mseConstD3 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 1
private def ceD4 : ℝ :=
  mseConstD4 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1 1
private def ceD5 : ℝ :=
  mseConstD5 erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1 1
private def ceMseXInf (α β : ℝ) : ℝ :=
  mseXInf erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1 α β
private def ceMseYInf (α β : ℝ) : ℝ :=
  mseYInf erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1 1 1 α β
private def erratum3MseSlope : ℝ :=
  (1 + ceD2) * (2 * ceB1 + ceB2 + ceB3 + ceB4) + 2 * ceD3 + ceD4 + ceD5

private lemma erratum3MseSlope_nonneg : 0 ≤ erratum3MseSlope := by
  have hB1 : 0 ≤ ceB1 :=
    mseConstB1_nonneg erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 1
  have hB2 : 0 ≤ ceB2 := mseConstB2_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY le_rfl zero_le_one zero_lt_one
  have hB3 : 0 ≤ ceB3 := mseConstB3_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY le_rfl zero_le_one zero_lt_one
  have hB4 : 0 ≤ ceB4 :=
    mseConstB4_nonneg erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1
  have hD2 : 0 ≤ ceD2 := mseConstD2_nonneg erratum3K erratum3SpaceX erratum3SpaceY erratum3G 0 1 1
  have hD3 : 0 ≤ ceD3 :=
    mseConstD3_nonneg erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 1
  have hD4 : 0 ≤ ceD4 := mseConstD4_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY 1 le_rfl zero_le_one zero_lt_one
  have hD5 : 0 ≤ ceD5 := mseConstD5_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY le_rfl zero_le_one zero_le_one zero_lt_one
  dsimp only [erratum3MseSlope]; positivity

private lemma erratum3_mseInf_sum_le {n : ℕ} (hn : 2 ≤ n) :
    let α : ℝ := 1 / (n : ℝ) ^ 2
    let β : ℝ := 1 / (n : ℝ) ^ 3
    0 ≤ ceMseXInf α β + ceMseYInf α β ∧
      ceMseXInf α β + ceMseYInf α β ≤ erratum3MseSlope / (n : ℝ) ^ 2 := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  let α : ℝ := 1 / (n : ℝ) ^ 2
  let β : ℝ := 1 / (n : ℝ) ^ 3
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hα_half : α ≤ 1 / 2 := by
    dsimp only [α]; rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) zero_lt_two]
    have h4 : (2 : ℝ) ≤ (n : ℝ) ^ 2 :=
      (by norm_num : (2 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hn_ge2 2)
    linarith
  have hβ_le_α : β ≤ α :=
    one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) (pow_le_pow_right₀ hn1 (by decide : 2 ≤ 3))
  have hratio : β ^ 2 / α ^ 2 = α := by dsimp only [α, β]; field_simp [hn_pos.ne']
  have hinv_α : 1 / (1 - α * 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hinv_β : 1 / (1 - β * 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hB1 : 0 ≤ ceB1 :=
    mseConstB1_nonneg erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 1
  have hB3 : 0 ≤ ceB3 := mseConstB3_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY le_rfl zero_le_one zero_lt_one
  have hD2 : 0 ≤ ceD2 := mseConstD2_nonneg erratum3K erratum3SpaceX erratum3SpaceY erratum3G 0 1 1
  have hD3 : 0 ≤ ceD3 :=
    mseConstD3_nonneg erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 1
  have hD4 : 0 ≤ ceD4 := mseConstD4_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY 1 le_rfl zero_le_one zero_lt_one
  have hEx_nn : 0 ≤ ceMseXInf α β := mseXInf_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY le_rfl zero_le_one zero_lt_one hα_pos.le hβ_pos.le (by linarith)
  have hEy_nn : 0 ≤ ceMseYInf α β := mseYInf_nonneg erratum3F erratum3G erratum3K erratum3SpaceX
    erratum3SpaceY le_rfl zero_le_one zero_lt_one zero_le_one zero_lt_one hα_pos.le hβ_pos.le
    (by linarith) (by linarith)
  have hEx_le : ceMseXInf α β ≤ (2 * ceB1 + ceB2 + ceB3 + ceB4) * α := by
    dsimp only [ceMseXInf]; rw [mseXInf_def, hratio]
    have ht1 : ceB1 / (1 - α * 1) ≤ 2 * ceB1 :=
      (div_eq_mul_one_div _ _).trans_le ((mul_le_mul_of_nonneg_left hinv_α hB1).trans_eq (by ring))
    have ht3 : β * ceB3 ≤ α * ceB3 := mul_le_mul_of_nonneg_right hβ_le_α hB3
    have hmul : α * (ceB1 / (1 - α * 1) + ceB2) ≤ α * (2 * ceB1 + ceB2) :=
      mul_le_mul_of_nonneg_left (add_le_add ht1 le_rfl) hα_pos.le
    change α * (ceB1 / (1 - α * 1) + ceB2) + β * ceB3 + α * ceB4 ≤ _; linarith
  have hEy_le : ceMseYInf α β ≤
      (ceD2 * (2 * ceB1 + ceB2 + ceB3 + ceB4) + 2 * ceD3 + ceD4 + ceD5) * α := by
    dsimp only [ceMseYInf]; rw [mseYInf_def]
    have ht1 := mul_le_mul_of_nonneg_left hEx_le hD2
    have ht3 : ceD3 / (1 - β * 1) ≤ 2 * ceD3 :=
      (div_eq_mul_one_div _ _).trans_le ((mul_le_mul_of_nonneg_left hinv_β hD3).trans_eq (by ring))
    have ht2 : β * (ceD3 / (1 - β * 1) + ceD4) ≤ α * (2 * ceD3 + ceD4) :=
      (mul_le_mul_of_nonneg_left (add_le_add ht3 le_rfl) hβ_pos.le).trans
        (mul_le_mul_of_nonneg_right hβ_le_α (add_nonneg (mul_nonneg zero_le_two hD3) hD4))
    change ceD2 * ceMseXInf α β + β * (ceD3 / (1 - β * 1) + ceD4) + α * ceD5 ≤ _; linarith
  refine ⟨add_nonneg hEx_nn hEy_nn, (add_le_add hEx_le hEy_le).trans_eq ?_⟩
  dsimp only [erratum3MseSlope, α]; ring

/-- **Erratum 3 Counterexample (Part 1 — Theorem 3 bias bound, Eq. (7))**:
for any candidate constants `F_1, F_2, a, b, c_hat, d_hat, F_rem` with `c_hat > 0`
(independent of `α, β, k`), there exist valid step-sizes `α < α^*`, `β < β^*`, `β / α < ω^*`,
a step `k ≥ 1`, and unique Riccati and Sylvester solutions `U, X` in their respective balls
such that the fast-rate transient bound (Eq. (7), `Sections/bias.tex:28`) is strictly
violated. -/
theorem erratum3_bias_transient_counterexample
    (F_1 F_2 a b c_hat d_hat F_rem : ℝ) (hc_hat : 0 < c_hat) :
    let μ : Measure Unit := Measure.dirac ()
    let f_bar := avgFastField erratum3F erratum3K erratum3K_isUnichain
    let g_bar := avgSlowField erratum3G erratum3K erratum3K_isUnichain
    let J_xx := jacobianXX f_bar (erratum3H erratum3YStar) erratum3YStar
    let J_xy := jacobianXY f_bar (erratum3H erratum3YStar) erratum3YStar
    let J_yx := jacobianYX g_bar (erratum3H erratum3YStar) erratum3YStar
    let J_yy := jacobianYY g_bar (erratum3H erratum3YStar) erratum3YStar
    let P_x := lyapunovSolution J_xx
    let P_y := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
    let c := (8 * ‖P_x‖)⁻¹
    let d := (8 * ‖P_y‖)⁻¹
    ∃ α β : ℝ, ∃ k : ℕ,
      1 ≤ k ∧
      0 < α ∧ α < biasAlphaStar J_xx J_xy J_yx J_yy 1 ∧
      0 < β ∧ β < biasBetaStar J_xx J_xy J_yx J_yy 1 ∧
      0 < β / α ∧ β / α < biasOmegaStar J_xx J_xy J_yx J_yy ∧
      AssumptionA1 μ erratum3SpaceX erratum3SpaceY (erratum3X α) (erratum3Y α β) ∧
      AssumptionA2 μ (erratum3X α) (erratum3Y α β) erratum3Noise erratum3K 0 ∧
      IsTTSARecursion erratum3F erratum3G α β (erratum3X α) (erratum3Y α β) erratum3Noise ∧
      ∃ U ∈ Metric.closedBall (riccatiInit J_xx J_xy) (biasRadiusU J_xx J_xy J_yx J_yy),
        ∃ X ∈ Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ)
          ((β / α) * sylvesterRadius J_xx J_yx),
          IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U ∧
          (∀ U' ∈ Metric.closedBall (riccatiInit J_xx J_xy) (biasRadiusU J_xx J_xy J_yx J_yy),
            IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U' → U' = U) ∧
          IsSylvesterSolution (β / α) J_xx J_yx J_yy U X ∧
          (∀ X' ∈ Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ)
              ((β / α) * sylvesterRadius J_xx J_yx),
            IsSylvesterSolution (β / α) J_xx J_yx J_yy U X' → X' = X) ∧
          Real.exp (-(k : ℝ) * c * α) * Real.sqrt (condNumber P_x) *
              ‖sylvesterBiasFast U μ erratum3H erratum3YStar
                (erratum3X α) (erratum3Y α β) 0‖ +
            Real.exp (-(k : ℝ) * d * β) * Real.sqrt (condNumber P_y) *
              ‖sylvesterBiasSlow U X μ erratum3H erratum3YStar
                (erratum3X α) (erratum3Y α β) 0‖ +
            a * Real.exp (-α * c_hat * ((k : ℝ) - 1)) *
              mseX μ erratum3H (erratum3X α) (erratum3Y α β) 0 +
            b * Real.exp (-β * d_hat * ((k : ℝ) - 1)) *
              mseY μ erratum3YStar (erratum3Y α β) 0 +
            F_1 * (α + β) +
            F_2 * (mseXInf erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY 0 1 1 α β +
              mseYInf erratum3F erratum3G erratum3K erratum3SpaceX erratum3SpaceY
                0 1 1 1 1 α β) +
            F_rem * (α + β) ^ 2 <
            ‖sylvesterBiasFast U μ erratum3H erratum3YStar (erratum3X α) (erratum3Y α β) k‖ +
              ‖sylvesterBiasSlow U X μ erratum3H erratum3YStar
                (erratum3X α) (erratum3Y α β) k‖ := by
  dsimp only
  obtain ⟨hJxx_hurw, hDelta_hurw⟩ := erratum3_hurwitz
  let P_x := lyapunovSolution ceJxx
  let c := (8 * ‖P_x‖)⁻¹
  have hα_star : 0 < biasAlphaStar ceJxx ceJxy ceJyx ceJyy 1 :=
    biasAlphaStar_pos hJxx_hurw ceJxy ceJyx ceJyy zero_lt_one
  have hβ_star : 0 < biasBetaStar ceJxx ceJxy ceJyx ceJyy 1 :=
    biasBetaStar_pos ceJxx ceJxy ceJyx ceJyy hDelta_hurw zero_lt_one
  have hω_star : 0 < biasOmegaStar ceJxx ceJxy ceJyx ceJyy :=
    biasOmegaStar_pos hJxx_hurw ceJxy ceJyx ceJyy hDelta_hurw
  have hc_pos : 0 < c := by
    have := l2_opNorm_pos_of_posDef (posDef_lyapunovSolution hJxx_hurw); positivity
  let K_init : ℝ := Real.sqrt (condNumber P_x) *
    ‖sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
      (erratum3X 1) (erratum3Y 1 1) 0‖
  have hK_init_nn : 0 ≤ K_init := by positivity
  let M : ℝ := (4 / c ^ 2) * K_init + 4 * |a| / c_hat ^ 2 + 2 * |F_1| +
    |F_2| * erratum3MseSlope + 4 * |F_rem|
  have hM_nn : 0 ≤ M := by have := erratum3MseSlope_nonneg; positivity
  obtain ⟨n, hn_gt⟩ := exists_nat_gt
    (max 2 (max (1 / biasAlphaStar ceJxx ceJxy ceJyx ceJyy 1)
      (max (1 / biasBetaStar ceJxx ceJxy ceJyx ceJyy 1)
        (max (1 / biasOmegaStar ceJxx ceJxy ceJyx ceJyy) (384 * M)))))
  have hn_real2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn2 : 2 ≤ n := by exact_mod_cast hn_real2.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_r1 := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_inv_α : 1 / biasAlphaStar ceJxx ceJxy ceJyx ceJyy 1 < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hn_r1
  have hn_r2 := lt_of_le_of_lt (le_max_right _ _) hn_r1
  have hn_inv_β : 1 / biasBetaStar ceJxx ceJxy ceJyx ceJyy 1 < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hn_r2
  have hn_r3 := lt_of_le_of_lt (le_max_right _ _) hn_r2
  have hn_inv_ω : 1 / biasOmegaStar ceJxx ceJxy ceJyx ceJyy < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hn_r3
  have hn_M : 384 * M < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_r3
  let α : ℝ := 1 / (n : ℝ) ^ 2
  let β : ℝ := 1 / (n : ℝ) ^ 3
  let k : ℕ := n ^ 3 + 1
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hn1) (by positivity)
  have hβ_le1 : β ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hn1) (by positivity)
  have hα_lt : α < biasAlphaStar ceJxx ceJxy ceJyx ceJyy 1 := by
    have hlt := hn_inv_α.trans_le (le_self_pow₀ hn1 (by decide : 2 ≠ 0))
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (by positivity) hlt
  have hβ_lt : β < biasBetaStar ceJxx ceJxy ceJyx ceJyy 1 := by
    have hlt := hn_inv_β.trans_le (le_self_pow₀ hn1 (by decide : 3 ≠ 0))
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (by positivity) hlt
  have hratio_eq : β / α = 1 / (n : ℝ) := by dsimp only [α, β]; field_simp [hn_pos.ne']
  have hω_pos : 0 < β / α := by positivity
  have hω_lt : β / α < biasOmegaStar ceJxx ceJxy ceJyx ceJyy := by
    rw [hratio_eq]
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (by positivity) hn_inv_ω
  obtain ⟨⟨h0_ric_mem, h0_ric_sol, h0_ric_uniq⟩, ⟨h0_syl_mem, h0_syl_sol, h0_syl_uniq⟩⟩ :=
    erratum3_riccati_sylvester_unique hω_pos.le hω_lt
  refine ⟨α, β, k, by omega, hα_pos, hα_lt, hβ_pos, hβ_lt, hω_pos, hω_lt,
    erratum3_assumptionA1 hα_pos hα_le1 hβ_pos hβ_le1, erratum3_assumptionA2 α β,
    erratum3_isTTSARecursion α β, 0, h0_ric_mem, 0, h0_syl_mem, h0_ric_sol, h0_ric_uniq,
    h0_syl_sol, h0_syl_uniq, ?_⟩
  have hs0x_eq : sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
      (erratum3X α) (erratum3Y α β) 0 =
      sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
        (erratum3X 1) (erratum3Y 1 1) 0 := by
    rw [erratum3_sylvesterBiasFast_zero, erratum3_sylvesterBiasFast_zero, erratum3X_zero,
      erratum3X_zero]
  have hs0y_zero : ‖sylvesterBiasSlow 0 0 (Measure.dirac ()) erratum3H erratum3YStar
      (erratum3X α) (erratum3Y α β) 0‖ = 0 := by
    rw [erratum3_sylvesterBiasSlow_zero, erratum3Y_zero, norm_zero]
  have ht1 : Real.exp (-(k : ℝ) * c * α) * Real.sqrt (condNumber P_x) *
      ‖sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
        (erratum3X α) (erratum3Y α β) 0‖ ≤ ((4 / c ^ 2) * K_init) / (n : ℝ) ^ 2 := by
    have hk_ge : (n : ℝ) ≤ (k : ℝ) * α := by
      have hn3_le : (n : ℝ) ^ 3 ≤ (k : ℝ) := by dsimp only [k]; push_cast; linarith
      calc (n : ℝ) = (n : ℝ) ^ 3 * α := by dsimp only [α]; field_simp [hn_pos.ne']
        _ ≤ (k : ℝ) * α := mul_le_mul_of_nonneg_right hn3_le hα_pos.le
    have hprod_le : -(k : ℝ) * c * α ≤ -c * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ge hc_pos.le; linarith
    have hexp_le :=
      (Real.exp_le_exp.mpr hprod_le).trans (exp_neg_mul_nat_le hc_pos (by omega : 1 ≤ n))
    rw [hs0x_eq]
    calc Real.exp (-(k : ℝ) * c * α) * Real.sqrt (condNumber P_x) *
          ‖sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
            (erratum3X 1) (erratum3Y 1 1) 0‖
        = Real.exp (-(k : ℝ) * c * α) * K_init := by dsimp only [K_init]; ring
      _ ≤ (4 / (c ^ 2 * (n : ℝ) ^ 2)) * K_init := mul_le_mul_of_nonneg_right hexp_le hK_init_nn
      _ = ((4 / c ^ 2) * K_init) / (n : ℝ) ^ 2 := by ring
  have hk_sub : -α * c_hat * ((k : ℝ) - 1) = -c_hat * (n : ℝ) := by
    have hk1 : (k : ℝ) - 1 = (n : ℝ) ^ 3 := by dsimp only [k]; push_cast; ring
    rw [hk1]; dsimp only [α]; field_simp [hn_pos.ne']
  have ht3 : a * Real.exp (-α * c_hat * ((k : ℝ) - 1)) *
      mseX (Measure.dirac ()) erratum3H (erratum3X α) (erratum3Y α β) 0 ≤
      (4 * |a| / c_hat ^ 2) / (n : ℝ) ^ 2 := by
    rw [erratum3_mseX_zero, mul_one, hk_sub]
    calc a * Real.exp (-c_hat * (n : ℝ))
        ≤ |a| * Real.exp (-c_hat * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_pos _).le
      _ ≤ |a| * (4 / (c_hat ^ 2 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_nat_le hc_hat (by omega : 1 ≤ n)) (abs_nonneg a)
      _ = (4 * |a| / c_hat ^ 2) / (n : ℝ) ^ 2 := by ring
  have hαβ_le : α + β ≤ 2 / (n : ℝ) ^ 2 := by
    have hβα : β ≤ α :=
      one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) (pow_le_pow_right₀ hn1 (by decide : 2 ≤ 3))
    calc α + β ≤ α + α := add_le_add_right hβα α
      _ = 2 / (n : ℝ) ^ 2 := by dsimp only [α]; ring
  have ht5 : F_1 * (α + β) ≤ (2 * |F_1|) / (n : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self F_1) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hαβ_le (abs_nonneg F_1)).trans_eq (by ring))
  have ht6 : F_2 * (ceMseXInf α β + ceMseYInf α β) ≤ (|F_2| * erratum3MseSlope) / (n : ℝ) ^ 2 := by
    obtain ⟨hmse_nn, hmse_le⟩ := erratum3_mseInf_sum_le hn2
    exact (mul_le_mul_of_nonneg_right (le_abs_self F_2) hmse_nn).trans
      ((mul_le_mul_of_nonneg_left hmse_le (abs_nonneg F_2)).trans_eq (by ring))
  have ht7 : F_rem * (α + β) ^ 2 ≤ (4 * |F_rem|) / (n : ℝ) ^ 2 := by
    have hn4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hn1)
    have hsq_le : (α + β) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
      calc (α + β) ^ 2 ≤ (2 / (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hαβ_le 2
        _ = 4 / ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) := by ring
        _ ≤ 4 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn_pos) hn4
    exact (mul_le_mul_of_nonneg_right (le_abs_self F_rem) (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hsq_le (abs_nonneg F_rem)).trans_eq (by ring))
  have hdiv_add : ((4 / c ^ 2) * K_init) / (n : ℝ) ^ 2 + (4 * |a| / c_hat ^ 2) / (n : ℝ) ^ 2 +
      (2 * |F_1|) / (n : ℝ) ^ 2 + (|F_2| * erratum3MseSlope) / (n : ℝ) ^ 2 +
      (4 * |F_rem|) / (n : ℝ) ^ 2 = M / (n : ℝ) ^ 2 := by dsimp only [M]; ring
  have hstrict : M / (n : ℝ) ^ 2 < 1 / (384 * (n : ℝ)) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity), one_mul]
    calc M * (384 * (n : ℝ)) = (384 * M) * (n : ℝ) := by ring
      _ < (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right hn_M hn_pos
      _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
  have hrhs_ge : 1 / (384 * (n : ℝ)) ≤
      ‖sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
          (erratum3X α) (erratum3Y α β) k‖ +
        ‖sylvesterBiasSlow 0 0 (Measure.dirac ()) erratum3H erratum3YStar
          (erratum3X α) (erratum3Y α β) k‖ := by
    rw [erratum3_sylvesterBiasSlow_zero, norm_fin1_eq_abs (erratum3Y α β k ())]
    exact ((erratum3Y_ofLp_ge_of_inv_pow hn2).trans (le_abs_self _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  rw [hs0y_zero, mul_zero, erratum3_mseY_zero, mul_zero]
  change Real.exp (-(k : ℝ) * c * α) * Real.sqrt (condNumber P_x) *
        ‖sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
          (erratum3X α) (erratum3Y α β) 0‖ + 0 +
      a * Real.exp (-α * c_hat * ((k : ℝ) - 1)) *
        mseX (Measure.dirac ()) erratum3H (erratum3X α) (erratum3Y α β) 0 + 0 +
      F_1 * (α + β) + F_2 * (ceMseXInf α β + ceMseYInf α β) + F_rem * (α + β) ^ 2 < _
  have hlhs_le : Real.exp (-(k : ℝ) * c * α) * Real.sqrt (condNumber P_x) *
        ‖sylvesterBiasFast 0 (Measure.dirac ()) erratum3H erratum3YStar
          (erratum3X α) (erratum3Y α β) 0‖ + 0 +
      a * Real.exp (-α * c_hat * ((k : ℝ) - 1)) *
        mseX (Measure.dirac ()) erratum3H (erratum3X α) (erratum3Y α β) 0 + 0 +
      F_1 * (α + β) + F_2 * (ceMseXInf α β + ceMseYInf α β) + F_rem * (α + β) ^ 2 ≤
      M / (n : ℝ) ^ 2 := by linarith [ht1, ht3, ht5, ht6, ht7, hdiv_add]
  exact hlhs_le.trans_lt (hstrict.trans_le hrhs_ge)

/-- **Erratum 3 Counterexample (Part 2 — MSE convolution sum, Appendix D,
`Sections/Appendix_Sections/proof_thm_bias.tex:1360`)**:
for the same TTSA system and any positive constant `C_pos > 0` and candidate parameters
`a, b, c_hat, d_hat` with `c_hat > 0`, there exist `0 < β < α < 1/2` and `m : ℕ`
such that `a e^{-\alpha \hat{c} m} \mathrm{MSE}^x_0 + b e^{-\beta \hat{d} m} \mathrm{MSE}^y_0`
is strictly smaller than `C_pos (\alpha + \beta) (u_m^{c,\alpha} + w_m^{c,\alpha})`. -/
theorem erratum3_sequence_sum_mse_counterexample
    (C_pos a b c_hat d_hat : ℝ) (hC : 0 < C_pos) (hc_hat : 0 < c_hat) :
    let μ : Measure Unit := Measure.dirac ()
    let f_bar := avgFastField erratum3F erratum3K erratum3K_isUnichain
    let P_x := lyapunovSolution (jacobianXX f_bar (erratum3H erratum3YStar) erratum3YStar)
    let c := (8 * ‖P_x‖)⁻¹
    ∃ α β : ℝ, ∃ m : ℕ,
      0 < β ∧ β < α ∧ α < 1 / 2 ∧
      a * Real.exp (-α * c_hat * (m : ℝ)) *
          mseX μ erratum3H (erratum3X α) (erratum3Y α β) 0 +
        b * Real.exp (-β * d_hat * (m : ℝ)) *
          mseY μ erratum3YStar (erratum3Y α β) 0 <
        C_pos * (α + β) *
          (mseDecayU erratum3H μ (erratum3X α) (erratum3Y α β) α 1 c α m +
            mseDecayW erratum3H erratum3YStar μ (erratum3X α) (erratum3Y α β) 1 α 1 β 1 c α m) := by
  dsimp only
  let P_x := lyapunovSolution ceJxx
  let c := (8 * ‖P_x‖)⁻¹
  have hc_pos : 0 < c := by
    have := l2_opNorm_pos_of_posDef (posDef_lyapunovSolution erratum3_hurwitz.1); positivity
  have htarget_pos : 0 < C_pos * Real.exp (-c) / 16 := by positivity
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max 3 ((4 * |a| / c_hat ^ 2) / (C_pos * Real.exp (-c) / 16)))
  have hn_real3 : (3 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn3 : 3 ≤ n := by exact_mod_cast hn_real3.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_bound := lt_of_le_of_lt (le_max_right _ _) hn_gt
  let α : ℝ := 1 / (n : ℝ) ^ 2
  let β : ℝ := 1 / (n : ℝ) ^ 3
  let m : ℕ := n ^ 3
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hβ_lt_α : β < α :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hn_pos)
      (pow_lt_pow_right₀ (by linarith) (by decide : 2 < 3))
  have hα_lt_half : α < 1 / 2 := by
    dsimp only [α]; rw [div_lt_div_iff₀ (sq_pos_of_pos hn_pos) zero_lt_two]
    have h4 : (2 : ℝ) < (n : ℝ) ^ 2 :=
      (by norm_num : (2 : ℝ) < 3 ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hn_real3.le 2)
    linarith
  have h1β_nn : 0 ≤ 1 - β := sub_nonneg.mpr (by linarith)
  have h1β_le_one : 1 - β ≤ 1 := sub_le_self 1 hβ_pos.le
  refine ⟨α, β, m, hβ_pos, hβ_lt_α, hα_lt_half, ?_⟩
  have hm_prod : -α * c_hat * (m : ℝ) = -c_hat * (n : ℝ) := by
    dsimp only [α, m]; push_cast; field_simp [hn_pos.ne']
  have hlhs_le : a * Real.exp (-α * c_hat * (m : ℝ)) *
        mseX (Measure.dirac ()) erratum3H (erratum3X α) (erratum3Y α β) 0 +
      b * Real.exp (-β * d_hat * (m : ℝ)) *
        mseY (Measure.dirac ()) erratum3YStar (erratum3Y α β) 0 ≤
      (4 * |a| / c_hat ^ 2) / (n : ℝ) := by
    rw [erratum3_mseX_zero, mul_one, erratum3_mseY_zero, mul_zero, add_zero, hm_prod]
    calc a * Real.exp (-c_hat * (n : ℝ))
        ≤ |a| * Real.exp (-c_hat * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_pos _).le
      _ ≤ |a| * (4 / (c_hat ^ 2 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (exp_neg_mul_nat_le hc_hat (by omega : 1 ≤ n)) (abs_nonneg a)
      _ = (4 * |a| / c_hat ^ 2) / (n : ℝ) ^ 2 := by ring
      _ ≤ (4 * |a| / c_hat ^ 2) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos (le_self_pow₀ hn1 (by decide : 2 ≠ 0))
  have hu_nn := mseDecayU_nonneg erratum3H (Measure.dirac ()) (erratum3X α) (erratum3Y α β)
    (by linarith : α * 1 ≤ 1) c α m
  have hw_eq : mseDecayW erratum3H erratum3YStar (Measure.dirac ())
      (erratum3X α) (erratum3Y α β) 1 α 1 β 1 c α m =
      ∑ s ∈ Finset.range (m + 1),
        Real.exp (-c * α * ((m - s : ℕ) : ℝ)) * (β * (s : ℝ) * (1 - β) ^ s) := by
    rw [mseDecayW_def, erratum3_mseY_zero, mul_zero, zero_add, erratum3_mseX_zero, mul_one]
    have hmin : min (α * 1) (β * 1) = β := by rw [mul_one, mul_one]; exact min_eq_right hβ_lt_α.le
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [hmin, one_mul]
  have hpow_ge : (1 / 8 : ℝ) ≤ (1 - β) ^ (n ^ 3 + 1) := by
    have h8 : 8 ≤ n ^ 3 := (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_left (by omega) 3)
    simpa only [β, Nat.cast_pow] using one_sub_inv_pow_succ_ge_eighth h8
  have hn2_le_n3 : n ^ 2 ≤ n ^ 3 := by
    have h := Nat.mul_le_mul_left (n ^ 2) (by omega : 1 ≤ n)
    rw [mul_one, ← pow_succ] at h; exact h
  have hsub_icc : Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3) ⊆ Finset.range (m + 1) := by
    intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; dsimp only [m]
    exact Nat.lt_succ_of_le hs.2
  have hterm_ge : ∀ s ∈ Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3),
      Real.exp (-c) / 16 ≤
        Real.exp (-c * α * ((m - s : ℕ) : ℝ)) * (β * (s : ℝ) * (1 - β) ^ s) := by
    intro s hs; rw [Finset.mem_Icc] at hs
    have hms_le : ((m - s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : m - s ≤ n ^ 2 := by
        dsimp only [m]; have hsub := Nat.sub_le_sub_left hs.1 (n ^ 3)
        rwa [Nat.sub_sub_self hn2_le_n3] at hsub
      exact_mod_cast hnat
    have hexp_ge : Real.exp (-c) ≤ Real.exp (-c * α * ((m - s : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hprod : c * α * ((m - s : ℕ) : ℝ) ≤ c :=
        (mul_le_mul_of_nonneg_left hms_le (by positivity)).trans_eq
          (by dsimp only [α]; field_simp [hn_pos.ne'])
      linarith
    have hβs_ge : (1 / 2 : ℝ) ≤ β * (s : ℝ) := by
      have h2n2 : 2 * n ^ 2 ≤ n ^ 3 := by
        have h : n ^ 2 * 2 ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) (by omega : 2 ≤ n)
        have h3 : n ^ 3 = n ^ 2 * n := by ring
        omega
      have hnat : n ^ 3 ≤ 2 * s := by linarith [hs.1, Nat.add_sub_of_le hn2_le_n3, h2n2]
      have hreal : (n : ℝ) ^ 3 ≤ 2 * (s : ℝ) := by exact_mod_cast hnat
      dsimp only [β]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    have hpows_ge : (1 / 8 : ℝ) ≤ (1 - β) ^ s :=
      hpow_ge.trans (pow_le_pow_of_le_one h1β_nn h1β_le_one (Nat.le_succ_of_le hs.2))
    exact (by ring : Real.exp (-c) / 16 = Real.exp (-c) * ((1 / 2) * (1 / 8))).trans_le
      (mul_le_mul hexp_ge (mul_le_mul hβs_ge hpows_ge (by norm_num) (by linarith))
        (by norm_num) (Real.exp_pos _).le)
  have hw_ge : (n : ℝ) ^ 2 * (Real.exp (-c) / 16) ≤
      mseDecayW erratum3H erratum3YStar (Measure.dirac ())
        (erratum3X α) (erratum3Y α β) 1 α 1 β 1 c α m := by
    rw [hw_eq]
    have hcard : n ^ 2 ≤ (Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3)).card := by
      rw [Nat.card_Icc]; have hsub := Nat.sub_sub_self hn2_le_n3; omega
    have hcard_real : (n : ℝ) ^ 2 ≤ ((Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3)).card : ℝ) := by
      exact_mod_cast hcard
    calc (n : ℝ) ^ 2 * (Real.exp (-c) / 16)
        ≤ ((Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3)).card : ℝ) * (Real.exp (-c) / 16) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = ∑ _s ∈ Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3), (Real.exp (-c) / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.Icc (n ^ 3 - n ^ 2) (n ^ 3),
            Real.exp (-c * α * ((m - s : ℕ) : ℝ)) * (β * (s : ℝ) * (1 - β) ^ s) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ s ∈ Finset.range (m + 1),
            Real.exp (-c * α * ((m - s : ℕ) : ℝ)) * (β * (s : ℝ) * (1 - β) ^ s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun s _ _ ↦
            mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg hβ_pos.le (Nat.cast_nonneg s)) (pow_nonneg h1β_nn s))
  have hrhs_ge : C_pos * Real.exp (-c) / 16 ≤
      C_pos * (α + β) *
        (mseDecayU erratum3H (Measure.dirac ()) (erratum3X α) (erratum3Y α β) α 1 c α m +
          mseDecayW erratum3H erratum3YStar (Measure.dirac ())
            (erratum3X α) (erratum3Y α β) 1 α 1 β 1 c α m) := by
    calc C_pos * Real.exp (-c) / 16
        = C_pos * α * ((n : ℝ) ^ 2 * (Real.exp (-c) / 16)) := by
          dsimp only [α]; field_simp [hn_pos.ne']
      _ ≤ C_pos * (α + β) *
            (mseDecayU erratum3H (Measure.dirac ()) (erratum3X α) (erratum3Y α β) α 1 c α m +
              mseDecayW erratum3H erratum3YStar (Measure.dirac ())
                (erratum3X α) (erratum3Y α β) 1 α 1 β 1 c α m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le)
            (le_add_of_nonneg_of_le hu_nn hw_ge) (by positivity) (by positivity)
  have hstrict : (4 * |a| / c_hat ^ 2) / (n : ℝ) < C_pos * Real.exp (-c) / 16 := by
    rw [div_lt_iff₀ hn_pos]; have h1 := (div_lt_iff₀ htarget_pos).mp hn_bound; linarith
  exact hlhs_le.trans_lt (hstrict.trans_le hrhs_ge)

end CounterexampleProofs

end Papers.arxiv_2609_20409
