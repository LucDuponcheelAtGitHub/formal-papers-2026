module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnan Suresh, "Spectrally Corrected
   Polynomial Approximation for Quantum Singular Value Transformation", arXiv:2603.03998 (v2),
   https://arxiv.org/abs/2603.03998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03998.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancy Counterexamples and Repaired Statements

Formal counterexamples on canonical real polynomial and matrix carriers satisfying all standing
assumptions of `arXiv:2603.03998v2`, paired with the corresponding sharp repaired theorems,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Discrepancy 1 (`sec:remez`, `main.tex:214–216`, `eq:minimax`)**:
  `erratum_remez_not_equioscillating_d_add_two`,
  `erratum_remez_degree_one_counterexample`,
  `repaired_remez_equioscillation_count`.
- **Discrepancy 2a (`sec:polyapprox`, `main.tex:168–175`, `eq:tauDefinition`)**:
  `erratum_subnorm_domain_counterexample`,
  `repaired_bounded_normalizePoly_full`,
  `repaired_isQSVTPolyBounded_normalizePoly_self`.
- **Discrepancy 2b (`sec:polyapprox` & `sec:experiments`, `main.tex:170–180, 629–635`,
  `eq:psucc` vs `eq:compliance_qsvt`)**:
  `qsvtCompliance_with_lit_postSelectProb`,
  `repaired_qsvtCompliance_algebraic`,
  `repaired_qsvtCompliance_recovery`,
  `erratum_double_tau_compliance_counterexample`.
- **Discrepancy 3 (`sec:future`, §6.4, `main.tex:1019–1025`)**:
  `erratum_spectralExtMatrix_singular_counterexample`,
  `repaired_spectralExtPoly_interpolation`.
- **Discrepancy 4 (`sec:future`, §6.4, `main.tex:1019–1025`)**:
  `erratum_spectralExtPoly_not_preserve_error_profile`,
  `erratum_spectralExtPoly_remez_counterexample`,
  `repaired_spectralExtPoly_preserves_base_chebyshev_coeff`.

## Source correspondence

- `main.tex` (`arXiv:2603.03998v2`) and
  `README.md#formalization-notes`:
  - Discrepancy 1 (`main.tex:214–216`): odd minimax polynomials of degree `d = 2n - 1`
    equioscillate at `n + 1 = (d + 3) / 2` points in `[a, 1]`, never at `d + 2` points.
  - Discrepancy 2a (`main.tex:168–175`, `eq:tauDefinition`): normalizing by
    `τ = sup_{x ∈ [-1, -a] ∪ [a, 1]} |pHat(x)|` fails `|p(x)| ≤ 1` on `(-a, a) ⊂ [-1, 1]`;
    boundedness on `[-1, 1]` holds iff `sup_{x ∈ [-1, 1]} |pHat(x)| ≤ τ`.
  - Discrepancy 2b (`main.tex:170–180, 629–635`, `eq:psucc`, `eq:compliance_qsvt`): dividing
    `‖p(A)b‖²` by `τ²` when `p = pHat / τ` is already normalized introduces a spurious `1 / τ`
    factor in `C_{QSVT}`; `P_succ = ‖p(A)b‖² = ‖pHat(A)b‖² / τ²` recovers `C` identically.
  - Discrepancy 3 (`main.tex:1019–1025`, §6.4): higher odd Chebyshev functions
    `T_{2n₀+1}, …, T_{2(n₀+K)-1}` have interior zeros in `(0, 1)`, so `spectralExtMatrix` can be
    singular on `[a, 1]` unless `IsUnit (spectralExtMatrix n₀ lam)` holds.
  - Discrepancy 4 (`main.tex:1019–1025`, §6.4): adding higher-order odd Chebyshev corrections
    `∑_{ℓ=0}^{K-1} e_ℓ T_{2(n₀+ℓ)+1}(x)` zeroes the residual at `λ_k` and preserves the base
    odd Chebyshev coefficients `c₀`, so it alters `x p₀(x) - 1` whenever `spectralResidual ≠ 0`
    and destroys Remez equioscillation in general.
-/

public section

namespace Papers.arxiv_2603_03998

open scoped InnerProductSpace Matrix Polynomial RealInnerProductSpace

/-! ### 1. Discrepancy 1: Odd Remez Equioscillation Point Count -/

section Discrepancy1

/-- For every `0 < a < 1`, `1 ≤ n`, and odd polynomial `p ∈ Polynomial.oddPolySubmodule n`
(spanning odd Chebyshev polynomials up to degree `d = 2n - 1`), the weighted residual
`x * p(x) - 1` never equioscillates at `d + 2 = (2n - 1) + 2` points in `[a, 1]`. -/
theorem erratum_remez_not_equioscillating_d_add_two {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p ∈ Polynomial.oddPolySubmodule n) :
    ¬ Polynomial.IsWeightedEquioscillatingOn a 1 ((2 * n - 1) + 2) p :=
  Polynomial.not_isWeightedEquioscillatingOn_two_mul_add_one ha0 ha1 hn hp

/-- Concrete counterexample for `a = 1 / 2` and `n = 1` (`d = 1`, `d + 2 = 3`): the unique odd
degree-one minimax polynomial `p*(x) = (8 / 5) x` on `[1 / 2, 1]` achieves best uniform error
`3 / 5` and equioscillates at `n + 1 = 2` points (`1 / 2` and `1`), while failing `3`-point
equioscillation. -/
theorem erratum_remez_degree_one_counterexample :
    let pStar : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
    pStar ∈ Polynomial.oddPolySubmodule 1 ∧
      Polynomial.invWeightedError (1 / 2) pStar = Polynomial.invWeightedBestError (1 / 2) 1 ∧
      Polynomial.invWeightedBestError (1 / 2) 1 = 3 / 5 ∧
      (∀ p ∈ Polynomial.oddPolySubmodule 1,
        Polynomial.invWeightedError (1 / 2) p = Polynomial.invWeightedBestError (1 / 2) 1 →
          p = pStar) ∧
      Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 2 pStar ∧
      ¬ Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 3 pStar := by
  obtain ⟨hmem, herr, hbest, heq2, huniq, hnot3⟩ := Polynomial.oddInvBestApprox_one_half_one
  exact ⟨hmem, herr.trans hbest.symm, hbest, huniq, heq2, hnot3⟩

/-- Repaired odd Remez equioscillation characterization: for `0 < a < 1`, `1 ≤ n`, and
`p ∈ Polynomial.oddPolySubmodule n` (maximum degree `d = 2n - 1`), `p` attains the minimax error
`Polynomial.invWeightedBestError a n` on `[a, 1]` if and only if `x * p(x) - 1` equioscillates
at `n + 1 = ((2n - 1) + 3) / 2` points in `[a, 1]`. -/
theorem repaired_remez_equioscillation_count {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p ∈ Polynomial.oddPolySubmodule n) :
    ((2 * n - 1) + 3) / 2 = n + 1 ∧
      (Polynomial.invWeightedError a p = Polynomial.invWeightedBestError a n ↔
        Polynomial.IsWeightedEquioscillatingOn a 1 (n + 1) p) :=
  ⟨by omega, Polynomial.invWeightedError_eq_best_iff_isWeightedEquioscillatingOn ha0 ha1 hn hp⟩

end Discrepancy1

/-! ### 2. Discrepancy 2a: Subnormalization Domain on `[-1, 1]` vs `[-1, -a] ∪ [a, 1]` -/

section Discrepancy2a

private lemma abs_eval_subnormWitness_le_two {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |(7 * Polynomial.X - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 5 : ℝ[X]).eval x| ≤ 2 := by
  rcases hx with ⟨hx0, hx1⟩
  have heval : (7 * Polynomial.X - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 5 : ℝ[X]).eval x =
      7 * x - 14 * x ^ 3 + 8 * x ^ 5 := by simp
  rw [heval, abs_le]
  have hnonneg : 0 ≤ 7 * x - 14 * x ^ 3 + 8 * x ^ 5 := by
    have hsq : 0 ≤ (x ^ 2 - 7 / 8) ^ 2 := sq_nonneg _
    rw [show 7 * x - 14 * x ^ 3 + 8 * x ^ 5 = x * (8 * (x ^ 2 - 7 / 8) ^ 2 + 7 / 8) by ring]
    nlinarith
  have hupper : 7 * x - 14 * x ^ 3 + 8 * x ^ 5 ≤ 2 := by
    have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx3 : (1 / 8 : ℝ) ≤ x ^ 3 := by nlinarith
    have hfac : 0 ≤ (2 * x - 1) * ((1 - x) * (4 * x ^ 3 + 6 * x ^ 2 - 2) + x) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hid : 2 - (7 * x - 14 * x ^ 3 + 8 * x ^ 5) =
        (2 * x - 1) * ((1 - x) * (4 * x ^ 3 + 6 * x ^ 2 - 2) + x) := by ring
    linarith
  exact ⟨by linarith, hupper⟩

private lemma accurate_subnormWitness :
    IsQSVTPolyAccurate (1 / 2) (3 / 8)
      (7 * Polynomial.X - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 5) := by
  rw [isQSVTPolyAccurate_iff]
  intro x ⟨hx0, hx1⟩
  have heval :
      x * (7 * Polynomial.X - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 5 : ℝ[X]).eval x - 1 =
        8 * (x ^ 2 - 1 / 4) * (x ^ 2 - 1 / 2) * (x ^ 2 - 1) := by simp; ring
  rw [heval]
  set u : ℝ := x ^ 2
  have hu0 : (1 / 4 : ℝ) ≤ u := by dsimp [u]; nlinarith
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
  rcases le_total u (1 / 2) with hmid | hmid
  · have hprod1 : 0 ≤ (u - 1 / 4) * (1 / 2 - u) := mul_nonneg (by linarith) (by linarith)
    have hprod2 : (u - 1 / 4) * (1 / 2 - u) ≤ 1 / 64 := by nlinarith [sq_nonneg (u - 3 / 8)]
    rw [show 8 * (u - 1 / 4) * (u - 1 / 2) * (u - 1) =
        8 * ((u - 1 / 4) * (1 / 2 - u)) * (1 - u) by ring, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hprod1 : 0 ≤ (u - 1 / 2) * (1 - u) := mul_nonneg (by linarith) (by linarith)
    have hprod2 : (u - 1 / 2) * (1 - u) ≤ 1 / 16 := by nlinarith [sq_nonneg (u - 3 / 4)]
    rw [show 8 * (u - 1 / 4) * (u - 1 / 2) * (u - 1) =
        -(8 * (u - 1 / 4) * ((u - 1 / 2) * (1 - u))) by ring, abs_neg,
      abs_of_nonneg (by nlinarith)]
    nlinarith

/-- Concrete counterexample on `a = 1 / 2` refuting boundedness on `[-1, 1]` under normalization
by `polySubnormFactor (1 / 2) pHat`: the odd degree-five polynomial
`pHat(x) = 7x - 14x³ + 8x⁵` satisfies `|x pHat(x) - 1| ≤ 3 / 8` on `[1 / 2, 1]` and has
`polySubnormFactor (1 / 2) pHat = 2`, yet `|pHat(7 / 16)| > 2`, so
`normalizePoly (polySubnormFactor (1 / 2) pHat) pHat` violates `IsQSVTPolyBounded` (and hence
`IsQSVTPoly (1 / 2) ε` for every `ε : ℝ`). -/
theorem erratum_subnorm_domain_counterexample :
    let pHat : ℝ[X] := 7 * Polynomial.X - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 5
    let τ : ℝ := polySubnormFactor (1 / 2) pHat
    pHat ∈ Polynomial.oddPolySubmodule 3 ∧
      Polynomial.IsOddPoly pHat ∧
      IsQSVTPolyAccurate (1 / 2) (3 / 8) pHat ∧
      τ = 2 ∧
      2 < |pHat.eval (7 / 16)| ∧
      ¬ IsQSVTPolyBounded (normalizePoly τ pHat) ∧
      ∀ ε : ℝ, ¬ IsQSVTPoly (1 / 2) ε (normalizePoly τ pHat) := by
  set pHat : ℝ[X] := 7 * Polynomial.X - 14 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 5
  have hp_odd : Polynomial.IsOddPoly pHat :=
    Polynomial.isOddPoly_iff_eval_neg.mpr fun x ↦ by simp [pHat]; ring
  have hp_mem : pHat ∈ Polynomial.oddPolySubmodule 3 := by
    rw [Polynomial.mem_oddPolySubmodule_iff]
    refine ⟨hp_odd, fun k hk ↦ ?_⟩
    simp only [pHat, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    split_ifs <;> first | omega | norm_num
  have hτ : polySubnormFactor (1 / 2) pHat = 2 := by
    rw [polySubnormFactor_def]
    let D : Set ℝ := Set.Icc (-1 : ℝ) (-(1 / 2 : ℝ)) ∪ Set.Icc (1 / 2 : ℝ) 1
    have hD_comp : IsCompact D := isCompact_Icc.union isCompact_Icc
    have hcont : Continuous (fun x : ℝ ↦ |pHat.eval x|) := continuous_abs.comp pHat.continuous
    have himg_ne : ((fun x : ℝ ↦ |pHat.eval x|) '' D).Nonempty :=
      ⟨|pHat.eval (1 / 2)|, 1 / 2, Or.inr ⟨le_rfl, by norm_num⟩, rfl⟩
    refine le_antisymm (csSup_le himg_ne ?_) ?_
    · rintro _ ⟨x, hx | hx, rfl⟩
      · dsimp only
        have hnx : -x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hoddx : pHat.eval (-x) = -pHat.eval x :=
          Polynomial.isOddPoly_iff_eval_neg.mp hp_odd x
        rw [show |pHat.eval x| = |pHat.eval (-x)| by rw [hoddx, abs_neg]]
        exact abs_eval_subnormWitness_le_two hnx
      · exact abs_eval_subnormWitness_le_two hx
    · calc (2 : ℝ) = |pHat.eval (1 / 2)| := by simp [pHat]; norm_num
        _ ≤ sSup ((fun x : ℝ ↦ |pHat.eval x|) '' D) :=
          le_csSup (hD_comp.image hcont).bddAbove ⟨1 / 2, Or.inr ⟨le_rfl, by norm_num⟩, rfl⟩
  have heval_gt : 2 < |pHat.eval (7 / 16)| := by simp [pHat]; norm_num
  have hnot_bdd : ¬ IsQSVTPolyBounded (normalizePoly (polySubnormFactor (1 / 2) pHat) pHat) := by
    rw [isQSVTPolyBounded_iff, hτ]
    intro hbdd
    have h716 := hbdd (7 / 16) ⟨by norm_num, by norm_num⟩
    rw [normalizePoly_eval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h716
    linarith
  exact ⟨hp_mem, hp_odd, accurate_subnormWitness, hτ, heval_gt, hnot_bdd,
    fun ε hqsvt ↦ hnot_bdd (isQSVTPoly_iff (1 / 2) ε _ |>.mp hqsvt).2.1⟩

/-- Repaired QSVT boundedness characterization: for `0 < τ` and any `pHat : ℝ[X]`, the normalized
polynomial `normalizePoly τ pHat` satisfies `|p(x)| ≤ 1` on all of `[-1, 1]` if and only if
`polySubnormFactorFull pHat ≤ τ`. -/
theorem repaired_bounded_normalizePoly_full {τ : ℝ} (hτ : 0 < τ) (pHat : ℝ[X]) :
    IsQSVTPolyBounded (normalizePoly τ pHat) ↔ polySubnormFactorFull pHat ≤ τ := by
  rw [isQSVTPolyBounded_iff, polySubnormFactorFull_def]
  have hcont : Continuous (fun x : ℝ ↦ |pHat.eval x|) := continuous_abs.comp pHat.continuous
  have hne : ((fun x : ℝ ↦ |pHat.eval x|) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
    ⟨|pHat.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddAbove ((fun x : ℝ ↦ |pHat.eval x|) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image hcont).bddAbove
  refine ⟨fun h ↦ csSup_le hne ?_, fun hle x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := h x hx
    rwa [normalizePoly_eval, abs_mul, abs_inv, abs_of_pos hτ, inv_mul_le_iff₀ hτ, mul_one] at hx'
  · rw [normalizePoly_eval, abs_mul, abs_inv, abs_of_pos hτ, inv_mul_le_iff₀ hτ, mul_one]
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans hle

/-- Normalizing `pHat` by `polySubnormFactorFull pHat` whenever `0 < polySubnormFactorFull pHat`
guarantees `IsQSVTPolyBounded` on all of `[-1, 1]`. -/
theorem repaired_isQSVTPolyBounded_normalizePoly_self {pHat : ℝ[X]}
    (hpos : 0 < polySubnormFactorFull pHat) :
    IsQSVTPolyBounded (normalizePoly (polySubnormFactorFull pHat) pHat) :=
  (repaired_bounded_normalizePoly_full hpos pHat).mpr le_rfl

end Discrepancy2a

/-! ### 3. Discrepancy 2b: Double `τ`-Normalization in Post-Selection Probability -/

section Discrepancy2b

private lemma qsvtPolyVec_normalizePoly {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℝ) (pHat : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtPolyVec (normalizePoly τ pHat) A b = τ⁻¹ • qsvtPolyVec pHat A b := by
  rw [qsvtPolyVec_def, qsvtPolyVec_def, normalizePoly_def, map_smul, Matrix.smul_mulVec]

private lemma aeval_eq_inv_of_posDef_interp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {pHat : ℝ[X]}
    (hinterp :
      ∀ k : n, hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1) :
    Polynomial.aeval A pHat = A⁻¹ := by
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let ev : n → ℝ := hA.isHermitian.eigenvalues
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU_mul_star : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal ev * Uᴴ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hA.isHermitian.spectral_theorem
  have haeval :
      Polynomial.aeval A pHat = U * Matrix.diagonal (fun k ↦ pHat.eval (ev k)) * Uᴴ := by
    simpa [U, ev] using hA.isHermitian.aeval_eq_conj_diagonal pHat
  have hmul : A * Polynomial.aeval A pHat = 1 := by
    calc A * Polynomial.aeval A pHat
        = (U * Matrix.diagonal ev * Uᴴ) *
            (U * Matrix.diagonal (fun k ↦ pHat.eval (ev k)) * Uᴴ) := by
          conv_lhs => rw [haeval, hspec]
      _ = U * Matrix.diagonal ev * (Uᴴ * U) *
            Matrix.diagonal (fun k ↦ pHat.eval (ev k)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ev * Matrix.diagonal (fun k ↦ pHat.eval (ev k))) * Uᴴ := by
          rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix n n ℝ) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag :
              Matrix.diagonal (fun k ↦ ev k * pHat.eval (ev k)) = (1 : Matrix n n ℝ) := by
            simp_rw [ev, hinterp, Matrix.diagonal_one]
          rw [hdiag]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  have hdet : IsUnit A.det :=
    IsUnit.of_mul_eq_one (Polynomial.aeval A pHat).det
      (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  calc Polynomial.aeval A pHat
      = (A⁻¹ * A) * Polynomial.aeval A pHat := by
        rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
    _ = A⁻¹ * (A * Polynomial.aeval A pHat) := Matrix.mul_assoc _ _ _
    _ = A⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Substituting the doubly normalized expression `qsvtPostSelectProbLit τ p A b = ‖p(A)b‖² / τ²`
into `qsvtCompliance` when `p = normalizePoly τ pHat` (`0 < τ`, `qsvtPolyVec p A b ≠ 0`) yields
`dotProduct b (qsvtPolyVec pHat A b) / τ`, dividing by `τ` one time too many. -/
theorem qsvtCompliance_with_lit_postSelectProb {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℝ} (hτ : 0 < τ) (pHat : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ)
    (hvec : qsvtPolyVec (normalizePoly τ pHat) A b ≠ 0) :
    qsvtCompliance b (qsvtUnitSol (normalizePoly τ pHat) A b) τ
        (qsvtPostSelectProbLit τ (normalizePoly τ pHat) A b) =
      dotProduct b (qsvtPolyVec pHat A b) / τ := by
  set p : ℝ[X] := normalizePoly τ pHat
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 (qsvtPolyVec p A b)
  have hv_ne : ‖v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun hv0 ↦ hvec (congrArg WithLp.ofLp hv0)
  have hsqrt : Real.sqrt (qsvtPostSelectProbLit τ p A b) = ‖v‖ / τ := by
    rw [qsvtPostSelectProbLit_def, ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg v) hτ.le)]
  rw [qsvtCompliance_def, qsvtUnitSol_def, hsqrt]
  change dotProduct b (‖v‖⁻¹ • qsvtPolyVec p A b) * τ * (‖v‖ / τ) =
    dotProduct b (qsvtPolyVec pHat A b) / τ
  rw [dotProduct_smul, smul_eq_mul, qsvtPolyVec_normalizePoly, dotProduct_smul, smul_eq_mul]
  field_simp [hv_ne, hτ.ne']

/-- Repaired algebraic compliance identity: using `qsvtPostSelectProb p A b = ‖p(A)b‖²`, which
equals `‖pHat(A)b‖² / τ²` for `p = normalizePoly τ pHat` (`0 < τ`), `qsvtCompliance` evaluates to
`dotProduct b (qsvtPolyVec pHat A b)` without any spurious `1 / τ` factor. -/
theorem repaired_qsvtCompliance_algebraic {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℝ} (hτ : 0 < τ) (pHat : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtPostSelectProb (normalizePoly τ pHat) A b =
        ‖WithLp.toLp 2 (qsvtPolyVec pHat A b)‖ ^ 2 / τ ^ 2 ∧
      qsvtCompliance b (qsvtUnitSol (normalizePoly τ pHat) A b) τ
          (qsvtPostSelectProb (normalizePoly τ pHat) A b) =
        dotProduct b (qsvtPolyVec pHat A b) := by
  set p : ℝ[X] := normalizePoly τ pHat
  have hprob : qsvtPostSelectProb p A b = ‖WithLp.toLp 2 (qsvtPolyVec pHat A b)‖ ^ 2 / τ ^ 2 := by
    rw [qsvtPostSelectProb_def]
    have hlp :
        WithLp.toLp 2 (qsvtPolyVec p A b) = τ⁻¹ • WithLp.toLp 2 (qsvtPolyVec pHat A b) := by
      ext i; simp [p, qsvtPolyVec_normalizePoly]
    rw [hlp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ]
    field_simp [hτ.ne']
  refine ⟨hprob, ?_⟩
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 (qsvtPolyVec p A b)
  rw [qsvtCompliance_def, qsvtUnitSol_def, qsvtPostSelectProb_def, Real.sqrt_sq (norm_nonneg v)]
  change dotProduct b (‖v‖⁻¹ • qsvtPolyVec p A b) * τ * ‖v‖ =
    dotProduct b (qsvtPolyVec pHat A b)
  by_cases hv0 : v = 0
  · have hpvec0 : qsvtPolyVec p A b = 0 := congrArg WithLp.ofLp hv0
    have hhat0 : qsvtPolyVec pHat A b = 0 :=
      (smul_eq_zero.mp (qsvtPolyVec_normalizePoly τ pHat A b ▸ hpvec0)).resolve_left
        (inv_ne_zero hτ.ne')
    simp [hv0, hpvec0, hhat0]
  · rw [dotProduct_smul, smul_eq_mul, qsvtPolyVec_normalizePoly, dotProduct_smul, smul_eq_mul]
    field_simp [norm_ne_zero_iff.mpr hv0, hτ.ne']

/-- Repaired exact compliance recovery theorem: for any positive-definite `A : Matrix n n ℝ`,
vector `b : n → ℝ`, `0 < τ`, and polynomial `pHat : ℝ[X]` interpolating `1 / λ` on every
eigenvalue of `A`, `qsvtCompliance` evaluated with `qsvtPostSelectProb (normalizePoly τ pHat) A b`
equals `classicalCompliance A b` identically. -/
theorem repaired_qsvtCompliance_recovery {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (b : n → ℝ) {pHat : ℝ[X]}
    (hinterp :
      ∀ k : n, hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1)
    {τ : ℝ} (hτ : 0 < τ) :
    qsvtPostSelectProb (normalizePoly τ pHat) A b =
        ‖WithLp.toLp 2 (qsvtPolyVec pHat A b)‖ ^ 2 / τ ^ 2 ∧
      qsvtCompliance b (qsvtUnitSol (normalizePoly τ pHat) A b) τ
          (qsvtPostSelectProb (normalizePoly τ pHat) A b) =
        classicalCompliance A b := by
  obtain ⟨hprob, hcomp⟩ := repaired_qsvtCompliance_algebraic hτ pHat A b
  refine ⟨hprob, ?_⟩
  rw [hcomp, classicalCompliance_def, qsvtPolyVec_def, aeval_eq_inv_of_posDef_interp hA hinterp]

/-- Concrete `2 × 2` positive-definite counterexample refuting compliance recovery under
`qsvtPostSelectProbLit`: for `A = diag(1 / 2, 1)` (spectrum in `[1 / 2, 1]`), `b = (1, 0)`, and
the exact odd cubic inverse interpolant `pHat(x) = 5x - 4x³ = 2 T₁(x) - T₃(x)`, both
`polySubnormFactor (1 / 2) pHat` and `polySubnormFactorFull pHat` coincide (`τ ≥ 2 > 1`),
`classicalCompliance A b = 2`, and `qsvtPostSelectProb` recovers `2`, whereas
`qsvtPostSelectProbLit` yields `2 / τ ≠ classicalCompliance A b`. -/
theorem erratum_double_tau_compliance_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
    let b : Fin 2 → ℝ := ![1, 0]
    let pHat : ℝ[X] := 5 * Polynomial.X - 4 * Polynomial.X ^ 3
    let τ : ℝ := polySubnormFactorFull pHat
    let p : ℝ[X] := normalizePoly τ pHat
    A.PosDef ∧
      b ≠ 0 ∧
      pHat ∈ Polynomial.oddPolySubmodule 2 ∧
      Polynomial.IsOddPoly pHat ∧
      (∀ (hA : A.PosDef) (k : Fin 2),
        hA.isHermitian.eigenvalues k ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
          hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1) ∧
      polySubnormFactor (1 / 2) pHat = τ ∧
      2 ≤ τ ∧
      1 < τ ∧
      IsQSVTPolyBounded p ∧
      classicalCompliance A b = 2 ∧
      qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProbLit τ p A b) = 2 / τ ∧
      qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProbLit τ p A b) ≠
        classicalCompliance A b ∧
      qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b) =
        classicalCompliance A b := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  set b : Fin 2 → ℝ := ![1, 0]
  set pHat : ℝ[X] := 5 * Polynomial.X - 4 * Polynomial.X ^ 3
  set τ : ℝ := polySubnormFactorFull pHat
  set p : ℝ[X] := normalizePoly τ pHat
  have hA : A.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hb : b ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; norm_num [b] at h00
  have hp_odd : Polynomial.IsOddPoly pHat :=
    Polynomial.isOddPoly_iff_eval_neg.mpr fun x ↦ by simp [pHat]; ring
  have hp_mem : pHat ∈ Polynomial.oddPolySubmodule 2 := by
    rw [Polynomial.mem_oddPolySubmodule_iff]
    refine ⟨hp_odd, fun k hk ↦ ?_⟩
    simp only [pHat, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]
    split_ifs <;> first | omega | norm_num
  have hspec_interp : ∀ (hA' : A.PosDef) (k : Fin 2),
      hA'.isHermitian.eigenvalues k ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
        hA'.isHermitian.eigenvalues k * pHat.eval (hA'.isHermitian.eigenvalues k) = 1 := by
    intro hA' k
    let v : EuclideanSpace ℝ (Fin 2) := hA'.isHermitian.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hA'.isHermitian.eigenvectorBasis.orthonormal.1 k
    have hv_ne : (v : Fin 2 → ℝ) ≠ 0 := fun hz ↦ by
      have hv0 : v = 0 := by ext i; exact congrFun hz i
      rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
    have heig := hA'.isHermitian.mulVec_eigenvectorBasis k
    have h01 : (v : Fin 2 → ℝ) 0 ≠ 0 ∨ (v : Fin 2 → ℝ) 1 ≠ 0 := by
      by_contra! hboth; apply hv_ne; ext i; fin_cases i
      · exact hboth.1
      · exact hboth.2
    have hlam : hA'.isHermitian.eigenvalues k = 1 / 2 ∨ hA'.isHermitian.eigenvalues k = 1 := by
      rcases h01 with hv0 | hv1
      · left; have hc0 := congrFun heig 0
        simp only [A, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero] at hc0
        exact (mul_left_inj' hv0).mp hc0.symm
      · right; have hc1 := congrFun heig 1
        simp only [A, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero] at hc1
        exact (mul_left_inj' hv1).mp hc1.symm
    rcases hlam with hval | hval <;> rw [hval] <;> simp [pHat] <;> norm_num
  have hinterp : ∀ k : Fin 2,
      hA.isHermitian.eigenvalues k * pHat.eval (hA.isHermitian.eigenvalues k) = 1 :=
    fun k ↦ (hspec_interp hA k).2
  have hcont : Continuous (fun x : ℝ ↦ |pHat.eval x|) := continuous_abs.comp pHat.continuous
  have hτ_ge2 : 2 ≤ τ := by
    dsimp [τ]; rw [polySubnormFactorFull_def]
    calc (2 : ℝ) = |pHat.eval (1 / 2)| := by simp [pHat]; norm_num
      _ ≤ sSup ((fun x : ℝ ↦ |pHat.eval x|) '' Set.Icc (-1 : ℝ) 1) :=
        le_csSup (isCompact_Icc.image hcont).bddAbove ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hτ_gt1 : 1 < τ := by linarith
  have hτ_pos : 0 < τ := by linarith
  have hτ_eq : polySubnormFactor (1 / 2) pHat = τ := by
    dsimp [τ]; rw [polySubnormFactor_def, polySubnormFactorFull_def]
    let D : Set ℝ := Set.Icc (-1 : ℝ) (-(1 / 2 : ℝ)) ∪ Set.Icc (1 / 2 : ℝ) 1
    have hD_sub : D ⊆ Set.Icc (-1 : ℝ) 1 := by
      rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hD_comp : IsCompact D := isCompact_Icc.union isCompact_Icc
    have hD_ne : ((fun x : ℝ ↦ |pHat.eval x|) '' D).Nonempty :=
      ⟨|pHat.eval (1 / 2)|, 1 / 2, Or.inr ⟨le_rfl, by norm_num⟩, rfl⟩
    have hfull_ne : ((fun x : ℝ ↦ |pHat.eval x|) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
      ⟨|pHat.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    refine le_antisymm
      (csSup_le_csSup (isCompact_Icc.image hcont).bddAbove hD_ne (Set.image_mono hD_sub))
      (csSup_le hfull_ne ?_)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hmid : |x| ≤ 1 / 2
    · rw [abs_le] at hmid
      have hle2 : |pHat.eval x| ≤ 2 := by
        rw [show pHat.eval x = 5 * x - 4 * x ^ 3 by simp [pHat], abs_le]
        have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
        have hid1 : 2 - (5 * x - 4 * x ^ 3) = (1 - 2 * x) * (2 - x - 2 * x ^ 2) := by ring
        have hid2 : 2 + (5 * x - 4 * x ^ 3) = (1 + 2 * x) * (2 + x - 2 * x ^ 2) := by ring
        have hp1 : 0 ≤ (1 - 2 * x) * (2 - x - 2 * x ^ 2) := mul_nonneg (by linarith) (by linarith)
        have hp2 : 0 ≤ (1 + 2 * x) * (2 + x - 2 * x ^ 2) := mul_nonneg (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
      refine hle2.trans ?_
      calc (2 : ℝ) = |pHat.eval (1 / 2)| := by simp [pHat]; norm_num
        _ ≤ sSup ((fun y : ℝ ↦ |pHat.eval y|) '' D) :=
          le_csSup (hD_comp.image hcont).bddAbove ⟨1 / 2, Or.inr ⟨le_rfl, by norm_num⟩, rfl⟩
    · push Not at hmid
      have hxD : x ∈ D := by
        rcases lt_abs.mp hmid with hgt | hlt
        · exact Or.inr ⟨hgt.le, hx.2⟩
        · exact Or.inl ⟨hx.1, by linarith⟩
      exact le_csSup (hD_comp.image hcont).bddAbove ⟨x, hxD, rfl⟩
  have hp_bdd : IsQSVTPolyBounded p := repaired_isQSVTPolyBounded_normalizePoly_self hτ_pos
  have hpHat_vec : qsvtPolyVec pHat A b = A⁻¹ *ᵥ b := by
    rw [qsvtPolyVec_def, aeval_eq_inv_of_posDef_interp hA hinterp]
  have hvec_val : qsvtPolyVec pHat A b = ![2, 0] := by
    have hpHat_smul : pHat = (5 : ℝ) • Polynomial.X - (4 : ℝ) • Polynomial.X ^ 3 := by
      ext k; simp [pHat]
    rw [qsvtPolyVec_def, hpHat_smul, map_sub, map_smul, map_smul, map_pow, Polynomial.aeval_X]
    ext i
    fin_cases i <;>
      simp [A, b, Matrix.diagonal_pow, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_diagonal];
      norm_num
  have hclass : classicalCompliance A b = 2 := by
    rw [classicalCompliance_def, ← hpHat_vec, hvec_val]
    simp [b, dotProduct, Fin.sum_univ_two]
  have hp_vec_ne : qsvtPolyVec p A b ≠ 0 := by
    rw [qsvtPolyVec_normalizePoly, hvec_val]
    intro h0; have hc0 := congrFun h0 0; simp [hτ_pos.ne'] at hc0
  have hlit :
      qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProbLit τ p A b) = 2 / τ := by
    rw [qsvtCompliance_with_lit_postSelectProb hτ_pos pHat A b hp_vec_ne, hpHat_vec,
      ← classicalCompliance_def, hclass]
  have hlit_ne :
      qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProbLit τ p A b) ≠
        classicalCompliance A b := by
    rw [hlit, hclass]; intro heq
    linarith [(div_eq_iff hτ_pos.ne').mp heq]
  have hrep :
      qsvtCompliance b (qsvtUnitSol p A b) τ (qsvtPostSelectProb p A b) =
        classicalCompliance A b :=
    (repaired_qsvtCompliance_recovery hA b hinterp hτ_pos).2
  exact ⟨hA, hb, hp_mem, hp_odd, hspec_interp, hτ_eq, hτ_ge2, hτ_gt1, hp_bdd, hclass, hlit,
    hlit_ne, hrep⟩

end Discrepancy2b

/-! ### 4. Discrepancy 3: Singularity of the Higher-Degree Spectral Extension Matrix -/

section Discrepancy3

private lemma chebyshev_T_three_eval (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 3).eval x = 4 * x ^ 3 - 3 * x := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.T_add_two,
    show (1 + 1 : ℤ) = 2 by norm_num, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
  simp; ring

/-- Concrete counterexample on `[1 / 2, 1]` refuting unconditional nonsingularity of the `K × K`
spectral extension system: for `n₀ = 1`, `K = 1`, and eigenvalue `lam = ![√3 / 2]` in
`[1 / 2, 1]`, `T₃(√3 / 2) = 0`, so `spectralExtMatrix 1 lam = 0` is not invertible, and neither
`p₀ = 0` nor the degree-one Remez polynomial `p₀(x) = (8 / 5) x` admits any extension coefficient
`e : Fin 1 → ℝ` satisfying the eigenvalue interpolation constraint at `√3 / 2`. -/
theorem erratum_spectralExtMatrix_singular_counterexample :
    let lam : Fin 1 → ℝ := ![Real.sqrt 3 / 2]
    let pRemez : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
    Function.Injective lam ∧
      (∀ k : Fin 1, lam k ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
      (Matrix.diagonal lam).PosDef ∧
      spectralExtMatrix 1 lam = 0 ∧
      ¬ IsUnit (spectralExtMatrix 1 lam) ∧
      (¬ ∃ e : Fin 1 → ℝ,
        lam 0 *
          (0 + ∑ l : Fin 1,
            Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (1 + l.1) + 1 : ℕ)).eval
            (lam 0) = 1) ∧
      (¬ ∃ e : Fin 1 → ℝ,
        lam 0 *
          (pRemez + ∑ l : Fin 1,
            Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (1 + l.1) + 1 : ℕ)).eval
            (lam 0) = 1) ∧
      ¬ HasDiscreteAccuracy lam 0 (spectralExtPoly 1 lam pRemez) := by
  set lam : Fin 1 → ℝ := ![Real.sqrt 3 / 2]
  set pRemez : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
  have hinj : Function.Injective lam := fun i j _ ↦ Subsingleton.elim i j
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_le : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmem : ∀ k : Fin 1, lam k ∈ Set.Icc (1 / 2 : ℝ) 1 := fun k ↦ by
    rw [Subsingleton.elim k 0]; simp only [lam, Matrix.cons_val_zero, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hpd : (Matrix.diagonal lam).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro k; rw [Subsingleton.elim k 0]
    simp only [lam, Matrix.cons_val_zero]; positivity
  have hT3_zero : (Polynomial.Chebyshev.T ℝ 3).eval (Real.sqrt 3 / 2) = 0 := by
    rw [chebyshev_T_three_eval]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc 4 * (Real.sqrt 3 / 2) ^ 3 - 3 * (Real.sqrt 3 / 2)
        = (Real.sqrt 3 ^ 2 * 4 / 8 - 3 / 2) * Real.sqrt 3 := by ring
      _ = 0 := by rw [hsq]; ring
  have hmat0 : spectralExtMatrix 1 lam = 0 := by
    ext k l; rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
    simp [spectralExtMatrix_apply, lam, hT3_zero]
  have hnot_unit : ¬ IsUnit (spectralExtMatrix 1 lam) := hmat0 ▸ not_isUnit_zero
  have hno_zero :
      ¬ ∃ e : Fin 1 → ℝ,
        lam 0 *
          (0 + ∑ l : Fin 1,
            Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (1 + l.1) + 1 : ℕ)).eval
            (lam 0) = 1 := by
    rintro ⟨e, he⟩; simp [lam, hT3_zero] at he
  have hno_remez :
      ¬ ∃ e : Fin 1 → ℝ,
        lam 0 *
          (pRemez + ∑ l : Fin 1,
            Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (1 + l.1) + 1 : ℕ)).eval
            (lam 0) = 1 := by
    rintro ⟨e, he⟩
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, lam, Matrix.cons_val_zero, pRemez, hT3_zero, mul_zero, add_zero] at he
    have he' : (8 / 5 : ℝ) * (Real.sqrt 3 ^ 2 / 4) = 1 := by linarith
    rw [hsq] at he'; norm_num at he'
  have hnot_acc : ¬ HasDiscreteAccuracy lam 0 (spectralExtPoly 1 lam pRemez) := by
    rw [hasDiscreteAccuracy_iff]; intro hacc
    have h0 := abs_nonpos_iff.mp (hacc 0)
    exact hno_remez ⟨spectralExtCoeff 1 lam pRemez, by rw [← spectralExtPoly_def]; linarith⟩
  exact ⟨hinj, hmem, hpd, hmat0, hnot_unit, hno_zero, hno_remez, hnot_acc⟩

/-- Repaired spectral extension theorem: whenever `IsUnit (spectralExtMatrix n₀ lam)` holds,
`spectralExtCoeff n₀ lam p₀` is the unique coefficient vector solving the `K` eigenvalue
interpolation constraints for the higher odd Chebyshev basis, and `spectralExtPoly n₀ lam p₀`
achieves exact discrete accuracy (`ε = 0`) at all `K` eigenvalues. -/
theorem repaired_spectralExtPoly_interpolation {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (p₀ : ℝ[X])
    (hExt : IsUnit (spectralExtMatrix n₀ lam)) :
    (∀ k : Fin K, lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) = 1) ∧
      HasDiscreteAccuracy lam 0 (spectralExtPoly n₀ lam p₀) ∧
      (∃! e : Fin K → ℝ,
        ∀ k : Fin K,
          lam k *
            (p₀ + ∑ l : Fin K,
              Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval
              (lam k) = 1) := by
  have hdet : IsUnit (spectralExtMatrix n₀ lam).det :=
    (Matrix.isUnit_iff_isUnit_det (spectralExtMatrix n₀ lam)).mp hExt
  have hlin_iff :
      ∀ e : Fin K → ℝ,
        (∀ k : Fin K,
          lam k *
            (p₀ + ∑ l : Fin K,
              Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval
              (lam k) = 1) ↔
          spectralExtMatrix n₀ lam *ᵥ e = spectralResidual lam p₀ := fun e ↦ by
    rw [funext_iff]; refine forall_congr' fun k ↦ ?_
    rw [Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum, Matrix.mulVec, dotProduct,
      spectralResidual_apply]
    have hsum :
        (∑ l : Fin K,
          (Polynomial.evalRingHom (lam k))
            (Polynomial.C (e l) * Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ))) =
          ∑ l : Fin K, e l * (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval (lam k) :=
      Finset.sum_congr rfl fun l _ ↦ by simp
    have hmat :
        (∑ l : Fin K, spectralExtMatrix n₀ lam k l * e l) =
          lam k * ∑ l : Fin K,
            e l * (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval (lam k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [spectralExtMatrix_apply]; ring
    rw [hsum, Polynomial.coe_evalRingHom, hmat, mul_add]
    constructor <;> intro hk <;> linarith
  have hsol :
      spectralExtMatrix n₀ lam *ᵥ spectralExtCoeff n₀ lam p₀ = spectralResidual lam p₀ := by
    rw [spectralExtCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hinterp : ∀ k : Fin K, lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) = 1 := fun k ↦ by
    rw [spectralExtPoly_def]; exact (hlin_iff (spectralExtCoeff n₀ lam p₀)).mpr hsol k
  have hacc : HasDiscreteAccuracy lam 0 (spectralExtPoly n₀ lam p₀) := by
    rw [hasDiscreteAccuracy_iff]; intro k; rw [hinterp k, sub_self, abs_zero]
  refine ⟨hinterp, hacc, spectralExtCoeff n₀ lam p₀,
    (hlin_iff (spectralExtCoeff n₀ lam p₀)).mpr hsol, fun e he ↦ ?_⟩
  rw [spectralExtCoeff_def, ← (hlin_iff e).mp he, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end Discrepancy3

/-! ### 4. Discrepancy 4: Error Profile Distortion and Loss of Remez Equioscillation -/

section Discrepancy4

private lemma chebyshev_T_three_poly :
    Polynomial.Chebyshev.T ℝ 3 =
      Polynomial.C 4 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X := by
  rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.T_add_two,
    show (1 + 1 : ℤ) = 2 by norm_num, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
  simp only [Polynomial.C_ofNat]
  ring

private lemma eval_sub_one_pExtWitness (x : ℝ) :
    x * (Polynomial.C (17 / 5 : ℝ) * Polynomial.X -
      Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3).eval x - 1 =
      -(1 / 5) * (12 * x ^ 2 - 5) * (x ^ 2 - 1) := by
  simp
  ring

private lemma abs_eval_sub_one_pExtWitness_le {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |x * (Polynomial.C (17 / 5 : ℝ) * Polynomial.X -
      Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3).eval x - 1| ≤ 3 / 10 := by
  rw [eval_sub_one_pExtWitness, abs_le]
  set u : ℝ := x ^ 2
  have hu0 : (1 / 4 : ℝ) ≤ u := by dsimp [u]; nlinarith [hx.1]
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith [hx.1, hx.2]
  have hid_low :
      -(1 / 5 : ℝ) * (12 * u - 5) * (u - 1) + 3 / 10 =
        (1 / 10) * (4 * u - 1) * (7 - 6 * u) := by ring
  have hid_high :
      (3 / 10 : ℝ) - -(1 / 5) * (12 * u - 5) * (u - 1) =
        (1 / 240) * ((24 * u - 17) ^ 2 + 23) := by ring
  have hlow : 0 ≤ (1 / 10 : ℝ) * (4 * u - 1) * (7 - 6 * u) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hhigh : 0 ≤ (1 / 240 : ℝ) * ((24 * u - 17) ^ 2 + 23) := by positivity
  constructor <;> linarith

private lemma abs_eval_sub_one_pExtWitness_lt {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hne : x ≠ 1 / 2) :
    |x * (Polynomial.C (17 / 5 : ℝ) * Polynomial.X -
      Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3).eval x - 1| < 3 / 10 := by
  have hxgt : (1 / 2 : ℝ) < x := lt_of_le_of_ne hx.1 hne.symm
  rw [eval_sub_one_pExtWitness, abs_lt]
  set u : ℝ := x ^ 2
  have hu0 : (1 / 4 : ℝ) < u := by dsimp [u]; nlinarith
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith [hx.1, hx.2]
  have hid_low :
      -(1 / 5 : ℝ) * (12 * u - 5) * (u - 1) + 3 / 10 =
        (1 / 10) * (4 * u - 1) * (7 - 6 * u) := by ring
  have hid_high :
      (3 / 10 : ℝ) - -(1 / 5) * (12 * u - 5) * (u - 1) =
        (1 / 240) * ((24 * u - 17) ^ 2 + 23) := by ring
  have hlow : 0 < (1 / 10 : ℝ) * (4 * u - 1) * (7 - 6 * u) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hhigh : 0 < (1 / 240 : ℝ) * ((24 * u - 17) ^ 2 + 23) := by positivity
  constructor <;> linarith

private lemma invWeightedError_pExtWitness :
    Polynomial.invWeightedError (1 / 2)
      (Polynomial.C (17 / 5 : ℝ) * Polynomial.X -
        Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3) = 3 / 10 := by
  set pExt : ℝ[X] :=
    Polynomial.C (17 / 5 : ℝ) * Polynomial.X - Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3
  refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs, Polynomial.invWeightedResidualMap_apply]
    exact abs_eval_sub_one_pExtWitness_le x.2
  · have hle := ContinuousMap.norm_coe_le_norm
      (Polynomial.invWeightedResidualMap (1 / 2) pExt) ⟨1 / 2, by norm_num⟩
    rwa [Real.norm_eq_abs, Polynomial.invWeightedResidualMap_apply,
      show (1 / 2 : ℝ) * pExt.eval (1 / 2) - 1 = -(3 / 10) by simp [pExt]; norm_num,
      abs_neg, abs_of_pos (by norm_num)] at hle

private lemma not_isWeightedEquioscillatingOn_pExtWitness {m : ℕ} (hm : 2 ≤ m) :
    ¬ Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 m
      (Polynomial.C (17 / 5 : ℝ) * Polynomial.X -
        Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3) := by
  set pExt : ℝ[X] :=
    Polynomial.C (17 / 5 : ℝ) * Polynomial.X - Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3
  intro heq
  obtain ⟨t, ht, σ, hmono, hσ, hnode⟩ := Polynomial.isWeightedEquioscillatingOn_iff.mp heq
  have hnorm :
      ‖(Polynomial.X * pExt - 1).toContinuousMapOn (Set.Icc (1 / 2 : ℝ) 1)‖ = 3 / 10 := by
    rw [← Polynomial.invWeightedResidualMap_def, ← Polynomial.invWeightedError_def]
    exact invWeightedError_pExtWitness
  have ht_half : ∀ k : Fin m, t k = 1 / 2 := fun k ↦ by
    by_contra hne
    have hlt := abs_eval_sub_one_pExtWitness_lt (ht k) hne
    have hk := congrArg abs (hnode k)
    rw [hnorm, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10), abs_mul, abs_mul] at hk
    have hsign : |σ| * |(-1 : ℝ) ^ (k : ℕ)| = 1 := by
      rcases hσ with rfl | rfl <;> simp
    rw [hsign, one_mul] at hk
    linarith
  have hlt_idx : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have hlt_val := hmono hlt_idx
  rw [ht_half ⟨0, by omega⟩, ht_half ⟨1, by omega⟩] at hlt_val
  exact lt_irrefl _ hlt_val

/-- Whenever `IsUnit (spectralExtMatrix n₀ lam)` holds and `p₀` has a nonzero spectral residual
`spectralResidual lam p₀ ≠ 0`, `spectralExtPoly n₀ lam p₀` differs from `p₀` and changes the
pointwise residual magnitude `|λ_k p(λ_k) - 1|` to `0` at some eigenvalue `λ_k`, refuting exact
preservation of the continuous error profile. -/
theorem erratum_spectralExtPoly_not_preserve_error_profile {K n₀ : ℕ} {lam : Fin K → ℝ}
    {p₀ : ℝ[X]} (hExt : IsUnit (spectralExtMatrix n₀ lam))
    (hres : spectralResidual lam p₀ ≠ 0) :
    spectralExtPoly n₀ lam p₀ ≠ p₀ ∧
      ∃ k : Fin K,
        |lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) - 1| = 0 ∧
          |lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) - 1| ≠
            |lam k * p₀.eval (lam k) - 1| := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hres
  rw [spectralResidual_apply, Pi.zero_apply] at hk
  have hinterp := (repaired_spectralExtPoly_interpolation n₀ lam p₀ hExt).1 k
  have hext_zero : |lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) - 1| = 0 := by
    rw [hinterp, sub_self, abs_zero]
  have hp0_ne : |lam k * p₀.eval (lam k) - 1| ≠ 0 := by
    rw [ne_eq, abs_eq_zero]
    intro h0
    apply hk
    linarith
  have hne_err :
      |lam k * (spectralExtPoly n₀ lam p₀).eval (lam k) - 1| ≠
        |lam k * p₀.eval (lam k) - 1| := by
    rw [hext_zero]
    exact hp0_ne.symm
  refine ⟨fun heq ↦ hne_err (by rw [heq]), k, hext_zero, hne_err⟩

/-- Concrete counterexample on `a = 1 / 2`, `n₀ = 1`, `K = 1`, `lam = ![1]`, and the unique
degree-one Remez minimax polynomial `p*(x) = (8 / 5) x`: the spectral extension matrix is `1`
(nonsingular), `spectralExtCoeff 1 lam pStar 0 = -3 / 5`, `p_{ext}(x) = (17 / 5) x - (12 / 5) x³`,
the error at `λ_0 = 1` drops from `3 / 5` to `0`, the uniform error on `[1 / 2, 1]` changes from
`3 / 5` to `3 / 10` (attained uniquely at `x = 1 / 2`), and `p_{ext}` fails both `2`-point and
`3`-point equioscillation. -/
theorem erratum_spectralExtPoly_remez_counterexample :
    let lam : Fin 1 → ℝ := ![1]
    let pStar : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
    IsUnit (spectralExtMatrix 1 lam) ∧
      spectralExtCoeff 1 lam pStar 0 = -3 / 5 ∧
      spectralExtPoly 1 lam pStar =
        Polynomial.C (17 / 5 : ℝ) * Polynomial.X - Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3 ∧
      |lam 0 * pStar.eval (lam 0) - 1| = 3 / 5 ∧
      |lam 0 * (spectralExtPoly 1 lam pStar).eval (lam 0) - 1| = 0 ∧
      Polynomial.invWeightedError (1 / 2) (spectralExtPoly 1 lam pStar) = 3 / 10 ∧
      Polynomial.invWeightedError (1 / 2) (spectralExtPoly 1 lam pStar) ≠
        Polynomial.invWeightedError (1 / 2) pStar ∧
      ¬ Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 2 (spectralExtPoly 1 lam pStar) ∧
      ¬ Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 3 (spectralExtPoly 1 lam pStar) := by
  set lam : Fin 1 → ℝ := ![1]
  set pStar : ℝ[X] := Polynomial.C (8 / 5 : ℝ) * Polynomial.X
  have hmat1 : spectralExtMatrix 1 lam = 1 := by
    ext k l
    rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
    simp [spectralExtMatrix_apply, lam]
  have hunit : IsUnit (spectralExtMatrix 1 lam) := hmat1 ▸ isUnit_one
  have hcoeff0 : spectralExtCoeff 1 lam pStar 0 = -3 / 5 := by
    rw [spectralExtCoeff_def, hmat1, inv_one, Matrix.one_mulVec, spectralResidual_apply]
    simp [lam, pStar]
    norm_num
  have hpExt :
      spectralExtPoly 1 lam pStar =
        Polynomial.C (17 / 5 : ℝ) * Polynomial.X -
          Polynomial.C (12 / 5 : ℝ) * Polynomial.X ^ 3 := by
    rw [spectralExtPoly_def, Fin.sum_univ_one]
    simp only [Fin.val_zero, add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, hcoeff0,
      chebyshev_T_three_poly, pStar, mul_sub, ← mul_assoc, ← Polynomial.C_mul]
    rw [show (17 / 5 : ℝ) = (-3 / 5) * (-3) + 8 / 5 by norm_num,
      show (-3 / 5 : ℝ) * 4 = -(12 / 5) by norm_num,
      show (-3 / 5 : ℝ) * 3 = -(9 / 5) by norm_num, Polynomial.C_add, Polynomial.C_neg,
      Polynomial.C_neg]
    ring
  have hpStar_at_one : |lam 0 * pStar.eval (lam 0) - 1| = 3 / 5 := by
    simp [lam, pStar]
    norm_num
  have hpExt_at_one : |lam 0 * (spectralExtPoly 1 lam pStar).eval (lam 0) - 1| = 0 := by
    rw [hpExt]
    simp [lam]
    norm_num
  have hpExt_err : Polynomial.invWeightedError (1 / 2) (spectralExtPoly 1 lam pStar) = 3 / 10 := by
    rw [hpExt]
    exact invWeightedError_pExtWitness
  have hpStar_err : Polynomial.invWeightedError (1 / 2) pStar = 3 / 5 :=
    Polynomial.oddInvBestApprox_one_half_one.2.1
  have herr_ne :
      Polynomial.invWeightedError (1 / 2) (spectralExtPoly 1 lam pStar) ≠
        Polynomial.invWeightedError (1 / 2) pStar := by
    rw [hpExt_err, hpStar_err]
    norm_num
  have hnot2 :
      ¬ Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 2 (spectralExtPoly 1 lam pStar) := by
    rw [hpExt]
    exact not_isWeightedEquioscillatingOn_pExtWitness le_rfl
  have hnot3 :
      ¬ Polynomial.IsWeightedEquioscillatingOn (1 / 2) 1 3 (spectralExtPoly 1 lam pStar) := by
    rw [hpExt]
    exact not_isWeightedEquioscillatingOn_pExtWitness (by norm_num)
  exact ⟨hunit, hcoeff0, hpExt, hpStar_at_one, hpExt_at_one, hpExt_err, herr_ne, hnot2, hnot3⟩

/-- Repaired spectral-extension structure theorem: for `p₀ = Polynomial.oddChebyshevExpand c₀`,
`spectralExtPoly n₀ lam p₀` equals
`Polynomial.oddChebyshevExpand (Fin.append c₀ (spectralExtCoeff n₀ lam p₀))`, so the first `n₀`
odd Chebyshev coefficients `c₀ j` are preserved identically while the higher-order terms
`T_{2(n₀+ℓ)+1}` absorb the residual at `lam`. -/
theorem repaired_spectralExtPoly_preserves_base_chebyshev_coeff {K n₀ : ℕ}
    (lam : Fin K → ℝ) (c₀ : Fin n₀ → ℝ) (j : Fin n₀) :
    let p₀ : ℝ[X] := Polynomial.oddChebyshevExpand c₀
    spectralExtPoly n₀ lam p₀ =
        Polynomial.oddChebyshevExpand (Fin.append c₀ (spectralExtCoeff n₀ lam p₀)) ∧
      Fin.append c₀ (spectralExtCoeff n₀ lam p₀) (Fin.castAdd K j) = c₀ j := by
  dsimp only
  refine ⟨?_, Fin.append_left c₀ (spectralExtCoeff n₀ lam (Polynomial.oddChebyshevExpand c₀)) j⟩
  rw [spectralExtPoly_def, Polynomial.oddChebyshevExpand_def, Polynomial.oddChebyshevExpand_def,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Fin.append_right]

end Discrepancy4

end Papers.arxiv_2603_03998
