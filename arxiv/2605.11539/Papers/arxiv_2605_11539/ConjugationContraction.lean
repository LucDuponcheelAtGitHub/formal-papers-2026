module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2605_11539.DerivativeBounds

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Block Conjugation Bounds and MVT Contraction for the Min-Max Operator

This module formalizes the $5 \times 5$ block conjugation operator, the convex CDF box set, and
the mean-value-theorem contraction to weak convergence from Section 5.1 of Angel, Ray, and Spinka
(`arXiv:2605.11539v1`) on $\ell_\infty(2\mathbb{Z}) \simeq (\mathbb{Z} \to_b \mathbb{R})$, in Lean
with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.centerIdx`, `Papers.arxiv_2605_11539.matrixInfNorm`,
  `Papers.arxiv_2605_11539.extendMatrix5`, `Papers.arxiv_2605_11539.extendMatrix5Equiv`,
  `Papers.arxiv_2605_11539.dPsiApprox5`, `Papers.arxiv_2605_11539.diracNegTwoCdf`:
  $5 \times 5$ block conjugation operators, central derivative submatrix, and point-mass CDF.
* `Papers.arxiv_2605_11539.counterexample_lem_conjugation_condition`,
  `Papers.arxiv_2605_11539.norm_conj_dPsiOp_le`,
  `Papers.arxiv_2605_11539.norm_conj_extendMatrix5Equiv_dPsiOp_le`,
  `Papers.arxiv_2605_11539.norm_conj_extendMatrix5Equiv_dPsiOp_le_of_mem_cdfBoxSet`:
  compiling counterexample to the literal inequality of Lemma 5.4 and the sharp repaired
  conjugation bound.
* `Papers.arxiv_2605_11539.cdfBoxSet`, `Papers.arxiv_2605_11539.mem_cdfBoxSet_iff`,
  `Papers.arxiv_2605_11539.convex_cdfBoxSet`: the convex box of monotone sequences.
* `Papers.arxiv_2605_11539.probMeasureRealOfIntCdf_gameCdf_eq`,
  `Papers.arxiv_2605_11539.tendsto_gameCdf_and_law_of_contraction`,
  `Papers.arxiv_2605_11539.tendsto_gameLaw_of_contraction`: mean-value-theorem contraction
  deducing uniform CDF convergence and weak convergence of the game value laws in
  `ProbabilityMeasure ℝ` from Proposition 5.1.

## Source correspondence

* Section 5.1, Proposition 5.1 and MVT proof (`minmax_tree.tex`, lines 902–926):
  `tendsto_gameCdf_and_law_of_contraction`, `tendsto_gameLaw_of_contraction`.
* Section 5.1, Lemma 5.4 & Claim 5.5 (`minmax_tree.tex`, lines 1004–1041): `extendMatrix5`,
  `extendMatrix5Equiv`, `dPsiApprox5`, `matrixInfNorm`, `cdfBoxSet`, `convex_cdfBoxSet`,
  `counterexample_lem_conjugation_condition`, `norm_conj_dPsiOp_le`.

## Formalization notes

* In Section 5.1, Lemma 5.4 (`lem:conjugation_condition`, `minmax_tree.tex`, lines 1004–1033),
  the proof bounds all entries outside the central $5 \times 5$ block $D_{22}$ by
  $\varepsilon_{a,b}$ via Lemma 5.3; however, Lemma 5.3 only covers rows $i < -4$ and $i > 4$,
  omitting the two boundary entries $(D\Psi|_x)_{-4,-6}$ (in $D_{21}$) and $(D\Psi|_x)_{4,6}$ (in
  $D_{23}$). `counterexample_lem_conjugation_condition` exhibits $d = 3$, $\tilde{E} = I_5$,
  $a = 1$, $b = 0$, and $x = \mathrm{cdf}(\delta_{-2})$ where the right-hand side equals
  $4050/4096$ while the operator norm is at least $4410/4096$. `norm_conj_dPsiOp_le` proves the
  sharp repaired bound retaining both boundary entries without additional hypotheses.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2605_11539

/-! ### 1. $5 \times 5$ Block Conjugation: Counterexample & Sharp Repaired Bound -/

private noncomputable def bcfOfBound (f : ℤ → ℝ) (M : ℝ) (hM : ∀ k : ℤ, |f k| ≤ M) : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * M) fun i j ↦ by
    rw [Real.dist_eq]
    calc
      |f i - f j| ≤ |f i| + |f j| := abs_sub (f i) (f j)
      _ ≤ M + M := add_le_add (hM i) (hM j)
      _ = 2 * M := by ring

private lemma bcfOfBound_apply (f : ℤ → ℝ) (M : ℝ) (hM : ∀ k : ℤ, |f k| ≤ M) (k : ℤ) :
    bcfOfBound f M hM k = f k := rfl

/-- Central coordinate index `centerIdx i = (i : ℤ) - 2`, mapping `Fin 5` onto
`{-2, -1, 0, 1, 2}` (representing the even integers `{-4, -2, 0, 2, 4}` divided by 2). -/
def centerIdx (i : Fin 5) : ℤ := (i : ℤ) - 2

theorem centerIdx_def (i : Fin 5) : centerIdx i = (i : ℤ) - 2 := by rfl

theorem centerIdx_injective : Injective centerIdx := fun i j h ↦ by
  apply Fin.ext
  have h' : (i : ℤ) - 2 = (j : ℤ) - 2 := h
  lia

/-- Induced $\ell_\infty$ operator norm (maximum absolute row sum) of a $5 \times 5$ real
matrix. -/
noncomputable def matrixInfNorm (A : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin 5 ↦ ∑ j : Fin 5, |A i j|)

theorem matrixInfNorm_def (A : Matrix (Fin 5) (Fin 5) ℝ) :
    matrixInfNorm A =
      Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin 5 ↦ ∑ j : Fin 5, |A i j|) := by rfl

theorem sum_abs_le_matrixInfNorm (A : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) :
    ∑ j : Fin 5, |A i j| ≤ matrixInfNorm A :=
  Finset.le_sup' (fun k : Fin 5 ↦ ∑ j : Fin 5, |A k j|) (Finset.mem_univ i)

theorem matrixInfNorm_nonneg (A : Matrix (Fin 5) (Fin 5) ℝ) : 0 ≤ matrixInfNorm A :=
  (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A 0 j)).trans (sum_abs_le_matrixInfNorm A 0)

private lemma extendMatrix5_fun_abs_le (E : Matrix (Fin 5) (Fin 5) ℝ) (v : ℤ →ᵇ ℝ) (k : ℤ) :
    |(if h : -2 ≤ k ∧ k ≤ 2 then
        ∑ j : Fin 5, E ⟨(k + 2).toNat, by lia⟩ j * v (centerIdx j)
      else v k)| ≤ max 1 (matrixInfNorm E) * ‖v‖ := by
  split_ifs with hk
  · set i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
    calc
      |∑ j : Fin 5, E i j * v (centerIdx j)|
        ≤ ∑ j : Fin 5, |E i j * v (centerIdx j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 5, |E i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm (centerIdx j)) (abs_nonneg _)
      _ = (∑ j : Fin 5, |E i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ matrixInfNorm E * ‖v‖ :=
          mul_le_mul_of_nonneg_right (sum_abs_le_matrixInfNorm E i) (norm_nonneg v)
      _ ≤ max 1 (matrixInfNorm E) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
  · calc
      |v k| ≤ 1 * ‖v‖ := by
        simpa [Real.norm_eq_abs, one_mul] using v.norm_coe_le_norm k
      _ ≤ max 1 (matrixInfNorm E) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)

/-- Extension of a $5 \times 5$ matrix `E` to a bounded linear operator on `ℤ →ᵇ ℝ`, acting as `E`
on `{-2, -1, 0, 1, 2}` and as the identity outside `[-2, 2]`. -/
noncomputable def extendMatrix5 (E : Matrix (Fin 5) (Fin 5) ℝ) : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        bcfOfBound
          (fun k ↦ if h : -2 ≤ k ∧ k ≤ 2 then
            ∑ j : Fin 5, E ⟨(k + 2).toNat, by lia⟩ j * v (centerIdx j) else v k)
          (max 1 (matrixInfNorm E) * ‖v‖) (extendMatrix5_fun_abs_le E v)
      map_add' := fun v w ↦ by
        ext k
        simp only [bcfOfBound_apply, add_apply]
        split_ifs with hk
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · rfl
      map_smul' := fun c v ↦ by
        ext k
        simp only [bcfOfBound_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hk
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · rfl }
    (max 1 (matrixInfNorm E)) fun v ↦ by
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg v))).mpr fun k ↦ ?_
      simpa [Real.norm_eq_abs, bcfOfBound_apply] using extendMatrix5_fun_abs_le E v k

@[simp]
theorem extendMatrix5_apply_centerIdx (E : Matrix (Fin 5) (Fin 5) ℝ) (v : ℤ →ᵇ ℝ) (i : Fin 5) :
    extendMatrix5 E v (centerIdx i) = ∑ j : Fin 5, E i j * v (centerIdx j) := by
  change (if h : -2 ≤ centerIdx i ∧ centerIdx i ≤ 2 then
    ∑ j : Fin 5, E ⟨(centerIdx i + 2).toNat, by lia⟩ j * v (centerIdx j) else v (centerIdx i)) = _
  split_ifs with hmem
  · have hidx : (⟨(centerIdx i + 2).toNat, by lia⟩ : Fin 5) = i := by
      apply Fin.ext
      simp [centerIdx_def]
    rw [hidx]
  · exfalso
    apply hmem
    rw [centerIdx_def]
    lia

theorem extendMatrix5_apply_of_lt (E : Matrix (Fin 5) (Fin 5) ℝ) (v : ℤ →ᵇ ℝ) {k : ℤ}
    (hk : k < -2) : extendMatrix5 E v k = v k := by
  change (if h : -2 ≤ k ∧ k ≤ 2 then _ else v k) = v k
  split_ifs with hmem
  · lia
  · rfl

theorem extendMatrix5_apply_of_gt (E : Matrix (Fin 5) (Fin 5) ℝ) (v : ℤ →ᵇ ℝ) {k : ℤ}
    (hk : 2 < k) : extendMatrix5 E v k = v k := by
  change (if h : -2 ≤ k ∧ k ≤ 2 then _ else v k) = v k
  split_ifs with hmem
  · lia
  · rfl

/-- Extending the $5 \times 5$ identity matrix yields the identity operator on `ℤ →ᵇ ℝ`. -/
@[simp]
theorem extendMatrix5_one :
    extendMatrix5 (1 : Matrix (Fin 5) (Fin 5) ℝ) = ContinuousLinearMap.id ℝ (ℤ →ᵇ ℝ) := by
  ext v k
  rw [ContinuousLinearMap.id_apply]
  by_cases h1 : k < -2
  · exact extendMatrix5_apply_of_lt 1 v h1
  · by_cases h2 : 2 < k
    · exact extendMatrix5_apply_of_gt 1 v h2
    · let i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
      have hi : centerIdx i = k := by simp [centerIdx_def, i]; lia
      rw [← hi, extendMatrix5_apply_centerIdx]
      simp [Matrix.one_apply]

/-- `extendMatrix5` is multiplicative:
`extendMatrix5 (A * B) = extendMatrix5 A ∘L extendMatrix5 B`. -/
theorem extendMatrix5_mul (A B : Matrix (Fin 5) (Fin 5) ℝ) :
    extendMatrix5 (A * B) = extendMatrix5 A ∘L extendMatrix5 B := by
  ext v k
  rw [ContinuousLinearMap.comp_apply]
  by_cases h1 : k < -2
  · rw [extendMatrix5_apply_of_lt _ _ h1, extendMatrix5_apply_of_lt _ _ h1,
      extendMatrix5_apply_of_lt _ _ h1]
  · by_cases h2 : 2 < k
    · rw [extendMatrix5_apply_of_gt _ _ h2, extendMatrix5_apply_of_gt _ _ h2,
        extendMatrix5_apply_of_gt _ _ h2]
    · let i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
      have hi : centerIdx i = k := by simp [centerIdx_def, i]; lia
      rw [← hi, extendMatrix5_apply_centerIdx, extendMatrix5_apply_centerIdx]
      simp_rw [extendMatrix5_apply_centerIdx, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring

/-- Continuous linear equivalence on `ℤ →ᵇ ℝ` induced by an invertible $5 \times 5$ matrix pair
`(E, Einv)`. -/
noncomputable def extendMatrix5Equiv (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
    (h1 : E * Einv = 1) (h2 : Einv * E = 1) : (ℤ →ᵇ ℝ) ≃L[ℝ] (ℤ →ᵇ ℝ) :=
  { toLinearEquiv :=
      { toFun := extendMatrix5 E
        invFun := extendMatrix5 Einv
        map_add' := map_add (extendMatrix5 E)
        map_smul' := map_smul (extendMatrix5 E)
        left_inv := fun v ↦ by
          change (extendMatrix5 Einv ∘L extendMatrix5 E) v = v
          rw [← extendMatrix5_mul, h2, extendMatrix5_one, ContinuousLinearMap.id_apply]
        right_inv := fun v ↦ by
          change (extendMatrix5 E ∘L extendMatrix5 Einv) v = v
          rw [← extendMatrix5_mul, h1, extendMatrix5_one, ContinuousLinearMap.id_apply] }
    continuous_toFun := (extendMatrix5 E).continuous
    continuous_invFun := (extendMatrix5 Einv).continuous }

@[simp]
theorem coe_extendMatrix5Equiv (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
    (h1 : E * Einv = 1) (h2 : Einv * E = 1) :
    (extendMatrix5Equiv E Einv h1 h2 : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) = extendMatrix5 E := by rfl

@[simp]
theorem coe_extendMatrix5Equiv_symm (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
    (h1 : E * Einv = 1) (h2 : Einv * E = 1) :
    ((extendMatrix5Equiv E Einv h1 h2).symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) =
      extendMatrix5 Einv := by rfl

/-- Central $5 \times 5$ tridiagonal submatrix $D\Psi|_x^{\mathrm{approx}}$ on
`{-2, -1, 0, 1, 2}` (representing even indices `{-4, -2, 0, 2, 4}`). -/
noncomputable def dPsiApprox5 (d : ℕ) (x : ℤ →ᵇ ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦
    let k := centerIdx i
    let m := centerIdx j
    if m = k - 1 then dRoundStepGX d (x (k - 1)) (x k) (x (k + 1))
    else if m = k then dRoundStepGY d (x (k - 1)) (x k) (x (k + 1))
    else if m = k + 1 then dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1))
    else 0

theorem dPsiApprox5_def (d : ℕ) (x : ℤ →ᵇ ℝ) (i j : Fin 5) :
    dPsiApprox5 d x i j =
      if centerIdx j = centerIdx i - 1 then
        dRoundStepGX d (x (centerIdx i - 1)) (x (centerIdx i)) (x (centerIdx i + 1))
      else if centerIdx j = centerIdx i then
        dRoundStepGY d (x (centerIdx i - 1)) (x (centerIdx i)) (x (centerIdx i + 1))
      else if centerIdx j = centerIdx i + 1 then
        dRoundStepGZ d (x (centerIdx i - 1)) (x (centerIdx i)) (x (centerIdx i + 1))
      else 0 := by rfl

private lemma dPsiOp_apply_centerIdx (d : ℕ) (x w : ℤ →ᵇ ℝ) (l : Fin 5) :
    dPsiOp d x w (centerIdx l) =
      (∑ m : Fin 5, dPsiApprox5 d x l m * w (centerIdx m)) +
        (if l = 0 then dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * w (-3) else 0) +
        (if l = 4 then dRoundStepGZ d (x 1) (x 2) (x 3) * w 3 else 0) := by
  fin_cases l <;>
    simp [dPsiOp_apply, dPsiApprox5_def, centerIdx_def, Fin.sum_univ_five,
      add_comm, add_assoc]

/-- The even integer CDF of the point mass $\delta_{-2}$ (`1` on `[-2, ∞)` and `0` on
`(-∞, -2)`). -/
def diracNegTwoCdf (i : ℤ) : ℝ := if -2 ≤ i then 1 else 0

theorem diracNegTwoCdf_def (i : ℤ) : diracNegTwoCdf i = if -2 ≤ i then 1 else 0 := by rfl

/-- `diracNegTwoCdf` is an even integer cumulative distribution function. -/
theorem isEvenIntCdf_diracNegTwoCdf : IsEvenIntCdf diracNegTwoCdf := by
  refine (isEvenIntCdf_def _).mpr ⟨(isIntCdf_def _).mpr ⟨fun i j hij ↦ ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · simp only [diracNegTwoCdf_def]
    split_ifs <;> first | exact le_rfl | lia | norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-2)] with i hi
    simp [diracNegTwoCdf_def, not_le.mpr hi]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-2)] with i hi
    simp [diracNegTwoCdf_def, hi]
  · simp only [diracNegTwoCdf_def]
    have h1 : (-2 : ℤ) ≤ 2 * i ↔ -1 ≤ i := by lia
    have h2 : (-2 : ℤ) ≤ 2 * i + 1 ↔ -1 ≤ i := by lia
    by_cases hi : -1 ≤ i <;> simp [h1, h2, hi]

/-- Counterexample to the un-repaired block-conjugation inequality: for $d = 3$, $\tilde{E} = I_5$,
$a = 1$, $b = 0$, and the even CDF $x_0 = \mathrm{cdf}(\delta_{-2})$ (which satisfies
$x_0(4) = 1 \ge a$ and $x_0(-4) = 0 \le b$), the omitted boundary entry
$(D\Psi|_{x_0})_{-4,-6} = 441/1024$ pushes the true operator norm to at least $4410/4096$,
strictly exceeding the un-repaired bound $4050/4096$. -/
theorem counterexample_lem_conjugation_condition :
    let x₀ : ℤ →ᵇ ℝ := evenSeqOfCdf diracNegTwoCdf isEvenIntCdf_diracNegTwoCdf.isIntCdf
    (1 : ℝ) ≤ x₀ 2 ∧ x₀ (-2) ≤ (0 : ℝ) ∧
      matrixInfNorm (dPsiApprox5 3 x₀) +
          5 * 1 * ((3 : ℝ) ^ 2 * (1 - 1) ^ 2 + (3 : ℝ) ^ 2 * (1 - (1 - 0) ^ 3) ^ 2) =
        4050 / 4096 ∧
      (4410 / 4096 : ℝ) ≤
        ‖extendMatrix5 1 ∘L dPsiOp 3 x₀ ∘L extendMatrix5 1‖ ∧
      matrixInfNorm (dPsiApprox5 3 x₀) +
          5 * 1 * ((3 : ℝ) ^ 2 * (1 - 1) ^ 2 + (3 : ℝ) ^ 2 * (1 - (1 - 0) ^ 3) ^ 2) <
        ‖extendMatrix5 1 ∘L dPsiOp 3 x₀ ∘L extendMatrix5 1‖ := by
  dsimp only
  set x₀ : ℤ →ᵇ ℝ := evenSeqOfCdf diracNegTwoCdf isEvenIntCdf_diracNegTwoCdf.isIntCdf
  have hx₀ : ∀ k : ℤ, x₀ k = if -1 ≤ k then 1 else 0 := fun k ↦ by
    simp only [x₀, evenSeqOfCdf_apply, diracNegTwoCdf_def]
    have hiff : (-2 : ℤ) ≤ 2 * k ↔ -1 ≤ k := by lia
    by_cases hk : -1 ≤ k <;> simp [hiff, hk]
  have hrow0 : ∑ j : Fin 5, |dPsiApprox5 3 x₀ 0 j| = 2646 / 4096 := by
    simp [Fin.sum_univ_five, dPsiApprox5_def, centerIdx_def, dRoundStepG_x_def, dRoundStepG_y_def,
      dRoundStepG_z_def, innerH_def, factorJ_def, hx₀]
    norm_num
  have hrow1 : ∑ j : Fin 5, |dPsiApprox5 3 x₀ 1 j| = 4050 / 4096 := by
    simp [Fin.sum_univ_five, dPsiApprox5_def, centerIdx_def, dRoundStepG_x_def, dRoundStepG_y_def,
      dRoundStepG_z_def, innerH_def, factorJ_def, hx₀]
    norm_num
  have hrow2 : ∑ j : Fin 5, |dPsiApprox5 3 x₀ 2 j| = 0 := by
    simp [dPsiApprox5_def, centerIdx_def, dRoundStepG_x_def, dRoundStepG_y_def,
      dRoundStepG_z_def, innerH_def, factorJ_def, hx₀]
  have hrow3 : ∑ j : Fin 5, |dPsiApprox5 3 x₀ 3 j| = 0 := by
    simp [dPsiApprox5_def, centerIdx_def, dRoundStepG_x_def, dRoundStepG_y_def,
      dRoundStepG_z_def, innerH_def, factorJ_def, hx₀]
  have hrow4 : ∑ j : Fin 5, |dPsiApprox5 3 x₀ 4 j| = 0 := by
    simp [dPsiApprox5_def, centerIdx_def, dRoundStepG_x_def, dRoundStepG_y_def,
      dRoundStepG_z_def, innerH_def, factorJ_def, hx₀]
  have hinf : matrixInfNorm (dPsiApprox5 3 x₀) = 4050 / 4096 := by
    apply le_antisymm
    · rw [matrixInfNorm_def]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · change ∑ j : Fin 5, |dPsiApprox5 3 x₀ 0 j| ≤ 4050 / 4096
        rw [hrow0]; norm_num
      · change ∑ j : Fin 5, |dPsiApprox5 3 x₀ 1 j| ≤ 4050 / 4096
        rw [hrow1]
      · change ∑ j : Fin 5, |dPsiApprox5 3 x₀ 2 j| ≤ 4050 / 4096
        rw [hrow2]; norm_num
      · change ∑ j : Fin 5, |dPsiApprox5 3 x₀ 3 j| ≤ 4050 / 4096
        rw [hrow3]; norm_num
      · change ∑ j : Fin 5, |dPsiApprox5 3 x₀ 4 j| ≤ 4050 / 4096
        rw [hrow4]; norm_num
    · rw [← hrow1]
      exact sum_abs_le_matrixInfNorm (dPsiApprox5 3 x₀) 1
  have hrhs :
      matrixInfNorm (dPsiApprox5 3 x₀) +
          5 * 1 * ((3 : ℝ) ^ 2 * (1 - 1) ^ 2 + (3 : ℝ) ^ 2 * (1 - (1 - 0) ^ 3) ^ 2) =
        4050 / 4096 := by
    rw [hinf]; norm_num
  have hlhs : (4410 / 4096 : ℝ) ≤ ‖extendMatrix5 1 ∘L dPsiOp 3 x₀ ∘L extendMatrix5 1‖ := by
    rw [extendMatrix5_one, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    let oneSeq : ℤ →ᵇ ℝ := BoundedContinuousFunction.const ℤ (1 : ℝ)
    have hone_norm : ‖oneSeq‖ ≤ 1 := by
      refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ ?_
      simp [oneSeq]
    have hval : dPsiOp 3 x₀ oneSeq (-2) = 4410 / 4096 := by
      simp [dPsiOp_apply, oneSeq, dRoundStepG_x_def, dRoundStepG_y_def, dRoundStepG_z_def,
        innerH_def, factorJ_def, hx₀]
      norm_num
    calc
      (4410 / 4096 : ℝ) = ‖dPsiOp 3 x₀ oneSeq (-2)‖ := by rw [hval, Real.norm_eq_abs]; norm_num
      _ ≤ ‖dPsiOp 3 x₀ oneSeq‖ := (dPsiOp 3 x₀ oneSeq).norm_coe_le_norm (-2)
      _ ≤ ‖dPsiOp 3 x₀‖ * ‖oneSeq‖ := (dPsiOp 3 x₀).le_opNorm oneSeq
      _ ≤ ‖dPsiOp 3 x₀‖ * 1 :=
          mul_le_mul_of_nonneg_left hone_norm (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖dPsiOp 3 x₀‖ := mul_one _
  refine ⟨by simp [hx₀], by simp [hx₀], hrhs, hlhs, ?_⟩
  linarith

/-- Sharp repaired block-conjugation bound: for any $5 \times 5$ matrices $E, E_{\mathrm{inv}}$
and any monotone $[0, 1]$-valued sequence $x$ with $x(-2) \le b \le 1$ and $a \le x(2)$, the
operator norm of `extendMatrix5 Einv ∘L dPsiOp d x ∘L extendMatrix5 E` is bounded by the maximum
of the five exact central block row bounds (including the two boundary entries `dRoundStepGX` at
`-2` and `dRoundStepGZ` at `2`) and the two outer tail bounds. -/
theorem norm_conj_dPsiOp_le (d : ℕ) (E Einv : Matrix (Fin 5) (Fin 5) ℝ) {x : ℤ →ᵇ ℝ}
    (hx_mono : Monotone x) (hx_Icc : ∀ k, x k ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (hb : b ≤ 1) (ha_le : a ≤ x 2) (hb_le : x (-2) ≤ b) :
    ‖extendMatrix5 Einv ∘L dPsiOp d x ∘L extendMatrix5 E‖ ≤
      max (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 5 ↦
          (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) +
            |Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
            |Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3))
        (max (max 1 (∑ j : Fin 5, |E 0 j|) * ((d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1)))
             (max 1 (∑ j : Fin 5, |E 4 j|) * ((d : ℝ) ^ 2 * (1 - a) ^ (d - 1)))) := by
  set midBound : ℝ :=
    Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 5 ↦
      (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) +
        |Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
        |Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3)
  set topErr : ℝ := (d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1)
  set botErr : ℝ := (d : ℝ) ^ 2 * (1 - a) ^ (d - 1)
  set topBound : ℝ := max 1 (∑ j : Fin 5, |E 0 j|) * topErr
  set botBound : ℝ := max 1 (∑ j : Fin 5, |E 4 j|) * botErr
  set B : ℝ := max midBound (max topBound botBound)
  have hb0 : 0 ≤ b := (hx_Icc (-2)).1.trans hb_le
  have ha1 : a ≤ 1 := ha_le.trans (hx_Icc 2).2
  have htopErr_nn : 0 ≤ topErr := by
    dsimp [topErr]
    exact mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))) _)
  have hbotErr_nn : 0 ≤ botErr := by
    dsimp [botErr]
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hbotBound_nn : 0 ≤ botBound :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hbotErr_nn
  have hB_nn : 0 ≤ B := hbotBound_nn.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun v ↦ ?_
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hB_nn (norm_nonneg v))).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hv_le : ∀ m : ℤ, |v m| ≤ ‖v‖ := fun m ↦ by
    simpa [Real.norm_eq_abs] using v.norm_coe_le_norm m
  have hE_row : ∀ i : Fin 5,
      |extendMatrix5 E v (centerIdx i)| ≤ (∑ j : Fin 5, |E i j|) * ‖v‖ := fun i ↦ by
    rw [extendMatrix5_apply_centerIdx]
    calc
      |∑ j : Fin 5, E i j * v (centerIdx j)|
        ≤ ∑ j : Fin 5, |E i j * v (centerIdx j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 5, |E i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)
      _ = (∑ j : Fin 5, |E i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  by_cases hlt : k < -2
  · rw [extendMatrix5_apply_of_lt _ _ hlt, dPsiOp_apply]
    have hdx_nn := dRoundStepG_x_nonneg d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))
    have hdy_nn := dRoundStepG_y_nonneg d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))
    have hdz_nn := dRoundStepG_z_nonneg d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))
    have hM1 : (1 : ℝ) ≤ max 1 (∑ j : Fin 5, |E 0 j|) := le_max_left _ _
    have hM2 : ∑ j : Fin 5, |E 0 j| ≤ max 1 (∑ j : Fin 5, |E 0 j|) := le_max_right _ _
    have hw1 : |extendMatrix5 E v (k - 1)| ≤ max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖ := by
      rw [extendMatrix5_apply_of_lt _ _ (by lia)]
      calc |v (k - 1)| ≤ 1 * ‖v‖ := by rw [one_mul]; exact hv_le _
        _ ≤ max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hM1 (norm_nonneg v)
    have hw2 : |extendMatrix5 E v k| ≤ max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖ := by
      rw [extendMatrix5_apply_of_lt _ _ hlt]
      calc |v k| ≤ 1 * ‖v‖ := by rw [one_mul]; exact hv_le _
        _ ≤ max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hM1 (norm_nonneg v)
    have hw3 : |extendMatrix5 E v (k + 1)| ≤ max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖ := by
      by_cases hkp : k + 1 < -2
      · rw [extendMatrix5_apply_of_lt _ _ hkp]
        calc |v (k + 1)| ≤ 1 * ‖v‖ := by rw [one_mul]; exact hv_le _
          _ ≤ max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖ :=
              mul_le_mul_of_nonneg_right hM1 (norm_nonneg v)
      · have hkeq : k + 1 = centerIdx 0 := by rw [centerIdx_def]; lia
        rw [hkeq]
        exact (hE_row 0).trans (mul_le_mul_of_nonneg_right hM2 (norm_nonneg v))
    have hrow_le : dPsiOpRowSum d x k ≤ topErr :=
      dPsiOp_rowSum_le_of_lt d hx_mono hx_Icc hb hb_le hlt
    calc
      |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k - 1) +
        dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v k +
        dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k + 1)|
        ≤ |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k - 1)| +
          |dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v k| +
          |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k + 1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ dPsiOpRowSum d x k * (max 1 (∑ j : Fin 5, |E 0 j|) * ‖v‖) := by
          rw [dPsiOp_rowSum_def, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg hdx_nn, abs_of_nonneg hdy_nn, abs_of_nonneg hdz_nn]
          nlinarith
      _ = (max 1 (∑ j : Fin 5, |E 0 j|) * dPsiOpRowSum d x k) * ‖v‖ := by ring
      _ ≤ topBound * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrow_le (le_trans zero_le_one hM1)) (norm_nonneg v)
      _ ≤ B * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg v)
  · by_cases hgt : 2 < k
    · rw [extendMatrix5_apply_of_gt _ _ hgt, dPsiOp_apply]
      have hdx_nn := dRoundStepG_x_nonneg d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))
      have hdy_nn := dRoundStepG_y_nonneg d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))
      have hdz_nn := dRoundStepG_z_nonneg d (hx_Icc (k - 1)) (hx_Icc k) (hx_Icc (k + 1))
      have hM1 : (1 : ℝ) ≤ max 1 (∑ j : Fin 5, |E 4 j|) := le_max_left _ _
      have hM2 : ∑ j : Fin 5, |E 4 j| ≤ max 1 (∑ j : Fin 5, |E 4 j|) := le_max_right _ _
      have hw1 : |extendMatrix5 E v (k - 1)| ≤ max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖ := by
        by_cases hkm : 2 < k - 1
        · rw [extendMatrix5_apply_of_gt _ _ hkm]
          calc |v (k - 1)| ≤ 1 * ‖v‖ := by rw [one_mul]; exact hv_le _
            _ ≤ max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hM1 (norm_nonneg v)
        · have hkeq : k - 1 = centerIdx 4 := by rw [centerIdx_def]; lia
          rw [hkeq]
          exact (hE_row 4).trans (mul_le_mul_of_nonneg_right hM2 (norm_nonneg v))
      have hw2 : |extendMatrix5 E v k| ≤ max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖ := by
        rw [extendMatrix5_apply_of_gt _ _ hgt]
        calc |v k| ≤ 1 * ‖v‖ := by rw [one_mul]; exact hv_le _
          _ ≤ max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖ :=
              mul_le_mul_of_nonneg_right hM1 (norm_nonneg v)
      have hw3 : |extendMatrix5 E v (k + 1)| ≤ max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖ := by
        rw [extendMatrix5_apply_of_gt _ _ (by lia)]
        calc |v (k + 1)| ≤ 1 * ‖v‖ := by rw [one_mul]; exact hv_le _
          _ ≤ max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖ :=
              mul_le_mul_of_nonneg_right hM1 (norm_nonneg v)
      have hrow_le : dPsiOpRowSum d x k ≤ botErr :=
        dPsiOp_rowSum_le_of_gt d hx_mono hx_Icc ha_le hgt
      calc
        |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k - 1) +
          dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v k +
          dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k + 1)|
          ≤ |dRoundStepGX d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k - 1)| +
            |dRoundStepGY d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v k| +
            |dRoundStepGZ d (x (k - 1)) (x k) (x (k + 1)) * extendMatrix5 E v (k + 1)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ dPsiOpRowSum d x k * (max 1 (∑ j : Fin 5, |E 4 j|) * ‖v‖) := by
            rw [dPsiOp_rowSum_def, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg hdx_nn, abs_of_nonneg hdy_nn, abs_of_nonneg hdz_nn]
            nlinarith
        _ = (max 1 (∑ j : Fin 5, |E 4 j|) * dPsiOpRowSum d x k) * ‖v‖ := by ring
        _ ≤ botBound * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrow_le (le_trans zero_le_one hM1)) (norm_nonneg v)
        _ ≤ B * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg v)
    · let i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
      have hi : centerIdx i = k := by simp [centerIdx_def, i]; lia
      rw [← hi, extendMatrix5_apply_centerIdx]
      have hblock :
          ∑ l : Fin 5, Einv i l * dPsiOp d x (extendMatrix5 E v) (centerIdx l) =
            (∑ j : Fin 5, (Einv * dPsiApprox5 d x * E) i j * v (centerIdx j)) +
              Einv i 0 * (dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * v (-3)) +
              Einv i 4 * (dRoundStepGZ d (x 1) (x 2) (x 3) * v 3) := by
        simp_rw [dPsiOp_apply_centerIdx, extendMatrix5_apply_centerIdx,
          extendMatrix5_apply_of_lt _ _ (by lia : (-3 : ℤ) < -2),
          extendMatrix5_apply_of_gt _ _ (by lia : (2 : ℤ) < 3), mul_add, Finset.sum_add_distrib]
        have hleft :
            ∑ l : Fin 5, Einv i l *
                (∑ m : Fin 5, dPsiApprox5 d x l m * ∑ j : Fin 5, E m j * v (centerIdx j)) =
              ∑ j : Fin 5, (Einv * dPsiApprox5 d x * E) i j * v (centerIdx j) := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            enter [2, m]
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring
        have hmid0 :
            ∑ l : Fin 5, Einv i l *
                (if l = 0 then dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * v (-3) else 0) =
              Einv i 0 * (dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * v (-3)) := by
          simp
        have hmid4 :
            ∑ l : Fin 5, Einv i l *
                (if l = 4 then dRoundStepGZ d (x 1) (x 2) (x 3) * v 3 else 0) =
              Einv i 4 * (dRoundStepGZ d (x 1) (x 2) (x 3) * v 3) := by
          simp
        rw [hleft, hmid0, hmid4]
      rw [hblock]
      have hdx0_nn := dRoundStepG_x_nonneg d (hx_Icc (-3)) (hx_Icc (-2)) (hx_Icc (-1))
      have hdz4_nn := dRoundStepG_z_nonneg d (hx_Icc 1) (hx_Icc 2) (hx_Icc 3)
      have hsum_le :
          |∑ j : Fin 5, (Einv * dPsiApprox5 d x * E) i j * v (centerIdx j)| ≤
            (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) * ‖v‖ := by
        calc
          _ ≤ ∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j * v (centerIdx j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j| * ‖v‖ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)
          _ = (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) * ‖v‖ :=
              (Finset.sum_mul _ _ _).symm
      have hb0_le :
          |Einv i 0 * (dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * v (-3))| ≤
            (|Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1))) * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdx0_nn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hv_le (-3)) (mul_nonneg (abs_nonneg _) hdx0_nn)
      have hb4_le :
          |Einv i 4 * (dRoundStepGZ d (x 1) (x 2) (x 3) * v 3)| ≤
            (|Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3)) * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdz4_nn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hv_le 3) (mul_nonneg (abs_nonneg _) hdz4_nn)
      have hrow_le_mid :
          (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) +
            |Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
            |Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3) ≤ midBound :=
        Finset.le_sup' (f := fun r : Fin 5 ↦
          (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) r j|) +
            |Einv r 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
            |Einv r 4| * dRoundStepGZ d (x 1) (x 2) (x 3)) (Finset.mem_univ i)
      calc
        |(∑ j : Fin 5, (Einv * dPsiApprox5 d x * E) i j * v (centerIdx j)) +
            Einv i 0 * (dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * v (-3)) +
            Einv i 4 * (dRoundStepGZ d (x 1) (x 2) (x 3) * v 3)|
          ≤ |∑ j : Fin 5, (Einv * dPsiApprox5 d x * E) i j * v (centerIdx j)| +
              |Einv i 0 * (dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) * v (-3))| +
              |Einv i 4 * (dRoundStepGZ d (x 1) (x 2) (x 3) * v 3)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ((∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) +
              |Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
              |Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3)) * ‖v‖ := by linarith
        _ ≤ midBound * ‖v‖ := mul_le_mul_of_nonneg_right hrow_le_mid (norm_nonneg v)
        _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)

/-- Corollary of `norm_conj_dPsiOp_le` expressed directly in terms of `extendMatrix5Equiv`. -/
theorem norm_conj_extendMatrix5Equiv_dPsiOp_le (d : ℕ) (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
    (h1 : E * Einv = 1) (h2 : Einv * E = 1) {x : ℤ →ᵇ ℝ}
    (hx_mono : Monotone x) (hx_Icc : ∀ k, x k ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (hb : b ≤ 1) (ha_le : a ≤ x 2) (hb_le : x (-2) ≤ b) :
    ‖((extendMatrix5Equiv E Einv h1 h2).symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L
        dPsiOp d x ∘L (extendMatrix5Equiv E Einv h1 h2 : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤
      max (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 5 ↦
          (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) +
            |Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
            |Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3))
        (max (max 1 (∑ j : Fin 5, |E 0 j|) * ((d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1)))
             (max 1 (∑ j : Fin 5, |E 4 j|) * ((d : ℝ) ^ 2 * (1 - a) ^ (d - 1)))) :=
  norm_conj_dPsiOp_le d E Einv hx_mono hx_Icc hb ha_le hb_le

/-- The convex set of monotone `[0, 1]`-valued sequences on `2ℤ` whose five central coordinates
lie in the intervals `I : Fin 5 → RealInterval`. -/
def cdfBoxSet (I : Fin 5 → NumericalAnalysis.RealInterval) : Set (ℤ →ᵇ ℝ) :=
  {x | Monotone x ∧ (∀ k, x k ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin 5, (I i).mem (x (centerIdx i))}

theorem mem_cdfBoxSet_iff (I : Fin 5 → NumericalAnalysis.RealInterval) (x : ℤ →ᵇ ℝ) :
    x ∈ cdfBoxSet I ↔
      Monotone x ∧ (∀ k, x k ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin 5, (I i).mem (x (centerIdx i)) := by
  rfl

/-- `cdfBoxSet I` is convex in `ℤ →ᵇ ℝ`. -/
theorem convex_cdfBoxSet (I : Fin 5 → NumericalAnalysis.RealInterval) :
    Convex ℝ (cdfBoxSet I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hk) ha)
      (mul_le_mul_of_nonneg_left (hy.1 hk) hb)
  · simp only [add_apply, smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hx.2.1 k).1) (mul_nonneg hb (hy.2.1 k).1),
      by nlinarith [(hx.2.1 k).2, (hy.2.1 k).2]⟩
  · simp only [add_apply, smul_apply, smul_eq_mul]
    have hx_i := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hx.2.2 i)
    have hy_i := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hy.2.2 i)
    rw [NumericalAnalysis.RealInterval.mem_def]
    constructor
    · calc
        (I i).lo = a * (I i).lo + b * (I i).lo := by linear_combination -(I i).lo * hab
        _ ≤ a * x (centerIdx i) + b * y (centerIdx i) :=
            add_le_add (mul_le_mul_of_nonneg_left hx_i.1 ha)
              (mul_le_mul_of_nonneg_left hy_i.1 hb)
    · calc
        a * x (centerIdx i) + b * y (centerIdx i)
          ≤ a * (I i).hi + b * (I i).hi :=
            add_le_add (mul_le_mul_of_nonneg_left hx_i.2 ha)
              (mul_le_mul_of_nonneg_left hy_i.2 hb)
        _ = (I i).hi := by linear_combination (I i).hi * hab

/-- Specialization of `norm_conj_extendMatrix5Equiv_dPsiOp_le` to sequences `x ∈ cdfBoxSet I`,
using `a = (I 4).lo` and `b = (I 0).hi`. -/
theorem norm_conj_extendMatrix5Equiv_dPsiOp_le_of_mem_cdfBoxSet (d : ℕ)
    (E Einv : Matrix (Fin 5) (Fin 5) ℝ) (h1 : E * Einv = 1) (h2 : Einv * E = 1)
    {I : Fin 5 → NumericalAnalysis.RealInterval} {x : ℤ →ᵇ ℝ}
    (hx : x ∈ cdfBoxSet I) (h0 : (I 0).hi ≤ 1) :
    ‖((extendMatrix5Equiv E Einv h1 h2).symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L
        dPsiOp d x ∘L (extendMatrix5Equiv E Einv h1 h2 : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤
      max (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 5 ↦
          (∑ j : Fin 5, |(Einv * dPsiApprox5 d x * E) i j|) +
            |Einv i 0| * dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) +
            |Einv i 4| * dRoundStepGZ d (x 1) (x 2) (x 3))
        (max (max 1 (∑ j : Fin 5, |E 0 j|) * ((d : ℝ) ^ 2 * (1 - (1 - (I 0).hi) ^ d) ^ (d - 1)))
             (max 1 (∑ j : Fin 5, |E 4 j|) * ((d : ℝ) ^ 2 * (1 - (I 4).lo) ^ (d - 1)))) := by
  have hx' := (mem_cdfBoxSet_iff I x).mp hx
  have ha_le : (I 4).lo ≤ x 2 := by
    have h4 := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hx'.2.2 4)
    simpa [centerIdx_def] using h4.1
  have hb_le : x (-2) ≤ (I 0).hi := by
    have h0' := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hx'.2.2 0)
    simpa [centerIdx_def] using h0'.2
  exact norm_conj_extendMatrix5Equiv_dPsiOp_le d E Einv h1 h2 hx'.1 hx'.2.1 h0 ha_le hb_le

/-! ### 2. MVT Contraction to Weak Convergence -/

/-- The law `probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)` equals the pushforward
probability measure of `gameValue n : CookieSpace d → ℝ`. -/
theorem probMeasureRealOfIntCdf_gameCdf_eq (d n : ℕ) :
    let hprob : IsProbabilityMeasure
        (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d)) :=
      (Measure.isProbabilityMeasure_map_iff
        ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
          (measurable_gameValue n)).aemeasurable).mpr inferInstance
    probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n) =
      @Measure.toProbabilityMeasure ℝ _ _ hprob := by
  intro hprob
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_probMeasureRealOfIntCdf, @Measure.coe_toProbabilityMeasure ℝ _ _ hprob]
  have hlaw : gameCdf d n = intCdfOfLaw ((cookieMeasure d).map (gameValue n)) := by
    rw [gameCdf_def,
      intCdf_eq_intCdfOfLaw_map (cookieMeasure d) (measurable_gameValue n).aemeasurable]
  let _ : IsProbabilityMeasure ((cookieMeasure d).map (gameValue (d := d) n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_gameValue n).aemeasurable).mpr inferInstance
  rw [hlaw, measureIntOfCdf_intCdfOfLaw,
    Measure.map_map Measurable.of_discrete (measurable_gameValue n)]
  rfl

private lemma gameCdf_apply_eq_evenSeq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (i : ℤ) :
    gameCdf d n i = evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) (i / 2) := by
  rw [evenSeqOfCdf_apply]
  have hmod := Int.emod_two_eq_zero_or_one i
  have hdiv := Int.mul_ediv_add_emod i 2
  rcases hmod with h0 | h1
  · have hi : i = 2 * (i / 2) := by lia
    conv_lhs => rw [hi]
  · have hi : i = 2 * (i / 2) + 1 := by lia
    conv_lhs => rw [hi]
    rw [(isEvenIntCdf_gameCdf hd n).apply_two_mul_add_one]

/-- Uniform CDF convergence and weak convergence of game value laws from MVT contraction: if
`evenSeqOfCdf (gameCdf d n)` enters a convex set `U` for all `n ≥ N` on which a conjugated Fréchet
derivative `E ∘ DΨ|_x ∘ E⁻¹` has operator norm `≤ c < 1`, then `gameCdf d n` converges uniformly
to an even integer CDF `F_lim`, and `probMeasureRealOfIntCdf (gameCdf d n) _` converges weakly in
`ProbabilityMeasure ℝ` to `probMeasureRealOfIntCdf F_lim hF_lim.isIntCdf`. -/
theorem tendsto_gameCdf_and_law_of_contraction {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (E : (ℤ →ᵇ ℝ) ≃L[ℝ] (ℤ →ᵇ ℝ)) {U : Set (ℤ →ᵇ ℝ)}
    (hU : Convex ℝ U) {N : ℕ}
    (hU_mem : ∀ n, N ≤ n → evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ U)
    (hderiv : ∀ x ∈ U,
      ‖(E : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L dPsiOp d x ∘L
          (E.symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c) :
    ∃ (F_lim : ℤ → ℝ) (hF_lim : IsEvenIntCdf F_lim),
      Tendsto (fun n ↦ evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 (evenSeqOfCdf F_lim hF_lim.isIntCdf)) ∧
      Tendsto (fun n ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 (probMeasureRealOfIntCdf F_lim hF_lim.isIntCdf)) := by
  let F : ℕ → ℤ →ᵇ ℝ := fun n ↦ evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n)
  let G : ℕ → ℤ →ᵇ ℝ := fun n ↦ E (F n)
  let Φ : (ℤ →ᵇ ℝ) → (ℤ →ᵇ ℝ) := fun y ↦ E (psiEven d (E.symm y))
  have hF_succ : ∀ n : ℕ, F (n + 1) = psiEven d (F n) := fun n ↦
    (psiEven_evenSeqOfCdf_gameCdf hd n).symm
  have hG_succ : ∀ n : ℕ, G (n + 1) = Φ (G n) := fun n ↦ by
    simp only [G, Φ, hF_succ, ContinuousLinearEquiv.symm_apply_apply]
  have hEU_conv : Convex ℝ (E '' U) := hU.linear_image E.toLinearMap
  have hΦ_fderiv : ∀ y ∈ E '' U,
      HasFDerivWithinAt Φ
        ((E : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L dPsiOp d (E.symm y) ∘L
          (E.symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)))
        (E '' U) y := fun y _ ↦ by
    have h1 : HasFDerivAt (fun z ↦ E.symm z) (E.symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) y :=
      E.symm.hasFDerivAt
    have h2 : HasFDerivAt (psiEven d) (dPsiOp d (E.symm y)) (E.symm y) :=
      hasFDerivAt_psiEven hd (E.symm y)
    have h3 : HasFDerivAt (fun z ↦ E z) (E : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) (psiEven d (E.symm y)) :=
      E.hasFDerivAt
    exact (h3.comp y (h2.comp y h1)).hasFDerivWithinAt
  have hΦ_bound : ∀ y ∈ E '' U,
      ‖(E : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L dPsiOp d (E.symm y) ∘L
        (E.symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c := by
    rintro y ⟨x, hx, rfl⟩
    simpa [ContinuousLinearEquiv.symm_apply_apply] using hderiv x hx
  have hstep : ∀ k : ℕ, ‖G (N + k + 2) - G (N + k + 1)‖ ≤ c * ‖G (N + k + 1) - G (N + k)‖ :=
    fun k ↦ by
      have h0 : G (N + k) ∈ E '' U := ⟨F (N + k), hU_mem (N + k) (by lia), rfl⟩
      have h1 : G (N + k + 1) ∈ E '' U := ⟨F (N + k + 1), hU_mem (N + k + 1) (by lia), rfl⟩
      have hmv := hEU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hΦ_fderiv hΦ_bound h0 h1
      rwa [← hG_succ (N + k + 1), ← hG_succ (N + k)] at hmv
  have hgeom : ∀ k : ℕ, dist (G (N + k)) (G (N + (k + 1))) ≤ ‖G (N + 1) - G N‖ * c ^ k := by
    intro k
    rw [dist_comm, dist_eq_norm, show N + (k + 1) = N + k + 1 by lia]
    induction k with
    | zero => simp
    | succ m ih =>
      calc
        ‖G (N + (m + 1) + 1) - G (N + (m + 1))‖
          = ‖G (N + m + 2) - G (N + m + 1)‖ := rfl
        _ ≤ c * ‖G (N + m + 1) - G (N + m)‖ := hstep m
        _ ≤ c * (‖G (N + 1) - G N‖ * c ^ m) := mul_le_mul_of_nonneg_left ih hc.1.le
        _ = ‖G (N + 1) - G N‖ * c ^ (m + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq (fun k ↦ G (N + k)) :=
    cauchySeq_of_le_geometric c ‖G (N + 1) - G N‖ hc.2 hgeom
  obtain ⟨g_lim, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hG_lim : Tendsto G atTop (𝓝 g_lim) := (tendsto_add_atTop_iff_nat N).mp <| by
    simpa [add_comm] using hg_lim
  set x_lim : ℤ →ᵇ ℝ := E.symm g_lim
  have hF_tendsto : Tendsto F atTop (𝓝 x_lim) := by
    have h := (E.symm.continuous.tendsto g_lim).comp hG_lim
    simpa [Function.comp_def, G, ContinuousLinearEquiv.symm_apply_apply] using h
  let F_lim : ℤ → ℝ := fun i ↦ x_lim (i / 2)
  have hpt : ∀ i : ℤ, Tendsto (fun n ↦ gameCdf d n i) atTop (𝓝 (F_lim i)) := fun i ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hF_tendsto ε hε] with n hn
    rw [gameCdf_apply_eq_evenSeq hd, dist_eq_norm, ← sub_apply]
    exact ((F n - x_lim).norm_coe_le_norm (i / 2)).trans_lt (by simpa [dist_eq_norm] using hn)
  have hF_lim_mono : Monotone F_lim := fun i j hij ↦
    le_of_tendsto_of_tendsto (hpt i) (hpt j)
      (Eventually.of_forall fun n ↦ (isIntCdf_gameCdf d n).monotone hij)
  have hF_lim_bot : Tendsto F_lim atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hF_tendsto (ε / 2) (half_pos hε)).exists
    have hbot_n :=
      Metric.tendsto_nhds.mp (isIntCdf_gameCdf d n).tendsto_atBot (ε / 2) (half_pos hε)
    filter_upwards [hbot_n] with i hi
    rw [Real.dist_eq, sub_zero] at hi ⊢
    have hdiff : |F_lim i - gameCdf d n i| < ε / 2 := by
      rw [gameCdf_apply_eq_evenSeq hd]
      have h1 : |x_lim (i / 2) - F n (i / 2)| ≤ ‖F n - x_lim‖ := by
        rw [abs_sub_comm]
        simpa [Real.norm_eq_abs] using (F n - x_lim).norm_coe_le_norm (i / 2)
      rw [dist_eq_norm] at hn
      exact h1.trans_lt hn
    calc
      |F_lim i| = |(F_lim i - gameCdf d n i) + gameCdf d n i| := by ring_nf
      _ ≤ |F_lim i - gameCdf d n i| + |gameCdf d n i| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hi
      _ = ε := add_halves ε
  have hF_lim_top : Tendsto F_lim atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hF_tendsto (ε / 2) (half_pos hε)).exists
    have htop_n :=
      Metric.tendsto_nhds.mp (isIntCdf_gameCdf d n).tendsto_atTop (ε / 2) (half_pos hε)
    filter_upwards [htop_n] with i hi
    rw [Real.dist_eq] at hi ⊢
    have hdiff : |F_lim i - gameCdf d n i| < ε / 2 := by
      rw [gameCdf_apply_eq_evenSeq hd]
      have h1 : |x_lim (i / 2) - F n (i / 2)| ≤ ‖F n - x_lim‖ := by
        rw [abs_sub_comm]
        simpa [Real.norm_eq_abs] using (F n - x_lim).norm_coe_le_norm (i / 2)
      rw [dist_eq_norm] at hn
      exact h1.trans_lt hn
    calc
      |F_lim i - 1| = |(F_lim i - gameCdf d n i) + (gameCdf d n i - 1)| := by ring_nf
      _ ≤ |F_lim i - gameCdf d n i| + |gameCdf d n i - 1| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hi
      _ = ε := add_halves ε
  have hF_lim : IsEvenIntCdf F_lim := (isEvenIntCdf_def _).mpr
    ⟨(isIntCdf_def _).mpr ⟨hF_lim_mono, hF_lim_bot, hF_lim_top⟩,
      fun k ↦ by dsimp [F_lim]; congr 1; lia⟩
  have hx_lim_eq : evenSeqOfCdf F_lim hF_lim.isIntCdf = x_lim := by
    ext k
    simp only [evenSeqOfCdf_apply, F_lim]
    congr 1
    lia
  refine ⟨F_lim, hF_lim, hx_lim_eq.symm ▸ hF_tendsto, ?_⟩
  exact (tendsto_probMeasureRealOfIntCdf_iff (isIntCdf_gameCdf d) hF_lim.isIntCdf).mpr hpt

/-- Weak convergence of game value laws from MVT contraction: under the contraction hypotheses on a
convex set `U`, the real probability laws of `gameValue n` converge weakly in
`ProbabilityMeasure ℝ`. -/
theorem tendsto_gameLaw_of_contraction {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (E : (ℤ →ᵇ ℝ) ≃L[ℝ] (ℤ →ᵇ ℝ)) {U : Set (ℤ →ᵇ ℝ)}
    (hU : Convex ℝ U) {N : ℕ}
    (hU_mem : ∀ n, N ≤ n → evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ U)
    (hderiv : ∀ x ∈ U,
      ‖(E : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L dPsiOp d x ∘L
          (E.symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦
        @Measure.toProbabilityMeasure ℝ _
          (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
          ((Measure.isProbabilityMeasure_map_iff
            ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
              (measurable_gameValue n)).aemeasurable).mpr inferInstance))
        atTop (𝓝 μ) := by
  obtain ⟨F_lim, hF_lim, _, hweak⟩ :=
    tendsto_gameCdf_and_law_of_contraction hd hc E hU hU_mem hderiv
  refine ⟨probMeasureRealOfIntCdf F_lim hF_lim.isIntCdf, ?_⟩
  have heq : (fun n ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) =
      fun n ↦ @Measure.toProbabilityMeasure ℝ _
        (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
        ((Measure.isProbabilityMeasure_map_iff
          ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
            (measurable_gameValue n)).aemeasurable).mpr inferInstance) :=
    funext fun n ↦ probMeasureRealOfIntCdf_gameCdf_eq d n
  rwa [← heq]

end Papers.arxiv_2605_11539
