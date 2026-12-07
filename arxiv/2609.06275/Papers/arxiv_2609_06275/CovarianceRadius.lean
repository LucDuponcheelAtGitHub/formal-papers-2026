module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_06275.RankOneCovariance

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The Covariance Balance Set and Covariance Radius

For a family `S` of `n × n` complex matrices, this module defines `covBalanceSet S` and
`covRadius S = √(sSup (covBalanceSet S))` using at most `n ^ 2 + 1` matrix-direction pairs,
proves elementary monotonicity, scalar homogeneity, similarity invariance, the trace upper bound
`t ≤ sup_{X ∈ S} ‖X‖ ^ 2`, and compactness attainment `isGreatest_covBalanceSet`.

## Main declarations

- `Papers.arxiv_2609_06275.covBalanceSet`, `covBalanceSet_def`, `mem_covBalanceSet_iff`,
  `covRadius`, `covRadius_def`, `covRadius_nonneg`, `covBalanceSet_empty`, `covRadius_empty`,
  `covBalanceSet_eq_empty_of_isEmpty`, `covRadius_eq_zero_of_isEmpty`, `zero_mem_covBalanceSet`,
  `covBalanceSet_mono`, `covRadius_mono`, `covRadius_singleton_zero`, `covRadius_image_smul`,
  `covRadius_smul`, `covRadius_real_smul`.
- `Papers.arxiv_2609_06275.le_sSup_norm_sq_of_mem_covBalanceSet`,
  `bddAbove_covBalanceSet_of_isBounded`, `covRadius_le_sSup_norm_of_isBounded`,
  `covBalanceSet_image_conj_units`, `covRadius_image_conj_units`.
- `Papers.arxiv_2609_06275.bddAbove_covBalanceSet_of_isCompact`,
  `covRadius_mono_of_isCompact`, `covRadius_sq_eq_sSup`, `covRadius_sq_mem_covBalanceSet`,
  `isGreatest_covBalanceSet`.

## Source correspondence

`arXiv:2609.06275v2`, Section 2 (lines 108–133 of `Riccati_final.tex`):
- `\label{def:cov}`, `\label{eq:covdef}` (lines 110–132): `covBalanceSet`, `covRadius`,
  `le_sSup_norm_sq_of_mem_covBalanceSet`, `covRadius_sq_eq_sSup`, `covRadius_sq_mem_covBalanceSet`,
  `isGreatest_covBalanceSet`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

private lemma toLp_ne_zero {n : Type*} {z : n → ℂ} (hz : z ≠ 0) :
    (WithLp.toLp 2 z : EuclideanSpace ℂ n) ≠ 0 :=
  fun h ↦ hz (congrArg WithLp.ofLp h)

section CovarianceRadiusDef

variable {n : Type*} [Fintype n]

/-- The set of nonnegative covariance amplification factors `t ≥ 0` witnessed by `1 ≤ m ≤ n ^ 2 + 1`
matrices `X_j ∈ S` and directions `z_j : n → ℂ`, not all zero, satisfying
`∑ j, X_j z_j z_jᴴ X_jᴴ - t • ∑ j, z_j z_jᴴ ≽ 0`. -/
def covBalanceSet (S : Set (Matrix n n ℂ)) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card n ^ 2 + 1 ∧
    ∃ (X : Fin m → Matrix n n ℂ) (z : Fin m → n → ℂ),
      (∀ j, X j ∈ S) ∧ (∃ j, z j ≠ 0) ∧
      (∑ j, X j * rankOneCov (z j) * (X j)ᴴ - (t : ℂ) • ∑ j, rankOneCov (z j)).PosSemidef}

/-- Definitional unfolding of `covBalanceSet`. -/
theorem covBalanceSet_def (S : Set (Matrix n n ℂ)) :
    covBalanceSet S =
      {t : ℝ | 0 ≤ t ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card n ^ 2 + 1 ∧
        ∃ (X : Fin m → Matrix n n ℂ) (z : Fin m → n → ℂ),
          (∀ j, X j ∈ S) ∧ (∃ j, z j ≠ 0) ∧
          (∑ j, X j * rankOneCov (z j) * (X j)ᴴ - (t : ℂ) • ∑ j, rankOneCov (z j)).PosSemidef} := by
  rfl

@[simp, grind =]
theorem mem_covBalanceSet_iff {S : Set (Matrix n n ℂ)} {t : ℝ} :
    t ∈ covBalanceSet S ↔
      0 ≤ t ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card n ^ 2 + 1 ∧
        ∃ (X : Fin m → Matrix n n ℂ) (z : Fin m → n → ℂ),
          (∀ j, X j ∈ S) ∧ (∃ j, z j ≠ 0) ∧
          (∑ j, X j * rankOneCov (z j) * (X j)ᴴ - (t : ℂ) • ∑ j, rankOneCov (z j)).PosSemidef :=
  Iff.rfl

/-- The covariance radius `ρ_cov(S) = √(sSup (covBalanceSet S))` of a matrix family `S`. -/
noncomputable def covRadius (S : Set (Matrix n n ℂ)) : ℝ :=
  Real.sqrt (sSup (covBalanceSet S))

/-- Definitional unfolding of `covRadius`. -/
theorem covRadius_def (S : Set (Matrix n n ℂ)) :
    covRadius S = Real.sqrt (sSup (covBalanceSet S)) := by
  rfl

/-- The covariance radius is always nonnegative. -/
theorem covRadius_nonneg (S : Set (Matrix n n ℂ)) : 0 ≤ covRadius S :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem covBalanceSet_empty : covBalanceSet (∅ : Set (Matrix n n ℂ)) = ∅ := by
  ext t
  simp only [mem_covBalanceSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ m hm _ X _ hX
  exact (hX ⟨0, by omega⟩).elim

@[simp, grind =]
theorem covRadius_empty : covRadius (∅ : Set (Matrix n n ℂ)) = 0 := by
  simp [covRadius_def]

@[simp, grind =]
theorem covBalanceSet_eq_empty_of_isEmpty [IsEmpty n] (S : Set (Matrix n n ℂ)) :
    covBalanceSet S = ∅ := by
  ext t
  simp only [mem_covBalanceSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ _ _ _ _ z _ ⟨j, hj⟩
  exact (hj (Subsingleton.elim (z j) 0)).elim

@[simp, grind =]
theorem covRadius_eq_zero_of_isEmpty [IsEmpty n] (S : Set (Matrix n n ℂ)) : covRadius S = 0 := by
  simp [covRadius_def]

/-- On a nonempty index type, `0 ∈ covBalanceSet S` whenever `S` is nonempty. -/
theorem zero_mem_covBalanceSet [Nonempty n] {S : Set (Matrix n n ℂ)} (hS : S.Nonempty) :
    (0 : ℝ) ∈ covBalanceSet S := by
  classical
  obtain ⟨X₀, hX₀⟩ := hS
  obtain ⟨i₀⟩ := ‹Nonempty n›
  rw [mem_covBalanceSet_iff]
  refine ⟨le_rfl, 1, le_rfl, Nat.le_add_left 1 _, fun _ ↦ X₀, fun _ ↦ Pi.single i₀ (1 : ℂ),
    fun _ ↦ hX₀, ⟨(0 : Fin 1), fun h ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h i₀)⟩, ?_⟩
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, mul_rankOneCov_conjTranspose]
  exact posSemidef_rankOneCov _

/-- Inclusion of matrix families induces inclusion of covariance balance sets. -/
theorem covBalanceSet_mono {S T : Set (Matrix n n ℂ)} (hST : S ⊆ T) :
    covBalanceSet S ⊆ covBalanceSet T := by
  intro t ht
  obtain ⟨ht0, m, hm1, hm2, X, z, hX, hz, hpsd⟩ := mem_covBalanceSet_iff.mp ht
  exact mem_covBalanceSet_iff.mpr ⟨ht0, m, hm1, hm2, X, z, fun j ↦ hST (hX j), hz, hpsd⟩

/-- Monotonicity of `covRadius` when the larger balance set is bounded above. -/
theorem covRadius_mono {S T : Set (Matrix n n ℂ)} (hST : S ⊆ T)
    (hT : BddAbove (covBalanceSet T)) : covRadius S ≤ covRadius T := by
  rcases (covBalanceSet S).eq_empty_or_nonempty with hE | hNE
  · rw [covRadius_def, hE, Real.sSup_empty, Real.sqrt_zero]; exact covRadius_nonneg T
  · exact Real.sqrt_le_sqrt (csSup_le_csSup hT hNE (covBalanceSet_mono hST))

private lemma re_trace_nonneg_of_posSemidef {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    0 ≤ (P.trace).re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hP.diag_nonneg (i := i))).1

private lemma sum_norm_toLp_sq_pos {m : ℕ} {z : Fin m → n → ℂ} (hz : ∃ j, z j ≠ 0) :
    0 < ∑ j : Fin m, ‖WithLp.toLp 2 (z j)‖ ^ 2 := by
  obtain ⟨j₀, hj₀⟩ := hz
  have hj₀_pos : 0 < ‖WithLp.toLp 2 (z j₀)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (toLp_ne_zero hj₀))
  exact hj₀_pos.trans_le (Finset.single_le_sum
    (f := fun j : Fin m ↦ ‖WithLp.toLp 2 (z j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))

private lemma covBalanceSet_subset_zero_of_subset_zero {S : Set (Matrix n n ℂ)} (hS : S ⊆ {0}) :
    covBalanceSet S ⊆ {0} := by
  intro t ht
  obtain ⟨ht0, m, _, _, X, z, hX, hz, hpsd⟩ := mem_covBalanceSet_iff.mp ht
  have htr := re_trace_nonneg_of_posSemidef hpsd
  have hX0 : ∀ j, X j = 0 := fun j ↦ Set.mem_singleton_iff.mp (hS (hX j))
  simp only [hX0, Matrix.zero_mul, Finset.sum_const_zero, zero_sub, Matrix.trace_neg,
    Matrix.trace_smul, Matrix.trace_sum, Complex.neg_re, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum, re_trace_rankOneCov] at htr
  exact Set.mem_singleton_iff.mpr
    (le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (sum_norm_toLp_sq_pos hz)) ht0)

@[simp, grind =]
theorem covRadius_singleton_zero : covRadius ({0} : Set (Matrix n n ℂ)) = 0 := by
  have hsub : covBalanceSet ({0} : Set (Matrix n n ℂ)) ⊆ {0} :=
    covBalanceSet_subset_zero_of_subset_zero Set.Subset.rfl
  rcases Set.subset_singleton_iff_eq.mp hsub with hE | hZ <;> simp [covRadius_def, *]

/-- Scaling a matrix family by `c : ℂ` scales its covariance radius by `‖c‖`. -/
theorem covRadius_image_smul (c : ℂ) (S : Set (Matrix n n ℂ)) :
    covRadius ((fun X : Matrix n n ℂ ↦ c • X) '' S) = ‖c‖ * covRadius S := by
  by_cases hc : c = 0
  · subst hc
    rw [norm_zero, zero_mul]
    have hsub : covBalanceSet ((fun X : Matrix n n ℂ ↦ (0 : ℂ) • X) '' S) ⊆ {0} :=
      covBalanceSet_subset_zero_of_subset_zero (by rintro _ ⟨_, _, rfl⟩; simp)
    rcases Set.subset_singleton_iff_eq.mp hsub with hE | hZ
    · rw [covRadius_def, hE, Real.sSup_empty, Real.sqrt_zero]
    · rw [covRadius_def, hZ, csSup_singleton, Real.sqrt_zero]
  · have hpos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    have hsmul_cov : ∀ (A : Matrix n n ℂ) (v : n → ℂ),
        (c • A) * rankOneCov v * (c • A)ᴴ = (‖c‖ ^ 2 : ℝ) • (A * rankOneCov v * Aᴴ) := fun A v ↦ by
      rw [mul_rankOneCov_conjTranspose, Matrix.smul_mulVec, rankOneCov_smul,
        mul_rankOneCov_conjTranspose]
    have hset : covBalanceSet ((fun X : Matrix n n ℂ ↦ c • X) '' S) =
        (‖c‖ ^ 2) • covBalanceSet S := by
      ext t; constructor
      · intro ht
        obtain ⟨ht0, m, hm1, hm2, Y, z, hY, hz, hpsd⟩ := mem_covBalanceSet_iff.mp ht
        choose X hXS hXY using hY
        refine ⟨t / ‖c‖ ^ 2, mem_covBalanceSet_iff.mpr
          ⟨div_nonneg ht0 hpos.le, m, hm1, hm2, X, z, hXS, hz, ?_⟩, mul_div_cancel₀ t hpos.ne'⟩
        convert hpsd.smul (inv_nonneg.mpr hpos.le) using 1
        simp_rw [← hXY, hsmul_cov, ← Finset.smul_sum]
        rw [Complex.coe_smul, Complex.coe_smul, smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne',
          one_smul, smul_smul, div_eq_inv_mul]
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨hs0, m, hm1, hm2, X, z, hX, hz, hpsd⟩ := mem_covBalanceSet_iff.mp hs
        refine mem_covBalanceSet_iff.mpr ⟨mul_nonneg hpos.le hs0, m, hm1, hm2, fun j ↦ c • X j, z,
          fun j ↦ ⟨X j, hX j, rfl⟩, hz, ?_⟩
        convert hpsd.smul hpos.le using 1
        simp_rw [hsmul_cov, ← Finset.smul_sum]
        rw [Complex.coe_smul, Complex.coe_smul, smul_sub, smul_smul, smul_eq_mul]
    rw [covRadius_def, covRadius_def, hset, Real.sSup_smul_of_nonneg hpos.le, smul_eq_mul,
      Real.sqrt_mul hpos.le, Real.sqrt_sq (norm_nonneg c)]

/-- Pointwise complex scalar homogeneity: `covRadius (c • S) = ‖c‖ * covRadius S`. -/
@[simp, grind =]
theorem covRadius_smul (c : ℂ) (S : Set (Matrix n n ℂ)) :
    covRadius (c • S) = ‖c‖ * covRadius S :=
  covRadius_image_smul c S

/-- Pointwise real scalar homogeneity: `covRadius (r • S) = |r| * covRadius S`. -/
@[simp, grind =]
theorem covRadius_real_smul (r : ℝ) (S : Set (Matrix n n ℂ)) :
    covRadius (r • S) = |r| * covRadius S := by
  have heq : (r • S : Set (Matrix n n ℂ)) = (r : ℂ) • S := by
    ext X
    simp only [Set.mem_smul_set]
    exact exists_congr fun Y ↦ and_congr_right fun _ ↦ by rw [Complex.coe_smul]
  rw [heq, covRadius_smul, Complex.norm_real, Real.norm_eq_abs]

end CovarianceRadiusDef

section Bounded

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma le_of_mem_covBalanceSet_of_forall_norm_sq_le {S : Set (Matrix n n ℂ)} {t B : ℝ}
    (ht : t ∈ covBalanceSet S) (hB : ∀ X ∈ S, ‖X‖ ^ 2 ≤ B) : t ≤ B := by
  obtain ⟨_, m, _, _, X, z, hX, hz, hpsd⟩ := mem_covBalanceSet_iff.mp ht
  have htr := re_trace_nonneg_of_posSemidef hpsd
  simp only [Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, mul_rankOneCov_conjTranspose,
    Complex.sub_re, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, re_trace_rankOneCov] at htr
  have hsum_le : ∑ j : Fin m, ‖WithLp.toLp 2 (X j *ᵥ z j)‖ ^ 2 ≤
      B * ∑ j : Fin m, ‖WithLp.toLp 2 (z j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (X j) (WithLp.toLp 2 (z j))‖ ≤
        ‖X j‖ * ‖WithLp.toLp 2 (z j)‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (X j)).le_opNorm _
    calc ‖WithLp.toLp 2 (X j *ᵥ z j)‖ ^ 2
        ≤ (‖X j‖ * ‖WithLp.toLp 2 (z j)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖X j‖ ^ 2 * ‖WithLp.toLp 2 (z j)‖ ^ 2 := mul_pow _ _ 2
      _ ≤ B * ‖WithLp.toLp 2 (z j)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hB (X j) (hX j)) (sq_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) (sum_norm_toLp_sq_pos hz)

/-- **Trace upper bound**: for bounded `S`, every `t ∈ covBalanceSet S` satisfies
`t ≤ sup_{X ∈ S} ‖X‖ ^ 2`. -/
theorem le_sSup_norm_sq_of_mem_covBalanceSet {S : Set (Matrix n n ℂ)}
    (hB : Bornology.IsBounded S) {t : ℝ} (ht : t ∈ covBalanceSet S) :
    t ≤ sSup ((fun X : Matrix n n ℂ ↦ ‖X‖ ^ 2) '' S) := by
  obtain ⟨C, hC⟩ := hB.exists_pos_norm_le
  have hbdd : BddAbove ((fun X : Matrix n n ℂ ↦ ‖X‖ ^ 2) '' S) :=
    ⟨C ^ 2, fun _ ⟨X, hX, hr⟩ ↦ hr ▸ pow_le_pow_left₀ (norm_nonneg X) (hC.2 X hX) 2⟩
  exact le_of_mem_covBalanceSet_of_forall_norm_sq_le ht fun X hX ↦ le_csSup hbdd ⟨X, hX, rfl⟩

/-- `covBalanceSet S` is bounded above whenever `S` is metrically bounded. -/
theorem bddAbove_covBalanceSet_of_isBounded {S : Set (Matrix n n ℂ)}
    (hB : Bornology.IsBounded S) : BddAbove (covBalanceSet S) :=
  ⟨sSup ((fun X : Matrix n n ℂ ↦ ‖X‖ ^ 2) '' S),
    fun _ ht ↦ le_sSup_norm_sq_of_mem_covBalanceSet hB ht⟩

/-- Unscaled operator-norm upper bound `covRadius S ≤ sup_{X ∈ S} ‖X‖` for nonempty bounded `S`. -/
theorem covRadius_le_sSup_norm_of_isBounded {S : Set (Matrix n n ℂ)}
    (hB : Bornology.IsBounded S) (hS : S.Nonempty) :
    covRadius S ≤ sSup ((fun X : Matrix n n ℂ ↦ ‖X‖) '' S) := by
  obtain ⟨C, _, hC⟩ := hB.exists_pos_norm_le
  have hbdd : BddAbove ((fun X : Matrix n n ℂ ↦ ‖X‖) '' S) := ⟨C, fun _ ⟨X, hX, hr⟩ ↦ hr ▸ hC X hX⟩
  obtain ⟨X₀, hX₀⟩ := hS
  have hM0 : 0 ≤ sSup ((fun X : Matrix n n ℂ ↦ ‖X‖) '' S) :=
    (norm_nonneg X₀).trans (le_csSup hbdd ⟨X₀, hX₀, rfl⟩)
  rcases (covBalanceSet S).eq_empty_or_nonempty with hE | hNE
  · rw [covRadius_def, hE, Real.sSup_empty, Real.sqrt_zero]; exact hM0
  · rw [covRadius_def, Real.sqrt_le_iff]
    exact ⟨hM0, csSup_le hNE fun _ ht ↦ le_of_mem_covBalanceSet_of_forall_norm_sq_le ht fun X hX ↦
      pow_le_pow_left₀ (norm_nonneg X) (le_csSup hbdd ⟨X, hX, rfl⟩) 2⟩

/-- Similarity invariance of `covBalanceSet` under conjugation by a matrix unit `P`. -/
theorem covBalanceSet_image_conj_units (P : (Matrix n n ℂ)ˣ) (S : Set (Matrix n n ℂ)) :
    covBalanceSet ((fun X : Matrix n n ℂ ↦ (P : Matrix n n ℂ) * X * (↑P⁻¹ : Matrix n n ℂ)) '' S) =
      covBalanceSet S := by
  suffices hsub : ∀ (Q : (Matrix n n ℂ)ˣ) (T : Set (Matrix n n ℂ)), covBalanceSet T ⊆
      covBalanceSet
        ((fun X : Matrix n n ℂ ↦ (Q : Matrix n n ℂ) * X * (↑Q⁻¹ : Matrix n n ℂ)) '' T) by
    refine Set.Subset.antisymm ((hsub P⁻¹ _).trans ?_) (hsub P S)
    rw [← Set.image_comp]; convert Set.Subset.rfl with X; simp [Matrix.mul_assoc]
  intro Q T t ht
  obtain ⟨ht0, m, hm1, hm2, X, z, hX, ⟨j₀, hj₀⟩, hpsd⟩ := mem_covBalanceSet_iff.mp ht
  refine mem_covBalanceSet_iff.mpr
    ⟨ht0, m, hm1, hm2, fun j ↦ (Q : Matrix n n ℂ) * X j * (↑Q⁻¹ : Matrix n n ℂ),
    fun j ↦ (Q : Matrix n n ℂ) *ᵥ z j, fun j ↦ ⟨X j, hX j, rfl⟩, ⟨j₀, fun h0 ↦ hj₀ ?_⟩, ?_⟩
  · have hQz : (Q : Matrix n n ℂ) *ᵥ z j₀ = 0 := h0
    calc z j₀ = ((↑Q⁻¹ : Matrix n n ℂ) * (Q : Matrix n n ℂ)) *ᵥ z j₀ := by
          rw [Q.inv_mul, Matrix.one_mulVec]
      _ = (↑Q⁻¹ : Matrix n n ℂ) *ᵥ ((Q : Matrix n n ℂ) *ᵥ z j₀) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hQz, Matrix.mulVec_zero]
  · have hterm1 : ∀ j : Fin m,
        ((Q : Matrix n n ℂ) * X j * (↑Q⁻¹ : Matrix n n ℂ)) *
          rankOneCov ((Q : Matrix n n ℂ) *ᵥ z j) *
          ((Q : Matrix n n ℂ) * X j * (↑Q⁻¹ : Matrix n n ℂ))ᴴ =
        (Q : Matrix n n ℂ) * (X j * rankOneCov (z j) * (X j)ᴴ) * (Q : Matrix n n ℂ)ᴴ := fun j ↦ by
      rw [mul_rankOneCov_conjTranspose, Matrix.mulVec_mulVec, Matrix.mul_assoc, Q.inv_mul,
        Matrix.mul_one, ← Matrix.mulVec_mulVec, ← mul_rankOneCov_conjTranspose (Q : Matrix n n ℂ),
        ← mul_rankOneCov_conjTranspose (X j)]
    have hterm2 : ∀ j : Fin m, rankOneCov ((Q : Matrix n n ℂ) *ᵥ z j) =
        (Q : Matrix n n ℂ) * rankOneCov (z j) * (Q : Matrix n n ℂ)ᴴ :=
      fun j ↦ (mul_rankOneCov_conjTranspose _ _).symm
    have hcong : ∑ j, ((Q : Matrix n n ℂ) * X j * (↑Q⁻¹ : Matrix n n ℂ)) *
          rankOneCov ((Q : Matrix n n ℂ) *ᵥ z j) *
          ((Q : Matrix n n ℂ) * X j * (↑Q⁻¹ : Matrix n n ℂ))ᴴ -
        (t : ℂ) • ∑ j, rankOneCov ((Q : Matrix n n ℂ) *ᵥ z j) =
        (Q : Matrix n n ℂ) *
          (∑ j, X j * rankOneCov (z j) * (X j)ᴴ - (t : ℂ) • ∑ j, rankOneCov (z j)) *
          (Q : Matrix n n ℂ)ᴴ := by
      simp_rw [hterm1, hterm2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hcong]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      hpsd.conjTranspose_mul_mul_same (Q : Matrix n n ℂ)ᴴ

/-- Similarity invariance of `covRadius` under conjugation by a matrix unit `P`. -/
theorem covRadius_image_conj_units (P : (Matrix n n ℂ)ˣ) (S : Set (Matrix n n ℂ)) :
    covRadius ((fun X : Matrix n n ℂ ↦ (P : Matrix n n ℂ) * X * (↑P⁻¹ : Matrix n n ℂ)) '' S) =
      covRadius S := by
  rw [covRadius_def, covRadius_def, covBalanceSet_image_conj_units]

end Bounded

section CompactAttainment

variable {n : Type*} [Fintype n]

private lemma inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
    inv_mul_cancel₀ hv_pos.ne']

/-- `covBalanceSet S` is bounded above whenever `S` is compact. -/
theorem bddAbove_covBalanceSet_of_isCompact {S : Set (Matrix n n ℂ)} (hK : IsCompact S) :
    BddAbove (covBalanceSet S) := by
  classical
  exact bddAbove_covBalanceSet_of_isBounded hK.isBounded

/-- Monotonicity of `covRadius` when the larger family is compact. -/
theorem covRadius_mono_of_isCompact {S T : Set (Matrix n n ℂ)} (hST : S ⊆ T) (hT : IsCompact T) :
    covRadius S ≤ covRadius T :=
  covRadius_mono hST (bddAbove_covBalanceSet_of_isCompact hT)

/-- Exact square identity `covRadius S ^ 2 = sSup (covBalanceSet S)` for compact `S`
containing `0`. -/
theorem covRadius_sq_eq_sSup {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) : covRadius S ^ 2 = sSup (covBalanceSet S) := by
  rw [covRadius_def, Real.sq_sqrt]
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · exact le_csSup (bddAbove_covBalanceSet_of_isCompact hK) (zero_mem_covBalanceSet ⟨0, h0⟩)

private lemma exists_normalized_padded_witness {S : Set (Matrix n n ℂ)} {t : ℝ}
    (ht : t ∈ covBalanceSet S) :
    ∃ (X : Fin (Fintype.card n ^ 2 + 1) → Matrix n n ℂ)
      (u : PiLp 2 (fun _ : Fin (Fintype.card n ^ 2 + 1) ↦ EuclideanSpace ℂ n)),
      (∀ k, X k ∈ S) ∧ u ∈ Metric.sphere 0 1 ∧
      (∑ k, X k * rankOneCov (WithLp.ofLp (WithLp.ofLp u k)) * (X k)ᴴ -
        (t : ℂ) • ∑ k, rankOneCov (WithLp.ofLp (WithLp.ofLp u k))).PosSemidef := by
  set M := Fintype.card n ^ 2 + 1
  obtain ⟨_, m, hm1, hmM, X₀, z₀, hX₀, ⟨j₀, hj₀⟩, hpsd⟩ := mem_covBalanceSet_iff.mp ht
  let emb : Fin m ↪ Fin M := Fin.castLEEmb hmM
  let X : Fin M → Matrix n n ℂ := Function.extend emb X₀ (fun _ ↦ X₀ ⟨0, by omega⟩)
  let z : Fin M → n → ℂ := Function.extend emb z₀ 0
  have hXS : ∀ k, X k ∈ S := fun k ↦ by
    dsimp only [X]
    by_cases hk : ∃ j, emb j = k
    · obtain ⟨j, rfl⟩ := hk; rw [emb.injective.extend_apply]; exact hX₀ j
    · rw [Function.extend_apply' _ _ _ hk]; exact hX₀ ⟨0, by omega⟩
  have hsum_z : ∑ k : Fin M, rankOneCov (z k) = ∑ j : Fin m, rankOneCov (z₀ j) :=
    (Fintype.sum_of_injective emb emb.injective (fun j ↦ rankOneCov (z₀ j))
      (fun k ↦ rankOneCov (z k)) (fun k hk ↦ by simp [z, Function.extend_apply' _ _ _ hk])
      (fun j ↦ by simp [z, emb.injective.extend_apply])).symm
  have hsum_Xz : ∑ k : Fin M, X k * rankOneCov (z k) * (X k)ᴴ =
      ∑ j : Fin m, X₀ j * rankOneCov (z₀ j) * (X₀ j)ᴴ :=
    (Fintype.sum_of_injective emb emb.injective (fun j ↦ X₀ j * rankOneCov (z₀ j) * (X₀ j)ᴴ)
      (fun k ↦ X k * rankOneCov (z k) * (X k)ᴴ)
      (fun k hk ↦ by simp [z, Function.extend_apply' _ _ _ hk])
      (fun j ↦ by simp [X, z, emb.injective.extend_apply])).symm
  let w : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n) :=
    WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (z k))
  have hw_ne : w ≠ 0 := fun hw0 ↦ hj₀ <| by
    have hzk : z (emb j₀) = 0 := congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp hw0) (emb j₀))
    dsimp only [z] at hzk
    rwa [emb.injective.extend_apply] at hzk
  refine ⟨X, ‖w‖⁻¹ • w, hXS, inv_norm_smul_mem_sphere hw_ne, ?_⟩
  have hu_cov : ∀ k : Fin M,
      rankOneCov (WithLp.ofLp (WithLp.ofLp (‖w‖⁻¹ • w) k)) = (‖w‖⁻¹ ^ 2 : ℝ) • rankOneCov (z k) :=
    fun k ↦ rankOneCov_real_smul ‖w‖⁻¹ (z k)
  have hpad : (∑ k : Fin M, X k * rankOneCov (z k) * (X k)ᴴ -
      (t : ℂ) • ∑ k : Fin M, rankOneCov (z k)).PosSemidef := by rwa [hsum_Xz, hsum_z]
  convert hpad.smul (sq_nonneg ‖w‖⁻¹) using 1
  simp_rw [hu_cov, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [Complex.coe_smul, Complex.coe_smul, smul_sub, smul_comm]

private lemma continuous_sum_fin {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {m : ℕ} {f : Fin m → α → β}
    (hf : ∀ k, Continuous (f k)) : Continuous (fun a ↦ ∑ k : Fin m, f k a) := by
  classical
  have : ∀ s : Finset (Fin m), Continuous (fun a ↦ ∑ k ∈ s, f k a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hks ih =>
      have h : Continuous (fun a ↦ f k a + ∑ j ∈ s, f j a) := (hf k).add ih
      simpa only [Finset.sum_insert hks] using h
  exact this Finset.univ

/-- **Attainment of the covariance radius supremum**: on a nonempty index type, for every compact
matrix family `S` containing `0`, `covRadius S ^ 2 ∈ covBalanceSet S`. -/
theorem covRadius_sq_mem_covBalanceSet [Nonempty n] {S : Set (Matrix n n ℂ)}
    (hK : IsCompact S) (h0 : (0 : Matrix n n ℂ) ∈ S) : covRadius S ^ 2 ∈ covBalanceSet S := by
  classical
  have hBdd := bddAbove_covBalanceSet_of_isCompact hK
  have h0mem := zero_mem_covBalanceSet (S := S) ⟨0, h0⟩
  rw [covRadius_sq_eq_sSup hK h0]
  set tStar := sSup (covBalanceSet S)
  obtain ⟨tSeq, _, htSeq_tendsto, htSeq_mem⟩ := exists_seq_tendsto_sSup ⟨0, h0mem⟩ hBdd
  let M := Fintype.card n ^ 2 + 1
  let K : Set ((Fin M → Matrix n n ℂ) × PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n)) :=
    (Set.univ.pi fun _ : Fin M ↦ S) ×ˢ
      Metric.sphere (0 : PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n)) 1
  have hKc : IsCompact K := (isCompact_univ_pi fun _ ↦ hK).prod (isCompact_sphere _ _)
  choose XSeq uSeq hXSeq huSeq hpsdSeq using
    fun r : ℕ ↦ exists_normalized_padded_witness (htSeq_mem r)
  obtain ⟨p, hpK, φ, hφ_mono, hp_tendsto⟩ :=
    hKc.tendsto_subseq (fun r ↦ (⟨fun k _ ↦ hXSeq r k, huSeq r⟩ : (XSeq r, uSeq r) ∈ K))
  have hmat_cont : Continuous (fun q : ((Fin M → Matrix n n ℂ) ×
        PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n)) × ℝ ↦
      ∑ k : Fin M, q.1.1 k * rankOneCov (WithLp.ofLp (WithLp.ofLp q.1.2 k)) * (q.1.1 k)ᴴ -
        (q.2 : ℂ) • ∑ k : Fin M, rankOneCov (WithLp.ofLp (WithLp.ofLp q.1.2 k))) := by
    have hcov : ∀ k : Fin M, Continuous (fun q : ((Fin M → Matrix n n ℂ) ×
        PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n)) × ℝ ↦
          rankOneCov (WithLp.ofLp (WithLp.ofLp q.1.2 k))) := fun k ↦
      continuous_matrix fun i j ↦ by
        simp only [rankOneCov_apply]
        have hv : Continuous (fun q : ((Fin M → Matrix n n ℂ) ×
            PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n)) × ℝ ↦
              WithLp.ofLp (WithLp.ofLp q.1.2 k)) :=
          (PiLp.continuous_ofLp 2 _).comp ((continuous_apply k).comp
            ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_fst)))
        have hi := (continuous_apply i).comp hv
        have hj := (continuous_apply j).comp hv
        fun_prop
    have h1 := continuous_sum_fin fun k : Fin M ↦ by
      have hXk : Continuous (fun q : ((Fin M → Matrix n n ℂ) ×
          PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℂ n)) × ℝ ↦ q.1.1 k) :=
        (continuous_apply k).comp (continuous_fst.comp continuous_fst)
      exact (hXk.mul (hcov k)).mul hXk.matrix_conjTranspose
    have h2 := (Complex.continuous_ofReal.comp continuous_snd).smul (continuous_sum_fin hcov)
    exact h1.sub h2
  have hlim := hmat_cont.continuousAt.tendsto.comp
    (hp_tendsto.prodMk_nhds (htSeq_tendsto.comp hφ_mono.tendsto_atTop))
  have hp_ne : ∃ k : Fin M, WithLp.ofLp (WithLp.ofLp p.2 k) ≠ 0 := by
    by_contra! hall
    have hp2_zero : p.2 = 0 := WithLp.ofLp_injective 2 (funext fun k ↦
      WithLp.ofLp_injective 2 (hall k))
    have h1 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hpK.2
    rw [hp2_zero, norm_zero] at h1
    exact zero_ne_one h1
  exact mem_covBalanceSet_iff.mpr ⟨le_csSup hBdd h0mem, M, Nat.le_add_left 1 _, le_rfl, p.1,
    fun k ↦ WithLp.ofLp (WithLp.ofLp p.2 k), fun k ↦ hpK.1 k (Set.mem_univ k), hp_ne,
    isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
      (Eventually.of_forall fun r ↦ hpsdSeq (φ r))⟩

/-- On a nonempty index type, `covRadius S ^ 2` is the greatest element of `covBalanceSet S` for
every compact matrix family `S` containing `0`. -/
theorem isGreatest_covBalanceSet [Nonempty n] {S : Set (Matrix n n ℂ)}
    (hK : IsCompact S) (h0 : (0 : Matrix n n ℂ) ∈ S) :
    IsGreatest (covBalanceSet S) (covRadius S ^ 2) :=
  ⟨covRadius_sq_mem_covBalanceSet hK h0, fun _ ht ↦ by
    rw [covRadius_sq_eq_sSup hK h0]
    exact le_csSup (bddAbove_covBalanceSet_of_isCompact hK) ht⟩

end CompactAttainment

end Papers.arxiv_2609_06275
