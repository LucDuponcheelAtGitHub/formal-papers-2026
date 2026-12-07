module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keith Rush,
   "Global Convergence of Multiplicative Updates for the Matrix Mechanism:
   A Collaborative Proof with Gemini 3", arXiv:2603.19465 (v2),
   https://arxiv.org/abs/2603.19465. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_19465.MaximizerAndStationarity

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Uniform Trajectory Bounds and Global Convergence of Multiplicative Updates

Boundary-separation lower bounds (via spectral positivity and Loewner–Heinz operator monotonicity),
coercivity upper bounds, compact-box subsequence convergence, global convergence theorems for
both the multiplicative update `phiIter` (Theorem 1) and the Bures–Wasserstein jump iteration
`psiIter` (Proposition 1), and a concrete non-commuting `Fin 2` positive definite convergence
witness from Sections 2.3 and 2.4 of Keith Rush, *"Global Convergence of Multiplicative Updates for
the Matrix Mechanism: A Collaborative Proof with Gemini 3"* (`arXiv:2603.19465v2`):

- **Uniform trajectory bounds**: `Papers.arxiv_2603_19465.sqrt_mul_le_phiMap`,
  `Papers.arxiv_2603_19465.exists_lower_bound_phiIter`,
  `Papers.arxiv_2603_19465.exists_lower_bound_psiIter`,
  `Papers.arxiv_2603_19465.exists_upper_bound_of_potentialJ_ge`.
- **Global convergence of `φ` (Theorem 1)**:
  `Papers.arxiv_2603_19465.tendsto_phiIter_uniqueMaximizer`,
  `Papers.arxiv_2603_19465.tendsto_phiIter_of_fixedPoint`,
  `Papers.arxiv_2603_19465.existsUnique_fixedPoint_and_tendsto_phiIter`,
  `Papers.arxiv_2603_19465.tendsto_potentialJ_phiIter`.
- **Global convergence of `ψ` (Proposition 1 `\label{prop:max_minorizer}`)**:
  `Papers.arxiv_2603_19465.tendsto_psiIter_uniqueMaximizer`,
  `Papers.arxiv_2603_19465.tendsto_psiIter_of_fixedPoint`,
  `Papers.arxiv_2603_19465.existsUnique_fixedPoint_and_tendsto_psiIter`,
  `Papers.arxiv_2603_19465.tendsto_potentialJ_psiIter`.
- **Concrete `Fin 2` non-commuting SPD convergence witness**:
  `Papers.arxiv_2603_19465.witnessMatrixFinTwo`,
  `Papers.arxiv_2603_19465.witnessMatrixFinTwo_def`,
  `Papers.arxiv_2603_19465.witnessVecFinTwo`, `Papers.arxiv_2603_19465.witnessVecFinTwo_def`,
  `Papers.arxiv_2603_19465.witnessMatrixFinTwo_posDef`,
  `Papers.arxiv_2603_19465.witnessVecFinTwo_pos`,
  `Papers.arxiv_2603_19465.witnessMatrixFinTwo_not_commute_diag`,
  `Papers.arxiv_2603_19465.witness_tendsto_phiIter_and_psiIter`.

## Source correspondence

- `main.tex`:
  - Section 2.3 (Theorem 1 — global convergence of `φ` from any `v₀ ∈ ℝ_{++}^N`):
    `exists_lower_bound_phiIter`, `exists_upper_bound_of_potentialJ_ge`,
    `tendsto_phiIter_uniqueMaximizer`, `tendsto_phiIter_of_fixedPoint`,
    `existsUnique_fixedPoint_and_tendsto_phiIter`, `tendsto_potentialJ_phiIter`.
  - Section 2.4 (Proposition 1 `\label{prop:max_minorizer}` — global convergence of
    `ψ(v) = φ(v)^2 ⊘ v`):
    `exists_lower_bound_psiIter`, `tendsto_psiIter_uniqueMaximizer`,
    `tendsto_psiIter_of_fixedPoint`, `existsUnique_fixedPoint_and_tendsto_psiIter`,
    `tendsto_potentialJ_psiIter`.
  - Non-commuting `Fin 2` convergence witness:
    `witnessMatrixFinTwo`, `witnessMatrixFinTwo_def`, `witnessVecFinTwo`,
    `witnessVecFinTwo_def`, `witnessMatrixFinTwo_posDef`, `witnessVecFinTwo_pos`,
    `witnessMatrixFinTwo_not_commute_diag`, `witness_tendsto_phiIter_and_psiIter`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2603_19465

section UniformBounds

private lemma exists_smul_one_le_of_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hne : Nonempty ι) :
    ∃ μ : ℝ, 0 < μ ∧ μ • (1 : Matrix ι ι ℝ) ≤ M := by
  cases nonempty_fintype ι
  let μ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) hM.isHermitian.eigenvalues
  have hμ : 0 < μ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hM.eigenvalues_pos i
  refine ⟨μ, hμ, ?_⟩
  set U : Matrix ι ι ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᴴ := by
    have h0 := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hdiag_psd : (Matrix.diagonal (fun i ↦ hM.isHermitian.eigenvalues i - μ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      sub_nonneg.mpr (Finset.inf'_le hM.isHermitian.eigenvalues (Finset.mem_univ i))
  have hconj := hdiag_psd.mul_mul_conjTranspose_same U
  have hdiag_split : Matrix.diagonal (fun i ↦ hM.isHermitian.eigenvalues i - μ) =
      Matrix.diagonal hM.isHermitian.eigenvalues - μ • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hmat_eq : U * Matrix.diagonal (fun i ↦ hM.isHermitian.eigenvalues i - μ) * Uᴴ =
      M - μ • (1 : Matrix ι ι ℝ) := by
    rw [hdiag_split, Matrix.mul_sub, Matrix.sub_mul, ← hspec, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  rw [Matrix.le_iff, ← hmat_eq]
  exact hconj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sqrt_mul_le_phiMap_of_smul_one_le {M : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hμM : μ • (1 : Matrix ι ι ℝ) ≤ M) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) :
    Real.sqrt (μ * v i) ≤ phiMap M v i := by
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (v j))
  have hDt : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hconj : D * (μ • (1 : Matrix ι ι ℝ)) * D ≤ D * M * D := by
    rw [Matrix.le_iff] at hμM ⊢
    have hsub : D * M * D - D * (μ • (1 : Matrix ι ι ℝ)) * D =
        D * (M - μ • (1 : Matrix ι ι ℝ)) * Dᴴ := by
      rw [hDt, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact hμM.mul_mul_conjTranspose_same D
  have hleft : D * (μ • (1 : Matrix ι ι ℝ)) * D = Matrix.diagonal (fun j ↦ μ * v j) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, diagonal_sqrt_mul_diagonal_sqrt hv,
      ← Matrix.diagonal_smul]
    rfl
  rw [hleft] at hconj
  have hdiag_psd : (Matrix.diagonal (fun j ↦ μ * v j)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun j ↦ mul_nonneg hμ.le (hv j)
  have hloew := hdiag_psd.rpow_le_rpow_of_mem_Icc_zero_one
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hconj
  rw [← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow,
    cfc_sqrt_diagonal (fun j ↦ mul_nonneg hμ.le (hv j))] at hloew
  have hdiag_nn := (Matrix.le_iff.mp hloew).diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq] at hdiag_nn
  rw [phiMap_apply]
  linarith

/-- **Spectral lower bound on `φ`**: for `M ≻ 0` and `Nonempty ι`, there exists `μ > 0` such that
`√(μ * v_i) ≤ φ(v)_i` for every `v ≥ 0` and `i : ι`. -/
theorem sqrt_mul_le_phiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) (hne : Nonempty ι) :
    ∃ μ > 0, ∀ {v : ι → ℝ}, (∀ i, 0 ≤ v i) → ∀ i, Real.sqrt (μ * v i) ≤ phiMap M v i := by
  obtain ⟨μ, hμ, hμM⟩ := exists_smul_one_le_of_posDef hM hne
  exact ⟨μ, hμ, fun hv i ↦ sqrt_mul_le_phiMap_of_smul_one_le hμ hμM hv i⟩

/-- **Boundary-separation lower bound for `phiIter`**: for `M ≻ 0` and `v₀ ∈ ℝ_{++}^ι`, there
exists `δ > 0` such that `δ ≤ phiIter M v₀ k i` for all `k : ℕ` and `i : ι`. -/
theorem exists_lower_bound_phiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    ∃ δ > 0, ∀ k i, δ ≤ phiIter M v₀ k i := by
  by_cases hne : Nonempty ι
  · obtain ⟨μ, hμ, hμM⟩ := exists_smul_one_le_of_posDef hM hne
    let vMin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) v₀
    have hvMin : 0 < vMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hv₀ i
    let δ : ℝ := min μ vMin
    have hδ : 0 < δ := lt_min hμ hvMin
    refine ⟨δ, hδ, fun k ↦ ?_⟩
    induction k with
    | zero =>
        intro i
        rw [phiIter_zero]
        exact (min_le_right μ vMin).trans (Finset.inf'_le v₀ (Finset.mem_univ i))
    | succ k ih =>
        intro i
        rw [phiIter_succ]
        have hstep := sqrt_mul_le_phiMap_of_smul_one_le hμ hμM
          (fun j ↦ (hδ.trans_le (ih j)).le) i
        have hsq_le : δ ^ 2 ≤ μ * phiIter M v₀ k i := by
          rw [sq]
          exact mul_le_mul (min_le_left μ vMin) (ih i) hδ.le hμ.le
        have hδ_le_sqrt : δ ≤ Real.sqrt (μ * phiIter M v₀ k i) := by
          calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
            _ ≤ Real.sqrt (μ * phiIter M v₀ k i) := Real.sqrt_le_sqrt hsq_le
        exact hδ_le_sqrt.trans hstep
  · exact ⟨1, zero_lt_one, fun _ i ↦ absurd ⟨i⟩ hne⟩

/-- **Boundary-separation lower bound for `psiIter`**: for `M ≻ 0` and `v₀ ∈ ℝ_{++}^ι`, there
exists `δ > 0` such that `δ ≤ psiIter M v₀ k i` for all `k : ℕ` and `i : ι`. -/
theorem exists_lower_bound_psiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    ∃ δ > 0, ∀ k i, δ ≤ psiIter M v₀ k i := by
  by_cases hne : Nonempty ι
  · obtain ⟨μ, hμ, hμM⟩ := exists_smul_one_le_of_posDef hM hne
    let vMin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) v₀
    have hvMin : 0 < vMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hv₀ i
    let δ : ℝ := min μ vMin
    have hδ : 0 < δ := lt_min hμ hvMin
    refine ⟨δ, hδ, fun k ↦ ?_⟩
    cases k with
    | zero =>
        intro i
        rw [psiIter_zero]
        exact (min_le_right μ vMin).trans (Finset.inf'_le v₀ (Finset.mem_univ i))
    | succ k =>
        intro i
        rw [psiIter_succ, psiMap_apply]
        have hvk : ∀ j, 0 < psiIter M v₀ k j := psiIter_pos hM hv₀ k
        have hstep := sqrt_mul_le_phiMap_of_smul_one_le hμ hμM (fun j ↦ (hvk j).le) i
        have hsq : μ * psiIter M v₀ k i ≤ phiMap M (psiIter M v₀ k) i ^ 2 := by
          calc μ * psiIter M v₀ k i
              = Real.sqrt (μ * psiIter M v₀ k i) ^ 2 :=
                (Real.sq_sqrt (mul_nonneg hμ.le (hvk i).le)).symm
            _ ≤ phiMap M (psiIter M v₀ k) i ^ 2 :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep 2
        exact (min_le_left μ vMin).trans ((le_div_iff₀ (hvk i)).mpr hsq)
  · exact ⟨1, zero_lt_one, fun _ i ↦ absurd ⟨i⟩ hne⟩

/-- **Coercivity upper bound along any non-decreasing sequence**: if `M ≽ 0`, `u k ≥ 0`, and
`J(v₀) ≤ J(u k)` for all `k`, then the coordinates `u k i` are uniformly bounded above. -/
theorem exists_upper_bound_of_potentialJ_ge {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v₀ : ι → ℝ) {u : ℕ → ι → ℝ} (hu_nn : ∀ k i, 0 ≤ u k i)
    (hJ : ∀ k, potentialJ M v₀ ≤ potentialJ M (u k)) :
    ∃ R > 0, ∀ k i, u k i ≤ R := by
  let C : ℝ := ∑ i : ι, M i i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hM.diag_nonneg
  let K : ℝ := (Fintype.card ι : ℝ) * C
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC0
  let R : ℝ := (2 * Real.sqrt K + Real.sqrt (|potentialJ M v₀| + 1)) ^ 2 + 1
  have hR : 0 < R := by positivity
  refine ⟨R, hR, fun k i₀ ↦ ?_⟩
  by_contra! hgt
  let s : ℝ := ∑ i : ι, u k i
  have hs_gt : R < s :=
    lt_of_lt_of_le hgt (Finset.single_le_sum (fun i _ ↦ hu_nn k i) (Finset.mem_univ i₀))
  have hs_pos : 0 < s := hR.trans hs_gt
  have hbound := potentialJ_le_of_nonneg hM (hu_nn k) ⟨i₀⟩
  dsimp only at hbound
  set mMax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨i₀⟩) (fun i ↦ M i i)
  have hmMax_nn : 0 ≤ mMax :=
    (hM.diag_nonneg (i := i₀)).trans (Finset.le_sup' (fun i ↦ M i i) (Finset.mem_univ i₀))
  have hmMax_le : mMax ≤ C :=
    Finset.sup'_le _ _ fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ hM.diag_nonneg (i := j)) (Finset.mem_univ i)
  have hsqrt_le : Real.sqrt ((Fintype.card ι : ℝ) * mMax * s) ≤ Real.sqrt (K * s) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmMax_le (Nat.cast_nonneg _)) hs_pos.le
  have hrt_gt : 2 * Real.sqrt K + Real.sqrt (|potentialJ M v₀| + 1) < Real.sqrt s := by
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith
  have hdiff : Real.sqrt (|potentialJ M v₀| + 1) < Real.sqrt s - 2 * Real.sqrt K := by linarith
  have hmul_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq : |potentialJ M v₀| + 1 ≤ Real.sqrt s * (Real.sqrt s - 2 * Real.sqrt K) := by
    have h1 : Real.sqrt (|potentialJ M v₀| + 1) ≤ Real.sqrt s := by
      have := Real.sqrt_nonneg K
      linarith
    calc |potentialJ M v₀| + 1
        = Real.sqrt (|potentialJ M v₀| + 1) * Real.sqrt (|potentialJ M v₀| + 1) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ Real.sqrt s * (Real.sqrt s - 2 * Real.sqrt K) :=
          mul_le_mul h1 hdiff.le (Real.sqrt_nonneg _) hmul_pos.le
  have hrewrite : 2 * Real.sqrt (K * s) - s =
      -(Real.sqrt s * (Real.sqrt s - 2 * Real.sqrt K)) := by
    rw [Real.sqrt_mul hK0 s]
    have hss := Real.mul_self_sqrt hs_pos.le
    ring_nf
    nlinarith [hss]
  have hJk := hJ k
  linarith [neg_abs_le (potentialJ M v₀)]

end UniformBounds

section GlobalConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem tendsto_uniqueMaximizer_of_compact_ascent {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {T : (ι → ℝ) → (ι → ℝ)} {v₀ : ι → ℝ} (hv₀ : ∀ i, 0 < v₀ i)
    (hT_cont : ContinuousOn T {v : ι → ℝ | ∀ i, 0 < v i})
    (hT_pos : ∀ {v : ι → ℝ}, (∀ i, 0 < v i) → ∀ i, 0 < T v i)
    (hT_ascent : ∀ {v : ι → ℝ}, (∀ i, 0 < v i) → potentialJ M v ≤ potentialJ M (T v))
    (hT_strict : ∀ {v : ι → ℝ}, (∀ i, 0 < v i) → T v ≠ v → potentialJ M v < potentialJ M (T v))
    (hT_fix : ∀ {v : ι → ℝ}, (∀ i, 0 < v i) → (T v = v ↔ v = uniqueMaximizer M))
    (hbounds : ∃ δ R : ℝ, 0 < δ ∧ δ ≤ R ∧ ∀ k i, T^[k] v₀ i ∈ Set.Icc δ R) :
    Tendsto (fun k ↦ T^[k] v₀) atTop (𝓝 (uniqueMaximizer M)) := by
  let u : ℕ → ι → ℝ := fun k ↦ T^[k] v₀
  let vStar : ι → ℝ := uniqueMaximizer M
  have hu_pos : ∀ k i, 0 < u k i := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih =>
        intro i
        dsimp only [u]
        rw [Function.iterate_succ_apply']
        exact hT_pos ih i
  have hJ_mono : Monotone (fun k ↦ potentialJ M (u k)) :=
    monotone_nat_of_le_succ fun k ↦ by
      dsimp only [u]
      rw [Function.iterate_succ_apply']
      exact hT_ascent (hu_pos k)
  have hJ_bdd : BddAbove (Set.range (fun k ↦ potentialJ M (u k))) :=
    ⟨potentialJ M vStar, by
      rintro _ ⟨k, rfl⟩
      exact uniqueMaximizer_isMaxOn hM fun i ↦ (hu_pos k i).le⟩
  let L : ℝ := ⨆ k, potentialJ M (u k)
  have hJ_tend : Tendsto (fun k ↦ potentialJ M (u k)) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hJ_mono hJ_bdd
  obtain ⟨δ, R, hδ, _, hbox⟩ := hbounds
  let K : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Icc δ R
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  by_contra hnot
  obtain ⟨s, hs_nhds, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ_mono, hφ_notMem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨w, hwK, ψ, hψ_mono, hw_tend⟩ :=
    hK_comp.tendsto_subseq fun n ↦ fun i _ ↦ hbox (φ n) i
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have huη_tend : Tendsto (fun n ↦ u (η n)) atTop (𝓝 w) := hw_tend
  have hw_pos : ∀ i, 0 < w i := fun i ↦ hδ.trans_le (hwK i (Set.mem_univ i)).1
  have hJ_sub1 : Tendsto (fun n ↦ potentialJ M (u (η n))) atTop (𝓝 L) :=
    hJ_tend.comp hη_mono.tendsto_atTop
  have hJ_sub2 : Tendsto (fun n ↦ potentialJ M (u (η n))) atTop (𝓝 (potentialJ M w)) :=
    (continuous_potentialJ hM.posSemidef).continuousAt.tendsto.comp huη_tend
  have hJw_eq : potentialJ M w = L := tendsto_nhds_unique hJ_sub2 hJ_sub1
  have huη_within : Tendsto (fun n ↦ u (η n)) atTop (𝓝[{v : ι → ℝ | ∀ i, 0 < v i}] w) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huη_tend
      (Eventually.of_forall fun n i ↦ hu_pos (η n) i)
  have hTu_tend : Tendsto (fun n ↦ u (η n + 1)) atTop (𝓝 (T w)) := by
    have hcomp := (hT_cont w hw_pos).tendsto.comp huη_within
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, u]
    rw [Function.iterate_succ_apply']
  have hJ_next1 : Tendsto (fun n ↦ potentialJ M (u (η n + 1))) atTop (𝓝 (potentialJ M (T w))) :=
    (continuous_potentialJ hM.posSemidef).continuousAt.tendsto.comp hTu_tend
  have hJ_next2 : Tendsto (fun n ↦ potentialJ M (u (η n + 1))) atTop (𝓝 L) := by
    have hη_succ : StrictMono (fun n ↦ η (n + 1)) :=
      hη_mono.comp (strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_self (n + 1))
    have hη_le : ∀ n, η n + 1 ≤ η (n + 1) := fun n ↦
      Nat.succ_le_of_lt (hη_mono.lt_iff_lt.mpr (Nat.lt_succ_self n))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hJ_sub1
      (hJ_tend.comp hη_succ.tendsto_atTop)
      (fun n ↦ hJ_mono (Nat.le_succ (η n)))
      (fun n ↦ hJ_mono (hη_le n))
  have hJTw_eq : potentialJ M (T w) = L := tendsto_nhds_unique hJ_next1 hJ_next2
  have hTw_eq : T w = w := by
    by_contra hne
    linarith [hT_strict hw_pos hne]
  have hw_star : w = vStar := (hT_fix hw_pos).mp hTw_eq
  rw [hw_star] at huη_tend
  obtain ⟨n, hn⟩ := (huη_tend.eventually hs_nhds).exists
  exact hφ_notMem (ψ n) hn

/-- **Theorem 1 (Global convergence of `φ` to `uniqueMaximizer M`)**: for any symmetric positive
definite matrix `M ≻ 0` and any positive initialization `v₀ ∈ ℝ_{++}^ι`, the multiplicative update
sequence `phiIter M v₀ k` converges to `uniqueMaximizer M`. -/
theorem tendsto_phiIter_uniqueMaximizer {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    Tendsto (phiIter M v₀) atTop (𝓝 (uniqueMaximizer M)) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_phiIter hM hv₀
  have hJ_ge : ∀ k, potentialJ M v₀ ≤ potentialJ M (phiIter M v₀ k) := fun k ↦ by
    have hk := monotone_potentialJ_phiIter hM hv₀ (Nat.zero_le k)
    dsimp only at hk
    rwa [phiIter_zero] at hk
  obtain ⟨R, hR, hhigh⟩ := exists_upper_bound_of_potentialJ_ge hM.posSemidef v₀
    (u := phiIter M v₀) (fun k i ↦ (phiIter_pos hM hv₀ k i).le) hJ_ge
  have hbounds :
      ∃ δ' R' : ℝ, 0 < δ' ∧ δ' ≤ R' ∧ ∀ k i, (phiMap M)^[k] v₀ i ∈ Set.Icc δ' R' := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      refine ⟨δ, R, hδ, (hlow 0 i₀).trans (hhigh 0 i₀), fun k i ↦ ?_⟩
      rw [← phiIter_def]
      exact ⟨hlow k i, hhigh k i⟩
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ i ↦ absurd ⟨i⟩ hne⟩
  rw [show phiIter M v₀ = fun k ↦ (phiMap M)^[k] v₀ from funext (phiIter_def M v₀)]
  exact tendsto_uniqueMaximizer_of_compact_ascent hM (T := phiMap M) hv₀
    (continuous_phiMap hM.posSemidef).continuousOn
    (fun {v} hv ↦ phiMap_pos hM hv)
    (fun {v} hv ↦ potentialJ_le_potentialJ_phiMap hM hv)
    (fun {v} hv hne ↦ potentialJ_lt_potentialJ_phiMap_of_ne hM hv hne)
    (fun {v} hv ↦ phiMap_eq_self_iff_eq_uniqueMaximizer hM hv)
    hbounds

/-- **Theorem 1 (Fixed-point formulation)**: for `M ≻ 0` and any positive fixed point `vStar` of
`phiMap M`, `phiIter M v₀` converges to `vStar` for every `v₀ ∈ ℝ_{++}^ι`. -/
theorem tendsto_phiIter_of_fixedPoint {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ vStar : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) (hvStar : ∀ i, 0 < vStar i) (hfix : phiMap M vStar = vStar) :
    Tendsto (phiIter M v₀) atTop (𝓝 vStar) := by
  rw [(phiMap_eq_self_iff_eq_uniqueMaximizer hM hvStar).mp hfix]
  exact tendsto_phiIter_uniqueMaximizer hM hv₀

/-- **Theorem 1 (Combined existence, uniqueness, and global convergence)**: for `M ≻ 0`, there is a
unique positive fixed point `vStar ∈ ℝ_{++}^ι` of `phiMap M`, and `phiIter M v₀` converges to
`vStar` from every initialization `v₀ ∈ ℝ_{++}^ι`. -/
theorem existsUnique_fixedPoint_and_tendsto_phiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃! vStar : ι → ℝ, (∀ i, 0 < vStar i) ∧ phiMap M vStar = vStar ∧
      ∀ v₀ : ι → ℝ, (∀ i, 0 < v₀ i) → Tendsto (phiIter M v₀) atTop (𝓝 vStar) := by
  refine ⟨uniqueMaximizer M,
    ⟨uniqueMaximizer_pos hM,
      (phiMap_eq_self_iff_eq_uniqueMaximizer hM (uniqueMaximizer_pos hM)).mpr rfl,
      fun v₀ hv₀ ↦ tendsto_phiIter_uniqueMaximizer hM hv₀⟩, ?_⟩
  rintro vStar ⟨hvStar, hfix, _⟩
  exact (phiMap_eq_self_iff_eq_uniqueMaximizer hM hvStar).mp hfix

/-- Objective convergence `J(phiIter M v₀ k) → J(uniqueMaximizer M)` along `phiIter`. -/
theorem tendsto_potentialJ_phiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    Tendsto (fun k ↦ potentialJ M (phiIter M v₀ k)) atTop
      (𝓝 (potentialJ M (uniqueMaximizer M))) :=
  (continuous_potentialJ hM.posSemidef).continuousAt.tendsto.comp
    (tendsto_phiIter_uniqueMaximizer hM hv₀)

/-- **Proposition 1 (`\label{prop:max_minorizer}`, global convergence of `ψ`)**: for any symmetric
positive definite matrix `M ≻ 0` and any positive initialization `v₀ ∈ ℝ_{++}^ι`, the
surrogate-maximizing jump iteration `psiIter M v₀ k` (where `ψ(v) = φ(v)^2 ⊘ v`) converges to
`uniqueMaximizer M`. -/
theorem tendsto_psiIter_uniqueMaximizer {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    Tendsto (psiIter M v₀) atTop (𝓝 (uniqueMaximizer M)) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_psiIter hM hv₀
  have hJ_ge : ∀ k, potentialJ M v₀ ≤ potentialJ M (psiIter M v₀ k) := fun k ↦ by
    have hk := monotone_potentialJ_psiIter hM hv₀ (Nat.zero_le k)
    dsimp only at hk
    rwa [psiIter_zero] at hk
  obtain ⟨R, hR, hhigh⟩ := exists_upper_bound_of_potentialJ_ge hM.posSemidef v₀
    (u := psiIter M v₀) (fun k i ↦ (psiIter_pos hM hv₀ k i).le) hJ_ge
  have hbounds :
      ∃ δ' R' : ℝ, 0 < δ' ∧ δ' ≤ R' ∧ ∀ k i, (psiMap M)^[k] v₀ i ∈ Set.Icc δ' R' := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      refine ⟨δ, R, hδ, (hlow 0 i₀).trans (hhigh 0 i₀), fun k i ↦ ?_⟩
      rw [← psiIter_def]
      exact ⟨hlow k i, hhigh k i⟩
    · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ i ↦ absurd ⟨i⟩ hne⟩
  rw [show psiIter M v₀ = fun k ↦ (psiMap M)^[k] v₀ from funext (psiIter_def M v₀)]
  exact tendsto_uniqueMaximizer_of_compact_ascent hM (T := psiMap M) hv₀
    ((continuousOn_psiMap hM.posSemidef).mono fun _ hv i ↦ (hv i).ne')
    (fun {v} hv ↦ psiMap_pos hM hv)
    (fun {v} hv ↦ potentialJ_le_potentialJ_psiMap hM hv)
    (fun {v} hv hne ↦ potentialJ_lt_potentialJ_psiMap_of_ne hM hv hne)
    (fun {v} hv ↦ (psiMap_eq_self_iff_phiMap_eq_self hM hv).trans
      (phiMap_eq_self_iff_eq_uniqueMaximizer hM hv))
    hbounds

/-- **Proposition 1 (Fixed-point formulation)**: for `M ≻ 0` and any positive fixed point `vStar`
of `phiMap M`, `psiIter M v₀` converges to `vStar` for every `v₀ ∈ ℝ_{++}^ι`. -/
theorem tendsto_psiIter_of_fixedPoint {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ vStar : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) (hvStar : ∀ i, 0 < vStar i) (hfix : phiMap M vStar = vStar) :
    Tendsto (psiIter M v₀) atTop (𝓝 vStar) := by
  rw [(phiMap_eq_self_iff_eq_uniqueMaximizer hM hvStar).mp hfix]
  exact tendsto_psiIter_uniqueMaximizer hM hv₀

/-- **Proposition 1 (Combined existence, uniqueness, and global convergence)**: for `M ≻ 0`,
there is a unique positive fixed point `vStar ∈ ℝ_{++}^ι` of `psiMap M`, and `psiIter M v₀`
converges to `vStar` from every initialization `v₀ ∈ ℝ_{++}^ι`. -/
theorem existsUnique_fixedPoint_and_tendsto_psiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃! vStar : ι → ℝ, (∀ i, 0 < vStar i) ∧ psiMap M vStar = vStar ∧
      ∀ v₀ : ι → ℝ, (∀ i, 0 < v₀ i) → Tendsto (psiIter M v₀) atTop (𝓝 vStar) := by
  refine ⟨uniqueMaximizer M,
    ⟨uniqueMaximizer_pos hM,
      (psiMap_eq_self_iff_phiMap_eq_self hM (uniqueMaximizer_pos hM)).mpr
        ((phiMap_eq_self_iff_eq_uniqueMaximizer hM (uniqueMaximizer_pos hM)).mpr rfl),
      fun v₀ hv₀ ↦ tendsto_psiIter_uniqueMaximizer hM hv₀⟩, ?_⟩
  rintro vStar ⟨hvStar, hfix, _⟩
  exact (phiMap_eq_self_iff_eq_uniqueMaximizer hM hvStar).mp
    ((psiMap_eq_self_iff_phiMap_eq_self hM hvStar).mp hfix)

/-- Objective convergence `J(psiIter M v₀ k) → J(uniqueMaximizer M)` along `psiIter`. -/
theorem tendsto_potentialJ_psiIter {M : Matrix ι ι ℝ} (hM : M.PosDef) {v₀ : ι → ℝ}
    (hv₀ : ∀ i, 0 < v₀ i) :
    Tendsto (fun k ↦ potentialJ M (psiIter M v₀ k)) atTop
      (𝓝 (potentialJ M (uniqueMaximizer M))) :=
  (continuous_potentialJ hM.posSemidef).continuousAt.tendsto.comp
    (tendsto_psiIter_uniqueMaximizer hM hv₀)

end GlobalConvergence

section ConcreteWitnesses

/-- Concrete `2 × 2` symmetric positive definite matrix `[[2, 1], [1, 2]]`. -/
def witnessMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional expansion of `witnessMatrixFinTwo`. -/
theorem witnessMatrixFinTwo_def :
    witnessMatrixFinTwo = Matrix.of fun i j ↦ if i = j then 2 else 1 := by rfl

/-- Concrete positive vector `(1, 4)` in `ℝ_{++}^2`. -/
def witnessVecFinTwo : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else 4

/-- Definitional expansion of `witnessVecFinTwo`. -/
theorem witnessVecFinTwo_def :
    witnessVecFinTwo = fun i ↦ if i = 0 then 1 else 4 := by rfl

/-- `witnessMatrixFinTwo` is symmetric positive definite (`M ≻ 0`). -/
theorem witnessMatrixFinTwo_posDef : witnessMatrixFinTwo.PosDef := by
  have hsym : witnessMatrixFinTwo.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, witnessMatrixFinTwo_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessMatrixFinTwo_def,
    Matrix.of_apply]
  norm_num
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
  rcases hne with h0 | h1
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- `witnessVecFinTwo` lies strictly in the positive orthant `ℝ_{++}^2`. -/
theorem witnessVecFinTwo_pos (i : Fin 2) : 0 < witnessVecFinTwo i := by
  rw [witnessVecFinTwo_def]
  fin_cases i <;> simp

/-- `Matrix.diagonal witnessVecFinTwo` and `witnessMatrixFinTwo` do not commute, witnessing the
non-commutative matrix regime of Theorem 1 and Proposition 1. -/
theorem witnessMatrixFinTwo_not_commute_diag :
    Matrix.diagonal witnessVecFinTwo * witnessMatrixFinTwo ≠
      witnessMatrixFinTwo * Matrix.diagonal witnessVecFinTwo := by
  intro hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [witnessMatrixFinTwo_def, witnessVecFinTwo_def] at h01

/-- Joint intended-domain witness for Theorem 1 and Proposition 1: on the non-commuting SPD
instance `(witnessMatrixFinTwo, witnessVecFinTwo)`, `witnessMatrixFinTwo` is positive definite,
`witnessVecFinTwo` has strictly positive coordinates, `Matrix.diagonal witnessVecFinTwo` does
not commute with `witnessMatrixFinTwo`, and both `phiIter` and `psiIter` converge to
`uniqueMaximizer witnessMatrixFinTwo`. -/
theorem witness_tendsto_phiIter_and_psiIter :
    witnessMatrixFinTwo.PosDef ∧
      (∀ i, 0 < witnessVecFinTwo i) ∧
      Matrix.diagonal witnessVecFinTwo * witnessMatrixFinTwo ≠
        witnessMatrixFinTwo * Matrix.diagonal witnessVecFinTwo ∧
      Tendsto (phiIter witnessMatrixFinTwo witnessVecFinTwo) atTop
        (𝓝 (uniqueMaximizer witnessMatrixFinTwo)) ∧
      Tendsto (psiIter witnessMatrixFinTwo witnessVecFinTwo) atTop
        (𝓝 (uniqueMaximizer witnessMatrixFinTwo)) :=
  ⟨witnessMatrixFinTwo_posDef,
    witnessVecFinTwo_pos,
    witnessMatrixFinTwo_not_commute_diag,
    tendsto_phiIter_uniqueMaximizer witnessMatrixFinTwo_posDef witnessVecFinTwo_pos,
    tendsto_psiIter_uniqueMaximizer witnessMatrixFinTwo_posDef witnessVecFinTwo_pos⟩

end ConcreteWitnesses

end Papers.arxiv_2603_19465

end
