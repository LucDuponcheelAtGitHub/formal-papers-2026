module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kułakowski, Kamil Pustelnik, Jacek
   Szybowski, "Geometric mean-based pairwise comparison method with the reference values --
   statistical approach", arXiv:2607.10038 (v3), https://arxiv.org/abs/2607.10038v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10038.StatisticalInference
public import Papers.arxiv_2607_10038.GroupDecision
public import Papers.arxiv_2607_10038.QualityAndClustering
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Illustrative and Multi-Expert Examples

Formalizes the worked numerical examples, erratum counterexample, and group-decision reachability
construction from Kułakowski, Pustelnik, and Szybowski (`arXiv:2607.10038v3`):

1. **Illustrative Example (`exa:illustrative-example`, Section 3, lines 582–740)**: the $7 \times 7$
   incomplete reciprocal pairwise comparison matrix $C$ with non-reference alternatives
   $I_U = \{a_1, a_2, a_4, a_6\}$ and reference alternatives $I_K = \{a_3, a_5, a_7\}$ carrying
   weights $(3, 5, 7)$, observation count $|O_<(C)| = 11$, degrees of freedom $r - k = 7$,
   positive definite $4 \times 4$ reduced Laplacian $L_U$, and exact rational inverse $L_U^{-1}$.
2. **Laplacian Diagonal Discrepancy Counterexample (Section 2.1, line 321)**: verifies on
   `examplePC` that the diagonal entry of $L(C)$ at $a_1$ is `4` (matching $(L_U)_{1,1} = 4$ in
   Example 1), disproving the prose statement at line 321 that $s_i$ equals "the number of defined
   comparisons plus $1$ in the $i$-th row of matrix $C$".
3. **Difference Covariance Matrix (`exa:example-third-take`, Section 4.3, lines 1132–1156)**:
   exact $2 \times 2$ covariance matrix $\Sigma_\delta$ and squared correlation $\rho^2 = 7 / 20$
   for the non-reference triple $(a_1, a_2, a_4)$.
4. **Tie Clustering (`sec:Quality-of-the`, lines 1375–1423)**: exact execution of Algorithm 1 at
   $\delta = 0.75$ producing the clusters $\{a_1\}, \{a_2, a_3\}, \{a_4\}, \{a_5, a_6\}, \{a_7\}$
   and cluster-averaged weights $0.102$ and $0.1815$.
5. **Multi-Expert Union-Graph Invertibility (Section 6, lines 1476–1482)**: an explicit two-expert
   instance on three alternatives where neither individual expert's reduced Laplacian is positive
   definite, yet the aggregated normal matrix $L_U$ is positive definite because the union graph
   $G^\star = G(C^{(0)}) \sqcup G(C^{(1)})$ connects every non-reference alternative to the
   reference alternative.

## Main declarations

- `Papers.arxiv_2607_10038.examplePC`, `Papers.arxiv_2607_10038.exampleHRE`: the $7 \times 7$
  pairwise comparison matrix and HRE instance of Example 1.
- `Papers.arxiv_2607_10038.examplePC_lapMatrix_diag_counterexample`: counterexample to the
  line-321 prose formula for the diagonal of $L(C)$.
- `Papers.arxiv_2607_10038.exampleHRE_reducedLaplacian_eq`,
  `Papers.arxiv_2607_10038.exampleHRE_reducedLaplacian_posDef`,
  `Papers.arxiv_2607_10038.exampleHRE_inv_reducedLaplacian_eq`: exact $4 \times 4$ normal matrix
  $L_U$, positive definiteness, and rational inverse $L_U^{-1}$.
- `Papers.arxiv_2607_10038.exampleHRE_tripleSigmaDelta_eq`,
  `Papers.arxiv_2607_10038.exampleHRE_tripleCorrelation_sq`: exact difference covariance
  $\Sigma_\delta$ and correlation parameter for $(a_1, a_2, a_4)$.
- `Papers.arxiv_2607_10038.example4_tieCluster_eq`,
  `Papers.arxiv_2607_10038.example4_tieClusterWeights`: exact tie clusters and averaged weights
  from Example 4.
- `Papers.arxiv_2607_10038.twoExpertExample`,
  `Papers.arxiv_2607_10038.twoExpertExample_aggregatedLaplacian_posDef`: two-expert union-graph
  invertibility example.

## Source correspondence

- Example 1 (`exa:illustrative-example`, lines 582–740), Example 2 (`exa:example-second-part`,
  line 849), Example 3 (`exa:example-third-take`, lines 1132–1156), Example 4 (lines 1332–1427),
  and Section 6 (`sec:Towards-Group-Decision`, lines 1476–1482).
-/

@[expose] public section

namespace Papers.arxiv_2607_10038

open Finset BigOperators Matrix

/-! ### Section 3 & Section 4.2: Worked 7-Alternative Illustrative Example -/

/-- Upper-triangular entries `(i, j)` (`i < j`) of the $7 \times 7$ pairwise comparison matrix in
`exa:illustrative-example` (lines 591–599, 0-indexed on `Fin 7`). -/
noncomputable def exampleUpperEntry (i j : Fin 7) : Option ℝ :=
  if i = 0 ∧ j = 1 then some (161 / 1000)
  else if i = 0 ∧ j = 3 then some (159 / 1000)
  else if i = 0 ∧ j = 4 then some (249 / 1000)
  else if i = 0 ∧ j = 5 then some (155 / 1000)
  else if i = 1 ∧ j = 3 then some (340 / 1000)
  else if i = 1 ∧ j = 5 then some (569 / 1000)
  else if i = 2 ∧ j = 3 then some (1063 / 1000)
  else if i = 2 ∧ j = 4 then some (3 / 5)
  else if i = 2 ∧ j = 6 then some (3 / 7)
  else if i = 3 ∧ j = 4 then some (735 / 1000)
  else if i = 3 ∧ j = 5 then some (520 / 1000)
  else if i = 4 ∧ j = 5 then some (2181 / 1000)
  else if i = 4 ∧ j = 6 then some (5 / 7)
  else if i = 5 ∧ j = 6 then some (1033 / 1000)
  else none

private lemma exampleUpperEntry_pos {i j : Fin 7} {x : ℝ} (h : exampleUpperEntry i j = some x) :
    0 < x := by
  fin_cases i <;> fin_cases j <;> (dsimp only [exampleUpperEntry] at h; norm_num at h)
  all_goals subst h; norm_num

/-- Full reciprocal entry function for the $7 \times 7$ matrix $C$, completing the lower triangle
by exact reciprocals of `exampleUpperEntry`. -/
noncomputable def exampleEntry (i j : Fin 7) : Option ℝ :=
  if i = j then some 1
  else if i < j then exampleUpperEntry i j
  else (exampleUpperEntry j i).map Inv.inv

/-- The $7 \times 7$ incomplete reciprocal pairwise comparison matrix $C$ of Example 1
(`exa:illustrative-example`, lines 591–599). -/
noncomputable def examplePC : PCMatrix 7 where
  entry := exampleEntry
  pos i j x hx := by
    dsimp only [exampleEntry] at hx
    split_ifs at hx with hij hlt
    · cases hx; norm_num
    · exact exampleUpperEntry_pos hx
    · rw [Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact inv_pos.mpr (exampleUpperEntry_pos hy)

@[simp]
theorem examplePC_entry (i j : Fin 7) : examplePC.entry i j = exampleEntry i j := rfl

/-- The $7 \times 7$ matrix `examplePC` is strictly reciprocal ($c_{ij} = c_{ji}^{-1}$). -/
theorem examplePC_isReciprocal : examplePC.IsReciprocal := by
  intro i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : i ≠ j := hlt.ne
    have hnot : ¬ j < i := not_lt.mpr hlt.le
    rw [examplePC_entry, examplePC_entry]
    dsimp only [exampleEntry]
    simp only [hne, hne.symm, hlt, hnot, ↓reduceIte, Option.map_map]
    cases exampleUpperEntry i j with
    | none => rfl
    | some x => simp
  · rw [examplePC_entry]
    dsimp only [exampleEntry]
    simp
  · have hne : i ≠ j := hgt.ne'
    have hnot : ¬ i < j := not_lt.mpr hgt.le
    rw [examplePC_entry, examplePC_entry]
    dsimp only [exampleEntry]
    simp [hne, hne.symm, hgt, hnot]

/-- The $7 \times 7$ matrix `examplePC` is incomplete (e.g. $c_{1,3} = ?$). -/
theorem examplePC_not_isComplete : ¬ examplePC.IsComplete := by
  intro hcomp
  have h02 : examplePC.isDefined 0 2 := hcomp 0 2
  revert h02
  decide

/-- The incomplete geometric HRE instance of Example 1 (`exa:illustrative-example`, lines 583–588)
with $I_U = \{0, 1, 3, 5\}$ ($a_1, a_2, a_4, a_6$) and $I_K = \{2, 4, 6\}$ ($a_3, a_5, a_7$)
having reference weights $w(a_3) = 3$, $w(a_5) = 5$, and $w(a_7) = 7$. -/
noncomputable def exampleHRE : HREInstance 7 where
  pc := examplePC
  isRef := {2, 4, 6}
  refWeight i := if i.1 = 2 then 3 else if i.1 = 4 then 5 else 7
  refWeight_pos _ := by split_ifs <;> norm_num

@[simp]
theorem exampleHRE_pc : exampleHRE.pc = examplePC := rfl

@[simp]
theorem exampleHRE_isRef : exampleHRE.isRef = {2, 4, 6} := rfl

/-- Exact upper-triangular observation set $O_<(C)$ of `exampleHRE` (lines 604–605, 0-indexed). -/
theorem exampleHRE_upperObsPairs_eq :
    exampleHRE.upperObsPairs =
      {(0, 1), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5), (5, 6)} := by
  decide

/-- Number of upper-triangular observations $|O_<(C)| = 11$ in Example 1 (line 605). -/
theorem exampleHRE_upperObsPairs_card : exampleHRE.upperObsPairs.card = 11 := by
  decide

/-- Residual degrees of freedom $r - k = 11 - 4 = 7$ in Examples 1–3 (line 849). -/
theorem exampleHRE_degreesOfFreedom : exampleHRE.degreesOfFreedom = 7 := by
  decide

/-- Order-preserving bijection identifying `Fin 4` with the four non-reference alternatives
$I_U = \{0, 1, 3, 5\}$ ($a_1, a_2, a_4, a_6$) of `exampleHRE`. -/
def exampleNonRefEquiv : Fin 4 ≃ exampleHRE.NonRef where
  toFun
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨5, by decide⟩
  invFun x :=
    if x.1 = 0 then 0 else if x.1 = 1 then 1 else if x.1 = 3 then 2 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩
    fin_cases i <;> simp at hi ⊢ <;> rfl

/-- Explicit $4 \times 4$ normal matrix $L_U$ from Example 1 (lines 672–677). -/
def exampleReducedLaplacianMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = 0 then 4 else if i = 1 then 3 else 5
    else -1

@[simp]
theorem exampleReducedLaplacianMat_apply (i j : Fin 4) :
    exampleReducedLaplacianMat i j =
      if i = j then (if i = 0 then 4 else if i = 1 then 3 else 5) else -1 := rfl

private lemma examplePC_lapMatrix_apply (a b : Fin 7) :
    examplePC.lapMatrix a b =
      if a = b then ((examplePC.comparisonGraph).degree a : ℝ)
      else if (examplePC.comparisonGraph).Adj a b then -1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [examplePC.lapMatrix_diag]
  · simp [hab, examplePC.lapMatrix_offDiag hab]

/-- Exact equality between `exampleHRE.reducedLaplacian` (reindexed by `exampleNonRefEquiv`) and
the $4 \times 4$ matrix $L_U$ of Example 1 (lines 672–677). -/
theorem exampleHRE_reducedLaplacian_eq :
    exampleHRE.reducedLaplacian.submatrix exampleNonRefEquiv exampleNonRefEquiv =
      exampleReducedLaplacianMat := by
  rw [exampleHRE.reducedLaplacian_eq_submatrix_lapMatrix examplePC_isReciprocal]
  ext i j
  rw [submatrix_apply, submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [exampleHRE_pc, exampleNonRefEquiv, Equiv.coe_fn_mk,
      exampleReducedLaplacianMat_apply, examplePC_lapMatrix_apply];
     norm_num;
     norm_cast)

/-- Positive definiteness of $L_U$ in Example 1, proved via reachability to reference alternatives
in $G(C)$ (`reducedLaplacian_posDef_iff_reachable`). -/
theorem exampleHRE_reducedLaplacian_posDef : exampleHRE.reducedLaplacian.PosDef := by
  rw [exampleHRE.reducedLaplacian_posDef_iff_reachable examplePC_isReciprocal]
  have hadj04 : (examplePC.comparisonGraph).Adj 0 4 := by decide
  have hadj10 : (examplePC.comparisonGraph).Adj 1 0 := by decide
  have hadj32 : (examplePC.comparisonGraph).Adj 3 2 := by decide
  have hadj54 : (examplePC.comparisonGraph).Adj 5 4 := by decide
  intro i hi
  fin_cases i
  · exact ⟨4, by decide, hadj04.reachable⟩
  · exact ⟨4, by decide, hadj10.reachable.trans hadj04.reachable⟩
  · simp at hi
  · exact ⟨2, by decide, hadj32.reachable⟩
  · simp at hi
  · exact ⟨4, by decide, hadj54.reachable⟩
  · simp at hi

/-- Explicit $4 \times 4$ rational inverse matrix $L_U^{-1}$ from Example 1 (lines 677–682). -/
noncomputable def exampleInvReducedLaplacianMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 5 / 13 else if j = 1 then 3 / 13 else 2 / 13
    else if i = 1 then
      if j = 0 then 3 / 13 else if j = 1 then 7 / 13 else 5 / 26
    else if i = 2 then
      if j = 0 then 2 / 13 else if j = 1 then 5 / 26 else if j = 2 then 23 / 78 else 5 / 39
    else
      if j = 0 then 2 / 13 else if j = 1 then 5 / 26 else if j = 2 then 5 / 39 else 23 / 78

@[simp]
theorem exampleInvReducedLaplacianMat_apply (i j : Fin 4) :
    exampleInvReducedLaplacianMat i j =
      if i = 0 then
        if j = 0 then 5 / 13 else if j = 1 then 3 / 13 else 2 / 13
      else if i = 1 then
        if j = 0 then 3 / 13 else if j = 1 then 7 / 13 else 5 / 26
      else if i = 2 then
        if j = 0 then 2 / 13 else if j = 1 then 5 / 26 else if j = 2 then 23 / 78 else 5 / 39
      else
        if j = 0 then 2 / 13 else if j = 1 then 5 / 26 else if j = 2 then 5 / 39 else 23 / 78 :=
  rfl

private lemma exampleReducedLaplacianMat_mul_inv :
    exampleReducedLaplacianMat * exampleInvReducedLaplacianMat = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Exact rational inverse $L_U^{-1}$ of the reduced Laplacian in Example 1 (lines 677–682). -/
theorem exampleHRE_inv_reducedLaplacian_eq :
    exampleHRE.reducedLaplacian⁻¹.submatrix exampleNonRefEquiv exampleNonRefEquiv =
      exampleInvReducedLaplacianMat := by
  let M : Matrix exampleHRE.NonRef exampleHRE.NonRef ℝ :=
    exampleInvReducedLaplacianMat.submatrix exampleNonRefEquiv.symm exampleNonRefEquiv.symm
  have hmul : exampleHRE.reducedLaplacian * M = 1 := by
    ext a b
    obtain ⟨i, rfl⟩ := exampleNonRefEquiv.surjective a
    obtain ⟨j, rfl⟩ := exampleNonRefEquiv.surjective b
    rw [Matrix.mul_apply, ← exampleNonRefEquiv.sum_comp]
    have hentry : ∀ k : Fin 4,
        exampleHRE.reducedLaplacian (exampleNonRefEquiv i) (exampleNonRefEquiv k) *
          M (exampleNonRefEquiv k) (exampleNonRefEquiv j) =
        exampleReducedLaplacianMat i k * exampleInvReducedLaplacianMat k j := fun k ↦ by
      have hL := congr_fun (congr_fun exampleHRE_reducedLaplacian_eq i) k
      simp only [submatrix_apply] at hL
      simp only [M, submatrix_apply, Equiv.symm_apply_apply, hL]
    simp_rw [hentry]
    have hprod := congr_fun (congr_fun exampleReducedLaplacianMat_mul_inv i) j
    rw [Matrix.mul_apply] at hprod
    rw [hprod]
    simp [Matrix.one_apply]
  have hinv : exampleHRE.reducedLaplacian⁻¹ = M := by
    calc
      exampleHRE.reducedLaplacian⁻¹
        = exampleHRE.reducedLaplacian⁻¹ * (exampleHRE.reducedLaplacian * M) := by
            rw [hmul, Matrix.mul_one]
      _ = (exampleHRE.reducedLaplacian⁻¹ * exampleHRE.reducedLaplacian) * M := by
            rw [Matrix.mul_assoc]
      _ = M := by
            rw [nonsing_inv_mul _
              ((Matrix.isUnit_iff_isUnit_det _).mp exampleHRE_reducedLaplacian_posDef.isUnit),
              Matrix.one_mul]
  ext i j
  rw [submatrix_apply, hinv]
  simp [M]

/-- Counterexample to the prose statement at line 321 (`sec:Preliminaries`) claiming that the
diagonal entry $l_{ii}$ of $L(C)$ equals "the number of defined comparisons plus $1$ in the $i$-th
row of matrix $C$": on `examplePC`, `examplePC.lapMatrix 0 0 = 4` (matching $(L_U)_{1,1} = 4$ in
Example 1), whereas row `0` has `5` defined entries (`5 + 1 = 6 ≠ 4`) and `4` off-diagonal defined
entries (`4 + 1 = 5 ≠ 4`). -/
theorem examplePC_lapMatrix_diag_counterexample :
    examplePC.lapMatrix 0 0 = 4 ∧
    (Finset.univ.filter fun j : Fin 7 ↦ examplePC.isDefined 0 j).card + 1 ≠ 4 ∧
    (Finset.univ.filter fun j : Fin 7 ↦ j ≠ 0 ∧ examplePC.isDefined 0 j).card + 1 ≠ 4 := by
  refine ⟨?_, by decide, by decide⟩
  rw [examplePC.lapMatrix_diag]
  norm_cast

/-! ### Section 4.3: Worked Difference Covariance Matrix (`exa:example-third-take`) -/

/-- Explicit $2 \times 2$ rational difference covariance matrix $\Sigma_\delta$ for the triple
$(a_1, a_2, a_4)$ from Example 3 (lines 1144–1147). -/
noncomputable def exampleTripleSigmaDeltaMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 then (if s = 0 then 6 / 13 else -7 / 26)
    else (if s = 0 then -7 / 26 else 35 / 78)

@[simp]
theorem exampleTripleSigmaDeltaMat_apply (r s : Fin 2) :
    exampleTripleSigmaDeltaMat r s =
      if r = 0 then (if s = 0 then 6 / 13 else -7 / 26)
      else (if s = 0 then -7 / 26 else 35 / 78) := rfl

private lemma exampleHRE_inv_entry (i j : Fin 4) :
    exampleHRE.reducedLaplacian⁻¹ (exampleNonRefEquiv i) (exampleNonRefEquiv j) =
      exampleInvReducedLaplacianMat i j := by
  have h := congr_fun (congr_fun exampleHRE_inv_reducedLaplacian_eq i) j
  simpa only [submatrix_apply] using h

/-- Exact difference covariance matrix $\Sigma_\delta = A L_U^{-1} A^\top$ for the non-reference
triple $(a_1, a_2, a_4)$ (0-indexed `0, 1, 3`) in Example 3 (lines 1144–1147). -/
theorem exampleHRE_tripleSigmaDelta_eq :
    exampleHRE.tripleSigmaDelta
        (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2) =
      exampleTripleSigmaDeltaMat := by
  obtain ⟨h00, h11, h01⟩ :=
    exampleHRE.tripleSigmaDelta_entries exampleHRE_reducedLaplacian_posDef
      (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2)
  have hsymm :
      exampleHRE.tripleSigmaDelta
          (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2) 1 0 =
        exampleHRE.tripleSigmaDelta
          (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2) 0 1 := by
    simp only [HREInstance.tripleSigmaDelta_def, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hVsymm :
        exampleHRE.reducedLaplacian⁻¹ a b = exampleHRE.reducedLaplacian⁻¹ b a := by
      simpa [star_trivial] using exampleHRE_reducedLaplacian_posDef.inv.isHermitian.apply b a
    rw [hVsymm]
    ring
  have hf0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  ext r s
  fin_cases r <;> fin_cases s <;> dsimp only <;> simp only [hf0, hf1]
  · rw [h00, exampleHRE_inv_entry 1 1, exampleHRE_inv_entry 0 0, exampleHRE_inv_entry 0 1]
    simp; norm_num
  · rw [h01, exampleHRE_inv_entry 1 2, exampleHRE_inv_entry 1 1, exampleHRE_inv_entry 0 2,
      exampleHRE_inv_entry 0 1]
    simp; norm_num
  · rw [hsymm, h01, exampleHRE_inv_entry 1 2, exampleHRE_inv_entry 1 1, exampleHRE_inv_entry 0 2,
      exampleHRE_inv_entry 0 1]
    simp; norm_num
  · rw [h11, exampleHRE_inv_entry 2 2, exampleHRE_inv_entry 1 1, exampleHRE_inv_entry 2 1]
    simp; norm_num

/-- Exact squared correlation $\rho^2 = 7 / 20$ ($\rho = -\sqrt{7 / 20} \approx -0.5916$) for the
triple $(a_1, a_2, a_4)$ in Example 3 (line 1155). -/
theorem exampleHRE_tripleCorrelation_sq :
    (exampleHRE.tripleCorrelation
      (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2)) ^ 2 = 7 / 20 := by
  have hS00 :
      exampleHRE.tripleSigmaDelta
        (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2) 0 0 = 6 / 13 := by
    rw [exampleHRE_tripleSigmaDelta_eq]; simp
  have hS11 :
      exampleHRE.tripleSigmaDelta
        (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2) 1 1 = 35 / 78 := by
    rw [exampleHRE_tripleSigmaDelta_eq]; simp
  have hS01 :
      exampleHRE.tripleSigmaDelta
        (exampleNonRefEquiv 0) (exampleNonRefEquiv 1) (exampleNonRefEquiv 2) 0 1 = -7 / 26 := by
    rw [exampleHRE_tripleSigmaDelta_eq]; simp
  rw [HREInstance.tripleCorrelation_def, hS00, hS11, hS01, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Section 5.2: Worked Tie-Clustering Execution (Example 4, lines 1375–1423) -/

/-- Sorted alternative permutation $(a_1, a_2, a_3, a_4, a_6, a_5, a_7)$ (0-indexed
`(0, 1, 2, 3, 5, 4, 6)`) from Example 4 (lines 1378–1392). -/
def example4SortedRank : Fin 7 ≃ Fin 7 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 4 => 5
    | 5 => 4
    | 6 => 6
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 4 => 5
    | 5 => 4
    | 6 => 6
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Pairwise order probability entries from matrix $\mathcal{P}$ in Example 4 (lines 1341–1349)
needed for the tie-clustering trace at $\delta = 0.75$. -/
noncomputable def example4OrderProb (i j : Fin 7) : ℝ :=
  if i = 0 ∧ j = 1 then 9946 / 10000
  else if i = 1 ∧ j = 2 then 6877 / 10000
  else if i = 2 ∧ j = 3 then 7705 / 10000
  else if i = 3 ∧ j = 5 then 7416 / 10000
  else if i = 3 ∧ j = 4 then 8108 / 10000
  else if i = 5 ∧ j = 4 then 5818 / 10000
  else if i = 4 ∧ j = 6 then 1
  else 1

/-- Normalized priority weight vector $w = (0.0256, 0.092, 0.112, 0.142, 0.187, 0.176, 0.263)$
from eq. (10) (line 738), ordered ascendingly by `example4SortedRank`. -/
noncomputable def example4Weights (i : Fin 7) : ℝ :=
  match i with
  | 0 => 256 / 10000
  | 1 => 92 / 1000
  | 2 => 112 / 1000
  | 3 => 142 / 1000
  | 4 => 187 / 1000
  | 5 => 176 / 1000
  | 6 => 263 / 1000

theorem example4_isSortedRanking :
    IsSortedRanking example4Weights example4SortedRank := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [example4Weights, example4SortedRank] <;> norm_num

private def example4AdjNum : Fin 6 → ℕ
  | 0 => 9946
  | 1 => 6877
  | 2 => 7705
  | 3 => 7416
  | 4 => 5818
  | 5 => 10000

private theorem example4OrderProb_adj (k : Fin 6) :
    example4OrderProb (example4SortedRank ⟨k.1, by omega⟩)
      (example4SortedRank ⟨k.1 + 1, by omega⟩) = (example4AdjNum k : ℝ) / 10000 := by
  fin_cases k <;> simp [example4OrderProb, example4SortedRank, example4AdjNum]

/-- Exact execution of Algorithm 1 (`tieCluster`) on Example 4 at threshold $\delta = 0.75$
(lines 1393–1407): merges $\{a_6, a_5\}$ (`{5, 4}`) and $\{a_2, a_3\}$ (`{1, 2}`), while refusing
to merge $\{a_4\}$ (`{3}`) with $\{a_6, a_5\}$ because $P(a_4 \prec a_5) = 0.8108 \ge 0.75$. -/
theorem example4_tieCluster_eq :
    tieCluster example4OrderProb example4SortedRank (3 / 4) =
      [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
  let r : Fin 6 → Fin 6 → Prop := fun k₁ k₂ ↦
    example4OrderProb (example4SortedRank ⟨k₁.1, by omega⟩)
        (example4SortedRank ⟨k₁.1 + 1, by omega⟩) ≤
      example4OrderProb (example4SortedRank ⟨k₂.1, by omega⟩)
        (example4SortedRank ⟨k₂.1 + 1, by omega⟩)
  have hr_iff : ∀ k₁ k₂ : Fin 6, r k₁ k₂ ↔ example4AdjNum k₁ ≤ example4AdjNum k₂ := by
    intro k₁ k₂
    simp only [r, example4OrderProb_adj]
    constructor
    · intro h
      have h' : (example4AdjNum k₁ : ℝ) ≤ (example4AdjNum k₂ : ℝ) := by linarith
      exact Nat.cast_le.mp h'
    · intro h
      have h' : (example4AdjNum k₁ : ℝ) ≤ (example4AdjNum k₂ : ℝ) := Nat.cast_le.mpr h
      linarith
  have hsort :
      sortedAdjPairs example4OrderProb example4SortedRank =
        [(4 : Fin 6), 1, 3, 2, 0, 5] := by
    refine List.Perm.eq_of_pairwise (le := r) ?_
      (sortedAdjPairs_sorted example4OrderProb example4SortedRank) ?_ ?_
    · intro a b ha hb hab hba
      clear ha hb
      simp only [hr_iff, example4AdjNum] at hab hba
      revert a b hab hba
      decide
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, hr_iff, example4AdjNum]
      decide
    · have hperm1 : (sortedAdjPairs example4OrderProb example4SortedRank).Perm (List.finRange 6) :=
        @List.perm_insertionSort (Fin 6) _ (Classical.decRel _) (List.finRange 6)
      have hperm2 : (List.finRange 6).Perm [(4 : Fin 6), 1, 3, 2, 0, 5] := by decide
      exact hperm1.trans hperm2
  have hmerge_step : ∀ (Q : List (Finset (Fin 7))) (k : Fin 6) (B₁ B₂ : Finset (Fin 7)),
      Q.find? (fun B ↦ decide
        (example4SortedRank ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 7 1)⟩ ∈ B)) = some B₁ →
      Q.find? (fun B ↦ decide
        (example4SortedRank ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ ∈ B)) = some B₂ →
      (B₁ ≠ B₂ ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, example4OrderProb a b < 3 / 4) →
      tieClusterStep example4OrderProb example4SortedRank (3 / 4) Q k =
        (B₁ ∪ B₂) :: Q.filter fun B ↦ decide (B ≠ B₁ ∧ B ≠ B₂) := by
    intro Q k B₁ B₂ hf1 hf2 hok
    rw [tieClusterStep_def]
    dsimp only
    rw [hf1, hf2]
    dsimp only
    split_ifs
    rfl
  have hnoop_step : ∀ (Q : List (Finset (Fin 7))) (k : Fin 6) (B₁ B₂ : Finset (Fin 7)),
      Q.find? (fun B ↦ decide
        (example4SortedRank ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le 7 1)⟩ ∈ B)) = some B₁ →
      Q.find? (fun B ↦ decide
        (example4SortedRank ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ ∈ B)) = some B₂ →
      ¬ (B₁ ≠ B₂ ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, example4OrderProb a b < 3 / 4) →
      tieClusterStep example4OrderProb example4SortedRank (3 / 4) Q k = Q := by
    intro Q k B₁ B₂ hf1 hf2 hno
    rw [tieClusterStep_def]
    dsimp only
    rw [hf1, hf2]
    dsimp only
    split_ifs
    rfl
  have hstep4 :
      tieClusterStep example4OrderProb example4SortedRank (3 / 4)
        (initClusters example4SortedRank) (4 : Fin 6) =
        [{(5 : Fin 7), 4}, {(0 : Fin 7)}, {(1 : Fin 7)}, {(2 : Fin 7)},
          {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    rw [hmerge_step (initClusters example4SortedRank) 4 {(5 : Fin 7)} {(4 : Fin 7)}
      (by decide) (by decide)]
    · decide
    · refine ⟨by decide, ?_⟩
      simp [example4OrderProb]; norm_num
  have hstep1 :
      tieClusterStep example4OrderProb example4SortedRank (3 / 4)
        [{(5 : Fin 7), 4}, {(0 : Fin 7)}, {(1 : Fin 7)}, {(2 : Fin 7)},
          {(3 : Fin 7)}, {(6 : Fin 7)}] (1 : Fin 6) =
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    rw [hmerge_step _ 1 {(1 : Fin 7)} {(2 : Fin 7)} (by decide) (by decide)]
    · decide
    · refine ⟨by decide, ?_⟩
      simp [example4OrderProb]; norm_num
  have hstep3 :
      tieClusterStep example4OrderProb example4SortedRank (3 / 4)
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}]
        (3 : Fin 6) =
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    refine hnoop_step _ 3 {(3 : Fin 7)} {(5 : Fin 7), 4} (by decide) (by decide) ?_
    rintro ⟨_, hbad⟩
    have hle := hbad 3 (by simp) 4 (by simp)
    simp [example4OrderProb] at hle
    norm_num at hle
  have hstep2 :
      tieClusterStep example4OrderProb example4SortedRank (3 / 4)
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}]
        (2 : Fin 6) =
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    refine hnoop_step _ 2 {(1 : Fin 7), 2} {(3 : Fin 7)} (by decide) (by decide) ?_
    rintro ⟨_, hbad⟩
    have hle := hbad 2 (by simp) 3 (by simp)
    simp [example4OrderProb] at hle
    norm_num at hle
  have hstep5 :
      tieClusterStep example4OrderProb example4SortedRank (3 / 4)
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}]
        (5 : Fin 6) =
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    refine hnoop_step _ 5 {(5 : Fin 7), 4} {(6 : Fin 7)} (by decide) (by decide) ?_
    rintro ⟨_, hbad⟩
    have hle := hbad 4 (by simp) 6 (by simp)
    simp [example4OrderProb] at hle
    norm_num at hle
  have hstep0 :
      tieClusterStep example4OrderProb example4SortedRank (3 / 4)
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}]
        (0 : Fin 6) =
        [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    refine hnoop_step _ 0 {(0 : Fin 7)} {(1 : Fin 7), 2} (by decide) (by decide) ?_
    rintro ⟨_, hbad⟩
    have hle := hbad 0 (by simp) 1 (by simp)
    simp [example4OrderProb] at hle
    norm_num at hle
  rw [tieCluster_def, hsort, List.foldl_cons, hstep4, List.foldl_cons, hstep1, List.foldl_cons,
    hstep3, List.foldl_cons, hstep2, List.foldl_cons, hstep0, List.foldl_cons, hstep5,
    List.foldl_nil]

/-- Cluster-averaged weights in Example 4 (lines 1412–1418): $\{a_2, a_3\}$ average to `0.102`,
$\{a_5, a_6\}$ average to `0.1815`, and singleton clusters `{0}, {3}, {6}` remain unchanged. -/
theorem example4_tieClusterWeights :
    let Q := tieCluster example4OrderProb example4SortedRank (3 / 4)
    tieClusterWeights Q example4Weights 1 = 102 / 1000 ∧
    tieClusterWeights Q example4Weights 2 = 102 / 1000 ∧
    tieClusterWeights Q example4Weights 4 = 1815 / 10000 ∧
    tieClusterWeights Q example4Weights 5 = 1815 / 10000 := by
  dsimp only
  rw [example4_tieCluster_eq]
  have hQ : IsFinsetPartition 7
      [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    rw [example4_tieCluster_eq.symm]
    exact tieCluster_isFinsetPartition _ _ _
  have h12_mem : ({(1 : Fin 7), 2} : Finset (Fin 7)) ∈
      [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    simp
  have h54_mem : ({(5 : Fin 7), 4} : Finset (Fin 7)) ∈
      [{(1 : Fin 7), 2}, {(5 : Fin 7), 4}, {(0 : Fin 7)}, {(3 : Fin 7)}, {(6 : Fin 7)}] := by
    simp
  have h1_mem : (1 : Fin 7) ∈ ({(1 : Fin 7), 2} : Finset (Fin 7)) := by decide
  have h2_mem : (2 : Fin 7) ∈ ({(1 : Fin 7), 2} : Finset (Fin 7)) := by decide
  have h4_mem : (4 : Fin 7) ∈ ({(5 : Fin 7), 4} : Finset (Fin 7)) := by decide
  have h5_mem : (5 : Fin 7) ∈ ({(5 : Fin 7), 4} : Finset (Fin 7)) := by decide
  rw [tieClusterWeights_eq_of_block hQ example4Weights h12_mem h1_mem,
    tieClusterWeights_eq_of_block hQ example4Weights h12_mem h2_mem,
    tieClusterWeights_eq_of_block hQ example4Weights h54_mem h4_mem,
    tieClusterWeights_eq_of_block hQ example4Weights h54_mem h5_mem]
  have hc12 : ({(1 : Fin 7), 2} : Finset (Fin 7)).card = 2 := by decide
  have hc54 : ({(5 : Fin 7), 4} : Finset (Fin 7)).card = 2 := by decide
  have hs12 : ∑ j ∈ ({(1 : Fin 7), 2} : Finset (Fin 7)), example4Weights j =
      92 / 1000 + 112 / 1000 := by
    rw [Finset.sum_pair (by decide)]
    simp [example4Weights]
  have hs54 : ∑ j ∈ ({(5 : Fin 7), 4} : Finset (Fin 7)), example4Weights j =
      176 / 1000 + 187 / 1000 := by
    rw [Finset.sum_pair (by decide)]
    simp [example4Weights]
  rw [hc12, hc54, hs12, hs54]
  norm_num

/-! ### Section 6: Multi-Expert Union-Graph Invertibility Construction -/

/-- Entry function for Expert 0 on `Fin 3`: compares only non-reference alternatives `0` and `1`
($c^{(0)}_{01} = 2$), leaving the reference alternative `2` disconnected. -/
noncomputable def twoExpertEntry0 (i j : Fin 3) : Option ℝ :=
  if i = j then some 1
  else if i = 0 ∧ j = 1 then some 2
  else if i = 1 ∧ j = 0 then some (1 / 2)
  else none

/-- Entry function for Expert 1 on `Fin 3`: compares only `1` with reference `2`
($c^{(1)}_{12} = 3$), leaving non-reference alternative `0` isolated. -/
noncomputable def twoExpertEntry1 (i j : Fin 3) : Option ℝ :=
  if i = j then some 1
  else if i = 1 ∧ j = 2 then some 3
  else if i = 2 ∧ j = 1 then some (1 / 3)
  else none

/-- Expert 0's $3 \times 3$ incomplete reciprocal pairwise comparison matrix $C^{(0)}$. -/
noncomputable def twoExpertPC0 : PCMatrix 3 where
  entry := twoExpertEntry0
  pos i j x hx := by
    fin_cases i <;> fin_cases j <;> (dsimp only [twoExpertEntry0] at hx; norm_num at hx)
    all_goals subst hx; norm_num

/-- Expert 1's $3 \times 3$ incomplete reciprocal pairwise comparison matrix $C^{(1)}$. -/
noncomputable def twoExpertPC1 : PCMatrix 3 where
  entry := twoExpertEntry1
  pos i j x hx := by
    fin_cases i <;> fin_cases j <;> (dsimp only [twoExpertEntry1] at hx; norm_num at hx)
    all_goals subst hx; norm_num

@[simp]
theorem twoExpertPC0_entry (i j : Fin 3) : twoExpertPC0.entry i j = twoExpertEntry0 i j := rfl

@[simp]
theorem twoExpertPC1_entry (i j : Fin 3) : twoExpertPC1.entry i j = twoExpertEntry1 i j := rfl

theorem twoExpertPC0_isReciprocal : twoExpertPC0.IsReciprocal := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp only [twoExpertPC0_entry, twoExpertEntry0]; norm_num)

theorem twoExpertPC1_isReciprocal : twoExpertPC1.IsReciprocal := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp only [twoExpertPC1_entry, twoExpertEntry1]; norm_num)

/-- Two-expert HRE problem on `3` alternatives (`0, 1` non-reference, `2` reference with weight `1`)
illustrating Section 6 (lines 1476–1482): neither individual expert connects all non-reference
alternatives to the reference set, but their union graph $G^\star$ does. -/
noncomputable def twoExpertExample : MultiExpertHRE 3 2 where
  pc s := if s = 0 then twoExpertPC0 else twoExpertPC1
  isRef := {2}
  refWeight _ := 1
  refWeight_pos _ := zero_lt_one

@[simp]
theorem twoExpertExample_pc_zero : twoExpertExample.pc 0 = twoExpertPC0 := rfl

@[simp]
theorem twoExpertExample_pc_one : twoExpertExample.pc 1 = twoExpertPC1 := rfl

@[simp]
theorem twoExpertExample_isRef : twoExpertExample.isRef = {2} := rfl

/-- Expert 0's reduced Laplacian $(X_U^{(0)})^\top X_U^{(0)}$ is NOT positive definite because
neither `0` nor `1` has a path to reference `2` in $G(C^{(0)})$. -/
theorem twoExpertExample_expert0_not_posDef :
    ¬ (twoExpertExample.expertHRE 0).reducedLaplacian.PosDef := by
  rw [(twoExpertExample.expertHRE 0).reducedLaplacian_posDef_iff_reachable
    twoExpertPC0_isReciprocal]
  push Not
  refine ⟨0, by decide, ?_⟩
  intro j hj hr
  change j ∈ twoExpertExample.isRef at hj
  simp only [twoExpertExample_isRef, Finset.mem_singleton] at hj
  subst hj
  have hstay :
      ∀ a b : Fin 3, (twoExpertPC0.comparisonGraph).Reachable a b → a ≠ 2 → b ≠ 2 := by
    intro a b hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact fun ha ↦ ha
    | @cons u v w hadj _ ih =>
      intro ha
      have hv2 : v ≠ 2 := by
        fin_cases u <;> fin_cases v <;> revert hadj ha <;> decide
      exact ih hv2
  exact hstay 0 2 hr (by decide) rfl

/-- Expert 1's reduced Laplacian $(X_U^{(1)})^\top X_U^{(1)}$ is NOT positive definite because
non-reference alternative `0` is isolated in $G(C^{(1)})$. -/
theorem twoExpertExample_expert1_not_posDef :
    ¬ (twoExpertExample.expertHRE 1).reducedLaplacian.PosDef := by
  rw [(twoExpertExample.expertHRE 1).reducedLaplacian_posDef_iff_reachable
    twoExpertPC1_isReciprocal]
  push Not
  refine ⟨0, by decide, ?_⟩
  intro j hj hr
  change j ∈ twoExpertExample.isRef at hj
  simp only [twoExpertExample_isRef, Finset.mem_singleton] at hj
  subst hj
  have hstay :
      ∀ a b : Fin 3, (twoExpertPC1.comparisonGraph).Reachable a b → a = 0 → b = 0 := by
    intro a b hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact fun ha ↦ ha
    | @cons u v w hadj _ ih =>
      intro ha
      have hbad : False := by
        fin_cases u <;> fin_cases v <;> revert hadj ha <;> decide
      exact hbad.elim
  exact absurd (hstay 0 2 hr rfl) (by decide)

/-- Despite both individual experts having singular reduced Laplacians, the aggregated multi-expert
normal matrix $L_U = \sum_{s=0}^1 (X_U^{(s)})^\top X_U^{(s)}$ IS positive definite because the
union graph $G^\star = G(C^{(0)}) \sqcup G(C^{(1)})$ connects `0 — 1 — 2` (lines 1476–1482). -/
theorem twoExpertExample_aggregatedLaplacian_posDef :
    twoExpertExample.aggregatedLaplacian.PosDef := by
  have hrec : ∀ s : Fin 2, (twoExpertExample.pc s).IsReciprocal := by
    intro s; fin_cases s <;> [exact twoExpertPC0_isReciprocal; exact twoExpertPC1_isReciprocal]
  rw [twoExpertExample.aggregatedLaplacian_posDef_iff_union_reachable hrec]
  have hadj01 : twoExpertExample.unionComparisonGraph.Adj 0 1 :=
    (twoExpertExample.unionComparisonGraph_adj_iff 0 1).mpr ⟨0, by decide⟩
  have hadj12 : twoExpertExample.unionComparisonGraph.Adj 1 2 :=
    (twoExpertExample.unionComparisonGraph_adj_iff 1 2).mpr ⟨1, by decide⟩
  intro i hi
  fin_cases i
  · exact ⟨2, by decide, hadj01.reachable.trans hadj12.reachable⟩
  · exact ⟨2, by decide, hadj12.reachable⟩
  · simp at hi

end Papers.arxiv_2607_10038
