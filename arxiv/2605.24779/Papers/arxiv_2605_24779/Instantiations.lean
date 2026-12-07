module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Complement Submodular
   Information Measures for Balanced and Robust Data Selection", arXiv:2605.24779 (v1),
   https://arxiv.org/abs/2605.24779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubmodularObjectives
public import Papers.arxiv_2605_24779.Framework
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.LogDetSubmodular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instantiations of Complement Submodular Information (CSI) Objectives

Exact closed-form identities and symmetric submodularity proofs for all six CSI instantiations
from Section 4 (Table 1) and Appendix A.5--A.6 of Rishabh Iyer,
*Complement Submodular Information Measures for Balanced and Robust Data Selection*
(`arXiv:2605.24779v1`):

1. **Facility Location Complement Information (`flci`, Section 4.1 & Appendix A.5)**:
   $\mathrm{FLCI}(A) = \sum_{i \in V} \min\left(\max_{j \in A} s_{ij},\,
   \max_{j \in V \setminus A} s_{ij}\right)$ for $s_{ij} \ge 0$.
2. **Graph Cut Complement Information (`gcci`, Section 4.2)**:
   $\mathrm{GCCI}(A) = \lambda \left(\sum_{i \in A, j \in V \setminus A} s_{ij} +
   \sum_{i \in V \setminus A, j \in A} s_{ij}\right)$, specializing to
   $2\lambda \sum_{i \in A, j \in V \setminus A} s_{ij}$ for symmetric $s$ and to
   $\sum_{i \in A, j \in V \setminus A} s_{ij}$ when $\lambda = 1/2$.
3. **LogDet Complement Information (`logDetCI`, Section 4.3)**:
   $\mathrm{LogDetCI}(A) = \log\det(S_A) + \log\det(S_{V \setminus A}) - \log\det(S_V)$,
   which is symmetric submodular when $S$ is positive definite.
4. **Probabilistic Set Cover Complement Information (`pscci`, Section 4.4)**:
   $\mathrm{PSCCI}(A) = \sum_{i \in V} \left(1 - \prod_{j \in A}(1 - p_{ij})\right)
   \left(1 - \prod_{j \in V \setminus A}(1 - p_{ij})\right)$, and its binary specialization
   to Set Cover Complement Information.
5. **Saturated Coverage Complement Information (`scci`, Section 4.5 & Appendix A.6)**:
   $\mathrm{SCCI}(A) = \sum_{i \in V} \min\left\{a_i,\, b_i,\, \alpha,\,
   (a_i + b_i - \alpha)_+\right\}$ where $a_i = \sum_{j \in A} s_{ij}$ and
   $b_i = \sum_{j \in V \setminus A} s_{ij}$.
6. **Feature-Based Complement Information (`fbci`, Section 4.5)**:
   $\mathrm{FBCI}(A) = f_{\mathrm{FB}}(A) + f_{\mathrm{FB}}(V \setminus A) - f_{\mathrm{FB}}(V)$.

## Main declarations

* `Papers.arxiv_2605_24779.flci`, `Papers.arxiv_2605_24779.flci_eq_sum_min`,
  `Papers.arxiv_2605_24779.flci_isSymmSubmodular`.
* `Papers.arxiv_2605_24779.gcci`, `Papers.arxiv_2605_24779.gcci_eq_lam_mul`,
  `Papers.arxiv_2605_24779.gcci_eq_two_mul_lam_of_symm`,
  `Papers.arxiv_2605_24779.gcci_eq_cut_of_symm_half`,
  `Papers.arxiv_2605_24779.gcci_isSymmSubmodular`,
  `Papers.arxiv_2605_24779.exists_gcci_scale_witness`.
* `Papers.arxiv_2605_24779.logDetCI`, `Papers.arxiv_2605_24779.logDetCI_eq`,
  `Papers.arxiv_2605_24779.logDetCI_isSymmSubmodular`.
* `Papers.arxiv_2605_24779.pscci`, `Papers.arxiv_2605_24779.pscci_eq_sum_prod`,
  `Papers.arxiv_2605_24779.pscci_isSymmSubmodular`,
  `Papers.arxiv_2605_24779.setCoverCI_eq_card_both`.
* `Papers.arxiv_2605_24779.scci`, `Papers.arxiv_2605_24779.scci_eq_sum_min`,
  `Papers.arxiv_2605_24779.scci_isSymmSubmodular`.
* `Papers.arxiv_2605_24779.fbci`, `Papers.arxiv_2605_24779.fbci_eq`,
  `Papers.arxiv_2605_24779.fbci_isSymmSubmodular`.
-/

public section

namespace Papers.arxiv_2605_24779

section Instantiations

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### 1. Facility Location Complement Information (FLCI, Section 4.1 & Appendix A.5) -/

/-- Facility Location Complement Information (FLCI) induced by pairwise similarities `s`
(Section 4.1). -/
@[expose] noncomputable def flci (s : E → E → ℝ) (A : Finset E) : ℝ :=
  csi (Optimization.facilityLocation s) A

/-- Definitional expansion of `flci`. -/
theorem flci_def (s : E → E → ℝ) (A : Finset E) :
    flci s A = csi (Optimization.facilityLocation s) A := rfl

private lemma sup'_or_zero_union_compl {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j) (i : E)
    (A : Finset E) :
    max (if h : A.Nonempty then A.sup' h (s i) else 0)
        (if h : (Finset.univ \ A).Nonempty then (Finset.univ \ A).sup' h (s i) else 0) =
      if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h (s i) else 0 := by
  by_cases hA : A.Nonempty
  · by_cases hAc : (Finset.univ \ A).Nonempty
    · have huniv : (Finset.univ : Finset E).Nonempty := hA.mono (Finset.subset_univ A)
      simp only [hA, hAc, huniv, ↓reduceDIte]
      have heq : A ∪ (Finset.univ \ A) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ A)
      have hsup := Finset.sup'_union hA hAc (s i)
      simpa [heq] using hsup.symm
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hAc
      have hA_eq : A = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ A) hAc
      have h0 :
          0 ≤ if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h (s i) else 0 := by
        obtain ⟨j, _⟩ := hA
        have huniv : (Finset.univ : Finset E).Nonempty := ⟨j, Finset.mem_univ j⟩
        simp only [huniv, ↓reduceDIte]
        exact (hs i j).trans (Finset.le_sup' (s i) (Finset.mem_univ j))
      rw [hA_eq, Finset.sdiff_self]
      simp [max_eq_left h0]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    by_cases huniv : (Finset.univ : Finset E).Nonempty
    · have h0 : 0 ≤ Finset.univ.sup' huniv (s i) := by
        obtain ⟨j, _⟩ := huniv
        exact (hs i j).trans (Finset.le_sup' (s i) (Finset.mem_univ j))
      simp [huniv, max_eq_right h0]
    · simp [huniv]

/-- **Section 4.1 Eq. (1) & Appendix A.5**: for nonnegative similarities $s_{ij} \ge 0$,
$$\mathrm{FLCI}(A) = \sum_{i \in V} \min\left(\max_{j \in A} s_{ij},\;
\max_{j \in V \setminus A} s_{ij}\right).$$ -/
theorem flci_eq_sum_min {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j) (A : Finset E) :
    flci s A =
      ∑ i : E, min (if h : A.Nonempty then A.sup' h (s i) else 0)
        (if h : (Finset.univ \ A).Nonempty then (Finset.univ \ A).sup' h (s i) else 0) := by
  rw [flci_def, csi_eq_sub_univ, Optimization.facilityLocation_def,
    Optimization.facilityLocation_def, Optimization.facilityLocation_def,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let x := if h : A.Nonempty then A.sup' h (s i) else 0
  let y := if h : (Finset.univ \ A).Nonempty then (Finset.univ \ A).sup' h (s i) else 0
  have hmax : max x y =
      if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h (s i) else 0 :=
    sup'_or_zero_union_compl hs i A
  have hmm := max_add_min x y
  dsimp only [x, y] at hmax hmm
  linarith

/-- For nonnegative similarities `s`, `flci s` is symmetric and submodular. -/
theorem flci_isSymmSubmodular {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j) :
    TauCeti.IsSymmSubmodular (flci s) :=
  csi_isSymmSubmodular (Optimization.isPolymatroidFn_facilityLocation hs).submodular

/-! ### 2. Graph Cut Complement Information (GCCI, Section 4.2) -/

/-- Graph Cut Complement Information (GCCI) induced by pairwise weights `s` and parameter `lam`
(Section 4.2). -/
@[expose] def gcci (s : E → E → ℝ) (lam : ℝ) (A : Finset E) : ℝ :=
  csi (Optimization.graphCut s lam) A

/-- Definitional expansion of `gcci`. -/
theorem gcci_def (s : E → E → ℝ) (lam : ℝ) (A : Finset E) :
    gcci s lam A = csi (Optimization.graphCut s lam) A := rfl

private lemma sum_univ_split_compl (g : E → ℝ) (A : Finset E) :
    ∑ i : E, g i = (∑ i ∈ A, g i) + ∑ i ∈ Finset.univ \ A, g i := by
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]

/-- Exact general identity for `gcci`:
$$\mathrm{GCCI}(A) = \lambda \left(\sum_{i \in A, j \in V \setminus A} s_{ij} +
\sum_{i \in V \setminus A, j \in A} s_{ij}\right).$$ -/
theorem gcci_eq_lam_mul (s : E → E → ℝ) (lam : ℝ) (A : Finset E) :
    gcci s lam A =
      lam * ((∑ i ∈ A, ∑ j ∈ Finset.univ \ A, s i j) +
        (∑ i ∈ Finset.univ \ A, ∑ j ∈ A, s i j)) := by
  rw [gcci_def, csi_eq_sub_univ, Optimization.graphCut_def, Optimization.graphCut_def,
    Optimization.graphCut_def]
  have hlin : (∑ i : E, ∑ j ∈ A, s i j) + (∑ i : E, ∑ j ∈ Finset.univ \ A, s i j) =
      ∑ i : E, ∑ j : E, s i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (sum_univ_split_compl (s i) A).symm
  have hquad_outer : ∑ i : E, ∑ j : E, s i j =
      (∑ i ∈ A, ∑ j : E, s i j) + ∑ i ∈ Finset.univ \ A, ∑ j : E, s i j :=
    sum_univ_split_compl (fun i ↦ ∑ j : E, s i j) A
  have hquad_inA : ∑ i ∈ A, ∑ j : E, s i j =
      (∑ i ∈ A, ∑ j ∈ A, s i j) + ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, s i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_univ_split_compl (s i) A
  have hquad_inAc : ∑ i ∈ Finset.univ \ A, ∑ j : E, s i j =
      (∑ i ∈ Finset.univ \ A, ∑ j ∈ A, s i j) +
        ∑ i ∈ Finset.univ \ A, ∑ j ∈ Finset.univ \ A, s i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_univ_split_compl (s i) A
  rw [hquad_inA, hquad_inAc] at hquad_outer
  linear_combination hlin + lam * hquad_outer

/-- Symmetric-weight specialization of `gcci`:
$$\mathrm{GCCI}(A) = 2\lambda \sum_{i \in A, j \in V \setminus A} s_{ij}.$$ -/
theorem gcci_eq_two_mul_lam_of_symm {s : E → E → ℝ} (hsymm : ∀ i j, s i j = s j i)
    (lam : ℝ) (A : Finset E) :
    gcci s lam A = (2 * lam) * ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, s i j := by
  rw [gcci_eq_lam_mul]
  have hswap : ∑ i ∈ Finset.univ \ A, ∑ j ∈ A, s i j =
      ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, s i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact hsymm j i
  rw [hswap]
  ring

/-- **Section 4.2 Eq. (2)**: when $s_{ij} = s_{ji}$ and $\lambda = 1/2$,
$$\mathrm{GCCI}(A) = \sum_{i \in A, j \in V \setminus A} s_{ij}.$$ -/
theorem gcci_eq_cut_of_symm_half {s : E → E → ℝ} (hsymm : ∀ i j, s i j = s j i)
    (A : Finset E) :
    gcci s (1 / 2) A = ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, s i j := by
  rw [gcci_eq_two_mul_lam_of_symm hsymm (1 / 2) A]
  ring

/-- For nonnegative weights `s` and `lam ≥ 0`, `gcci s lam` is symmetric and submodular. -/
theorem gcci_isSymmSubmodular {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    TauCeti.IsSymmSubmodular (gcci s lam) :=
  csi_isSymmSubmodular (Optimization.isSubmodular_graphCut hs hlam)

/-- Concrete `Fin 2` witness showing that `gcci` carries the factor `2 * lam` when `lam ≠ 1 / 2`
even when `Optimization.graphCut s lam` satisfies Section 3.1's standing polymatroid assumptions
(Section 4.2 normalization discrepancy). -/
theorem exists_gcci_scale_witness :
    ∃ (s : Fin 2 → Fin 2 → ℝ) (lam : ℝ) (A : Finset (Fin 2)),
      (∀ i j, 0 ≤ s i j) ∧ (∀ i j, s i j = s j i) ∧ 0 ≤ lam ∧
        IsPolymatroidFn (Optimization.graphCut s lam) ∧
        gcci s lam A ≠ ∑ i ∈ A, ∑ j ∈ Finset.univ \ A, s i j := by
  let s : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hpoly : IsPolymatroidFn (Optimization.graphCut s (1 / 4 : ℝ)) := by
    refine ⟨Optimization.graphCut_empty s (1 / 4), ?_,
      Optimization.isSubmodular_graphCut (fun _ _ ↦ zero_le_one) (by norm_num)⟩
    have hval : ∀ S : Finset (Fin 2),
        Optimization.graphCut s (1 / 4) S =
          (2 : ℝ) * (S.card : ℝ) - (1 / 4 : ℝ) * (S.card : ℝ) ^ 2 := by
      intro S
      rw [Optimization.graphCut_def]
      simp [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    intro A B hAB
    rw [hval A, hval B]
    have hc : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hAB
    have hB2 : (B.card : ℝ) ≤ 2 := by
      have hcard : B.card ≤ 2 :=
        (Finset.card_le_univ B).trans_eq (by decide : (Finset.univ : Finset (Fin 2)).card = 2)
      exact_mod_cast hcard
    have hA0 : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨s, 1 / 4, {(0 : Fin 2)}, fun _ _ ↦ zero_le_one, fun _ _ ↦ rfl, by norm_num, hpoly, ?_⟩
  rw [gcci_eq_two_mul_lam_of_symm (fun _ _ ↦ rfl) (1 / 4) {(0 : Fin 2)}]
  have hcomp : (Finset.univ \ {(0 : Fin 2)} : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  rw [hcomp]
  norm_num [s]

/-! ### 3. LogDet Complement Information (LogDetCI, Section 4.3) -/

/-- LogDet Complement Information (LogDetCI) induced by a matrix `S : Matrix E E ℝ`
(Section 4.3). -/
@[expose] noncomputable def logDetCI (S : Matrix E E ℝ) (A : Finset E) : ℝ :=
  csi (Optimization.logDetSetFn S) A

/-- Definitional expansion of `logDetCI`. -/
theorem logDetCI_def (S : Matrix E E ℝ) (A : Finset E) :
    logDetCI S A = csi (Optimization.logDetSetFn S) A := rfl

/-- **Section 4.3 Eq. (3)**:
$$\mathrm{LogDetCI}(A) = \log\det(S_A) + \log\det(S_{V \setminus A}) - \log\det(S_V).$$ -/
theorem logDetCI_eq (S : Matrix E E ℝ) (A : Finset E) :
    logDetCI S A =
      Real.log (S.submatrix (fun i : A ↦ i.1) (fun j : A ↦ j.1)).det +
        Real.log (S.submatrix (fun i : (Finset.univ \ A : Finset E) ↦ i.1)
          (fun j : (Finset.univ \ A : Finset E) ↦ j.1)).det -
        Real.log (S.submatrix (fun i : (Finset.univ : Finset E) ↦ i.1)
          (fun j : (Finset.univ : Finset E) ↦ j.1)).det := by
  rw [logDetCI_def, csi_eq_sub_univ, Optimization.logDetSetFn_def,
    Optimization.logDetSetFn_def, Optimization.logDetSetFn_def]

/-- `logDetCI S ∅ = 0`. -/
@[simp]
theorem logDetCI_empty (S : Matrix E E ℝ) :
    logDetCI S ∅ = 0 :=
  csi_empty (Optimization.logDetSetFn_empty S)

/-- `logDetCI S Finset.univ = 0`. -/
@[simp]
theorem logDetCI_univ (S : Matrix E E ℝ) :
    logDetCI S Finset.univ = 0 :=
  csi_univ (Optimization.logDetSetFn_empty S)

omit [Fintype E] in
private lemma logDetSetFn_isSubmodular {S : Matrix E E ℝ} (hS : S.PosDef) :
    TauCeti.IsSubmodular (Optimization.logDetSetFn S) := by
  have heq : Optimization.logDetSetFn S = fun A : Finset E ↦ Real.log (S.principalMinor A) := by
    ext A
    rw [Optimization.logDetSetFn_def, Matrix.principalMinor_def]
  rw [heq]
  exact hS.isSubmodular_log_principalMinor

/-- For any positive-definite matrix `S : Matrix E E ℝ`, `logDetCI S` is symmetric and
submodular (Proposition 2 applied to `logDetSetFn S`). -/
theorem logDetCI_isSymmSubmodular {S : Matrix E E ℝ} (hS : S.PosDef) :
    TauCeti.IsSymmSubmodular (logDetCI S) :=
  csi_isSymmSubmodular (logDetSetFn_isSubmodular hS)

/-- For any positive-definite matrix `S : Matrix E E ℝ`, `0 ≤ logDetCI S A`. -/
theorem logDetCI_nonneg {S : Matrix E E ℝ} (hS : S.PosDef) (A : Finset E) :
    0 ≤ logDetCI S A :=
  csi_nonneg (Optimization.logDetSetFn_empty S) (logDetSetFn_isSubmodular hS) A

/-! ### 4. Probabilistic Set Cover Complement Information (PSCCI, Section 4.4) -/

/-- Probabilistic Set Cover Complement Information (PSCCI) induced by coverage probabilities `p`
(Section 4.4). -/
@[expose] def pscci (p : E → E → ℝ) (A : Finset E) : ℝ :=
  csi (Optimization.probSetCover p) A

/-- Definitional expansion of `pscci`. -/
theorem pscci_def (p : E → E → ℝ) (A : Finset E) :
    pscci p A = csi (Optimization.probSetCover p) A := rfl

/-- **Section 4.4 Eq. (4)**:
$$\mathrm{PSCCI}(A) = \sum_{i \in V} \left(1 - \prod_{j \in A}(1 - p_{ij})\right)
\left(1 - \prod_{j \in V \setminus A}(1 - p_{ij})\right).$$ -/
theorem pscci_eq_sum_prod (p : E → E → ℝ) (A : Finset E) :
    pscci p A =
      ∑ i : E, (1 - ∏ j ∈ A, (1 - p i j)) *
        (1 - ∏ j ∈ Finset.univ \ A, (1 - p i j)) := by
  rw [pscci_def, csi_eq_sub_univ, Optimization.probSetCover_def,
    Optimization.probSetCover_def, Optimization.probSetCover_def,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∏ j ∈ (Finset.univ : Finset E), (1 - p i j) =
      (∏ j ∈ A, (1 - p i j)) * (∏ j ∈ Finset.univ \ A, (1 - p i j)) := by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ A)]
  rw [hprod]
  ring

/-- For coverage probabilities `p` with `0 ≤ p i j ≤ 1`, `pscci p` is symmetric and
submodular. -/
theorem pscci_isSymmSubmodular {p : E → E → ℝ} (hp0 : ∀ i j, 0 ≤ p i j)
    (hp1 : ∀ i j, p i j ≤ 1) :
    TauCeti.IsSymmSubmodular (pscci p) :=
  csi_isSymmSubmodular (Optimization.isPolymatroidFn_probSetCover hp0 hp1).submodular

private lemma binary_one_sub_prod_eq_ite {α : Type*} {p : α → α → ℝ}
    (hp : ∀ i j, p i j = 0 ∨ p i j = 1) (i : α) (S : Finset α)
    [Decidable (∃ j ∈ S, p i j = 1)] :
    1 - ∏ j ∈ S, (1 - p i j) = if ∃ j ∈ S, p i j = 1 then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨j₀, hj₀S, hj₀1⟩ := hex
    have hprod0 : ∏ j ∈ S, (1 - p i j) = 0 :=
      Finset.prod_eq_zero hj₀S (by rw [hj₀1, sub_self])
    rw [hprod0, sub_zero]
  · have hprod1 : ∏ j ∈ S, (1 - p i j) = 1 := by
      refine Finset.prod_eq_one fun j hjS ↦ ?_
      rcases hp i j with h0 | h1
      · rw [h0, sub_zero]
      · exact False.elim (hex ⟨j, hjS, h1⟩)
    rw [hprod1, sub_self]

/-- **Section 4.4 Binary Specialization (Set Cover Complement Information)**: when
$p_{ij} \in \{0, 1\}$, `pscci p A` equals the number of elements $i \in V$ covered by both
$A$ and $V \setminus A$. -/
theorem setCoverCI_eq_card_both {p : E → E → ℝ} (hp : ∀ i j, p i j = 0 ∨ p i j = 1)
    (A : Finset E) :
    pscci p A =
      ((Finset.univ.filter (fun i : E ↦
        (∃ j ∈ A, p i j = 1) ∧ (∃ j ∈ Finset.univ \ A, p i j = 1))).card : ℝ) := by
  classical
  rw [pscci_eq_sum_prod]
  have hterm : ∀ i : E,
      (1 - ∏ j ∈ A, (1 - p i j)) * (1 - ∏ j ∈ Finset.univ \ A, (1 - p i j)) =
        if (∃ j ∈ A, p i j = 1) ∧ (∃ j ∈ Finset.univ \ A, p i j = 1) then (1 : ℝ) else 0 := by
    intro i
    rw [binary_one_sub_prod_eq_ite hp i A, binary_one_sub_prod_eq_ite hp i (Finset.univ \ A)]
    by_cases hA : ∃ j ∈ A, p i j = 1
    · by_cases hAc : ∃ j ∈ Finset.univ \ A, p i j = 1
      · simp [hA]
      · simp [hA]
    · simp [hA]
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-! ### 5. Saturated Coverage Complement Information (SCCI, Section 4.5 & Appendix A.6) -/

/-- Saturated Coverage Complement Information (SCCI) induced by pairwise similarities `s` and
threshold `α` (Section 4.5). -/
@[expose] def scci (s : E → E → ℝ) (α : ℝ) (A : Finset E) : ℝ :=
  csi (Optimization.saturatedCoverage s α) A

/-- Definitional expansion of `scci`. -/
theorem scci_def (s : E → E → ℝ) (α : ℝ) (A : Finset E) :
    scci s α A = csi (Optimization.saturatedCoverage s α) A := rfl

private lemma saturated_csi_scalar {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min α a + min α b - min α (a + b) = min a (min b (min α (max (a + b - α) 0))) := by
  by_cases haα : α ≤ a
  · by_cases hbα : α ≤ b
    · have habα : α ≤ a + b := by linarith
      rw [min_eq_left haα, min_eq_left hbα, min_eq_left habα]
      have hpos : max (a + b - α) 0 = a + b - α := max_eq_left (by linarith)
      rw [hpos, min_eq_left (show α ≤ a + b - α by linarith),
        min_eq_right hbα, min_eq_right haα]
      ring
    · push Not at hbα
      have habα : α ≤ a + b := by linarith
      rw [min_eq_left haα, min_eq_right hbα.le, min_eq_left habα]
      have hpos : max (a + b - α) 0 = a + b - α := max_eq_left (by linarith)
      have hb_min : min b (min α (a + b - α)) = b :=
        min_eq_left (le_min hbα.le (by linarith))
      rw [hpos, hb_min, min_eq_right (hbα.le.trans haα)]
      ring
  · push Not at haα
    by_cases hbα : α ≤ b
    · have habα : α ≤ a + b := by linarith
      rw [min_eq_right haα.le, min_eq_left hbα, min_eq_left habα]
      have hpos : max (a + b - α) 0 = a + b - α := max_eq_left (by linarith)
      have ha_min : min a (min b (min α (a + b - α))) = a :=
        min_eq_left (le_min (haα.le.trans hbα) (le_min haα.le (by linarith)))
      rw [hpos, ha_min]
      ring
    · push Not at hbα
      rw [min_eq_right haα.le, min_eq_right hbα.le]
      by_cases habα : α ≤ a + b
      · rw [min_eq_left habα]
        have hpos : max (a + b - α) 0 = a + b - α := max_eq_left (by linarith)
        rw [hpos, min_eq_right (show a + b - α ≤ α by linarith),
          min_eq_right (show a + b - α ≤ b by linarith),
          min_eq_right (show a + b - α ≤ a by linarith)]
      · push Not at habα
        rw [min_eq_right habα.le]
        have hpos : max (a + b - α) 0 = 0 := max_eq_right (by linarith)
        rw [hpos, min_eq_right hα, min_eq_right hb, min_eq_right ha]
        ring

/-- **Section 4.5 Eq. (5) & Appendix A.6**: for $s_{ij} \ge 0$ and $\alpha \ge 0$, letting
$a_i = \sum_{j \in A} s_{ij}$ and $b_i = \sum_{j \in V \setminus A} s_{ij}$,
$$\mathrm{SCCI}(A) = \sum_{i \in V} \min\left\{a_i,\; b_i,\; \alpha,\;
(a_i + b_i - \alpha)_+\right\}.$$ -/
theorem scci_eq_sum_min {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j) {α : ℝ} (hα : 0 ≤ α)
    (A : Finset E) :
    scci s α A =
      ∑ i : E, min (∑ j ∈ A, s i j)
        (min (∑ j ∈ Finset.univ \ A, s i j)
          (min α (max ((∑ j : E, s i j) - α) 0))) := by
  rw [scci_def, csi_eq_sub_univ, Optimization.saturatedCoverage_def,
    Optimization.saturatedCoverage_def, Optimization.saturatedCoverage_def,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : ∑ j : E, s i j = (∑ j ∈ A, s i j) + ∑ j ∈ Finset.univ \ A, s i j :=
    sum_univ_split_compl (s i) A
  rw [hsum]
  exact saturated_csi_scalar hα
    (Finset.sum_nonneg fun j _ ↦ hs i j)
    (Finset.sum_nonneg fun j _ ↦ hs i j)

/-- For `s i j ≥ 0` and `α ≥ 0`, `scci s α` is symmetric and submodular. -/
theorem scci_isSymmSubmodular {s : E → E → ℝ} (hs : ∀ i j, 0 ≤ s i j) {α : ℝ} (hα : 0 ≤ α) :
    TauCeti.IsSymmSubmodular (scci s α) :=
  csi_isSymmSubmodular (Optimization.isPolymatroidFn_saturatedCoverage hs hα).submodular

/-! ### 6. Feature-Based Complement Information (FBCI, Section 4.5) -/

/-- Feature-Based Complement Information (FBCI) induced by feature activations `x` and concave
function `ψ` (Section 4.5). -/
@[expose] def fbci {ι : Type*} (features : Finset ι) (x : E → ι → ℝ) (ψ : ℝ → ℝ)
    (A : Finset E) : ℝ :=
  csi (Optimization.featureCoverage features x ψ) A

/-- Definitional expansion of `fbci`. -/
theorem fbci_def {ι : Type*} (features : Finset ι) (x : E → ι → ℝ) (ψ : ℝ → ℝ)
    (A : Finset E) :
    fbci features x ψ A = csi (Optimization.featureCoverage features x ψ) A := rfl

/-- **Section 4.5**:
$$\mathrm{FBCI}(A) = \sum_{\ell \in F} \psi\left(\sum_{j \in A} x_{j\ell}\right) +
\sum_{\ell \in F} \psi\left(\sum_{j \in V \setminus A} x_{j\ell}\right) -
\sum_{\ell \in F} \psi\left(\sum_{j \in V} x_{j\ell}\right).$$ -/
theorem fbci_eq {ι : Type*} (features : Finset ι) (x : E → ι → ℝ) (ψ : ℝ → ℝ)
    (A : Finset E) :
    fbci features x ψ A =
      (∑ l ∈ features, ψ (∑ j ∈ A, x j l)) +
        (∑ l ∈ features, ψ (∑ j ∈ Finset.univ \ A, x j l)) -
        (∑ l ∈ features, ψ (∑ j : E, x j l)) := by
  rw [fbci_def, csi_eq_sub_univ, Optimization.featureCoverage_def,
    Optimization.featureCoverage_def, Optimization.featureCoverage_def]

/-- For `x j l ≥ 0` and `ψ` normalized, monotone, and concave on `[0, ∞)`, `fbci features x ψ`
is symmetric and submodular. -/
theorem fbci_isSymmSubmodular {ι : Type*} (features : Finset ι) {x : E → ι → ℝ}
    (hx : ∀ j l, 0 ≤ x j l) {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ) :
    TauCeti.IsSymmSubmodular (fbci features x ψ) :=
  csi_isSymmSubmodular
    (Optimization.isPolymatroidFn_featureCoverage features hx hψ0 hψ_mono hψ_conc).submodular

end Instantiations

end Papers.arxiv_2605_24779
