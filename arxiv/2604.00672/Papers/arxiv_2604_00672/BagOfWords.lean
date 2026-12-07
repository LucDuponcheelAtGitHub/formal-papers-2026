module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyad Ahmed, Paul Sheridan, Michael
   McIsaac, Aitazaz A. Farooque, "Common TF-IDF variants arise as key components in the test
   statistic of a penalized likelihood-ratio test for word burstiness", arXiv:2604.00672 (v2),
   https://arxiv.org/abs/2604.00672. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bag-of-Words Model and TF–IDF Term-Weighting Schemes

This module formalizes the bag-of-words representation of a document collection and the
TF–IDF, BTF–IDF, and TF–ICF term-weighting schemes from Section 2 of Ahmed, Sheridan, McIsaac,
and Farooque (`arXiv:2604.00672v2`).

## Main declarations

* `Papers.arxiv_2604_00672.btf`: binary term frequency indicator $b_{ij} \in \{0, 1\}$.
* `Papers.arxiv_2604_00672.docFreq`, `collFreq`, `docLen`, `totalFreq`: collection summary counts
  $b_i$, $n_i$, $n_j$, and $n$.
* `Papers.arxiv_2604_00672.compCount`, `compCollFreq`, `compBtf`, `compDocFreq`, `rIndex`,
  `targetCompCollection`: target-complement counts $n_{\neg ij} = n_j - n_{ij}$,
  $n_{\neg i} = \sum_j n_{\neg ij}$, $b_{\neg ij}$, $b_{\neg i}$, $r_i = n_i - b_i + 1$, and
  2-term collapsed collection $\mathcal{C}_i$.
* `Papers.arxiv_2604_00672.idf`, `icf`, `tfidf`, `btfidf`, `tficf`, `meanDocLen`: inverse
  document and collection frequencies, term-weighting schemes, and mean document length $\bar{n}$.

## Source correspondence

* Section 2.1 (Table 1).
* Section 2.2 (Eqs. (2.1)–(2.3)).
* Section 4.1: complement presence $b_{\neg i} = d$.
* Section 4.4: equivalence $b_i + n_{\neg i} = n \iff b_i = n_i$.
-/

public section

namespace Papers.arxiv_2604_00672

section Counts

variable {m d : ℕ}

/-- Binary term frequency indicator $b_{ij} \in \{0, 1\}$, equal to `1` if term `i` appears in
document `j` and `0` otherwise. -/
@[expose] def btf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) : ℕ :=
  if 0 < n i j then 1 else 0

/-- Unfolding lemma for `btf`. -/
theorem btf_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    btf n i j = if 0 < n i j then 1 else 0 :=
  rfl

@[simp]
theorem btf_eq_one_iff (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    btf n i j = 1 ↔ 0 < n i j := by
  simp [btf]

@[simp]
theorem btf_eq_zero_iff (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    btf n i j = 0 ↔ n i j = 0 := by
  simp [btf]

/-- Binary term frequency is always at most `1`. -/
theorem btf_le_one (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    btf n i j ≤ 1 := by
  simp only [btf]
  split_ifs <;> omega

/-- Binary term frequency never exceeds raw term frequency $n_{ij}$. -/
theorem btf_le_tf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    btf n i j ≤ n i j := by
  simp only [btf]
  split_ifs <;> omega

/-- Real-cast binary term frequency equals `1` if and only if $n_{ij} > 0$. -/
theorem btf_cast_eq_one_iff (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    (btf n i j : ℝ) = 1 ↔ 0 < n i j := by
  norm_cast
  exact btf_eq_one_iff n i j

/-- Real-cast binary term frequency equals `0` if and only if $n_{ij} = 0$. -/
theorem btf_cast_eq_zero_iff (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    (btf n i j : ℝ) = 0 ↔ n i j = 0 := by
  norm_cast
  exact btf_eq_zero_iff n i j

/-- Document frequency $b_i = \sum_{j=1}^d b_{ij}$, the number of documents containing term `i`. -/
@[expose] def docFreq (n : Fin m → Fin d → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin d, btf n i j

/-- Unfolding lemma for `docFreq`. -/
theorem docFreq_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq n i = ∑ j : Fin d, btf n i j :=
  rfl

/-- Collection frequency $n_i = \sum_{j=1}^d n_{ij}$, the total number of occurrences of term `i`
across the collection. -/
@[expose] def collFreq (n : Fin m → Fin d → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin d, n i j

/-- Unfolding lemma for `collFreq`. -/
theorem collFreq_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    collFreq n i = ∑ j : Fin d, n i j :=
  rfl

/-- Document length $n_j = \sum_{i=1}^m n_{ij}$, the total number of term occurrences in document
`j`. -/
@[expose] def docLen (n : Fin m → Fin d → ℕ) (j : Fin d) : ℕ :=
  ∑ i : Fin m, n i j

/-- Unfolding lemma for `docLen`. -/
theorem docLen_def (n : Fin m → Fin d → ℕ) (j : Fin d) :
    docLen n j = ∑ i : Fin m, n i j :=
  rfl

/-- Total collection frequency $n = \sum_{j=1}^d n_j$, the total number of term occurrences in
the collection. -/
@[expose] def totalFreq (n : Fin m → Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, docLen n j

/-- Unfolding lemma for `totalFreq`. -/
theorem totalFreq_def (n : Fin m → Fin d → ℕ) :
    totalFreq n = ∑ j : Fin d, docLen n j :=
  rfl

/-- Total collection frequency equals the sum of collection frequencies across the vocabulary:
$n = \sum_{i=1}^m n_i$. -/
theorem totalFreq_eq_sum_collFreq (n : Fin m → Fin d → ℕ) :
    totalFreq n = ∑ i : Fin m, collFreq n i := by
  simp only [totalFreq, docLen, collFreq]
  exact Finset.sum_comm

/-- Document frequency never exceeds collection frequency ($b_i \le n_i$). -/
theorem docFreq_le_collFreq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq n i ≤ collFreq n i :=
  Finset.sum_le_sum fun j _ ↦ btf_le_tf n i j

/-- Document frequency never exceeds the number of documents ($b_i \le d$). -/
theorem docFreq_le_card (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq n i ≤ d := by
  calc
    docFreq n i ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ ↦ btf_le_one n i j
    _ = d := by simp

/-- Document frequency is positive if and only if term `i` appears in at least one document. -/
theorem docFreq_pos_iff (n : Fin m → Fin d → ℕ) (i : Fin m) :
    0 < docFreq n i ↔ ∃ j : Fin d, 0 < n i j := by
  simp only [docFreq, Finset.sum_pos_iff, Finset.mem_univ, true_and]
  exact exists_congr fun j ↦ by simp only [btf]; split_ifs <;> omega

/-- Collection frequency is positive if and only if term `i` appears in at least one document. -/
theorem collFreq_pos_iff (n : Fin m → Fin d → ℕ) (i : Fin m) :
    0 < collFreq n i ↔ ∃ j : Fin d, 0 < n i j := by
  simp [collFreq, Finset.sum_pos_iff]

/-- Document frequency is positive if and only if collection frequency is positive. -/
theorem docFreq_pos_iff_collFreq_pos (n : Fin m → Fin d → ℕ) (i : Fin m) :
    0 < docFreq n i ↔ 0 < collFreq n i :=
  (docFreq_pos_iff n i).trans (collFreq_pos_iff n i).symm

/-- Document frequency equals collection frequency if and only if term `i` occurs at most once in
every document ($n_{ij} \in \{0, 1\}$ for all `j`). -/
theorem docFreq_eq_collFreq_iff (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq n i = collFreq n i ↔ ∀ j : Fin d, n i j ≤ 1 := by
  rw [docFreq, collFreq, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ btf_le_tf n i j)]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    simp only [btf] at hj
    split_ifs at hj <;> omega
  · intro h j _
    have hj := h j
    simp only [btf]
    split_ifs <;> omega

/-- Term frequency $n_{ij}$ is at most the document length $n_j$. -/
theorem tf_le_docLen (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    n i j ≤ docLen n j := by
  rw [docLen]
  exact Finset.single_le_sum (f := fun k ↦ n k j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Collection frequency $n_i$ is at most the total collection frequency $n$. -/
theorem collFreq_le_totalFreq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    collFreq n i ≤ totalFreq n := by
  rw [totalFreq_eq_sum_collFreq]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Complement term count $n_{\neg ij} = n_j - n_{ij}$ in document `j` when the vocabulary is
collapsed to target term `i` and complement term $t_{\neg i}$. -/
@[expose] def compCount (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) : ℕ :=
  docLen n j - n i j

/-- Unfolding lemma for `compCount`. -/
theorem compCount_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compCount n i j = docLen n j - n i j :=
  rfl

/-- Target count plus complement count equals document length: $n_{ij} + n_{\neg ij} = n_j$. -/
@[simp]
theorem tf_add_compCount (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    n i j + compCount n i j = docLen n j :=
  Nat.add_sub_of_le (tf_le_docLen n i j)

/-- Complement count plus target count equals document length: $n_{\neg ij} + n_{ij} = n_j$. -/
@[simp]
theorem compCount_add_tf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compCount n i j + n i j = docLen n j :=
  Nat.sub_add_cancel (tf_le_docLen n i j)

/-- Complement count equals the sum of frequencies of all terms $k \ne i$ in document `j`. -/
theorem compCount_eq_sum_erase [DecidableEq (Fin m)]
    (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compCount n i j = ∑ k ∈ Finset.univ.erase i, n k j := by
  have h := Finset.add_sum_erase Finset.univ (fun k ↦ n k j) (Finset.mem_univ i)
  rw [compCount_def, docLen_def, ← h]
  omega

/-- Complement collection frequency $n_{\neg i} = \sum_{j=1}^d n_{\neg ij}$. -/
@[expose] def compCollFreq (n : Fin m → Fin d → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin d, compCount n i j

/-- Unfolding lemma for `compCollFreq`. -/
theorem compCollFreq_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    compCollFreq n i = ∑ j : Fin d, compCount n i j :=
  rfl

/-- Collection frequency plus complement collection frequency equals total collection frequency:
$n_i + n_{\neg i} = n$. -/
@[simp]
theorem collFreq_add_compCollFreq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    collFreq n i + compCollFreq n i = totalFreq n := by
  simp only [collFreq, compCollFreq, totalFreq, ← Finset.sum_add_distrib, tf_add_compCount]

/-- Complement collection frequency plus collection frequency equals total collection frequency:
$n_{\neg i} + n_i = n$. -/
@[simp]
theorem compCollFreq_add_collFreq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    compCollFreq n i + collFreq n i = totalFreq n := by
  rw [Nat.add_comm, collFreq_add_compCollFreq]

/-- Complement collection frequency as a difference: $n_{\neg i} = n - n_i$. -/
theorem compCollFreq_eq_sub (n : Fin m → Fin d → ℕ) (i : Fin m) :
    compCollFreq n i = totalFreq n - collFreq n i := by
  have h := collFreq_add_compCollFreq n i
  omega

/-- The identity $b_i + n_{\neg i} = n$ holds if and only if $b_i = n_i$, i.e., term `i` appears
at most once in every document. -/
theorem docFreq_add_compCollFreq_eq_totalFreq_iff (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq n i + compCollFreq n i = totalFreq n ↔ docFreq n i = collFreq n i := by
  have h := collFreq_add_compCollFreq n i
  omega

/-- Binary indicator $b_{\neg ij} \in \{0, 1\}$ for the complement term $t_{\neg i}$ in document
`j`, equal to `1` when $n_{\neg ij} > 0$ and `0` otherwise. -/
@[expose] def compBtf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) : ℕ :=
  if 0 < compCount n i j then 1 else 0

/-- Unfolding lemma for `compBtf`. -/
theorem compBtf_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compBtf n i j = if 0 < compCount n i j then 1 else 0 :=
  rfl

@[simp]
theorem compBtf_eq_one_iff (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compBtf n i j = 1 ↔ 0 < compCount n i j := by
  simp [compBtf]

@[simp]
theorem compBtf_eq_zero_iff (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compBtf n i j = 0 ↔ compCount n i j = 0 := by
  simp [compBtf]

/-- Complement binary term frequency is at most `1`. -/
theorem compBtf_le_one (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    compBtf n i j ≤ 1 := by
  simp only [compBtf]
  split_ifs <;> omega

/-- Complement document frequency $b_{\neg i} = \sum_{j=1}^d b_{\neg ij}$, the number of documents
containing at least one occurrence of a term other than `i`. -/
@[expose] def compDocFreq (n : Fin m → Fin d → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin d, compBtf n i j

/-- Unfolding lemma for `compDocFreq`. -/
theorem compDocFreq_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    compDocFreq n i = ∑ j : Fin d, compBtf n i j :=
  rfl

/-- Complement document frequency never exceeds the number of documents ($b_{\neg i} \le d$). -/
theorem compDocFreq_le_card (n : Fin m → Fin d → ℕ) (i : Fin m) :
    compDocFreq n i ≤ d := by
  calc
    compDocFreq n i ≤ ∑ _j : Fin d, 1 := Finset.sum_le_sum fun j _ ↦ compBtf_le_one n i j
    _ = d := by simp

/-- The complement term appears in every document ($b_{\neg i} = d$) if and only if every document
has positive complement count ($n_{\neg ij} > 0$, equivalently $b_{\neg ij} = 1$, for all `j`). -/
theorem compDocFreq_eq_card_iff (n : Fin m → Fin d → ℕ) (i : Fin m) :
    compDocFreq n i = d ↔ ∀ j : Fin d, 0 < compCount n i j := by
  have hcard : d = ∑ _j : Fin d, 1 := by simp
  have hrew : (compDocFreq n i = d) ↔ (∑ j : Fin d, compBtf n i j = ∑ _j : Fin d, 1) := by
    rw [compDocFreq_def]
    exact ⟨fun h ↦ h.trans hcard, fun h ↦ h.trans hcard.symm⟩
  rw [hrew, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ compBtf_le_one n i j)]
  simp [compBtf_eq_one_iff]

/-- Under full complement presence $b_{\neg i} = d$, every document has $b_{\neg ij} = 1$. -/
theorem compBtf_eq_one_of_compDocFreq_eq_card {n : Fin m → Fin d → ℕ} {i : Fin m}
    (hc : compDocFreq n i = d) (j : Fin d) :
    compBtf n i j = 1 :=
  (compBtf_eq_one_iff n i j).mpr ((compDocFreq_eq_card_iff n i).mp hc j)

/-- In a nonempty collection ($d > 0$) with $b_{\neg i} = d$, the complement collection frequency
$n_{\neg i}$ is strictly positive. -/
theorem compCollFreq_pos_of_compDocFreq_eq_card {n : Fin m → Fin d → ℕ} {i : Fin m}
    (hd : 0 < d) (hc : compDocFreq n i = d) :
    0 < compCollFreq n i := by
  rw [compCollFreq_def, Finset.sum_pos_iff]
  exact ⟨⟨0, hd⟩, Finset.mem_univ _, (compDocFreq_eq_card_iff n i).mp hc ⟨0, hd⟩⟩

/-- Excess occurrence index $r_i = n_i - b_i + 1$ measuring repeated occurrences of term `i`
within documents. -/
@[expose] def rIndex (n : Fin m → Fin d → ℕ) (i : Fin m) : ℕ :=
  collFreq n i - docFreq n i + 1

/-- Unfolding lemma for `rIndex`. -/
theorem rIndex_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    rIndex n i = collFreq n i - docFreq n i + 1 :=
  rfl

/-- The index $r_i = n_i - b_i + 1$ is always at least `1`. -/
theorem rIndex_pos (n : Fin m → Fin d → ℕ) (i : Fin m) :
    1 ≤ rIndex n i := by
  simp [rIndex]

/-- Real cast of $r_i$: $(r_i : \mathbb{R}) = n_i - b_i + 1$. -/
theorem rIndex_cast_eq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    (rIndex n i : ℝ) = (collFreq n i : ℝ) - (docFreq n i : ℝ) + 1 := by
  rw [rIndex, Nat.cast_add, Nat.cast_sub (docFreq_le_collFreq n i), Nat.cast_one]

/-- $r_i = 1$ if and only if $b_i = n_i$. -/
theorem rIndex_eq_one_iff (n : Fin m → Fin d → ℕ) (i : Fin m) :
    rIndex n i = 1 ↔ docFreq n i = collFreq n i := by
  have h := docFreq_le_collFreq n i
  simp only [rIndex]
  omega

/-- Target-complement document collection $\mathcal{C}_i$ obtained by collapsing the vocabulary into
two terms: `0` for the target term $t_i$ and `1` for its pooled complement $t_{\neg i}$. -/
@[expose] def targetCompCollection (n : Fin m → Fin d → ℕ) (i : Fin m) : Fin 2 → Fin d → ℕ
  | 0, j => n i j
  | 1, j => compCount n i j

@[simp]
theorem targetCompCollection_zero (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    targetCompCollection n i 0 j = n i j :=
  rfl

@[simp]
theorem targetCompCollection_one (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    targetCompCollection n i 1 j = compCount n i j :=
  rfl

/-- Document length is preserved under collapsing to `targetCompCollection`. -/
@[simp]
theorem docLen_targetCompCollection (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    docLen (targetCompCollection n i) j = docLen n j := by
  simp [docLen_def, Fin.sum_univ_two]

/-- Total collection frequency is preserved under collapsing to `targetCompCollection`. -/
@[simp]
theorem totalFreq_targetCompCollection (n : Fin m → Fin d → ℕ) (i : Fin m) :
    totalFreq (targetCompCollection n i) = totalFreq n := by
  simp [totalFreq_def]

/-- Document frequency of term `0` in `targetCompCollection n i` equals `docFreq n i`. -/
@[simp]
theorem docFreq_targetCompCollection_zero (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq (targetCompCollection n i) 0 = docFreq n i :=
  rfl

/-- Document frequency of term `1` in `targetCompCollection n i` equals `compDocFreq n i`. -/
@[simp]
theorem docFreq_targetCompCollection_one (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docFreq (targetCompCollection n i) 1 = compDocFreq n i :=
  rfl

/-- Collection frequency of term `0` in `targetCompCollection n i` equals `collFreq n i`. -/
@[simp]
theorem collFreq_targetCompCollection_zero (n : Fin m → Fin d → ℕ) (i : Fin m) :
    collFreq (targetCompCollection n i) 0 = collFreq n i :=
  rfl

/-- Collection frequency of term `1` in `targetCompCollection n i` equals `compCollFreq n i`. -/
@[simp]
theorem collFreq_targetCompCollection_one (n : Fin m → Fin d → ℕ) (i : Fin m) :
    collFreq (targetCompCollection n i) 1 = compCollFreq n i :=
  rfl

end Counts

section Weights

variable {m d : ℕ}

/-- Document proportion $b_i / d$ of documents containing term `i`. -/
noncomputable def docProp (n : Fin m → Fin d → ℕ) (i : Fin m) : ℝ :=
  (docFreq n i : ℝ) / (d : ℝ)

/-- Unfolding lemma for `docProp`. -/
theorem docProp_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    docProp n i = (docFreq n i : ℝ) / (d : ℝ) := by
  rfl

/-- Collection proportion $n_i / n$ of occurrences of term `i` in the collection. -/
noncomputable def collProp (n : Fin m → Fin d → ℕ) (i : Fin m) : ℝ :=
  (collFreq n i : ℝ) / (totalFreq n : ℝ)

/-- Unfolding lemma for `collProp`. -/
theorem collProp_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    collProp n i = (collFreq n i : ℝ) / (totalFreq n : ℝ) := by
  rfl

/-- Inverse document frequency $\mathrm{IDF}(i) = \log(d / b_i)$. -/
noncomputable def idf (n : Fin m → Fin d → ℕ) (i : Fin m) : ℝ :=
  Real.log ((d : ℝ) / (docFreq n i : ℝ))

/-- Unfolding lemma for `idf`. -/
theorem idf_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    idf n i = Real.log ((d : ℝ) / (docFreq n i : ℝ)) := by
  rfl

/-- Inverse collection frequency $\mathrm{ICF}(i) = \log(n / n_i)$. -/
noncomputable def icf (n : Fin m → Fin d → ℕ) (i : Fin m) : ℝ :=
  Real.log ((totalFreq n : ℝ) / (collFreq n i : ℝ))

/-- Unfolding lemma for `icf`. -/
theorem icf_def (n : Fin m → Fin d → ℕ) (i : Fin m) :
    icf n i = Real.log ((totalFreq n : ℝ) / (collFreq n i : ℝ)) := by
  rfl

/-- Standard TF–IDF weight $\mathrm{TF\text{-}IDF}(i, j) = n_{ij} \log(d / b_i)$. -/
noncomputable def tfidf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) : ℝ :=
  (n i j : ℝ) * idf n i

/-- Unfolding lemma for `tfidf`. -/
theorem tfidf_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    tfidf n i j = (n i j : ℝ) * idf n i := by
  rfl

/-- Binary TF–IDF weight $\mathrm{BTF\text{-}IDF}(i, j) = b_{ij} \log(d / b_i)$. -/
noncomputable def btfidf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) : ℝ :=
  (btf n i j : ℝ) * idf n i

/-- Unfolding lemma for `btfidf`. -/
theorem btfidf_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    btfidf n i j = (btf n i j : ℝ) * idf n i := by
  rfl

/-- Term frequency–inverse collection frequency weight
$\mathrm{TF\text{-}ICF}(i, j) = n_{ij} \log(n / n_i)$. -/
noncomputable def tficf (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) : ℝ :=
  (n i j : ℝ) * icf n i

/-- Unfolding lemma for `tficf`. -/
theorem tficf_def (n : Fin m → Fin d → ℕ) (i : Fin m) (j : Fin d) :
    tficf n i j = (n i j : ℝ) * icf n i := by
  rfl

/-- Inverse document frequency is nonnegative whenever term `i` appears in at least one
document. -/
theorem idf_nonneg (n : Fin m → Fin d → ℕ) {i : Fin m} (hb : 0 < docFreq n i) :
    0 ≤ idf n i := by
  rw [idf_def]
  apply Real.log_nonneg
  have hb' : (0 : ℝ) < (docFreq n i : ℝ) := Nat.cast_pos.mpr hb
  have hle : (docFreq n i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (docFreq_le_card n i)
  exact (one_le_div hb').mpr hle

/-- Inverse collection frequency is nonnegative whenever term `i` has positive collection
frequency. -/
theorem icf_nonneg (n : Fin m → Fin d → ℕ) {i : Fin m} (hn : 0 < collFreq n i) :
    0 ≤ icf n i := by
  rw [icf_def]
  apply Real.log_nonneg
  have hn' : (0 : ℝ) < (collFreq n i : ℝ) := Nat.cast_pos.mpr hn
  have hle : (collFreq n i : ℝ) ≤ (totalFreq n : ℝ) := Nat.cast_le.mpr (collFreq_le_totalFreq n i)
  exact (one_le_div hn').mpr hle

/-- TF–IDF is nonnegative whenever term `i` appears in at least one document. -/
theorem tfidf_nonneg (n : Fin m → Fin d → ℕ) {i : Fin m} (hb : 0 < docFreq n i) (j : Fin d) :
    0 ≤ tfidf n i j := by
  exact mul_nonneg (Nat.cast_nonneg _) (idf_nonneg n hb)

/-- BTF–IDF is nonnegative whenever term `i` appears in at least one document. -/
theorem btfidf_nonneg (n : Fin m → Fin d → ℕ) {i : Fin m} (hb : 0 < docFreq n i) (j : Fin d) :
    0 ≤ btfidf n i j := by
  exact mul_nonneg (Nat.cast_nonneg _) (idf_nonneg n hb)

/-- TF–ICF is nonnegative whenever term `i` has positive collection frequency. -/
theorem tficf_nonneg (n : Fin m → Fin d → ℕ) {i : Fin m} (hn : 0 < collFreq n i) (j : Fin d) :
    0 ≤ tficf n i j := by
  exact mul_nonneg (Nat.cast_nonneg _) (icf_nonneg n hn)

/-- BTF–IDF is always bounded above by TF–IDF when term `i` occurs in at least one document. -/
theorem btfidf_le_tfidf (n : Fin m → Fin d → ℕ) {i : Fin m} (hb : 0 < docFreq n i) (j : Fin d) :
    btfidf n i j ≤ tfidf n i j := by
  rw [btfidf_def, tfidf_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (btf_le_tf n i j)) (idf_nonneg n hb)

/-- Total TF–IDF score of term `i` across all documents equals $n_i \log(d / b_i)$. -/
theorem sum_tfidf_eq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    ∑ j : Fin d, tfidf n i j = (collFreq n i : ℝ) * idf n i := by
  simp only [tfidf_def, ← Finset.sum_mul, collFreq_def, Nat.cast_sum]

/-- Total BTF–IDF score of term `i` across all documents equals $b_i \log(d / b_i)$. -/
theorem sum_btfidf_eq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    ∑ j : Fin d, btfidf n i j = (docFreq n i : ℝ) * idf n i := by
  simp only [btfidf_def, ← Finset.sum_mul, docFreq_def, Nat.cast_sum]

/-- Total TF–ICF score of term `i` across all documents equals $n_i \log(n / n_i)$. -/
theorem sum_tficf_eq (n : Fin m → Fin d → ℕ) (i : Fin m) :
    ∑ j : Fin d, tficf n i j = (collFreq n i : ℝ) * icf n i := by
  simp only [tficf_def, ← Finset.sum_mul, collFreq_def, Nat.cast_sum]

/-- Mean document length $\bar{n} = n / d$ across the collection. -/
noncomputable def meanDocLen (n : Fin m → Fin d → ℕ) : ℝ :=
  (totalFreq n : ℝ) / (d : ℝ)

/-- Unfolding lemma for `meanDocLen`. -/
theorem meanDocLen_def (n : Fin m → Fin d → ℕ) :
    meanDocLen n = (totalFreq n : ℝ) / (d : ℝ) := by
  rfl

/-- Mean document length equals the arithmetic average of individual document lengths
$\frac{1}{d} \sum_{j=1}^d n_j$. -/
theorem meanDocLen_eq_avg (n : Fin m → Fin d → ℕ) :
    meanDocLen n = (∑ j : Fin d, (docLen n j : ℝ)) / (d : ℝ) := by
  simp [meanDocLen_def, totalFreq_def]

end Weights

end Papers.arxiv_2604_00672
