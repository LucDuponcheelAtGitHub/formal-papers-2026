module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.Defs

/-!
# Single-Deletion Pairwise Balls, Shift Differences, and Run Decompositions

This module formalizes Observation 1 (Eqs. (6)–(7), `\label{eq1-Obsv-1}` and
`\label{eq2-Obsv-1}`), Observation 2, run decompositions of $q$-ary words, and Remark 1 from
Section II.B of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the
Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel*,
`arXiv:2601.07547v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.ePairS`, `Papers.arxiv_2601_07547.ePair`,
  `Papers.arxiv_2601_07547.eSingleS`, `Papers.arxiv_2601_07547.eSingle`:
  pairwise deleted $s$-substitution ball intersections
  $E^j_{j'} = B^{\mathrm{S}}_2(\bm x_{[n]\setminus\{j\}}, \bm x'_{[n]\setminus\{j'\}})$ and
  single-deletion unions $E^j = \bigcup_{j'} E^j_{j'}$.
* `Papers.arxiv_2601_07547.delSubBallInter_one_eq_biUnion_ePairS`,
  `Papers.arxiv_2601_07547.delSubBallInter_one_two_eq_biUnion_eSingle`,
  `Papers.arxiv_2601_07547.eSingleS_eq_biUnion_of_const_cover`,
  `Papers.arxiv_2601_07547.delSubBallInter_one_eq_biUnion_of_const_cover`:
  decompositions of $B^{\mathrm{DS}}_{1,s}(\bm x, \bm x')$ over all coordinates and over run
  representatives.
* `Papers.arxiv_2601_07547.deltaRight`, `Papers.arxiv_2601_07547.deltaLeft`,
  `Papers.arxiv_2601_07547.hammingDist_deleteAt_of_le`,
  `Papers.arxiv_2601_07547.hammingDist_deleteAt_of_gt`:
  shifted difference counts $\Delta_{[j,j']}$, $\Delta'_{[j',j]}$ and exact Hamming distance
  between single-deletion subsequences.
* `Papers.arxiv_2601_07547.runEndpoints`, `Papers.arxiv_2601_07547.numRuns`,
  `Papers.arxiv_2601_07547.runEnd`, `Papers.arxiv_2601_07547.runStart`,
  `Papers.arxiv_2601_07547.runInterval`, `Papers.arxiv_2601_07547.runIndex`,
  `Papers.arxiv_2601_07547.IsRunEndpoints`:
  maximal constant substrings (runs) of a $q$-ary word and their right-endpoint characterization.
* `Papers.arxiv_2601_07547.hammingDist_deleteAt_self_eq_natAbs`,
  `Papers.arxiv_2601_07547.hammingDist_deleteAt_self_of_mem_run`:
  Hamming distance $|\lambda' - \lambda|$ between two single-deletion descendants of the same word.

## Source correspondence

* Section II.B, Observation 1, Eqs. (6)–(7) (`\label{eq1-Obsv-1}`,
  lines 505–528): `ePairS`, `ePair`, `eSingleS`, `eSingle`,
  `delSubBallInter_one_eq_biUnion_ePairS`, `delSubBallInter_one_two_eq_biUnion_eSingle`,
  `eSingleS_eq_biUnion_of_const_cover`, `delSubBallInter_one_eq_biUnion_of_const_cover`.
* Section II.B, Observation 2 (lines 530–543): `deltaRight`, `deltaLeft`,
  `hammingDist_deleteAt_of_le`, `hammingDist_deleteAt_of_gt`.
* Section II.B, Remark 1 (`\label{rem-spc-Obv2}`, lines 544–551):
  `hammingDist_deleteAt_self_eq_natAbs`, `hammingDist_deleteAt_self_of_mem_run`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Observation 1: Single-Deletion Pairwise Ball Decompositions -/

/-- Pairwise $s$-substitution ball intersection
$B^{\mathrm{S}}_s(\bm x_{[n]\setminus\{j\}}, \bm x'_{[n]\setminus\{j'\}})$ of single-deletion
subsequences. -/
noncomputable def ePairS {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) (j j' : Fin n) :
    Finset (Fin (n - 1) → Fin q) :=
  subBallInter s (TauCeti.deleteAt x j) (TauCeti.deleteAt x' j')

theorem ePairS_def {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePairS s x x' j j' = subBallInter s (TauCeti.deleteAt x j) (TauCeti.deleteAt x' j') := by rfl

@[simp, grind =]
theorem mem_ePairS {n q : ℕ} {s : ℕ} {x x' : Fin n → Fin q} {j j' : Fin n}
    {v : Fin (n - 1) → Fin q} :
    v ∈ ePairS s x x' j j' ↔
      hammingDist (TauCeti.deleteAt x j) v ≤ s ∧
        hammingDist (TauCeti.deleteAt x' j') v ≤ s := by
  rw [ePairS_def, mem_subBallInter]

/-- Two-substitution ball intersection
$E^j_{j'} = B^{\mathrm{S}}_2(\bm x_{[n]\setminus\{j\}}, \bm x'_{[n]\setminus\{j'\}})$. -/
noncomputable def ePair {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    Finset (Fin (n - 1) → Fin q) :=
  ePairS 2 x x' j j'

theorem ePair_def {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePair x x' j j' = subBallInter 2 (TauCeti.deleteAt x j) (TauCeti.deleteAt x' j') := by rfl

@[simp, grind =]
theorem mem_ePair {n q : ℕ} {x x' : Fin n → Fin q} {j j' : Fin n}
    {v : Fin (n - 1) → Fin q} :
    v ∈ ePair x x' j j' ↔
      hammingDist (TauCeti.deleteAt x j) v ≤ 2 ∧
        hammingDist (TauCeti.deleteAt x' j') v ≤ 2 := by
  rw [ePair_def, mem_subBallInter]

theorem ePair_comm {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePair x x' j j' = ePair x' x j' j := by
  rw [ePair_def, ePair_def, subBallInter_comm]

theorem ePair_subset_subBall_left {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePair x x' j j' ⊆ subBallFinset 2 (TauCeti.deleteAt x j) := by
  rw [ePair_def]; exact subBallInter_subset_left 2 _ _

theorem ePair_subset_subBall_right {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePair x x' j j' ⊆ subBallFinset 2 (TauCeti.deleteAt x' j') := by
  rw [ePair_def]; exact subBallInter_subset_right 2 _ _

/-- Union $\bigcup_{j' \in [n]} B^{\mathrm{S}}_s(\bm x_{[n]\setminus\{j\}},
\bm x'_{[n]\setminus\{j'\}})$ over all deletion positions $j'$ in $\bm x'$. -/
noncomputable def eSingleS {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) (j : Fin n) :
    Finset (Fin (n - 1) → Fin q) :=
  Finset.univ.biUnion (fun j' : Fin n ↦ ePairS s x x' j j')

theorem eSingleS_def {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) (j : Fin n) :
    eSingleS s x x' j = Finset.univ.biUnion (fun j' : Fin n ↦ ePairS s x x' j j') := by rfl

@[simp, grind =]
theorem mem_eSingleS {n q : ℕ} {s : ℕ} {x x' : Fin n → Fin q} {j : Fin n}
    {v : Fin (n - 1) → Fin q} :
    v ∈ eSingleS s x x' j ↔ ∃ j' : Fin n, v ∈ ePairS s x x' j j' := by
  rw [eSingleS_def, Finset.mem_biUnion]; simp

/-- Single-deletion union $E^j = \bigcup_{j' \in [n]} E^j_{j'}$ at $s = 2$. -/
noncomputable def eSingle {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) :
    Finset (Fin (n - 1) → Fin q) :=
  eSingleS 2 x x' j

theorem eSingle_def {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) :
    eSingle x x' j = Finset.univ.biUnion (fun j' : Fin n ↦ ePair x x' j j') := by rfl

@[simp, grind =]
theorem mem_eSingle {n q : ℕ} {x x' : Fin n → Fin q} {j : Fin n}
    {v : Fin (n - 1) → Fin q} :
    v ∈ eSingle x x' j ↔ ∃ j' : Fin n, v ∈ ePair x x' j j' := by
  rw [eSingle_def, Finset.mem_biUnion]; simp

theorem ePair_subset_eSingle {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    ePair x x' j j' ⊆ eSingle x x' j :=
  fun _ hv ↦ mem_eSingle.mpr ⟨j', hv⟩

/-- Decomposition of $B^{\mathrm{DS}}_{1,s}(\bm x, \bm x')$ as the union over all deletion pairs
$(j, j') \in [n]^2$ of $B^{\mathrm{S}}_s(\bm x_{[n]\setminus\{j\}}, \bm x'_{[n]\setminus\{j'\}})$.
-/
theorem delSubBallInter_one_eq_biUnion_ePairS {n q : ℕ} (s : ℕ) (x x' : Fin n → Fin q) :
    delSubBallInter 1 s x x' =
      Finset.univ.biUnion (fun j : Fin n ↦
        Finset.univ.biUnion (fun j' : Fin n ↦ ePairS s x x' j j')) := by
  ext v
  rw [delSubBallInter_def, Finset.mem_inter, mem_delSubBallFinset_one_iff,
    mem_delSubBallFinset_one_iff]
  simp

/-- Decomposition $B^{\mathrm{DS}}_{1,2}(\bm x, \bm x') = \bigcup_{j \in [n]} E^j$. -/
theorem delSubBallInter_one_two_eq_biUnion_eSingle {n q : ℕ} (x x' : Fin n → Fin q) :
    delSubBallInter 1 2 x x' = Finset.univ.biUnion (fun j : Fin n ↦ eSingle x x' j) := by
  ext v
  rw [delSubBallInter_def, Finset.mem_inter, mem_delSubBallFinset_one_iff,
    mem_delSubBallFinset_one_iff]
  simp

/-- Deleting either of two positions inside an interval on which $\bm x$ is constant produces the
same subsequence of length $n - 1$. -/
theorem deleteAt_eq_of_const_on_Icc {n q : ℕ} {x : Fin n → Fin q} {j₁ j₂ : Fin n}
    (hle : j₁ ≤ j₂) (hconst : ∀ k : Fin n, j₁ ≤ k → k ≤ j₂ → x k = x j₁) :
    TauCeti.deleteAt x j₁ = TauCeti.deleteAt x j₂ := by
  funext r
  rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
  rcases lt_or_ge r.val j₁.val with hr1 | hr1
  · have h1 : (Fin.deleteIdx j₁ r).val = r.val := Fin.deleteIdx_of_lt hr1
    have h2 : (Fin.deleteIdx j₂ r).val = r.val := Fin.deleteIdx_of_lt (lt_of_lt_of_le hr1 hle)
    exact congrArg x (Fin.ext (h1.trans h2.symm))
  · rcases lt_or_ge r.val j₂.val with hr2 | hr2
    · have h1 : (Fin.deleteIdx j₁ r).val = r.val + 1 := Fin.deleteIdx_of_ge hr1
      have h2 : (Fin.deleteIdx j₂ r).val = r.val := Fin.deleteIdx_of_lt hr2
      have hk1 : x (Fin.deleteIdx j₁ r) = x j₁ :=
        hconst _ (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega))
      have hk2 : x (Fin.deleteIdx j₂ r) = x j₁ :=
        hconst _ (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega))
      exact hk1.trans hk2.symm
    · have h1 : (Fin.deleteIdx j₁ r).val = r.val + 1 := Fin.deleteIdx_of_ge (le_trans hle hr2)
      have h2 : (Fin.deleteIdx j₂ r).val = r.val + 1 := Fin.deleteIdx_of_ge hr2
      exact congrArg x (Fin.ext (h1.trans h2.symm))

/-- Deleting any two positions inside an interval on which $\bm x$ is constant yields identical
subsequences regardless of the order of $j_1$ and $j_2$. -/
theorem deleteAt_eq_of_const_between {n q : ℕ} {x : Fin n → Fin q} {j₁ j₂ : Fin n}
    (hconst : ∀ k : Fin n, min j₁ j₂ ≤ k → k ≤ max j₁ j₂ → x k = x (min j₁ j₂)) :
    TauCeti.deleteAt x j₁ = TauCeti.deleteAt x j₂ := by
  rcases le_total j₁ j₂ with h | h
  · refine deleteAt_eq_of_const_on_Icc h fun k hk1 hk2 ↦ ?_
    simpa [min_eq_left h] using hconst k ((min_eq_left h).symm ▸ hk1) ((max_eq_right h).symm ▸ hk2)
  · symm
    refine deleteAt_eq_of_const_on_Icc h fun k hk1 hk2 ↦ ?_
    simpa [min_eq_right h] using
      hconst k ((min_eq_right h).symm ▸ hk1) ((max_eq_left h).symm ▸ hk2)

/-- Given representatives $j'_{r'}$ covering $[n]$ by constant-symbol intervals of $\bm x'$,
$E^j$ reduces to the union over $r' \in [m']$ of $E^j_{j'_{r'}}$. -/
theorem eSingleS_eq_biUnion_of_const_cover {n q m' : ℕ} (s : ℕ) (x x' : Fin n → Fin q)
    (j : Fin n) (j' : Fin m' → Fin n)
    (hcover' : ∀ p' : Fin n, ∃ r' : Fin m',
      ∀ k : Fin n, min p' (j' r') ≤ k → k ≤ max p' (j' r') → x' k = x' (min p' (j' r'))) :
    eSingleS s x x' j = Finset.univ.biUnion (fun r' : Fin m' ↦ ePairS s x x' j (j' r')) := by
  ext v
  simp only [mem_eSingleS, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p', hp'⟩ ↦ let ⟨r', hr'⟩ := hcover' p'
      ⟨r', by rwa [ePairS_def, ← deleteAt_eq_of_const_between hr', ← ePairS_def]⟩,
    fun ⟨r', hr'⟩ ↦ ⟨j' r', hr'⟩⟩

/-- Given representatives $j_r$ covering $[n]$ by constant-symbol intervals of $\bm x$ and
$j'_{r'}$ covering $[n]$ by constant-symbol intervals of $\bm x'$,
$B^{\mathrm{DS}}_{1,s}(\bm x, \bm x') = \bigcup_{r=1}^m E^{j_r} =
\bigcup_{r=1}^m \bigcup_{r'=1}^{m'} E^{j_r}_{j'_{r'}}$. -/
theorem delSubBallInter_one_eq_biUnion_of_const_cover {n q m m' : ℕ} (s : ℕ)
    (x x' : Fin n → Fin q) (j : Fin m → Fin n) (j' : Fin m' → Fin n)
    (hcover : ∀ p : Fin n, ∃ r : Fin m,
      ∀ k : Fin n, min p (j r) ≤ k → k ≤ max p (j r) → x k = x (min p (j r)))
    (hcover' : ∀ p' : Fin n, ∃ r' : Fin m',
      ∀ k : Fin n, min p' (j' r') ≤ k → k ≤ max p' (j' r') → x' k = x' (min p' (j' r'))) :
    delSubBallInter 1 s x x' =
        Finset.univ.biUnion (fun r : Fin m ↦ eSingleS s x x' (j r)) ∧
      delSubBallInter 1 s x x' =
        Finset.univ.biUnion (fun r : Fin m ↦
          Finset.univ.biUnion (fun r' : Fin m' ↦ ePairS s x x' (j r) (j' r'))) := by
  have h1 : delSubBallInter 1 s x x' =
      Finset.univ.biUnion (fun r : Fin m ↦ eSingleS s x x' (j r)) := by
    ext v
    rw [delSubBallInter_one_eq_biUnion_ePairS]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_eSingleS]
    exact ⟨fun ⟨p, p', hpp'⟩ ↦ let ⟨r, hr⟩ := hcover p
        ⟨r, p', by rwa [ePairS_def, ← deleteAt_eq_of_const_between hr, ← ePairS_def]⟩,
      fun ⟨r, p', hrp'⟩ ↦ ⟨j r, p', hrp'⟩⟩
  exact ⟨h1, h1.trans (Finset.biUnion_congr rfl fun r _ ↦
    eSingleS_eq_biUnion_of_const_cover s x x' (j r) j' hcover')⟩

/-! ### Observation 2: Shifted Difference Counts and Deleted Hamming Distance -/

/-- Shifted difference count $\Delta_{[j, j']} = |\{i \in [j, j' - 1] : x'_i \neq x_{i+1}\}|$ for
two words $\bm x, \bm x' \in \Sigma_q^n$. -/
def deltaRight {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin (n - 1) ↦
    j.val ≤ k.val ∧ k.val < j'.val ∧ x' ⟨k.val, by omega⟩ ≠ x ⟨k.val + 1, by omega⟩)).card

theorem deltaRight_def {n q : ℕ} (x x' : Fin n → Fin q) (j j' : Fin n) :
    deltaRight x x' j j' =
      (Finset.univ.filter (fun k : Fin (n - 1) ↦
        j.val ≤ k.val ∧ k.val < j'.val ∧
          x' ⟨k.val, by omega⟩ ≠ x ⟨k.val + 1, by omega⟩)).card := by rfl

/-- Reverse shifted difference count
$\Delta'_{[j', j]} = |\{i \in [j', j - 1] : x_i \neq x'_{i+1}\}|$ for $\bm x, \bm x' \in
\Sigma_q^n$. -/
def deltaLeft {n q : ℕ} (x x' : Fin n → Fin q) (j' j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin (n - 1) ↦
    j'.val ≤ k.val ∧ k.val < j.val ∧ x ⟨k.val, by omega⟩ ≠ x' ⟨k.val + 1, by omega⟩)).card

theorem deltaLeft_def {n q : ℕ} (x x' : Fin n → Fin q) (j' j : Fin n) :
    deltaLeft x x' j' j =
      (Finset.univ.filter (fun k : Fin (n - 1) ↦
        j'.val ≤ k.val ∧ k.val < j.val ∧
          x ⟨k.val, by omega⟩ ≠ x' ⟨k.val + 1, by omega⟩)).card := by rfl

theorem deltaLeft_eq_deltaRight_swap {n q : ℕ} (x x' : Fin n → Fin q) (j' j : Fin n) :
    deltaLeft x x' j' j = deltaRight x' x j' j := by rfl

@[simp]
theorem deltaRight_self {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) :
    deltaRight x x' j j = 0 := by
  rw [deltaRight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _; omega

@[simp]
theorem deltaLeft_self {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) :
    deltaLeft x x' j j = 0 := by
  rw [deltaLeft_eq_deltaRight_swap, deltaRight_self]

theorem deltaRight_of_ge {n q : ℕ} (x x' : Fin n → Fin q) {j j' : Fin n} (h : j' ≤ j) :
    deltaRight x x' j j' = 0 := by
  rw [deltaRight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _; have : j'.val ≤ j.val := h; omega

/-- Additivity of $\Delta_{[j, j']}$ across an intermediate index $m \in [j, j']$. -/
theorem deltaRight_split {n q : ℕ} (x x' : Fin n → Fin q) {j m j' : Fin n}
    (hjm : j ≤ m) (hmj' : m ≤ j') :
    deltaRight x x' j j' = deltaRight x x' j m + deltaRight x x' m j' := by
  rw [deltaRight_def, deltaRight_def, deltaRight_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have h1 : j.val ≤ m.val := hjm
    have h2 : m.val ≤ j'.val := hmj'
    exact ⟨fun ⟨hjk, hkj', hne⟩ ↦ (lt_or_ge k.val m.val).elim
        (fun hkm ↦ Or.inl ⟨hjk, hkm, hne⟩) (fun hkm ↦ Or.inr ⟨hkm, hkj', hne⟩),
      by rintro (⟨hjk, hkm, hne⟩ | ⟨hmk, hkj', hne⟩) <;> exact ⟨by omega, by omega, hne⟩⟩
  · refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [Finset.mem_filter] at hk1 hk2; omega

/-- Additivity of $\Delta'_{[j', j]}$ across an intermediate index $m \in [j', j]$. -/
theorem deltaLeft_split {n q : ℕ} (x x' : Fin n → Fin q) {j' m j : Fin n}
    (hj'm : j' ≤ m) (hmj : m ≤ j) :
    deltaLeft x x' j' j = deltaLeft x x' j' m + deltaLeft x x' m j := by
  rw [deltaLeft_eq_deltaRight_swap, deltaLeft_eq_deltaRight_swap, deltaLeft_eq_deltaRight_swap]
  exact deltaRight_split x' x hj'm hmj

/-- Single-step evaluation of $\Delta_{[j, j+1]}$ for consecutive positions. -/
theorem deltaRight_step {n q : ℕ} (x x' : Fin n → Fin q) (j : Fin n) (hj : j.val + 1 < n) :
    deltaRight x x' j ⟨j.val + 1, hj⟩ = if x' j ≠ x ⟨j.val + 1, hj⟩ then 1 else 0 := by
  rw [deltaRight_def]
  let k₀ : Fin (n - 1) := ⟨j.val, by omega⟩
  have hsub : Finset.univ.filter (fun k : Fin (n - 1) ↦
      j.val ≤ k.val ∧ k.val < j.val + 1 ∧
        x' ⟨k.val, by omega⟩ ≠ x ⟨k.val + 1, by omega⟩) =
      if x' j ≠ x ⟨j.val + 1, hj⟩ then {k₀} else ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k = k₀
    · subst hk; split_ifs with hne <;> simp [k₀, hne]
    · have hkval : k.val ≠ j.val := fun h ↦ hk (Fin.ext h)
      split_ifs <;> simp [hk] <;> omega
  rw [hsub]; split_ifs <;> simp

/-- For $j \le j'$, the Hamming distance between $\bm x_{[n]\setminus\{j\}}$ and
$\bm x'_{[n]\setminus\{j'\}}$ equals $|\mathrm{supp}(\bm x - \bm x') \setminus [j, j']| +
\Delta_{[j, j']}$. -/
theorem hammingDist_deleteAt_of_le {n q : ℕ} (x x' : Fin n → Fin q) {j j' : Fin n}
    (hle : j ≤ j') :
    hammingDist (TauCeti.deleteAt x j) (TauCeti.deleteAt x' j') =
      (diffSupp x x' \ Finset.Icc j j').card + deltaRight x x' j j' := by
  have hj_le : j.val ≤ j'.val := hle
  set L : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun k : Fin (n - 1) ↦
      (k.val < j.val ∨ j'.val ≤ k.val) ∧
        TauCeti.deleteAt x j k ≠ TauCeti.deleteAt x' j' k) with hL_def
  set M : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun k : Fin (n - 1) ↦
      j.val ≤ k.val ∧ k.val < j'.val ∧
        TauCeti.deleteAt x j k ≠ TauCeti.deleteAt x' j' k) with hM_def
  have hunion : Finset.univ.filter
      (fun k : Fin (n - 1) ↦ TauCeti.deleteAt x j k ≠ TauCeti.deleteAt x' j' k) = L ∪ M := by
    ext k; rw [Finset.mem_union, hL_def, hM_def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ by
      by_cases h1 : k.val < j.val
      · exact Or.inl ⟨Or.inl h1, hne⟩
      · by_cases h2 : k.val < j'.val
        · exact Or.inr ⟨by omega, h2, hne⟩
        · exact Or.inl ⟨Or.inr (by omega), hne⟩,
      by rintro (⟨_, hne⟩ | ⟨_, _, hne⟩) <;> exact hne⟩
  have hdisj : Disjoint L M := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [hL_def, Finset.mem_filter] at hk1; rw [hM_def, Finset.mem_filter] at hk2; omega
  rw [hammingDist, hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun k _ ↦ Fin.deleteIdx j k) ?_ ?_ ?_
    · intro k hk
      rw [hL_def, Finset.mem_filter] at hk
      have hne := hk.2.2
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply] at hne
      rw [Finset.mem_sdiff, mem_diffSupp, Finset.mem_Icc]
      rcases hk.2.1 with hlt | hge
      · have hidx1 : (Fin.deleteIdx j k).val = k.val := Fin.deleteIdx_of_lt hlt
        have hidx2 : Fin.deleteIdx j' k = Fin.deleteIdx j k :=
          Fin.ext ((Fin.deleteIdx_of_lt (lt_of_lt_of_le hlt hj_le)).trans hidx1.symm)
        refine ⟨by rwa [hidx2] at hne, ?_⟩
        rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, hidx1]; omega
      · have hidx1 : (Fin.deleteIdx j k).val = k.val + 1 := Fin.deleteIdx_of_ge (by omega)
        have hidx2 : Fin.deleteIdx j' k = Fin.deleteIdx j k :=
          Fin.ext ((Fin.deleteIdx_of_ge hge).trans hidx1.symm)
        refine ⟨by rwa [hidx2] at hne, ?_⟩
        rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, hidx1]; omega
    · intro k₁ _ k₂ _ heq
      exact Fin.deleteIdx_injective j heq
    · intro p hp
      rw [Finset.mem_sdiff, mem_diffSupp, Finset.mem_Icc] at hp
      rcases lt_or_ge p.val j.val with hlt | hge
      · have hlt' : p.val < j'.val := lt_of_lt_of_le hlt hj_le
        have h1 : Fin.deleteIdx j ⟨p.val, by omega⟩ = p := Fin.ext (Fin.deleteIdx_of_lt hlt)
        have h2 : Fin.deleteIdx j' ⟨p.val, by omega⟩ = p := Fin.ext (Fin.deleteIdx_of_lt hlt')
        refine ⟨⟨p.val, by omega⟩, ?_, h1⟩
        rw [hL_def, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Or.inl hlt, ?_⟩
        rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, h1, h2]
        exact hp.1
      · have hp_gt : j'.val < p.val := by
          by_contra hnot
          exact hp.2 ⟨hge, Fin.le_iff_val_le_val.mpr (by omega)⟩
        have hge1 : j.val ≤ p.val - 1 := by omega
        have hge2 : j'.val ≤ p.val - 1 := by omega
        have h1 : Fin.deleteIdx j ⟨p.val - 1, by omega⟩ = p := by
          ext; rw [Fin.deleteIdx_of_ge hge1]; change p.val - 1 + 1 = p.val; omega
        have h2 : Fin.deleteIdx j' ⟨p.val - 1, by omega⟩ = p := by
          ext; rw [Fin.deleteIdx_of_ge hge2]; change p.val - 1 + 1 = p.val; omega
        refine ⟨⟨p.val - 1, by omega⟩, ?_, h1⟩
        rw [hL_def, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Or.inr hge2, ?_⟩
        rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, h1, h2]
        exact hp.1
  · rw [deltaRight_def, hM_def]
    congr 1; ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, TauCeti.deleteAt_apply]
    constructor
    · rintro ⟨h1, h2, hne⟩
      have hd1 : Fin.deleteIdx j k = ⟨k.val + 1, by omega⟩ := Fin.ext (Fin.deleteIdx_of_ge h1)
      have hd2 : Fin.deleteIdx j' k = ⟨k.val, by omega⟩ := Fin.ext (Fin.deleteIdx_of_lt h2)
      rw [hd1, hd2] at hne
      exact ⟨h1, h2, hne.symm⟩
    · rintro ⟨h1, h2, hne⟩
      have hd1 : Fin.deleteIdx j k = ⟨k.val + 1, by omega⟩ := Fin.ext (Fin.deleteIdx_of_ge h1)
      have hd2 : Fin.deleteIdx j' k = ⟨k.val, by omega⟩ := Fin.ext (Fin.deleteIdx_of_lt h2)
      rw [hd1, hd2]
      exact ⟨h1, h2, hne.symm⟩

/-- For $j > j'$, the Hamming distance between $\bm x_{[n]\setminus\{j\}}$ and
$\bm x'_{[n]\setminus\{j'\}}$ equals $|\mathrm{supp}(\bm x - \bm x') \setminus [j', j]| +
\Delta'_{[j', j]}$. -/
theorem hammingDist_deleteAt_of_gt {n q : ℕ} (x x' : Fin n → Fin q) {j' j : Fin n}
    (hgt : j' < j) :
    hammingDist (TauCeti.deleteAt x j) (TauCeti.deleteAt x' j') =
      (diffSupp x x' \ Finset.Icc j' j).card + deltaLeft x x' j' j := by
  rw [hammingDist_comm, hammingDist_deleteAt_of_le x' x hgt.le, diffSupp_comm,
    deltaLeft_eq_deltaRight_swap]

/-! ### Runs of a Word and Remark 1 -/

/-- Set of right endpoints of all maximal constant substrings (runs) of $\bm x \in \Sigma_q^n$:
positions $j$ where either $j$ is the last coordinate or $x_j \neq x_{j+1}$. -/
def runEndpoints {n q : ℕ} (x : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ ∀ h : j.val + 1 < n, x j ≠ x ⟨j.val + 1, h⟩)

theorem runEndpoints_def {n q : ℕ} (x : Fin n → Fin q) :
    runEndpoints x =
      Finset.univ.filter (fun j : Fin n ↦ ∀ h : j.val + 1 < n, x j ≠ x ⟨j.val + 1, h⟩) := by rfl

@[simp, grind =]
theorem mem_runEndpoints {n q : ℕ} {x : Fin n → Fin q} {j : Fin n} :
    j ∈ runEndpoints x ↔ ∀ h : j.val + 1 < n, x j ≠ x ⟨j.val + 1, h⟩ := by
  simp [runEndpoints]

theorem notMem_runEndpoints_iff {n q : ℕ} {x : Fin n → Fin q} {j : Fin n} :
    j ∉ runEndpoints x ↔ ∃ h : j.val + 1 < n, x j = x ⟨j.val + 1, h⟩ := by
  rw [mem_runEndpoints]; push Not; rfl

/-- Number of maximal constant substrings (runs) of $\bm x \in \Sigma_q^n$. -/
def numRuns {n q : ℕ} (x : Fin n → Fin q) : ℕ :=
  (runEndpoints x).card

theorem numRuns_def {n q : ℕ} (x : Fin n → Fin q) :
    numRuns x = (runEndpoints x).card := by rfl

theorem numRuns_le_length {n q : ℕ} (x : Fin n → Fin q) :
    numRuns x ≤ n := by
  simpa [numRuns] using Finset.card_le_univ (runEndpoints x)

theorem last_mem_runEndpoints {n q : ℕ} (x : Fin n → Fin q) (hn : 1 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ runEndpoints x := by
  rw [mem_runEndpoints]
  intro h
  change n - 1 + 1 < n at h
  omega

theorem numRuns_pos {n q : ℕ} (x : Fin n → Fin q) (hn : 1 ≤ n) :
    1 ≤ numRuns x := by
  rw [numRuns_def, Finset.one_le_card]
  exact ⟨⟨n - 1, by omega⟩, last_mem_runEndpoints x hn⟩

/-- Canonical strictly increasing enumeration of the run right-endpoints of $\bm x$. -/
noncomputable def runEnd {n q : ℕ} (x : Fin n → Fin q) : Fin (numRuns x) ↪o Fin n :=
  (runEndpoints x).orderEmbOfFin (numRuns_def x).symm

theorem runEnd_mem_runEndpoints {n q : ℕ} (x : Fin n → Fin q) (r : Fin (numRuns x)) :
    runEnd x r ∈ runEndpoints x :=
  Finset.orderEmbOfFin_mem (runEndpoints x) (numRuns_def x).symm r

/-- Left endpoint of the $r$-th run of $\bm x$: $0$ for $r = 0$ and $j_{r-1} + 1$ for $r > 0$. -/
noncomputable def runStart {n q : ℕ} (x : Fin n → Fin q) (r : Fin (numRuns x)) : Fin n :=
  if hr : 0 < r.val then
    have hlt : (runEnd x ⟨r.val - 1, by omega⟩).val < (runEnd x r).val :=
      (runEnd x).strictMono (Fin.mk_lt_mk.mpr (by omega))
    ⟨(runEnd x ⟨r.val - 1, by omega⟩).val + 1, by omega⟩
  else
    ⟨0, (runEnd x r).pos⟩

theorem runStart_le_runEnd {n q : ℕ} (x : Fin n → Fin q) (r : Fin (numRuns x)) :
    runStart x r ≤ runEnd x r := by
  rw [Fin.le_iff_val_le_val]
  unfold runStart
  split_ifs with hr
  · change (runEnd x ⟨r.val - 1, _⟩).val + 1 ≤ (runEnd x r).val
    have hlt : (runEnd x ⟨r.val - 1, by omega⟩).val < (runEnd x r).val :=
      (runEnd x).strictMono (Fin.mk_lt_mk.mpr (by omega))
    omega
  · exact Nat.zero_le _

/-- Closed interval $[s_r, j_r]$ of coordinates belonging to the $r$-th run of $\bm x$. -/
noncomputable def runInterval {n q : ℕ} (x : Fin n → Fin q) (r : Fin (numRuns x)) :
    Finset (Fin n) :=
  Finset.Icc (runStart x r) (runEnd x r)

@[simp, grind =]
theorem mem_runInterval {n q : ℕ} {x : Fin n → Fin q} {r : Fin (numRuns x)} {p : Fin n} :
    p ∈ runInterval x r ↔ runStart x r ≤ p ∧ p ≤ runEnd x r :=
  Finset.mem_Icc

/-- Zero-based index of the run of $\bm x$ containing coordinate $p$, equal to the number of run
right-endpoints strictly preceding $p$. -/
def runIndex {n q : ℕ} (x : Fin n → Fin q) (p : Fin n) : ℕ :=
  ((runEndpoints x).filter (fun j ↦ j < p)).card

theorem runIndex_def {n q : ℕ} (x : Fin n → Fin q) (p : Fin n) :
    runIndex x p = ((runEndpoints x).filter (fun j ↦ j < p)).card := by rfl

theorem runIndex_lt_numRuns {n q : ℕ} (x : Fin n → Fin q) (p : Fin n) :
    runIndex x p < numRuns x := by
  rw [runIndex_def, numRuns_def]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := hsub (last_mem_runEndpoints x p.pos)
  rw [Finset.mem_filter, Fin.lt_def] at hmem
  have hlt : n - 1 < p.val := hmem.2
  omega

theorem mono_runIndex {n q : ℕ} (x : Fin n → Fin q) {p₁ p₂ : Fin n} (h : p₁ ≤ p₂) :
    runIndex x p₁ ≤ runIndex x p₂ := by
  rw [runIndex_def, runIndex_def]
  exact Finset.card_le_card fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 h⟩

/-- If there is no run right-endpoint in $[a, b - 1]$, then $\bm x$ is constant on $[a, b]$. -/
theorem eq_of_disjoint_runEndpoints_Ico {n q : ℕ} {x : Fin n → Fin q} {a b : Fin n}
    (hle : a ≤ b) (hnone : ∀ j ∈ Finset.Ico a b, j ∉ runEndpoints x) :
    x a = x b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val - a.val = k := ⟨b.val - a.val, rfl⟩
  induction k generalizing a with
  | zero =>
    have hab : a = b := Fin.ext (by have : a.val ≤ b.val := hle; omega)
    rw [hab]
  | succ k ih =>
    have hab_lt : a.val < b.val := by omega
    obtain ⟨ha1, heq⟩ :=
      notMem_runEndpoints_iff.mp (hnone a (Finset.mem_Ico.mpr ⟨le_rfl, Fin.lt_def.mpr hab_lt⟩))
    have ha'_le : (⟨a.val + 1, ha1⟩ : Fin n) ≤ b :=
      Fin.le_iff_val_le_val.mpr (show a.val + 1 ≤ b.val by omega)
    have hnone' : ∀ j ∈ Finset.Ico (⟨a.val + 1, ha1⟩ : Fin n) b, j ∉ runEndpoints x :=
      fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact hnone j (Finset.mem_Ico.mpr
          ⟨le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ a.val)) hj.1, hj.2⟩)
    exact heq.trans (ih ha'_le hnone' (show b.val - (a.val + 1) = k by omega))

/-- For $j_1 \le j_2$, $\Delta_{[j_1, j_2]}$ on $(\bm x, \bm x)$ counts the run right-endpoints of
$\bm x$ in $[j_1, j_2 - 1]$, equal to $\mathrm{runIndex}(\bm x, j_2) -
\mathrm{runIndex}(\bm x, j_1)$. -/
theorem deltaRight_self_eq_runIndex_sub {n q : ℕ} (x : Fin n → Fin q) {j₁ j₂ : Fin n}
    (hle : j₁ ≤ j₂) :
    deltaRight x x j₁ j₂ = runIndex x j₂ - runIndex x j₁ := by
  have hsub_set : (runEndpoints x).filter (fun j ↦ j < j₁) ⊆
      (runEndpoints x).filter (fun j ↦ j < j₂) := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hle⟩
  rw [runIndex_def, runIndex_def, ← Finset.card_sdiff_of_subset hsub_set, deltaRight_def]
  refine Finset.card_bij (fun k _ ↦ (⟨k.val, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, mem_runEndpoints]
    refine ⟨⟨fun _ ↦ hk.2.2, Fin.lt_def.mpr hk.2.1⟩, ?_⟩
    rintro ⟨_, hlt⟩
    exact absurd (show k.val < j₁.val from hlt) (not_lt.mpr hk.1)
  · intro k₁ _ k₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro p hp
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hp
    have hp_lt : p.val < j₂.val := hp.1.2
    have hp_ge : j₁.val ≤ p.val := by
      by_contra hnot; exact hp.2 ⟨hp.1.1, Fin.lt_def.mpr (by omega)⟩
    refine ⟨⟨p.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp_ge, hp_lt, mem_runEndpoints.mp hp.1.1 (by omega)⟩

/-- Deleting positions $j$ and $j'$ in the $\lambda$-th and $\lambda'$-th runs of the same word
$\bm x$ yields subsequences at Hamming distance $|\lambda' - \lambda|$. -/
theorem hammingDist_deleteAt_self_eq_natAbs {n q : ℕ} (x : Fin n → Fin q) (j j' : Fin n) :
    hammingDist (TauCeti.deleteAt x j) (TauCeti.deleteAt x j') =
      ((runIndex x j' : ℤ) - (runIndex x j : ℤ)).natAbs := by
  rcases le_or_gt j j' with hle | hgt
  · rw [hammingDist_deleteAt_of_le x x hle]
    simp only [diffSupp_self, Finset.empty_sdiff, Finset.card_empty, zero_add]
    rw [deltaRight_self_eq_runIndex_sub x hle]
    have hmono := mono_runIndex x hle; omega
  · rw [hammingDist_comm, hammingDist_deleteAt_of_le x x hgt.le]
    simp only [diffSupp_self, Finset.empty_sdiff, Finset.card_empty, zero_add]
    rw [deltaRight_self_eq_runIndex_sub x hgt.le]
    have hmono := mono_runIndex x hgt.le; omega

/-- Predicate characterizing $j : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ as the strictly increasing
sequence of right endpoints of all maximal constant substrings (runs) of $\bm x$. -/
def IsRunEndpoints {n q m : ℕ} (x : Fin n → Fin q) (j : Fin m → Fin n) : Prop :=
  StrictMono j ∧
    ((n = 0 ∧ m = 0) ∨ (∃ _ : 1 ≤ m, (j ⟨m - 1, by omega⟩).val + 1 = n)) ∧
    (∀ r : Fin m, ∀ a b : Fin n,
      (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < a) → a ≤ j r →
      (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < b) → b ≤ j r → x a = x b) ∧
    (∀ r : Fin m, ∀ h : (j r).val + 1 < n, x (j r) ≠ x ⟨(j r).val + 1, h⟩)

theorem isRunEndpoints_def {n q m : ℕ} (x : Fin n → Fin q) (j : Fin m → Fin n) :
    IsRunEndpoints x j =
      (StrictMono j ∧
        ((n = 0 ∧ m = 0) ∨ (∃ _ : 1 ≤ m, (j ⟨m - 1, by omega⟩).val + 1 = n)) ∧
        (∀ r : Fin m, ∀ a b : Fin n,
          (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < a) → a ≤ j r →
          (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < b) → b ≤ j r → x a = x b) ∧
        (∀ r : Fin m, ∀ h : (j r).val + 1 < n, x (j r) ≠ x ⟨(j r).val + 1, h⟩)) := by rfl

/-- Equivalent characterization of `IsRunEndpoints x j`: $j$ is strictly monotone and its image is
precisely `runEndpoints x`. -/
theorem isRunEndpoints_iff_range {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n} :
    IsRunEndpoints x j ↔
      StrictMono j ∧ ∀ p : Fin n, (∃ r : Fin m, j r = p) ↔ p ∈ runEndpoints x := by
  rw [isRunEndpoints_def]
  constructor
  · rintro ⟨hmono, hend, hconst, hsep⟩
    refine ⟨hmono, fun p ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨r, rfl⟩; exact mem_runEndpoints.mpr (hsep r)
    · intro hp
      rcases hend with ⟨rfl, _⟩ | ⟨hm, hlast⟩
      · exact Fin.elim0 p
      · by_contra hnot; push Not at hnot
        let S : Finset (Fin m) := Finset.univ.filter (fun r ↦ p ≤ j r)
        have hS_ne : S.Nonempty :=
          ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.le_iff_val_le_val.mpr (by omega)⟩⟩
        let r₀ := S.min' hS_ne
        have hr₀_mem : p ≤ j r₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
        have hp_lt_jr₀ : p < j r₀ := lt_of_le_of_ne hr₀_mem (hnot r₀).symm
        have hp1 : p.val + 1 < n := by
          have := (j r₀).isLt; have : p.val < (j r₀).val := hp_lt_jr₀; omega
        let p' : Fin n := ⟨p.val + 1, hp1⟩
        have hp'_le : p' ≤ j r₀ := Fin.le_iff_val_le_val.mpr
          (show p.val + 1 ≤ (j r₀).val by have : p.val < (j r₀).val := hp_lt_jr₀; omega)
        have hprev_p : ∀ hr : 0 < r₀.val, j ⟨r₀.val - 1, by omega⟩ < p := by
          intro hr; by_contra hle
          have hmem_prev : (⟨r₀.val - 1, by omega⟩ : Fin m) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
          have hmin : (S.min' hS_ne).val ≤ r₀.val - 1 := by
            simpa [Fin.le_iff_val_le_val] using Finset.min'_le S _ hmem_prev
          have hr₀_eq : (S.min' hS_ne).val = r₀.val := rfl
          omega
        have hprev_p' : ∀ hr : 0 < r₀.val, j ⟨r₀.val - 1, by omega⟩ < p' := fun hr ↦
          lt_trans (hprev_p hr) (Fin.lt_def.mpr (Nat.lt_succ_self p.val))
        exact mem_runEndpoints.mp hp hp1 (hconst r₀ p p' hprev_p hr₀_mem hprev_p' hp'_le)
  · rintro ⟨hmono, hrange⟩
    refine ⟨hmono, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine Or.inl ⟨rfl, ?_⟩
        rcases Nat.eq_zero_or_pos m with hm0 | hm
        · exact hm0
        · exact Fin.elim0 (j ⟨0, hm⟩)
      · obtain ⟨r_last, hr_last⟩ := (hrange ⟨n - 1, by omega⟩).mpr (last_mem_runEndpoints x hn)
        have hm : 1 ≤ m := by have := r_last.isLt; omega
        refine Or.inr ⟨hm, ?_⟩
        have hle : r_last ≤ ⟨m - 1, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (show r_last.val ≤ m - 1 by omega)
        have hj_le : (j r_last).val ≤ (j ⟨m - 1, by omega⟩).val := hmono.monotone hle
        have hlast_eq : (j r_last).val = n - 1 := congrArg Fin.val hr_last
        have hj_lt := (j ⟨m - 1, by omega⟩).isLt
        omega
    · intro r a b ha1 ha2 hb1 hb2
      have hconst_to_jr : ∀ c : Fin n,
          (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < c) → c ≤ j r → x c = x (j r) := by
        intro c hc1 hc2
        refine eq_of_disjoint_runEndpoints_Ico hc2 fun p hp hp_end ↦ ?_
        rw [Finset.mem_Ico] at hp
        obtain ⟨s, rfl⟩ := (hrange p).mpr hp_end
        have hs_lt : s < r := hmono.lt_iff_lt.mp hp.2
        have hr_pos : 0 < r.val := by have := hs_lt.le; omega
        have hs_le : s ≤ ⟨r.val - 1, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (show s.val ≤ r.val - 1 by have : s.val < r.val := hs_lt; omega)
        exact not_le_of_gt (lt_of_le_of_lt (hmono.monotone hs_le) (hc1 hr_pos)) hp.1
      exact (hconst_to_jr a ha1 ha2).trans (hconst_to_jr b hb1 hb2).symm
    · intro r h
      exact mem_runEndpoints.mp ((hrange (j r)).mp ⟨r, rfl⟩) h

/-- The canonical `runEnd x` sequence satisfies `IsRunEndpoints x (runEnd x)`. -/
theorem isRunEndpoints_runEnd {n q : ℕ} (x : Fin n → Fin q) :
    IsRunEndpoints x (runEnd x) := by
  rw [isRunEndpoints_iff_range]
  refine ⟨(runEnd x).strictMono, fun p ↦ ⟨fun ⟨r, hr⟩ ↦ hr ▸ runEnd_mem_runEndpoints x r, ?_⟩⟩
  intro hp
  have hrange := Finset.range_orderEmbOfFin (runEndpoints x) (numRuns_def x).symm
  have hp_coe : p ∈ (runEndpoints x : Set (Fin n)) := hp
  rwa [← hrange] at hp_coe

/-- Uniqueness of the run-endpoint decomposition: any `IsRunEndpoints x j` has length
`m = numRuns x` and agrees pointwise with `runEnd x`. -/
theorem IsRunEndpoints.card_eq_numRuns {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) :
    m = numRuns x := by
  obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hj
  have himg : Finset.univ.image j = runEndpoints x := by ext p; simp [hrange]
  rw [numRuns_def, ← himg, Finset.card_image_of_injective _ hmono.injective,
    Finset.card_univ, Fintype.card_fin]

theorem IsRunEndpoints.eq_runEnd {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (r : Fin m) :
    j r = runEnd x ⟨r.val, r.isLt.trans_eq hj.card_eq_numRuns⟩ := by
  obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hj
  have hm := hj.card_eq_numRuns; subst hm
  have hmem : ∀ s : Fin (numRuns x), j s ∈ runEndpoints x := fun s ↦ (hrange (j s)).mp ⟨s, rfl⟩
  exact congrFun (Finset.orderEmbOfFin_unique (numRuns_def x).symm hmem hmono) r

/-- Any `IsRunEndpoints x j` covers all coordinates of $\bm x$ by constant-symbol intervals around
its run right-endpoints. -/
theorem IsRunEndpoints.const_cover {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) (p : Fin n) :
    ∃ r : Fin m, ∀ k : Fin n, min p (j r) ≤ k → k ≤ max p (j r) → x k = x (min p (j r)) := by
  have hm := hj.card_eq_numRuns
  have hlt_idx : runIndex x p < numRuns x := runIndex_lt_numRuns x p
  let r : Fin m := ⟨runIndex x p, hlt_idx.trans_eq hm.symm⟩
  refine ⟨r, ?_⟩
  have hjr : j r = runEnd x ⟨runIndex x p, hlt_idx⟩ := hj.eq_runEnd r
  have hp_le : p ≤ j r := by
    by_contra hlt; push Not at hlt
    have hsub : (Finset.Iic ⟨runIndex x p, hlt_idx⟩).map (runEnd x).toEmbedding ⊆
        (runEndpoints x).filter (fun e ↦ e < p) := fun e he ↦ by
      rw [Finset.mem_map] at he; rcases he with ⟨s, hs, rfl⟩
      have hs_le : runEnd x s ≤ j r := hjr ▸ (runEnd x).monotone (Finset.mem_Iic.mp hs)
      exact Finset.mem_filter.mpr ⟨runEnd_mem_runEndpoints x s, lt_of_le_of_lt hs_le hlt⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iic, ← runIndex_def] at hcard; omega
  have hprev : ∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p := by
    intro hr
    have hr_val : r.val = runIndex x p := rfl
    by_contra hge; push Not at hge
    have hsub : (runEndpoints x).filter (fun e ↦ e < p) ⊆
        (Finset.Iio (⟨runIndex x p - 1, by omega⟩ : Fin (numRuns x))).map
          (runEnd x).toEmbedding := fun e he ↦ by
      rw [Finset.mem_filter] at he
      obtain ⟨s_m, hs_m⟩ := (isRunEndpoints_iff_range.mp hj).2 e |>.mpr he.1
      let s : Fin (numRuns x) := ⟨s_m.val, s_m.isLt.trans_eq hm⟩
      have hs_eq : runEnd x s = e := by rw [← hj.eq_runEnd s_m, hs_m]
      rw [Finset.mem_map]
      refine ⟨s, Finset.mem_Iio.mpr ?_, hs_eq⟩
      have hj_prev : j ⟨r.val - 1, by omega⟩ = runEnd x ⟨runIndex x p - 1, by omega⟩ := by
        simpa [hr_val] using hj.eq_runEnd ⟨r.val - 1, by omega⟩
      have hlt_e : runEnd x s < runEnd x ⟨runIndex x p - 1, by omega⟩ := by
        rw [hs_eq, ← hj_prev]; exact lt_of_lt_of_le he.2 hge
      exact (runEnd x).strictMono.lt_iff_lt.mp hlt_e
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Fin.card_Iio, ← runIndex_def] at hcard; omega
  obtain ⟨_, _, hconst, _⟩ := isRunEndpoints_def x j ▸ hj
  intro k hk1 hk2
  rw [min_eq_left hp_le] at hk1 ⊢; rw [max_eq_right hp_le] at hk2
  exact hconst r k p (fun hr ↦ lt_of_lt_of_le (hprev hr) hk1) hk2 hprev hp_le

/-- If $p_1$ lies in the $r_1$-th run and $p_2$ lies in the $r_2$-th run of `IsRunEndpoints x j`,
then $d_{\mathrm{H}}(\bm x_{[n]\setminus\{p_1\}}, \bm x_{[n]\setminus\{p_2\}}) = |r_2 - r_1|$. -/
theorem hammingDist_deleteAt_self_of_mem_run {n q m : ℕ} {x : Fin n → Fin q} {j : Fin m → Fin n}
    (hj : IsRunEndpoints x j) {r₁ r₂ : Fin m} {p₁ p₂ : Fin n}
    (hp₁_lo : ∀ hr : 0 < r₁.val, j ⟨r₁.val - 1, by omega⟩ < p₁) (hp₁_hi : p₁ ≤ j r₁)
    (hp₂_lo : ∀ hr : 0 < r₂.val, j ⟨r₂.val - 1, by omega⟩ < p₂) (hp₂_hi : p₂ ≤ j r₂) :
    hammingDist (TauCeti.deleteAt x p₁) (TauCeti.deleteAt x p₂) =
      ((r₂.val : ℤ) - (r₁.val : ℤ)).natAbs := by
  have hidx : ∀ (r : Fin m) (p : Fin n),
      (∀ hr : 0 < r.val, j ⟨r.val - 1, by omega⟩ < p) → p ≤ j r → runIndex x p = r.val := by
    intro r p hlo hhi
    obtain ⟨hmono, hrange⟩ := isRunEndpoints_iff_range.mp hj
    have heq : (runEndpoints x).filter (fun e ↦ e < p) =
        (Finset.Iio r).map ⟨j, hmono.injective⟩ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hend, hlt⟩
        obtain ⟨s, rfl⟩ := (hrange _).mpr hend
        refine ⟨s, ?_, rfl⟩
        by_contra hge
        exact not_le_of_gt (lt_of_lt_of_le hlt hhi) (hmono.monotone (not_lt.mp hge))
      · rintro ⟨s, hs, rfl⟩
        have hr_pos : 0 < r.val := by have := hs.le; omega
        have hs_le : s ≤ ⟨r.val - 1, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (show s.val ≤ r.val - 1 by have : s.val < r.val := hs; omega)
        exact ⟨(hrange _).mp ⟨s, rfl⟩, lt_of_le_of_lt (hmono.monotone hs_le) (hlo hr_pos)⟩
    rw [runIndex_def, heq, Finset.card_map, Fin.card_Iio]
  rw [hammingDist_deleteAt_self_eq_natAbs, hidx r₁ p₁ hp₁_lo hp₁_hi, hidx r₂ p₂ hp₂_lo hp₂_hi]

end Papers.arxiv_2601_07547
