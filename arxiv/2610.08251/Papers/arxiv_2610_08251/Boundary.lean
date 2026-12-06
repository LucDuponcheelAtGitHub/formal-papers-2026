module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2610_08251.Defs

/-!
# Boundary Set $\Pi_K \setminus \Pi_{K^{-}}$ and the Deletion Bijection

Formalizes Section 3 of
`Character_recurrences_and_level_one_formulas_for_B2.tex`
(`arXiv:2610.08251v1`), analyzing the set difference $\Pi_K \setminus \Pi_{K^{-}}$ of admissible
colored partitions and establishing the deletion bijection:

1. **Lowered weight $K^{-}$ and generating-series difference**: `weightMinus`,
   level preservation `weightLevel_weightMinus`, sum reduction `weightMinus_fst_add_thd`, inclusion
   `admissiblePartitions_weightMinus_subset`, and the formal character difference
   `charSeries_sub_weightMinus`.
2. **Boundary degree-$-1$ triples $\mathcal{S}(K)$**: `boundaryTriples` and its
   computable finite enumeration `boundaryTriplesFinset`, the fiber characterization
   `degOneTriple_image_sdiff_eq_boundaryTriples`, and the third-coordinate projection
   `boundaryTriples_thd_image_eq`.
3. **Degree-$-2$ constraints**: `degTwoConstraints_iff` and
   `degTwoConstraints_iff_initialCondition`, rewriting the $j = 1$
   difference conditions as the initial conditions for $(k_1, c_1, k_0 + k_2 - c_1)$.
4. **Deletion bijection and degree decomposition**: `deletion_bijOn`, `deletionEquiv`, and
   `deg_eq_of_degOneTriple`.

## Main declarations

- `Papers.arxiv_2610_08251.weightMinus`: the lowered weight triple $K^{-}$.
- `Papers.arxiv_2610_08251.admissiblePartitions_weightMinus_subset`: $\Pi_{K^{-}} \subseteq
  \Pi_K$ for $k_0 + k_2 > 0$.
- `Papers.arxiv_2610_08251.charSeries_sub_weightMinus`: $\chi_K - \chi_{K^{-}}$ as the
  generating series of $\Pi_K \setminus \Pi_{K^{-}}$.
- `Papers.arxiv_2610_08251.boundaryTriples`, `Papers.arxiv_2610_08251.boundaryTriplesFinset`:
  the set $\mathcal{S}(K)$ of degree-$-1$ triples on $\Pi_K \setminus \Pi_{K^{-}}$ and its
  `Finset`.
- `Papers.arxiv_2610_08251.degOneTriple_image_sdiff_eq_boundaryTriples`,
  `Papers.arxiv_2610_08251.boundaryTriples_thd_image_eq`: image characterizations of
  $\mathcal{S}(K)$.
- `Papers.arxiv_2610_08251.degTwoConstraints_iff`,
  `Papers.arxiv_2610_08251.degTwoConstraints_iff_initialCondition`: equivalence between the $j =
  1$ difference conditions and the shifted initial conditions.
- `Papers.arxiv_2610_08251.deletion_bijOn`, `Papers.arxiv_2610_08251.deletionEquiv`,
  `Papers.arxiv_2610_08251.deg_eq_of_degOneTriple`: the deletion bijection onto $\Pi_{(k_1, c_1,
  k_0 + k_2 - c_1)}$ and degree formula.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`, Section 3):
  - `\label{D:Kminus}`: `weightMinus`, `weightLevel_weightMinus`, `weightMinus_fst_add_thd`,
    `admissiblePartitions_weightMinus_subset`.
  - `\label{E:LHS gen fun}`: `charSeries_sub_weightMinus`.
  - `\label{P:S(K)}`: `boundaryTriples`, `boundaryTriplesFinset`,
    `consTriple_zero_mem_sdiff_of_mem_boundaryTriples`,
    `degOneTriple_mem_boundaryTriples_of_mem_sdiff`,
    `degOneTriple_image_sdiff_eq_boundaryTriples`, `boundaryTriples_thd_image_eq`.
  - `\label{P:deg2 constraints}`: `degTwoConstraints_iff`,
    `degTwoConstraints_iff_initialCondition`.
  - `\label{L:deletion bijection}`: `deletion_bijOn`, `deletionEquiv`, `deg_eq_of_degOneTriple`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_08251

/-! ### The lowered weight $K^{-}$ and generating-series difference -/

/-- The lowered highest-weight coefficient triple $K^{-}$: for
$K = (k_0, k_1, k_2)$, lowers $k_2$ by $1$ and raises $k_1$ by $1$ when $k_2 > 0$, or lowers $k_0$
by $1$ and raises $k_1$ by $1$ when $k_2 = 0$ and $k_0 > 0$ (returning $K$ when $k_0 = k_2 = 0$). -/
def weightMinus (K : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if 0 < K.2.2 then (K.1, K.2.1 + 1, K.2.2 - 1)
  else if 0 < K.1 then (K.1 - 1, K.2.1 + 1, 0)
  else K

/-- Definitional unfolding of `weightMinus`. -/
lemma weightMinus_def (K : ℕ × ℕ × ℕ) :
    weightMinus K =
      if 0 < K.2.2 then (K.1, K.2.1 + 1, K.2.2 - 1)
      else if 0 < K.1 then (K.1 - 1, K.2.1 + 1, 0)
      else K :=
  rfl

/-- Evaluation of `weightMinus K` in the case $k_2 > 0$. -/
lemma weightMinus_of_k2_pos {K : ℕ × ℕ × ℕ} (hk2 : 0 < K.2.2) :
    weightMinus K = (K.1, K.2.1 + 1, K.2.2 - 1) := by
  rw [weightMinus_def, ite_eq_left hk2]

/-- Evaluation of `weightMinus K` in the case $k_2 = 0$ and $k_0 > 0$. -/
lemma weightMinus_of_k2_zero_of_k0_pos {K : ℕ × ℕ × ℕ} (hk2 : K.2.2 = 0) (hk0 : 0 < K.1) :
    weightMinus K = (K.1 - 1, K.2.1 + 1, 0) := by
  rw [weightMinus_def, hk2, ite_eq_right (Nat.lt_irrefl 0), ite_eq_left hk0]

/-- For $k_0 + k_2 > 0$, the lowered weight $K^{-}$ has the same level as $K$. -/
lemma weightLevel_weightMinus {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    weightLevel (weightMinus K) = weightLevel K := by
  by_cases hk2 : 0 < K.2.2
  · rw [weightMinus_of_k2_pos hk2, weightLevel_mk, weightLevel_def]
    omega
  · have hk2z : K.2.2 = 0 := by omega
    have hk0 : 0 < K.1 := by omega
    rw [weightMinus_of_k2_zero_of_k0_pos hk2z hk0, weightLevel_mk, weightLevel_def]
    omega

/-- For $k_0 + k_2 > 0$, the sum $k_0 + k_2$ drops by $1$ when passing from $K$ to $K^{-}$. -/
lemma weightMinus_fst_add_thd {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    (weightMinus K).1 + (weightMinus K).2.2 = K.1 + K.2.2 - 1 := by
  by_cases hk2 : 0 < K.2.2
  · rw [weightMinus_of_k2_pos hk2]
    dsimp only
    omega
  · have hk2z : K.2.2 = 0 := by omega
    have hk0 : 0 < K.1 := by omega
    rw [weightMinus_of_k2_zero_of_k0_pos hk2z hk0]
    dsimp only
    omega

private lemma weightMinus_fst_le {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    (weightMinus K).1 ≤ K.1 := by
  by_cases hk2 : 0 < K.2.2
  · rw [weightMinus_of_k2_pos hk2]
  · have hk2z : K.2.2 = 0 := by omega
    have hk0 : 0 < K.1 := by omega
    rw [weightMinus_of_k2_zero_of_k0_pos hk2z hk0]
    dsimp only
    omega

/-- For $k_0 + k_2 > 0$, every partition admissible for $K^{-}$ is admissible for $K$. -/
theorem admissiblePartitions_weightMinus_subset {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    admissiblePartitions (weightMinus K) ⊆ admissiblePartitions K := by
  intro π hπ
  rw [mem_admissiblePartitions_iff] at hπ ⊢
  refine ⟨?_, ?_⟩
  · rw [← weightLevel_weightMinus hK]
    exact hπ.1
  · have hIC := hπ.2
    rw [initialCondition_def] at hIC ⊢
    have hsum : (weightMinus K).1 + (weightMinus K).2.2 = K.1 + K.2.2 - 1 :=
      weightMinus_fst_add_thd hK
    have hfst : (weightMinus K).1 ≤ K.1 := weightMinus_fst_le hK
    omega

/-- For $k_0 + k_2 > 0$, the difference $\chi_K(\mathbf{z}, q) - \chi_{K^{-}}(\mathbf{z}, q)$
equals the generating series of $\Pi_K \setminus \Pi_{K^{-}}$. -/
theorem charSeries_sub_weightMinus {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    charSeries K - charSeries (weightMinus K) =
      partitionGeneratingSeries
        (admissiblePartitions K \ admissiblePartitions (weightMinus K)) := by
  rw [charSeries_def, charSeries_def,
    partitionGeneratingSeries_sdiff (admissiblePartitions_weightMinus_subset hK)]

/-! ### The boundary set $\mathcal{S}(K)$ of degree-$-1$ triples -/

/-- The set $\mathcal{S}(K)$ of triples $(a_1, b_1, c_1) \in \mathbb{N}^3$
satisfying the initial conditions for $K$ with at least one of the two upper bounds saturated. -/
def boundaryTriples (K : ℕ × ℕ × ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 ≤ K.1 ∧ t.2.1 + t.1 ≤ K.1 + K.2.2 ∧ t.2.2 + t.2.1 ≤ K.1 + K.2.2 ∧
    (t.2.1 + t.1 = K.1 + K.2.2 ∨ t.2.2 + t.2.1 = K.1 + K.2.2)}

/-- Definitional unfolding of `boundaryTriples`. -/
lemma boundaryTriples_def (K : ℕ × ℕ × ℕ) :
    boundaryTriples K =
      {t | t.1 ≤ K.1 ∧ t.2.1 + t.1 ≤ K.1 + K.2.2 ∧ t.2.2 + t.2.1 ≤ K.1 + K.2.2 ∧
        (t.2.1 + t.1 = K.1 + K.2.2 ∨ t.2.2 + t.2.1 = K.1 + K.2.2)} :=
  rfl

@[simp, grind =]
lemma mem_boundaryTriples_iff {K t : ℕ × ℕ × ℕ} :
    t ∈ boundaryTriples K ↔
      t.1 ≤ K.1 ∧ t.2.1 + t.1 ≤ K.1 + K.2.2 ∧ t.2.2 + t.2.1 ≤ K.1 + K.2.2 ∧
        (t.2.1 + t.1 = K.1 + K.2.2 ∨ t.2.2 + t.2.1 = K.1 + K.2.2) :=
  Iff.rfl

/-- Computable `Finset` enumeration of `boundaryTriples K`. -/
def boundaryTriplesFinset (K : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Iic K.1 ×ˢ Finset.Iic (K.1 + K.2.2) ×ˢ Finset.Iic (K.1 + K.2.2)).filter
    fun t ↦
      t.2.1 + t.1 ≤ K.1 + K.2.2 ∧
      t.2.2 + t.2.1 ≤ K.1 + K.2.2 ∧
      (t.2.1 + t.1 = K.1 + K.2.2 ∨ t.2.2 + t.2.1 = K.1 + K.2.2)

/-- Definitional unfolding of `boundaryTriplesFinset`. -/
lemma boundaryTriplesFinset_def (K : ℕ × ℕ × ℕ) :
    boundaryTriplesFinset K =
      (Finset.Iic K.1 ×ˢ Finset.Iic (K.1 + K.2.2) ×ˢ Finset.Iic (K.1 + K.2.2)).filter
        fun t ↦
          t.2.1 + t.1 ≤ K.1 + K.2.2 ∧
          t.2.2 + t.2.1 ≤ K.1 + K.2.2 ∧
          (t.2.1 + t.1 = K.1 + K.2.2 ∨ t.2.2 + t.2.1 = K.1 + K.2.2) :=
  rfl

@[simp, grind =]
lemma mem_boundaryTriplesFinset_iff {K t : ℕ × ℕ × ℕ} :
    t ∈ boundaryTriplesFinset K ↔ t ∈ boundaryTriples K := by
  rw [boundaryTriplesFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Iic, Finset.mem_Iic, Finset.mem_Iic, mem_boundaryTriples_iff]
  omega

private lemma notMem_admissiblePartitions_weightMinus_consTriple
    {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) {t : ℕ × ℕ × ℕ} (ht : t ∈ boundaryTriples K)
    (π' : ColoredPartition) :
    consTriple t π' ∉ admissiblePartitions (weightMinus K) := by
  intro hmem
  rw [mem_admissiblePartitions_iff] at hmem
  have hIC := hmem.2
  rw [initialCondition_consTriple_iff] at hIC
  have hsum : (weightMinus K).1 + (weightMinus K).2.2 = K.1 + K.2.2 - 1 :=
    weightMinus_fst_add_thd hK
  rw [mem_boundaryTriples_iff] at ht
  omega

/-- For $k_0 + k_2 > 0$, prepending any triple $t \in \mathcal{S}(K)$ to the empty partition gives
an element of $\Pi_K \setminus \Pi_{K^{-}}$. -/
theorem consTriple_zero_mem_sdiff_of_mem_boundaryTriples {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ boundaryTriples K) :
    consTriple t 0 ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) := by
  refine ⟨?_, notMem_admissiblePartitions_weightMinus_consTriple hK ht 0⟩
  rw [mem_admissiblePartitions_iff]
  have ht' := (mem_boundaryTriples_iff).mp ht
  refine ⟨?_, ?_⟩
  · have hDC : DifferenceCondition (weightLevel K) (consTriple (t.1, t.2.1, t.2.2) 0) := by
      rw [differenceCondition_consTriple_iff]
      refine ⟨?_, differenceCondition_zero (weightLevel K)⟩
      rw [partA_zero, partB_zero, partC_zero, weightLevel_def]
      omega
    exact hDC
  · rw [initialCondition_consTriple_iff]
    exact ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩

/-- Every partition in $\Pi_K \setminus \Pi_{K^{-}}$ has its degree-$-1$ triple in
$\mathcal{S}(K)$. -/
theorem degOneTriple_mem_boundaryTriples_of_mem_sdiff {K : ℕ × ℕ × ℕ} {π : ColoredPartition}
    (hπ : π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K)) :
    degOneTriple π ∈ boundaryTriples K := by
  rcases hπ with ⟨hK_mem, hKm_not⟩
  have hK : 0 < K.1 + K.2.2 := by
    by_contra hle
    have hk0 : K.1 = 0 := by omega
    have hk2 : K.2.2 = 0 := by omega
    have hwm : weightMinus K = K := by
      rw [weightMinus_def, hk2, hk0]
      simp
    rw [hwm] at hKm_not
    exact hKm_not hK_mem
  rw [mem_admissiblePartitions_iff] at hK_mem hKm_not
  have hIC : InitialCondition K π := hK_mem.2
  have hnotIC : ¬ InitialCondition (weightMinus K) π := by
    intro hICm
    apply hKm_not
    refine ⟨?_, hICm⟩
    rw [weightLevel_weightMinus hK]
    exact hK_mem.1
  rw [initialCondition_def] at hIC hnotIC
  rw [mem_boundaryTriples_iff, degOneTriple_def]
  dsimp only
  by_cases hk2 : 0 < K.2.2
  · rw [weightMinus_of_k2_pos hk2] at hnotIC
    dsimp only at hnotIC
    refine ⟨hIC.1, hIC.2.1, hIC.2.2, ?_⟩
    omega
  · have hk2z : K.2.2 = 0 := by omega
    have hk0 : 0 < K.1 := by omega
    rw [weightMinus_of_k2_zero_of_k0_pos hk2z hk0] at hnotIC
    dsimp only at hnotIC
    refine ⟨hIC.1, hIC.2.1, hIC.2.2, ?_⟩
    omega

/-- For $k_0 + k_2 > 0$, the image of $\Pi_K \setminus \Pi_{K^{-}}$ under `degOneTriple` is
$\mathcal{S}(K)$. -/
theorem degOneTriple_image_sdiff_eq_boundaryTriples {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    degOneTriple '' (admissiblePartitions K \ admissiblePartitions (weightMinus K)) =
      boundaryTriples K := by
  ext t
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact degOneTriple_mem_boundaryTriples_of_mem_sdiff hπ
  · intro ht
    exact ⟨consTriple t 0, consTriple_zero_mem_sdiff_of_mem_boundaryTriples hK ht,
      degOneTriple_consTriple t 0⟩

/-- For $k_0 + k_2 > 0$, the third coordinate $c_1$ on $\mathcal{S}(K)$ ranges over
$\{0, \dots, k_0 + k_2\}$. -/
theorem boundaryTriples_thd_image_eq {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    (fun t ↦ t.2.2) '' boundaryTriples K = Set.Iic (K.1 + K.2.2) := by
  ext i
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_boundaryTriples_iff] at ht
    simp only [Set.mem_Iic]
    omega
  · intro hi
    simp only [Set.mem_Iic] at hi
    rw [← degOneTriple_image_sdiff_eq_boundaryTriples hK]
    refine ⟨degOneTriple (consTriple (0, K.1 + K.2.2 - i, i) 0),
      ⟨consTriple (0, K.1 + K.2.2 - i, i) 0, ?_, rfl⟩, degOneTriple_consTriple _ _ ▸ rfl⟩
    refine consTriple_zero_mem_sdiff_of_mem_boundaryTriples hK ?_
    rw [mem_boundaryTriples_iff]
    dsimp only
    exact ⟨Nat.zero_le _, by omega, by omega, Or.inr (by omega)⟩

/-! ### Constraints at degree $-2$ -/

private lemma weightLevel_shifted_boundary {K t : ℕ × ℕ × ℕ} (ht : t ∈ boundaryTriples K) :
    weightLevel (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2) = weightLevel K := by
  rw [mem_boundaryTriples_iff] at ht
  rw [weightLevel_mk, weightLevel_def]
  omega

/-- For $k_0 + k_2 > 0$ and $t = (a_1, b_1, c_1) \in \mathcal{S}(K)$, the four difference
conditions at $j = 1$ on a partition `π` with degree-$-1$ triple
`t` are equivalent to $a_2 \le k_1$, $b_2 + a_2 \le k - c_1$, and $c_2 + b_2 \le k - c_1$. -/
theorem degTwoConstraints_iff {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boundaryTriples K) {π : ColoredPartition} (hdeg : degOneTriple π = t) :
    (partC π 2 + partB π 2 + partC π 1 ≤ weightLevel K ∧
     partB π 2 + partA π 2 + partC π 1 ≤ weightLevel K ∧
     partA π 2 + partC π 1 + partB π 1 ≤ weightLevel K ∧
     partA π 2 + partB π 1 + partA π 1 ≤ weightLevel K) ↔
      partA π 2 ≤ K.2.1 ∧
      partB π 2 + partA π 2 ≤ weightLevel K - t.2.2 ∧
      partC π 2 + partB π 2 ≤ weightLevel K - t.2.2 := by
  rcases K with ⟨k₀, k₁, k₂⟩
  rcases t with ⟨a₁, b₁, c₁⟩
  rw [mem_boundaryTriples_iff] at ht
  rw [degOneTriple_def, Prod.mk.injEq, Prod.mk.injEq] at hdeg
  dsimp only at ht hdeg ⊢
  rcases hdeg with ⟨hA, hB, hC⟩
  rcases ht with ⟨ht1, ht2, ht3, ht4⟩
  rw [weightLevel_mk, hA, hB, hC]
  omega

/-- Under the hypotheses of `degTwoConstraints_iff`, the four difference conditions at $j = 1$
are equivalent to the initial conditions for
$(k_1, c_1, k_0 + k_2 - c_1)$ on `shiftDown π`. -/
theorem degTwoConstraints_iff_initialCondition {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ boundaryTriples K) {π : ColoredPartition}
    (hdeg : degOneTriple π = t) :
    (partC π 2 + partB π 2 + partC π 1 ≤ weightLevel K ∧
     partB π 2 + partA π 2 + partC π 1 ≤ weightLevel K ∧
     partA π 2 + partC π 1 + partB π 1 ≤ weightLevel K ∧
     partA π 2 + partB π 1 + partA π 1 ≤ weightLevel K) ↔
      InitialCondition (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2) (shiftDown π) := by
  rw [degTwoConstraints_iff hK ht hdeg, initialCondition_def,
    partA_shiftDown, partB_shiftDown, partC_shiftDown]
  change (partA π 2 ≤ K.2.1 ∧
    partB π 2 + partA π 2 ≤ weightLevel K - t.2.2 ∧
    partC π 2 + partB π 2 ≤ weightLevel K - t.2.2) ↔
    (partA π 2 ≤ K.2.1 ∧
    partB π 2 + partA π 2 ≤ K.2.1 + (K.1 + K.2.2 - t.2.2) ∧
    partC π 2 + partB π 2 ≤ K.2.1 + (K.1 + K.2.2 - t.2.2))
  rw [mem_boundaryTriples_iff] at ht
  rw [weightLevel_def]
  omega

/-! ### Deletion bijection and degree formula -/

/-- For $k_0 + k_2 > 0$ and $t \in \mathcal{S}(K)$, prepending `t` to any partition in
$\Pi_{(k_1, c_1, k_0 + k_2 - c_1)}$ yields an element of $\Pi_K \setminus \Pi_{K^{-}}$. -/
lemma consTriple_mem_sdiff_of_mem_boundaryTriples {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ boundaryTriples K) {π' : ColoredPartition}
    (hπ' : π' ∈ admissiblePartitions (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)) :
    consTriple t π' ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) := by
  refine ⟨?_, notMem_admissiblePartitions_weightMinus_consTriple hK ht π'⟩
  rw [mem_admissiblePartitions_iff] at hπ' ⊢
  rcases hπ' with ⟨hDC', hIC'⟩
  have hw := weightLevel_shifted_boundary ht
  rw [hw] at hDC'
  have ht' := (mem_boundaryTriples_iff).mp ht
  refine ⟨?_, ?_⟩
  · have hDC : DifferenceCondition (weightLevel K) (consTriple (t.1, t.2.1, t.2.2) π') := by
      rw [differenceCondition_consTriple_iff]
      refine ⟨?_, hDC'⟩
      have h1 :
          (partC (consTriple t π') 2 + partB (consTriple t π') 2 +
            partC (consTriple t π') 1 ≤ weightLevel K ∧
           partB (consTriple t π') 2 + partA (consTriple t π') 2 +
            partC (consTriple t π') 1 ≤ weightLevel K ∧
           partA (consTriple t π') 2 + partC (consTriple t π') 1 +
            partB (consTriple t π') 1 ≤ weightLevel K ∧
           partA (consTriple t π') 2 + partB (consTriple t π') 1 +
            partA (consTriple t π') 1 ≤ weightLevel K) := by
        rw [degTwoConstraints_iff_initialCondition hK ht (degOneTriple_consTriple t π'),
          shiftDown_consTriple]
        exact hIC'
      simpa only [partA_consTriple_one, partB_consTriple_one, partC_consTriple_one,
        show (2 : ℕ+) = 1 + 1 from rfl, partA_consTriple_succ, partB_consTriple_succ,
        partC_consTriple_succ] using h1
    exact hDC
  · rw [initialCondition_consTriple_iff]
    exact ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩

/-- For $k_0 + k_2 > 0$ and $t \in \mathcal{S}(K)$, `shiftDown` restricts to a bijection from
$\{\pi \in \Pi_K \setminus \Pi_{K^{-}} \mid (a_1, b_1, c_1) = t\}$ onto
$\Pi_{(k_1, c_1, k_0 + k_2 - c_1)}$. -/
theorem deletion_bijOn {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boundaryTriples K) :
    Set.BijOn shiftDown
      {π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) | degOneTriple π = t}
      (admissiblePartitions (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro π ⟨⟨hπK, _⟩, hdeg⟩
    rw [mem_admissiblePartitions_iff] at hπK ⊢
    refine ⟨?_, ?_⟩
    · rw [weightLevel_shifted_boundary ht]
      exact differenceCondition_shiftDown hπK.1
    · rw [← degTwoConstraints_iff_initialCondition hK ht hdeg]
      simpa only [show (1 + 1 : ℕ+) = 2 from rfl] using hπK.1 1
  · rintro π₁ ⟨_, hdeg₁⟩ π₂ ⟨_, hdeg₂⟩ heq
    calc
      π₁ = consTriple (degOneTriple π₁) (shiftDown π₁) :=
        (consTriple_degOneTriple_shiftDown π₁).symm
      _ = consTriple t (shiftDown π₂) := by rw [hdeg₁, heq]
      _ = consTriple (degOneTriple π₂) (shiftDown π₂) := by rw [hdeg₂]
      _ = π₂ := consTriple_degOneTriple_shiftDown π₂
  · intro π' hπ'
    refine ⟨consTriple t π', ⟨consTriple_mem_sdiff_of_mem_boundaryTriples hK ht hπ',
      degOneTriple_consTriple t π'⟩, shiftDown_consTriple t π'⟩

/-- Explicit equivalence corresponding to `deletion_bijOn`, sending `π` to `shiftDown π` with
inverse `consTriple t`. -/
noncomputable def deletionEquiv {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boundaryTriples K) :
    {π // π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) ∧
        degOneTriple π = t} ≃
      {π' // π' ∈ admissiblePartitions (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)} where
  toFun π := ⟨shiftDown π.1, (deletion_bijOn hK ht).mapsTo π.2⟩
  invFun π' := ⟨consTriple t π'.1, consTriple_mem_sdiff_of_mem_boundaryTriples hK ht π'.2,
    degOneTriple_consTriple t π'.1⟩
  left_inv π := Subtype.ext (by
    calc
      consTriple t (shiftDown π.1) = consTriple (degOneTriple π.1) (shiftDown π.1) := by
        rw [π.2.2]
      _ = π.1 := consTriple_degOneTriple_shiftDown π.1)
  right_inv π' := Subtype.ext (shiftDown_consTriple t π'.1)

@[simp]
lemma deletionEquiv_apply {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boundaryTriples K)
    (π : {π // π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) ∧
      degOneTriple π = t}) :
    (deletionEquiv hK ht π : ColoredPartition) = shiftDown (π : ColoredPartition) :=
  rfl

@[simp]
lemma deletionEquiv_symm_apply {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boundaryTriples K)
    (π' : {π' // π' ∈ admissiblePartitions (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)}) :
    ((deletionEquiv hK ht).symm π' : ColoredPartition) = consTriple t (π' : ColoredPartition) :=
  rfl

/-- Degree decomposition for `π` with degree-$-1$ triple `t`. -/
theorem deg_eq_of_degOneTriple {π : ColoredPartition} {t : ℕ × ℕ × ℕ}
    (hdeg : degOneTriple π = t) :
    deg π = (t.1 + t.2.1 + t.2.2) + deg (shiftDown π) +
      colorCount (shiftDown π) .two + colorCount (shiftDown π) .zero +
      colorCount (shiftDown π) .negTwo := by
  conv_lhs => rw [← consTriple_degOneTriple_shiftDown π, hdeg]
  exact deg_consTriple t.1 t.2.1 t.2.2 (shiftDown π)

end Papers.arxiv_2610_08251
