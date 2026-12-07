module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2610_08251.Boundary

/-!
# Recurrence Relations and Uniqueness for $B_2^{(1)}$ Formal Characters

Formalizes Section 4 of
`Character_recurrences_and_level_one_formulas_for_B2.tex`
(`arXiv:2610.08251v1`), establishing the fixed-level recurrence system for the formal characters
$\chi_K(\mathbf{z}, q)$, the explicit formula for the polynomial coefficients
$\mathcal{P}_i(\mathbf{z}, q)$, and uniqueness of solutions:

1. **Coefficient polynomials $\mathcal{P}_i(\mathbf{z}, q)$**: `coeffPolyP` and
   vanishing of its $q^0$-constant term when $k_0 + k_2 > 0$ (`constantCoeff_coeffPolyP_of_pos`).
2. **Main character recurrences**:
   - `charSeries_sub_weightMinus_eq_sum`: for $k_0 + k_2 > 0$,
     $\chi_K(\mathbf{z}, q) - \chi_{K^{-}}(\mathbf{z}, q) = \sum_{i=0}^{k_0 + k_2}
     \mathcal{P}_i(\mathbf{z}, q)\,\chi_{(k_1, i, k_0 + k_2 - i)}(\mathbf{z}q, q)$.
   - `charSeries_zero_level_zero`: for $k_0 + k_2 = 0$,
     $\chi_{(0, k, 0)}(\mathbf{z}, q) = \chi_{(k, 0, 0)}(\mathbf{z}q, q)$.
3. **Explicit form of $\mathcal{P}_i(\mathbf{z}, q)$**:
   `coeffPolyP_explicit`.
4. **Uniqueness at fixed level**: `IsCharacterSystem`,
   `charSeries_isCharacterSystem`, `isCharacterSystem_unique`, and
   `isCharacterSystem_eq_charSeries`.

## Main declarations

- `Papers.arxiv_2610_08251.coeffPolyP`: the coefficient polynomial
  $\mathcal{P}_i(\mathbf{z}, q)$ summing over $(a_1, b_1, c_1) \in \mathcal{S}(K)$ with $c_1 = i$.
- `Papers.arxiv_2610_08251.charSeries_sub_weightMinus_eq_sum`: recurrence relation for
  $\chi_K - \chi_{K^{-}}$ when $k_0 + k_2 > 0$.
- `Papers.arxiv_2610_08251.charSeries_zero_level_zero`: base relation
  $\chi_{(0, k, 0)}(\mathbf{z}, q) = \chi_{(k, 0, 0)}(\mathbf{z}q, q)$.
- `Papers.arxiv_2610_08251.coeffPolyP_explicit`: explicit double-sum formula for
  $\mathcal{P}_i(\mathbf{z}, q)$ for $0 \le i \le k_0 + k_2$.
- `Papers.arxiv_2610_08251.IsCharacterSystem`,
  `Papers.arxiv_2610_08251.charSeries_isCharacterSystem`,
  `Papers.arxiv_2610_08251.isCharacterSystem_unique`,
  `Papers.arxiv_2610_08251.isCharacterSystem_eq_charSeries`,
  `Papers.arxiv_2610_08251.isCharacterSystem_of_zCoeff_zero`: characterization and uniqueness of
  the formal characters at fixed level $k$.
- `Papers.arxiv_2610_08251.IsLiteralCharacterSystem`,
  `Papers.arxiv_2610_08251.literalCharacterSystem_not_unique`: literal statement of Theorem 4.3
  and counterexample showing non-uniqueness without the $\mathbf{z}^0$-normalization.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`, Section 4):
  - Equation (4.2): `coeffPolyP`, `constantCoeff_coeffPolyP_of_pos`.
  - Theorem 4.1, Equations (4.1) and (4.3):
    `charSeries_sub_weightMinus_eq_sum`, `charSeries_zero_level_zero`.
  - Corollary 4.2, Equation (4.4): `coeffPolyP_explicit`.
  - Theorem 4.3: `IsCharacterSystem`, `charSeries_isCharacterSystem`,
    `isCharacterSystem_unique`, `isCharacterSystem_eq_charSeries`,
    `isCharacterSystem_of_zCoeff_zero`, `IsLiteralCharacterSystem`,
    `literalCharacterSystem_not_unique`.

## Formalization Notes

- `Character_recurrences_and_level_one_formulas_for_B2.tex:558-560` (Theorem 4.3) states uniqueness
  using only the $q^0$-constant term condition $[q^0]\chi_K(\mathbf{z}, q) = 1$, which is
  underdetermined (`literalCharacterSystem_not_unique` exhibits $(1 + q)\chi_K$ as a distinct
  solution to `IsLiteralCharacterSystem`). The paper's proof (`L587-588`) implicitly uses
  $[z_1^0 z_2^0 z_3^0]\chi_K(\mathbf{z}, q) = 1$ (`zCoeff 0 (χ K) = 1`), included in
  `IsCharacterSystem` (and shown in `isCharacterSystem_of_zCoeff_zero` to already imply the
  $q^0$-constant term condition together with the recurrences).
-/

public section

namespace Papers.arxiv_2610_08251

/-! ### Coefficient polynomials $\mathcal{P}_i(\mathbf{z}, q)$ and the main recurrences -/

/-- The polynomial coefficient $\mathcal{P}_i(\mathbf{z}, q)$ summing
$z_1^{a_1} z_2^{b_1} z_3^{c_1} q^{a_1 + b_1 + c_1}$ over all boundary triples
$(a_1, b_1, c_1) \in \mathcal{S}(K)$ with $c_1 = i$. -/
@[expose] noncomputable def coeffPolyP (K : ℕ × ℕ × ℕ) (i : ℕ) :
    PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  ∑ t ∈ (boundaryTriplesFinset K).filter (fun t ↦ t.2.2 = i),
    PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
      PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)

/-- Definitional unfolding of `coeffPolyP`. -/
lemma coeffPolyP_def (K : ℕ × ℕ × ℕ) (i : ℕ) :
    coeffPolyP K i =
      ∑ t ∈ (boundaryTriplesFinset K).filter (fun t ↦ t.2.2 = i),
        PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
          PowerSeries.X ^ (t.1 + t.2.1 + t.2.2) :=
  rfl

/-- When $k_0 + k_2 > 0$, every triple $(a_1, b_1, c_1) \in \mathcal{S}(K)$ satisfies
$a_1 + b_1 + c_1 \ge 1$, so $\mathcal{P}_i(\mathbf{z}, q)$ has zero $q^0$-constant term. -/
lemma constantCoeff_coeffPolyP_of_pos {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) (i : ℕ) :
    PowerSeries.constantCoeff (coeffPolyP K i) = 0 := by
  rw [coeffPolyP_def, map_sum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hmem : t ∈ boundaryTriples K :=
    mem_boundaryTriplesFinset_iff.mp (Finset.mem_filter.mp ht).1
  rw [mem_boundaryTriples_iff] at hmem
  have hpos : t.1 + t.2.1 + t.2.2 ≠ 0 := by omega
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hpos, mul_zero]

private lemma coeff_zero_coeffPolyP_of_pos {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) (i : ℕ) :
    PowerSeries.coeff 0 (coeffPolyP K i) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_coeffPolyP_of_pos hK i

private lemma boundaryTripleFiber_generatingSeries {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ boundaryTriples K) :
    partitionGeneratingSeries
        {π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) |
          degOneTriple π = t} =
      PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
        PowerSeries.X ^ (t.1 + t.2.1 + t.2.2) *
        shiftQ (charSeries (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)) := by
  rw [charSeries_def, shiftQ_def]
  refine partitionGeneratingSeries_bijOn_shift (deletion_bijOn hK ht) t.1 t.2.1 t.2.2
    (fun _ ↦ 1) ?_ ?_ ?_ ?_
  · intro π hπ
    have h1 := colorCount_shiftDown π .two
    have hdeg := hπ.2
    rw [degOneTriple_def, Prod.mk.injEq, Prod.mk.injEq] at hdeg
    change colorCount (shiftDown π) .two + partA π 1 = colorCount π .two at h1
    omega
  · intro π hπ
    have h1 := colorCount_shiftDown π .zero
    have hdeg := hπ.2
    rw [degOneTriple_def, Prod.mk.injEq, Prod.mk.injEq] at hdeg
    change colorCount (shiftDown π) .zero + partB π 1 = colorCount π .zero at h1
    rw [← hdeg.2.1, add_comm]
    exact h1.symm
  · intro π hπ
    have h1 := colorCount_shiftDown π .negTwo
    have hdeg := hπ.2
    rw [degOneTriple_def, Prod.mk.injEq, Prod.mk.injEq] at hdeg
    change colorCount (shiftDown π) .negTwo + partC π 1 = colorCount π .negTwo at h1
    rw [← hdeg.2.2, add_comm]
    exact h1.symm
  · intro π hπ
    have hd := deg_eq_of_degOneTriple hπ.2
    simp only [one_mul]
    omega

/-- Main recurrence relation: for $K = (k_0, k_1, k_2)$ with
$k_0 + k_2 > 0$,
$$\chi_K(\mathbf{z}, q) - \chi_{K^{-}}(\mathbf{z}, q) =
  \sum_{i = 0}^{k_0 + k_2} \mathcal{P}_i(\mathbf{z}, q)\,
  \chi_{(k_1, i, k_0 + k_2 - i)}(\mathbf{z}q, q).$$ -/
theorem charSeries_sub_weightMinus_eq_sum {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2) :
    charSeries K - charSeries (weightMinus K) =
      ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
        coeffPolyP K i * shiftQ (charSeries (K.2.1, i, K.1 + K.2.2 - i)) := by
  rw [charSeries_sub_weightMinus hK]
  have hunion :
      admissiblePartitions K \ admissiblePartitions (weightMinus K) =
        ⋃ t ∈ boundaryTriplesFinset K,
          {π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) |
            degOneTriple π = t} := by
    ext π
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_boundaryTriplesFinset_iff]
    constructor
    · intro hπ
      exact ⟨degOneTriple π, degOneTriple_mem_boundaryTriples_of_mem_sdiff hπ, hπ, rfl⟩
    · rintro ⟨t, _, hπ, _⟩
      exact hπ
  have hdisj :
      ((boundaryTriplesFinset K : Set (ℕ × ℕ × ℕ))).PairwiseDisjoint
        (fun t ↦ {π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) |
          degOneTriple π = t}) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro π h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [hunion, partitionGeneratingSeries_biUnion (boundaryTriplesFinset K) _ hdisj]
  have hterms :
      (∑ t ∈ boundaryTriplesFinset K,
        partitionGeneratingSeries
          {π ∈ admissiblePartitions K \ admissiblePartitions (weightMinus K) |
            degOneTriple π = t}) =
      ∑ t ∈ boundaryTriplesFinset K,
        (PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
          PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)) *
          shiftQ (charSeries (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact boundaryTripleFiber_generatingSeries hK (mem_boundaryTriplesFinset_iff.mp ht)
  rw [hterms]
  have hfib :
      (∑ t ∈ boundaryTriplesFinset K,
        (PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
          PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)) *
          shiftQ (charSeries (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2))) =
      ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
        ∑ t ∈ (boundaryTriplesFinset K).filter (fun t ↦ t.2.2 = i),
          (PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
            PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)) *
            shiftQ (charSeries (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2)) := by
    refine (Finset.sum_fiberwise_of_maps_to (s := boundaryTriplesFinset K)
      (t := Finset.range (K.1 + K.2.2 + 1)) (g := fun t ↦ t.2.2) ?_ _).symm
    intro t ht
    have hmem := mem_boundaryTriples_iff.mp (mem_boundaryTriplesFinset_iff.mp ht)
    exact Finset.mem_range.mpr (by omega)
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr :
      (∑ t ∈ (boundaryTriplesFinset K).filter (fun t ↦ t.2.2 = i),
        (PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
          PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)) *
          shiftQ (charSeries (K.2.1, t.2.2, K.1 + K.2.2 - t.2.2))) =
      ∑ t ∈ (boundaryTriplesFinset K).filter (fun t ↦ t.2.2 = i),
        (PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
          PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)) *
          shiftQ (charSeries (K.2.1, i, K.1 + K.2.2 - i)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [hcongr, ← Finset.sum_mul, coeffPolyP_def]

/-- Base relation: for $k_0 + k_2 = 0$, $K = (0, k, 0)$ and
$$\chi_{(0, k, 0)}(\mathbf{z}, q) = \chi_{(k, 0, 0)}(\mathbf{z}q, q).$$ -/
theorem charSeries_zero_level_zero (k : ℕ) :
    charSeries (0, k, 0) = shiftQ (charSeries (k, 0, 0)) := by
  rw [charSeries_def, charSeries_def, shiftQ_def]
  have h0 := partitionGeneratingSeries_bijOn_shift
    (S := admissiblePartitions (0, k, 0)) (T := admissiblePartitions (k, 0, 0))
    (f := shiftDown) ?_ 0 0 0 (fun _ ↦ 1) ?_ ?_ ?_ ?_
  · simpa using h0
  · refine ⟨?_, ?_, ?_⟩
    · intro π hπ
      rw [mem_admissiblePartitions_iff, differenceCondition_def, initialCondition_def,
        weightLevel_mk] at hπ ⊢
      rcases hπ with ⟨hdc, ha1, hba1, hcb1⟩
      dsimp only at ha1 hba1 hcb1
      have ha1z : partA π 1 = 0 := by omega
      have hb1z : partB π 1 = 0 := by omega
      have hc1z : partC π 1 = 0 := by omega
      refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
      · have hdcj := hdc (j + 1)
        simp only [partA_shiftDown, partB_shiftDown, partC_shiftDown]
        omega
      · have hdc1 := hdc 1
        simp only [partA_shiftDown]
        omega
      · have hdc1 := hdc 1
        simp only [partA_shiftDown, partB_shiftDown]
        omega
      · have hdc1 := hdc 1
        simp only [partB_shiftDown, partC_shiftDown]
        omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      rw [mem_admissiblePartitions_iff, initialCondition_def] at hπ₁ hπ₂
      have h1 := hπ₁.2; have h2 := hπ₂.2
      dsimp only at h1 h2
      have ht₁ : degOneTriple π₁ = (0, 0, 0) := by
        rw [degOneTriple_def]; ext <;> dsimp only <;> omega
      have ht₂ : degOneTriple π₂ = (0, 0, 0) := by
        rw [degOneTriple_def]; ext <;> dsimp only <;> omega
      rw [← consTriple_degOneTriple_shiftDown π₁, ← consTriple_degOneTriple_shiftDown π₂,
        ht₁, ht₂, heq]
    · intro π' hπ'
      rw [mem_admissiblePartitions_iff, differenceCondition_def, initialCondition_def,
        weightLevel_mk] at hπ'
      rcases hπ' with ⟨hdc', ha1', hba1', hcb1'⟩
      dsimp only at ha1' hba1' hcb1'
      refine ⟨consTriple (0, 0, 0) π', ?_, shiftDown_consTriple _ _⟩
      rw [mem_admissiblePartitions_iff, differenceCondition_consTriple_iff,
        initialCondition_consTriple_iff, weightLevel_mk]
      refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, fun j ↦ ?_⟩, ?_, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
      · have hdcj := hdc' j; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
  · intro π hπ
    rw [mem_admissiblePartitions_iff, initialCondition_def] at hπ
    have h1 := colorCount_shiftDown π .two
    change colorCount (shiftDown π) .two + partA π 1 = colorCount π .two at h1
    dsimp only at hπ
    omega
  · intro π hπ
    rw [mem_admissiblePartitions_iff, initialCondition_def] at hπ
    have h1 := colorCount_shiftDown π .zero
    change colorCount (shiftDown π) .zero + partB π 1 = colorCount π .zero at h1
    dsimp only at hπ
    omega
  · intro π hπ
    rw [mem_admissiblePartitions_iff, initialCondition_def] at hπ
    have h1 := colorCount_shiftDown π .negTwo
    change colorCount (shiftDown π) .negTwo + partC π 1 = colorCount π .negTwo at h1
    dsimp only at hπ
    omega
  · intro π hπ
    rw [mem_admissiblePartitions_iff, initialCondition_def] at hπ
    dsimp only at hπ
    have ht : degOneTriple π = (0, 0, 0) := by
      rw [degOneTriple_def]; ext <;> dsimp only <;> omega
    have hd := deg_eq_of_degOneTriple ht
    dsimp only at hd
    simp only [one_mul]
    omega

/-! ### Explicit formula for $\mathcal{P}_i(\mathbf{z}, q)$ -/

private noncomputable def boundaryTerm (t : ℕ × ℕ × ℕ) :
    PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  PowerSeries.C (zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2) *
    PowerSeries.X ^ (t.1 + t.2.1 + t.2.2)

/-- Explicit formula for the coefficient polynomial $\mathcal{P}_i(\mathbf{z}, q)$: for $0 \le i
\le k_0 + k_2$,
$$\mathcal{P}_i(\mathbf{z}, q) = z_3^i \left[
  q^{k_0 + k_2 + i} \sum_{a_1 = i}^{k_0} z_2^{k_0 + k_2 - a_1} z_1^{a_1}
  + z_2^{k_0 + k_2 - i} q^{k_0 + k_2} \sum_{a_1 = 0}^{\min(i - 1, k_0)} (z_1 q)^{a_1}
\right].$$
Here the first sum is indexed by `Finset.Icc i K.1` (empty when $i > k_0$) and the second sum is
indexed by `Finset.range (min i (K.1 + 1))` (empty when $i = 0$). -/
theorem coeffPolyP_explicit (K : ℕ × ℕ × ℕ) {i : ℕ} (hi : i ≤ K.1 + K.2.2) :
    coeffPolyP K i =
      PowerSeries.C (zVar 2 ^ i) *
        (PowerSeries.X ^ (K.1 + K.2.2 + i) *
            ∑ a₁ ∈ Finset.Icc i K.1,
              PowerSeries.C (zVar 1 ^ (K.1 + K.2.2 - a₁) * zVar 0 ^ a₁) +
          PowerSeries.C (zVar 1 ^ (K.1 + K.2.2 - i)) *
            PowerSeries.X ^ (K.1 + K.2.2) *
            ∑ a₁ ∈ Finset.range (min i (K.1 + 1)),
              (PowerSeries.C (zVar 0) * PowerSeries.X) ^ a₁) := by
  let S := (boundaryTriplesFinset K).filter (fun t ↦ t.2.2 = i)
  let S₁ := S.filter (fun t ↦ t.2.1 + t.1 = K.1 + K.2.2)
  let S₂ := S.filter (fun t ↦ ¬ (t.2.1 + t.1 = K.1 + K.2.2))
  have hsplit : ∑ t ∈ S, boundaryTerm t = ∑ t ∈ S₁, boundaryTerm t + ∑ t ∈ S₂, boundaryTerm t :=
    (Finset.sum_filter_add_sum_filter_not S (fun t ↦ t.2.1 + t.1 = K.1 + K.2.2) boundaryTerm).symm
  have hsum₁ :
      ∑ t ∈ S₁, boundaryTerm t =
        PowerSeries.C (zVar 2 ^ i) * PowerSeries.X ^ (K.1 + K.2.2 + i) *
          ∑ a₁ ∈ Finset.Icc i K.1,
            PowerSeries.C (zVar 1 ^ (K.1 + K.2.2 - a₁) * zVar 0 ^ a₁) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun t _ ↦ t.1) (fun a₁ _ ↦ (a₁, K.1 + K.2.2 - a₁, i)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hsat⟩
      rcases Finset.mem_filter.mp htS with ⟨htB, hc⟩
      have hmem := mem_boundaryTriples_iff.mp (mem_boundaryTriplesFinset_iff.mp htB)
      exact Finset.mem_Icc.mpr ⟨by omega, hmem.1⟩
    · intro a₁ ha₁
      rcases Finset.mem_Icc.mp ha₁ with ⟨hia, hak⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl⟩, ?_⟩
      · rw [mem_boundaryTriplesFinset_iff, mem_boundaryTriples_iff]
        dsimp only
        exact ⟨hak, by omega, by omega, Or.inl (by omega)⟩
      · dsimp only; omega
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hsat⟩
      rcases Finset.mem_filter.mp htS with ⟨_, hc⟩
      ext <;> dsimp only <;> omega
    · intro _ _; rfl
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hsat⟩
      rcases Finset.mem_filter.mp htS with ⟨_, hc⟩
      have hb : t.2.1 = K.1 + K.2.2 - t.1 := by omega
      have hdeg : t.1 + t.2.1 + t.2.2 = K.1 + K.2.2 + i := by omega
      have hmon :
          zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2 =
            zVar 2 ^ i * (zVar 1 ^ (K.1 + K.2.2 - t.1) * zVar 0 ^ t.1) := by
        rw [hc, hb]; ring
      dsimp only [boundaryTerm]
      rw [hdeg, hmon, map_mul, pow_add]
      ring
  have hsum₂ :
      ∑ t ∈ S₂, boundaryTerm t =
        PowerSeries.C (zVar 2 ^ i) * PowerSeries.C (zVar 1 ^ (K.1 + K.2.2 - i)) *
          PowerSeries.X ^ (K.1 + K.2.2) *
          ∑ a₁ ∈ Finset.range (min i (K.1 + 1)),
            (PowerSeries.C (zVar 0) * PowerSeries.X) ^ a₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun t _ ↦ t.1) (fun a₁ _ ↦ (a₁, K.1 + K.2.2 - i, i)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hnsat⟩
      rcases Finset.mem_filter.mp htS with ⟨htB, hc⟩
      have hmem := mem_boundaryTriples_iff.mp (mem_boundaryTriplesFinset_iff.mp htB)
      exact Finset.mem_range.mpr (by omega)
    · intro a₁ ha₁
      have ha₁' := Finset.mem_range.mp ha₁
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, rfl⟩, ?_⟩
      · rw [mem_boundaryTriplesFinset_iff, mem_boundaryTriples_iff]
        dsimp only
        exact ⟨by omega, by omega, by omega, Or.inr (by omega)⟩
      · dsimp only; omega
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hnsat⟩
      rcases Finset.mem_filter.mp htS with ⟨htB, hc⟩
      have hmem := mem_boundaryTriples_iff.mp (mem_boundaryTriplesFinset_iff.mp htB)
      ext <;> dsimp only <;> omega
    · intro _ _; rfl
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hnsat⟩
      rcases Finset.mem_filter.mp htS with ⟨htB, hc⟩
      have hmem := mem_boundaryTriples_iff.mp (mem_boundaryTriplesFinset_iff.mp htB)
      have hb : t.2.1 = K.1 + K.2.2 - i := by omega
      have hdeg : t.1 + t.2.1 + t.2.2 = (K.1 + K.2.2) + t.1 := by omega
      have hmon :
          zVar 0 ^ t.1 * zVar 1 ^ t.2.1 * zVar 2 ^ t.2.2 =
            zVar 2 ^ i * zVar 1 ^ (K.1 + K.2.2 - i) * zVar 0 ^ t.1 := by
        rw [hc, hb]; ring
      dsimp only [boundaryTerm]
      rw [hdeg, hmon, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add, mul_pow]
      ring
  change ∑ t ∈ S, boundaryTerm t = _
  rw [hsplit, hsum₁, hsum₂]
  ring

/-! ### Uniqueness of formal characters at fixed level -/

/-- A family $\chi : \mathbb{N}^3 \to \mathbb{Z}[z_1, z_2, z_3][[q]]$ satisfies the level-`k`
character system if every weight $K$ of level $k$ has $q^0$-constant
term $1$ and $\mathbf{z}^0$-constant term $1$, the main recurrence holds
whenever $k_0 + k_2 > 0$, and the base relation holds for $(0, k, 0)$. -/
@[expose]
def IsCharacterSystem (k : ℕ)
    (χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)) : Prop :=
  (∀ K, weightLevel K = k → PowerSeries.constantCoeff (χ K) = 1) ∧
  (∀ K, weightLevel K = k → zCoeff 0 (χ K) = 1) ∧
  (∀ K, weightLevel K = k → 0 < K.1 + K.2.2 →
    χ K - χ (weightMinus K) =
      ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
        coeffPolyP K i * shiftQ (χ (K.2.1, i, K.1 + K.2.2 - i))) ∧
  χ (0, k, 0) = shiftQ (χ (k, 0, 0))

/-- Definitional unfolding of `IsCharacterSystem`. -/
lemma isCharacterSystem_def (k : ℕ)
    (χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    IsCharacterSystem k χ ↔
      (∀ K, weightLevel K = k → PowerSeries.constantCoeff (χ K) = 1) ∧
      (∀ K, weightLevel K = k → zCoeff 0 (χ K) = 1) ∧
      (∀ K, weightLevel K = k → 0 < K.1 + K.2.2 →
        χ K - χ (weightMinus K) =
          ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
            coeffPolyP K i * shiftQ (χ (K.2.1, i, K.1 + K.2.2 - i))) ∧
      χ (0, k, 0) = shiftQ (χ (k, 0, 0)) :=
  Iff.rfl

/-- The formal character family `charSeries` satisfies `IsCharacterSystem k` for every level
$k \in \mathbb{N}$. -/
theorem charSeries_isCharacterSystem (k : ℕ) : IsCharacterSystem k charSeries :=
  ⟨fun K _ ↦ constantCoeff_charSeries K,
   fun K _ ↦ zCoeff_charSeries_zero K,
   fun _ _ hK ↦ charSeries_sub_weightMinus_eq_sum hK,
   charSeries_zero_level_zero k⟩

private lemma coeff_shiftQ_eq_of_lt {d m : ℕ} (hm : m ≤ d)
    {f g : PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (ih : ∀ d' ≤ d, PowerSeries.coeff d' f = PowerSeries.coeff d' g) :
    PowerSeries.coeff m (shiftQ f) = PowerSeries.coeff m (shiftQ g) := by
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftQ, coeff_coeff_shiftQ]
  split_ifs with hle
  · exact congrArg (fun p ↦ p.coeff e) (ih (m - (e 0 + e 1 + e 2)) (by omega))
  · rfl

private lemma coeff_coeffPolyP_mul_shiftQ_eq {K : ℕ × ℕ × ℕ} (hK : 0 < K.1 + K.2.2)
    (i d : ℕ) {f g : PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (ih : ∀ d' < d, PowerSeries.coeff d' f = PowerSeries.coeff d' g) :
    PowerSeries.coeff d (coeffPolyP K i * shiftQ f) =
      PowerSeries.coeff d (coeffPolyP K i * shiftQ g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpadd := Finset.mem_antidiagonal.mp hp
  rcases p with ⟨a, b⟩
  rcases a with _ | a
  · rw [coeff_zero_coeffPolyP_of_pos hK i, zero_mul, zero_mul]
  · have hb : b < d := by dsimp only at hpadd; omega
    congr 1
    exact coeff_shiftQ_eq_of_lt (le_refl b) fun d' hd' ↦ ih d' (lt_of_le_of_lt hd' hb)

private lemma coeff_shiftQ_eq_of_zCoeff_zero_eq_one {d : ℕ} (hd : 0 < d)
    {f g : PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (hf0 : zCoeff 0 f = 1) (hg0 : zCoeff 0 g = 1)
    (ih : ∀ d' < d, PowerSeries.coeff d' f = PowerSeries.coeff d' g) :
    PowerSeries.coeff d (shiftQ f) = PowerSeries.coeff d (shiftQ g) := by
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  by_cases he : e = 0
  · subst he
    have hfd : (PowerSeries.coeff d f).coeff 0 = 0 := by
      have h1 := congrArg (PowerSeries.coeff d) hf0
      rw [coeff_zCoeff, PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hd)] at h1
      exact h1
    have hgd : (PowerSeries.coeff d g).coeff 0 = 0 := by
      have h1 := congrArg (PowerSeries.coeff d) hg0
      rw [coeff_zCoeff, PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hd)] at h1
      exact h1
    rw [coeff_coeff_shiftQ, coeff_coeff_shiftQ]
    simp [hfd, hgd]
  · have hepos : 0 < e 0 + e 1 + e 2 := by
      by_contra hle
      apply he
      ext i
      fin_cases i <;> simp <;> omega
    rw [coeff_coeff_shiftQ, coeff_coeff_shiftQ]
    split_ifs with hle
    · exact congrArg (fun p ↦ p.coeff e) (ih (d - (e 0 + e 1 + e 2)) (by omega))
    · rfl

private lemma coeff_eq_along_weightMinus {k d : ℕ}
    {χ₁ χ₂ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (h₁ : IsCharacterSystem k χ₁) (h₂ : IsCharacterSystem k χ₂)
    (hzero : PowerSeries.coeff d (χ₁ (0, k, 0)) = PowerSeries.coeff d (χ₂ (0, k, 0)))
    (ih : ∀ d' < d, ∀ K', weightLevel K' = k →
      PowerSeries.coeff d' (χ₁ K') = PowerSeries.coeff d' (χ₂ K')) :
    ∀ s K, weightLevel K = k → K.1 + K.2.2 = s →
      PowerSeries.coeff d (χ₁ K) = PowerSeries.coeff d (χ₂ K) := by
  intro s
  induction s with
  | zero =>
    intro K hK hs
    have hKeq : K = (0, k, 0) := by
      rcases K with ⟨k₀, k₁, k₂⟩
      rw [weightLevel_mk] at hK
      dsimp only at hs
      ext <;> dsimp only <;> omega
    rw [hKeq]
    exact hzero
  | succ s ihs =>
    intro K hK hs
    have hpos : 0 < K.1 + K.2.2 := by omega
    have hwm_lvl : weightLevel (weightMinus K) = k := by
      rw [weightLevel_weightMinus hpos, hK]
    have hwm_sum : (weightMinus K).1 + (weightMinus K).2.2 = s := by
      rw [weightMinus_fst_add_thd hpos]; omega
    have hwm_eq := ihs (weightMinus K) hwm_lvl hwm_sum
    have hrec₁ := congrArg (PowerSeries.coeff d) (h₁.2.2.1 K hK hpos)
    have hrec₂ := congrArg (PowerSeries.coeff d) (h₂.2.2.1 K hK hpos)
    rw [map_sub, map_sum] at hrec₁ hrec₂
    have hrhs :
        (∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
          PowerSeries.coeff d
            (coeffPolyP K i * shiftQ (χ₁ (K.2.1, i, K.1 + K.2.2 - i)))) =
        ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
          PowerSeries.coeff d
            (coeffPolyP K i * shiftQ (χ₂ (K.2.1, i, K.1 + K.2.2 - i))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ K.1 + K.2.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine coeff_coeffPolyP_mul_shiftQ_eq hpos i d ?_
      intro d' hd'
      refine ih d' hd' (K.2.1, i, K.1 + K.2.2 - i) ?_
      rw [weightLevel_mk, ← hK, weightLevel_def]
      omega
    have hsub :
        PowerSeries.coeff d (χ₁ K) - PowerSeries.coeff d (χ₁ (weightMinus K)) =
          PowerSeries.coeff d (χ₂ K) - PowerSeries.coeff d (χ₂ (weightMinus K)) := by
      rw [hrec₁, hrec₂, hrhs]
    rw [hwm_eq] at hsub
    exact sub_left_inj.mp hsub

/-- Uniqueness theorem: any two families $\chi_1, \chi_2$ satisfying the
level-`k` character system (`IsCharacterSystem k`) agree at every weight $K$ of level $k$. -/
theorem isCharacterSystem_unique {k : ℕ}
    {χ₁ χ₂ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (h₁ : IsCharacterSystem k χ₁) (h₂ : IsCharacterSystem k χ₂)
    {K : ℕ × ℕ × ℕ} (hK : weightLevel K = k) :
    χ₁ K = χ₂ K := by
  have hcoeff : ∀ d, ∀ K', weightLevel K' = k →
      PowerSeries.coeff d (χ₁ K') = PowerSeries.coeff d (χ₂ K') := by
    intro d
    refine Nat.strong_induction_on d fun d ih ↦ ?_
    rcases d with _ | d₀
    · intro K' hK'
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h₁.1 K' hK', h₂.1 K' hK']
    · have hzero : PowerSeries.coeff (d₀ + 1) (χ₁ (0, k, 0)) =
          PowerSeries.coeff (d₀ + 1) (χ₂ (0, k, 0)) := by
        rw [h₁.2.2.2, h₂.2.2.2]
        have hk00 : weightLevel (k, 0, 0) = k := by simp
        exact coeff_shiftQ_eq_of_zCoeff_zero_eq_one (Nat.succ_pos d₀)
          (h₁.2.1 (k, 0, 0) hk00) (h₂.2.1 (k, 0, 0) hk00)
          (fun d' hd' ↦ ih d' hd' (k, 0, 0) hk00)
      intro K' hK'
      exact coeff_eq_along_weightMinus h₁ h₂ hzero ih (K'.1 + K'.2.2) K' hK' rfl
  exact PowerSeries.ext fun d ↦ hcoeff d K hK

/-- Any solution $\chi$ to the level-`k` character system agrees with `charSeries` at every weight
$K$ of level $k$. -/
theorem isCharacterSystem_eq_charSeries {k : ℕ}
    {χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (hχ : IsCharacterSystem k χ) {K : ℕ × ℕ × ℕ} (hK : weightLevel K = k) :
    χ K = charSeries K :=
  isCharacterSystem_unique hχ (charSeries_isCharacterSystem k) hK

private lemma constantCoeff_shiftQ_of_zCoeff_zero
    {f : PowerSeries (MvPolynomial (Fin 3) ℤ)} (hf : zCoeff 0 f = 1) :
    PowerSeries.constantCoeff (shiftQ f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  rw [coeff_coeff_shiftQ]
  by_cases he : e = 0
  · subst he
    have h0 : (PowerSeries.constantCoeff f).coeff 0 = 1 := by
      have h := congrArg (PowerSeries.coeff 0) hf
      rw [coeff_zCoeff, PowerSeries.coeff_one, ite_eq_left rfl,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
      exact h
    simp [h0]
  · have hepos : 0 < e 0 + e 1 + e 2 := by
      by_contra hle
      apply he
      ext i
      fin_cases i <;> simp <;> omega
    have hnot : ¬ e 0 + e 1 + e 2 ≤ 0 := by omega
    rw [ite_eq_right hnot, MvPolynomial.one_def, MvPolynomial.coeff_monomial,
      ite_eq_right (Ne.symm he)]

/-- The empty-partition normalization `zCoeff 0 (χ K) = 1` together with the recurrences (4.1) and
(4.3) already implies the $q^0$-constant term condition `PowerSeries.constantCoeff (χ K) = 1` for
every level-`k` weight `K`. -/
theorem isCharacterSystem_of_zCoeff_zero {k : ℕ}
    {χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (hz : ∀ K, weightLevel K = k → zCoeff 0 (χ K) = 1)
    (hrec : ∀ K, weightLevel K = k → 0 < K.1 + K.2.2 →
      χ K - χ (weightMinus K) =
        ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
          coeffPolyP K i * shiftQ (χ (K.2.1, i, K.1 + K.2.2 - i)))
    (hbase : χ (0, k, 0) = shiftQ (χ (k, 0, 0))) :
    IsCharacterSystem k χ := by
  have hconst_all : ∀ s K, weightLevel K = k → K.1 + K.2.2 = s →
      PowerSeries.constantCoeff (χ K) = 1 := by
    intro s
    induction s with
    | zero =>
      intro K hK hs
      have hKeq : K = (0, k, 0) := by
        rcases K with ⟨k₀, k₁, k₂⟩
        rw [weightLevel_mk] at hK
        dsimp only at hs
        ext <;> dsimp only <;> omega
      rw [hKeq, hbase]
      exact constantCoeff_shiftQ_of_zCoeff_zero (hz (k, 0, 0) (by simp))
    | succ s ihs =>
      intro K hK hs
      have hpos : 0 < K.1 + K.2.2 := by omega
      have hwm_lvl : weightLevel (weightMinus K) = k := by
        rw [weightLevel_weightMinus hpos, hK]
      have hwm_sum : (weightMinus K).1 + (weightMinus K).2.2 = s := by
        rw [weightMinus_fst_add_thd hpos]; omega
      have hwm_eq := ihs (weightMinus K) hwm_lvl hwm_sum
      have h0 := congrArg PowerSeries.constantCoeff (hrec K hK hpos)
      rw [map_sub, map_sum] at h0
      have hrhs :
          (∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
            PowerSeries.constantCoeff
              (coeffPolyP K i * shiftQ (χ (K.2.1, i, K.1 + K.2.2 - i)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_mul, constantCoeff_coeffPolyP_of_pos hpos i, zero_mul]
      rw [hrhs, sub_eq_zero] at h0
      exact h0.trans hwm_eq
  exact ⟨fun K hK ↦ hconst_all (K.1 + K.2.2) K hK rfl, hz, hrec, hbase⟩

/-- Literal character-system predicate from Theorem 4.3
(`Character_recurrences_and_level_one_formulas_for_B2.tex:558-560`), requiring only the
$q^0$-constant term condition `PowerSeries.constantCoeff (χ K) = 1` alongside the recurrences
(4.1) and (4.3), without `zCoeff 0 (χ K) = 1`. -/
@[expose] def IsLiteralCharacterSystem (k : ℕ)
    (χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)) : Prop :=
  (∀ K, weightLevel K = k → PowerSeries.constantCoeff (χ K) = 1) ∧
  (∀ K, weightLevel K = k → 0 < K.1 + K.2.2 →
    χ K - χ (weightMinus K) =
      ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
        coeffPolyP K i * shiftQ (χ (K.2.1, i, K.1 + K.2.2 - i))) ∧
  χ (0, k, 0) = shiftQ (χ (k, 0, 0))

/-- Definitional unfolding of `IsLiteralCharacterSystem`. -/
lemma isLiteralCharacterSystem_def (k : ℕ)
    (χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)) :
    IsLiteralCharacterSystem k χ ↔
      (∀ K, weightLevel K = k → PowerSeries.constantCoeff (χ K) = 1) ∧
      (∀ K, weightLevel K = k → 0 < K.1 + K.2.2 →
        χ K - χ (weightMinus K) =
          ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
            coeffPolyP K i * shiftQ (χ (K.2.1, i, K.1 + K.2.2 - i))) ∧
      χ (0, k, 0) = shiftQ (χ (k, 0, 0)) :=
  Iff.rfl

/-- Every solution to `IsCharacterSystem k` satisfies `IsLiteralCharacterSystem k`. -/
lemma isLiteralCharacterSystem_of_isCharacterSystem {k : ℕ}
    {χ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ)}
    (h : IsCharacterSystem k χ) : IsLiteralCharacterSystem k χ :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The formal character family `charSeries` satisfies `IsLiteralCharacterSystem k`. -/
theorem charSeries_isLiteralCharacterSystem (k : ℕ) :
    IsLiteralCharacterSystem k charSeries :=
  isLiteralCharacterSystem_of_isCharacterSystem (charSeries_isCharacterSystem k)

/-- Rescaling `charSeries` by `1 + q` preserves `IsLiteralCharacterSystem k` for every level
`k`. -/
lemma mul_one_add_X_isLiteralCharacterSystem (k : ℕ) :
    IsLiteralCharacterSystem k (fun K ↦ (1 + PowerSeries.X) * charSeries K) := by
  have hs : shiftQ (1 + PowerSeries.X) = 1 + PowerSeries.X := by
    rw [map_add, map_one, shiftQ_def, shiftZ_X]
  refine ⟨?_, ?_, ?_⟩
  · intro K _
    rw [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul,
      constantCoeff_charSeries]
  · intro K _ hK
    calc
      (1 + PowerSeries.X) * charSeries K - (1 + PowerSeries.X) * charSeries (weightMinus K)
        = (1 + PowerSeries.X) * (charSeries K - charSeries (weightMinus K)) := by ring
      _ = (1 + PowerSeries.X) *
          ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
            coeffPolyP K i * shiftQ (charSeries (K.2.1, i, K.1 + K.2.2 - i)) := by
          rw [charSeries_sub_weightMinus_eq_sum hK]
      _ = ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
          (1 + PowerSeries.X) *
            (coeffPolyP K i * shiftQ (charSeries (K.2.1, i, K.1 + K.2.2 - i))) := by
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (K.1 + K.2.2 + 1),
          coeffPolyP K i *
            shiftQ ((1 + PowerSeries.X) * charSeries (K.2.1, i, K.1 + K.2.2 - i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, hs]
          ring
  · dsimp only
    rw [map_mul, hs, charSeries_zero_level_zero]

/-- Counterexample to the literal uniqueness claim of Theorem 4.3
(`Character_recurrences_and_level_one_formulas_for_B2.tex:558-560`): for every level `k : ℕ`,
`charSeries` and `fun K ↦ (1 + q) * charSeries K` are two distinct solutions to
`IsLiteralCharacterSystem k`. -/
theorem literalCharacterSystem_not_unique (k : ℕ) :
    ∃ χ₁ χ₂ : ℕ × ℕ × ℕ → PowerSeries (MvPolynomial (Fin 3) ℤ),
      IsLiteralCharacterSystem k χ₁ ∧ IsLiteralCharacterSystem k χ₂ ∧
        ∃ K, weightLevel K = k ∧ χ₁ K ≠ χ₂ K := by
  refine ⟨charSeries, fun K ↦ (1 + PowerSeries.X) * charSeries K,
    charSeries_isLiteralCharacterSystem k, mul_one_add_X_isLiteralCharacterSystem k,
    (0, k, 0), by simp, ?_⟩
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  dsimp only at h1
  have hX : PowerSeries.coeff 1 (PowerSeries.X * charSeries (0, k, 0)) = 1 := by
    rw [← pow_one (PowerSeries.X : PowerSeries (MvPolynomial (Fin 3) ℤ)),
      PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [add_mul, one_mul, map_add, hX] at h1
  have h01 : (0 : MvPolynomial (Fin 3) ℤ) = 1 := by
    simpa using congrArg (· - PowerSeries.coeff 1 (charSeries (0, k, 0))) h1
  exact zero_ne_one h01

end Papers.arxiv_2610_08251
