module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05368.CayleyQuotient

/-!
# Exactness of Goemans–Linial SDP from Low-Order Abelian Characters

This module formalizes the low-order character exactness theory, lossless quotient rounding for
character image sizes `q ∈ {2, 3, 4}`, group-exponent exactness criteria, order-four kernel
suboptimality on the four-cycle, cubelike and exponent-three hyperplane optimality, and the
`k`-dimensional Boolean hypercube benchmark from `arXiv:2609.05368v1` under standard Lean axioms:

1. **Character-metric feasibility characterization**: Goemans–Linial SDP feasibility of `charMetric`
   for characters with `charImageCard χ ≤ 4`, exact equivalence `IsGLFeasible (charMetric χ) ↔
   charImageCard χ ≤ 4`, and the group-level characterization that every character metric on a
   finite Abelian group `Γ` is Goemans–Linial feasible if and only if `AddMonoid.exponent Γ ≤ 4`.
2. **Lossless quotient rounding at low order**: lifted half-circle cuts `charFourHalf0` and
   `charFourHalf1` with density `1 / 2` and pointwise decomposition
   `charMetric χ = 2 * cutMetric (charFourHalf0 χ) + 2 * cutMetric (charFourHalf1 χ)` at image size
   `4`, exact kernel-cut sparsity `cutSparsity (charKer χ) = charLapEigenvalue S χ` at image sizes
   `2` and `3`, average half-circle sparsity identity at image size `4`, and the lossless rounding
   bound `roundVal S hS_ne hS_symm χ ≤ charLapEigenvalue S χ` for all nontrivial characters with
   `charImageCard χ ≤ 4`.
3. **Spectral, SDP, and cut exactness**: coincidence `lambda2 = glSDP = sparsestCut` whenever a
   nontrivial bottom character attaining `lambda2` has image size at most `4` (together with
   explicit kernel optimality for `q ∈ {2, 3}` and half-circle optimality for `q = 4`), universal
   exactness over groups with `AddMonoid.exponent Γ ≤ 4`, and explicit verification on `C_4` that
   the order-four character kernel has sparsity `4 / 3` whereas `lambda2 = glSDP = sparsestCut = 1`
   is achieved by the half-circle cut `zmodFourHalf0`.
4. **Cubelike graphs, exponent three, and hypercube benchmark**: exactness and optimal kernel
   hyperplane existence for arbitrary cubelike Cayley graphs over `Fin k → ZMod 2` and groups of
   exponent `3`, and explicit computation of `lambda2 = glSDP = sparsestCut = 2 / k` on the
   connected `k`-dimensional hypercube `hypercubeCayley k`.

## Main declarations

- `Papers.arxiv_2609_05368.isGLFeasible_charMetric_of_le_four`,
  `Papers.arxiv_2609_05368.isGLFeasible_charMetric_iff_le_four`,
  `Papers.arxiv_2609_05368.forall_isGLFeasible_charMetric_iff_exponent_le_four`
- `Papers.arxiv_2609_05368.charFourHalf0`,
  `Papers.arxiv_2609_05368.charFourHalf1`,
  `Papers.arxiv_2609_05368.charMetric_eq_two_mul_cutMetric_charFourHalf`,
  `Papers.arxiv_2609_05368.cutSparsity_charKer_of_charImageCard_eq_two`,
  `Papers.arxiv_2609_05368.cutSparsity_charKer_of_charImageCard_eq_three`,
  `Papers.arxiv_2609_05368.charLapEigenvalue_eq_avg_cutSparsity_charFourHalf`,
  `Papers.arxiv_2609_05368.roundVal_le_min_cutSparsity_charFourHalf`,
  `Papers.arxiv_2609_05368.roundVal_le_charLapEigenvalue_of_le_four`
- `Papers.arxiv_2609_05368.exactness_of_bottom_charImageCard_le_four`,
  `Papers.arxiv_2609_05368.low_order_character_exactness_full`,
  `Papers.arxiv_2609_05368.IsValidCayleyMultiset.exactness_of_bottom_charImageCard_le_four`,
  `Papers.arxiv_2609_05368.IsValidCayleyMultiset.low_order_character_exactness`,
  `Papers.arxiv_2609_05368.exactness_of_exponent_le_four`,
  `Papers.arxiv_2609_05368.IsValidCayleyMultiset.exactness_of_exponent_le_four`
- `Papers.arxiv_2609_05368.cayleyCycleFourMultiset`,
  `Papers.arxiv_2609_05368.cayleyCycleFour`,
  `Papers.arxiv_2609_05368.cutSparsity_cayleyCycleFour_charKer`,
  `Papers.arxiv_2609_05368.lambda2_cayleyCycleFour`,
  `Papers.arxiv_2609_05368.glSDP_cayleyCycleFour`,
  `Papers.arxiv_2609_05368.sparsestCut_cayleyCycleFour`,
  `Papers.arxiv_2609_05368.cutSparsity_cayleyCycleFour_zmodFourHalf0`
- `Papers.arxiv_2609_05368.IsValidCayleyMultiset.cubelike_exactness`,
  `Papers.arxiv_2609_05368.IsValidCayleyMultiset.exists_optimal_charKer_cubelike`,
  `Papers.arxiv_2609_05368.exists_optimal_charKer_of_exponent_eq_three`,
  `Papers.arxiv_2609_05368.hypercubeMultiset`,
  `Papers.arxiv_2609_05368.hypercubeCayley`,
  `Papers.arxiv_2609_05368.lambda2_hypercubeCayley`,
  `Papers.arxiv_2609_05368.glSDP_hypercubeCayley`,
  `Papers.arxiv_2609_05368.sparsestCut_hypercubeCayley`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 1:
  `low_order_character_exactness_full`, `IsValidCayleyMultiset.low_order_character_exactness`,
  `exactness_of_exponent_le_four`, `IsValidCayleyMultiset.exactness_of_exponent_le_four`.
- Section 4.1:
  `isGLFeasible_charMetric_of_le_four`, `isGLFeasible_charMetric_iff_le_four`,
  `forall_isGLFeasible_charMetric_iff_exponent_le_four`.
- Section 4.2 (Lemma 4.5, and `C_4` order-four kernel example on lines 758–760):
  `charFourHalf0`, `charFourHalf1`, `charMetric_eq_two_mul_cutMetric_charFourHalf`,
  `cutSparsity_charKer_of_charImageCard_eq_two`, `cutSparsity_charKer_of_charImageCard_eq_three`,
  `charLapEigenvalue_eq_avg_cutSparsity_charFourHalf`, `roundVal_le_min_cutSparsity_charFourHalf`,
  `roundVal_le_charLapEigenvalue_of_le_four`, `exactness_of_bottom_charImageCard_le_four`,
  `cayleyCycleFour`, `cutNumerator_cayleyCycleFour_charKer`,
  `cutDenominator_cayleyCycleFour_charKer`, `cutSparsity_cayleyCycleFour_charKer`,
  `lambda2_cayleyCycleFour`, `glSDP_cayleyCycleFour`, `sparsestCut_cayleyCycleFour`,
  `cutSparsity_cayleyCycleFour_zmodFourHalf0`.
- Section 6.1 (cubelike graphs and exponent three, lines 1193–1197):
  `exponent_pi_zmod_two`, `IsValidCayleyMultiset.cubelike_exactness`,
  `IsValidCayleyMultiset.exists_optimal_charKer_cubelike`,
  `exists_optimal_charKer_of_exponent_eq_three`, `hypercubeCayley`, `isConnected_hypercubeCayley`,
  `lambda2_hypercubeCayley`, `glSDP_hypercubeCayley`, `sparsestCut_hypercubeCayley`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_05368

/-! ### 1. Feasibility Characterization for Character Metrics -/

section CharacterFeasibility

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- On a finite Abelian group `Γ`, every character image cardinality `charImageCard χ` is bounded
above by the group exponent `AddMonoid.exponent Γ`. -/
theorem charImageCard_le_exponent (χ : AddChar Γ ℂ) :
    charImageCard χ ≤ AddMonoid.exponent Γ :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite)
    (charImageCard_dvd_exponent χ)

/-- Every character metric whose image has size at most `4` is feasible for the Goemans–Linial SDP
relaxation. -/
theorem isGLFeasible_charMetric_of_le_four {χ : AddChar Γ ℂ} (hq : charImageCard χ ≤ 4) :
    IsGLFeasible (charMetric χ) := by
  refine ⟨isSquaredEuclidean_charMetric χ, fun x y z ↦ ?_⟩
  simp_rw [charMetric_eq_chordalDist_charPhase]
  exact chordalDist_triangle_of_le_four hq (charPhase χ x) (charPhase χ y) (charPhase χ z)

/-- The character metric `charMetric χ` on a finite Abelian group is Goemans–Linial feasible if and
only if `charImageCard χ ≤ 4`. -/
theorem isGLFeasible_charMetric_iff_le_four (χ : AddChar Γ ℂ) :
    IsGLFeasible (charMetric χ) ↔ charImageCard χ ≤ 4 := by
  refine ⟨fun hfeas ↦ ?_, isGLFeasible_charMetric_of_le_four⟩
  rcases lt_or_ge (charImageCard χ) 2 with hlt | h2
  · omega
  · refine (chordalDist_triangle_iff_le_four h2).mp fun a b c ↦ ?_
    obtain ⟨x, rfl⟩ := charPhase_surjective χ a
    obtain ⟨y, rfl⟩ := charPhase_surjective χ b
    obtain ⟨z, rfl⟩ := charPhase_surjective χ c
    simp_rw [← charMetric_eq_chordalDist_charPhase]
    exact hfeas.2 x y z

/-- Any character whose image has size at least `5` induces a squared Euclidean semimetric that
violates Goemans–Linial triangle-inequality feasibility. -/
theorem not_isGLFeasible_charMetric_of_five_le {χ : AddChar Γ ℂ} (hq : 5 ≤ charImageCard χ) :
    ¬ IsGLFeasible (charMetric χ) := by
  rw [isGLFeasible_charMetric_iff_le_four]
  omega

end CharacterFeasibility

section GroupExponentFeasibility

/-- Every complex character metric on a finite Abelian group `Γ` is Goemans–Linial feasible if and
only if the group exponent satisfies `AddMonoid.exponent Γ ≤ 4`. -/
theorem forall_isGLFeasible_charMetric_iff_exponent_le_four (Γ : Type*) [AddCommGroup Γ]
    [Finite Γ] :
    (∀ χ : AddChar Γ ℂ, IsGLFeasible (charMetric χ)) ↔ AddMonoid.exponent Γ ≤ 4 := by
  cases nonempty_fintype Γ
  constructor
  · intro hall
    obtain ⟨χ, hχ⟩ := exists_charImageCard_eq_exponent Γ
    exact hχ ▸ (isGLFeasible_charMetric_iff_le_four χ).mp (hall χ)
  · intro hexp χ
    exact isGLFeasible_charMetric_of_le_four ((charImageCard_le_exponent χ).trans hexp)

end GroupExponentFeasibility

/-! ### 2. Lossless Quotient Rounding for Image Sizes Two, Three, and Four -/

section MetricLinearityHelpers

private lemma metricNumerator_const_mul {V : Type*} [Fintype V] (H : RegularMultigraph V) (c : ℝ)
    (d : V → V → ℝ) :
    H.metricNumerator (fun x y ↦ c * d x y) = c * H.metricNumerator d := by
  rw [RegularMultigraph.metricNumerator_def, RegularMultigraph.metricNumerator_def]
  have hsum : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (c * d x y)) =
      c * ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * d x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsum]
  ring

private lemma metricNumerator_add {V : Type*} [Fintype V] (H : RegularMultigraph V)
    (d₁ d₂ : V → V → ℝ) :
    H.metricNumerator (fun x y ↦ d₁ x y + d₂ x y) =
      H.metricNumerator d₁ + H.metricNumerator d₂ := by
  rw [RegularMultigraph.metricNumerator_def, RegularMultigraph.metricNumerator_def,
    RegularMultigraph.metricNumerator_def]
  have hsum : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * (d₁ x y + d₂ x y)) =
      (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * d₁ x y) +
        ∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * d₂ x y := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum, mul_add]

end MetricLinearityHelpers

section LowOrderZModGeometry

private def zmodHalf0 (q : ℕ) : Set (ZMod q) :=
  {a : ZMod q | a.val = 0 ∨ a.val = 1}

private def zmodHalf1 (q : ℕ) : Set (ZMod q) :=
  {a : ZMod q | a.val = 1 ∨ a.val = 2}

private lemma zmodHalf0_four_eq : zmodHalf0 4 = zmodFourHalf0 := by
  have h : ∀ a : ZMod 4, (a.val = 0 ∨ a.val = 1) ↔ (a = 0 ∨ a = 1) := by decide
  ext a; simp only [zmodHalf0, Set.mem_ofPred_eq, mem_zmodFourHalf0_iff]; exact h a

private lemma zmodHalf1_four_eq : zmodHalf1 4 = zmodFourHalf1 := by
  have h : ∀ a : ZMod 4, (a.val = 1 ∨ a.val = 2) ↔ (a = 1 ∨ a = 2) := by decide
  ext a; simp only [zmodHalf1, Set.mem_ofPred_eq, mem_zmodFourHalf1_iff]; exact h a

/-- The first half-circle cut `zmodFourHalf0 = {0, 1}` on `ZMod 4` is nontrivial. -/
theorem isNontrivialCut_zmodFourHalf0 : IsNontrivialCut zmodFourHalf0 := by
  refine ⟨⟨0, by simp⟩, fun huniv ↦ ?_⟩
  have h2 : (2 : ZMod 4) ∈ zmodFourHalf0 := huniv ▸ Set.mem_univ 2
  have hnot : (2 : ZMod 4) ∉ zmodFourHalf0 := by decide
  exact hnot h2

/-- The second half-circle cut `zmodFourHalf1 = {1, 2}` on `ZMod 4` is nontrivial. -/
theorem isNontrivialCut_zmodFourHalf1 : IsNontrivialCut zmodFourHalf1 := by
  refine ⟨⟨1, by simp⟩, fun huniv ↦ ?_⟩
  have h0 : (0 : ZMod 4) ∈ zmodFourHalf1 := huniv ▸ Set.mem_univ 0
  have hnot : (0 : ZMod 4) ∉ zmodFourHalf1 := by decide
  exact hnot h0

private lemma sum_zmod_three {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    (∑ x : ZMod 3, g x) = g 0 + g 1 + g 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private lemma sum_zmod_four {M : Type*} [AddCommMonoid M] (g : ZMod 4 → M) :
    (∑ x : ZMod 4, g x) = g 0 + g 1 + g 2 + g 3 := by
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- The first half-circle cut `zmodFourHalf0` on `ZMod 4` has uniform vertex density `1 / 2`. -/
theorem cutDensity_zmodFourHalf0 : cutDensity zmodFourHalf0 = 1 / 2 := by
  rw [cutDensity_def, ← sum_cutInd, ZMod.card, sum_zmod_four]
  have h0 : (0 : ZMod 4) ∈ zmodFourHalf0 := by decide
  have h1 : (1 : ZMod 4) ∈ zmodFourHalf0 := by decide
  have h2 : (2 : ZMod 4) ∉ zmodFourHalf0 := by decide
  have h3 : (3 : ZMod 4) ∉ zmodFourHalf0 := by decide
  rw [cutInd_of_mem h0, cutInd_of_mem h1, cutInd_of_notMem h2, cutInd_of_notMem h3]
  norm_num

/-- The second half-circle cut `zmodFourHalf1` on `ZMod 4` has uniform vertex density `1 / 2`. -/
theorem cutDensity_zmodFourHalf1 : cutDensity zmodFourHalf1 = 1 / 2 := by
  rw [cutDensity_def, ← sum_cutInd, ZMod.card, sum_zmod_four]
  have h0 : (0 : ZMod 4) ∉ zmodFourHalf1 := by decide
  have h1 : (1 : ZMod 4) ∈ zmodFourHalf1 := by decide
  have h2 : (2 : ZMod 4) ∈ zmodFourHalf1 := by decide
  have h3 : (3 : ZMod 4) ∉ zmodFourHalf1 := by decide
  rw [cutInd_of_notMem h0, cutInd_of_mem h1, cutInd_of_mem h2, cutInd_of_notMem h3]
  norm_num

/-- The first half-circle cut `zmodFourHalf0` on `ZMod 4` has separation denominator `1 / 2`. -/
theorem cutDenominator_zmodFourHalf0 : cutDenominator zmodFourHalf0 = 1 / 2 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_zmodFourHalf0]
  norm_num

/-- The second half-circle cut `zmodFourHalf1` on `ZMod 4` has separation denominator `1 / 2`. -/
theorem cutDenominator_zmodFourHalf1 : cutDenominator zmodFourHalf1 = 1 / 2 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_zmodFourHalf1]
  norm_num

private lemma chordalDist_two_eq_four_mul_cutMetric (a b : ZMod 2) :
    chordalDist 2 a b = 4 * cutMetric ({0} : Set (ZMod 2)) a b := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hd01 : chordalDist 2 0 1 = 4 := by
    have hv : (1 : ZMod 2).val = 1 := rfl
    rw [chordalDist_eq_two_mul_one_sub_cos, sub_zero, hv]
    push_cast
    have hangle : 2 * Real.pi * (1 : ℝ) / (2 : ℝ) = Real.pi := by ring
    rw [hangle, Real.cos_pi]
    norm_num
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · simp
  · simp [h10, hd01]
  · rw [chordalDist_comm, hd01]
    simp [h10]
  · simp

private lemma chordalDist_eq_four_mul_cutMetric_of_eq_two {q : ℕ} [NeZero q] (hq : q = 2)
    (a b : ZMod q) :
    chordalDist q a b = 4 * cutMetric ({0} : Set (ZMod q)) a b := by
  subst hq
  exact chordalDist_two_eq_four_mul_cutMetric a b

private lemma sum_cutMetric_zmod_three_singleton_zero (a : ZMod 3) :
    (∑ u : ZMod 3, cutMetric ({0} : Set (ZMod 3)) u (u + a)) =
      (2 / 9 : ℝ) * ∑ u : ZMod 3, chordalDist 3 u (u + a) := by
  have h3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have hshift : ∀ u : ZMod 3, chordalDist 3 u (u + a) = chordalDist 3 0 a := fun u ↦ by
    simpa using chordalDist_add_left u 0 a
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rcases h3 a with rfl | rfl | rfl
  · simp
  · rw [chordalDist_three_of_ne h10.symm, sum_zmod_three]
    have h01 : (0 : ZMod 3) + 1 = 1 := by decide
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    rw [h01, h11, h21]
    simp [h10, h20]
    norm_num
  · rw [chordalDist_three_of_ne h20.symm, sum_zmod_three]
    have h02 : (0 : ZMod 3) + 2 = 2 := by decide
    have h12 : (1 : ZMod 3) + 2 = 0 := by decide
    have h22 : (2 : ZMod 3) + 2 = 1 := by decide
    rw [h02, h12, h22]
    simp [h10, h20]
    norm_num

private lemma cutNumerator_zmod_three_singleton_zero {q : ℕ} [NeZero q] (hq : q = 3)
    {T : Multiset (ZMod q)} (hT_ne : T ≠ 0) (hT_symm : IsSymmMultiset T) :
    (cayleyMultigraph T hT_ne hT_symm).cutNumerator ({0} : Set (ZMod q)) =
      (4 / 9 : ℝ) * charLapEigenvalue T ZMod.stdAddChar := by
  subst hq
  have hpull : ∀ (S : Multiset (ZMod 3)) (c : ℝ) (f : ZMod 3 → ℝ),
      (S.map fun a ↦ c * f a).sum = c * (S.map f).sum := fun S c f ↦ by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a U ih => simp [ih, mul_add]
  have hnum_eq :
      (cayleyMultigraph T hT_ne hT_symm).metricNumerator (cutMetric ({0} : Set (ZMod 3))) =
        (2 / 9 : ℝ) * (cayleyMultigraph T hT_ne hT_symm).metricNumerator (chordalDist 3) := by
    rw [metricNumerator_cayleyMultigraph_eq_sum_map, metricNumerator_cayleyMultigraph_eq_sum_map]
    simp_rw [sum_cutMetric_zmod_three_singleton_zero]
    have hrew : (fun a : ZMod 3 ↦
          (1 / (Fintype.card (ZMod 3) : ℝ)) *
            ((2 / 9 : ℝ) * ∑ u : ZMod 3, chordalDist 3 u (u + a))) =
        fun a ↦ (2 / 9 : ℝ) * ((1 / (Fintype.card (ZMod 3) : ℝ)) *
          ∑ u : ZMod 3, chordalDist 3 u (u + a)) := by
      ext a
      ring
    rw [hrew, hpull]
    ring
  have hchord : chordalDist 3 = charMetric (ZMod.stdAddChar (N := 3)) := by
    ext a b; rw [chordalDist_def, charMetric_apply]
  rw [(cayleyMultigraph T hT_ne hT_symm).cutNumerator_eq_metricNumerator_cutMetric, hnum_eq,
    hchord, metricNumerator_charMetric hT_ne hT_symm]
  ring

private lemma isNontrivialCut_zmodHalf_of_eq_four {q : ℕ} (hq : q = 4) :
    IsNontrivialCut (zmodHalf0 q) ∧ IsNontrivialCut (zmodHalf1 q) := by
  subst hq
  rw [zmodHalf0_four_eq, zmodHalf1_four_eq]
  exact ⟨isNontrivialCut_zmodFourHalf0, isNontrivialCut_zmodFourHalf1⟩

private lemma cutDensity_zmodHalf_of_eq_four {q : ℕ} [NeZero q] (hq : q = 4) :
    cutDensity (zmodHalf0 q) = 1 / 2 ∧ cutDensity (zmodHalf1 q) = 1 / 2 := by
  subst hq
  rw [zmodHalf0_four_eq, zmodHalf1_four_eq]
  exact ⟨cutDensity_zmodFourHalf0, cutDensity_zmodFourHalf1⟩

private lemma chordalDist_eq_two_mul_zmodHalf_of_eq_four {q : ℕ} [NeZero q] (hq : q = 4)
    (a b : ZMod q) :
    chordalDist q a b =
      2 * cutMetric (zmodHalf0 q) a b + 2 * cutMetric (zmodHalf1 q) a b := by
  subst hq
  rw [zmodHalf0_four_eq, zmodHalf1_four_eq, chordalDist_four_eq_two_mul_halfCircle,
    cutMetric_apply, cutMetric_apply, cutInd_def, cutInd_def, cutInd_def, cutInd_def]

end LowOrderZModGeometry

section LowOrderRounding

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- First lifted half-circle cut $\{x \in \Gamma \mid \mathrm{charPhase}_\chi(x) \in \{0, 1\}\}$
associated with a complex additive character `χ`. -/
noncomputable def charFourHalf0 (χ : AddChar Γ ℂ) : Set Γ :=
  {x : Γ | (charPhase χ x).val = 0 ∨ (charPhase χ x).val = 1}

/-- Definitional unfolding of `charFourHalf0`. -/
theorem charFourHalf0_def (χ : AddChar Γ ℂ) :
    charFourHalf0 χ = {x : Γ | (charPhase χ x).val = 0 ∨ (charPhase χ x).val = 1} :=
  by rfl

/-- Membership characterization for `charFourHalf0 χ`. -/
@[simp, grind =]
theorem mem_charFourHalf0_iff {χ : AddChar Γ ℂ} {x : Γ} :
    x ∈ charFourHalf0 χ ↔ (charPhase χ x).val = 0 ∨ (charPhase χ x).val = 1 :=
  by rfl

/-- Second lifted half-circle cut $\{x \in \Gamma \mid \mathrm{charPhase}_\chi(x) \in \{1, 2\}\}$
associated with a complex additive character `χ`. -/
noncomputable def charFourHalf1 (χ : AddChar Γ ℂ) : Set Γ :=
  {x : Γ | (charPhase χ x).val = 1 ∨ (charPhase χ x).val = 2}

/-- Definitional unfolding of `charFourHalf1`. -/
theorem charFourHalf1_def (χ : AddChar Γ ℂ) :
    charFourHalf1 χ = {x : Γ | (charPhase χ x).val = 1 ∨ (charPhase χ x).val = 2} :=
  by rfl

/-- Membership characterization for `charFourHalf1 χ`. -/
@[simp, grind =]
theorem mem_charFourHalf1_iff {χ : AddChar Γ ℂ} {x : Γ} :
    x ∈ charFourHalf1 χ ↔ (charPhase χ x).val = 1 ∨ (charPhase χ x).val = 2 :=
  by rfl

private lemma charFourHalf0_eq_pullback (χ : AddChar Γ ℂ) :
    charFourHalf0 χ = charPullback χ (zmodHalf0 (charImageCard χ)) := by
  ext x; simp [charFourHalf0, zmodHalf0, mem_charPullback_iff]

private lemma charFourHalf1_eq_pullback (χ : AddChar Γ ℂ) :
    charFourHalf1 χ = charPullback χ (zmodHalf1 (charImageCard χ)) := by
  ext x; simp [charFourHalf1, zmodHalf1, mem_charPullback_iff]

/-- When `charImageCard χ = 4`, `charFourHalf0 χ` is the pullback `charPullback χ B₀` of a
nontrivial cyclic-quotient cut `B₀` of uniform density `1 / 2`. -/
theorem exists_charPullback_eq_charFourHalf0 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    ∃ B₀ : Set (ZMod (charImageCard χ)),
      IsNontrivialCut B₀ ∧ cutDensity B₀ = 1 / 2 ∧ charFourHalf0 χ = charPullback χ B₀ :=
  ⟨zmodHalf0 (charImageCard χ), (isNontrivialCut_zmodHalf_of_eq_four hq).1,
    (cutDensity_zmodHalf_of_eq_four hq).1, charFourHalf0_eq_pullback χ⟩

/-- When `charImageCard χ = 4`, `charFourHalf1 χ` is the pullback `charPullback χ B₁` of a
nontrivial cyclic-quotient cut `B₁` of uniform density `1 / 2`. -/
theorem exists_charPullback_eq_charFourHalf1 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    ∃ B₁ : Set (ZMod (charImageCard χ)),
      IsNontrivialCut B₁ ∧ cutDensity B₁ = 1 / 2 ∧ charFourHalf1 χ = charPullback χ B₁ :=
  ⟨zmodHalf1 (charImageCard χ), (isNontrivialCut_zmodHalf_of_eq_four hq).2,
    (cutDensity_zmodHalf_of_eq_four hq).2, charFourHalf1_eq_pullback χ⟩

/-- When `charImageCard χ = 4`, the first lifted half-circle cut `charFourHalf0 χ` is nontrivial. -/
theorem isNontrivialCut_charFourHalf0 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    IsNontrivialCut (charFourHalf0 χ) := by
  rw [charFourHalf0_eq_pullback, isNontrivialCut_charPullback_iff]
  exact (isNontrivialCut_zmodHalf_of_eq_four hq).1

/-- When `charImageCard χ = 4`, the second lifted half-circle cut `charFourHalf1 χ` is
nontrivial. -/
theorem isNontrivialCut_charFourHalf1 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    IsNontrivialCut (charFourHalf1 χ) := by
  rw [charFourHalf1_eq_pullback, isNontrivialCut_charPullback_iff]
  exact (isNontrivialCut_zmodHalf_of_eq_four hq).2

/-- When `charImageCard χ = 4`, `charFourHalf0 χ` has uniform vertex density `1 / 2`. -/
theorem cutDensity_charFourHalf0 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    cutDensity (charFourHalf0 χ) = 1 / 2 := by
  rw [charFourHalf0_eq_pullback, cutDensity_charPullback]
  exact (cutDensity_zmodHalf_of_eq_four hq).1

/-- When `charImageCard χ = 4`, `charFourHalf1 χ` has uniform vertex density `1 / 2`. -/
theorem cutDensity_charFourHalf1 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    cutDensity (charFourHalf1 χ) = 1 / 2 := by
  rw [charFourHalf1_eq_pullback, cutDensity_charPullback]
  exact (cutDensity_zmodHalf_of_eq_four hq).2

/-- When `charImageCard χ = 4`, `charFourHalf0 χ` has uniform separation denominator `1 / 2`. -/
theorem cutDenominator_charFourHalf0 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    cutDenominator (charFourHalf0 χ) = 1 / 2 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_charFourHalf0 hq]
  norm_num

/-- When `charImageCard χ = 4`, `charFourHalf1 χ` has uniform separation denominator `1 / 2`. -/
theorem cutDenominator_charFourHalf1 {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    cutDenominator (charFourHalf1 χ) = 1 / 2 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_charFourHalf1 hq]
  norm_num

/-- Pointwise cut-metric decomposition of an order-four character metric: when
`charImageCard χ = 4`, `charMetric χ` decomposes as twice the sum of the cut semimetrics of
`charFourHalf0 χ` and `charFourHalf1 χ`. -/
theorem charMetric_eq_two_mul_cutMetric_charFourHalf {χ : AddChar Γ ℂ}
    (hq : charImageCard χ = 4) (x y : Γ) :
    charMetric χ x y =
      2 * cutMetric (charFourHalf0 χ) x y + 2 * cutMetric (charFourHalf1 χ) x y := by
  rw [charMetric_eq_chordalDist_charPhase, chordalDist_eq_two_mul_zmodHalf_of_eq_four hq,
    ← cutMetric_charPullback, ← cutMetric_charPullback, ← charFourHalf0_eq_pullback,
    ← charFourHalf1_eq_pullback]

/-- Pointwise cut-metric identity for an order-two character metric: when `charImageCard χ = 2`,
`charMetric χ` equals four times the kernel cut semimetric `cutMetric (charKer χ)`. -/
theorem charMetric_eq_four_mul_cutMetric_charKer {χ : AddChar Γ ℂ}
    (hq : charImageCard χ = 2) (x y : Γ) :
    charMetric χ x y = 4 * cutMetric (charKer χ : Set Γ) x y := by
  rw [charMetric_eq_chordalDist_charPhase, chordalDist_eq_four_mul_cutMetric_of_eq_two hq,
    ← cutMetric_charPullback, charPullback_singleton_zero]

/-- When `charImageCard χ = 2`, the kernel subgroup `charKer χ` has uniform separation denominator
`1 / 2`. -/
theorem cutDenominator_charKer_of_charImageCard_eq_two {χ : AddChar Γ ℂ}
    (hq : charImageCard χ = 2) :
    cutDenominator (charKer χ : Set Γ) = 1 / 2 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_charKer, hq]
  norm_num

/-- When `charImageCard χ = 2`, the edge-crossing probability of `charKer χ` in
`cayleyMultigraph S hS_ne hS_symm` equals `charLapEigenvalue S χ / 2`. -/
theorem cutNumerator_charKer_of_charImageCard_eq_two {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 2) :
    (cayleyMultigraph S hS_ne hS_symm).cutNumerator (charKer χ : Set Γ) =
      charLapEigenvalue S χ / 2 := by
  have hmet : charMetric χ = fun x y ↦ 4 * cutMetric (charKer χ : Set Γ) x y := by
    ext x y
    exact charMetric_eq_four_mul_cutMetric_charKer hq x y
  have hnum := metricNumerator_charMetric hS_ne hS_symm χ
  rw [hmet, metricNumerator_const_mul,
    ← (cayleyMultigraph S hS_ne hS_symm).cutNumerator_eq_metricNumerator_cutMetric] at hnum
  linarith

/-- Lossless kernel rounding at image size `2`: when `charImageCard χ = 2`, the uniform cut
sparsity of `charKer χ` equals `charLapEigenvalue S χ`. -/
theorem cutSparsity_charKer_of_charImageCard_eq_two {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 2) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
      charLapEigenvalue S χ := by
  rw [RegularMultigraph.cutSparsity_def,
    cutNumerator_charKer_of_charImageCard_eq_two hS_ne hS_symm hq,
    cutDenominator_charKer_of_charImageCard_eq_two hq]
  ring

/-- When `charImageCard χ = 3`, the kernel subgroup `charKer χ` has uniform separation denominator
`4 / 9`. -/
theorem cutDenominator_charKer_of_charImageCard_eq_three {χ : AddChar Γ ℂ}
    (hq : charImageCard χ = 3) :
    cutDenominator (charKer χ : Set Γ) = 4 / 9 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_charKer, hq]
  norm_num

/-- When `charImageCard χ = 3`, the edge-crossing probability of `charKer χ` in
`cayleyMultigraph S hS_ne hS_symm` equals `(4 / 9) * charLapEigenvalue S χ`. -/
theorem cutNumerator_charKer_of_charImageCard_eq_three {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 3) :
    (cayleyMultigraph S hS_ne hS_symm).cutNumerator (charKer χ : Set Γ) =
      (4 / 9) * charLapEigenvalue S χ := by
  rw [← charPullback_singleton_zero χ, cutNumerator_charPullback, quotientCayley_def,
    cutNumerator_zmod_three_singleton_zero hq (quotientMultiset_ne_zero hS_ne χ)
      (isSymmMultiset_quotientMultiset hS_symm χ),
    charLapEigenvalue_quotientMultiset]

/-- Lossless kernel rounding at image size `3`: when `charImageCard χ = 3`, the uniform cut
sparsity of `charKer χ` equals `charLapEigenvalue S χ`. -/
theorem cutSparsity_charKer_of_charImageCard_eq_three {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 3) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
      charLapEigenvalue S χ := by
  rw [RegularMultigraph.cutSparsity_def,
    cutNumerator_charKer_of_charImageCard_eq_three hS_ne hS_symm hq,
    cutDenominator_charKer_of_charImageCard_eq_three hq]
  ring

/-- Unified kernel-sparsity identity for low-order characters of image size `2` or `3`. -/
theorem cutSparsity_charKer_of_charImageCard_eq_two_or_three {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ}
    (hq : charImageCard χ = 2 ∨ charImageCard χ = 3) :
    (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
      charLapEigenvalue S χ := by
  rcases hq with hq2 | hq3
  · exact cutSparsity_charKer_of_charImageCard_eq_two hS_ne hS_symm hq2
  · exact cutSparsity_charKer_of_charImageCard_eq_three hS_ne hS_symm hq3

/-- When `charImageCard χ = 4`, `charLapEigenvalue S χ` equals the sum of the cut edge-crossing
numerators of `charFourHalf0 χ` and `charFourHalf1 χ`. -/
theorem charLapEigenvalue_eq_add_cutNumerator_charFourHalf {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    charLapEigenvalue S χ =
      (cayleyMultigraph S hS_ne hS_symm).cutNumerator (charFourHalf0 χ) +
        (cayleyMultigraph S hS_ne hS_symm).cutNumerator (charFourHalf1 χ) := by
  let G := cayleyMultigraph S hS_ne hS_symm
  have hmet : charMetric χ = fun x y ↦
      2 * cutMetric (charFourHalf0 χ) x y + 2 * cutMetric (charFourHalf1 χ) x y := by
    ext x y
    exact charMetric_eq_two_mul_cutMetric_charFourHalf hq x y
  have hnum := metricNumerator_charMetric hS_ne hS_symm χ
  change G.metricNumerator (charMetric χ) = 2 * charLapEigenvalue S χ at hnum
  rw [hmet, metricNumerator_add, metricNumerator_const_mul, metricNumerator_const_mul,
    ← G.cutNumerator_eq_metricNumerator_cutMetric,
    ← G.cutNumerator_eq_metricNumerator_cutMetric] at hnum
  linarith

/-- When `charImageCard χ = 4`, `charLapEigenvalue S χ` equals the arithmetic mean of the uniform
cut sparsities of `charFourHalf0 χ` and `charFourHalf1 χ`. -/
theorem charLapEigenvalue_eq_avg_cutSparsity_charFourHalf {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    charLapEigenvalue S χ =
      ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf0 χ) +
        (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf1 χ)) / 2 := by
  rw [charLapEigenvalue_eq_add_cutNumerator_charFourHalf hS_ne hS_symm hq,
    RegularMultigraph.cutSparsity_def, RegularMultigraph.cutSparsity_def,
    cutDenominator_charFourHalf0 hq, cutDenominator_charFourHalf1 hq]
  ring

/-- When `charImageCard χ = 4`, the minimum of the uniform cut sparsities of `charFourHalf0 χ` and
`charFourHalf1 χ` is at most `charLapEigenvalue S χ`. -/
theorem min_cutSparsity_charFourHalf_le {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    min ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf0 χ))
      ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf1 χ)) ≤
      charLapEigenvalue S χ := by
  rw [charLapEigenvalue_eq_avg_cutSparsity_charFourHalf hS_ne hS_symm hq]
  rcases le_total ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf0 χ))
    ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf1 χ)) with hle | hge
  · rw [min_eq_left hle]
    linarith
  · rw [min_eq_right hge]
    linarith

/-- When `charImageCard χ = 4`, the cyclic quotient rounding value `roundVal S hS_ne hS_symm χ` is
at most the minimum sparsity of the two lifted half-circle cuts. -/
theorem roundVal_le_min_cutSparsity_charFourHalf {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hq : charImageCard χ = 4) :
    roundVal S hS_ne hS_symm χ ≤
      min ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf0 χ))
        ((cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf1 χ)) := by
  have hB := isNontrivialCut_zmodHalf_of_eq_four hq
  refine le_min ?_ ?_
  · rw [charFourHalf0_eq_pullback]
    exact roundVal_le_cutSparsity_charPullback hS_ne hS_symm χ hB.1
  · rw [charFourHalf1_eq_pullback]
    exact roundVal_le_cutSparsity_charPullback hS_ne hS_symm χ hB.2

/-- Lossless quotient rounding for low-order characters: for every nontrivial character `χ ≠ 1`
with `charImageCard χ ≤ 4`, `roundVal S hS_ne hS_symm χ ≤ charLapEigenvalue S χ`. -/
theorem roundVal_le_charLapEigenvalue_of_le_four {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) (hq : charImageCard χ ≤ 4) :
    roundVal S hS_ne hS_symm χ ≤ charLapEigenvalue S χ := by
  have h2 : 2 ≤ charImageCard χ := (two_le_charImageCard_iff χ).mpr hχ
  have hcases : charImageCard χ = 2 ∨ charImageCard χ = 3 ∨ charImageCard χ = 4 := by omega
  rcases hcases with hq2 | hq3 | hq4
  · exact (roundVal_le_cutSparsity_charKer hS_ne hS_symm hχ).trans_eq
      (cutSparsity_charKer_of_charImageCard_eq_two hS_ne hS_symm hq2)
  · exact (roundVal_le_cutSparsity_charKer hS_ne hS_symm hχ).trans_eq
      (cutSparsity_charKer_of_charImageCard_eq_three hS_ne hS_symm hq3)
  · exact (roundVal_le_min_cutSparsity_charFourHalf hS_ne hS_symm hq4).trans
      (min_cutSparsity_charFourHalf_le hS_ne hS_symm hq4)

/-- Lossless low-order quotient rounding specialized to a valid primal Cayley multiset
`hS : IsValidCayleyMultiset S`. -/
theorem IsValidCayleyMultiset.roundVal_le_charLapEigenvalue_of_le_four {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) (hq : charImageCard χ ≤ 4) :
    hS.roundVal χ ≤ charLapEigenvalue S χ :=
  Papers.arxiv_2609_05368.roundVal_le_charLapEigenvalue_of_le_four hS.ne_zero hS.symm hχ hq

end LowOrderRounding

/-! ### 3. Exactness Theorems and Order-Four Kernel Suboptimality on `C_4` -/

section LowOrderExactnessTheorems

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Exactness from a low-order bottom character on a nontrivial finite Abelian Cayley multigraph:
if a nontrivial character `χ ≠ 1` attains `charLapEigenvalue S χ = G.lambda2` and satisfies
`charImageCard χ ≤ 4`, then `G.lambda2 = G.glSDP`, `G.glSDP = G.sparsestCut`, and
`roundVal S hS_ne hS_symm χ = G.sparsestCut`. -/
theorem exactness_of_bottom_charImageCard_le_four [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1)
    (hlam : charLapEigenvalue S χ = (cayleyMultigraph S hS_ne hS_symm).lambda2)
    (hq : charImageCard χ ≤ 4) :
    (cayleyMultigraph S hS_ne hS_symm).lambda2 = (cayleyMultigraph S hS_ne hS_symm).glSDP ∧
      (cayleyMultigraph S hS_ne hS_symm).glSDP = (cayleyMultigraph S hS_ne hS_symm).sparsestCut ∧
      roundVal S hS_ne hS_symm χ = (cayleyMultigraph S hS_ne hS_symm).sparsestCut := by
  let G := cayleyMultigraph S hS_ne hS_symm
  have h1 : G.lambda2 ≤ G.glSDP := G.lambda2_le_glSDP
  have h2 : G.glSDP ≤ G.sparsestCut := G.glSDP_le_sparsestCut
  have h3 : G.sparsestCut ≤ roundVal S hS_ne hS_symm χ := sparsestCut_le_roundVal hS_ne hS_symm hχ
  have h4 : roundVal S hS_ne hS_symm χ ≤ G.lambda2 :=
    (roundVal_le_charLapEigenvalue_of_le_four hS_ne hS_symm hχ hq).trans_eq hlam
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit kernel optimality for a bottom character of image size `2` or `3`: if `χ ≠ 1` attains
`G.lambda2` with `charImageCard χ ∈ {2, 3}`, then `charKer χ` is a nontrivial optimal sparsest
cut. -/
theorem cutSparsity_charKer_eq_sparsestCut_of_bottom_two_or_three [Nontrivial Γ] {S : Multiset Γ}
    (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ}
    (hlam : charLapEigenvalue S χ = (cayleyMultigraph S hS_ne hS_symm).lambda2)
    (hq : charImageCard χ = 2 ∨ charImageCard χ = 3) :
    IsNontrivialCut (charKer χ : Set Γ) ∧
      (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
        (cayleyMultigraph S hS_ne hS_symm).sparsestCut := by
  have h2 : 2 ≤ charImageCard χ := by rcases hq with h | h <;> omega
  have hχ : χ ≠ 1 := (two_le_charImageCard_iff χ).mp h2
  have hle4 : charImageCard χ ≤ 4 := by rcases hq with h | h <;> omega
  obtain ⟨heq1, heq2, _⟩ := exactness_of_bottom_charImageCard_le_four hS_ne hS_symm hχ hlam hle4
  refine ⟨isNontrivialCut_charKer hχ, ?_⟩
  rw [cutSparsity_charKer_of_charImageCard_eq_two_or_three hS_ne hS_symm hq, hlam, heq1, heq2]

/-- Explicit half-circle optimality for a bottom character of image size `4`: because the uniform
cut sparsities of `charFourHalf0 χ` and `charFourHalf1 χ` are both bounded below by `G.sparsestCut`
and average to `charLapEigenvalue S χ = G.lambda2 = G.sparsestCut`, both lifted half-circle cuts
attain `G.sparsestCut`. -/
theorem cutSparsity_charFourHalf_eq_sparsestCut_of_bottom_four [Nontrivial Γ] {S : Multiset Γ}
    (hS_ne : S ≠ 0) (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ}
    (hlam : charLapEigenvalue S χ = (cayleyMultigraph S hS_ne hS_symm).lambda2)
    (hq : charImageCard χ = 4) :
    (IsNontrivialCut (charFourHalf0 χ) ∧
        (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf0 χ) =
          (cayleyMultigraph S hS_ne hS_symm).sparsestCut) ∧
      (IsNontrivialCut (charFourHalf1 χ) ∧
        (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf1 χ) =
          (cayleyMultigraph S hS_ne hS_symm).sparsestCut) := by
  let G := cayleyMultigraph S hS_ne hS_symm
  have hχ : χ ≠ 1 := (two_le_charImageCard_iff χ).mp (by omega)
  obtain ⟨heq1, heq2, _⟩ := exactness_of_bottom_charImageCard_le_four hS_ne hS_symm hχ hlam hq.le
  have hnt0 : IsNontrivialCut (charFourHalf0 χ) := isNontrivialCut_charFourHalf0 hq
  have hnt1 : IsNontrivialCut (charFourHalf1 χ) := isNontrivialCut_charFourHalf1 hq
  have hge0 : G.sparsestCut ≤ G.cutSparsity (charFourHalf0 χ) := G.sparsestCut_le_cutSparsity hnt0
  have hge1 : G.sparsestCut ≤ G.cutSparsity (charFourHalf1 χ) := G.sparsestCut_le_cutSparsity hnt1
  have havg := charLapEigenvalue_eq_avg_cutSparsity_charFourHalf hS_ne hS_symm hq
  change charLapEigenvalue S χ =
    (G.cutSparsity (charFourHalf0 χ) + G.cutSparsity (charFourHalf1 χ)) / 2 at havg
  rw [hlam, heq1, heq2] at havg
  exact ⟨⟨hnt0, by linarith⟩, ⟨hnt1, by linarith⟩⟩

/-- Combined exactness and explicit optimal-cut extraction for any nontrivial bottom character with
`charImageCard χ ≤ 4` on a nontrivial Abelian Cayley multigraph. -/
theorem low_order_character_exactness_full [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1)
    (hlam : charLapEigenvalue S χ = (cayleyMultigraph S hS_ne hS_symm).lambda2)
    (hq : charImageCard χ ≤ 4) :
    ((cayleyMultigraph S hS_ne hS_symm).lambda2 = (cayleyMultigraph S hS_ne hS_symm).glSDP ∧
        (cayleyMultigraph S hS_ne hS_symm).glSDP =
          (cayleyMultigraph S hS_ne hS_symm).sparsestCut) ∧
      ((charImageCard χ = 2 ∨ charImageCard χ = 3) →
        IsNontrivialCut (charKer χ : Set Γ) ∧
          (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charKer χ : Set Γ) =
            (cayleyMultigraph S hS_ne hS_symm).sparsestCut) ∧
      (charImageCard χ = 4 →
        (IsNontrivialCut (charFourHalf0 χ) ∧
            (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf0 χ) =
              (cayleyMultigraph S hS_ne hS_symm).sparsestCut) ∨
          (IsNontrivialCut (charFourHalf1 χ) ∧
            (cayleyMultigraph S hS_ne hS_symm).cutSparsity (charFourHalf1 χ) =
              (cayleyMultigraph S hS_ne hS_symm).sparsestCut)) := by
  obtain ⟨heq1, heq2, _⟩ := exactness_of_bottom_charImageCard_le_four hS_ne hS_symm hχ hlam hq
  refine ⟨⟨heq1, heq2⟩,
    fun hq23 ↦ cutSparsity_charKer_eq_sparsestCut_of_bottom_two_or_three hS_ne hS_symm hlam hq23,
    fun hq4 ↦ Or.inl (cutSparsity_charFourHalf_eq_sparsestCut_of_bottom_four
      hS_ne hS_symm hlam hq4).1⟩

/-- Exactness from a low-order bottom character for a valid primal Cayley generator multiset
`hS : IsValidCayleyMultiset S` (discharging `Nontrivial Γ` automatically). -/
theorem IsValidCayleyMultiset.exactness_of_bottom_charImageCard_le_four {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1)
    (hlam : charLapEigenvalue S χ = hS.cayley.lambda2) (hq : charImageCard χ ≤ 4) :
    hS.cayley.lambda2 = hS.cayley.glSDP ∧
      hS.cayley.glSDP = hS.cayley.sparsestCut ∧
      hS.roundVal χ = hS.cayley.sparsestCut := by
  have := hS.nontrivial
  exact Papers.arxiv_2609_05368.exactness_of_bottom_charImageCard_le_four
    hS.ne_zero hS.symm hχ hlam hq

/-- Combined spectral/SDP/cut exactness and explicit optimal-cut characterization for a valid
primal Cayley generator multiset `hS : IsValidCayleyMultiset S` admitting a nontrivial bottom
character of image size at most `4`. -/
theorem IsValidCayleyMultiset.low_order_character_exactness {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) {χ : AddChar Γ ℂ} (hχ : χ ≠ 1)
    (hlam : charLapEigenvalue S χ = hS.cayley.lambda2) (hq : charImageCard χ ≤ 4) :
    (hS.cayley.lambda2 = hS.cayley.glSDP ∧ hS.cayley.glSDP = hS.cayley.sparsestCut) ∧
      ((charImageCard χ = 2 ∨ charImageCard χ = 3) →
        IsNontrivialCut (charKer χ : Set Γ) ∧
          hS.cayley.cutSparsity (charKer χ : Set Γ) = hS.cayley.sparsestCut) ∧
      (charImageCard χ = 4 →
        (IsNontrivialCut (charFourHalf0 χ) ∧
            hS.cayley.cutSparsity (charFourHalf0 χ) = hS.cayley.sparsestCut) ∨
          (IsNontrivialCut (charFourHalf1 χ) ∧
            hS.cayley.cutSparsity (charFourHalf1 χ) = hS.cayley.sparsestCut)) := by
  have := hS.nontrivial
  exact low_order_character_exactness_full hS.ne_zero hS.symm hχ hlam hq

/-- Exactness for groups of exponent at most `4` on any nontrivial finite Abelian Cayley
multigraph: if `AddMonoid.exponent Γ ≤ 4`, then `G.lambda2 = G.glSDP = G.sparsestCut`. -/
theorem exactness_of_exponent_le_four [Nontrivial Γ] {S : Multiset Γ} (hS_ne : S ≠ 0)
    (hS_symm : IsSymmMultiset S) (hexp : AddMonoid.exponent Γ ≤ 4) :
    (cayleyMultigraph S hS_ne hS_symm).lambda2 = (cayleyMultigraph S hS_ne hS_symm).glSDP ∧
      (cayleyMultigraph S hS_ne hS_symm).glSDP =
        (cayleyMultigraph S hS_ne hS_symm).sparsestCut := by
  obtain ⟨χ, hχ, hlam⟩ := exists_ne_one_charLapEigenvalue_eq_lambda2 hS_ne hS_symm
  have hq : charImageCard χ ≤ 4 := (charImageCard_le_exponent χ).trans hexp
  obtain ⟨heq1, heq2, _⟩ := exactness_of_bottom_charImageCard_le_four hS_ne hS_symm hχ hlam.symm hq
  exact ⟨heq1, heq2⟩

/-- Exactness for groups of exponent at most `4` on any valid primal Cayley multigraph
`hS.cayley` (without an explicit `Nontrivial Γ` binder). -/
theorem IsValidCayleyMultiset.exactness_of_exponent_le_four {S : Multiset Γ}
    (hS : IsValidCayleyMultiset S) (hexp : AddMonoid.exponent Γ ≤ 4) :
    hS.cayley.lambda2 = hS.cayley.glSDP ∧ hS.cayley.glSDP = hS.cayley.sparsestCut := by
  have := hS.nontrivial
  exact Papers.arxiv_2609_05368.exactness_of_exponent_le_four hS.ne_zero hS.symm hexp

end LowOrderExactnessTheorems

section CycleFourSuboptimality

/-- For every nonzero modulus `q`, the standard primitive character `ZMod.stdAddChar` on `ZMod q`
has image cardinality `q`. -/
@[simp, grind =]
theorem charImageCard_stdAddChar (q : ℕ) [NeZero q] :
    charImageCard (ZMod.stdAddChar (N := q)) = q := by
  rw [charImageCard_def,
    ← Nat.card_congr (Equiv.ofInjective _ (ZMod.injective_stdAddChar (N := q))),
    Nat.card_zmod]

/-- For every nonzero modulus `q`, the kernel subgroup of `ZMod.stdAddChar` on `ZMod q` has
underlying set `{0}`. -/
@[simp, grind =]
theorem coe_charKer_stdAddChar (q : ℕ) [NeZero q] :
    (charKer (ZMod.stdAddChar (N := q)) : Set (ZMod q)) = {0} := by
  ext x
  rw [SetLike.mem_coe, mem_charKer_iff, Set.mem_singleton_iff,
    ← (ZMod.stdAddChar (N := q)).map_zero_eq_one, (ZMod.injective_stdAddChar (N := q)).eq_iff]

/-- Symmetric generator multiset `{1, -1}` defining the four-cycle `C_4` on `ZMod 4`. -/
def cayleyCycleFourMultiset : Multiset (ZMod 4) :=
  (1 : ZMod 4) ::ₘ (-1 : ZMod 4) ::ₘ 0

/-- Definitional unfolding of `cayleyCycleFourMultiset`. -/
theorem cayleyCycleFourMultiset_def :
    cayleyCycleFourMultiset = (1 : ZMod 4) ::ₘ (-1 : ZMod 4) ::ₘ 0 :=
  by rfl

/-- `cayleyCycleFourMultiset` is a valid (nonempty, symmetric, loopless) Cayley generator multiset
on `ZMod 4`. -/
theorem isValidCayleyMultiset_cayleyCycleFourMultiset :
    IsValidCayleyMultiset cayleyCycleFourMultiset := by
  refine ⟨Multiset.cons_ne_zero, ?_, by decide⟩
  rw [isSymmMultiset_iff_count]
  decide

/-- The four-cycle Cayley graph `C_4 = Cay(ZMod 4, {1, -1})` as a `RegularMultigraph (ZMod 4)`. -/
noncomputable def cayleyCycleFour : RegularMultigraph (ZMod 4) :=
  isValidCayleyMultiset_cayleyCycleFourMultiset.cayley

/-- Definitional unfolding of `cayleyCycleFour`. -/
theorem cayleyCycleFour_def :
    cayleyCycleFour = isValidCayleyMultiset_cayleyCycleFourMultiset.cayley :=
  by rfl

private lemma cutNumerator_cayleyCycleFour_eq (A : Set (ZMod 4)) :
    cayleyCycleFour.cutNumerator A =
      (1 / 8 : ℝ) *
        ((cutMetric A 0 1 + cutMetric A 0 3) + (cutMetric A 1 2 + cutMetric A 1 0) +
          (cutMetric A 2 3 + cutMetric A 2 1) + (cutMetric A 3 0 + cutMetric A 3 2)) := by
  rw [cayleyCycleFour_def, IsValidCayleyMultiset.cayley_def, cutNumerator_cayleyMultigraph,
    cayleyCycleFourMultiset_def, ZMod.card, sum_zmod_four]
  simp only [Multiset.card_cons, Multiset.card_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero, add_zero]
  have e01 : (0 : ZMod 4) + 1 = 1 := by decide
  have e03 : (0 : ZMod 4) + -1 = 3 := by decide
  have e11 : (1 : ZMod 4) + 1 = 2 := by decide
  have e13 : (1 : ZMod 4) + -1 = 0 := by decide
  have e21 : (2 : ZMod 4) + 1 = 3 := by decide
  have e23 : (2 : ZMod 4) + -1 = 1 := by decide
  have e31 : (3 : ZMod 4) + 1 = 0 := by decide
  have e33 : (3 : ZMod 4) + -1 = 2 := by decide
  rw [e01, e03, e11, e13, e21, e23, e31, e33]
  norm_num

/-- On `cayleyCycleFour`, the kernel `{0}` of `ZMod.stdAddChar` has edge-crossing numerator
`1 / 2`. -/
theorem cutNumerator_cayleyCycleFour_charKer :
    cayleyCycleFour.cutNumerator (charKer (ZMod.stdAddChar (N := 4)) : Set (ZMod 4)) = 1 / 2 := by
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  rw [coe_charKer_stdAddChar, cutNumerator_cayleyCycleFour_eq]
  simp [h10, h20, h30]
  norm_num

/-- On `ZMod 4`, the kernel `{0}` of `ZMod.stdAddChar` has separation denominator `3 / 8`. -/
theorem cutDenominator_cayleyCycleFour_charKer :
    cutDenominator (charKer (ZMod.stdAddChar (N := 4)) : Set (ZMod 4)) = 3 / 8 := by
  rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_charKer, charImageCard_stdAddChar]
  norm_num

/-- On `cayleyCycleFour`, the kernel `{0}` of `ZMod.stdAddChar` has uniform cut sparsity `4 / 3`. -/
theorem cutSparsity_cayleyCycleFour_charKer :
    cayleyCycleFour.cutSparsity (charKer (ZMod.stdAddChar (N := 4)) : Set (ZMod 4)) = 4 / 3 := by
  rw [RegularMultigraph.cutSparsity_def, cutNumerator_cayleyCycleFour_charKer,
    cutDenominator_cayleyCycleFour_charKer]
  norm_num

/-- On `cayleyCycleFour`, the half-circle cut `zmodFourHalf0 = {0, 1}` has edge-crossing numerator
`1 / 2`. -/
theorem cutNumerator_cayleyCycleFour_zmodFourHalf0 :
    cayleyCycleFour.cutNumerator zmodFourHalf0 = 1 / 2 := by
  have m0 : (0 : ZMod 4) ∈ zmodFourHalf0 := by decide
  have m1 : (1 : ZMod 4) ∈ zmodFourHalf0 := by decide
  have m2 : (2 : ZMod 4) ∉ zmodFourHalf0 := by decide
  have m3 : (3 : ZMod 4) ∉ zmodFourHalf0 := by decide
  rw [cutNumerator_cayleyCycleFour_eq]
  simp [m0, m1, m2, m3]
  norm_num

/-- On `cayleyCycleFour`, the half-circle cut `zmodFourHalf0 = {0, 1}` has uniform cut sparsity
`1`. -/
theorem cutSparsity_cayleyCycleFour_zmodFourHalf0 :
    cayleyCycleFour.cutSparsity zmodFourHalf0 = 1 := by
  rw [RegularMultigraph.cutSparsity_def, cutNumerator_cayleyCycleFour_zmodFourHalf0,
    cutDenominator_zmodFourHalf0]
  norm_num

private lemma one_le_charLapEigenvalue_cayleyCycleFour {ψ : AddChar (ZMod 4) ℂ} (hψ : ψ ≠ 1) :
    1 ≤ charLapEigenvalue cayleyCycleFourMultiset ψ := by
  have hz_ne_one : ψ 1 ≠ 1 := by
    intro h1
    apply hψ
    ext x
    have hx : x = x.val • (1 : ZMod 4) := by simp
    rw [hx, ψ.map_nsmul_eq_pow, h1, one_pow, one_apply]
  have hz_pow : (ψ 1) ^ 4 = 1 := by
    rw [← ψ.map_nsmul_eq_pow]
    have h4 : (4 : ℕ) • (1 : ZMod 4) = 0 := by decide
    rw [h4, ψ.map_zero_eq_one]
  have hfac : (ψ 1 - 1) * (ψ 1 + 1) * (ψ 1 - Complex.I) * (ψ 1 + Complex.I) = 0 := by
    calc
      (ψ 1 - 1) * (ψ 1 + 1) * (ψ 1 - Complex.I) * (ψ 1 + Complex.I)
          = ((ψ 1) ^ 2 - 1) * ((ψ 1) ^ 2 - Complex.I ^ 2) := by ring
      _ = (ψ 1) ^ 4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := sub_eq_zero.mpr hz_pow
  have hre_nonpos : (ψ 1).re ≤ 0 := by
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) hz_ne_one
        · rw [eq_neg_of_add_eq_zero_left h2]
          norm_num
      · rw [sub_eq_zero.mp h3]
        simp
    · rw [eq_neg_of_add_eq_zero_left h4]
      simp
  rw [charLapEigenvalue_eq_one_sub_re, cayleyCycleFourMultiset_def]
  simp only [Multiset.card_cons, Multiset.card_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero, add_zero, addChar_re_neg]
  push_cast
  linarith

private lemma cayleyCycleFour_exact_one :
    cayleyCycleFour.lambda2 = 1 ∧ cayleyCycleFour.glSDP = 1 ∧
      cayleyCycleFour.sparsestCut = 1 := by
  have : Nontrivial (ZMod 4) := isValidCayleyMultiset_cayleyCycleFourMultiset.nontrivial
  have hlo : 1 ≤ cayleyCycleFour.lambda2 := by
    obtain ⟨ψ, hψ, hlam⟩ :=
      isValidCayleyMultiset_cayleyCycleFourMultiset.exists_ne_one_charLapEigenvalue_eq_lambda2
    change cayleyCycleFour.lambda2 = charLapEigenvalue cayleyCycleFourMultiset ψ at hlam
    exact hlam ▸ one_le_charLapEigenvalue_cayleyCycleFour hψ
  have h12 : cayleyCycleFour.lambda2 ≤ cayleyCycleFour.glSDP := cayleyCycleFour.lambda2_le_glSDP
  have h23 : cayleyCycleFour.glSDP ≤ cayleyCycleFour.sparsestCut :=
    cayleyCycleFour.glSDP_le_sparsestCut
  have hhi : cayleyCycleFour.sparsestCut ≤ 1 :=
    (cayleyCycleFour.sparsestCut_le_cutSparsity isNontrivialCut_zmodFourHalf0).trans_eq
      cutSparsity_cayleyCycleFour_zmodFourHalf0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The second normalized Laplacian eigenvalue of `cayleyCycleFour` equals `1`. -/
@[simp, grind =]
theorem lambda2_cayleyCycleFour : cayleyCycleFour.lambda2 = 1 :=
  cayleyCycleFour_exact_one.1

/-- The Goemans–Linial SDP value of `cayleyCycleFour` equals `1`. -/
@[simp, grind =]
theorem glSDP_cayleyCycleFour : cayleyCycleFour.glSDP = 1 :=
  cayleyCycleFour_exact_one.2.1

/-- The uniform sparsest cut of `cayleyCycleFour` equals `1`. -/
@[simp, grind =]
theorem sparsestCut_cayleyCycleFour : cayleyCycleFour.sparsestCut = 1 :=
  cayleyCycleFour_exact_one.2.2

/-- Strict suboptimality of kernel rounding at character order `4` on `cayleyCycleFour`: the kernel
of `ZMod.stdAddChar` has uniform sparsity `4 / 3`, strictly exceeding `sparsestCut = 1`. -/
theorem sparsestCut_lt_cutSparsity_cayleyCycleFour_charKer :
    cayleyCycleFour.sparsestCut <
      cayleyCycleFour.cutSparsity (charKer (ZMod.stdAddChar (N := 4)) : Set (ZMod 4)) := by
  rw [sparsestCut_cayleyCycleFour, cutSparsity_cayleyCycleFour_charKer]
  norm_num

end CycleFourSuboptimality

/-! ### 4. Cubelike Graphs, Exponent Three, and the Hypercube Benchmark -/

section ExponentTwoAndThree

/-- On a finite Abelian group of exponent `2`, every Cayley graph `hS.cayley` satisfies
`lambda2 = glSDP = sparsestCut` and admits a nontrivial character `χ` of image size `2` whose
kernel `charKer χ` is an optimal cut. -/
theorem exists_optimal_charKer_of_exponent_eq_two {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Multiset Γ} (hS : IsValidCayleyMultiset S) (hexp : AddMonoid.exponent Γ = 2) :
    ∃ χ : AddChar Γ ℂ, χ ≠ 1 ∧ charImageCard χ = 2 ∧
      charLapEigenvalue S χ = hS.cayley.lambda2 ∧
      IsNontrivialCut (charKer χ : Set Γ) ∧
      hS.cayley.cutSparsity (charKer χ : Set Γ) = hS.cayley.sparsestCut := by
  have := hS.nontrivial
  obtain ⟨χ, hχ, hlam⟩ := hS.exists_ne_one_charLapEigenvalue_eq_lambda2
  have h2 : 2 ≤ charImageCard χ := (two_le_charImageCard_iff χ).mpr hχ
  have hle : charImageCard χ ≤ 2 := hexp ▸ charImageCard_le_exponent χ
  have hq : charImageCard χ = 2 := by omega
  obtain ⟨hnt, hopt⟩ := cutSparsity_charKer_eq_sparsestCut_of_bottom_two_or_three
    hS.ne_zero hS.symm hlam.symm (Or.inl hq)
  exact ⟨χ, hχ, hq, hlam.symm, hnt, hopt⟩

/-- On a finite Abelian group of exponent `3`, every Cayley graph `hS.cayley` satisfies
`lambda2 = glSDP = sparsestCut` and admits a nontrivial character `χ` of image size `3` whose
kernel `charKer χ` is an optimal cut. -/
theorem exists_optimal_charKer_of_exponent_eq_three {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {S : Multiset Γ} (hS : IsValidCayleyMultiset S) (hexp : AddMonoid.exponent Γ = 3) :
    ∃ χ : AddChar Γ ℂ, χ ≠ 1 ∧ charImageCard χ = 3 ∧
      charLapEigenvalue S χ = hS.cayley.lambda2 ∧
      IsNontrivialCut (charKer χ : Set Γ) ∧
      hS.cayley.cutSparsity (charKer χ : Set Γ) = hS.cayley.sparsestCut := by
  have := hS.nontrivial
  obtain ⟨χ, hχ, hlam⟩ := hS.exists_ne_one_charLapEigenvalue_eq_lambda2
  have h2 : 2 ≤ charImageCard χ := (two_le_charImageCard_iff χ).mpr hχ
  have hdvd : charImageCard χ ∣ 3 := hexp ▸ charImageCard_dvd_exponent χ
  have hle : charImageCard χ ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hq : charImageCard χ = 3 := by
    have hcases : charImageCard χ = 2 ∨ charImageCard χ = 3 := by omega
    rcases hcases with hq2 | hq3
    · exfalso
      rw [hq2] at hdvd
      norm_num at hdvd
    · exact hq3
  obtain ⟨hnt, hopt⟩ := cutSparsity_charKer_eq_sparsestCut_of_bottom_two_or_three
    hS.ne_zero hS.symm hlam.symm (Or.inr hq)
  exact ⟨χ, hχ, hq, hlam.symm, hnt, hopt⟩

end ExponentTwoAndThree

section CubelikeGraphs

/-- Every multiset over the Boolean vector space `Fin k → ZMod 2` is symmetric under negation. -/
theorem isSymmMultiset_pi_zmod_two {k : ℕ} (S : Multiset (Fin k → ZMod 2)) :
    IsSymmMultiset S := by
  rw [isSymmMultiset_def]
  have hneg : (Neg.neg : (Fin k → ZMod 2) → (Fin k → ZMod 2)) = id := by
    have h2 : ∀ a : ZMod 2, -a = a := by decide
    ext x i
    exact h2 (x i)
  rw [hneg, Multiset.map_id]

/-- For every positive dimension `0 < k`, the Boolean group `Fin k → ZMod 2` has group exponent
`2`. -/
theorem exponent_pi_zmod_two {k : ℕ} (hk : 0 < k) :
    AddMonoid.exponent (Fin k → ZMod 2) = 2 := by
  let i₀ : Fin k := ⟨0, hk⟩
  have : Nontrivial (Fin k → ZMod 2) :=
    ⟨⟨Pi.single i₀ 1, 0, fun h ↦ by
      have hi := congr_fun h i₀
      simp at hi⟩⟩
  have hgt : 1 < AddMonoid.exponent (Fin k → ZMod 2) := AddMonoid.one_lt_exponent
  have hdvd : AddMonoid.exponent (Fin k → ZMod 2) ∣ 2 := by
    refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ ?_
    have h2 : ∀ a : ZMod 2, 2 • a = 0 := by decide
    ext i
    exact h2 (x i)
  have hle : AddMonoid.exponent (Fin k → ZMod 2) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Any Boolean group `Fin k → ZMod 2` admitting a valid Cayley generator multiset has positive
dimension `0 < k` and group exponent `2`. -/
theorem IsValidCayleyMultiset.exponent_pi_zmod_two {k : ℕ} {S : Multiset (Fin k → ZMod 2)}
    (hS : IsValidCayleyMultiset S) :
    AddMonoid.exponent (Fin k → ZMod 2) = 2 := by
  have hk : 0 < k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    obtain ⟨x, y, hxy⟩ := hS.nontrivial
    exact hxy (Subsingleton.elim x y)
  exact Papers.arxiv_2609_05368.exponent_pi_zmod_two hk

/-- Every cubelike graph (`IsValidCayleyMultiset S` on `Fin k → ZMod 2`) satisfies
`lambda2 = glSDP = sparsestCut`. -/
theorem IsValidCayleyMultiset.cubelike_exactness {k : ℕ} {S : Multiset (Fin k → ZMod 2)}
    (hS : IsValidCayleyMultiset S) :
    hS.cayley.lambda2 = hS.cayley.glSDP ∧ hS.cayley.glSDP = hS.cayley.sparsestCut :=
  hS.exactness_of_exponent_le_four (by rw [hS.exponent_pi_zmod_two]; decide)

/-- Every cubelike graph (`IsValidCayleyMultiset S` on `Fin k → ZMod 2`) has an optimal cut given
by a kernel hyperplane `charKer χ` of a nontrivial Boolean character `χ` (`charImageCard χ = 2`). -/
theorem IsValidCayleyMultiset.exists_optimal_charKer_cubelike {k : ℕ}
    {S : Multiset (Fin k → ZMod 2)} (hS : IsValidCayleyMultiset S) :
    ∃ χ : AddChar (Fin k → ZMod 2) ℂ, χ ≠ 1 ∧ charImageCard χ = 2 ∧
      charLapEigenvalue S χ = hS.cayley.lambda2 ∧
      IsNontrivialCut (charKer χ : Set (Fin k → ZMod 2)) ∧
      hS.cayley.cutSparsity (charKer χ : Set (Fin k → ZMod 2)) = hS.cayley.sparsestCut :=
  exists_optimal_charKer_of_exponent_eq_two hS hS.exponent_pi_zmod_two

end CubelikeGraphs

section HypercubeBenchmark

/-- Standard basis generator multiset `{e_0, …, e_{k-1}}` of the `k`-dimensional Boolean hypercube
on `Fin k → ZMod 2`. -/
def hypercubeMultiset (k : ℕ) : Multiset (Fin k → ZMod 2) :=
  (Finset.univ : Finset (Fin k)).val.map fun i ↦ Pi.single i (1 : ZMod 2)

/-- Definitional unfolding of `hypercubeMultiset`. -/
theorem hypercubeMultiset_def (k : ℕ) :
    hypercubeMultiset k =
      (Finset.univ : Finset (Fin k)).val.map fun i ↦ Pi.single i (1 : ZMod 2) :=
  by rfl

/-- The generator multiset `hypercubeMultiset k` has cardinality `k`. -/
@[simp, grind =]
theorem card_hypercubeMultiset (k : ℕ) : (hypercubeMultiset k).card = k := by
  simp [hypercubeMultiset]

/-- For every nonzero dimension `k`, `hypercubeMultiset k` is a valid Cayley generator multiset. -/
theorem isValidCayleyMultiset_hypercubeMultiset (k : ℕ) [NeZero k] :
    IsValidCayleyMultiset (hypercubeMultiset k) := by
  refine ⟨?_, isSymmMultiset_pi_zmod_two _, ?_⟩
  · rw [← Multiset.card_pos, card_hypercubeMultiset]
    exact NeZero.pos k
  · rw [hypercubeMultiset_def, Multiset.mem_map]
    rintro ⟨i, _, hi⟩
    have h1 : (Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) i = 0 := congr_fun hi i
    simp at h1

/-- The `k`-dimensional Boolean hypercube `Q_k = Cay(Fin k → ZMod 2, {e_0, …, e_{k-1}})` for
`k ≠ 0`. -/
noncomputable def hypercubeCayley (k : ℕ) [NeZero k] : RegularMultigraph (Fin k → ZMod 2) :=
  (isValidCayleyMultiset_hypercubeMultiset k).cayley

/-- Definitional unfolding of `hypercubeCayley`. -/
theorem hypercubeCayley_def (k : ℕ) [NeZero k] :
    hypercubeCayley k = (isValidCayleyMultiset_hypercubeMultiset k).cayley :=
  by rfl

/-- The regularity degree of `hypercubeCayley k` equals `k`. -/
@[simp, grind =]
theorem degree_hypercubeCayley (k : ℕ) [NeZero k] : (hypercubeCayley k).degree = k := by
  rw [hypercubeCayley_def, IsValidCayleyMultiset.degree_cayley, card_hypercubeMultiset]

private lemma closure_hypercubeMultiset_eq_top (k : ℕ) :
    AddSubgroup.closure {s : Fin k → ZMod 2 | s ∈ hypercubeMultiset k} = ⊤ := by
  let H := AddSubgroup.closure {s : Fin k → ZMod 2 | s ∈ hypercubeMultiset k}
  rw [AddSubgroup.eq_top_iff']
  intro x
  have hx_eq : x = ∑ i : Fin k, (x i).val • Pi.single i (1 : ZMod 2) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, nsmul_one, ZMod.natCast_zmod_val]
  rw [hx_eq]
  refine H.sum_mem fun i _ ↦ H.nsmul_mem (AddSubgroup.subset_closure ?_) (x i).val
  rw [Set.mem_ofPred_eq, hypercubeMultiset_def, Multiset.mem_map]
  exact ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩

/-- The `k`-dimensional Boolean hypercube `hypercubeCayley k` is connected for every `k ≠ 0`. -/
theorem isConnected_hypercubeCayley (k : ℕ) [NeZero k] : (hypercubeCayley k).IsConnected := by
  rw [hypercubeCayley_def, IsValidCayleyMultiset.cayley_def, isConnected_cayleyMultigraph_iff]
  exact closure_hypercubeMultiset_eq_top k

/-- Coordinate parity character `x ↦ (-1)^{x_i}` on `Fin k → ZMod 2` defined via
`ZMod.stdAddChar (x i)`. -/
noncomputable def hypercubeCoordChar {k : ℕ} (i : Fin k) : AddChar (Fin k → ZMod 2) ℂ where
  toFun x := ZMod.stdAddChar (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul]

/-- Pointwise evaluation of `hypercubeCoordChar`. -/
@[simp, grind =]
theorem hypercubeCoordChar_apply {k : ℕ} (i : Fin k) (x : Fin k → ZMod 2) :
    hypercubeCoordChar i x = ZMod.stdAddChar (x i) :=
  by rfl

private lemma stdAddChar_zmod_two_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have hsq : (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 = 1 := by
    rw [← (ZMod.stdAddChar (N := 2)).map_nsmul_eq_pow]
    have h2 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    rw [h2, (ZMod.stdAddChar (N := 2)).map_zero_eq_one]
  have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := 2)).map_zero_eq_one]
    exact (ZMod.injective_stdAddChar (N := 2)).ne (by decide)
  have hfac : (ZMod.stdAddChar (1 : ZMod 2) - 1) * (ZMod.stdAddChar (1 : ZMod 2) + 1) = 0 := by
    calc
      (ZMod.stdAddChar (1 : ZMod 2) - 1) * (ZMod.stdAddChar (1 : ZMod 2) + 1)
          = (ZMod.stdAddChar (1 : ZMod 2)) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))

/-- Every coordinate parity character `hypercubeCoordChar i` is nontrivial (`≠ 1`). -/
theorem hypercubeCoordChar_ne_one {k : ℕ} (i : Fin k) : hypercubeCoordChar i ≠ 1 := by
  intro h1
  have hi := congrArg (fun χ : AddChar (Fin k → ZMod 2) ℂ ↦ χ (Pi.single i 1)) h1
  simp only [hypercubeCoordChar_apply, Pi.single_eq_same, stdAddChar_zmod_two_one, one_apply] at hi
  norm_num at hi

private lemma charLapEigenvalue_hypercubeCoordChar {k : ℕ} [NeZero k] (i : Fin k) :
    charLapEigenvalue (hypercubeMultiset k) (hypercubeCoordChar i) = 2 / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [charLapEigenvalue_eq_one_sub_re, card_hypercubeMultiset, hypercubeMultiset_def,
    Multiset.map_map]
  simp only [Function.comp_def]
  have hsum : ((Finset.univ : Finset (Fin k)).val.map
        (fun j : Fin k ↦ (hypercubeCoordChar i (Pi.single j 1)).re)).sum =
      (k : ℝ) - 2 := by
    change ∑ j : Fin k, (ZMod.stdAddChar ((Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) i)).re =
      (k : ℝ) - 2
    have hterm : ∀ j : Fin k,
        (ZMod.stdAddChar ((Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) i)).re =
          1 - if j = i then (2 : ℝ) else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp [stdAddChar_zmod_two_one]
        norm_num
      · have h0 : (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) i = 0 :=
          Pi.single_eq_of_ne' hji 1
        rw [h0, (ZMod.stdAddChar (N := 2)).map_zero_eq_one]
        simp [hji]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  field_simp
  ring

private lemma two_div_le_charLapEigenvalue_hypercube {k : ℕ} [NeZero k]
    {χ : AddChar (Fin k → ZMod 2) ℂ} (hχ : χ ≠ 1) :
    2 / (k : ℝ) ≤ charLapEigenvalue (hypercubeMultiset k) χ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hex_ne : ∃ i₀ : Fin k, χ (Pi.single i₀ 1) ≠ 1 := by
    by_contra! hall
    apply hχ
    rw [← charKer_eq_top_iff, eq_top_iff, ← closure_hypercubeMultiset_eq_top k]
    refine (AddSubgroup.closure_le (K := charKer χ)).mpr ?_
    intro s hs
    rw [Set.mem_ofPred_eq, hypercubeMultiset_def, Multiset.mem_map] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact mem_charKer_iff.mpr (hall i)
  obtain ⟨i₀, hi₀⟩ := hex_ne
  have hval : ∀ j : Fin k, χ (Pi.single j 1) = 1 ∨ χ (Pi.single j 1) = -1 := fun j ↦ by
    have hsq : (χ (Pi.single j 1)) ^ 2 = 1 := by
      rw [← χ.map_nsmul_eq_pow]
      have h2 : (2 : ℕ) • (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) = 0 := by
        have ha : ∀ a : ZMod 2, 2 • a = 0 := by decide
        ext l
        exact ha ((Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) l)
      rw [h2, χ.map_zero_eq_one]
    have hfac : (χ (Pi.single j 1) - 1) * (χ (Pi.single j 1) + 1) = 0 := by
      calc
        (χ (Pi.single j 1) - 1) * (χ (Pi.single j 1) + 1)
            = (χ (Pi.single j 1)) ^ 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hi₀_neg : χ (Pi.single i₀ 1) = -1 := (hval i₀).resolve_left hi₀
  have hnonneg : ∀ j : Fin k, 0 ≤ 1 - (χ (Pi.single j 1)).re := fun j ↦ by
    rcases hval j with h1 | hneg
    · rw [h1]; simp
    · rw [hneg]; norm_num
  have hsum_ge : 2 ≤ ∑ j : Fin k, (1 - (χ (Pi.single j 1)).re) := by
    calc
      (2 : ℝ) = 1 - (χ (Pi.single i₀ 1)).re := by rw [hi₀_neg]; norm_num
      _ ≤ ∑ j : Fin k, (1 - (χ (Pi.single j 1)).re) :=
          Finset.single_le_sum (f := fun j : Fin k ↦ 1 - (χ (Pi.single j 1)).re)
            (fun j _ ↦ hnonneg j) (Finset.mem_univ i₀)
  have hlap : charLapEigenvalue (hypercubeMultiset k) χ =
      (1 / (k : ℝ)) * ∑ j : Fin k, (1 - (χ (Pi.single j 1)).re) := by
    rw [charLapEigenvalue_eq_one_sub_re, card_hypercubeMultiset, hypercubeMultiset_def,
      Multiset.map_map]
    simp only [Function.comp_def]
    change 1 - (1 / (k : ℝ)) * ∑ j : Fin k, (χ (Pi.single j 1)).re =
      (1 / (k : ℝ)) * ∑ j : Fin k, (1 - (χ (Pi.single j 1)).re)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
  rw [hlap]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  linarith [show (1 / (k : ℝ)) * 2 = 2 / (k : ℝ) by ring]

/-- The second normalized Laplacian eigenvalue of the `k`-dimensional Boolean hypercube
`hypercubeCayley k` equals `2 / k`. -/
@[simp, grind =]
theorem lambda2_hypercubeCayley (k : ℕ) [NeZero k] :
    (hypercubeCayley k).lambda2 = 2 / (k : ℝ) := by
  let hS := isValidCayleyMultiset_hypercubeMultiset k
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  apply le_antisymm
  · have hle := hS.charLapEigenvalue_ge_lambda2 (hypercubeCoordChar_ne_one i₀)
    rwa [charLapEigenvalue_hypercubeCoordChar] at hle
  · obtain ⟨χ, hχ, hlam⟩ := hS.exists_ne_one_charLapEigenvalue_eq_lambda2
    change (hypercubeCayley k).lambda2 = charLapEigenvalue (hypercubeMultiset k) χ at hlam
    exact hlam ▸ two_div_le_charLapEigenvalue_hypercube hχ

/-- The Goemans–Linial SDP relaxation value of `hypercubeCayley k` equals `2 / k`. -/
@[simp, grind =]
theorem glSDP_hypercubeCayley (k : ℕ) [NeZero k] :
    (hypercubeCayley k).glSDP = 2 / (k : ℝ) := by
  have hex := (isValidCayleyMultiset_hypercubeMultiset k).cubelike_exactness
  change (hypercubeCayley k).lambda2 = (hypercubeCayley k).glSDP ∧ _ at hex
  rw [← hex.1, lambda2_hypercubeCayley]

/-- The uniform sparsest cut of `hypercubeCayley k` equals `2 / k`. -/
@[simp, grind =]
theorem sparsestCut_hypercubeCayley (k : ℕ) [NeZero k] :
    (hypercubeCayley k).sparsestCut = 2 / (k : ℝ) := by
  have hex := (isValidCayleyMultiset_hypercubeMultiset k).cubelike_exactness
  change (hypercubeCayley k).lambda2 = (hypercubeCayley k).glSDP ∧
    (hypercubeCayley k).glSDP = (hypercubeCayley k).sparsestCut at hex
  rw [← hex.2, ← hex.1, lambda2_hypercubeCayley]

/-- Every coordinate hyperplane `charKer (hypercubeCoordChar i)` achieves the optimal uniform cut
sparsity `2 / k` on `hypercubeCayley k`. -/
theorem cutSparsity_hypercubeCayley_coordHyperplane (k : ℕ) [NeZero k] (i : Fin k) :
    (hypercubeCayley k).cutSparsity (charKer (hypercubeCoordChar i) : Set (Fin k → ZMod 2)) =
      2 / (k : ℝ) := by
  let hS := isValidCayleyMultiset_hypercubeMultiset k
  have h2 : 2 ≤ charImageCard (hypercubeCoordChar i) :=
    (two_le_charImageCard_iff _).mpr (hypercubeCoordChar_ne_one i)
  have hle : charImageCard (hypercubeCoordChar i) ≤ 2 :=
    (charImageCard_le_exponent (hypercubeCoordChar i)).trans_eq hS.exponent_pi_zmod_two
  have hq : charImageCard (hypercubeCoordChar i) = 2 := by omega
  rw [hypercubeCayley_def, IsValidCayleyMultiset.cayley_def,
    cutSparsity_charKer_of_charImageCard_eq_two hS.ne_zero hS.symm hq,
    charLapEigenvalue_hypercubeCoordChar]

end HypercubeBenchmark

end Papers.arxiv_2609_05368
