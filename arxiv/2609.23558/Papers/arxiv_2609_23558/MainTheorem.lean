module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.HilbertSchmidtChaos
public import Papers.arxiv_2609_23558.OperatorSudakovClosing

/-!
# Main Theorems: Operator-Norm and Hilbert–Schmidt Sudakov Minoration

This module closes the coupled finite-set fixed-point argument and establishes the headline results
of `arXiv:2609.23558v2` (*Operator-norm Sudakov minoration for Gaussian chaos of order two*) under
standard Lean axioms:

1. **Coupled fixed-point closure**: on any finite matrix family `T`, taking `Λ_op` to be the
   maximum of `minSepOp E * √(log |E|) / S(T)` over all subsets `E ⊆ T` of cardinality `≥ 2`,
   combining `hilbertSchmidt_sudakov_of_op_sudakov_on_subsets` (`Λ_hs ≤ 960 (1 + √Λ_op)`) with
   `op_sudakov_of_hilbertSchmidt_sudakov_on_subsets` (`Λ_op ≤ D₁ + D₂ Λ_hs`) yields a universal
   algebraic upper bound `Λ_op ≤ C_op` and `Λ_hs ≤ C_hs` independent of `T, d, n`.
2. **Theorem 1.1 (`\label{thm:main}`, eqs. `(1.1)`–`(1.2)`)**:
   - `operator_sudakov_minoration`: packing form on `Finset (Matrix (Fin d) (Fin n) ℝ)`.
   - `operator_sudakov_minoration_fin`: indexed `Fin m → Matrix (Fin d) (Fin n) ℝ` form.
   - `operator_sudakov_coveringNumber`: operator-norm covering-number form.
3. **Talagrand's Hilbert–Schmidt chaos Sudakov minoration**:
   - `hilbertSchmidt_chaos_sudakov`: packing form.
   - `hilbertSchmidt_chaos_coveringNumber`: Frobenius covering-number form.
4. **Corollary 6.3 (`\label{cor:projections}`, eq. `(6.7)`)**:
   - `symm_quadForm_oscillation_ge`: oscillation lower bound for general symmetric matrices.
   - `equal_rank_projections_oscillation`: oscillation lower bound for equal-rank orthogonal
     projections.

## Main declarations

- `Papers.arxiv_2609_23558.operator_sudakov_minoration`
- `Papers.arxiv_2609_23558.operator_sudakov_minoration_fin`
- `Papers.arxiv_2609_23558.operator_sudakov_coveringNumber`
- `Papers.arxiv_2609_23558.hilbertSchmidt_chaos_sudakov`
- `Papers.arxiv_2609_23558.hilbertSchmidt_chaos_coveringNumber`
- `Papers.arxiv_2609_23558.symm_quadForm_oscillation_ge`
- `Papers.arxiv_2609_23558.equal_rank_projections_oscillation`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Section 1, Theorem 1.1 (`\label{thm:main}`, eqs. `(1.1)`–`(1.2)`, lines 103–116) and Section 6
    (lines 821–871): `operator_sudakov_minoration`, `operator_sudakov_minoration_fin`,
    `operator_sudakov_coveringNumber`.
  - Section 6, eq. `(6.1)` (`\label{eq:known-HS}`, lines 794–798): `hilbertSchmidt_chaos_sudakov`,
    `hilbertSchmidt_chaos_coveringNumber`.
  - Section 6, Corollary 6.3 (`\label{cor:projections}`, eq. `(6.7)`, lines 883–902):
    `symm_quadForm_oscillation_ge`, `equal_rank_projections_oscillation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_23558

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-! ### 1. Coupled Finite-Set Fixed-Point Closure -/

private lemma exists_maximal_op_separated {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ⊆ T,
      (∀ A ∈ U, ∀ B ∈ U, A ≠ B → ε ≤ ‖A - B‖) ∧
      (∀ A ∈ T, ∃ B ∈ U, ‖A - B‖ < ε) := by
  classical
  let ℱ := T.powerset.filter fun U ↦ ∀ A ∈ U, ∀ B ∈ U, A ≠ B → ε ≤ ‖A - B‖
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hU_mem
  refine ⟨U, hU_mem.1, hU_mem.2, fun A hA ↦ ?_⟩
  by_contra hno; push Not at hno
  have hAU : A ∉ U := fun hAU ↦ by
    have := hno A hAU; simp at this; linarith
  have hcard := hU_max (insert A U) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hU_mem.1), fun X hX Y hY hXY ↦ by
      rcases Finset.mem_insert.mp hX with rfl | hXU <;>
        rcases Finset.mem_insert.mp hY with rfl | hYU
      · exact absurd rfl hXY
      · exact hno Y hYU
      · rw [← neg_sub, norm_neg]; exact hno X hXU
      · exact hU_mem.2 X hXU Y hYU hXY⟩)
  rw [Finset.card_insert_of_notMem hAU] at hcard; omega

private lemma exists_maximal_frob_separated_main {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {u : ℝ} (hu : 0 < u) :
    ∃ U ⊆ T,
      (∀ A ∈ U, ∀ B ∈ U, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)) ∧
      (∀ A ∈ T, ∃ B ∈ U, Matrix.matrixFrobNorm (A - B) < u) := by
  classical
  let ℱ := T.powerset.filter fun U ↦
    ∀ A ∈ U, ∀ B ∈ U, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hU_mem
  refine ⟨U, hU_mem.1, hU_mem.2, fun A hA ↦ ?_⟩
  by_contra hno; push Not at hno
  have hAU : A ∉ U := fun hAU ↦ by
    have := hno A hAU; rw [sub_self, Matrix.matrixFrobNorm_zero] at this; linarith
  have hcard := hU_max (insert A U) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hU_mem.1), fun X hX Y hY hXY ↦ by
      rcases Finset.mem_insert.mp hX with rfl | hXU <;>
        rcases Finset.mem_insert.mp hY with rfl | hYU
      · exact absurd rfl hXY
      · exact hno Y hYU
      · rw [← neg_sub, Matrix.matrixFrobNorm_neg]; exact hno X hXU
      · exact hU_mem.2 X hXU Y hYU hXY⟩)
  rw [Finset.card_insert_of_notMem hAU] at hcard; omega

private lemma sqrt_le_of_le_add_mul_sqrt {x P Q : ℝ}
    (hx : 0 < x) (hP : 0 < P) (hQ : 0 < Q) (hle : x ≤ P + Q * Real.sqrt x) :
    Real.sqrt x ≤ Q + Real.sqrt P := by
  by_contra hgt; push Not at hgt
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hsqP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP.le
  have hlt1 : Real.sqrt P < Real.sqrt x := by linarith
  have hlt2 : P < Real.sqrt P * Real.sqrt x :=
    hsqP.symm.trans_lt (mul_lt_mul_of_pos_left hlt1 (Real.sqrt_pos.mpr hP))
  have hlt3 : (Q + Real.sqrt P) * Real.sqrt x < x :=
    (mul_lt_mul_of_pos_right hgt (Real.sqrt_pos.mpr hx)).trans_eq hsq
  linarith

private theorem exists_coupled_op_hs_bounds :
    ∃ C_op C_hs : ℝ, 0 < C_op ∧ 0 < C_hs ∧
      ∀ {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)),
        (∀ a : ℝ, 0 < a → (∀ A ∈ T, ∀ B ∈ T, A ≠ B → a ≤ ‖A - B‖) →
          a * Real.sqrt (Real.log (T.card : ℝ)) ≤ C_op * bilinearGaussianWidth T) ∧
        (∀ u : ℝ, 0 < u → (∀ A ∈ T, ∀ B ∈ T, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)) →
          u * (Real.log (T.card : ℝ)) ^ ((1 : ℝ) / 4) ≤ C_hs * bilinearGaussianWidth T) := by
  classical
  obtain ⟨D₁, D₂, hD₁, hD₂, hop_of_hs⟩ := op_sudakov_of_hilbertSchmidt_sudakov_on_subsets
  let P : ℝ := D₁ + 960 * D₂
  let Q : ℝ := 960 * D₂
  let C_op : ℝ := (Q + Real.sqrt P) ^ 2
  let C_hs : ℝ := 960 * (1 + Real.sqrt C_op)
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hC_op_pos : 0 < C_op := by dsimp only [C_op]; positivity
  have hC_hs_pos : 0 < C_hs := by dsimp only [C_hs]; positivity
  refine ⟨C_op, C_hs, hC_op_pos, hC_hs_pos, ?_⟩
  intro d n T
  by_cases hT2 : 2 ≤ T.card
  · -- Non-trivial case: 2 ≤ T.card
    have hW_pos : 0 < bilinearGaussianWidth T := by
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hT2
      have hnorm_pos : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
      have h1 := one_div_pi_mul_opNorm_sub_le_bilinearGaussianWidth_pair A B
      have h2 := bilinearGaussianWidth_mono ⟨A, Finset.mem_insert_self A {B}⟩
        (Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB))
      have h3 : (0 : ℝ) < (1 / Real.pi) * ‖A - B‖ :=
        mul_pos (div_pos zero_lt_one Real.pi_pos) hnorm_pos
      exact lt_of_lt_of_le h3 (h1.trans h2)
    let ℱ : Finset (Finset (Matrix (Fin d) (Fin n) ℝ)) :=
      T.powerset.filter fun E ↦ 2 ≤ E.card
    have hT_mem : T ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hT2⟩
    let minSepOp : Finset (Matrix (Fin d) (Fin n) ℝ) → ℝ := fun E ↦
      if h : E.offDiag.Nonempty then E.offDiag.inf' h (fun AB ↦ ‖AB.1 - AB.2‖) else 0
    have hminSep_pos : ∀ E, 2 ≤ E.card → 0 < minSepOp E := fun E hE ↦ by
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hE
      have hne : E.offDiag.Nonempty := ⟨(A, B), Finset.mem_offDiag.mpr ⟨hA, hB, hAB⟩⟩
      simp only [minSepOp, hne, ↓reduceDIte, Finset.lt_inf'_iff]
      intro AB hAB'
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hAB').2.2)
    have hminSep_le : ∀ E, 2 ≤ E.card → ∀ A ∈ E, ∀ B ∈ E, A ≠ B → minSepOp E ≤ ‖A - B‖ :=
      fun E hE A hA B hB hAB ↦ by
        have hmem : (A, B) ∈ E.offDiag := Finset.mem_offDiag.mpr ⟨hA, hB, hAB⟩
        have hne : E.offDiag.Nonempty := ⟨(A, B), hmem⟩
        simp only [minSepOp, hne, ↓reduceDIte]
        exact Finset.inf'_le (fun AB ↦ ‖AB.1 - AB.2‖) hmem
    have hle_minSep : ∀ E, 2 ≤ E.card → ∀ a : ℝ,
        (∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖) → a ≤ minSepOp E := fun E hE a hsep ↦ by
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hE
      have hne : E.offDiag.Nonempty := ⟨(A, B), Finset.mem_offDiag.mpr ⟨hA, hB, hAB⟩⟩
      simp only [minSepOp, hne, ↓reduceDIte]
      refine Finset.le_inf' hne _ fun AB hAB' ↦ ?_
      rcases Finset.mem_offDiag.mp hAB' with ⟨h1, h2, h3⟩
      exact hsep AB.1 h1 AB.2 h2 h3
    let ratio : Finset (Matrix (Fin d) (Fin n) ℝ) → ℝ := fun E ↦
      minSepOp E * Real.sqrt (Real.log (E.card : ℝ)) / bilinearGaussianWidth T
    let Λ_op : ℝ := ℱ.sup' ⟨T, hT_mem⟩ ratio
    have hΛ_op_pos : 0 < Λ_op := by
      have hlogT : 0 < Real.log (T.card : ℝ) :=
        Real.log_pos (by have : (2 : ℝ) ≤ (T.card : ℝ) := (by exact_mod_cast hT2); linarith)
      have hratT : 0 < ratio T :=
        div_pos (mul_pos (hminSep_pos T hT2) (Real.sqrt_pos.mpr hlogT)) hW_pos
      exact hratT.trans_le (Finset.le_sup' ratio hT_mem)
    have hOp : ∀ E ⊆ T, 2 ≤ E.card → ∀ a : ℝ, 0 < a →
        (∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖) →
        a * Real.sqrt (Real.log (E.card : ℝ)) ≤ Λ_op * bilinearGaussianWidth T := by
      intro E hET hE2 a _ha hsep
      have hE_mem : E ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hET, hE2⟩
      have hrat_le : ratio E ≤ Λ_op := Finset.le_sup' ratio hE_mem
      have ha_le : a ≤ minSepOp E := hle_minSep E hE2 a hsep
      have h1 : a * Real.sqrt (Real.log (E.card : ℝ)) ≤
          minSepOp E * Real.sqrt (Real.log (E.card : ℝ)) :=
        mul_le_mul_of_nonneg_right ha_le (Real.sqrt_nonneg _)
      have h2 : minSepOp E * Real.sqrt (Real.log (E.card : ℝ)) ≤
          Λ_op * bilinearGaussianWidth T := by
        exact (div_le_iff₀ hW_pos).mp hrat_le
      exact h1.trans h2
    let Λ_hs : ℝ := 960 * (1 + Real.sqrt Λ_op)
    have hΛ_hs_pos : 0 < Λ_hs := by dsimp only [Λ_hs]; positivity
    have hHS := hilbertSchmidt_sudakov_of_op_sudakov_on_subsets hΛ_op_pos hOp
    have hΛ_le : Λ_op ≤ P + Q * Real.sqrt Λ_op := by
      refine Finset.sup'_le ⟨T, hT_mem⟩ ratio fun E hE_mem ↦ ?_
      rcases Finset.mem_filter.mp hE_mem with ⟨hET_pow, hE2⟩
      have hET : E ⊆ T := Finset.mem_powerset.mp hET_pow
      have hbound := hop_of_hs hΛ_hs_pos hHS E hET hE2 (minSepOp E) (hminSep_pos E hE2)
        (hminSep_le E hE2)
      have hdiv : ratio E ≤ D₁ + D₂ * Λ_hs := (div_le_iff₀ hW_pos).mpr hbound
      refine hdiv.trans_eq ?_
      dsimp only [P, Q, Λ_hs]; ring
    have hsqrt_le : Real.sqrt Λ_op ≤ Q + Real.sqrt P :=
      sqrt_le_of_le_add_mul_sqrt hΛ_op_pos hP_pos hQ_pos hΛ_le
    have hΛ_op_le_C : Λ_op ≤ C_op := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg Λ_op) hsqrt_le 2
      rwa [Real.sq_sqrt hΛ_op_pos.le] at hsq
    have hΛ_hs_le_C : Λ_hs ≤ C_hs := by
      have hsq := Real.sqrt_le_sqrt hΛ_op_le_C
      dsimp only [Λ_hs, C_hs]; linarith
    refine ⟨fun a ha hsep ↦ ?_, fun u hu hsep ↦ ?_⟩
    · exact (hOp T Finset.Subset.rfl hT2 a ha hsep).trans
        (mul_le_mul_of_nonneg_right hΛ_op_le_C hW_pos.le)
    · exact (hHS T Finset.Subset.rfl hT2 u hu hsep).trans
        (mul_le_mul_of_nonneg_right hΛ_hs_le_C hW_pos.le)
  · -- Trivial case: T.card ≤ 1
    have hlog0 : Real.log (T.card : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : T.card ≤ 1) with h | h <;> simp [h]
    refine ⟨fun a _ _ ↦ ?_, fun u _ _ ↦ ?_⟩
    · rw [hlog0, Real.sqrt_zero, mul_zero]
      exact mul_nonneg hC_op_pos.le (bilinearGaussianWidth_nonneg T)
    · rw [hlog0, Real.zero_rpow (by norm_num), mul_zero]
      exact mul_nonneg hC_hs_pos.le (bilinearGaussianWidth_nonneg T)

/-! ### 2. Theorem 1.1: Operator-Norm Sudakov Minoration (`\label{thm:main}`,
  eqs. `(1.1)`–`(1.2)`) -/

/-- **Theorem 1.1, packing form (`\label{thm:main}`, eq. `(1.1)`)**:
there exists a universal constant `c > 0` such that for any finite family
`T : Finset (Matrix (Fin d) (Fin n) ℝ)` separated by `a > 0` in Euclidean operator norm,
`c * a * √(log |T|) ≤ bilinearGaussianWidth T`. -/
theorem operator_sudakov_minoration :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {a : ℝ} (_ha : 0 < a)
        (_hsep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → a ≤ ‖A - B‖),
        c * a * Real.sqrt (Real.log (T.card : ℝ)) ≤ bilinearGaussianWidth T := by
  obtain ⟨C_op, _, hC_op_pos, _, hbound⟩ := exists_coupled_op_hs_bounds
  refine ⟨1 / C_op, div_pos zero_lt_one hC_op_pos, fun {d n} T {a} ha hsep ↦ ?_⟩
  have h1 := (hbound T).1 a ha hsep
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hC_op_pos.le)
  have hcancel : (1 / C_op) * (C_op * bilinearGaussianWidth T) = bilinearGaussianWidth T := by
    field_simp [hC_op_pos.ne']
  linarith

/-- **Theorem 1.1, indexed `Fin m` form (`\label{thm:main}`, eq. `(1.1)`)**:
there exists a universal constant `c > 0` such that for any family
`A : Fin m → Matrix (Fin d) (Fin n) ℝ` with `a ≤ ‖A i - A j‖` (`a > 0`) for `i ≠ j`,
`c * a * √(log m) ≤ bilinearGaussianWidth (Finset.univ.image A)`. -/
theorem operator_sudakov_minoration_fin :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m d n : ℕ} (A : Fin m → Matrix (Fin d) (Fin n) ℝ) {a : ℝ} (_ha : 0 < a)
        (_hsep : ∀ i j : Fin m, i ≠ j → a ≤ ‖A i - A j‖),
        c * a * Real.sqrt (Real.log (m : ℝ)) ≤ bilinearGaussianWidth (Finset.univ.image A) := by
  obtain ⟨c, hc_pos, hmain⟩ := operator_sudakov_minoration
  refine ⟨c, hc_pos, fun {m d n} A {a} ha hsep ↦ ?_⟩
  have hinj : Function.Injective A := fun i j hij ↦ by
    by_contra hne
    have h1 := hsep i j hne
    rw [hij, sub_self, norm_zero] at h1
    linarith
  have hcard : (Finset.univ.image A).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsep_img : ∀ X ∈ Finset.univ.image A, ∀ Y ∈ Finset.univ.image A, X ≠ Y → a ≤ ‖X - Y‖ := by
    intro X hX Y hY hXY
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
    exact hsep i j (fun h ↦ hXY (congrArg A h))
  simpa [hcard] using hmain (Finset.univ.image A) ha hsep_img

/-- **Theorem 1.1, covering-number form (`\label{thm:main}`, eq. `(1.2)`)**:
there exists a universal constant `C > 0` such that for any finite family
`T : Finset (Matrix (Fin d) (Fin n) ℝ)` and every `ε > 0`,
`ε * √(log N(T, ‖·‖_op, ε)) ≤ C * bilinearGaussianWidth T`. -/
theorem operator_sudakov_coveringNumber :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {ε : ℝ} (_hε : 0 < ε),
        ε * Real.sqrt (Real.log ((Metric.coveringNumber ε.toNNReal
          (T : Set (Matrix (Fin d) (Fin n) ℝ))).toNat : ℝ)) ≤
          C * bilinearGaussianWidth T := by
  obtain ⟨C_op, _, hC_op_pos, _, hbound⟩ := exists_coupled_op_hs_bounds
  refine ⟨C_op, hC_op_pos, fun {d n} T {ε} hε ↦ ?_⟩
  obtain ⟨U, hUT, hU_sep, hU_cov⟩ := exists_maximal_op_separated T hε
  have hcov : Metric.IsCover ε.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ)) (U : Set _) := by
    intro A hA
    obtain ⟨B, hBU, hAB⟩ := hU_cov A hA
    refine ⟨B, hBU, ?_⟩
    change edist A B ≤ (ε.toNNReal : ℝ≥0∞)
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal ε hε.le, dist_eq_norm]
    exact hAB.le
  have hcov_le_encard :
      Metric.coveringNumber ε.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ)) ≤ (U.card : ℕ∞) := by
    calc Metric.coveringNumber ε.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ))
        ≤ (U : Set _).encard := hcov.coveringNumber_le_encard (Finset.coe_subset.mpr hUT)
      _ = (U.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard U
  set N : ℕ := (Metric.coveringNumber ε.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ))).toNat
  have hN_le : N ≤ U.card := ENat.toNat_le_of_le_natCast hcov_le_encard
  by_cases hN2 : 2 ≤ N
  · have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (U.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hN_le)
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (U.card : ℝ)) :=
      Real.sqrt_le_sqrt hlog_le
    calc ε * Real.sqrt (Real.log (N : ℝ))
        ≤ ε * Real.sqrt (Real.log (U.card : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hε.le
      _ ≤ C_op * bilinearGaussianWidth U := (hbound U).1 ε hε hU_sep
      _ ≤ C_op * bilinearGaussianWidth T :=
          mul_le_mul_of_nonneg_left (bilinearGaussianWidth_mono hU_ne hUT) hC_op_pos.le
  · have hlog0 : Real.log (N : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : N ≤ 1) with h | h <;> simp [h]
    rw [hlog0, Real.sqrt_zero, mul_zero]
    exact mul_nonneg hC_op_pos.le (bilinearGaussianWidth_nonneg T)

end L2OperatorNorm

/-! ### 3. Talagrand's Hilbert–Schmidt Chaos Sudakov Minoration -/

/-- **Talagrand's Hilbert–Schmidt chaos Sudakov minoration, packing form**:
there exists a universal constant `c > 0` such that for any finite family
`T : Finset (Matrix (Fin d) (Fin n) ℝ)` separated by `u > 0` in Hilbert–Schmidt (Frobenius) norm,
`c * u * (log |T|)^(1/4) ≤ bilinearGaussianWidth T`. -/
theorem hilbertSchmidt_chaos_sudakov :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {u : ℝ} (_hu : 0 < u)
        (_hsep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → u ≤ Matrix.matrixFrobNorm (A - B)),
        c * u * (Real.log (T.card : ℝ)) ^ ((1 : ℝ) / 4) ≤ bilinearGaussianWidth T := by
  obtain ⟨_, C_hs, _, hC_hs_pos, hbound⟩ := exists_coupled_op_hs_bounds
  refine ⟨1 / C_hs, div_pos zero_lt_one hC_hs_pos, fun {d n} T {u} hu hsep ↦ ?_⟩
  have h1 := (hbound T).2 u hu hsep
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hC_hs_pos.le)
  have hcancel : (1 / C_hs) * (C_hs * bilinearGaussianWidth T) = bilinearGaussianWidth T := by
    field_simp [hC_hs_pos.ne']
  linarith

/-- **Talagrand's Hilbert–Schmidt chaos Sudakov minoration, covering-number form**:
there exists a universal constant `C > 0` such that for any finite family
`T : Finset (Matrix (Fin d) (Fin n) ℝ)` and every `u > 0`,
`u * (log N(T, ‖·‖_HS, u))^(1/4) ≤ C * bilinearGaussianWidth T`. -/
theorem hilbertSchmidt_chaos_coveringNumber :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {u : ℝ} (_hu : 0 < u),
        let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin d) (n := Fin n) (α := ℝ)
        u * (Real.log ((Metric.coveringNumber u.toNNReal
          (T : Set (Matrix (Fin d) (Fin n) ℝ))).toNat : ℝ)) ^ ((1 : ℝ) / 4) ≤
          C * bilinearGaussianWidth T := by
  obtain ⟨_, C_hs, _, hC_hs_pos, hbound⟩ := exists_coupled_op_hs_bounds
  refine ⟨C_hs, hC_hs_pos, fun {d n} T {u} hu ↦ ?_⟩
  intro _
  obtain ⟨U, hUT, hU_sep, hU_cov⟩ := exists_maximal_frob_separated_main T hu
  have hcov : Metric.IsCover u.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ)) (U : Set _) := by
    intro A hA
    obtain ⟨B, hBU, hAB⟩ := hU_cov A hA
    refine ⟨B, hBU, ?_⟩
    change edist A B ≤ (u.toNNReal : ℝ≥0∞)
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal u hu.le, dist_eq_norm,
      ← Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact hAB.le
  have hcov_le_encard :
      Metric.coveringNumber u.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ)) ≤ (U.card : ℕ∞) := by
    calc Metric.coveringNumber u.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ))
        ≤ (U : Set _).encard := hcov.coveringNumber_le_encard (Finset.coe_subset.mpr hUT)
      _ = (U.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard U
  set N : ℕ := (Metric.coveringNumber u.toNNReal (T : Set (Matrix (Fin d) (Fin n) ℝ))).toNat
  have hN_le : N ≤ U.card := ENat.toNat_le_of_le_natCast hcov_le_encard
  by_cases hN2 : 2 ≤ N
  · have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN2); linarith)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (U.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hN_le)
    have hrpow_le : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (Real.log (U.card : ℝ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hlogN_nn hlog_le (by norm_num)
    calc u * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)
        ≤ u * (Real.log (U.card : ℝ)) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hrpow_le hu.le
      _ ≤ C_hs * bilinearGaussianWidth U := (hbound U).2 u hu hU_sep
      _ ≤ C_hs * bilinearGaussianWidth T :=
          mul_le_mul_of_nonneg_left (bilinearGaussianWidth_mono hU_ne hUT) hC_hs_pos.le
  · have hlog0 : Real.log (N : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : N ≤ 1) with h | h <;> simp [h]
    rw [hlog0, Real.zero_rpow (by norm_num), mul_zero]
    exact mul_nonneg hC_hs_pos.le (bilinearGaussianWidth_nonneg T)

/-! ### 4. Corollary 6.3: Quadratic-Form & Equal-Rank Projections Oscillation -/

section Projections

open scoped Matrix.Norms.L2Operator

/-- **Symmetric quadratic-form oscillation lower bound**:
there exists a universal constant `c > 0` such that for any nonempty finite family of symmetric
matrices `P : Fin m → Matrix (Fin n) (Fin n) ℝ` separated by `a > 0` in operator norm,
`c * a * √(log m) ≤ 𝔼[max_i z^T P_i z - min_i z^T P_i z]`. -/
theorem symm_quadForm_oscillation_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n : ℕ} (hm : 1 ≤ m) {a : ℝ} (_ha : 0 < a)
        (P : Fin m → Matrix (Fin n) (Fin n) ℝ)
        (_hsymm : ∀ i : Fin m, (P i).IsSymm)
        (_hsep : ∀ i j : Fin m, i ≠ j → a ≤ ‖P i - P j‖),
        c * a * Real.sqrt (Real.log (m : ℝ)) ≤
          ∫ z : EuclideanSpace ℝ (Fin n),
            ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
                fun i ↦ ⟪z, (P i).toEuclideanLin z⟫) -
              (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
                fun i ↦ ⟪z, (P i).toEuclideanLin z⟫))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨c₀, hc₀_pos, hfin⟩ := operator_sudakov_minoration_fin
  refine ⟨2 * c₀, by positivity, fun {m n} hm {a} ha P hsymm hsep ↦ ?_⟩
  have h1 := hfin P ha hsep
  have h2 := two_mul_bilinearGaussianWidth_le_integral_symm_oscillation hm P hsymm
  linarith

/-- **Corollary 6.3 (`\label{cor:projections}`, eq. `(6.7)`)**:
there exists a universal constant `c > 0` such that for any nonempty finite family of equal-rank
orthogonal projections `P : Fin m → Matrix (Fin n) (Fin n) ℝ` separated by `a > 0` in operator
norm, `c * a * √(log m) ≤ 𝔼[max_i z^T P_i z - min_i z^T P_i z]`. -/
theorem equal_rank_projections_oscillation :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m n : ℕ} (hm : 1 ≤ m) {a : ℝ} (_ha : 0 < a)
        (P : Fin m → Matrix (Fin n) (Fin n) ℝ)
        (_hsymm : ∀ i : Fin m, (P i).IsSymm)
        (_hidem : ∀ i : Fin m, P i * P i = P i)
        (_hrank : ∃ r : ℕ, ∀ i : Fin m, (P i).rank = r)
        (_hsep : ∀ i j : Fin m, i ≠ j → a ≤ ‖P i - P j‖),
        c * a * Real.sqrt (Real.log (m : ℝ)) ≤
          ∫ z : EuclideanSpace ℝ (Fin n),
            ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
                fun i ↦ ⟪z, (P i).toEuclideanLin z⟫) -
              (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
                fun i ↦ ⟪z, (P i).toEuclideanLin z⟫))
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨c, hc_pos, hsymm_osc⟩ := symm_quadForm_oscillation_ge
  exact ⟨c, hc_pos, fun {m n} hm {a} ha P hsymm _hidem _hrank hsep ↦ hsymm_osc hm ha P hsymm hsep⟩

end Projections

end Papers.arxiv_2609_23558
