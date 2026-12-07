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

public import Papers.arxiv_2609_23558.Pruning
public import Papers.arxiv_2609_23558.DualCover
public import Papers.arxiv_2609_23558.Compression

import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Localization, Bounded-Row Estimate, and Symmetric Polarization Reduction

This module formalizes the intermediate localization and reduction results from Sections 4 and 6 of
`arXiv:2609.23558v2` (*Operator-norm Sudakov minoration for Gaussian chaos of order two*) under
standard Lean axioms:

1. **Bounded-radius row estimate (`bounded_row_log_card_le`, `bounded_row_sqrt_log_card_le`,
eqs. `(4.5)`–`(4.6)`)**:
   combining bounded-matrix pruning (`bounded_matrix_pruning`), dual convex packing bounds
   (`log_convexPackingNumber_le`), and symmetric convex hull invariance
   (`integral_supportSup_symConvexHull_eq`), any `a`-separated finite family `E ⊆ ℝ^{r × n}` with
   `‖A‖ ≤ L * a` satisfies `log |E| ≤ C_L (r^2 + 1 + (W(E) / a)^2 + r W(E) / a)` and
   `√(log |E|) ≤ C'_L (1 + r + W(E) / a)`.
2. **Dyadic scale localization (`finsetOpPackingCard`, `exists_dyadic_op_scale_cluster`, eq.
`(6.2)`)**:
   maximizing `4^j log Pack(T, 2^j a)` over `j ≥ 0` and intersecting with a maximal `2s`-net
   produces `s ≥ a`, `q > 0`, and an `s`-separated subfamily `T₀ ⊆ T` with
   `a √(log |T|) ≤ s √q`, `log |T₀| ≥ 3q / 4`, and `diam_op(T₀) ≤ 4s`.
3. **Symmetric quadratic-form oscillation reduction
   (`two_mul_bilinearGaussianWidth_le_integral_symm_oscillation`, Section 6,
   `\label{cor:projections}` polarization step)**:
   rotational invariance of `(g, h) ↦ ((g + h) / √2, (g - h) / √2)` yields
   `2 * S({P_i}) ≤ 𝔼[max_i z^T P_i z - min_i z^T P_i z]` for any nonempty finite family of
   symmetric matrices `P_1, …, P_m`.
4. **Non-degenerate witness (`exists_nontrivial_operator_sudakov_witness`)**:
   explicit `3`-element non-diagonal separated matrix family in `Matrix (Fin 2) (Fin 2) ℝ`.

The closing Section 6 deduction, Theorem 1.1, Talagrand's Hilbert–Schmidt
chaos Sudakov minoration, and Corollary 6.3
are completed in `OperatorSudakovClosing.lean` and `MainTheorem.lean`.

## Main declarations

- `Papers.arxiv_2609_23558.bounded_row_log_card_le`
- `Papers.arxiv_2609_23558.bounded_row_sqrt_log_card_le`
- `Papers.arxiv_2609_23558.finsetOpPackingCard`
- `Papers.arxiv_2609_23558.exists_dyadic_op_scale_cluster`
- `Papers.arxiv_2609_23558.two_mul_bilinearGaussianWidth_le_integral_symm_oscillation`
- `Papers.arxiv_2609_23558.exists_nontrivial_operator_sudakov_witness`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`:
  - Section 4, Corollary 4.4 (`\label{cor:bounded-row}`, eqs. `(4.5)`–`(4.6)`, lines 625–640):
    `bounded_row_log_card_le`, `bounded_row_sqrt_log_card_le`.
  - Section 6, Lemma 6.1 (`\label{lem:dyadic}`, eq. `(6.2)`, lines 800–819):
    `finsetOpPackingCard`, `exists_dyadic_op_scale_cluster`.
  - Section 6, Corollary 6.3 polarization step (`\label{cor:projections}`, lines 892–900):
    `two_mul_bilinearGaussianWidth_le_integral_symm_oscillation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal NNReal Pointwise

namespace Papers.arxiv_2609_23558

/-! ### 1. Corollary 4.4: Bounded-Radius Row Estimate -/

/-- **Corollary 4.4, logarithmic form (`\label{cor:bounded-row}`, eq. `(4.5)`)**:
for every `L ≥ 1`, there exists `C_L > 0` such that for any `1 ≤ r`, `n`, `a > 0`, and any
nonempty finite `a`-separated family `E : Finset (Matrix (Fin r) (Fin n) ℝ)` with
`‖A‖ ≤ L * a` for all `A ∈ E`,
`Real.log (E.card : ℝ) ≤ C_L * ((r : ℝ) ^ 2 + 1 + (W(E) / a) ^ 2 + (r : ℝ) * W(E) / a)`. -/
theorem bounded_row_log_card_le {L : ℝ} (hL : 1 ≤ L) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ {r n : ℕ} (_hr : 1 ≤ r) {a : ℝ} (_ha : 0 < a)
        (E : Finset (Matrix (Fin r) (Fin n) ℝ)) (_hE_ne : 1 ≤ E.card)
        (_hE_sep : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖)
        (_hE_bnd : ∀ A ∈ E, ‖A‖ ≤ L * a),
        Real.log (E.card : ℝ) ≤
          C_L * ((r : ℝ) ^ 2 + 1 + (absBilinearGaussianWidth E / a) ^ 2 +
            (r : ℝ) * absBilinearGaussianWidth E / a) := by
  obtain ⟨c_L, C₁, hcL_pos, hC₁_pos, hprune⟩ := bounded_matrix_pruning hL
  obtain ⟨C₂, hC₂_pos, hdual⟩ := log_convexPackingNumber_le
  let α : ℝ := max 1 (max (1 / c_L) (1 / c_L ^ 2))
  have hα_ge1 : 1 ≤ α := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  refine ⟨C₁ * (1 + C₂ * α), by positivity, fun {r n} hr {a} ha E hE_ne hE_sep hE_bnd ↦ ?_⟩
  have hE_nonempty : E.Nonempty := Finset.card_pos.mp (by omega)
  let K : Set (Matrix (Fin r) (Fin n) ℝ) :=
    convexHull ℝ ((E : Set (Matrix (Fin r) (Fin n) ℝ)) ∪
      -(E : Set (Matrix (Fin r) (Fin n) ℝ)))
  have h1 := hprune hr ha E hE_ne hE_sep hE_bnd
  have h2 := hdual (nonempty_symConvexHull hE_nonempty) (isCompact_symConvexHull E)
    (convex_symConvexHull E) (symm_symConvexHull E) (mul_pos hcL_pos ha)
  have hW_eq : (∫ gh, supportSup K (Matrix.vecMulVec gh.1.ofLp gh.2.ofLp) ∂(stdGaussianPair r n)) =
      absBilinearGaussianWidth E := integral_supportSup_symConvexHull_eq hE_nonempty
  rw [hW_eq] at h2
  set W : ℝ := absBilinearGaussianWidth E
  have hW_nn : 0 ≤ W := absBilinearGaussianWidth_nonneg E
  have hdiv_sq : (W / (c_L * a)) ^ 2 ≤ α * (W / a) ^ 2 := by
    have heq : (W / (c_L * a)) ^ 2 = (1 / c_L ^ 2) * (W / a) ^ 2 := by
      field_simp [hcL_pos.ne', ha.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
  have hdiv_lin : (r : ℝ) * W / (c_L * a) ≤ α * ((r : ℝ) * W / a) := by
    have heq : (r : ℝ) * W / (c_L * a) = (1 / c_L) * ((r : ℝ) * W / a) := by
      field_simp [hcL_pos.ne', ha.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hpack_le : Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) ≤
      (C₂ * α) * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a) := by
    have hsum : 1 + (W / (c_L * a)) ^ 2 + (r : ℝ) * W / (c_L * a) ≤
        α * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a) := by
      nlinarith [sq_nonneg (r : ℝ)]
    exact h2.trans (by
      calc C₂ * (1 + (W / (c_L * a)) ^ 2 + (r : ℝ) * W / (c_L * a))
          ≤ C₂ * (α * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a)) :=
            mul_le_mul_of_nonneg_left hsum hC₂_pos.le
        _ = (C₂ * α) * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a) := by ring)
  have hr2_le : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a := by
    have : 0 ≤ (r : ℝ) * W / a := by positivity
    nlinarith [sq_nonneg (W / a)]
  calc Real.log (E.card : ℝ)
      ≤ C₁ * (r : ℝ) ^ 2 + C₁ * Real.log ((convexPackingNumber K (c_L * a)).toNat : ℝ) := h1
    _ ≤ C₁ * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a) +
          C₁ * ((C₂ * α) * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a)) :=
        add_le_add (mul_le_mul_of_nonneg_left hr2_le hC₁_pos.le)
          (mul_le_mul_of_nonneg_left hpack_le hC₁_pos.le)
    _ = C₁ * (1 + C₂ * α) * ((r : ℝ) ^ 2 + 1 + (W / a) ^ 2 + (r : ℝ) * W / a) := by ring

/-- **Corollary 4.4, square-root form (`\label{cor:bounded-row}`, eq. `(4.6)`)**:
with `C'_L = √(2 C_L)`, `√(log |E|) ≤ C'_L * (1 + r + W(E) / a)`. -/
theorem bounded_row_sqrt_log_card_le {L : ℝ} (hL : 1 ≤ L) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ {r n : ℕ} (_hr : 1 ≤ r) {a : ℝ} (_ha : 0 < a)
        (E : Finset (Matrix (Fin r) (Fin n) ℝ)) (_hE_ne : 1 ≤ E.card)
        (_hE_sep : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → a ≤ ‖A - B‖)
        (_hE_bnd : ∀ A ∈ E, ‖A‖ ≤ L * a),
        Real.sqrt (Real.log (E.card : ℝ)) ≤
          C_L * (1 + (r : ℝ) + absBilinearGaussianWidth E / a) := by
  obtain ⟨C₁, hC₁_pos, hlog⟩ := bounded_row_log_card_le hL
  refine ⟨Real.sqrt (2 * C₁), Real.sqrt_pos.mpr (by positivity),
    fun {r n} hr {a} ha E hE_ne hE_sep hE_bnd ↦ ?_⟩
  set x : ℝ := absBilinearGaussianWidth E / a
  have hx_nn : 0 ≤ x := div_nonneg (absBilinearGaussianWidth_nonneg E) ha.le
  have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hquad : (r : ℝ) ^ 2 + 1 + x ^ 2 + (r : ℝ) * x ≤ 2 * (1 + (r : ℝ) + x) ^ 2 := by
    nlinarith
  have hbound : Real.log (E.card : ℝ) ≤ (Real.sqrt (2 * C₁) * (1 + (r : ℝ) + x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc Real.log (E.card : ℝ)
        ≤ C₁ * ((r : ℝ) ^ 2 + 1 + x ^ 2 + (r : ℝ) * x) := by
          refine (hlog hr ha E hE_ne hE_sep hE_bnd).trans_eq ?_
          dsimp only [x]; ring
      _ ≤ C₁ * (2 * (1 + (r : ℝ) + x) ^ 2) := mul_le_mul_of_nonneg_left hquad hC₁_pos.le
      _ = 2 * C₁ * (1 + (r : ℝ) + x) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (by positivity))

/-! ### 2. Lemma 6.1: Dyadic Scale Localization (`\label{lem:dyadic}`, eq. `(6.2)`) -/

/-- Maximum cardinality of an `r`-separated subset of `T` in operator norm (`\Pack(T, r)`). -/
def finsetOpPackingCard {d n : ℕ} (T : Finset (Matrix (Fin d) (Fin n) ℝ)) (r : ℝ) : ℕ :=
  by
    classical
    exact (T.powerset.filter fun U ↦ ∀ A ∈ U, ∀ B ∈ U, A ≠ B → r ≤ ‖A - B‖).sup Finset.card

private lemma card_le_finsetOpPackingCard {d n : ℕ}
    {T U : Finset (Matrix (Fin d) (Fin n) ℝ)} {r : ℝ} (hU_sub : U ⊆ T)
    (hU_sep : ∀ A ∈ U, ∀ B ∈ U, A ≠ B → r ≤ ‖A - B‖) :
    U.card ≤ finsetOpPackingCard T r := by
  classical
  dsimp only [finsetOpPackingCard]
  convert Finset.le_sup (f := Finset.card)
    (s := T.powerset.filter fun V ↦ ∀ A ∈ V, ∀ B ∈ V, A ≠ B → r ≤ ‖A - B‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU_sub, hU_sep⟩)

private lemma exists_finsetOpPacking {d n : ℕ}
    (T : Finset (Matrix (Fin d) (Fin n) ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ U ⊆ T,
      U.card = finsetOpPackingCard T r ∧
      (∀ A ∈ U, ∀ B ∈ U, A ≠ B → r ≤ ‖A - B‖) ∧
      (∀ A ∈ T, ∃ B ∈ U, ‖A - B‖ < r) := by
  classical
  let ℱ := T.powerset.filter fun U ↦ ∀ A ∈ U, ∀ B ∈ U, A ≠ B → r ≤ ‖A - B‖
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, by simp⟩⟩
  have hU_card_eq : U.card = finsetOpPackingCard T r := by
    dsimp only [finsetOpPackingCard]
    refine le_antisymm ?_ (Finset.sup_le fun V hV ↦ hU_max V hV)
    convert Finset.le_sup (f := Finset.card) hU_mem
  rw [Finset.mem_filter, Finset.mem_powerset] at hU_mem
  refine ⟨U, hU_mem.1, hU_card_eq, hU_mem.2, fun A hA ↦ ?_⟩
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

private lemma finsetOpPackingCard_le_one_of_gt {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} {r : ℝ}
    (hr : ∀ A ∈ T, ∀ B ∈ T, ‖A - B‖ < r) :
    finsetOpPackingCard T r ≤ 1 := by
  classical
  dsimp only [finsetOpPackingCard]
  refine Finset.sup_le fun U hU ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hU
  refine Finset.card_le_one.mpr fun A hA B hB ↦ ?_
  by_contra hne
  have h1 := hU.2 A hA B hB hne
  have h2 := hr A (hU.1 hA) B (hU.1 hB)
  linarith

/-- **Lemma 6.1 (`\label{lem:dyadic}`, eq. `(6.2)`)**:
if `T : Finset (Matrix (Fin d) (Fin n) ℝ)` (`2 ≤ T.card`) is `a`-separated (`a > 0`) in
operator norm, with `p = Real.log (T.card : ℝ) > 0`, there exist `s ≥ a`, `q > 0`, and an
`s`-separated subfamily `T₀ ⊆ T` such that
`a * √p ≤ s * √q`, `(3 / 4) * q ≤ Real.log (T₀.card : ℝ)`, and `‖A - B‖ ≤ 4 * s` for all
`A, B ∈ T₀`. -/
theorem exists_dyadic_op_scale_cluster {d n : ℕ}
    {T : Finset (Matrix (Fin d) (Fin n) ℝ)} (hcard : 2 ≤ T.card) {a : ℝ} (ha : 0 < a)
    (hsep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → a ≤ ‖A - B‖) :
    ∃ (s q : ℝ) (T₀ : Finset (Matrix (Fin d) (Fin n) ℝ)),
      a ≤ s ∧
      0 < q ∧
      T₀ ⊆ T ∧
      2 ≤ T₀.card ∧
      (∀ A ∈ T₀, ∀ B ∈ T₀, A ≠ B → s ≤ ‖A - B‖) ∧
      a * Real.sqrt (Real.log (T.card : ℝ)) ≤ s * Real.sqrt q ∧
      (3 / 4 : ℝ) * q ≤ Real.log (T₀.card : ℝ) ∧
      (∀ A ∈ T₀, ∀ B ∈ T₀, ‖A - B‖ ≤ 4 * s) := by
  classical
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℝ := Real.log (T.card : ℝ)
  have hT_ge2 : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
  have hp_pos : 0 < p := Real.log_pos (by linarith)
  let q_fn : ℕ → ℝ := fun j ↦ Real.log (finsetOpPackingCard T ((2 : ℝ) ^ j * a) : ℝ)
  have hq0 : q_fn 0 = p := by
    have hpack0 : finsetOpPackingCard T ((2 : ℝ) ^ 0 * a) = T.card := by
      rw [pow_zero, one_mul]
      refine le_antisymm ?_ (card_le_finsetOpPackingCard Finset.Subset.rfl hsep)
      dsimp only [finsetOpPackingCard]
      refine Finset.sup_le fun U hU ↦ ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      exact Finset.card_le_card hU.1
    dsimp only [q_fn]; rw [hpack0]
  let D_max : ℝ := T.sup' hT_ne fun A ↦ 2 * ‖A‖ + 1
  have hD_pos : 0 < D_max := by
    obtain ⟨A₀, hA₀⟩ := hT_ne
    have : 0 < 2 * ‖A₀‖ + 1 := by positivity
    exact this.trans_le (Finset.le_sup' (fun A ↦ 2 * ‖A‖ + 1) hA₀)
  let J₀ : ℕ := ⌈D_max / a⌉₊ + 1
  have hq_vanish : ∀ j : ℕ, J₀ ≤ j → q_fn j = 0 := fun j hj ↦ by
    have h2j_gt : D_max < (2 : ℝ) ^ j * a := by
      have hj_real : D_max / a < (j : ℝ) := by
        have h1 : D_max / a ≤ (⌈D_max / a⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (J₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        dsimp only [J₀] at h2; push_cast at h2; linarith
      have hj_lt_pow : (j : ℝ) < (2 : ℝ) ^ j := by
        have : j < 2 ^ j := Nat.lt_two_pow_self
        exact_mod_cast this
      calc D_max = (D_max / a) * a := by field_simp [ha.ne']
        _ < (j : ℝ) * a := mul_lt_mul_of_pos_right hj_real ha
        _ < (2 : ℝ) ^ j * a := mul_lt_mul_of_pos_right hj_lt_pow ha
    have hpack_le1 : finsetOpPackingCard T ((2 : ℝ) ^ j * a) ≤ 1 :=
      finsetOpPackingCard_le_one_of_gt fun A hA B hB ↦ by
        have hA_le : 2 * ‖A‖ + 1 ≤ D_max := Finset.le_sup' (fun X ↦ 2 * ‖X‖ + 1) hA
        have hB_le : 2 * ‖B‖ + 1 ≤ D_max := Finset.le_sup' (fun X ↦ 2 * ‖X‖ + 1) hB
        have hdiff : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
        linarith
    have hnonpos : (finsetOpPackingCard T ((2 : ℝ) ^ j * a) : ℝ) ≤ 1 := by exact_mod_cast hpack_le1
    have hge1 : (1 : ℝ) ≤ (finsetOpPackingCard T ((2 : ℝ) ^ j * a) : ℝ) := by
      obtain ⟨A₀, hA₀⟩ := hT_ne
      have h1 : ({A₀} : Finset _).card ≤ finsetOpPackingCard T ((2 : ℝ) ^ j * a) :=
        card_le_finsetOpPackingCard (Finset.singleton_subset_iff.mpr hA₀) (by simp)
      exact_mod_cast h1
    dsimp only [q_fn]
    exact Real.log_eq_zero.mpr (Or.inr (Or.inl (le_antisymm hnonpos hge1)))
  let score : ℕ → ℝ := fun j ↦ (4 : ℝ) ^ j * q_fn j
  have hrange_ne : (Finset.range (J₀ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ J₀)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.range (J₀ + 1)) score hrange_ne
  have hj₀_ge0 : p ≤ score j₀ := by
    have h0_mem : 0 ∈ Finset.range (J₀ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ J₀)
    have h0_score : score 0 = p := by dsimp only [score]; rw [pow_zero, one_mul, hq0]
    exact h0_score ▸ hj₀_max 0 h0_mem
  have hj₀_ge_all : ∀ j : ℕ, score j ≤ score j₀ := fun j ↦ by
    by_cases hj_le : j ≤ J₀
    · exact hj₀_max j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
    · push Not at hj_le
      have h0 : score j = 0 := by dsimp only [score]; rw [hq_vanish j hj_le.le, mul_zero]
      rw [h0]; linarith
  let s : ℝ := (2 : ℝ) ^ j₀ * a
  let q : ℝ := q_fn j₀
  have hs_ge_a : a ≤ s := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
    dsimp only [s]; nlinarith
  have hq_pos : 0 < q := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ j₀ := pow_pos (by norm_num) j₀
    by_contra hq_nonpos; push Not at hq_nonpos
    have hsc_nonpos : score j₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4pos.le hq_nonpos
    linarith
  have hsq_eq : s ^ 2 * q = a ^ 2 * score j₀ := by
    dsimp only [s, score, q]
    rw [mul_pow, ← pow_mul]
    have h24 : ((2 : ℝ) ^ (j₀ * 2)) = (4 : ℝ) ^ j₀ := by
      rw [mul_comm, pow_mul]; norm_num
    rw [h24]; ring
  have hprod_ge : a * Real.sqrt p ≤ s * Real.sqrt q := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le, hsq_eq]
    exact mul_le_mul_of_nonneg_left hj₀_ge0 (sq_nonneg a)
  have hq_next : q_fn (j₀ + 1) ≤ q / 4 := by
    have h1 := hj₀_ge_all (j₀ + 1)
    dsimp only [score, q] at h1
    rw [pow_succ] at h1
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ j₀ := pow_pos (by norm_num) j₀
    nlinarith
  obtain ⟨S_pack, hS_sub, hS_card, hS_sep, _⟩ := exists_finsetOpPacking T (by positivity : 0 < s)
  obtain ⟨C_net, hC_sub, _, hC_sep, hC_cov⟩ :=
    exists_finsetOpPacking T (by positivity : 0 < 2 * s)
  have hC_card_le : C_net.card ≤ finsetOpPackingCard T ((2 : ℝ) ^ (j₀ + 1) * a) := by
    have heq2s : (2 : ℝ) ^ (j₀ + 1) * a = 2 * s := by
      dsimp only [s]; rw [pow_succ]; ring
    rw [heq2s]
    exact card_le_finsetOpPackingCard hC_sub hC_sep
  have hS_pos : 1 ≤ S_pack.card := by
    have hlog_pos : 0 < Real.log (S_pack.card : ℝ) := by
      rw [hS_card]; exact hq_pos
    by_contra h0; push Not at h0
    have hle1 : (S_pack.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S_pack.card ≤ 1)
    linarith [Real.log_nonpos (Nat.cast_nonneg _) hle1]
  have hC_ne : C_net.Nonempty := by
    obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < S_pack.card)
    obtain ⟨B₀, hB₀, _⟩ := hC_cov A₀ (hS_sub hA₀)
    exact ⟨B₀, hB₀⟩
  let fiber : Matrix (Fin d) (Fin n) ℝ → Finset (Matrix (Fin d) (Fin n) ℝ) :=
    fun B ↦ S_pack.filter (fun A ↦ ‖A - B‖ ≤ 2 * s)
  have hcover_S : S_pack.card ≤ ∑ B ∈ C_net, (fiber B).card := by
    have hsub_bi : S_pack ⊆ C_net.biUnion fiber := by
      intro A hA
      obtain ⟨B, hB, hdist⟩ := hC_cov A (hS_sub hA)
      exact Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨hA, hdist.le⟩⟩
    exact (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
  obtain ⟨B₀, hB₀_mem, hB₀_max⟩ := Finset.exists_max_image C_net (fun B ↦ (fiber B).card) hC_ne
  let T₀ : Finset (Matrix (Fin d) (Fin n) ℝ) := fiber B₀
  have hS_le_prod : (S_pack.card : ℝ) ≤ (C_net.card : ℝ) * (T₀.card : ℝ) := by
    have hnat : S_pack.card ≤ C_net.card * T₀.card :=
      hcover_S.trans ((Finset.sum_le_sum fun B hB ↦ hB₀_max B hB).trans_eq
        (by simp [T₀, Finset.sum_const]))
    exact_mod_cast hnat
  have hT₀_pos : 1 ≤ T₀.card := by
    by_contra h0; push Not at h0
    have hT₀_0 : T₀.card = 0 := by omega
    rw [hT₀_0, Nat.cast_zero, mul_zero] at hS_le_prod
    have : (1 : ℝ) ≤ (S_pack.card : ℝ) := by exact_mod_cast hS_pos
    linarith
  have hC_pos : 1 ≤ C_net.card := Finset.card_pos.mpr hC_ne
  have hlog_C : Real.log (C_net.card : ℝ) ≤ q / 4 := by
    have h1 : Real.log (C_net.card : ℝ) ≤
        Real.log (finsetOpPackingCard T ((2 : ℝ) ^ (j₀ + 1) * a) : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr hC_card_le)
    exact h1.trans hq_next
  have hlog_T₀ : (3 / 4 : ℝ) * q ≤ Real.log (T₀.card : ℝ) := by
    have hlog_prod := Real.log_le_log (by positivity : (0 : ℝ) < (S_pack.card : ℝ)) hS_le_prod
    rw [Real.log_mul (by positivity) (by positivity), hS_card] at hlog_prod
    change q ≤ Real.log (C_net.card : ℝ) + Real.log (T₀.card : ℝ) at hlog_prod
    linarith
  have hT₀_ge2 : 2 ≤ T₀.card := by
    by_contra hlt2; push Not at hlt2
    have hle1 : (T₀.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : T₀.card ≤ 1)
    linarith [Real.log_nonpos (Nat.cast_nonneg _) hle1]
  refine ⟨s, q, T₀, hs_ge_a, hq_pos, (Finset.filter_subset _ _).trans hS_sub, hT₀_ge2, ?_,
    hprod_ge, hlog_T₀, ?_⟩
  · intro A hA B hB hne
    exact hS_sep A (Finset.filter_subset _ _ hA) B (Finset.filter_subset _ _ hB) hne
  · intro A hA B hB
    have hA_dist : ‖A - B₀‖ ≤ 2 * s := (Finset.mem_filter.mp hA).2
    have hB_dist : ‖B - B₀‖ ≤ 2 * s := (Finset.mem_filter.mp hB).2
    have htri : ‖A - B‖ ≤ ‖A - B₀‖ + ‖B - B₀‖ := by
      calc ‖A - B‖ = ‖(A - B₀) - (B - B₀)‖ := by congr 1; abel
        _ ≤ ‖A - B₀‖ + ‖B - B₀‖ := norm_sub_le _ _
    linarith

/-! ### 3. Symmetric Quadratic-Form Polarization Reduction (Section 6) -/

private lemma symm_bilinearForm_polarization {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : P.IsSymm) (g h : EuclideanSpace ℝ (Fin n)) :
    bilinearForm P g h =
      (1 / 2 : ℝ) *
        (bilinearForm P ((1 / Real.sqrt 2) • (g + h)) ((1 / Real.sqrt 2) • (g + h)) -
          bilinearForm P ((1 / Real.sqrt 2) • (g - h)) ((1 / Real.sqrt 2) • (g - h))) := by
  have hgh : bilinearForm P h g = bilinearForm P g h := by
    rw [bilinearForm_apply, bilinearForm_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : P j i = P i j := congrFun (congrFun hsymm i) j
    rw [hij]; ring
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
        = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [h2]
  symm
  calc (1 / 2 : ℝ) *
        (bilinearForm P ((1 / Real.sqrt 2) • (g + h)) ((1 / Real.sqrt 2) • (g + h)) -
          bilinearForm P ((1 / Real.sqrt 2) • (g - h)) ((1 / Real.sqrt 2) • (g - h)))
      = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (2 * bilinearForm P g h) := by
          rw [bilinearForm_smul_left, bilinearForm_smul_right,
            bilinearForm_smul_left, bilinearForm_smul_right,
            bilinearForm_add_left, bilinearForm_add_right, bilinearForm_add_right,
            bilinearForm_sub_left, bilinearForm_sub_right, bilinearForm_sub_right, hgh]
          ring
    _ = (1 / 2) * (2 * bilinearForm P g h) := by rw [hsq2]
    _ = bilinearForm P g h := by ring

private lemma integrable_quadForm_stdGaussian {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, P.toEuclideanLin z⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, P.toEuclideanLin z⟫) :=
    continuous_id.inner ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap P).continuous)
  have hcoord : ∀ i : Fin n, Integrable
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪EuclideanSpace.single i 1, z⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian (EuclideanSpace.single i 1) 2 (by simp)
        |>.integrable_norm_pow two_ne_zero)
  have hnorm_sq : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have hpt : (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) =
        fun z ↦ ∑ i : Fin n, ⟪EuclideanSpace.single i 1, z⟫ ^ 2 := by
      ext z; rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [EuclideanSpace.inner_single_left]
    rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ hcoord i
  have hbound : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P‖ * ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    hnorm_sq.const_mul _
  refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪z, P.toEuclideanLin z⟫|
      ≤ ‖z‖ * ‖P.toEuclideanLin z‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left
          (((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P).le_opNorm z)
          (norm_nonneg _)
    _ = ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P‖ * ‖z‖ ^ 2 := by ring

private lemma integrable_sup'_quadForm {m n : ℕ} (hm : 0 < m)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i ↦ ⟪z, (P i).toEuclideanLin z⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  suffices h : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs fun i ↦ ⟪z, (P i).toEuclideanLin z⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) from h Finset.univ huniv
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using integrable_quadForm_stdGaussian (P i)
  | cons i s hi hs ih =>
    have hcons : (s.cons i hi).Nonempty := Finset.cons_nonempty hi
    have hpt : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (s.cons i hi).sup' hcons fun j ↦ ⟪z, (P j).toEuclideanLin z⟫) =
        fun z ↦ max ⟪z, (P i).toEuclideanLin z⟫
          (s.sup' hs fun j ↦ ⟪z, (P j).toEuclideanLin z⟫) := by
      ext z; exact Finset.sup'_cons hs (fun j ↦ ⟪z, (P j).toEuclideanLin z⟫)
    rw [hpt]; exact (integrable_quadForm_stdGaussian (P i)).sup ih

private lemma integrable_inf'_quadForm {m n : ℕ} (hm : 0 < m)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i ↦ ⟪z, (P i).toEuclideanLin z⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  suffices h : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ s.inf' hs fun i ↦ ⟪z, (P i).toEuclideanLin z⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) from h Finset.univ huniv
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.inf'_singleton] using integrable_quadForm_stdGaussian (P i)
  | cons i s hi hs ih =>
    have hcons : (s.cons i hi).Nonempty := Finset.cons_nonempty hi
    have hpt : (fun z : EuclideanSpace ℝ (Fin n) ↦
        (s.cons i hi).inf' hcons fun j ↦ ⟪z, (P j).toEuclideanLin z⟫) =
        fun z ↦ min ⟪z, (P i).toEuclideanLin z⟫
          (s.inf' hs fun j ↦ ⟪z, (P j).toEuclideanLin z⟫) := by
      ext z; exact Finset.inf'_cons hs (fun j ↦ ⟪z, (P j).toEuclideanLin z⟫)
    rw [hpt]; exact (integrable_quadForm_stdGaussian (P i)).inf ih

private lemma map_splitSum_stdGaussian (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))).map
        (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
          (WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp (Sum.inl i)),
            WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp (Sum.inr i)))) =
      stdGaussianPair n n := by
  let π : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp (Sum.inl i)),
      WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp (Sum.inr i)))
  have hπ_meas : Measurable π :=
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inl i)).measurable)).prodMk
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i)).measurable))
  rw [stdGaussianPair_def]
  refine MeasureTheory.charFun_eq_prod_iff.mp fun t ↦ ?_
  let tLR : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim t.ofLp.1.ofLp t.ofLp.2.ofLp)
  have hinner : ∀ g, ⟪WithLp.toLp 2 (π g), t⟫ = ⟪g, tLR⟫ := fun g ↦ by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fintype.sum_sum_type]
    simp [π, tLR, RCLike.inner_apply, conj_trivial]
  have hnorm : ‖tLR‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp [tLR]
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) hπ_meas, charFun_apply,
    integral_map ((WithLp.measurable_toLp 2 _).comp hπ_meas).aemeasurable (by fun_prop)]
  simp_rw [Function.comp_apply, hinner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1; norm_cast; linarith

private lemma measurePreserving_orthoRotate_stdGaussianPair (n : ℕ) :
    MeasurePreserving
      (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ((1 / Real.sqrt 2) • (gh.1 + gh.2), (1 / Real.sqrt 2) • (gh.1 - gh.2)))
      (stdGaussianPair n n) (stdGaussianPair n n) := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c * c = 1 / 2 := by
    dsimp only [c]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [h2]
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (c • (1 : Matrix (Fin n) (Fin n) ℝ)) (c • (1 : Matrix (Fin n) (Fin n) ℝ))
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)) (-c • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hL_ortho : L * (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * Lᵀ = 1 := by
    rw [Matrix.mul_one]
    dsimp only [L]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Algebra.mul_smul_comm, mul_one,
      neg_smul, Matrix.transpose_neg, mul_neg, add_neg_cancel, smul_neg, neg_neg,
      smul_smul, hc_sq, one_div]
    have hhalf : (2⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← add_smul]; norm_num
    rw [hhalf, ← Matrix.fromBlocks_one]
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))
  have hμ_rot : μ.map (fun w ↦ L.toEuclideanLin w) = μ := by
    have h1 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) Matrix.PosSemidef.one L
      (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    simp only [map_zero, add_zero, hL_ortho, multivariateGaussian_zero_one] at h1
    exact h1
  let π : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp (Sum.inl i)),
      WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp (Sum.inr i)))
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun gh ↦ ((1 / Real.sqrt 2) • (gh.1 + gh.2), (1 / Real.sqrt 2) • (gh.1 - gh.2))
  have hπ_cont : Continuous π :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inl i)))).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (PiLp.continuous_apply 2 (fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i))))
  have hΦ_cont : Continuous Φ :=
    ((continuous_const (y := (1 / Real.sqrt 2 : ℝ))).smul
        (continuous_fst.add continuous_snd)).prodMk
      ((continuous_const (y := (1 / Real.sqrt 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  have hcomm : Φ ∘ π = π ∘ (fun w ↦ L.toEuclideanLin w) := by
    ext w i <;>
    · simp only [Function.comp_apply, Φ, π, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, L, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c]
      ring
  refine ⟨hΦ_cont.measurable, ?_⟩
  rw [← map_splitSum_stdGaussian n,
    Measure.map_map hΦ_cont.measurable hπ_cont.measurable, hcomm,
    ← Measure.map_map hπ_cont.measurable
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap L).continuous.measurable,
    hμ_rot]

/-- **Symmetric quadratic-form oscillation reduction (Section 6)**:
for any nonempty finite family `P : Fin m → Matrix (Fin n) (Fin n) ℝ` of symmetric matrices
(`∀ i, (P i).IsSymm`), rotational invariance of `(g, h) ↦ ((g + h) / √2, (g - h) / √2)` yields
`2 * bilinearGaussianWidth (Finset.univ.image P) ≤
  ∫ z, (sup_i ⟪z, (P i).toEuclideanLin z⟫ - inf_i ⟪z, (P i).toEuclideanLin z⟫)
    ∂stdGaussian (EuclideanSpace ℝ (Fin n))`. -/
theorem two_mul_bilinearGaussianWidth_le_integral_symm_oscillation {m n : ℕ}
    (hm : 1 ≤ m) (P : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i : Fin m, (P i).IsSymm) :
    2 * bilinearGaussianWidth (Finset.univ.image P) ≤
      ∫ z : EuclideanSpace ℝ (Fin n),
        ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            fun i ↦ ⟪z, (P i).toEuclideanLin z⟫) -
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            fun i ↦ ⟪z, (P i).toEuclideanLin z⟫))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let T : Finset (Matrix (Fin n) (Fin n) ℝ) := Finset.univ.image P
  have hT_ne : T.Nonempty := Finset.image_nonempty.mpr huniv
  let quadMax : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ Finset.univ.sup' huniv fun i ↦ ⟪z, (P i).toEuclideanLin z⟫
  let quadMin : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ Finset.univ.inf' huniv fun i ↦ ⟪z, (P i).toEuclideanLin z⟫
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun gh ↦ ((1 / Real.sqrt 2) • (gh.1 + gh.2), (1 / Real.sqrt 2) • (gh.1 - gh.2))
  have hmp := measurePreserving_orthoRotate_stdGaussianPair n
  have hpt : ∀ gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      T.sup' hT_ne (fun A ↦ bilinearForm A gh.1 gh.2) ≤
        (1 / 2 : ℝ) * (quadMax (Φ gh).1 - quadMin (Φ gh).2) := fun gh ↦ by
    refine Finset.sup'_le hT_ne _ fun A hA ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    rw [symm_bilinearForm_polarization (hsymm i) gh.1 gh.2]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hle1 : bilinearForm (P i) (Φ gh).1 (Φ gh).1 ≤ quadMax (Φ gh).1 :=
      Finset.le_sup' (fun j : Fin m ↦ ⟪(Φ gh).1, (P j).toEuclideanLin (Φ gh).1⟫)
        (Finset.mem_univ i)
    have hle2 : quadMin (Φ gh).2 ≤ bilinearForm (P i) (Φ gh).2 (Φ gh).2 :=
      Finset.inf'_le (fun j : Fin m ↦ ⟪(Φ gh).2, (P j).toEuclideanLin (Φ gh).2⟫)
        (Finset.mem_univ i)
    linarith
  have hint_max : Integrable quadMax (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_sup'_quadForm hm P
  have hint_min : Integrable quadMin (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    integrable_inf'_quadForm hm P
  change 2 * bilinearGaussianWidth T ≤
    ∫ z : EuclideanSpace ℝ (Fin n), (quadMax z - quadMin z)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
  clear_value quadMax quadMin
  have hint_prod : Integrable
      (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (quadMax uv.1 - quadMin uv.2))
      (stdGaussianPair n n) := by
    rw [stdGaussianPair_def]
    exact ((hint_max.comp_fst _).sub (hint_min.comp_snd _)).const_mul (1 / 2 : ℝ)
  have hint_comp : Integrable
      (fun gh : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * (quadMax (Φ gh).1 - quadMin (Φ gh).2))
      (stdGaussianPair n n) :=
    hmp.integrable_comp_of_integrable hint_prod
  have hW_le : bilinearGaussianWidth T ≤
      (1 / 2 : ℝ) *
        ∫ z : EuclideanSpace ℝ (Fin n), (quadMax z - quadMin z)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [bilinearGaussianWidth_of_nonempty hT_ne]
    calc ∫ gh, T.sup' hT_ne (fun A ↦ bilinearForm A gh.1 gh.2) ∂(stdGaussianPair n n)
        ≤ ∫ gh, (1 / 2 : ℝ) * (quadMax (Φ gh).1 - quadMin (Φ gh).2) ∂(stdGaussianPair n n) :=
          integral_mono (integrable_sup'_bilinearForm hT_ne) hint_comp hpt
      _ = ∫ uv, (1 / 2 : ℝ) * (quadMax uv.1 - quadMin uv.2) ∂(stdGaussianPair n n) := by
          have hint_map : AEStronglyMeasurable
              (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                (1 / 2 : ℝ) * (quadMax uv.1 - quadMin uv.2))
              ((stdGaussianPair n n).map Φ) :=
            hmp.map_eq.symm ▸ hint_prod.aestronglyMeasurable
          conv_rhs => rw [← hmp.map_eq]
          rw [integral_map hmp.measurable.aemeasurable hint_map]
      _ = (1 / 2 : ℝ) *
            ((∫ uv, quadMax uv.1 ∂(stdGaussianPair n n)) -
              (∫ uv, quadMin uv.2 ∂(stdGaussianPair n n))) := by
          rw [stdGaussianPair_def, integral_const_mul,
            integral_sub (hint_max.comp_fst _) (hint_min.comp_snd _)]
      _ = (1 / 2 : ℝ) *
            ((∫ z, quadMax z ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) -
              (∫ z, quadMin z ∂(stdGaussian (EuclideanSpace ℝ (Fin n))))) := by
          rw [stdGaussianPair_def, integral_prod _ (hint_max.comp_fst _),
            integral_prod _ (hint_min.comp_snd _)]
          simp [integral_const, probReal_univ]
      _ = (1 / 2 : ℝ) *
            ∫ z : EuclideanSpace ℝ (Fin n), (quadMax z - quadMin z)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
          rw [integral_sub hint_max hint_min]
  linarith

/-! ### 4. Non-Degenerate Witness -/

private lemma abs_entry_le_opNorm {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
  have hej_norm : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ej, Pi.single_apply]
  have hentry : (M.toEuclideanLin ej).ofLp i = M i j := by
    simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  calc |M i j| = |(M.toEuclideanLin ej).ofLp i| := by rw [hentry]
    _ ≤ ‖M.toEuclideanLin ej‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (M.toEuclideanLin ej) i
    _ ≤ ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖ * ‖ej‖ :=
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M).le_opNorm ej
    _ = ‖M‖ := by rw [hej_norm, mul_one]; rfl

/-- **Non-degenerate witness**: there exists a `3`-element non-diagonal `1`-separated family
`T : Finset (Matrix (Fin 2) (Fin 2) ℝ)` with `0 < bilinearGaussianWidth T`. -/
theorem exists_nontrivial_operator_sudakov_witness :
    ∃ T : Finset (Matrix (Fin 2) (Fin 2) ℝ),
      2 ≤ T.card ∧
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (1 : ℝ) ≤ ‖A - B‖) ∧
      (∃ A ∈ T, ∃ i j : Fin 2, i ≠ j ∧ A i j ≠ 0) ∧
      0 < bilinearGaussianWidth T := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 then (if j = 0 then (1 : ℝ) else -1) else 0
  have h01 : A₀ ≠ A₁ := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [A₀, A₁] at this
  have h02 : A₀ ≠ A₂ := fun h ↦ by
    have := congrFun (congrFun h 1) 0; simp [A₀, A₂] at this
  have h12 : A₁ ≠ A₂ := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [A₁, A₂] at this
  let T : Finset (Matrix (Fin 2) (Fin 2) ℝ) := {A₀, A₁, A₂}
  have hcard : 2 ≤ T.card := by
    have h1 : A₁ ∉ ({A₂} : Finset _) := by simp [h12]
    have h0 : A₀ ∉ ({A₁, A₂} : Finset _) := by simp [h01, h02]
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]
    omega
  have hsep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (1 : ℝ) ≤ ‖A - B‖ := by
    intro A hA B hB hAB
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    all_goals try exact absurd rfl hAB
    · exact (by simpa [A₀, A₁] using abs_entry_le_opNorm (A₀ - A₁) 0 0)
    · exact (by simpa [A₀, A₂] using abs_entry_le_opNorm (A₀ - A₂) 1 0)
    · exact (by simpa [A₀, A₁] using abs_entry_le_opNorm (A₁ - A₀) 0 0)
    · exact (by simpa [A₁, A₂] using abs_entry_le_opNorm (A₁ - A₂) 0 0)
    · exact (by simpa [A₀, A₂] using abs_entry_le_opNorm (A₂ - A₀) 1 0)
    · exact (by simpa [A₁, A₂] using abs_entry_le_opNorm (A₂ - A₁) 0 0)
  have hsub01 : ({A₀, A₁} : Finset (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ T := by
    intro X hX
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hX ⊢
    rcases hX with rfl | rfl <;> simp
  have h2pt := one_div_pi_mul_opNorm_sub_le_bilinearGaussianWidth_pair A₀ A₁
  have hsep01 : (1 : ℝ) ≤ ‖A₀ - A₁‖ := by
    simpa [A₀, A₁] using abs_entry_le_opNorm (A₀ - A₁) 0 0
  have hmono := bilinearGaussianWidth_mono ⟨A₀, Finset.mem_insert_self A₀ {A₁}⟩ hsub01
  have hpi_inv_pos : (0 : ℝ) < 1 / Real.pi := div_pos zero_lt_one Real.pi_pos
  have hmul : (1 / Real.pi) * 1 ≤ (1 / Real.pi) * ‖A₀ - A₁‖ :=
    mul_le_mul_of_nonneg_left hsep01 hpi_inv_pos.le
  have hW_pos : 0 < bilinearGaussianWidth T := by linarith
  refine ⟨T, hcard, hsep, ⟨A₁, by simp [T], 0, 1, by decide, by simp [A₁]⟩, hW_pos⟩

end Papers.arxiv_2609_23558
