module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Linear maps in
   $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving parallel and TEA pairs",
   arXiv:2606.03281, https://arxiv.org/abs/2606.03281. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03281.LInfinityL1

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Real $\ell_\infty^2$ and TEA Pair Preservers (`arXiv:2606.03281v1`, Sec. 2)

This module formalizes the remaining Section 2 results of Arpita Mal,
*Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs*
(`arXiv:2606.03281v1`): real $\ell_\infty^2 \to \ell_1^m / \ell_1$ parallel and TEA pair
preservers, non-injective TEA pair preservers,
zero-operator characterizations into strictly convex and $\ell_1$ targets,
and the real $\ell_\infty^2 \to \mathcal{Y}$ TEA pair preserver classification.

## Main declarations

* `piLpTop_finTwo_real_to_piLpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_real_to_piLpOne_preservesParallelPairs_iff`,
  `piLpTop_finTwo_real_to_lpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_real_to_lpOne_preservesParallelPairs_iff`: characterizations of real
  $\ell_\infty^2 \to \ell_1^m$ and $\ell_\infty^2 \to \ell_1$ TEA and parallel pair preservers.
* `piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`,
  `lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`,
  `c0_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`,
  `piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`: non-injective TEA pair
  preservers vanish when either `3 ≤ n`, the domain is infinite-dimensional, or `𝕜 = ℂ`.
* `piLpTop_to_strictConvex_preservesTEAPairs_iff`, `piLpTop_to_piLpOne_preservesTEAPairs_iff`,
  `piLpTop_to_lpOne_preservesTEAPairs_iff`, `lpTop_to_strictConvex_preservesTEAPairs_iff`,
  `lpTop_to_piLpOne_preservesTEAPairs_iff`, `lpTop_to_lpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_complex_to_strictConvex_preservesTEAPairs_iff`,
  `piLpTop_finTwo_complex_to_piLpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_complex_to_lpOne_preservesTEAPairs_iff`: only the zero operator preserves TEA
  pairs into strictly convex spaces, $\ell_1^m$, or $\ell_1$.
* `piLpTop_finTwo_real_to_strictConvex_preservesTEAPairs_iff`: characterization of real TEA pair
  preservers from $\ell_\infty^2$ into strictly convex spaces.

## Source correspondence

- `\label{cor-n2}`: `piLpTop_finTwo_real_to_piLpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_real_to_piLpOne_preservesParallelPairs_iff`,
  `piLpTop_finTwo_real_to_lpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_real_to_lpOne_preservesParallelPairs_iff`.
- `\label{th-nteag}`: `piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`,
  `lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`,
  `c0_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`,
  `piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot`.
- `\label{cor-ntea}`: `piLpTop_to_strictConvex_preservesTEAPairs_iff`,
  `piLpTop_to_piLpOne_preservesTEAPairs_iff`, `piLpTop_to_lpOne_preservesTEAPairs_iff`,
  `lpTop_to_strictConvex_preservesTEAPairs_iff`, `lpTop_to_piLpOne_preservesTEAPairs_iff`,
  `lpTop_to_lpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_complex_to_strictConvex_preservesTEAPairs_iff`,
  `piLpTop_finTwo_complex_to_piLpOne_preservesTEAPairs_iff`,
  `piLpTop_finTwo_complex_to_lpOne_preservesTEAPairs_iff`.
- `\label{th-n2p}`: `piLpTop_finTwo_real_to_strictConvex_preservesTEAPairs_iff`.

## Formalization Notes

None in the results formalized in this file.
-/

public section

open Filter NormedSpace Set
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2606_03281

/-! ### Corollary `cor-n2`: real $\ell_\infty^2 \to \ell_1^m / \ell_1$ preservers -/

section RealFinTwoL1

private noncomputable def l1TwoEquivLInftyTwo :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) where
  toFun x := WithLp.toLp ∞ ![x 0 + x 1, x 0 - x 1]
  invFun y := WithLp.toLp 1 ![(y 0 + y 1) / 2, (y 0 - y 1) / 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    let y : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![x 0 + x 1, x 0 - x 1]
    change ‖y‖ = ‖x‖
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    have hci : (⨆ i : Fin 2, ‖y i‖) = max |x 0 + x 1| |x 0 - x 1| := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
      · fin_cases i <;> simp [y, Real.norm_eq_abs]
      · calc |x 0 + x 1| = ‖y 0‖ := by simp [y, Real.norm_eq_abs]
          _ ≤ ⨆ i : Fin 2, ‖y i‖ :=
            le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun i : Fin 2 ↦ ‖y i‖))) 0
      · calc |x 0 - x 1| = ‖y 1‖ := by simp [y, Real.norm_eq_abs]
          _ ≤ ⨆ i : Fin 2, ‖y i‖ :=
            le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun i : Fin 2 ↦ ‖y i‖))) 1
    rw [hci]
    simp only [Real.norm_eq_abs]
    refine le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _)) ?_
    rcases le_or_gt 0 (x 0) with h0 | h0 <;> rcases le_or_gt 0 (x 1) with h1 | h1
    · rw [abs_of_nonneg h0, abs_of_nonneg h1]
      exact (le_abs_self _).trans (le_max_left _ _)
    · rw [abs_of_nonneg h0, abs_of_neg h1]
      exact (le_abs_self _).trans (le_max_right _ _)
    · rw [abs_of_neg h0, abs_of_nonneg h1]
      exact (by linarith [neg_le_abs (x 0 - x 1)] : -x 0 + x 1 ≤ |x 0 - x 1|).trans
        (le_max_right _ _)
    · rw [abs_of_neg h0, abs_of_neg h1]
      exact (by linarith [neg_le_abs (x 0 + x 1)] : -x 0 + -x 1 ≤ |x 0 + x 1|).trans
        (le_max_left _ _)

private lemma l1TwoEquivLInftyTwo_single_zero :
    l1TwoEquivLInftyTwo (PiLp.single 1 0 1) =
      PiLp.single ∞ 0 1 + PiLp.single ∞ 1 1 := by
  ext i; fin_cases i <;> simp [l1TwoEquivLInftyTwo]

private lemma l1TwoEquivLInftyTwo_single_one :
    l1TwoEquivLInftyTwo (PiLp.single 1 1 1) =
      PiLp.single ∞ 0 1 - PiLp.single ∞ 1 1 := by
  ext i; fin_cases i <;> simp [l1TwoEquivLInftyTwo]

private lemma l1_row_subsingleton_iff_eq_or_neg (a b : ℝ) :
    ({j : Fin 2 | (if j = 0 then a + b else a - b) ≠ 0} : Set (Fin 2)).Subsingleton ↔
      b = a ∨ b = -a := by
  constructor
  · intro hsub
    by_contra h
    push Not at h
    have h01 : (0 : Fin 2) = 1 :=
      hsub (by change a + b ≠ 0; intro h0; exact h.2 (by linarith))
        (by change a - b ≠ 0; intro h0; exact h.1 (by linarith))
    exact Fin.zero_ne_one h01
  · rintro (rfl | rfl)
    · intro j₁ hj₁ j₂ hj₂
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    · intro j₁ hj₁ j₂ hj₂
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all

private lemma comp_l1TwoEquiv_preservesTEAPairs_iff {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Y) :
    PreservesTEAPairs T ↔
      PreservesTEAPairs
        (T.comp l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [preservesTEAPairs_def, preservesTEAPairs_def]
  exact ⟨fun h x y hxy ↦ h _ _ (l1TwoEquivLInftyTwo.isTEAPair_iff.mpr hxy),
    fun h x y hxy ↦ by simpa using h _ _ (l1TwoEquivLInftyTwo.symm.isTEAPair_iff.mpr hxy)⟩

private lemma comp_l1TwoEquiv_preservesParallelPairs_iff {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Y) :
    PreservesParallelPairs ℝ T ↔
      PreservesParallelPairs ℝ
        (T.comp l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [preservesParallelPairs_def, preservesParallelPairs_def]
  exact ⟨fun h x y hxy ↦ h _ _ (l1TwoEquivLInftyTwo.isParallelPair_iff.mpr hxy),
    fun h x y hxy ↦ by simpa using h _ _ (l1TwoEquivLInftyTwo.symm.isParallelPair_iff.mpr hxy)⟩

private lemma comp_l1TwoEquiv_rank {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Y) :
    (T.comp l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap.rank =
      T.toLinearMap.rank := by
  have hrange : LinearMap.range
      (T.comp l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap =
      LinearMap.range T.toLinearMap :=
    LinearMap.range_comp_of_range_eq_top T.toLinearMap
      (LinearEquiv.range l1TwoEquivLInftyTwo.toLinearEquiv)
  rw [LinearMap.rank, LinearMap.rank, hrange]

private lemma l1TwoEquiv_row_subsingleton_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] E) (coord : E →ₗ[ℝ] ℝ) :
    ({j : Fin 2 |
        coord ((T.comp l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap)
          (PiLp.single 1 j 1)) ≠ 0} : Set (Fin 2)).Subsingleton ↔
      coord (T (PiLp.single ∞ 1 1)) = coord (T (PiLp.single ∞ 0 1)) ∨
        coord (T (PiLp.single ∞ 1 1)) = -coord (T (PiLp.single ∞ 0 1)) := by
  have hrow : ({j : Fin 2 |
      coord ((T.comp l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap)
        (PiLp.single 1 j 1)) ≠ 0} : Set (Fin 2)) =
      {j : Fin 2 | (if j = 0 then
        coord (T (PiLp.single ∞ 0 1)) + coord (T (PiLp.single ∞ 1 1))
        else coord (T (PiLp.single ∞ 0 1)) - coord (T (PiLp.single ∞ 1 1))) ≠ 0} := by
    ext j; fin_cases j
    · simp [l1TwoEquivLInftyTwo_single_zero, map_add]
    · simp [l1TwoEquivLInftyTwo_single_one, map_sub]
  rw [hrow, l1_row_subsingleton_iff_eq_or_neg]

/-- Over `ℝ`, a bounded linear map `T : ℓ_∞^2 → ℓ₁^m` preserves TEA pairs if and only if
`T e_1 i ∈ {T e_0 i, -T e_0 i}` for every coordinate `i` (`\label{cor-n2}(1)`). -/
theorem piLpTop_finTwo_real_to_piLpOne_preservesTEAPairs_iff {m : ℕ}
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)) :
    PreservesTEAPairs T ↔
      ∀ i : Fin m,
        T (PiLp.single ∞ 1 1) i = T (PiLp.single ∞ 0 1) i ∨
          T (PiLp.single ∞ 1 1) i = -T (PiLp.single ∞ 0 1) i := by
  let S := l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap
  rw [comp_l1TwoEquiv_preservesTEAPairs_iff T, l1Fin_preservesTEAPairs_iff (T.comp S)]
  refine forall_congr' fun i ↦ l1TwoEquiv_row_subsingleton_iff T
    { toFun := fun y ↦ y i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Over `ℝ`, a bounded linear map `T : ℓ_∞^2 → ℓ₁^m` preserves parallel pairs if and only if
`T e_1 i ∈ {T e_0 i, -T e_0 i}` for every coordinate `i` or `rank(T) = 1`
(`\label{cor-n2}(2)`). -/
theorem piLpTop_finTwo_real_to_piLpOne_preservesParallelPairs_iff {m : ℕ}
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)) :
    PreservesParallelPairs ℝ T ↔
      (∀ i : Fin m,
        T (PiLp.single ∞ 1 1) i = T (PiLp.single ∞ 0 1) i ∨
          T (PiLp.single ∞ 1 1) i = -T (PiLp.single ∞ 0 1) i) ∨
        T.toLinearMap.rank = 1 := by
  let S := l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap
  rw [comp_l1TwoEquiv_preservesParallelPairs_iff T, l1Fin_preservesParallelPairs_iff (T.comp S),
    comp_l1TwoEquiv_rank T]
  refine or_congr (forall_congr' fun i ↦ l1TwoEquiv_row_subsingleton_iff T
    { toFun := fun y ↦ y i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }) Iff.rfl

/-- Over `ℝ`, a bounded linear map `T : ℓ_∞^2 → ℓ₁` preserves TEA pairs if and only if
`T e_1 i ∈ {T e_0 i, -T e_0 i}` for every coordinate `i` (`\label{cor-n2}(1)`). -/
theorem piLpTop_finTwo_real_to_lpOne_preservesTEAPairs_iff
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    PreservesTEAPairs T ↔
      ∀ i : ℕ,
        T (PiLp.single ∞ 1 1) i = T (PiLp.single ∞ 0 1) i ∨
          T (PiLp.single ∞ 1 1) i = -T (PiLp.single ∞ 0 1) i := by
  let S := l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap
  rw [comp_l1TwoEquiv_preservesTEAPairs_iff T, l1Fin_to_l1_preservesTEAPairs_iff (T.comp S)]
  refine forall_congr' fun i ↦ l1TwoEquiv_row_subsingleton_iff T
    { toFun := fun y ↦ y i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Over `ℝ`, a bounded linear map `T : ℓ_∞^2 → ℓ₁` preserves parallel pairs if and only if
`T e_1 i ∈ {T e_0 i, -T e_0 i}` for every coordinate `i` or `rank(T) = 1`
(`\label{cor-n2}(2)`). -/
theorem piLpTop_finTwo_real_to_lpOne_preservesParallelPairs_iff
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    PreservesParallelPairs ℝ T ↔
      (∀ i : ℕ,
        T (PiLp.single ∞ 1 1) i = T (PiLp.single ∞ 0 1) i ∨
          T (PiLp.single ∞ 1 1) i = -T (PiLp.single ∞ 0 1) i) ∨
        T.toLinearMap.rank = 1 := by
  let S := l1TwoEquivLInftyTwo.toContinuousLinearEquiv.toContinuousLinearMap
  rw [comp_l1TwoEquiv_preservesParallelPairs_iff T,
    l1Fin_to_l1_preservesParallelPairs_iff (T.comp S), ← comp_l1TwoEquiv_preservesTEAPairs_iff T,
    piLpTop_finTwo_real_to_lpOne_preservesTEAPairs_iff T, comp_l1TwoEquiv_rank T]

end RealFinTwoL1

/-! ### Theorem `th-nteag`: non-injective TEA pair preservers vanish -/

section ThNteag

private lemma preservesTEAPairs_eq_zero_of_ker_ne_bot_aux {𝕜 ι X Y : Type*} [RCLike 𝕜]
    [Nonempty ι] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (coord : X →ₗ[𝕜] (ι → 𝕜)) (e : ι → X)
    (h_norm : ∀ z : X, ‖z‖ = ⨆ i : ι, ‖coord z i‖)
    (h_bdd : ∀ z : X, BddAbove (Set.range fun i : ι ↦ ‖coord z i‖))
    (h_e_self : ∀ i : ι, coord (e i) i = 1) (h_e_ne : ∀ i j : ι, j ≠ i → coord (e i) j = 0)
    (i₀ i₁ i₂ : ι) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {T : X →L[𝕜] Y} (h_rank : PreservesParallelPairs 𝕜 T → T.toLinearMap.rank ≤ 1)
    (hT : PreservesTEAPairs T) : T = 0 := by
  obtain ⟨f, z, hT_eq⟩ := rank_le_one_iff_exists_strongDual_smul.mp
    (h_rank (hT.preservesParallelPairs T.toLinearMap))
  let x : X := if f (e i₀) = 0 then e i₀ else f (e i₁) • e i₀ - f (e i₀) • e i₁
  have hx0 : x ≠ 0 := by
    by_cases h0 : f (e i₀) = 0
    · intro h; have := congrArg (fun u ↦ coord u i₀) h; simp [x, h0, h_e_self] at this
    · intro h; have := congrArg (fun u ↦ coord u i₁) h
      simp [x, h0, h_e_self, h_e_ne i₀ i₁ h01.symm] at this
  have hTx : T x = 0 := by
    have hfx : f x = 0 := by
      by_cases h0 : f (e i₀) = 0
      · simp [x, h0]
      · simp [x, h0, mul_comm]
    rw [hT_eq, hfx, zero_smul]
  have hx_out : ∀ j : ι, j ≠ i₀ → j ≠ i₁ → coord x j = 0 := fun j hj0 hj1 ↦ by
    by_cases h0 : f (e i₀) = 0
    · simp [x, h0, h_e_ne i₀ j hj0]
    · simp [x, h0, h_e_ne i₀ j hj0, h_e_ne i₁ j hj1]
  have hnorm_le : ∀ {u : X} {C : ℝ}, (∀ j : ι, ‖coord u j‖ ≤ C) → ‖u‖ ≤ C := fun hC ↦ by
    rw [h_norm]; exact ciSup_le hC
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h_vanish : ∀ w : X, coord w i₀ = 0 → coord w i₁ = 0 → T w = 0 := by
    intro w hw0 hw1
    let ζ : ℝ := (‖w‖ + 1) / ‖x‖
    have hζ_pos : 0 < ζ := div_pos (by positivity) hxpos
    have hζ_mul : ‖w‖ < ζ * ‖x‖ := by
      dsimp [ζ]; rw [div_mul_cancel₀ _ hxpos.ne']; linarith
    have hcoord_x : ∀ j : ι, ‖coord x j‖ ≤ ‖x‖ := fun j ↦ by
      rw [h_norm]; exact le_ciSup (h_bdd x) j
    have hcoord_w : ∀ j : ι, ‖coord w j‖ ≤ ‖w‖ := fun j ↦ by
      rw [h_norm]; exact le_ciSup (h_bdd w) j
    have hu_le : ‖(ζ : 𝕜) • x + w‖ ≤ ζ * ‖x‖ := hnorm_le fun j ↦ by
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : j = i₀
      · rw [hj0, hw0, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hζ_pos]
        exact mul_le_mul_of_nonneg_left (hcoord_x i₀) hζ_pos.le
      · by_cases hj1 : j = i₁
        · rw [hj1, hw1, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hζ_pos]
          exact mul_le_mul_of_nonneg_left (hcoord_x i₁) hζ_pos.le
        · rw [hx_out j hj0 hj1, mul_zero, zero_add]
          exact (hcoord_w j).trans hζ_mul.le
    have hv_le : ‖(ζ : 𝕜) • x - w‖ ≤ ζ * ‖x‖ := hnorm_le fun j ↦ by
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : j = i₀
      · rw [hj0, hw0, sub_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hζ_pos]
        exact mul_le_mul_of_nonneg_left (hcoord_x i₀) hζ_pos.le
      · by_cases hj1 : j = i₁
        · rw [hj1, hw1, sub_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hζ_pos]
          exact mul_le_mul_of_nonneg_left (hcoord_x i₁) hζ_pos.le
        · rw [hx_out j hj0 hj1, mul_zero, zero_sub, norm_neg]
          exact (hcoord_w j).trans hζ_mul.le
    have hsum_norm : ‖((ζ : 𝕜) • x + w) + ((ζ : 𝕜) • x - w)‖ = 2 * (ζ * ‖x‖) := by
      have heq : ((ζ : 𝕜) • x + w) + ((ζ : 𝕜) • x - w) = ((2 * ζ : ℝ) : 𝕜) • x := by
        calc
          ((ζ : 𝕜) • x + w) + ((ζ : 𝕜) • x - w) =
              ((ζ : 𝕜) • x + (ζ : 𝕜) • x) + (w - w) := by abel
          _ = ((2 * ζ : ℝ) : 𝕜) • x := by
              rw [sub_self, add_zero, ← add_smul,
                show (ζ : 𝕜) + (ζ : 𝕜) = ((2 * ζ : ℝ) : 𝕜) by push_cast; ring]
      rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), mul_assoc]
    have htea : IsTEAPair ((ζ : 𝕜) • x + w) ((ζ : 𝕜) • x - w) :=
      isTEAPair_def.mpr (le_antisymm (norm_add_le _ _) (by linarith [hsum_norm, hu_le, hv_le]))
    have hTtea := preservesTEAPairs_def.mp hT _ _ htea
    rw [map_add, map_sub, map_smul, hTx, smul_zero, zero_add, zero_sub] at hTtea
    exact norm_eq_zero.mp (norm_eq_zero_of_isTEAPair_neg hTtea)
  have hTe2 : T (e i₂) = 0 := h_vanish (e i₂) (h_e_ne i₂ i₀ h02) (h_e_ne i₂ i₁ h12)
  have he2_norm : ‖e i₂‖ = 1 := by
    refine le_antisymm (hnorm_le fun j ↦ ?_) ?_
    · by_cases hj : j = i₂
      · rw [hj, h_e_self i₂, norm_one]
      · rw [h_e_ne i₂ j hj, norm_zero]; exact zero_le_one
    · rw [h_norm]; simpa [h_e_self i₂] using le_ciSup (h_bdd (e i₂)) i₂
  have hTe_kill : ∀ i : ι, i ≠ i₂ → T (e i) = 0 := fun i hi ↦ by
    have hu : ‖(2 : 𝕜) • e i₂ + e i‖ ≤ 2 := hnorm_le fun j ↦ by
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hji2 : j = i₂
      · rw [hji2, h_e_self i₂, h_e_ne i i₂ hi.symm, mul_one, add_zero]; norm_num
      · by_cases hji : j = i
        · rw [hji, h_e_ne i₂ i hi, h_e_self i, mul_zero, zero_add, norm_one]; norm_num
        · rw [h_e_ne i₂ j hji2, h_e_ne i j hji, mul_zero, add_zero, norm_zero]; norm_num
    have hv : ‖(2 : 𝕜) • e i₂ - e i‖ ≤ 2 := hnorm_le fun j ↦ by
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hji2 : j = i₂
      · rw [hji2, h_e_self i₂, h_e_ne i i₂ hi.symm, mul_one, sub_zero]; norm_num
      · by_cases hji : j = i
        · rw [hji, h_e_ne i₂ i hi, h_e_self i, mul_zero, zero_sub, norm_neg, norm_one]; norm_num
        · rw [h_e_ne i₂ j hji2, h_e_ne i j hji, mul_zero, sub_zero, norm_zero]; norm_num
    have hsum : ‖((2 : 𝕜) • e i₂ + e i) + ((2 : 𝕜) • e i₂ - e i)‖ = 4 := by
      have heq : ((2 : 𝕜) • e i₂ + e i) + ((2 : 𝕜) • e i₂ - e i) = (4 : 𝕜) • e i₂ := by
        calc
          ((2 : 𝕜) • e i₂ + e i) + ((2 : 𝕜) • e i₂ - e i) =
              ((2 : 𝕜) • e i₂ + (2 : 𝕜) • e i₂) + (e i - e i) := by abel
          _ = (4 : 𝕜) • e i₂ := by rw [sub_self, add_zero, ← add_smul]; norm_num
      rw [heq, norm_smul, show ‖(4 : 𝕜)‖ = 4 by norm_num, he2_norm, mul_one]
    have htea : IsTEAPair ((2 : 𝕜) • e i₂ + e i) ((2 : 𝕜) • e i₂ - e i) :=
      isTEAPair_def.mpr (le_antisymm (norm_add_le _ _) (by linarith))
    have hTtea := preservesTEAPairs_def.mp hT _ _ htea
    rw [map_add, map_sub, map_smul, hTe2, smul_zero, zero_add, zero_sub] at hTtea
    exact norm_eq_zero.mp (norm_eq_zero_of_isTEAPair_neg hTtea)
  ext y
  let w : X := y - coord y i₀ • e i₀ - coord y i₁ • e i₁
  have hw0 : coord w i₀ = 0 := by simp [w, h_e_self i₀, h_e_ne i₁ i₀ h01]
  have hw1 : coord w i₁ = 0 := by simp [w, h_e_self i₁, h_e_ne i₀ i₁ h01.symm]
  have hTw : T w = 0 := h_vanish w hw0 hw1
  have hy_eq : T y = T w + coord y i₀ • T (e i₀) + coord y i₁ • T (e i₁) := by
    dsimp [w]; simp only [map_sub, map_smul]; abel
  rw [hy_eq, hTw, hTe_kill i₀ h02, hTe_kill i₁ h12, smul_zero, smul_zero, add_zero, add_zero]
  rfl

private def piLpCoordTEA (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] (Fin n → 𝕜) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lpTopCoordTEA (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def c0CoordTEA (𝕜 : Type*) [RCLike 𝕜] :
    C₀(ℕ, 𝕜) →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A non-injective map `T : ℓ_∞^n → Y` (`3 ≤ n`) preserves TEA pairs if and only if `T = 0`. -/
theorem piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ} (hn : 3 ≤ n)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y} (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact preservesTEAPairs_eq_zero_of_ker_ne_bot_aux (piLpCoordTEA 𝕜 n)
    (fun j ↦ PiLp.single ∞ j 1) (fun z ↦ PiLp.norm_eq_ciSup z)
    (fun z ↦ Set.Finite.bddAbove (Set.finite_range (fun i : Fin n ↦ ‖z i‖)))
    (fun j ↦ PiLp.single_eq_same (β := fun _ : Fin n ↦ 𝕜) ∞ j 1)
    (fun i j h ↦ PiLp.single_eq_of_ne (β := fun _ : Fin n ↦ 𝕜) ∞ h 1)
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
    (fun hpar ↦ (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
      (by omega : 2 ≤ n) hker).mp hpar) hT

/-- A non-injective map `T : ℓ_∞ → Y` preserves TEA pairs if and only if `T = 0`. -/
theorem lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  exact preservesTEAPairs_eq_zero_of_ker_ne_bot_aux (lpTopCoordTEA 𝕜)
    (fun j ↦ lp.single ∞ j 1) (fun z ↦ lp.norm_eq_ciSup z) (fun z ↦ (lp.memℓp z).bddAbove)
    (fun k ↦ by
      change (lp.single ∞ k (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞) k = 1
      exact lp.single_apply_self (E := fun _ : ℕ ↦ 𝕜) ∞ k (1 : 𝕜))
    (fun k j h ↦ by
      change (lp.single ∞ k (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞) j = 0
      exact lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) ∞ k (1 : 𝕜) h)
    0 1 2 (by omega) (by omega) (by omega)
    (fun hpar ↦ (lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hpar) hT

/-- A non-injective map `T : c_0 → Y` preserves TEA pairs if and only if `T = 0`. -/
theorem c0_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : C₀(ℕ, 𝕜) →L[𝕜] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  exact preservesTEAPairs_eq_zero_of_ker_ne_bot_aux (c0CoordTEA 𝕜)
    (fun j ↦ ZeroAtInftyContinuousMap.single j 1)
    (fun z ↦ ZeroAtInftyContinuousMap.norm_eq_iSup_norm z)
    (fun z ↦ ⟨‖z‖, by rintro _ ⟨k, rfl⟩; exact z.norm_coe_le_norm k⟩)
    (fun k ↦ ZeroAtInftyContinuousMap.single_eq_same k (1 : 𝕜))
    (fun _ _ h ↦ ZeroAtInftyContinuousMap.single_eq_of_ne h (1 : 𝕜)) 0 1 2
    (by omega) (by omega) (by omega)
    (fun hpar ↦ (c0_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hpar) hT

/-- Over `ℂ`, a non-injective map `T : ℓ_∞^2 → Y` preserves TEA pairs if and only if `T = 0`. -/
theorem piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hker_ex : ∃ x : PiLp ∞ (fun _ : Fin 2 ↦ ℂ), x ≠ 0 ∧ T x = 0 := by
    by_contra h; push Not at h; apply hker; rw [Submodule.eq_bot_iff]
    intro x hx; by_contra hx0; exact h x hx0 hx
  obtain ⟨x, hx0, hTx⟩ := hker_ex
  let e₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := PiLp.single ∞ 0 1
  let e₁ : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := PiLp.single ∞ 1 1
  have h_kill_other : ∀ {a b : Fin 2}, a ≠ b → T (PiLp.single ∞ a 1) = 0 →
      T (PiLp.single ∞ b 1) = 0 := fun {a b} hab ha0 ↦ by
    let u : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := (2 : ℂ) • PiLp.single ∞ a 1 + PiLp.single ∞ b 1
    let v : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := (2 : ℂ) • PiLp.single ∞ a 1 - PiLp.single ∞ b 1
    have hnorm_u : ‖u‖ = 2 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all [u]
      · exact (by fin_cases a <;> fin_cases b <;> simp_all [u] :
          ‖u a‖ = 2).symm.trans_le
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun i : Fin 2 ↦ ‖u i‖))) a)
    have hnorm_v : ‖v‖ = 2 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
      · fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all [v]
      · exact (by fin_cases a <;> fin_cases b <;> simp_all [v] :
          ‖v a‖ = 2).symm.trans_le
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun i : Fin 2 ↦ ‖v i‖))) a)
    have hua : ‖u a‖ = ‖u‖ := by
      rw [hnorm_u]; fin_cases a <;> fin_cases b <;> simp_all [u]
    have hva : ‖v a‖ = ‖v‖ := by
      rw [hnorm_v]; fin_cases a <;> fin_cases b <;> simp_all [v]
    have htea_uv : IsTEAPair u v := PiLp.isTEAPair_top_iff.mpr ⟨a, hua, hva, by
      rw [isTEAPair_def]
      fin_cases a <;> fin_cases b <;> simp_all [u, v] <;> norm_num⟩
    have hTuv := preservesTEAPairs_def.mp hT u v htea_uv
    rw [show T u = T (PiLp.single ∞ b 1) by simp [u, ha0],
      show T v = -T (PiLp.single ∞ b 1) by simp [v, ha0]] at hTuv
    exact norm_eq_zero.mp (norm_eq_zero_of_isTEAPair_neg hTuv)
  have h_from_singles : T e₀ = 0 → T e₁ = 0 → T = 0 := fun h0 h1 ↦ by
    ext z
    rw [piLp_clm_apply_eq_sum ∞ T z, Fin.sum_univ_two,
      show PiLp.single ∞ 0 (1 : ℂ) = e₀ from rfl,
      show PiLp.single ∞ 1 (1 : ℂ) = e₁ from rfl, h0, h1, smul_zero, smul_zero, add_zero]
    rfl
  by_cases hx_0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx0 (PiLp.ext fun i ↦ by fin_cases i <;> simp [hx_0, h1])
    have hx_eq : x = x 1 • e₁ := by ext i; fin_cases i <;> simp [e₁, hx_0]
    have hTe1 : T e₁ = 0 := (smul_eq_zero.mp (by rw [← map_smul, ← hx_eq, hTx])).resolve_left hx1
    exact h_from_singles (h_kill_other (by simp) hTe1) hTe1
  by_cases hx_1 : x 1 = 0
  · have hx_eq : x = x 0 • e₀ := by ext i; fin_cases i <;> simp [e₀, hx_1]
    have hTe0 : T e₀ = 0 := (smul_eq_zero.mp (by rw [← map_smul, ← hx_eq, hTx])).resolve_left hx_0
    exact h_from_singles hTe0 (h_kill_other (by simp) hTe0)
  have h_contra : ∀ (a b : Fin 2) (hab : a ≠ b), ‖x b‖ ≤ ‖x a‖ → T (PiLp.single ∞ a 1) = 0 := by
    intro a b hab hle
    have hxb_pos : 0 < ‖x b‖ := norm_pos_iff.mpr (by fin_cases b <;> assumption)
    have hxa_pos : 0 < ‖x a‖ := hxb_pos.trans_le hle
    let ua : ℂ := x a / (‖x a‖ : ℂ)
    let ub : ℂ := x b / (‖x b‖ : ℂ)
    let θ : ℂ := ub * star ua
    have hθ_norm : ‖θ‖ = 1 := by
      have hua_n : ‖ua‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hxa_pos.le, div_self hxa_pos.ne']
      have hub_n : ‖ub‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hxb_pos.le, div_self hxb_pos.ne']
      rw [norm_mul, norm_star, hub_n, hua_n, mul_one]
    let y : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := PiLp.single ∞ a 1 + θ • PiLp.single ∞ b 1
    let ξ : ℂ := ((2 / ‖x b‖ : ℝ) : ℂ) * star ua
    have hstar_ua_xa : star ua * x a = (‖x a‖ : ℂ) := by
      dsimp [ua]; rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [hxa_pos.ne']
    have hstar_ua_xb : star ua * x b = (‖x b‖ : ℂ) * θ := by
      dsimp [θ, ub]
      rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hxb_pos.ne'), mul_comm]
    let r₁ : ℝ := 2 * ‖x a‖ / ‖x b‖
    have hr₁_ge : 2 ≤ r₁ := by
      dsimp [r₁]; rw [le_div_iff₀ hxb_pos]; linarith
    have h_sum_a : (ξ • x + y) a = ((r₁ + 1 : ℝ) : ℂ) := by
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [PiLp.single_eq_same, PiLp.single_eq_of_ne ∞ hab, mul_zero, add_zero]
      dsimp [ξ]; rw [mul_assoc, ← Complex.star_def, hstar_ua_xa]
      dsimp [r₁]; push_cast; field_simp [hxb_pos.ne']
    have h_sub_a : (ξ • x - y) a = ((r₁ - 1 : ℝ) : ℂ) := by
      simp only [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [PiLp.single_eq_same, PiLp.single_eq_of_ne ∞ hab, mul_zero, add_zero]
      dsimp [ξ]; rw [mul_assoc, ← Complex.star_def, hstar_ua_xa]
      dsimp [r₁]; push_cast; field_simp [hxb_pos.ne']
    have h_sum_b : (ξ • x + y) b = (3 : ℂ) * θ := by
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [PiLp.single_eq_of_ne ∞ hab.symm, PiLp.single_eq_same, zero_add, mul_one]
      dsimp [ξ]; rw [mul_assoc, ← Complex.star_def, hstar_ua_xb]
      push_cast; field_simp [hxb_pos.ne']; ring
    have h_sub_b : (ξ • x - y) b = θ := by
      simp only [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [PiLp.single_eq_of_ne ∞ hab.symm, PiLp.single_eq_same, zero_add, mul_one]
      dsimp [ξ]; rw [mul_assoc, ← Complex.star_def, hstar_ua_xb]
      push_cast; field_simp [hxb_pos.ne']; ring
    have h_att : ∀ (v : PiLp ∞ (fun _ : Fin 2 ↦ ℂ)), ‖v b‖ ≤ ‖v a‖ → ‖v a‖ = ‖v‖ := fun v hv ↦ by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun i : Fin 2 ↦ ‖v i‖))) a)
        (ciSup_le fun i ↦ ?_)
      fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
    have hsum_att : ‖(ξ • x + y) a‖ = ‖ξ • x + y‖ := h_att _ (by
      rw [h_sum_a, h_sum_b, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_mul, hθ_norm, mul_one, show ‖(3 : ℂ)‖ = 3 by norm_num]; linarith)
    have hsub_att : ‖(ξ • x - y) a‖ = ‖ξ • x - y‖ := h_att _ (by
      rw [h_sub_a, h_sub_b, Complex.norm_real, Real.norm_of_nonneg (by linarith), hθ_norm]
      linarith)
    have htea_xy : IsTEAPair (ξ • x + y) (ξ • x - y) := PiLp.isTEAPair_top_iff.mpr ⟨a, hsum_att,
      hsub_att, by
        rw [h_sum_a, h_sub_a, isTEAPair_def, ← Complex.ofReal_add, Complex.norm_real,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ (r₁ + 1) + (r₁ - 1)),
          Real.norm_of_nonneg (by linarith : 0 ≤ r₁ + 1),
          Real.norm_of_nonneg (by linarith : 0 ≤ r₁ - 1)]⟩
    have hTy0 : T y = 0 := by
      have hTxy := preservesTEAPairs_def.mp hT _ _ htea_xy
      rw [map_add, map_sub, map_smul, hTx, smul_zero, zero_add, zero_sub] at hTxy
      exact norm_eq_zero.mp (norm_eq_zero_of_isTEAPair_neg hTxy)
    have hrel : θ • T (PiLp.single ∞ b 1) = -T (PiLp.single ∞ a 1) := by
      have hyT : T (PiLp.single ∞ a 1) + θ • T (PiLp.single ∞ b 1) = 0 := by
        simpa [y, map_add, map_smul] using hTy0
      exact eq_neg_of_add_eq_zero_right hyT
    let p : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) :=
      PiLp.single ∞ a 1 + (Complex.I * θ) • PiLp.single ∞ b 1
    let q : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) := PiLp.single ∞ a 1
    have hp_att : ‖p a‖ = ‖p‖ := h_att p (by
      have hpa : p a = 1 := by simp [p, hab]
      have hpb : p b = Complex.I * θ := by simp [p, hab.symm]
      rw [hpa, hpb, norm_mul, Complex.norm_I, hθ_norm, one_mul, norm_one])
    have hq_att : ‖q a‖ = ‖q‖ := h_att q (by
      have hqa : q a = 1 := by simp [q]
      have hqb : q b = 0 := by simp [q, hab.symm]
      rw [hqa, hqb, norm_zero, norm_one]; exact zero_le_one)
    have hpq : IsTEAPair p q := PiLp.isTEAPair_top_iff.mpr ⟨a, hp_att, hq_att, by
      have hpa : p a = 1 := by simp [p, hab]
      have hqa : q a = 1 := by simp [q]
      rw [hpa, hqa, isTEAPair_def]; norm_num⟩
    have hTpq := preservesTEAPairs_def.mp hT p q hpq
    have hTp : T p = (1 - Complex.I) • T (PiLp.single ∞ a 1) := by
      dsimp [p]
      rw [map_add, map_smul, mul_smul, hrel, smul_neg, ← sub_eq_add_neg, sub_smul, one_smul]
    have hTq : T q = T (PiLp.single ∞ a 1) := rfl
    have hsum_Tp : T p + T q = (2 - Complex.I) • T (PiLp.single ∞ a 1) := by
      rw [hTp, hTq, show (2 - Complex.I : ℂ) = (1 - Complex.I) + 1 by ring, add_smul, one_smul]
    rw [isTEAPair_def, hsum_Tp, hTp, hTq, norm_smul, norm_smul] at hTpq
    have hneq : ‖(2 - Complex.I : ℂ)‖ ≠ ‖(1 - Complex.I : ℂ)‖ + 1 := by
      intro h
      have hsq1 : ‖(2 - Complex.I : ℂ)‖ ^ 2 = 5 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      have hsq2 : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
      have h5 : (‖(1 - Complex.I : ℂ)‖ + 1) ^ 2 = 5 := by rw [← h, hsq1]
      have h2_eq : ‖(1 - Complex.I : ℂ)‖ = 1 := by linarith
      rw [h2_eq, one_pow] at hsq2; norm_num at hsq2
    have hzero : (‖(2 - Complex.I : ℂ)‖ - (‖(1 - Complex.I : ℂ)‖ + 1)) *
        ‖T (PiLp.single ∞ a 1)‖ = 0 := by linarith
    exact norm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hneq))
  rcases le_total ‖x 1‖ ‖x 0‖ with h01 | h10
  · have h0 := h_contra 0 1 (by simp) h01
    exact h_from_singles h0 (h_kill_other (by simp) h0)
  · have h1 := h_contra 1 0 (by simp) h10
    exact h_from_singles (h_kill_other (by simp) h1) h1

end ThNteag

/-! ### Corollary `cor-ntea` and Theorem `th-n2p`: target-space TEA characterizations -/

section CorNteaThN2p

private lemma piLpTop_ones_for_tea {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    let x₀ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := WithLp.toLp ∞ (fun _ ↦ 1)
    x₀ ≠ 0 ∧ ∀ z : PiLp ∞ (fun _ : Fin n ↦ 𝕜), IsParallelPair 𝕜 x₀ z := by
  let x₀ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := WithLp.toLp ∞ (fun _ ↦ 1)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx0 : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ↦ u ⟨0, by omega⟩) h
    simp [x₀] at this
  have hxnorm : ∀ i : Fin n, ‖x₀ i‖ = ‖x₀‖ := fun i ↦ by
    have h1 : ‖x₀‖ = 1 := by rw [PiLp.norm_eq_ciSup]; simp [x₀]
    simp [x₀, h1]
  refine ⟨hx0, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j : Fin n ↦ ‖z j‖
  have hzi : ‖z i‖ = ‖z‖ :=
    le_antisymm (PiLp.norm_apply_le z i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi)
  exact PiLp.isParallelPair_top_rclike_iff.mpr ⟨i, hxnorm i, hzi⟩

private lemma ker_ne_bot_of_strictConvex_of_ones {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [StrictConvexSpace ℝ Y]
    (hdim : 1 < Module.rank 𝕜 X) {x₀ : X} (hx0 : x₀ ≠ 0)
    (hxpar : ∀ z : X, IsParallelPair 𝕜 x₀ z) {T : X →L[𝕜] Y}
    (hT : PreservesParallelPairs 𝕜 T) : LinearMap.ker T.toLinearMap ≠ ⊥ := by
  by_cases hTx0 : T x₀ = 0
  · intro hbot; rw [Submodule.eq_bot_iff] at hbot; exact hx0 (hbot x₀ hTx0)
  · have hle : LinearMap.range T.toLinearMap ≤ Submodule.span 𝕜 ({T x₀} : Set Y) := by
      rintro _ ⟨z, rfl⟩
      have hdep : ¬ LinearIndependent 𝕜 ![T x₀, T z] :=
        isParallelPair_iff_not_linearIndependent.mp
          ((preservesParallelPairs_def 𝕜).mp hT x₀ z (hxpar z))
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨g, hg0, i, hi⟩ := hdep
      have hsum : g 0 • T x₀ + g 1 • T z = 0 := by simpa [Fin.sum_univ_two] using hg0
      have hg1 : g 1 ≠ 0 := fun h1 ↦ by
        rw [h1, zero_smul, add_zero] at hsum
        have hg0z : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hTx0
        fin_cases i <;> exact hi ‹_›
      have hTz : T z = (-(g 0 / g 1)) • T x₀ := by
        have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
        rwa [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul,
          inv_mul_eq_div, ← neg_smul] at h2
      change T z ∈ Submodule.span 𝕜 ({T x₀} : Set Y)
      rw [hTz]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hrank : T.toLinearMap.rank ≤ 1 :=
      (Submodule.rank_mono hle).trans (by simpa using rank_span_le (R := 𝕜) ({T x₀} : Set Y))
    exact ker_ne_bot_of_rank_le_one hdim hrank

/-- A bounded linear map `T : ℓ_∞^n → Y` (`3 ≤ n`) into a strictly convex space `Y` preserves TEA
pairs if and only if `T = 0`. -/
theorem piLpTop_to_strictConvex_preservesTEAPairs_iff {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 3 ≤ n) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [StrictConvexSpace ℝ Y] (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  obtain ⟨hx0, hxpar⟩ := piLpTop_ones_for_tea (𝕜 := 𝕜) (by omega : 1 ≤ n)
  have hker := ker_ne_bot_of_strictConvex_of_ones
    (rank_piLp_gt_one ∞ (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin n))) hx0 hxpar
    (hT.preservesParallelPairs T.toLinearMap)
  exact (piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hn hker).mp hT

/-- A bounded linear map `T : ℓ_∞^n → ℓ₁^m` (`3 ≤ n`) preserves TEA pairs if and only if `T = 0`. -/
theorem piLpTop_to_piLpOne_preservesTEAPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (hn : 3 ≤ n)
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hrank := (piLpTop_to_piLpOne_preservesParallelPairs_iff hn T).mp
    (hT.preservesParallelPairs T.toLinearMap)
  have hker := ker_ne_bot_of_rank_le_one
    (rank_piLp_gt_one ∞ (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin n))) hrank
  exact (piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hn hker).mp hT

/-- A bounded linear map `T : ℓ_∞^n → ℓ₁` (`3 ≤ n`) preserves TEA pairs if and only if `T = 0`. -/
theorem piLpTop_to_lpOne_preservesTEAPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 3 ≤ n)
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hrank := (piLpTop_to_lpOne_preservesParallelPairs_iff hn T).mp
    (hT.preservesParallelPairs T.toLinearMap)
  have hker := ker_ne_bot_of_rank_le_one
    (rank_piLp_gt_one ∞ (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin n))) hrank
  exact (piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hn hker).mp hT

/-- A bounded linear map `T : ℓ_∞ → Y` into a strictly convex space `Y` preserves TEA pairs if
and only if `T = 0`. -/
theorem lpTop_to_strictConvex_preservesTEAPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [StrictConvexSpace ℝ Y] (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  let x₀ : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ by simp⟩⟩
  have hx0 : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ u 0) h; simp [x₀] at this
  have hker := ker_ne_bot_of_strictConvex_of_ones (rank_lp_gt_one ∞) hx0
    (lp.isParallelPair_top_of_forall_norm_eq_one fun _ ↦ norm_one)
    (hT.preservesParallelPairs T.toLinearMap)
  exact (lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hker).mp hT

/-- A bounded linear map `T : ℓ_∞ → ℓ₁^m` preserves TEA pairs if and only if `T = 0`. -/
theorem lpTop_to_piLpOne_preservesTEAPairs_iff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hrank := (lpTop_to_piLpOne_preservesParallelPairs_iff T).mp
    (hT.preservesParallelPairs T.toLinearMap)
  exact (lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot
    (ker_ne_bot_of_rank_le_one (rank_lp_gt_one ∞) hrank)).mp hT

/-- A bounded linear map `T : ℓ_∞ → ℓ₁` preserves TEA pairs if and only if `T = 0`. -/
theorem lpTop_to_lpOne_preservesTEAPairs_iff {𝕜 : Type*} [RCLike 𝕜]
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hrank := (lpTop_to_lpOne_preservesParallelPairs_iff T).mp
    (hT.preservesParallelPairs T.toLinearMap)
  exact (lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot
    (ker_ne_bot_of_rank_le_one (rank_lp_gt_one ∞) hrank)).mp hT

/-- Over `ℂ`, a bounded linear map `T : ℓ_∞^2 → Y` into a strictly convex space `Y` preserves TEA
pairs if and only if `T = 0`. -/
theorem piLpTop_finTwo_complex_to_strictConvex_preservesTEAPairs_iff {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [StrictConvexSpace ℝ Y] (T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] Y) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  obtain ⟨hx0, hxpar⟩ := piLpTop_ones_for_tea (𝕜 := ℂ) (by norm_num : 1 ≤ 2)
  have hker := ker_ne_bot_of_strictConvex_of_ones
    (rank_piLp_gt_one ∞ (by norm_num : 2 ≤ Fintype.card (Fin 2))) hx0 hxpar
    (hT.preservesParallelPairs T.toLinearMap)
  exact (piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hker).mp hT

/-- Over `ℂ`, a bounded linear map `T : ℓ_∞^2 → ℓ₁^m` preserves TEA pairs if and only if `T = 0`. -/
theorem piLpTop_finTwo_complex_to_piLpOne_preservesTEAPairs_iff {m : ℕ}
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp 1 (fun _ : Fin m ↦ ℂ)) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hrank := (piLpTop_finTwo_complex_to_piLpOne_preservesParallelPairs_iff T).mp
    (hT.preservesParallelPairs T.toLinearMap)
  have hker := ker_ne_bot_of_rank_le_one
    (rank_piLp_gt_one ∞ (by norm_num : 2 ≤ Fintype.card (Fin 2))) hrank
  exact (piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hker).mp hT

/-- Over `ℂ`, a bounded linear map `T : ℓ_∞^2 → ℓ₁` preserves TEA pairs if and only if `T = 0`. -/
theorem piLpTop_finTwo_complex_to_lpOne_preservesTEAPairs_iff
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℂ) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) :
    PreservesTEAPairs T ↔ T = 0 := by
  refine ⟨fun hT ↦ ?_, fun h0 ↦ preservesTEAPairs_def.mpr fun x y _ ↦ by simp [h0]⟩
  have hrank := (piLpTop_finTwo_complex_to_lpOne_preservesParallelPairs_iff T).mp
    (hT.preservesParallelPairs T.toLinearMap)
  have hker := ker_ne_bot_of_rank_le_one
    (rank_piLp_gt_one ∞ (by norm_num : 2 ≤ Fintype.card (Fin 2))) hrank
  exact (piLpTop_finTwo_complex_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hker).mp hT

/-- Over `ℝ`, a bounded linear map `T : ℓ_∞^2 → Y` into a strictly convex space `Y` preserves TEA
pairs if and only if `∃ z : Y`, either `∀ x, T x = (x 0 + x 1) • z` or
`∀ x, T x = (x 0 - x 1) • z`. -/
theorem piLpTop_finTwo_real_to_strictConvex_preservesTEAPairs_iff {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [StrictConvexSpace ℝ Y]
    (T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Y) :
    PreservesTEAPairs T ↔
      ∃ z : Y, (∀ x, T x = (x 0 + x 1) • z) ∨ (∀ x, T x = (x 0 - x 1) • z) := by
  have h_sum_tea : ∀ (z : Y), PreservesTEAPairs (fun x : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦
      (x 0 + x 1) • z) := by
    intro z
    rw [preservesTEAPairs_def]
    intro x y hxy
    obtain ⟨i, hxi, hyi, htea⟩ := PiLp.isTEAPair_top_iff.mp hxy
    have hprod : 0 ≤ (x 0 + x 1) * (y 0 + y 1) := by
      have hmul : x i * y i = |x i| * |y i| := by
        simpa [Real.norm_eq_abs] using isTEAPair_rclike_iff.mp htea
      have hi_nn : 0 ≤ x i * y i := by rw [hmul]; positivity
      have h0x : |x 0| ≤ |x i| := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hxi]; exact PiLp.norm_apply_le x 0
      have h1x : |x 1| ≤ |x i| := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hxi]; exact PiLp.norm_apply_le x 1
      have h0y : |y 0| ≤ |y i| := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hyi]; exact PiLp.norm_apply_le y 0
      have h1y : |y 1| ≤ |y i| := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hyi]; exact PiLp.norm_apply_le y 1
      have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi01 with rfl | rfl
      · have hx1 : |x 1| ≤ |x 0| := h1x
        have hy1 : |y 1| ≤ |y 0| := h1y
        rcases le_or_gt 0 (x 0) with hx0 | hx0 <;> rcases le_or_gt 0 (y 0) with hy0 | hy0
        · rw [abs_of_nonneg hx0] at hx1; rw [abs_of_nonneg hy0] at hy1
          exact mul_nonneg (by linarith [(abs_le.mp hx1).1]) (by linarith [(abs_le.mp hy1).1])
        · have hx0z : x 0 = 0 := by nlinarith
          have hx1z : x 1 = 0 := abs_eq_zero.mp (by
            rw [hx0z, abs_zero] at hx1; linarith [abs_nonneg (x 1)])
          simp [hx0z, hx1z]
        · have hy0z : y 0 = 0 := by nlinarith
          have hy1z : y 1 = 0 := abs_eq_zero.mp (by
            rw [hy0z, abs_zero] at hy1; linarith [abs_nonneg (y 1)])
          simp [hy0z, hy1z]
        · rw [abs_of_neg hx0] at hx1; rw [abs_of_neg hy0] at hy1
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(abs_le.mp hx1).2])
            (by linarith [(abs_le.mp hy1).2])
      · have hx0 : |x 0| ≤ |x 1| := h0x
        have hy0 : |y 0| ≤ |y 1| := h0y
        rcases le_or_gt 0 (x 1) with hx1 | hx1 <;> rcases le_or_gt 0 (y 1) with hy1 | hy1
        · rw [abs_of_nonneg hx1] at hx0; rw [abs_of_nonneg hy1] at hy0
          exact mul_nonneg (by linarith [(abs_le.mp hx0).1]) (by linarith [(abs_le.mp hy0).1])
        · have hx1z : x 1 = 0 := by nlinarith
          have hx0z : x 0 = 0 := abs_eq_zero.mp (by
            rw [hx1z, abs_zero] at hx0; linarith [abs_nonneg (x 0)])
          simp [hx0z, hx1z]
        · have hy1z : y 1 = 0 := by nlinarith
          have hy0z : y 0 = 0 := abs_eq_zero.mp (by
            rw [hy1z, abs_zero] at hy0; linarith [abs_nonneg (y 0)])
          simp [hy0z, hy1z]
        · rw [abs_of_neg hx1] at hx0; rw [abs_of_neg hy1] at hy0
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(abs_le.mp hx0).2])
            (by linarith [(abs_le.mp hy0).2])
    have hscalar : IsTEAPair (x 0 + x 1) (y 0 + y 1) := by
      rw [isTEAPair_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_or_gt 0 (x 0 + x 1) with hx | hx <;> rcases le_or_gt 0 (y 0 + y 1) with hy | hy
      · rw [abs_of_nonneg (add_nonneg hx hy), abs_of_nonneg hx, abs_of_nonneg hy]
      · have : x 0 + x 1 = 0 := by nlinarith
        simp [this]
      · have : y 0 + y 1 = 0 := by nlinarith
        simp [this]
      · rw [abs_of_neg (add_neg hx hy), abs_of_neg hx, abs_of_neg hy]; ring
    rw [isTEAPair_def, ← add_smul, norm_smul, norm_smul, norm_smul,
      isTEAPair_def.mp hscalar, add_mul]
  constructor
  · intro hT
    have hTpar := hT.preservesParallelPairs T.toLinearMap
    obtain ⟨hx0, hxpar⟩ := piLpTop_ones_for_tea (𝕜 := ℝ) (by norm_num : 1 ≤ 2)
    have hrank : T.toLinearMap.rank ≤ 1 := by
      by_cases hTx0 : T (WithLp.toLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ))) = 0
      · have hker : LinearMap.ker T.toLinearMap ≠ ⊥ := fun hbot ↦
          hx0 ((Submodule.eq_bot_iff _).mp hbot _ hTx0)
        exact (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
          (by norm_num : 2 ≤ 2) hker).mp hTpar
      · have hle : LinearMap.range T.toLinearMap ≤
            Submodule.span ℝ ({T (WithLp.toLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ)))} : Set Y) := by
          rintro _ ⟨w, rfl⟩
          have hdep :
              ¬ LinearIndependent ℝ ![T (WithLp.toLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ))), T w] :=
            isParallelPair_iff_not_linearIndependent.mp
              ((preservesParallelPairs_def ℝ).mp hTpar _ w (hxpar w))
          rw [Fintype.linearIndependent_iff] at hdep
          push Not at hdep
          obtain ⟨g, hg0, i, hi⟩ := hdep
          have hsum : g 0 • T (WithLp.toLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ))) + g 1 • T w = 0 := by
            simpa [Fin.sum_univ_two] using hg0
          have hg1 : g 1 ≠ 0 := fun h1 ↦ by
            rw [h1, zero_smul, add_zero] at hsum
            have hg0z : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hTx0
            fin_cases i <;> exact hi ‹_›
          have hTw : T w = (-(g 0 / g 1)) • T (WithLp.toLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ))) := by
            have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
            rwa [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul,
              inv_mul_eq_div, ← neg_smul] at h2
          change T w ∈ Submodule.span ℝ _
          rw [hTw]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        exact (Submodule.rank_mono hle).trans (by
          simpa using rank_span_le (R := ℝ)
            ({T (WithLp.toLp ∞ (fun _ : Fin 2 ↦ (1 : ℝ)))} : Set Y))
    obtain ⟨f, z, hTf⟩ := rank_le_one_iff_exists_strongDual_smul.mp hrank
    by_cases hz : z = 0
    · refine ⟨0, Or.inl fun x ↦ by rw [hTf, hz, smul_zero, smul_zero]⟩
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let a : ℝ := f (PiLp.single ∞ 0 1)
    let b : ℝ := f (PiLp.single ∞ 1 1)
    have hfx : ∀ x : PiLp ∞ (fun _ : Fin 2 ↦ ℝ), f x = a * x 0 + b * x 1 := fun x ↦ by
      rw [piLp_clm_apply_eq_sum ∞ f x, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul]
      simp [a, b, mul_comm]
    let p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, 1]
    let q₁ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, -1]
    let q₂ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![-1, 1]
    have h_att_val : ∀ u : PiLp ∞ (fun _ : Fin 2 ↦ ℝ),
        (∀ i, |u i| = 1) → ‖u‖ = 1 := fun u hu ↦ by
      rw [PiLp.norm_eq_ciSup]; simp [Real.norm_eq_abs, hu]
    have hp_n : ‖p‖ = 1 := h_att_val p fun i ↦ by fin_cases i <;> simp [p]
    have hq1_n : ‖q₁‖ = 1 := h_att_val q₁ fun i ↦ by fin_cases i <;> simp [q₁]
    have hq2_n : ‖q₂‖ = 1 := h_att_val q₂ fun i ↦ by fin_cases i <;> simp [q₂]
    have hpq1 : IsTEAPair p q₁ := PiLp.isTEAPair_top_iff.mpr ⟨0, by simp [p, hp_n],
      by simp [q₁, hq1_n], by rw [isTEAPair_def]; simp [p, q₁]⟩
    have hpq2 : IsTEAPair p q₂ := PiLp.isTEAPair_top_iff.mpr ⟨1, by simp [p, hp_n],
      by simp [q₂, hq2_n], by rw [isTEAPair_def]; simp [p, q₂]⟩
    have hT1 := preservesTEAPairs_def.mp hT p q₁ hpq1
    have hT2 := preservesTEAPairs_def.mp hT p q₂ hpq2
    rw [isTEAPair_def, hTf p, hTf q₁, ← add_smul, norm_smul, norm_smul, norm_smul] at hT1
    rw [isTEAPair_def, hTf p, hTf q₂, ← add_smul, norm_smul, norm_smul, norm_smul] at hT2
    have hfp : f p = a + b := by simp [hfx p, p]
    have hfq1 : f q₁ = a - b := by simp [hfx q₁, q₁, sub_eq_add_neg]
    have hfq2 : f q₂ = -a + b := by simp [hfx q₂, q₂]
    rw [hfp, hfq1, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hT1
    rw [hfp, hfq2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hT2
    have he1 : |2 * a| = |a + b| + |a - b| := by
      have : (|(a + b) + (a - b)| - (|a + b| + |a - b|)) * ‖z‖ = 0 := by linarith
      have h0 := (mul_eq_zero.mp this).resolve_right hzpos.ne'
      rw [show (a + b) + (a - b) = 2 * a by ring] at h0
      linarith
    have he2 : |2 * b| = |a + b| + |a - b| := by
      have : (|(a + b) + (-a + b)| - (|a + b| + |-a + b|)) * ‖z‖ = 0 := by linarith
      have h0 := (mul_eq_zero.mp this).resolve_right hzpos.ne'
      rw [show (a + b) + (-a + b) = 2 * b by ring,
        show |-a + b| = |a - b| by rw [← abs_neg]; ring_nf] at h0
      linarith
    have habs : |a| = |b| := by
      have h2 : |2 * a| = |2 * b| := he1.trans he2.symm
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two] at h2
      linarith
    rcases abs_eq_abs.mp habs with ha | hneg
    · exact ⟨a • z, Or.inl fun x ↦ by rw [hTf x, hfx x, ha, ← mul_smul]; congr 1; ring⟩
    · exact ⟨a • z, Or.inr fun x ↦ by rw [hTf x, hfx x, hneg, ← mul_smul]; congr 1; ring⟩
  · rintro ⟨z, hpos | hneg⟩
    · rw [preservesTEAPairs_def]; intro x y hxy
      simpa [hpos] using preservesTEAPairs_def.mp (h_sum_tea z) x y hxy
    · let J : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
        { toFun := fun x ↦ WithLp.toLp ∞ ![x 0, -x 1]
          invFun := fun x ↦ WithLp.toLp ∞ ![x 0, -x 1]
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
          norm_map' := fun x ↦ by
            rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
            refine le_antisymm (ciSup_le fun i ↦ ?_) (ciSup_le fun i ↦ ?_)
            · fin_cases i
              · simpa using
                  (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun j : Fin 2 ↦ ‖x j‖))) 0)
              · simpa using
                  (le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun j : Fin 2 ↦ ‖x j‖))) 1)
            · let y : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![x 0, -x 1]
              fin_cases i
              · calc ‖x 0‖ = ‖y 0‖ := by simp [y]
                  _ ≤ ⨆ j : Fin 2, ‖y j‖ :=
                    le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun j : Fin 2 ↦ ‖y j‖))) 0
              · calc ‖x 1‖ = ‖y 1‖ := by simp [y]
                  _ ≤ ⨆ j : Fin 2, ‖y j‖ :=
                    le_ciSup (Set.Finite.bddAbove (Set.finite_range (fun j : Fin 2 ↦ ‖y j‖))) 1 }
      rw [preservesTEAPairs_def]; intro x y hxy
      have hJ := preservesTEAPairs_def.mp (h_sum_tea z) (J x) (J y) (J.isTEAPair_iff.mpr hxy)
      simpa [hneg, J, sub_eq_add_neg] using hJ

/-- A bounded linear map `T : ℓ_∞ → Y` into a finite-dimensional space `Y` preserves TEA pairs if
and only if `T = 0` (Table 2 row 6, `TEA_preserver-v4.tex:163`). -/
theorem lpTop_to_finiteDimensional_preservesTEAPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y) :
    PreservesTEAPairs T ↔ T = 0 :=
  lpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot
    (lpTop_ker_ne_bot_of_finiteDimensional T)

/-- A bounded linear map `T : c_0 → Y` into a finite-dimensional space `Y` preserves TEA pairs if
and only if `T = 0` (Table 2 row 6, `TEA_preserver-v4.tex:163`). -/
theorem c0_to_finiteDimensional_preservesTEAPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : C₀(ℕ, 𝕜) →L[𝕜] Y) :
    PreservesTEAPairs T ↔ T = 0 :=
  c0_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot
    (c0_ker_ne_bot_of_finiteDimensional T)

/-- A bounded linear map `T : ℓ_∞^n → Y` (`3 ≤ n`) into a finite-dimensional space `Y` with
`finrank 𝕜 Y < n` preserves TEA pairs if and only if `T = 0` (Table 2 row 7,
`TEA_preserver-v4.tex:165`). -/
theorem piLpTop_finrank_lt_preservesTEAPairs_iff {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 3 ≤ n) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (hdim : Module.finrank 𝕜 Y < n) (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y) :
    PreservesTEAPairs T ↔ T = 0 :=
  piLpTop_preservesTEAPairs_iff_eq_zero_of_ker_ne_bot hn
    (piLpTop_ker_ne_bot_of_finrank_lt hdim T)

end CorNteaThN2p

end Papers.arxiv_2606_03281
