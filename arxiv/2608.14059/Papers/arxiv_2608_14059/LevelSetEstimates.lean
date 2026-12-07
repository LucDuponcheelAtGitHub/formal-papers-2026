module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14059.Defs
public import Papers.arxiv_2608_14059.PolynomialMethod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_14059.SymplecticCovering

/-!
# Global Rich-Direction Estimates, Geometric Consequences, and Function Level-Set Bounds

This module establishes the global rich refined-direction estimate, its Furstenberg- and
Kakeya-type geometric consequences, and the sharp function-valued and selector level-set bounds on
the finite Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$ under standard Lean axioms.

## Main declarations

- `card_richDirections_singleton`: exact point-mass evaluation
  $|\Omega_\lambda(\{p_0\})| = |\mathbb{P}^{2n-1}(\mathbb{F})|$ for $0 < \lambda \le 1$.
- `rich_direction_estimate`, `rich_direction_exponent_sharp`: sharp global rich-direction bound
  $|\Omega_\lambda(E)| \lesssim_n q^{2n-1} |E| \lambda^{-2n}$ and sharpness of the exponent
  $2n - 1$ over odd-cardinality finite fields.
- `furstenberg_application`, `robust_density_estimate`, `partial_direction_kakeya`,
  `card_biUnion_distinct_refinedDir`: finite-field Furstenberg lower bound, robust positive
  ambient density estimate, partial-direction Kakeya lower bound, and distinct-direction line
  union size estimate.
- `integer_weighted_level_bound`, `function_level_set_estimate`,
  `function_level_set_exponent_sharp`, `selectorOp_level_set_estimate`: integer-weighted maximal
  level-set estimate, complex-valued $\ell^{2n}$ weak-type level-set estimate with sharpness of
  $2n - 1$, and uniform weak-type $(2n, 2n)$ selector bound formatted for real interpolation.

## Source correspondence

- Section 1.2 & Section 6 (`thm:rich-direction-estimate`, `eq:rich-direction-bound`):
  `card_richDirections_singleton`, `rich_direction_estimate`, `rich_direction_exponent_sharp`.
- Section 1.3 (`thm:furstenberg-application`, `eq:furstenberg-endpoint`, `eq:robust-density`,
  `eq:partial-direction-kakeya`, `eq:union-distinct-directions`): `furstenberg_application`,
  `robust_density_estimate`, `partial_direction_kakeya`, `card_biUnion_distinct_refinedDir`.
- Section 1.2 & Section 7 (`prop:integer-weighted-level`, `eq:integer-weighted-level`,
  `thm:function-level-set`, `eq:function-level-set`, `eq:selector-critical-level-set`):
  `integer_weighted_level_bound`, `function_level_set_estimate`,
  `function_level_set_exponent_sharp`, `selectorOp_level_set_estimate`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal LinearAlgebra.Projectivization

/-! ### Real-power, $\ell^{2n}$-norm, and prime-field helpers -/

private theorem rpow_neg_2n_eq_inv_pow {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(2 * (n : ℝ))) = (x ^ (2 * n))⁻¹ := by
  have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [Real.rpow_neg hx, hcast, Real.rpow_natCast]

private theorem rpow_inv_2n_pow {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    (y ^ (1 / (2 * (n : ℝ)))) ^ (2 * n) = y := by
  have h2n0 : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [← Real.rpow_mul_natCast hy, hcast, one_div_mul_cancel h2n0, Real.rpow_one]

private theorem piLp_norm_pow_2n {n : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] (F : α → ℂ) :
    ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) = ∑ p : α, ‖F p‖ ^ (2 * n) := by
  have htoReal : (2 * n : ℝ≥0∞).toReal = 2 * (n : ℝ) := by simp
  have hp_pos : 0 < (2 * n : ℝ≥0∞).toReal := by rw [htoReal]; positivity
  rw [PiLp.norm_eq_sum hp_pos, htoReal]
  have hnonneg : 0 ≤ ∑ p : α, ‖(WithLp.toLp (2 * n : ℝ≥0∞) F) p‖ ^ (2 * (n : ℝ)) :=
    Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [rpow_inv_2n_pow hn hnonneg]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Real.rpow_natCast]

private theorem norm_charFun_mono {α : Type*} {A B : Finset α} (hAB : A ⊆ B) (x : α) :
    ‖charFun A x‖ ≤ ‖charFun B x‖ := by
  by_cases hx : x ∈ A
  · rw [norm_charFun_of_mem hx, norm_charFun_of_mem (hAB hx)]
  · rw [norm_charFun_of_notMem hx]; exact norm_nonneg _

private theorem exists_odd_prime_rpow_gt {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ C < (p : ℝ) ^ δ := by
  set B : ℝ := (C + 1) ^ (1 / δ)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 ⌈B⌉₊)
  have hp3 : 3 ≤ p := (le_max_left 3 ⌈B⌉₊).trans hp_ge
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by lia)
  have hB_le_p : B ≤ (p : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right 3 ⌈B⌉₊).trans hp_ge)
  have hCp1_eq : B ^ δ = C + 1 := by
    dsimp only [B]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hCp1_le : C + 1 ≤ (p : ℝ) ^ δ :=
    hCp1_eq ▸ Real.rpow_le_rpow (by positivity) hB_le_p hδ.le
  exact ⟨p, hp_prime, hp_odd, by linarith⟩

/-! ### Point-mass evaluation and global rich-direction estimate -/

/-- For a singleton $\{p_0\} \subset \mathbb{H}_n(\mathbb{F})$ and $0 < \lambda \le 1$, the
$\lambda$-rich refined direction set $\Omega_\lambda(\{p_0\})$ has cardinality
$|\mathbb{P}^{2n-1}(\mathbb{F})|$. -/
theorem card_richDirections_singleton {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (p₀ : HeisenbergN n 𝔽) {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1) :
    (richDirections {p₀} lam).card = Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) := by
  classical
  have hbij : (Finset.univ : Finset {L : HorizontalLine n 𝔽 // p₀ ∈ L.1}).card =
      (richDirections {p₀} lam).card := by
    refine Finset.card_bij (fun L _ ↦ refinedDir L.1) (fun L _ ↦ ?_) (fun L₁ _ L₂ _ hEq ↦ ?_)
      (fun ϑ hϑ ↦ ?_)
    · rw [mem_richDirections_iff, le_refinedMaximalOp_iff]
      refine ⟨L.1, rfl, ?_⟩
      rw [sum_norm_charFun_eq_card_inter]
      have hmem : p₀ ∈ L.1.1 ∩ {p₀} := Finset.mem_inter.mpr ⟨L.2, Finset.mem_singleton_self p₀⟩
      have hcard1 : 1 ≤ (L.1.1 ∩ {p₀}).card := Finset.one_le_card.mpr ⟨p₀, hmem⟩
      exact hle.trans (by exact_mod_cast hcard1)
    · exact Subtype.ext (refinedDir_injOn_linesThroughPoint p₀ L₁.2 L₂.2 hEq)
    · rw [mem_richDirections_iff, le_refinedMaximalOp_iff] at hϑ
      rcases hϑ with ⟨L, hDir, hsum⟩
      rw [sum_norm_charFun_eq_card_inter] at hsum
      have hp₀ : p₀ ∈ L.1 := by
        by_contra hnot
        have hempty : L.1 ∩ {p₀} = ∅ := by
          ext q; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro hq rfl; exact hnot hq
        rw [hempty, Finset.card_empty, Nat.cast_zero] at hsum
        linarith
      exact ⟨⟨L, hp₀⟩, Finset.mem_univ _, hDir⟩
  rw [← hbij, Finset.card_univ, card_linesThroughPoint p₀]

private theorem card_richDirections_le_of_le_one {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*}
    [Field 𝔽] [Fintype 𝔽] (E : Finset (HeisenbergN n 𝔽)) {lam : ℝ} (hpos : 0 < lam) :
    (richDirections E lam).card ≤ 2 * Fintype.card 𝔽 ^ (2 * n - 1) * E.card := by
  classical
  set Ω := richDirections E lam
  let L_of : RefinedDirection n 𝔽 → HorizontalLine n 𝔽 :=
    fun ϑ ↦ (exists_line_sum_eq_refinedMaximalOp (charFun E) ϑ).choose
  have hDir : ∀ ϑ, refinedDir (L_of ϑ) = ϑ :=
    fun ϑ ↦ (exists_line_sum_eq_refinedMaximalOp (charFun E) ϑ).choose_spec.1
  have hSum : ∀ ϑ, ∑ p ∈ (L_of ϑ).1, ‖charFun E p‖ = refinedMaximalOp (charFun E) ϑ :=
    fun ϑ ↦ (exists_line_sum_eq_refinedMaximalOp (charFun E) ϑ).choose_spec.2
  have h1_le : ∀ ϑ ∈ Ω, 1 ≤ (E.filter fun p ↦ p ∈ (L_of ϑ).1).card := fun ϑ hϑ ↦ by
    have hlam : lam ≤ (((L_of ϑ).1 ∩ E).card : ℝ) := by
      rw [← sum_norm_charFun_eq_card_inter, hSum ϑ]
      exact mem_richDirections_iff.mp hϑ
    have hpos_card : 0 < ((L_of ϑ).1 ∩ E).card := by
      exact_mod_cast hpos.trans_le hlam
    have heq : (L_of ϑ).1 ∩ E = E.filter (fun p ↦ p ∈ (L_of ϑ).1) := by
      ext p; simp [and_comm]
    rwa [← heq]
  have hfiber_le : ∀ p : HeisenbergN n 𝔽,
      (Ω.filter fun ϑ ↦ p ∈ (L_of ϑ).1).card ≤ 2 * Fintype.card 𝔽 ^ (2 * n - 1) := fun p ↦ by
    have hinj : (Ω.filter fun ϑ ↦ p ∈ (L_of ϑ).1).card ≤
        (Finset.univ.filter fun L : HorizontalLine n 𝔽 ↦ p ∈ L.1).card := by
      refine Finset.card_le_card_of_injOn L_of
        (fun ϑ hϑ ↦ Finset.mem_coe.mpr <| Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hϑ)).2⟩)
        fun ϑ₁ _ ϑ₂ _ hEq ↦ by rw [← hDir ϑ₁, ← hDir ϑ₂, hEq]
    have hsub_card : (Finset.univ.filter fun L : HorizontalLine n 𝔽 ↦ p ∈ L.1).card =
        Fintype.card {L : HorizontalLine n 𝔽 // p ∈ L.1} :=
      (Fintype.card_of_subtype
        (Finset.univ.filter fun L : HorizontalLine n 𝔽 ↦ p ∈ L.1)
        (fun L ↦ by simp)).symm
    rw [hsub_card, card_linesThroughPoint p] at hinj
    exact hinj.trans (card_spatialDirections_le_two_mul hn)
  calc
    Ω.card = ∑ _ϑ ∈ Ω, 1 := by simp
    _ ≤ ∑ ϑ ∈ Ω, (E.filter fun p ↦ p ∈ (L_of ϑ).1).card := Finset.sum_le_sum h1_le
    _ = ∑ ϑ ∈ Ω, ∑ p ∈ E, if p ∈ (L_of ϑ).1 then 1 else 0 := by simp only [Finset.card_filter]
    _ = ∑ p ∈ E, ∑ ϑ ∈ Ω, if p ∈ (L_of ϑ).1 then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ E, (Ω.filter fun ϑ ↦ p ∈ (L_of ϑ).1).card := by simp only [Finset.card_filter]
    _ ≤ ∑ _p ∈ E, 2 * Fintype.card 𝔽 ^ (2 * n - 1) :=
        Finset.sum_le_sum fun p _ ↦ hfiber_le p
    _ = 2 * Fintype.card 𝔽 ^ (2 * n - 1) * E.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Global rich refined-direction bound: for $n \ge 2$, every finite set
$E \subset \mathbb{H}_n(\mathbb{F})$ and $\lambda > 0$ satisfy
$|\Omega_\lambda(E)| \le C_n |\mathbb{F}|^{2n-1} |E| \lambda^{-2n}$. -/
theorem rich_direction_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (E : Finset (HeisenbergN n 𝔽)) {lam : ℝ},
        0 < lam →
          ((richDirections E lam).card : ℝ) ≤
            C_n * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) * (E.card : ℝ) *
              lam ^ (-(2 * (n : ℝ))) := by
  have hn1 : 1 ≤ n := by lia
  obtain ⟨c_pos, hc_pos, hPosProp⟩ := positive_proportion_directions_bound hn1
  set C_n : ℝ := max 2 (6 / c_pos)
  refine ⟨C_n, by positivity, fun {𝔽} _ _ E {lam} hlam ↦ ?_⟩
  classical
  set q : ℕ := Fintype.card 𝔽
  set Ω : Finset (RefinedDirection n 𝔽) := richDirections E lam
  rcases Ω.eq_empty_or_nonempty with hEmpty | hΩ
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity
  by_cases hlam_gt_q : (q : ℝ) < lam
  · exfalso
    rcases hΩ with ⟨ϑ, hϑ⟩
    rw [mem_richDirections_iff] at hϑ
    have hle_q : refinedMaximalOp (charFun E) ϑ ≤ (q : ℝ) := by
      refine refinedMaximalOp_le_iff.mpr fun L _ ↦ ?_
      rw [sum_norm_charFun_eq_card_inter]
      have hcard : (L.1 ∩ E).card ≤ q :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_horizontalLine L)
      exact_mod_cast hcard
    linarith
  push Not at hlam_gt_q
  by_cases hlam_lt_one : lam < 1
  · have hnat := card_richDirections_le_of_le_one hn1 E hlam
    have h1_le_rpow : 1 ≤ lam ^ (-(2 * (n : ℝ))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam_lt_one.le
        (neg_nonpos.mpr (by positivity))
    have h2_le_Cn : (2 : ℝ) ≤ C_n := le_max_left _ _
    calc
      (Ω.card : ℝ) ≤ 2 * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) := by exact_mod_cast hnat
      _ ≤ C_n * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ C_n * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) * lam ^ (-(2 * (n : ℝ))) := by gcongr
  · push Not at hlam_lt_one
    obtain ⟨J, g, _, hJ_le, hCov⟩ := exists_affineSymplectic_covering hn hΩ
    let E_cov : Finset (HeisenbergN n 𝔽) := Finset.univ.biUnion fun j : Fin J ↦ smulFinset (g j) E
    have hEcov_card : E_cov.card ≤ J * E.card :=
      Finset.card_biUnion_le.trans_eq <| by
        simp [card_smulFinset]
    have hSub : ((affineChartDirections n 𝔽).filter fun ϑ ↦ ∃ j : Fin J, ϑ ∈ smulFinset (g j) Ω) ⊆
        Finset.filter (fun ϑ ↦ ϑ ∈ affineChartDirections n 𝔽) (richDirections E_cov lam) := by
      intro ϑ hϑ
      rcases Finset.mem_filter.mp hϑ with ⟨haff, j, hj⟩
      rw [← richDirections_smulFinset (g j) E lam, mem_richDirections_iff] at hj
      have hsub_E : smulFinset (g j) E ⊆ E_cov :=
        Finset.subset_biUnion_of_mem (fun i : Fin J ↦ smulFinset (g i) E) (Finset.mem_univ j)
      have hmono := refinedMaximalOp_mono (norm_charFun_mono hsub_E) ϑ
      exact Finset.mem_filter.mpr ⟨mem_richDirections_iff.mpr (hj.trans hmono), haff⟩
    have hRich_half : ((q : ℝ) ^ (2 * n)) / 2 ≤ ((normalizedRichVectors E_cov lam).card : ℝ) :=
      hCov.trans <| by
        rw [card_normalizedRichVectors_eq]
        exact Nat.cast_le.mpr (Finset.card_le_card hSub)
    have hLower := hPosProp E_cov hlam_lt_one hlam_gt_q hRich_half
    have hUpper : (E_cov.card : ℝ) ≤ (6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ)) * (E.card : ℝ) :=
      (by exact_mod_cast hEcov_card : (E_cov.card : ℝ) ≤ (J : ℝ) * (E.card : ℝ)).trans
        (mul_le_mul_of_nonneg_right hJ_le (Nat.cast_nonneg _))
    have hq_pos : 0 < (q : ℝ) := by exact_mod_cast Fintype.card_pos
    have hΩ_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
    have hlam_pow_pos : 0 < lam ^ (2 * n) := by positivity
    have hq_split : (q : ℝ) ^ (2 * n) = (q : ℝ) * (q : ℝ) ^ (2 * n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by lia)]
    have hComb : c_pos * (q : ℝ) * lam ^ (2 * n) * (Ω.card : ℝ) ≤
        6 * (q : ℝ) ^ (2 * n) * (E.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (hLower.trans hUpper) hΩ_pos.le
      have h2 : 6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ) * (E.card : ℝ) * (Ω.card : ℝ) =
          6 * (q : ℝ) ^ (2 * n) * (E.card : ℝ) := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hΩ_pos.ne']
      rwa [h2] at h1
    have hCancelQ : c_pos * lam ^ (2 * n) * (Ω.card : ℝ) ≤
        6 * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hq_pos
      nlinarith [hComb, hq_split]
    have h6_le_Cn : 6 / c_pos ≤ C_n := le_max_right _ _
    rw [rpow_neg_2n_eq_inv_pow hlam.le]
    calc
      (Ω.card : ℝ)
        ≤ (6 / c_pos) * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) * (lam ^ (2 * n))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hlam_pow_pos]
          have h3 : 6 / c_pos * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) =
              6 * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) / c_pos := by ring
          rw [h3, le_div_iff₀ hc_pos]
          linarith
      _ ≤ C_n * (q : ℝ) ^ (2 * n - 1) * (E.card : ℝ) * (lam ^ (2 * n))⁻¹ := by gcongr

/-- Sharpness of the exponent $2n - 1$ in the global rich-direction estimate over odd-cardinality
finite fields. -/
theorem rich_direction_exponent_sharp {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : b < 2 * (n : ℝ) - 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], Odd (Fintype.card 𝔽) →
        ∀ (E : Finset (HeisenbergN n 𝔽)) {lam : ℝ}, 0 < lam →
          ((richDirections E lam).card : ℝ) ≤
            C * (Fintype.card 𝔽 : ℝ) ^ b * (E.card : ℝ) * lam ^ (-(2 * (n : ℝ))) := by
  rintro ⟨C, hC, hBound⟩
  set δ : ℝ := 2 * (n : ℝ) - 1 - b
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨p, hp_prime, hp_odd, hC_lt⟩ := exists_odd_prime_rpow_gt hC hδ
  let : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hOddField : Odd (Fintype.card (ZMod p)) := by rwa [hcard]
  let p₀ : HeisenbergN n (ZMod p) := 1
  have hEst := hBound (ZMod p) hOddField {p₀} zero_lt_one
  rw [card_richDirections_singleton p₀ zero_lt_one le_rfl, Finset.card_singleton, Nat.cast_one,
    Real.one_rpow, mul_one, mul_one, hcard] at hEst
  have hLowerNat : p ^ (2 * n - 1) ≤ Fintype.card (ℙ (ZMod p) (HorizontalSpace n (ZMod p))) := by
    simpa only [hcard] using pow_le_card_spatialDirections (𝔽 := ZMod p) hn
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hexp_eq : ((2 * n - 1 : ℕ) : ℝ) = δ + b := by
    have h2n : 1 ≤ 2 * n := by lia
    rw [Nat.cast_sub h2n]; push_cast; dsimp [δ]; ring
  have hPowSplit : ((p ^ (2 * n - 1) : ℕ) : ℝ) = (p : ℝ) ^ δ * (p : ℝ) ^ b := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, hexp_eq, Real.rpow_add hp_pos]
  have hIneq : (p : ℝ) ^ δ * (p : ℝ) ^ b ≤ C * (p : ℝ) ^ b :=
    hPowSplit ▸ (Nat.cast_le.mpr hLowerNat).trans hEst
  have hp_b_pos : 0 < (p : ℝ) ^ b := Real.rpow_pos_of_pos hp_pos b
  have hLe : (p : ℝ) ^ δ ≤ C := le_of_mul_le_mul_right hIneq hp_b_pos
  linarith

/-! ### Geometric consequences: Furstenberg, robust density, and partial-direction Kakeya -/

/-- Finite-field Furstenberg lower bound: if every direction in a nonempty set
$\Omega \subset \mathcal{D}_n$ admits a horizontal line meeting $E$ in at least $\lambda$ points
($1 \le \lambda \le |\mathbb{F}|$), then
$|E| \ge c_n \lambda^{2n} |\Omega| / |\mathbb{F}|^{2n-1}$. -/
theorem furstenberg_application {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
        {Ω : Finset (RefinedDirection n 𝔽)}, Ω.Nonempty →
          ∀ (E : Finset (HeisenbergN n 𝔽)) {lam : ℕ},
            1 ≤ lam → lam ≤ Fintype.card 𝔽 →
            (∀ ϑ ∈ Ω, ∃ L : HorizontalLine n 𝔽,
              refinedDir L = ϑ ∧ lam ≤ (E ∩ L.1).card) →
            c_n * ((lam : ℝ) ^ (2 * n) * (Ω.card : ℝ) /
              (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1)) ≤ (E.card : ℝ) := by
  obtain ⟨C_n, hC_pos, hRich⟩ := rich_direction_estimate hn
  refine ⟨C_n⁻¹, inv_pos.mpr hC_pos, fun {𝔽} _ _ _ {Ω} _ E {lam} hlam1 _ hLines ↦ ?_⟩
  have hsub : Ω ⊆ richDirections E (lam : ℝ) := fun ϑ hϑ ↦ by
    obtain ⟨L, hDir, hInter⟩ := hLines ϑ hϑ
    rw [mem_richDirections_iff, le_refinedMaximalOp_iff]
    refine ⟨L, hDir, ?_⟩
    rw [sum_norm_charFun_eq_card_inter, Finset.inter_comm]
    exact_mod_cast hInter
  have hlam_pos : 0 < (lam : ℝ) := by exact_mod_cast hlam1
  have hEst := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hRich E hlam_pos)
  rw [rpow_neg_2n_eq_inv_pow hlam_pos.le] at hEst
  set qpow : ℝ := (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1)
  have hqpow_pos : 0 < qpow := by
    have : 0 < (Fintype.card 𝔽 : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  have hlam_pow_pos : 0 < (lam : ℝ) ^ (2 * n) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hEst
    (by positivity : 0 ≤ C_n⁻¹ * (lam : ℝ) ^ (2 * n) / qpow)
  calc
    C_n⁻¹ * ((lam : ℝ) ^ (2 * n) * (Ω.card : ℝ) / qpow)
      = C_n⁻¹ * (lam : ℝ) ^ (2 * n) / qpow * (Ω.card : ℝ) := by ring
    _ ≤ C_n⁻¹ * (lam : ℝ) ^ (2 * n) / qpow *
          (C_n * qpow * (E.card : ℝ) * ((lam : ℝ) ^ (2 * n))⁻¹) := hmul
    _ = (E.card : ℝ) := by
        field_simp [hC_pos.ne', hqpow_pos.ne', hlam_pow_pos.ne']

/-- Robust ambient density lower bound: if $|\Omega| \ge \delta |\mathcal{D}_n|$ and each
$\vartheta \in \Omega$ admits a horizontal line meeting $E$ in at least $\eta |\mathbb{F}|$
points, then $|E| \ge c_n \delta \eta^{2n} |\mathbb{F}|^{2n+1}$. -/
theorem robust_density_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
        {Ω : Finset (RefinedDirection n 𝔽)} (E : Finset (HeisenbergN n 𝔽)) {δ η : ℝ},
          0 ≤ δ → 0 < η →
          δ * (Fintype.card (RefinedDirection n 𝔽) : ℝ) ≤ (Ω.card : ℝ) →
          (∀ ϑ ∈ Ω, ∃ L : HorizontalLine n 𝔽,
            refinedDir L = ϑ ∧ η * (Fintype.card 𝔽 : ℝ) ≤ ((E ∩ L.1).card : ℝ)) →
          c_n * δ * η ^ (2 * n) * (Fintype.card 𝔽 : ℝ) ^ (2 * n + 1) ≤ (E.card : ℝ) := by
  obtain ⟨C_n, hC_pos, hRich⟩ := rich_direction_estimate hn
  refine ⟨C_n⁻¹, inv_pos.mpr hC_pos, fun {𝔽} _ _ _ {Ω} E {δ η} hδ hη hΩ_ge hLines ↦ ?_⟩
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hlam_pos : 0 < η * q := mul_pos hη hq_pos
  have hsub : Ω ⊆ richDirections E (η * q) := fun ϑ hϑ ↦ by
    obtain ⟨L, hDir, hInter⟩ := hLines ϑ hϑ
    rw [mem_richDirections_iff, le_refinedMaximalOp_iff]
    refine ⟨L, hDir, ?_⟩
    rwa [sum_norm_charFun_eq_card_inter, Finset.inter_comm]
  have hDn_ge : q ^ (2 * n) ≤ (Fintype.card (RefinedDirection n 𝔽) : ℝ) := by
    have hnat := pow_le_card_refinedDirection (𝔽 := 𝔽) (by lia : 1 ≤ n)
    simpa only [Nat.cast_pow] using
      (Nat.cast_le.mpr hnat : ((Fintype.card 𝔽 ^ (2 * n) : ℕ) : ℝ) ≤ _)
  have hΩ_lower : δ * q ^ (2 * n) ≤ (Ω.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hDn_ge hδ).trans hΩ_ge
  have hEst := (hΩ_lower.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))).trans
    (hRich E hlam_pos)
  rw [rpow_neg_2n_eq_inv_pow hlam_pos.le, mul_pow] at hEst
  have hq_pow_pos : 0 < q ^ (2 * n) := by positivity
  have hη_pow_pos : 0 < η ^ (2 * n) := by positivity
  have hq_split : q ^ (2 * n) = q ^ (2 * n - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by lia)]
  have hmul := mul_le_mul_of_nonneg_left hEst
    (by positivity : 0 ≤ C_n⁻¹ * η ^ (2 * n) * q)
  calc
    C_n⁻¹ * δ * η ^ (2 * n) * q ^ (2 * n + 1)
      = C_n⁻¹ * η ^ (2 * n) * q * (δ * q ^ (2 * n)) := by rw [pow_succ]; ring
    _ ≤ C_n⁻¹ * η ^ (2 * n) * q *
          (C_n * q ^ (2 * n - 1) * (E.card : ℝ) * (η ^ (2 * n) * q ^ (2 * n))⁻¹) := hmul
    _ = (E.card : ℝ) := by
        rw [hq_split]
        field_simp [hC_pos.ne', hη_pow_pos.ne', hq_pos.ne', (pow_pos hq_pos (2 * n - 1)).ne']

/-- Partial-direction Kakeya estimate: if $E \subset \mathbb{H}_n(\mathbb{F})$ contains a complete
horizontal line in every refined direction $\vartheta \in \Omega$, then
$|E| \ge c_n |\mathbb{F}| |\Omega|$. -/
theorem partial_direction_kakeya {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {Ω : Finset (RefinedDirection n 𝔽)}
        (E : Finset (HeisenbergN n 𝔽)),
        (∀ ϑ ∈ Ω, ∃ L : HorizontalLine n 𝔽, refinedDir L = ϑ ∧ L.1 ⊆ E) →
        c_n * (Fintype.card 𝔽 : ℝ) * (Ω.card : ℝ) ≤ (E.card : ℝ) := by
  obtain ⟨c_n, hc_pos, hFurst⟩ := furstenberg_application hn
  refine ⟨c_n, hc_pos, fun {𝔽} _ _ {Ω} E hLines ↦ ?_⟩
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp
  have hInter : ∀ ϑ ∈ Ω, ∃ L : HorizontalLine n 𝔽,
      refinedDir L = ϑ ∧ Fintype.card 𝔽 ≤ (E ∩ L.1).card := fun ϑ hϑ ↦ by
    obtain ⟨L, hDir, hSub⟩ := hLines ϑ hϑ
    refine ⟨L, hDir, ?_⟩
    rw [Finset.inter_eq_right.mpr hSub, card_horizontalLine L]
  have hEst := hFurst hΩ E Fintype.card_pos le_rfl hInter
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_eq : c_n * (q ^ (2 * n) * (Ω.card : ℝ) / q ^ (2 * n - 1)) =
      c_n * q * (Ω.card : ℝ) := by
    have hsplit : q ^ (2 * n) = q ^ (2 * n - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel (by lia)]
    rw [hsplit]
    field_simp [(pow_pos hq_pos (2 * n - 1)).ne']
  rwa [hq_eq] at hEst

/-- Distinct-direction line union bound: any finite family $\mathcal{L}$ of horizontal lines with
pairwise distinct refined directions satisfies
$c_n |\mathbb{F}| |\mathcal{L}| \le |\bigcup_{L \in \mathcal{L}} L| \le
|\mathbb{F}| |\mathcal{L}|$. -/
theorem card_biUnion_distinct_refinedDir {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
        (ℒ : Finset (HorizontalLine n 𝔽)),
          Set.InjOn refinedDir (ℒ : Set (HorizontalLine n 𝔽)) →
            c_n * (Fintype.card 𝔽 : ℝ) * (ℒ.card : ℝ) ≤
              ((ℒ.biUnion Subtype.val).card : ℝ) ∧
            ((ℒ.biUnion Subtype.val).card : ℝ) ≤
              (Fintype.card 𝔽 : ℝ) * (ℒ.card : ℝ) := by
  obtain ⟨c_n, hc_pos, hKak⟩ := partial_direction_kakeya hn
  refine ⟨c_n, hc_pos, fun {𝔽} _ _ _ ℒ hinj ↦ ?_⟩
  set Ω : Finset (RefinedDirection n 𝔽) := ℒ.image refinedDir
  set E : Finset (HeisenbergN n 𝔽) := ℒ.biUnion Subtype.val
  have hΩ_card : Ω.card = ℒ.card := Finset.card_image_of_injOn hinj
  refine ⟨?_, ?_⟩
  · rw [← hΩ_card]
    refine hKak E fun ϑ hϑ ↦ ?_
    rcases Finset.mem_image.mp hϑ with ⟨L, hL, hDir⟩
    exact ⟨L, hDir, Finset.subset_biUnion_of_mem Subtype.val hL⟩
  · have hUpperNat : E.card ≤ Fintype.card 𝔽 * ℒ.card :=
      Finset.card_biUnion_le.trans_eq <| by
        simp [card_horizontalLine, mul_comm]
    exact_mod_cast hUpperNat

/-! ### Integer-weighted, function-valued, and selector level-set bounds -/

/-- Integer-weighted maximal level-set bound: for $n \ge 2$, every nonnegative integer weight
$\nu : \mathbb{H}_n(\mathbb{F}) \to \mathbb{N}$ and $1 \le \lambda \le |\mathbb{F}|$ satisfy
$|\{\vartheta \in \mathcal{D}_n : \mathcal{M}^{\mathrm{rd}} \nu(\vartheta) \ge \lambda\}| \le
C_n |\mathbb{F}|^{2n-1} \lambda^{-2n} \mathcal{E}_{2n}(\nu)$. -/
theorem integer_weighted_level_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (ν : HeisenbergN n 𝔽 → ℕ) {lam : ℝ},
        1 ≤ lam → lam ≤ (Fintype.card 𝔽 : ℝ) →
          ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
            lam ≤ refinedMaximalOp (fun p ↦ (ν p : ℂ)) ϑ).card : ℝ) ≤
            C_n * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) * lam ^ (-(2 * (n : ℝ))) *
              (weightedEnergy n ν : ℝ) := by
  have hn1 : 1 ≤ n := by lia
  obtain ⟨c_w, hcw_pos, hWPosProp⟩ := weighted_positive_proportion_directions_bound hn1
  set C_n : ℝ := 6 * (2 : ℝ) ^ (2 * n) / c_w
  refine ⟨C_n, by positivity, fun {𝔽} _ _ ν {lam} hlam1 hlamq ↦ ?_⟩
  classical
  set q : ℕ := Fintype.card 𝔽
  set Ω : Finset (RefinedDirection n 𝔽) :=
    Finset.univ.filter fun ϑ ↦ lam ≤ refinedMaximalOp (fun p ↦ (ν p : ℂ)) ϑ
  rcases Ω.eq_empty_or_nonempty with hEmpty | hΩ
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨J, g, _, hJ_le, hCov⟩ := exists_affineSymplectic_covering hn hΩ
  let S : HeisenbergN n 𝔽 → ℕ := fun p ↦ ∑ j : Fin J, (ν ((g j)⁻¹ • p)) ^ (2 * n)
  let ν_cov : HeisenbergN n 𝔽 → ℕ := fun p ↦ ⌈(S p : ℝ) ^ (1 / (2 * (n : ℝ)))⌉₊
  have hpt_pow : ∀ p : HeisenbergN n 𝔽, ν_cov p ^ (2 * n) ≤ 2 ^ (2 * n) * S p := fun p ↦ by
    rcases eq_or_ne (S p) 0 with hS0 | hSne
    · have h0 : ν_cov p = 0 := by
        dsimp only [ν_cov]
        rw [hS0, Nat.cast_zero, Real.zero_rpow (by positivity : (1 / (2 * (n : ℝ))) ≠ 0),
          Nat.ceil_zero]
      rw [h0, hS0, zero_pow (by lia : 2 * n ≠ 0), mul_zero]
    · have hS1 : (1 : ℝ) ≤ (S p : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hSne
      set x : ℝ := (S p : ℝ) ^ (1 / (2 * (n : ℝ)))
      have hx1 : 1 ≤ x := Real.one_le_rpow hS1 (by positivity)
      have hceil_le : (ν_cov p : ℝ) ≤ 2 * x := by
        have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x)).le
        change (⌈x⌉₊ : ℝ) ≤ x + 1 at hlt
        dsimp only [ν_cov]; linarith
      have hpow_real : ((ν_cov p ^ (2 * n) : ℕ) : ℝ) ≤ ((2 ^ (2 * n) * S p : ℕ) : ℝ) := by
        calc
          ((ν_cov p ^ (2 * n) : ℕ) : ℝ) = (ν_cov p : ℝ) ^ (2 * n) := by push_cast; rfl
          _ ≤ (2 * x) ^ (2 * n) := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le (2 * n)
          _ = (2 : ℝ) ^ (2 * n) * x ^ (2 * n) := mul_pow 2 x (2 * n)
          _ = (2 : ℝ) ^ (2 * n) * (S p : ℝ) := by
              rw [rpow_inv_2n_pow hn1 (Nat.cast_nonneg _)]
          _ = ((2 ^ (2 * n) * S p : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast hpow_real
  have hEnergy_le : weightedEnergy n ν_cov ≤ 2 ^ (2 * n) * J * weightedEnergy n ν := by
    rw [weightedEnergy_def, weightedEnergy_def]
    calc
      ∑ p : HeisenbergN n 𝔽, ν_cov p ^ (2 * n)
        ≤ ∑ p : HeisenbergN n 𝔽, 2 ^ (2 * n) * ∑ j : Fin J, (ν ((g j)⁻¹ • p)) ^ (2 * n) :=
          Finset.sum_le_sum fun p _ ↦ hpt_pow p
      _ = 2 ^ (2 * n) * ∑ j : Fin J, ∑ p : HeisenbergN n 𝔽, (ν ((g j)⁻¹ • p)) ^ (2 * n) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 2 ^ (2 * n) * ∑ _j : Fin J, ∑ p : HeisenbergN n 𝔽, ν p ^ (2 * n) := by
          refine congrArg (2 ^ (2 * n) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          exact sum_univ_inv_smul (g j) (fun q ↦ ν q ^ (2 * n))
      _ = 2 ^ (2 * n) * J * ∑ p : HeisenbergN n 𝔽, ν p ^ (2 * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hpt_dom : ∀ (j : Fin J) (p : HeisenbergN n 𝔽), ν ((g j)⁻¹ • p) ≤ ν_cov p := fun j p ↦ by
    have hle_S : (ν ((g j)⁻¹ • p)) ^ (2 * n) ≤ S p :=
      Finset.single_le_sum (f := fun i : Fin J ↦ (ν ((g i)⁻¹ • p)) ^ (2 * n))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    set x : ℝ := (S p : ℝ) ^ (1 / (2 * (n : ℝ)))
    have hx0 : 0 ≤ x := by positivity
    have hpow_le : (ν ((g j)⁻¹ • p) : ℝ) ^ (2 * n) ≤ x ^ (2 * n) := by
      rw [rpow_inv_2n_pow hn1 (Nat.cast_nonneg _)]
      exact_mod_cast hle_S
    have hle_x : (ν ((g j)⁻¹ • p) : ℝ) ≤ x :=
      le_of_pow_le_pow_left₀ (by lia : 2 * n ≠ 0) hx0 hpow_le
    exact_mod_cast hle_x.trans (Nat.le_ceil x)
  let CovAff : Finset (RefinedDirection n 𝔽) :=
    (affineChartDirections n 𝔽).filter fun ϑ ↦ ∃ j : Fin J, ϑ ∈ smulFinset (g j) Ω
  have hCov_le_rich : CovAff.card ≤ (weightedNormalizedRichVectors ν_cov lam).card := by
    refine Finset.card_le_card_of_injOn
      (fun ϑ ↦ if h : ϑ ∈ affineChartDirections n 𝔽 then
        ((affineChartEquiv n 𝔽).symm ⟨ϑ, h⟩).1 else 0)
      (fun ϑ hϑ ↦ ?_) (fun ϑ₁ h₁ ϑ₂ h₂ hEq ↦ ?_)
    · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hϑ) with ⟨haff, j, hj⟩
      simp only [haff, ↓reduceDIte, Finset.mem_coe, mem_weightedNormalizedRichVectors_iff]
      set wSub := (affineChartEquiv n 𝔽).symm ⟨ϑ, haff⟩
      have hmk : mkRefinedDirection wSub.2 1 = ϑ := by
        simpa only [affineChartEquiv_apply] using
          congrArg Subtype.val ((affineChartEquiv n 𝔽).apply_symm_apply ⟨ϑ, haff⟩)
      have hj_mem : (g j)⁻¹ • ϑ ∈ Ω := mem_smulFinset_iff.mp hj
      have hlam_op : lam ≤ refinedMaximalOp (fun p ↦ (ν p : ℂ)) ((g j)⁻¹ • ϑ) :=
        (Finset.mem_filter.mp hj_mem).2
      have hcov_op : refinedMaximalOp (fun p ↦ (ν p : ℂ)) ((g j)⁻¹ • ϑ) =
          refinedMaximalOp (fun p ↦ (ν ((g j)⁻¹ • p) : ℂ)) ϑ := by
        have h := refinedMaximalOp_comp_inv_smul (g j) (fun p ↦ (ν p : ℂ)) ((g j)⁻¹ • ϑ)
        rw [smul_inv_smul] at h
        exact h.symm
      have hdom_op : refinedMaximalOp (fun p ↦ (ν ((g j)⁻¹ • p) : ℂ)) ϑ ≤
          refinedMaximalOp (fun p ↦ (ν_cov p : ℂ)) ϑ :=
        refinedMaximalOp_mono (fun p ↦ by
          rw [Complex.norm_natCast, Complex.norm_natCast]
          exact_mod_cast hpt_dom j p) ϑ
      have hmax_cov :
          lam ≤ refinedMaximalOp (fun p ↦ (ν_cov p : ℂ)) (mkRefinedDirection wSub.2 1) :=
        hmk ▸ (hlam_op.trans_eq hcov_op).trans hdom_op
      obtain ⟨L, hL, hsum⟩ := le_refinedMaximalOp_iff.mp hmax_cov
      obtain ⟨⟨ρ, hρ⟩, hLEq⟩ := (normalizedLineEquiv wSub.2).surjective ⟨L, hL⟩
      have hpts : L.1 = normalizedLinePts wSub.1 ρ := by
        rw [← congrArg (fun x ↦ x.1.1) hLEq, normalizedLineEquiv_pts]
      refine ⟨wSub.2, ρ, hρ, ?_⟩
      simpa only [hpts, Complex.norm_natCast] using hsum
    · have haff₁ : ϑ₁ ∈ affineChartDirections n 𝔽 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
      have haff₂ : ϑ₂ ∈ affineChartDirections n 𝔽 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
      simp only [haff₁, haff₂, ↓reduceDIte] at hEq
      have hSubEq : (affineChartEquiv n 𝔽).symm ⟨ϑ₁, haff₁⟩ =
          (affineChartEquiv n 𝔽).symm ⟨ϑ₂, haff₂⟩ := Subtype.ext hEq
      exact congrArg Subtype.val ((affineChartEquiv n 𝔽).symm.injective hSubEq)
  have hRich_half :
      ((q : ℝ) ^ (2 * n)) / 2 ≤ ((weightedNormalizedRichVectors ν_cov lam).card : ℝ) :=
    hCov.trans (Nat.cast_le.mpr hCov_le_rich)
  have hLower := hWPosProp ν_cov hlam1 hlamq hRich_half
  have hUpper : (weightedEnergy n ν_cov : ℝ) ≤
      (2 : ℝ) ^ (2 * n) * (6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ)) * (weightedEnergy n ν : ℝ) := by
    have hE_real : (weightedEnergy n ν_cov : ℝ) ≤
        (2 : ℝ) ^ (2 * n) * (J : ℝ) * (weightedEnergy n ν : ℝ) := by exact_mod_cast hEnergy_le
    refine hE_real.trans ?_
    rw [mul_assoc, mul_assoc]
    gcongr
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΩ_pos : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
  have hlam_pow_pos : 0 < lam ^ (2 * n) := by positivity
  have hq_split : (q : ℝ) ^ (2 * n) = (q : ℝ) * (q : ℝ) ^ (2 * n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by lia)]
  have hComb : c_w * (q : ℝ) * lam ^ (2 * n) * (Ω.card : ℝ) ≤
      6 * (2 : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n) * (weightedEnergy n ν : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (hLower.trans hUpper) hΩ_pos.le
    have h2 : (2 : ℝ) ^ (2 * n) * (6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ)) *
        (weightedEnergy n ν : ℝ) * (Ω.card : ℝ) =
        6 * (2 : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n) * (weightedEnergy n ν : ℝ) := by
      have hdiv : 6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ) * (Ω.card : ℝ) =
          6 * (q : ℝ) ^ (2 * n) := div_mul_cancel₀ _ hΩ_pos.ne'
      calc
        (2 : ℝ) ^ (2 * n) * (6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ)) *
            (weightedEnergy n ν : ℝ) * (Ω.card : ℝ)
          = (2 : ℝ) ^ (2 * n) * (6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ) * (Ω.card : ℝ)) *
              (weightedEnergy n ν : ℝ) := by ring
        _ = 6 * (2 : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n) * (weightedEnergy n ν : ℝ) := by
            rw [hdiv]; ring
    rwa [h2] at h1
  have hCancelQ : c_w * lam ^ (2 * n) * (Ω.card : ℝ) ≤
      6 * (2 : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n - 1) * (weightedEnergy n ν : ℝ) := by
    rw [hq_split] at hComb
    refine le_of_mul_le_mul_left ?_ hq_pos
    linarith
  rw [rpow_neg_2n_eq_inv_pow (by linarith)]
  have hGoalEq : C_n * (q : ℝ) ^ (2 * n - 1) * (lam ^ (2 * n))⁻¹ * (weightedEnergy n ν : ℝ) =
      6 * (2 : ℝ) ^ (2 * n) * (q : ℝ) ^ (2 * n - 1) * (weightedEnergy n ν : ℝ) /
        (c_w * lam ^ (2 * n)) := by
    dsimp only [C_n]
    field_simp [hcw_pos.ne', hlam_pow_pos.ne']
  rw [hGoalEq, le_div_iff₀ (mul_pos hcw_pos hlam_pow_pos)]
  linarith

/-- Function-valued weak-type $\ell^{2n}$ level-set bound: for $n \ge 2$, every
$F : \mathbb{H}_n(\mathbb{F}) \to \mathbb{C}$ and $\lambda > 0$ satisfy
$|\{\vartheta \in \mathcal{D}_n : \mathcal{M}^{\mathrm{rd}} F(\vartheta) \ge \lambda\}| \le
C_n |\mathbb{F}|^{2n-1} \lambda^{-2n} \|F\|_{\ell^{2n}}^{2n}$. -/
theorem function_level_set_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ C_n : ℝ, 0 < C_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (F : HeisenbergN n 𝔽 → ℂ) {lam : ℝ},
        0 < lam →
          ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
            lam ≤ refinedMaximalOp F ϑ).card : ℝ) ≤
            C_n * (Fintype.card 𝔽 : ℝ) ^ (2 * n - 1) * lam ^ (-(2 * (n : ℝ))) *
              ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
  obtain ⟨C_int, hC_int, hIntBound⟩ := integer_weighted_level_bound hn
  set C_n : ℝ := C_int * (2 : ℝ) ^ (2 * n)
  refine ⟨C_n, by positivity, fun {𝔽} _ _ F {lam} hlam ↦ ?_⟩
  set q : ℕ := Fintype.card 𝔽
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq_pos : 0 < (q : ℝ) := by positivity
  let ν_lam : HeisenbergN n 𝔽 → ℕ := fun p ↦ ⌊2 * (q : ℝ) * ‖F p‖ / lam⌋₊
  have hSub : (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ lam ≤ refinedMaximalOp F ϑ) ⊆
      (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
        (q : ℝ) ≤ refinedMaximalOp (fun p ↦ (ν_lam p : ℂ)) ϑ) := by
    intro ϑ hϑ
    have hF_lam : lam ≤ refinedMaximalOp F ϑ := (Finset.mem_filter.mp hϑ).2
    obtain ⟨L, hDir, hSumF⟩ := le_refinedMaximalOp_iff.mp hF_lam
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ϑ, le_refinedMaximalOp_iff.mpr ⟨L, hDir, ?_⟩⟩
    have hpt_ge : ∀ p ∈ L.1, 2 * (q : ℝ) * ‖F p‖ / lam - 1 ≤ ‖(ν_lam p : ℂ)‖ := fun p _ ↦ by
      rw [Complex.norm_natCast]
      have hlt := Nat.lt_floor_add_one (2 * (q : ℝ) * ‖F p‖ / lam)
      dsimp only [ν_lam]; linarith
    have hsum_ge := Finset.sum_le_sum hpt_ge
    have hLHS_eq : ∑ p ∈ L.1, (2 * (q : ℝ) * ‖F p‖ / lam - 1) =
        (2 * (q : ℝ) / lam) * (∑ p ∈ L.1, ‖F p‖) - (q : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_horizontalLine L, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h2q : (q : ℝ) ≤ (2 * (q : ℝ) / lam) * (∑ p ∈ L.1, ‖F p‖) - (q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hSumF (by positivity : 0 ≤ 2 * (q : ℝ) / lam)
      rw [div_mul_cancel₀ _ hlam.ne'] at hmul
      linarith
    exact (h2q.trans_eq hLHS_eq.symm).trans hsum_ge
  have hCard_le : ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
      lam ≤ refinedMaximalOp F ϑ).card : ℝ) ≤
      C_int * (q : ℝ) ^ (2 * n - 1) * (q : ℝ) ^ (-(2 * (n : ℝ))) *
        (weightedEnergy n ν_lam : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (hIntBound ν_lam hq1 le_rfl)
  have hEnergy_le : (weightedEnergy n ν_lam : ℝ) ≤
      (2 * (q : ℝ) / lam) ^ (2 * n) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
    rw [weightedEnergy_def, Nat.cast_sum, piLp_norm_pow_2n (by lia) F, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Nat.cast_pow]
    have hfl : (ν_lam p : ℝ) ≤ 2 * (q : ℝ) * ‖F p‖ / lam := Nat.floor_le (by positivity)
    calc
      (ν_lam p : ℝ) ^ (2 * n)
        ≤ (2 * (q : ℝ) * ‖F p‖ / lam) ^ (2 * n) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hfl (2 * n)
      _ = (2 * (q : ℝ) / lam) ^ (2 * n) * ‖F p‖ ^ (2 * n) := by
          rw [← mul_pow]; congr 1; ring
  refine hCard_le.trans ?_
  calc
    C_int * (q : ℝ) ^ (2 * n - 1) * (q : ℝ) ^ (-(2 * (n : ℝ))) * (weightedEnergy n ν_lam : ℝ)
      ≤ C_int * (q : ℝ) ^ (2 * n - 1) * (q : ℝ) ^ (-(2 * (n : ℝ))) *
          ((2 * (q : ℝ) / lam) ^ (2 * n) * ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n)) := by
        gcongr
    _ = C_n * (q : ℝ) ^ (2 * n - 1) * lam ^ (-(2 * (n : ℝ))) *
          ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
        rw [rpow_neg_2n_eq_inv_pow hq_pos.le, rpow_neg_2n_eq_inv_pow hlam.le, div_pow, mul_pow]
        dsimp only [C_n]
        have hq_pow_ne : (q : ℝ) ^ (2 * n) ≠ 0 := (pow_pos hq_pos (2 * n)).ne'
        field_simp [hq_pow_ne, (pow_pos hlam (2 * n)).ne']

/-- Sharpness of the exponent $2n - 1$ in the function-valued maximal level-set estimate over
odd-cardinality finite fields. -/
theorem function_level_set_exponent_sharp {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : b < 2 * (n : ℝ) - 1) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], Odd (Fintype.card 𝔽) →
        ∀ (F : HeisenbergN n 𝔽 → ℂ) {lam : ℝ}, 0 < lam →
          ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
            lam ≤ refinedMaximalOp F ϑ).card : ℝ) ≤
            C * (Fintype.card 𝔽 : ℝ) ^ b * lam ^ (-(2 * (n : ℝ))) *
              ‖WithLp.toLp (2 * n : ℝ≥0∞) F‖ ^ (2 * n) := by
  rintro ⟨C, hC, hBound⟩
  set δ : ℝ := 2 * (n : ℝ) - 1 - b
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨p, hp_prime, hp_odd, hC_lt⟩ := exists_odd_prime_rpow_gt hC hδ
  let : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hOddField : Odd (Fintype.card (ZMod p)) := by rwa [hcard]
  let p₀ : HeisenbergN n (ZMod p) := 1
  have hEst := hBound (ZMod p) hOddField (charFun {p₀}) zero_lt_one
  have hFilterEq : (Finset.univ.filter fun ϑ : RefinedDirection n (ZMod p) ↦
      (1 : ℝ) ≤ refinedMaximalOp (charFun {p₀}) ϑ) = richDirections {p₀} 1 := by
    ext ϑ; simp [mem_richDirections_iff]
  have hNormEq : ‖WithLp.toLp (2 * n : ℝ≥0∞) (charFun {p₀})‖ ^ (2 * n) = 1 := by
    rw [piLp_norm_pow_2n hn, Finset.sum_eq_single p₀]
    · rw [norm_charFun_of_mem (Finset.mem_singleton_self p₀), one_pow]
    · intro q _ hne
      rw [norm_charFun_of_notMem (Finset.notMem_singleton.mpr hne),
        zero_pow (by lia : 2 * n ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
  rw [hFilterEq, card_richDirections_singleton p₀ zero_lt_one le_rfl, hNormEq, Real.one_rpow,
    mul_one, mul_one, hcard] at hEst
  have hLowerNat : p ^ (2 * n - 1) ≤ Fintype.card (ℙ (ZMod p) (HorizontalSpace n (ZMod p))) := by
    simpa only [hcard] using pow_le_card_spatialDirections (𝔽 := ZMod p) hn
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hexp_eq : ((2 * n - 1 : ℕ) : ℝ) = δ + b := by
    have h2n : 1 ≤ 2 * n := by lia
    rw [Nat.cast_sub h2n]; push_cast; dsimp [δ]; ring
  have hPowSplit : ((p ^ (2 * n - 1) : ℕ) : ℝ) = (p : ℝ) ^ δ * (p : ℝ) ^ b := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, hexp_eq, Real.rpow_add hp_pos]
  have hIneq : (p : ℝ) ^ δ * (p : ℝ) ^ b ≤ C * (p : ℝ) ^ b :=
    hPowSplit ▸ (Nat.cast_le.mpr hLowerNat).trans hEst
  have hLe : (p : ℝ) ^ δ ≤ C := le_of_mul_le_mul_right hIneq (Real.rpow_pos_of_pos hp_pos b)
  linarith

/-- Uniform weak-type $(2n, 2n)$ distributional estimate for selector operators $T_{\mathcal{S}}$,
formatted in the exact quotient-power shape required for Marcinkiewicz real interpolation. -/
theorem selectorOp_level_set_estimate {n : ℕ} (hn : 2 ≤ n) :
    ∃ M_n : ℝ, 0 < M_n ∧
      ∀ {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (𝒮 : Selector n 𝔽)
        (f : HeisenbergN n 𝔽 → ℂ) {lam : ℝ}, 0 < lam →
          ((Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦
            lam ≤ ‖selectorOp 𝒮 f ϑ‖).card : ℝ) ≤
            (M_n * (Fintype.card 𝔽 : ℝ) ^ ((2 * (n : ℝ) - 1) / (2 * (n : ℝ))) *
              ‖WithLp.toLp (2 * n : ℝ≥0∞) f‖ / lam) ^ (2 * (n : ℝ)) := by
  obtain ⟨C_n, hC_pos, hFunc⟩ := function_level_set_estimate hn
  set r : ℝ := 2 * (n : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  set M_n : ℝ := C_n ^ (1 / r)
  refine ⟨M_n, Real.rpow_pos_of_pos hC_pos _, fun {𝔽} _ _ 𝒮 f {lam} hlam ↦ ?_⟩
  let : Fact (1 ≤ (2 * n : ℝ≥0∞)) := ⟨by exact_mod_cast (by lia : 1 ≤ 2 * n)⟩
  have hSub : (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ lam ≤ ‖selectorOp 𝒮 f ϑ‖) ⊆
      (Finset.univ.filter fun ϑ : RefinedDirection n 𝔽 ↦ lam ≤ refinedMaximalOp f ϑ) :=
    fun ϑ hϑ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ϑ,
      ((Finset.mem_filter.mp hϑ).2).trans (norm_selectorOp_le_refinedMaximalOp 𝒮 f ϑ)⟩
  have hEst := (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (hFunc f hlam)
  refine hEst.trans_eq ?_
  set q : ℝ := (Fintype.card 𝔽 : ℝ)
  have hq_nn : 0 ≤ q := Nat.cast_nonneg _
  have hnorm_nn : 0 ≤ ‖WithLp.toLp (2 * n : ℝ≥0∞) f‖ := norm_nonneg _
  have hM_nn : 0 ≤ M_n := by positivity
  have hqr_nn : 0 ≤ q ^ ((r - 1) / r) := Real.rpow_nonneg hq_nn _
  rw [Real.div_rpow (by positivity) hlam.le, Real.mul_rpow (by positivity) hnorm_nn,
    Real.mul_rpow hM_nn hqr_nn]
  have hMr : M_n ^ r = C_n := by
    dsimp [M_n]
    rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hqr : (q ^ ((r - 1) / r)) ^ r = q ^ (2 * n - 1) := by
    have hr1 : r - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
      have h2n : 1 ≤ 2 * n := by lia
      rw [Nat.cast_sub h2n]; push_cast; rfl
    rw [← Real.rpow_mul hq_nn, div_mul_cancel₀ _ hr_pos.ne', hr1, Real.rpow_natCast]
  have hfr : ‖WithLp.toLp (2 * n : ℝ≥0∞) f‖ ^ r = ‖WithLp.toLp (2 * n : ℝ≥0∞) f‖ ^ (2 * n) := by
    have hrcast : r = ((2 * n : ℕ) : ℝ) := by dsimp [r]; push_cast; rfl
    rw [hrcast, Real.rpow_natCast]
  rw [hMr, hqr, hfr, Real.rpow_neg hlam.le, div_eq_mul_inv]
  ring

end Papers.arxiv_2608_14059
