module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_25457.Constants

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Papers.arxiv_2609_25457.PatternDensity

/-!
# Appendix B: Comments on Jiang's Preprint

Formalizes the mathematical identities, asymptotic incompatibilities, and explicit arithmetic
counterexamples from Appendix B (`\label{app:jiang}`, lines 4896–5186) of Francesco Cellarosi,
*Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Existence and difference identities for 1D run and gap densities (Subsection A)**:
  `hasLatDensity_runSet`, `hasLatDensity_gapAtLeastSet`, `hasLatDensity_gapExactSet`,
  `gapAtLeastDensity_eq_runDensity_sub`, `gapExactDensity_eq_gapAtLeastDensity_sub`,
  `gapExactDensity_eq_second_diff_runDensity`, `runDensity_antitone`.
- **Asymptotic profiles and Subsection A refutations**:
  `jiangLinearCoeff`, `jiangLinearCoeff_eq_upsilonHat_div_zeta`, `jiangMainTerm`,
  `neg_log_of_adjacent_ratio_bound`, `not_both_runAsymptotic_and_adjacentRatio`,
  `log_ratio_eq_sub_mainTerm_sub_err`, `jiangMainTerm_diff_isBigO_log_log`,
  `exists_isLittleO_not_diff_isBigO_log_log`,
  `exists_seq_runAsymptotic_not_corrected_adjacentRatio`.
- **Product-bound refutation and valid divisibility/CRT bounds (Subsection B)**:
  `smallPrimePowProd`, `uncoveredPositions`, `SatisfiesJiangCongruences`,
  `jiang_product_bound_counterexample`, `not_jiang_product_bound`,
  `prod_pow_dvd_prod_add`, `prod_add_le_pow_card`, `prod_pow_le_pow_card`,
  `ncard_assigned_congruences_le`.
- **Covering moduli and first representative in a covering class (Subsection C)**:
  `IsCoveringSystem`, `coveringModulus`, `coveringSystem_mem_runSet`,
  `coveringSystem_exists_unique_rep`, `counterexample_crt_iff`,
  `counterexample_crt_least_pos`, `exists_coveringSystem_large_modulus_small_rep`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:jiang-run-density-definition}`–`\label{eq:jiang-linear-coefficient}`:
  `hasLatDensity_runSet`, `hasLatDensity_gapExactSet`, `jiangLinearCoeff`,
  `jiangLinearCoeff_eq_upsilonHat_div_zeta`.
- Subsection A (`\label{eq:jiang-second-difference}`–`\label{eq:jiang-ratio-remainder}`):
  `gapAtLeastDensity_eq_runDensity_sub`, `gapExactDensity_eq_second_diff_runDensity`,
  `neg_log_of_adjacent_ratio_bound`, `not_both_runAsymptotic_and_adjacentRatio`,
  `jiangMainTerm`, `log_ratio_eq_sub_mainTerm_sub_err`, `jiangMainTerm_diff_isBigO_log_log`,
  `exists_isLittleO_not_diff_isBigO_log_log`,
  `exists_seq_runAsymptotic_not_corrected_adjacentRatio`.
- Subsection B (`\label{eq:jiang-assigned-congruences}`–`\label{eq:jiang-congruence-count-error}`):
  `smallPrimePowProd`, `uncoveredPositions`, `SatisfiesJiangCongruences`,
  `jiang_product_bound_counterexample`, `not_jiang_product_bound`,
  `prod_pow_dvd_prod_add`, `prod_add_le_pow_card`, `ncard_assigned_congruences_le`.
- Subsection C (`\label{eq:jiang-crt-representative}`–`\label{eq:jiang-counterexample-crt-system}`):
  `IsCoveringSystem`, `coveringModulus`, `coveringSystem_mem_runSet`,
  `coveringSystem_exists_unique_rep`, `counterexample_crt_iff`,
  `counterexample_crt_least_pos`, `exists_coveringSystem_large_modulus_small_rep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset Asymptotics
open scoped Function Topology

/-! ### Existence and exact difference identities for 1D run and gap densities -/

section OneDimDensityIdentities

private def embed1 (a : ℤ) : Fin 1 → ℤ := fun _ ↦ a

private lemma embed1_injective : Function.Injective embed1 := fun _ _ h ↦ congrFun h 0

private lemma embed1_add (a b : ℤ) : embed1 a + embed1 b = (fun _ : Fin 1 ↦ a + b) := by
  ext i; simp [embed1]

private lemma eq_embed1 (x : Fin 1 → ℤ) : x = embed1 (x 0) := by
  ext i; fin_cases i; rfl

private lemma embed1_runSet_eq_patternSet (r k : ℕ) :
    embed1 '' runSet r k =
      patternSet 1 r ∅ ((Finset.Icc 1 k).image (fun j : ℕ ↦ embed1 (j : ℤ))) := by
  ext x
  simp only [Set.mem_image, mem_runSet_iff, mem_patternSet_iff, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and, Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨a, ha, hx⟩ _ ⟨j, ⟨hj1, hjk⟩, hy⟩ ↦ by
      rw [← hx, ← hy, embed1_add]; exact ha j hj1 hjk,
    fun hx ↦ ⟨x 0, fun j hj1 hjk ↦ ?_, (eq_embed1 x).symm⟩⟩
  have hmem := hx (embed1 (j : ℤ)) ⟨j, ⟨hj1, hjk⟩, rfl⟩
  rwa [eq_embed1 x, embed1_add] at hmem

private lemma embed1_gapAtLeastSet_eq_patternSet (r g : ℕ) :
    embed1 '' gapAtLeastSet r g =
      patternSet 1 r {0} ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ))) := by
  ext x
  simp only [Set.mem_image, mem_gapAtLeastSet_iff, mem_patternSet_iff, Finset.mem_singleton,
    forall_eq, add_zero, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨a, ⟨ha0, hamid⟩, hx⟩ ↦ ⟨hx ▸ ha0, fun _ ⟨j, ⟨hj1, hjg⟩, hy⟩ ↦ by
      rw [← hx, ← hy, embed1_add]; exact hamid j hj1 hjg⟩,
    fun ⟨hx0, hxmid⟩ ↦ ⟨x 0, ⟨eq_embed1 x ▸ hx0, fun j hj1 hjg ↦ ?_⟩, (eq_embed1 x).symm⟩⟩
  have hmem := hxmid (embed1 (j : ℤ)) ⟨j, ⟨hj1, hjg⟩, rfl⟩
  rwa [eq_embed1 x, embed1_add] at hmem

private lemma embed1_gapExactSet_eq_patternSet (r g : ℕ) :
    embed1 '' gapExactSet r g =
      patternSet 1 r {0, embed1 (g : ℤ)}
        ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ))) := by
  ext x
  simp only [Set.mem_image, mem_gapExactSet_iff, mem_patternSet_iff, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, add_zero, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨a, ⟨ha0, hag, hamid⟩, hx⟩ ↦
      ⟨⟨hx ▸ ha0, by rw [← hx, embed1_add]; exact hag⟩,
        fun _ ⟨j, ⟨hj1, hjg⟩, hy⟩ ↦ by rw [← hx, ← hy, embed1_add]; exact hamid j hj1 hjg⟩,
    fun ⟨⟨hx0, hxg⟩, hxmid⟩ ↦
      ⟨x 0, ⟨eq_embed1 x ▸ hx0, by rwa [eq_embed1 x, embed1_add] at hxg, fun j hj1 hjg ↦ ?_⟩,
        (eq_embed1 x).symm⟩⟩
  have hmem := hxmid (embed1 (j : ℤ)) ⟨j, ⟨hj1, hjg⟩, rfl⟩
  rwa [eq_embed1 x, embed1_add] at hmem

/-- For $r \ge 2$ and every $k \in \mathbb{N}$, the run set has a symmetric-box lattice density
equal to $\Delta_k^{(r)}$. -/
theorem hasLatDensity_runSet {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    HasLatDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' runSet r k) (runDensity r k) := by
  have h := (hasLatDensity_patternSet_and_eq_modelProb (by omega : 1 < 1 * r) ∅
    ((Finset.Icc 1 k).image (fun j : ℕ ↦ embed1 (j : ℤ)))).1
  rw [← embed1_runSet_eq_patternSet] at h
  change HasLatDensity 1 (embed1 '' runSet r k) (latDensity 1 (embed1 '' runSet r k))
  rwa [h.latDensity_eq]

/-- For $r \ge 2$ and every $g \in \mathbb{N}$, the at-least-gap set has a symmetric-box lattice
density equal to $D_r^{\ge}(g)$. -/
theorem hasLatDensity_gapAtLeastSet {r : ℕ} (hr : 2 ≤ r) (g : ℕ) :
    HasLatDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' gapAtLeastSet r g)
      (gapAtLeastDensity r g) := by
  have h := (hasLatDensity_patternSet_and_eq_modelProb (by omega : 1 < 1 * r) {0}
    ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ)))).1
  rw [← embed1_gapAtLeastSet_eq_patternSet] at h
  change HasLatDensity 1 (embed1 '' gapAtLeastSet r g) (latDensity 1 (embed1 '' gapAtLeastSet r g))
  rwa [h.latDensity_eq]

/-- For $r \ge 2$ and every $g \in \mathbb{N}$, the exact-gap set has a symmetric-box lattice
density equal to $D_r(g)$. -/
theorem hasLatDensity_gapExactSet {r : ℕ} (hr : 2 ≤ r) (g : ℕ) :
    HasLatDensity 1 ((fun a : ℤ ↦ fun _ : Fin 1 ↦ a) '' gapExactSet r g)
      (gapExactDensity r g) := by
  have h := (hasLatDensity_patternSet_and_eq_modelProb (by omega : 1 < 1 * r)
    {0, embed1 (g : ℤ)} ((Finset.Ico 1 g).image (fun j : ℕ ↦ embed1 (j : ℤ)))).1
  rw [← embed1_gapExactSet_eq_patternSet] at h
  change HasLatDensity 1 (embed1 '' gapExactSet r g) (latDensity 1 (embed1 '' gapExactSet r g))
  rwa [h.latDensity_eq]

/-- First-difference identity $D_r^{\ge}(k + 1) = \Delta_k^{(r)} - \Delta_{k+1}^{(r)}$ for
$r \ge 2$. -/
theorem gapAtLeastDensity_eq_runDensity_sub {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    gapAtLeastDensity r (k + 1) = runDensity r k - runDensity r (k + 1) := by
  have hrun_k := hasLatDensity_runSet hr k
  have hrun_k1 := hasLatDensity_runSet hr (k + 1)
  have hgap := hasLatDensity_gapAtLeastSet hr (k + 1)
  have hshift : HasLatDensity 1
      (embed1 '' ((fun b : ℤ ↦ b + 1) '' runSet r (k + 1))) (runDensity r (k + 1)) := by
    have heq : embed1 '' ((fun b : ℤ ↦ b + 1) '' runSet r (k + 1)) =
        (fun x : Fin 1 → ℤ ↦ (fun _ ↦ (1 : ℤ)) + x) '' (embed1 '' runSet r (k + 1)) := by
      ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨embed1 b, ⟨b, hb, rfl⟩, by ext i; simp [embed1, add_comm]⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b + 1, ⟨b, hb, rfl⟩, by ext i; simp [embed1, add_comm]⟩
    rw [heq]; exact hrun_k1.translate (fun _ ↦ 1)
  have hdisj : Disjoint (embed1 '' gapAtLeastSet r (k + 1))
      (embed1 '' ((fun b : ℤ ↦ b + 1) '' runSet r (k + 1))) :=
    Set.disjoint_image_of_injective embed1_injective (disjoint_gapAtLeastSet_image_runSet r k)
  have hunion : embed1 '' runSet r k =
      embed1 '' gapAtLeastSet r (k + 1) ∪ embed1 '' ((fun b : ℤ ↦ b + 1) '' runSet r (k + 1)) := by
    rw [← Set.image_union, ← runSet_eq_union_gapAtLeastSet]
  have hsum : HasLatDensity 1 (embed1 '' runSet r k)
      (gapAtLeastDensity r (k + 1) + runDensity r (k + 1)) := by
    rw [hunion]; exact hgap.union_disjoint hdisj hshift
  linarith [hrun_k.unique hsum]

/-- Monotonicity $\Delta_{k+1}^{(r)} \le \Delta_k^{(r)}$ for $r \ge 2$. -/
theorem runDensity_antitone {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    runDensity r (k + 1) ≤ runDensity r k := by
  linarith [(hasLatDensity_gapAtLeastSet hr (k + 1)).nonneg,
    gapAtLeastDensity_eq_runDensity_sub hr k]

/-- Exact-gap first-difference identity $D_r(g) = D_r^{\ge}(g) - D_r^{\ge}(g + 1)$ for
$r \ge 2$ and $g \ge 1$. -/
theorem gapExactDensity_eq_gapAtLeastDensity_sub {r g : ℕ} (hr : 2 ≤ r) (hg : 1 ≤ g) :
    gapExactDensity r g = gapAtLeastDensity r g - gapAtLeastDensity r (g + 1) := by
  have hsub : gapAtLeastSet r (g + 1) ⊆ gapAtLeastSet r g := fun a ha ↦
    ⟨ha.1, fun j hj1 hjg ↦ ha.2 j hj1 (Nat.lt_succ_of_lt hjg)⟩
  have hsdiff : embed1 '' gapExactSet r g =
      embed1 '' gapAtLeastSet r g \ embed1 '' gapAtLeastSet r (g + 1) := by
    rw [gapExactSet_eq_sdiff hg, Set.image_sdiff embed1_injective]
  have hdiff : HasLatDensity 1 (embed1 '' gapExactSet r g)
      (gapAtLeastDensity r g - gapAtLeastDensity r (g + 1)) := by
    rw [hsdiff]
    exact (hasLatDensity_gapAtLeastSet hr g).sdiff (Set.image_mono hsub)
      (hasLatDensity_gapAtLeastSet hr (g + 1))
  exact (hasLatDensity_gapExactSet hr g).unique hdiff

/-- Jiang's valid second-difference identity (`eq:jiang-second-difference`):
$D_r(k + 1) = \Delta_k^{(r)} - 2 \Delta_{k+1}^{(r)} + \Delta_{k+2}^{(r)}$ for $r \ge 2$. -/
theorem gapExactDensity_eq_second_diff_runDensity {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    gapExactDensity r (k + 1) =
      runDensity r k - 2 * runDensity r (k + 1) + runDensity r (k + 2) := by
  rw [gapExactDensity_eq_gapAtLeastDensity_sub hr (Nat.succ_pos k),
    gapAtLeastDensity_eq_runDensity_sub hr k, gapAtLeastDensity_eq_runDensity_sub hr (k + 1)]
  ring

end OneDimDensityIdentities

/-! ### Subsection A: Asymptotic incompatibilities in the run-to-gap passage -/

section SubsectionA

/-- Jiang's linear coefficient (`eq:jiang-linear-coefficient`):
$C_r = \zeta(r)^{-1} \bigl((r - 1) \log \zeta(r) + r - 1 + r \log \frac{\pi}{r \sin(\pi/r)}\bigr)$.
-/
noncomputable def jiangLinearCoeff (r : ℕ) : ℝ :=
  (zetaReal (r : ℝ))⁻¹ * (((r : ℝ) - 1) * Real.log (zetaReal (r : ℝ)) + ((r : ℝ) - 1) +
    (r : ℝ) * Real.log (Real.pi / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ)))))

theorem jiangLinearCoeff_def (r : ℕ) : jiangLinearCoeff r =
    (zetaReal (r : ℝ))⁻¹ * (((r : ℝ) - 1) * Real.log (zetaReal (r : ℝ)) + ((r : ℝ) - 1) +
      (r : ℝ) * Real.log (Real.pi / ((r : ℝ) * Real.sin (Real.pi / (r : ℝ))))) := by rfl

/-- The linear coefficient $C_r$ equals $\widehat{\Upsilon}_r / \zeta(r)$. -/
theorem jiangLinearCoeff_eq_upsilonHat_div_zeta (r : ℕ) :
    jiangLinearCoeff r = upsilonHat r / zetaReal (r : ℝ) := by
  rw [jiangLinearCoeff_def, upsilonHat_def, div_eq_inv_mul]; ring

/-- Jiang's explicit main term (`eq:jiang-explicit-main-term`):
$F_r(k) = (r - 1) \zeta(r)^{-1} k \log k + r \zeta(r)^{-1} k \log\log k - C_r k$. -/
noncomputable def jiangMainTerm (r k : ℕ) : ℝ :=
  ((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹ * (k : ℝ) * Real.log (k : ℝ) +
    (r : ℝ) * (zetaReal (r : ℝ))⁻¹ * (k : ℝ) * Real.log (Real.log (k : ℝ)) -
    jiangLinearCoeff r * (k : ℝ)

theorem jiangMainTerm_def (r k : ℕ) : jiangMainTerm r k =
    ((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹ * (k : ℝ) * Real.log (k : ℝ) +
      (r : ℝ) * (zetaReal (r : ℝ))⁻¹ * (k : ℝ) * Real.log (Real.log (k : ℝ)) -
      jiangLinearCoeff r * (k : ℝ) := by rfl

private lemma step_n_log_n_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) -
      (n : ℝ) * Real.log (n : ℝ) ∧
    ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ≤
      Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hdiv : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) -
      Real.log (n : ℝ) = ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, Real.log_div hn1_pos.ne' hn_pos.ne']; ring
  have hlog_nn : 0 ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
    Real.log_nonneg ((one_le_div hn_pos).mpr (by linarith))
  have hlog_le : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have h2 : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
    linarith
  have hmul_le : ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hn1_pos.le
    have h2 : ((n : ℝ) + 1) * (1 / (n : ℝ)) = 1 + 1 / (n : ℝ) := by field_simp
    have h3 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    linarith
  exact ⟨by linarith [mul_nonneg hn1_pos.le hlog_nn], by linarith⟩

private lemma sum_log_bounds {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) - (k₀ : ℝ) * Real.log (k₀ : ℝ) - 2 * (k : ℝ) ≤
      ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ) ∧
    ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ) ≤
      (k : ℝ) * Real.log (k : ℝ) - (k₀ : ℝ) * Real.log (k₀ : ℝ) := by
  have htelesc : ∑ j ∈ Finset.Ico k₀ k,
      (((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) - (j : ℝ) * Real.log (j : ℝ)) =
      (k : ℝ) * Real.log (k : ℝ) - (k₀ : ℝ) * Real.log (k₀ : ℝ) :=
    Finset.sum_Ico_sub (fun j ↦ (j : ℝ) * Real.log (j : ℝ)) hk
  have hupper : ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ) ≤
      (k : ℝ) * Real.log (k : ℝ) - (k₀ : ℝ) * Real.log (k₀ : ℝ) :=
    htelesc ▸ Finset.sum_le_sum fun j hj ↦
      (step_n_log_n_bounds (hk₀.trans (Finset.mem_Ico.mp hj).1)).1
  have hlower : (k : ℝ) * Real.log (k : ℝ) - (k₀ : ℝ) * Real.log (k₀ : ℝ) ≤
      ∑ j ∈ Finset.Ico k₀ k, (Real.log (j : ℝ) + 2) :=
    htelesc ▸ Finset.sum_le_sum fun j hj ↦
      (step_n_log_n_bounds (hk₀.trans (Finset.mem_Ico.mp hj).1)).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hlower
  have hsub_le : ((k - k₀ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k k₀
  exact ⟨by linarith, hupper⟩

private lemma one_le_log_of_ge_three {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log (k : ℝ) := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he.le.trans hk3)

private lemma one_le_log_log_of_ge_27 {k : ℕ} (hk : 27 ≤ k) :
    1 ≤ Real.log (Real.log (k : ℝ)) := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h27 : Real.exp (Real.exp 1) < 27 := by
    have hlt := Real.exp_lt_exp.mpr he
    have hp := Real.exp_pos 1
    have hsq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith
    nlinarith
  have hlog : Real.exp 1 ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) (h27.le.trans (by exact_mod_cast hk))
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hlog

private lemma log_log_mono {j k : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k) :
    Real.log (Real.log (j : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
  Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_log_of_ge_three hj))
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast hjk))

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Telescoping consequence of Jiang's adjacent-ratio claim (`eq:jiang-ratio-telescoping`):
if $u_k > 0$ eventually and $\log(u_{k+1}/u_k) = -c \log k + O(\log\log k)$, then
$-\log u_k = c k \log k + O(k \log\log k)$. -/
theorem neg_log_of_adjacent_ratio_bound {u : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ᶠ k in atTop, 0 < u k)
    (hratio : (fun k : ℕ ↦ Real.log (u (k + 1) / u k) + c * Real.log (k : ℝ))
      =O[atTop] (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)))) :
    (fun k : ℕ ↦ -Real.log (u k) - c * (k : ℝ) * Real.log (k : ℝ))
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) * Real.log (Real.log (k : ℝ))) := by
  rw [Asymptotics.isBigO_iff] at hratio ⊢
  obtain ⟨C, hC⟩ := hratio
  rw [eventually_atTop] at hpos hC
  obtain ⟨N₁, hN₁⟩ := hpos
  obtain ⟨N₂, hN₂⟩ := hC
  let k₀ : ℕ := max 27 (max N₁ N₂)
  have hk₀_27 : 27 ≤ k₀ := le_max_left _ _
  have hk₀_N₁ : N₁ ≤ k₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hk₀_N₂ : N₂ ≤ k₀ := (le_max_right _ _).trans (le_max_right _ _)
  let C₀ : ℝ := max C 0
  let B : ℝ := |Real.log (u k₀)| + |c| * ((k₀ : ℝ) * Real.log (k₀ : ℝ))
  refine ⟨C₀ + 2 * |c| + B, eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
  have hlog_step : ∀ j ∈ Finset.Ico k₀ k,
      Real.log (u (j + 1) / u j) = Real.log (u (j + 1)) - Real.log (u j) := fun j hj ↦
    Real.log_div (hN₁ (j + 1) (by have := (Finset.mem_Ico.mp hj).1; omega)).ne'
      (hN₁ j (by have := (Finset.mem_Ico.mp hj).1; omega)).ne'
  have htelesc_u : ∑ j ∈ Finset.Ico k₀ k, Real.log (u (j + 1) / u j) =
      Real.log (u k) - Real.log (u k₀) := by
    rw [Finset.sum_congr rfl hlog_step, Finset.sum_Ico_sub (fun j ↦ Real.log (u j)) hk]
  have hsum_err : |Real.log (u k) - Real.log (u k₀) + c * ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)| ≤
      C₀ * ((k : ℝ) * Real.log (Real.log (k : ℝ))) := by
    have hsplit : Real.log (u k) - Real.log (u k₀) + c * ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ) =
        ∑ j ∈ Finset.Ico k₀ k, (Real.log (u (j + 1) / u j) + c * Real.log (j : ℝ)) := by
      rw [Finset.sum_add_distrib, htelesc_u, ← Finset.mul_sum]
    rw [hsplit]
    calc |∑ j ∈ Finset.Ico k₀ k, (Real.log (u (j + 1) / u j) + c * Real.log (j : ℝ))|
        ≤ ∑ j ∈ Finset.Ico k₀ k, |Real.log (u (j + 1) / u j) + c * Real.log (j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Ico k₀ k, (C₀ * Real.log (Real.log (k : ℝ))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj
          have hbj := hN₂ j (hk₀_N₂.trans hj_ge)
          have hllj_nn : 0 ≤ Real.log (Real.log (j : ℝ)) :=
            zero_le_one.trans (one_le_log_log_of_ge_27 (by omega))
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hllj_nn] at hbj
          exact hbj.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hllj_nn).trans
            (mul_le_mul_of_nonneg_left (log_log_mono (by omega) hj_lt.le) (le_max_right _ _)))
      _ = ((k - k₀ : ℕ) : ℝ) * (C₀ * Real.log (Real.log (k : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (C₀ * Real.log (Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k k₀)
            (mul_nonneg (le_max_right _ _) (zero_le_one.trans (one_le_log_log_of_ge_27 (by omega))))
      _ = C₀ * ((k : ℝ) * Real.log (Real.log (k : ℝ))) := by ring
  obtain ⟨hlog_lo, hlog_hi⟩ := sum_log_bounds (by omega : 1 ≤ k₀) hk
  have hk₀log_nn : 0 ≤ (k₀ : ℝ) * Real.log (k₀ : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_log_of_ge_three (by omega)))
  have hlog_diff : |(∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)) -
      (k : ℝ) * Real.log (k : ℝ)| ≤ (k₀ : ℝ) * Real.log (k₀ : ℝ) + 2 * (k : ℝ) := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hllk : 1 ≤ Real.log (Real.log (k : ℝ)) := one_le_log_log_of_ge_27 (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkll_ge1 : 1 ≤ (k : ℝ) * Real.log (Real.log (k : ℝ)) := by nlinarith
  have hkll_ge_k : (k : ℝ) ≤ (k : ℝ) * Real.log (Real.log (k : ℝ)) := by nlinarith
  have hident : -Real.log (u k) - c * (k : ℝ) * Real.log (k : ℝ) =
      (-(Real.log (u k) - Real.log (u k₀) + c * ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)) -
        Real.log (u k₀)) +
      c * ((∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)) - (k : ℝ) * Real.log (k : ℝ)) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (a := (k : ℝ) * Real.log (Real.log (k : ℝ))) (by linarith), hident]
  have h1 := abs_add_le
    (-(Real.log (u k) - Real.log (u k₀) + c * ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)) -
      Real.log (u k₀))
    (c * ((∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)) - (k : ℝ) * Real.log (k : ℝ)))
  have h2 := abs_sub
    (-(Real.log (u k) - Real.log (u k₀) + c * ∑ j ∈ Finset.Ico k₀ k, Real.log (j : ℝ)))
    (Real.log (u k₀))
  rw [abs_mul] at h1; rw [abs_neg] at h2
  have hB_eq : B = |Real.log (u k₀)| + |c| * ((k₀ : ℝ) * Real.log (k₀ : ℝ)) := rfl
  have hB_nn : 0 ≤ B := by rw [hB_eq]; positivity
  have hc_mul := mul_le_mul_of_nonneg_left hlog_diff (abs_nonneg c)
  nlinarith [abs_nonneg c]

/-- Incompatibility of Jiang's stated run asymptotic (`eq:jiang-run-asymptotic`) and
adjacent-ratio formula (`eq:jiang-adjacent-ratio`): for $r \ge 2$, because $\zeta(r) > 1$,
no eventually positive sequence can satisfy both simultaneously. -/
theorem not_both_runAsymptotic_and_adjacentRatio {r : ℕ} (hr : 2 ≤ r) {u : ℕ → ℝ}
    (hpos : ∀ᶠ k in atTop, 0 < u k)
    (hrun : (fun k : ℕ ↦ -Real.log (u k) - jiangMainTerm r k)
      =o[atTop] (fun k : ℕ ↦ (k : ℝ)))
    (hratio : (fun k : ℕ ↦ Real.log (u (k + 1) / u k) + ((r : ℝ) - 1) * Real.log (k : ℝ))
      =O[atTop] (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)))) : False := by
  have htel := neg_log_of_adjacent_ratio_bound hpos hratio
  have hlim_ratio : Tendsto (fun k : ℕ ↦ (-Real.log (u k)) / ((k : ℝ) * Real.log (k : ℝ)))
      atTop (𝓝 ((r : ℝ) - 1)) := by
    rw [Asymptotics.isBigO_iff] at htel
    obtain ⟨C, hC⟩ := htel
    have hdiff0 : Tendsto
        (fun k : ℕ ↦ (-Real.log (u k)) / ((k : ℝ) * Real.log (k : ℝ)) - ((r : ℝ) - 1))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using tendsto_log_log_div_log_atTop.const_mul (max C 0))
      filter_upwards [hC, eventually_ge_atTop 27] with k hk hk27
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlk_pos : 0 < Real.log (k : ℝ) :=
        lt_of_lt_of_le zero_lt_one (one_le_log_of_ge_three (by omega))
      have hllk_nn : 0 ≤ Real.log (Real.log (k : ℝ)) :=
        zero_le_one.trans (one_le_log_log_of_ge_27 hk27)
      have hden_pos : 0 < (k : ℝ) * Real.log (k : ℝ) := mul_pos hk_pos hlk_pos
      have hrew : (-Real.log (u k)) / ((k : ℝ) * Real.log (k : ℝ)) - ((r : ℝ) - 1) =
          (-Real.log (u k) - ((r : ℝ) - 1) * (k : ℝ) * Real.log (k : ℝ)) /
            ((k : ℝ) * Real.log (k : ℝ)) := by field_simp [hden_pos.ne']
      rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hden_pos]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk_pos.le hllk_nn)] at hk
      calc |-Real.log (u k) - ((r : ℝ) - 1) * (k : ℝ) * Real.log (k : ℝ)| /
              ((k : ℝ) * Real.log (k : ℝ))
          ≤ (max C 0 * ((k : ℝ) * Real.log (Real.log (k : ℝ)))) /
              ((k : ℝ) * Real.log (k : ℝ)) :=
            div_le_div_of_nonneg_right
              (hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg hk_pos.le hllk_nn))) hden_pos.le
        _ = max C 0 * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := by
            field_simp [hk_pos.ne']
    simpa using hdiff0.add_const ((r : ℝ) - 1)
  have hlim_run : Tendsto (fun k : ℕ ↦ (-Real.log (u k)) / ((k : ℝ) * Real.log (k : ℝ)))
      atTop (𝓝 (((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have herr_div : Tendsto
        (fun k : ℕ ↦ (-Real.log (u k) - jiangMainTerm r k) / ((k : ℝ) * Real.log (k : ℝ)))
        atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div] using (hrun.tendsto_div_nhds_zero.mul hinv).congr fun k ↦ by ring
    have hmain_div : Tendsto
        (fun k : ℕ ↦ jiangMainTerm r k / ((k : ℝ) * Real.log (k : ℝ)))
        atTop (𝓝 (((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹)) := by
      have h1 : Tendsto (fun k : ℕ ↦
          ((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹ +
            (r : ℝ) * (zetaReal (r : ℝ))⁻¹ * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) -
            jiangLinearCoeff r * (Real.log (k : ℝ))⁻¹)
          atTop (𝓝 (((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹)) := by
        simpa using (tendsto_const_nhds.add
          (tendsto_log_log_div_log_atTop.const_mul ((r : ℝ) * (zetaReal (r : ℝ))⁻¹))).sub
            (hinv.const_mul (jiangLinearCoeff r))
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hlk_ne : Real.log (k : ℝ) ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (one_le_log_of_ge_three hk)).ne'
      rw [jiangMainTerm_def]; field_simp [hk_ne, hlk_ne]
    simpa using (herr_div.add hmain_div).congr fun k ↦ by ring
  have heq := tendsto_nhds_unique hlim_ratio hlim_run
  have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hinv_lt : (zetaReal (r : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_zetaReal hr_gt)
  nlinarith

/-- Exact first-difference identity (`eq:jiang-ratio-remainder-step-1`):
if $-\log u_k = F_r(k) + e_k$ for positive $u_k, u_{k+1}$, then
$\log(u_{k+1}/u_k) = -(F_r(k+1) - F_r(k)) - (e_{k+1} - e_k)$. -/
theorem log_ratio_eq_sub_mainTerm_sub_err {r k : ℕ} {u e : ℕ → ℝ}
    (hu : 0 < u k) (hu1 : 0 < u (k + 1))
    (h1 : -Real.log (u k) = jiangMainTerm r k + e k)
    (h2 : -Real.log (u (k + 1)) = jiangMainTerm r (k + 1) + e (k + 1)) :
    Real.log (u (k + 1) / u k) =
      -(jiangMainTerm r (k + 1) - jiangMainTerm r k) - (e (k + 1) - e k) := by
  rw [Real.log_div hu1.ne' hu.ne']; linarith

private lemma step_n_log_log_bounds {n : ℕ} (hn : 3 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)) -
        (n : ℝ) * Real.log (Real.log (n : ℝ)) ∧
    ((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)) -
        (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hln_ge : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_three hn
  have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hln_ge
  have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_of_ge_three (by omega))
  have hdiv : ((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)) -
      (n : ℝ) * Real.log (Real.log (n : ℝ)) - Real.log (Real.log (n : ℝ)) =
      ((n : ℝ) + 1) * Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) := by
    rw [Real.log_div hln1_pos.ne' hln_pos.ne', Nat.cast_add, Nat.cast_one]; ring
  have hll_nn : 0 ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) :=
    Real.log_nonneg ((one_le_div hln_pos).mpr
      (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)))
  have hln_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, ← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have h2 : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
    linarith
  have hll_le : Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hln1_pos hln_pos)
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hln_pos.ne']
    have hsub_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      linarith [Real.log_le_log hn_pos hle]
    have h3 : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := div_le_self hsub_nn hln_ge
    linarith
  have hmul_le : ((n : ℝ) + 1) * Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hll_le hn1_pos.le
    have h2 : ((n : ℝ) + 1) * (1 / (n : ℝ)) = 1 + 1 / (n : ℝ) := by field_simp
    have h3 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  exact ⟨by linarith [mul_nonneg hn1_pos.le hll_nn], by linarith⟩

/-- Asymptotic first difference of Jiang's main term (`eq:jiang-ratio-remainder`):
$F_r(k + 1) - F_r(k) = \frac{r - 1}{\zeta(r)} \log k + O_r(\log\log k)$. -/
theorem jiangMainTerm_diff_isBigO_log_log (r : ℕ) :
    (fun k : ℕ ↦ (jiangMainTerm r (k + 1) - jiangMainTerm r k) -
        ((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹ * Real.log (k : ℝ))
      =O[atTop] (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  set a : ℝ := ((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹
  set b : ℝ := (r : ℝ) * (zetaReal (r : ℝ))⁻¹
  refine ⟨2 * |a| + 3 * |b| + |jiangLinearCoeff r|, eventually_atTop.mpr ⟨27, fun k hk ↦ ?_⟩⟩
  obtain ⟨h1_lo, h1_hi⟩ := step_n_log_n_bounds (by omega : 1 ≤ k)
  obtain ⟨h2_lo, h2_hi⟩ := step_n_log_log_bounds (by omega : 3 ≤ k)
  have hllk : 1 ≤ Real.log (Real.log (k : ℝ)) := one_le_log_log_of_ge_27 hk
  set d₁ : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) -
    (k : ℝ) * Real.log (k : ℝ) - Real.log (k : ℝ)
  set d₂ : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log (Real.log ((k + 1 : ℕ) : ℝ)) -
    (k : ℝ) * Real.log (Real.log (k : ℝ))
  have hident : (jiangMainTerm r (k + 1) - jiangMainTerm r k) - a * Real.log (k : ℝ) =
      (a * d₁ + b * d₂) - jiangLinearCoeff r := by
    rw [jiangMainTerm_def, jiangMainTerm_def]
    have hkc : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    dsimp only [a, b, d₁, d₂]
    linear_combination -jiangLinearCoeff r * hkc
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (a := Real.log (Real.log (k : ℝ))) (by linarith), hident]
  have habs1 : |d₁| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs2 : |d₂| ≤ 3 * Real.log (Real.log (k : ℝ)) := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |(a * d₁ + b * d₂) - jiangLinearCoeff r| ≤
      |a| * |d₁| + |b| * |d₂| + |jiangLinearCoeff r| := by
    calc |(a * d₁ + b * d₂) - jiangLinearCoeff r|
        ≤ |a * d₁ + b * d₂| + |jiangLinearCoeff r| := abs_sub _ _
      _ ≤ (|a * d₁| + |b * d₂|) + |jiangLinearCoeff r| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |a| * |d₁| + |b| * |d₂| + |jiangLinearCoeff r| := by
          rw [abs_mul a d₁, abs_mul b d₂]
  have ha_mul := mul_le_mul_of_nonneg_left habs1 (abs_nonneg a)
  have hb_mul := mul_le_mul_of_nonneg_left habs2 (abs_nonneg b)
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg (jiangLinearCoeff r)]

private lemma altSqrt_isLittleO_id :
    (fun k : ℕ ↦ (-1 : ℝ) ^ k * √(k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c ^ 2)
  filter_upwards [eventually_ge_atTop (max 1 N)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast ((le_max_left _ _).trans hk)
  have hgt : 1 / c ^ 2 < (k : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast ((le_max_right _ _).trans hk))
  have hsq : 1 < (k : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hgt
  have hsqrt : √(k : ℝ) ≤ c * (k : ℝ) := by
    have h1 := Real.sqrt_le_sqrt (by nlinarith : (k : ℝ) ≤ (c * (k : ℝ)) ^ 2)
    rwa [Real.sqrt_sq (mul_nonneg hc.le hk_pos.le)] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hk_pos]
  exact hsqrt

private lemma altSqrt_diff_not_isBigO_log_log :
    ¬ ((fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * √((k + 1 : ℕ) : ℝ) - (-1 : ℝ) ^ k * √(k : ℝ))
      =O[atTop] (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)))) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (N : ℝ) 3) (2 * max C 0))
  have hmN : N ≤ m := by
    exact_mod_cast (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hm).le
  have hm3 : 3 ≤ m := by
    exact_mod_cast (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hm).le
  have hmC : 2 * max C 0 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  let k : ℕ := m ^ 4
  have hk27 : 27 ≤ k := by have := Nat.pow_le_pow_left hm3 4; omega
  have hbound := hN k (hmN.trans (Nat.le_self_pow (by decide) m))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
  have hdiff_abs : |(-1 : ℝ) ^ (k + 1) * √((k + 1 : ℕ) : ℝ) - (-1 : ℝ) ^ k * √(k : ℝ)| =
      √((k + 1 : ℕ) : ℝ) + √(k : ℝ) := by
    have hfac : (-1 : ℝ) ^ (k + 1) * √((k + 1 : ℕ) : ℝ) - (-1 : ℝ) ^ k * √(k : ℝ) =
        (-1 : ℝ) ^ (k + 1) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) := by rw [pow_succ]; ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  have hsqrt_k : √(k : ℝ) = (m : ℝ) ^ 2 := by
    rw [show (k : ℝ) = ((m : ℝ) ^ 2) ^ 2 by simp only [k]; push_cast; ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsqrt_k1 : (m : ℝ) ^ 2 ≤ √((k + 1 : ℕ) : ℝ) :=
    hsqrt_k ▸ Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
  have hll_nn : 0 ≤ Real.log (Real.log (k : ℝ)) := zero_le_one.trans (one_le_log_log_of_ge_27 hk27)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hll_le : Real.log (Real.log (k : ℝ)) ≤ 4 * (m : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos
      (lt_of_lt_of_le zero_lt_one (one_le_log_of_ge_three (by omega : 3 ≤ k)))
    have h2 : Real.log (k : ℝ) = 4 * Real.log (m : ℝ) := by
      simp only [k, Nat.cast_pow, Real.log_pow]; ring
    have h3 := Real.log_le_sub_one_of_pos hm_pos
    linarith
  rw [hdiff_abs, abs_of_nonneg hll_nn] at hbound
  have hle_max : C * Real.log (Real.log (k : ℝ)) ≤ max C 0 * (4 * (m : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hll_nn).trans
      (mul_le_mul_of_nonneg_left hll_le (le_max_right C 0))
  nlinarith

/-- An $o(k)$ remainder does not control first differences at scale $O(\log\log k)$:
there exists $e : \mathbb{N} \to \mathbb{R}$ with $e_k = o(k)$ whose first differences
$e_{k+1} - e_k$ are not $O(\log\log k)$. -/
theorem exists_isLittleO_not_diff_isBigO_log_log :
    ∃ e : ℕ → ℝ, e =o[atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
      ¬ ((fun k : ℕ ↦ e (k + 1) - e k) =O[atTop] (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)))) :=
  ⟨fun k ↦ (-1 : ℝ) ^ k * √(k : ℝ), altSqrt_isLittleO_id, altSqrt_diff_not_isBigO_log_log⟩

/-- Even with the corrected coefficient $(r - 1)/\zeta(r)$, Jiang's run asymptotic
(`eq:jiang-run-asymptotic`) does not imply the corrected adjacent-ratio estimate:
for every $r \ge 2$, there is a positive sequence $u_k$ satisfying
$-\log u_k = F_r(k) + o(k)$ for which
$\log(u_{k+1}/u_k) + \frac{r - 1}{\zeta(r)} \log k$ is not $O(\log\log k)$. -/
theorem exists_seq_runAsymptotic_not_corrected_adjacentRatio {r : ℕ} (_hr : 2 ≤ r) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧
      (fun k : ℕ ↦ -Real.log (u k) - jiangMainTerm r k) =o[atTop] (fun k : ℕ ↦ (k : ℝ)) ∧
      ¬ ((fun k : ℕ ↦ Real.log (u (k + 1) / u k) +
            ((r : ℝ) - 1) * (zetaReal (r : ℝ))⁻¹ * Real.log (k : ℝ))
          =O[atTop] (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)))) := by
  let e : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * √(k : ℝ)
  let u : ℕ → ℝ := fun k ↦ Real.exp (-(jiangMainTerm r k + e k))
  refine ⟨u, fun k ↦ Real.exp_pos _, ?_, ?_⟩
  · have hsimp : (fun k : ℕ ↦ -Real.log (u k) - jiangMainTerm r k) = e := by ext k; simp [u]
    rw [hsimp]; exact altSqrt_isLittleO_id
  · intro hratio
    have hsum := hratio.add (jiangMainTerm_diff_isBigO_log_log r)
    have hneg : (fun k : ℕ ↦ -(e (k + 1) - e k)) =O[atTop]
        (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) := by
      refine hsum.congr' (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      rw [log_ratio_eq_sub_mainTerm_sub_err (Real.exp_pos _) (Real.exp_pos _)
        (by simp [u] : -Real.log (u k) = jiangMainTerm r k + e k)
        (by simp [u] : -Real.log (u (k + 1)) = jiangMainTerm r (k + 1) + e (k + 1))]
      ring
    exact altSqrt_diff_not_isBigO_log_log (hneg.neg_left.congr (fun _ ↦ neg_neg _) (fun _ ↦ rfl))

end SubsectionA

/-! ### Subsection B: Refutation of the product bound and valid divisibility/CRT bounds -/

section SubsectionB

/-- The small-prime modulus $Q' = \prod_{p \le k^{1/r}} p^r$ from Step 3 of Jiang's
Proposition 3.1. -/
def smallPrimePowProd (r k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Iic k).filter (fun p ↦ p.Prime ∧ p ^ r ≤ k), p ^ r

theorem smallPrimePowProd_def (r k : ℕ) : smallPrimePowProd r k =
    ∏ p ∈ (Finset.Iic k).filter (fun p ↦ p.Prime ∧ p ^ r ≤ k), p ^ r := by rfl

/-- The set $W'(\rho) \subseteq \{1, \ldots, k\}$ of positions not already covered by primes
$p \le k^{1/r}$ for residue class $\rho \pmod{Q'}$. -/
def uncoveredPositions (r k : ℕ) (ρ : ℤ) : Finset ℕ :=
  (Finset.Icc 1 k : Finset ℕ).filter (fun i : ℕ ↦
    ∀ p ∈ (Finset.Iic k).filter (fun p ↦ p.Prime ∧ p ^ r ≤ k), ¬ ((p : ℤ) ^ r ∣ ρ + (i : ℤ)))

theorem uncoveredPositions_def (r k : ℕ) (ρ : ℤ) : uncoveredPositions r k ρ =
    (Finset.Icc 1 k : Finset ℕ).filter (fun i : ℕ ↦
      ∀ p ∈ (Finset.Iic k).filter (fun p ↦ p.Prime ∧ p ^ r ≤ k),
        ¬ ((p : ℤ) ^ r ∣ ρ + (i : ℤ))) := by rfl

/-- The divisibility and congruence conditions (`eq:jiang-assigned-congruences`):
$1 \le n \le x$, $n \equiv \rho \pmod{Q'}$, and $\varphi(i)^r \mid n + i$ for all $i \in W'$. -/
def SatisfiesJiangCongruences (r k x : ℕ) (ρ : ℤ) (W' : Finset ℕ) (φ : ℕ → ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ x ∧ ((smallPrimePowProd r k : ℤ) ∣ (n : ℤ) - ρ) ∧
    ∀ i ∈ W', φ i ^ r ∣ n + i

theorem satisfiesJiangCongruences_def (r k x : ℕ) (ρ : ℤ) (W' : Finset ℕ) (φ : ℕ → ℕ) (n : ℕ) :
    SatisfiesJiangCongruences r k x ρ W' φ n ↔
      1 ≤ n ∧ n ≤ x ∧ ((smallPrimePowProd r k : ℤ) ∣ (n : ℤ) - ρ) ∧
        ∀ i ∈ W', φ i ^ r ∣ n + i := by rfl

/-- Explicit counterexample to Jiang's Step-3 product bound
(`eq:jiang-counterexample-congruences` and `eq:jiang-product-counterexample`):
with $r = k = 2$, $n = x = 48$, $\rho = 0$, $W'(0) = \{1, 2\}$, $\varphi(1) = 7$,
$\varphi(2) = 5$, we have $Q' = 1$, both primes exceed $\sqrt{2}$,
$49 = 7^2 \mid n + 1$ and $25 = 5^2 \mid n + 2$, yet
$\varphi(1)^2 \varphi(2)^2 = 1225 > 50 = x + k$. -/
theorem jiang_product_bound_counterexample :
    let r := 2
    let k := 2
    let x := 48
    let n := 48
    let ρ : ℤ := 0
    let φ : ℕ → ℕ := fun i ↦ if i = 1 then 7 else 5
    smallPrimePowProd r k = 1 ∧
      uncoveredPositions r k ρ = {1, 2} ∧
      Set.InjOn φ (uncoveredPositions r k ρ : Set ℕ) ∧
      (∀ i ∈ uncoveredPositions r k ρ, (φ i).Prime ∧ k < φ i ^ r) ∧
      SatisfiesJiangCongruences r k x ρ (uncoveredPositions r k ρ) φ n ∧
      ∏ i ∈ uncoveredPositions r k ρ, φ i ^ r = 1225 ∧
      x + k < ∏ i ∈ uncoveredPositions r k ρ, φ i ^ r := by
  have hsmall_empty : (Finset.Iic 2).filter (fun p ↦ p.Prime ∧ p ^ 2 ≤ 2) = ∅ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false, not_and]
    intro _ hp_prime hp_sq; have := hp_prime.two_le; nlinarith
  have hQ : smallPrimePowProd 2 2 = 1 := by
    rw [smallPrimePowProd_def, hsmall_empty, Finset.prod_empty]
  have hW : uncoveredPositions 2 2 0 = {1, 2} := by
    rw [uncoveredPositions_def, hsmall_empty]; decide
  refine ⟨hQ, hW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW]; intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  · rw [hW]; intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  · rw [satisfiesJiangCongruences_def, hQ, hW]
    refine ⟨by omega, by omega, by norm_num, fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  · rw [hW, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]; decide
  · rw [hW, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]; decide

/-- Negation of the universal product bound claimed in Step 3 of Jiang's Proposition 3.1
(`eq:jiang-product-claim`). -/
theorem not_jiang_product_bound :
    ¬ (∀ (r k x n : ℕ) (ρ : ℤ) (φ : ℕ → ℕ),
      2 ≤ r → 1 ≤ k →
      Set.InjOn φ (uncoveredPositions r k ρ : Set ℕ) →
      (∀ i ∈ uncoveredPositions r k ρ, (φ i).Prime ∧ k < φ i ^ r) →
      SatisfiesJiangCongruences r k x ρ (uncoveredPositions r k ρ) φ n →
      ∏ i ∈ uncoveredPositions r k ρ, φ i ^ r ≤ x + k) := by
  intro hall
  obtain ⟨_, _, hinj, hprime, hsat, _, hgt⟩ := jiang_product_bound_counterexample
  exact not_le_of_gt hgt
    (hall 2 2 48 48 0 (fun i ↦ if i = 1 then 7 else 5) le_rfl (by omega) hinj hprime hsat)

/-- Valid product divisibility (`eq:jiang-valid-product-bound`, first half):
$\prod_{i \in W'} \varphi(i)^r \mid \prod_{i \in W'} (n + i)$. -/
theorem prod_pow_dvd_prod_add {r : ℕ} {W' : Finset ℕ} {φ : ℕ → ℕ} {n : ℕ}
    (hdiv : ∀ i ∈ W', φ i ^ r ∣ n + i) :
    (∏ i ∈ W', φ i ^ r) ∣ ∏ i ∈ W', (n + i) :=
  Finset.prod_dvd_prod_of_dvd _ _ hdiv

/-- Valid product upper bound (`eq:jiang-valid-product-bound`, second half):
if $n \le x$ and $W' \subseteq \{1, \ldots, k\}$, then
$\prod_{i \in W'} (n + i) \le (x + k)^{\# W'}$. -/
theorem prod_add_le_pow_card {k x n : ℕ} {W' : Finset ℕ}
    (hn : n ≤ x) (hW' : W' ⊆ Finset.Icc 1 k) :
    ∏ i ∈ W', (n + i) ≤ (x + k) ^ W'.card := by
  calc ∏ i ∈ W', (n + i)
      ≤ ∏ _i ∈ W', (x + k) := Finset.prod_le_prod fun i hi ↦ by
        have := (Finset.mem_Icc.mp (hW' hi)).2; omega
    _ = (x + k) ^ W'.card := Finset.prod_const _

/-- Combined valid product bound: $\prod_{i \in W'} \varphi(i)^r \le (x + k)^{\# W'}$
whenever $1 \le n \le x$, $W' \subseteq \{1, \ldots, k\}$, and $\varphi(i)^r \mid n + i$. -/
theorem prod_pow_le_pow_card {r k x n : ℕ} {W' : Finset ℕ} {φ : ℕ → ℕ}
    (hn1 : 1 ≤ n) (hnx : n ≤ x) (hW' : W' ⊆ Finset.Icc 1 k)
    (hdiv : ∀ i ∈ W', φ i ^ r ∣ n + i) :
    ∏ i ∈ W', φ i ^ r ≤ (x + k) ^ W'.card := by
  have hpos : 0 < ∏ i ∈ W', (n + i) := Finset.prod_pos fun i _ ↦ by omega
  exact (Nat.le_of_dvd hpos (prod_pow_dvd_prod_add hdiv)).trans (prod_add_le_pow_card hnx hW')

private lemma coprime_smallPrimePowProd_prime_pow {r k q : ℕ} (hq : q.Prime) (hq_gt : k < q ^ r) :
    Nat.Coprime (smallPrimePowProd r k) (q ^ r) := by
  rw [smallPrimePowProd_def]
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  have ⟨hp_prime, hp_le⟩ := (Finset.mem_filter.mp hp).2
  exact ((Nat.coprime_primes hp_prime hq).mpr fun heq ↦ by subst heq; omega).pow r r

private lemma card_filter_congr_le {x M : ℕ} (hM : 0 < M) (a : ℤ) :
    (((Finset.Icc 1 x).filter (fun n : ℕ ↦ (M : ℤ) ∣ (n : ℤ) - a)).card : ℝ) ≤
      (x : ℝ) / (M : ℝ) + 1 := by
  let S := (Finset.Icc 1 x).filter (fun n : ℕ ↦ (M : ℤ) ∣ (n : ℤ) - a)
  have hinj : Set.InjOn (fun n : ℕ ↦ n / M) (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hq
    dsimp only at hq
    have hdiff : (M : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
      simpa [sub_sub_sub_cancel_right] using
        dvd_sub (Finset.mem_filter.mp hn₁).2 (Finset.mem_filter.mp hn₂).2
    have hmod : n₁ % M = n₂ % M := by
      exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff)
    rw [← Nat.div_add_mod n₁ M, ← Nat.div_add_mod n₂ M, hq, hmod]
  have hmaps : Set.MapsTo (fun n : ℕ ↦ n / M) (S : Set ℕ) (Finset.Iic (x / M) : Set ℕ) :=
    fun _ hn ↦
      Finset.mem_Iic.mpr (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
  have hcard : S.card ≤ x / M + 1 :=
    (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simp)
  have hdiv_le : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / (M : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hM)).mpr (by exact_mod_cast Nat.div_mul_le_self x M)
  have hcardR : (S.card : ℝ) ≤ ((x / M : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Valid CRT upper bound (`eq:jiang-congruence-count-error`) for the number of integers
$1 \le n \le x$ satisfying a fixed congruence assignment:
$\#\{n : \text{assigned congruences}\} \le \frac{x}{Q' \prod_{i \in W'} \varphi(i)^r} + 1$. -/
theorem ncard_assigned_congruences_le {r k x : ℕ} {ρ : ℤ} {W' : Finset ℕ} {φ : ℕ → ℕ}
    (hinj : Set.InjOn φ (W' : Set ℕ))
    (hprime : ∀ i ∈ W', (φ i).Prime ∧ k < φ i ^ r) :
    (({n : ℕ | SatisfiesJiangCongruences r k x ρ W' φ n}.ncard : ℕ) : ℝ) ≤
      (x : ℝ) / ((smallPrimePowProd r k * ∏ i ∈ W', φ i ^ r : ℕ) : ℝ) + 1 := by
  let S : Set ℕ := {n : ℕ | SatisfiesJiangCongruences r k x ρ W' φ n}
  let M : ℕ := smallPrimePowProd r k * ∏ i ∈ W', φ i ^ r
  have hQ_pos : 0 < smallPrimePowProd r k :=
    Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.1.pos r
  have hP_pos : 0 < ∏ i ∈ W', φ i ^ r :=
    Finset.prod_pos fun i hi ↦ pow_pos (hprime i hi).1.pos r
  have hM_pos : 0 < M := Nat.mul_pos hQ_pos hP_pos
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨n₀, hsat₀⟩
  · change (S.ncard : ℝ) ≤ _; rw [hS_empty, Set.ncard_empty, Nat.cast_zero]; positivity
  · let T : Finset ℕ := (Finset.Icc 1 x).filter (fun n : ℕ ↦ (M : ℤ) ∣ (n : ℤ) - (n₀ : ℤ))
    have hsub : S ⊆ (T : Set ℕ) := by
      intro n hsat
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hsat.1, hsat.2.1⟩, ?_⟩
      have hdQ : (smallPrimePowProd r k : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := by
        simpa [sub_sub_sub_cancel_right] using dvd_sub hsat.2.2.1 hsat₀.2.2.1
      have hd_each : ∀ i ∈ W', ((φ i ^ r : ℕ) : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := fun i hi ↦ by
        have h1 : ((φ i ^ r : ℕ) : ℤ) ∣ (n : ℤ) + (i : ℤ) := by exact_mod_cast hsat.2.2.2 i hi
        have h2 : ((φ i ^ r : ℕ) : ℤ) ∣ (n₀ : ℤ) + (i : ℤ) := by exact_mod_cast hsat₀.2.2.2 i hi
        simpa [add_sub_add_right_eq_sub] using dvd_sub h1 h2
      have hdP : ((∏ i ∈ W', φ i ^ r : ℕ) : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_dvd_of_coprime ?_ fun i hi ↦ hd_each i hi
        intro i hi j hj hij
        exact (((Nat.coprime_primes (hprime i hi).1 (hprime j hj).1).mpr
          fun heq ↦ hij (hinj hi hj heq)).pow r r).isCoprime
      have hcop_QP : Nat.Coprime (smallPrimePowProd r k) (∏ i ∈ W', φ i ^ r) :=
        Nat.Coprime.prod_right fun i hi ↦
          coprime_smallPrimePowProd_prime_pow (hprime i hi).1 (hprime i hi).2
      rw [Int.natCast_dvd] at hdQ hdP ⊢
      exact hcop_QP.mul_dvd_of_dvd_of_dvd hdQ hdP
    have hncard_le : S.ncard ≤ T.card := by
      rw [← Set.ncard_coe_finset T]; exact Set.ncard_le_ncard hsub T.finite_toSet
    exact (Nat.cast_le.mpr hncard_le).trans (card_filter_congr_le hM_pos (n₀ : ℤ))

end SubsectionB

/-! ### Subsection C: Covering moduli and the first integer in a covering class -/

section SubsectionC

/-- A finite set of primes $P$ and residues $\rho_p \pmod{p^r}$ form a covering system for
$\{1, \ldots, k\}$ when every $i \in \{1, \ldots, k\}$ satisfies
$\rho_p \equiv -i \pmod{p^r}$ for some $p \in P$. -/
def IsCoveringSystem (r k : ℕ) (P : Finset Nat.Primes) (ρ : Nat.Primes → ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ ρ p + (i : ℤ)

theorem isCoveringSystem_def (r k : ℕ) (P : Finset Nat.Primes) (ρ : Nat.Primes → ℤ) :
    IsCoveringSystem r k P ρ ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ ρ p + (i : ℤ) := by rfl

/-- The covering modulus $M = \prod_{p \in P} p^r$. -/
def coveringModulus (r : ℕ) (P : Finset Nat.Primes) : ℕ := ∏ p ∈ P, (p : ℕ) ^ r

theorem coveringModulus_def (r : ℕ) (P : Finset Nat.Primes) :
    coveringModulus r P = ∏ p ∈ P, (p : ℕ) ^ r := by rfl

theorem coveringModulus_pos (r : ℕ) (P : Finset Nat.Primes) : 0 < coveringModulus r P :=
  Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos r

/-- Every integer in the Chinese remainder class of a covering system for $\{1, \ldots, k\}$
starts a run of $k$ consecutive non-$r$-free integers. -/
theorem coveringSystem_mem_runSet {r k : ℕ} {P : Finset Nat.Primes} {ρ : Nat.Primes → ℤ}
    (hcov : IsCoveringSystem r k P ρ) {n : ℤ}
    (hcong : ∀ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ n - ρ p) :
    n ∈ runSet r k := by
  rw [mem_runSet_iff]
  intro j hj1 hjk
  obtain ⟨p, hpP, hpdvd⟩ := hcov j hj1 hjk
  refine ⟨(p : ℕ), p.prop, fun _ ↦ ?_⟩
  rw [show n + (j : ℤ) = (n - ρ p) + (ρ p + (j : ℤ)) by ring]
  exact dvd_add (hcong p hpP) hpdvd

/-- Chinese remainder theorem for a covering class (`eq:jiang-crt-representative`):
there exists a unique $0 \le n_0 < M$ satisfying $n_0 \equiv \rho_p \pmod{p^r}$ for all
$p \in P$, and the complete set of integer solutions is $\{n_0 + M j : j \in \mathbb{Z}\}$. -/
theorem coveringSystem_exists_unique_rep (r : ℕ) (P : Finset Nat.Primes) (ρ : Nat.Primes → ℤ) :
    ∃! n₀ : ℕ, n₀ < coveringModulus r P ∧
      (∀ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ (n₀ : ℤ) - ρ p) ∧
      ∀ n : ℤ, (∀ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ n - ρ p) ↔
        ∃ j : ℤ, n = (n₀ : ℤ) + (coveringModulus r P : ℤ) * j := by
  let s : Nat.Primes → ℕ := fun p ↦ (p : ℕ) ^ r
  let a : Nat.Primes → ℕ := fun p ↦ (ρ p % (s p : ℤ)).toNat
  have hs_ne : ∀ p ∈ P, s p ≠ 0 := fun p _ ↦ pow_ne_zero r p.prop.ne_zero
  have hcop : Set.Pairwise (P : Set Nat.Primes) (Nat.Coprime on s) := fun p _ q _ hpq ↦
    ((Nat.coprime_primes p.prop q.prop).mpr fun heq ↦ hpq (Subtype.ext heq)).pow r r
  let crt := Nat.chineseRemainderOfFinset a s P hs_ne hcop
  let M := coveringModulus r P
  let n₀ : ℕ := crt.1 % M
  have hn₀_lt : n₀ < M := Nat.mod_lt _ (coveringModulus_pos r P)
  have hn₀_cong : ∀ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ (n₀ : ℤ) - ρ p := fun p hp ↦ by
    have hsp_pos : (0 : ℤ) < (s p : ℤ) := by exact_mod_cast pow_pos p.prop.pos r
    have ha_eq : (a p : ℤ) = ρ p % (s p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hsp_pos.ne')
    have h2 : n₀ ≡ a p [MOD s p] :=
      ((Nat.mod_modEq crt.1 M).of_dvd (Finset.dvd_prod_of_mem s hp)).trans (crt.2 p hp)
    have h3 : (s p : ℤ) ∣ (n₀ : ℤ) - (a p : ℤ) := Int.ModEq.dvd (by exact_mod_cast h2.symm)
    have h4 : (s p : ℤ) ∣ (a p : ℤ) - ρ p := by
      rw [ha_eq]
      exact ⟨-(ρ p / (s p : ℤ)), by linarith [Int.mul_ediv_add_emod (ρ p) (s p : ℤ)]⟩
    simpa [s, sub_add_sub_cancel] using dvd_add h3 h4
  have hiff : ∀ n : ℤ, (∀ p ∈ P, ((p : ℕ) : ℤ) ^ r ∣ n - ρ p) ↔
      ∃ j : ℤ, n = (n₀ : ℤ) + (M : ℤ) * j := fun n ↦ by
    constructor
    · intro hn
      have hd_each : ∀ p ∈ P, ((s p : ℕ) : ℤ) ∣ n - (n₀ : ℤ) := fun p hp ↦ by
        have hsub := dvd_sub (hn p hp) (hn₀_cong p hp)
        rw [sub_sub_sub_cancel_right] at hsub
        simpa [s] using hsub
      have hdM : (M : ℤ) ∣ n - (n₀ : ℤ) := by
        rw [show (M : ℤ) = ∏ p ∈ P, ((s p : ℕ) : ℤ) by simp [M, coveringModulus_def, s]]
        refine Finset.prod_dvd_of_coprime ?_ hd_each
        intro p hp q hq hpq
        exact (hcop hp hq hpq).isCoprime
      obtain ⟨j, hj⟩ := hdM
      exact ⟨j, by linarith⟩
    · rintro ⟨j, rfl⟩ p hp
      have hd_p : ((p : ℕ) : ℤ) ^ r ∣ (M : ℤ) := by exact_mod_cast Finset.dvd_prod_of_mem s hp
      simpa [add_sub_right_comm] using dvd_add (hn₀_cong p hp) (dvd_mul_of_dvd_left hd_p j)
  refine ⟨n₀, ⟨hn₀_lt, hn₀_cong, hiff⟩, fun m ⟨hm_lt, hm_cong, _⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := (hiff (m : ℤ)).mp hm_cong
  have hj0 : j = 0 := by nlinarith
  rw [hj0, mul_zero, add_zero] at hj
  exact_mod_cast hj

/-- Exact CRT solution set for the Subsection C counterexample
(`eq:jiang-counterexample-crt-system`):
$n \equiv -1 \pmod{49}$ and $n \equiv -2 \pmod{25}$ hold iff $n = 48 + 1225 j$ for some
$j \in \mathbb{Z}$. -/
theorem counterexample_crt_iff (n : ℤ) :
    ((49 : ℤ) ∣ n + 1 ∧ (25 : ℤ) ∣ n + 2) ↔ ∃ j : ℤ, n = 48 + 1225 * j := by
  constructor
  · rintro ⟨h49, h25⟩
    have h49' : (49 : ℤ) ∣ n - 48 := by
      rw [show n - 48 = (n + 1) - 49 by ring]; exact dvd_sub h49 dvd_rfl
    have h25' : (25 : ℤ) ∣ n - 48 := by
      rw [show n - 48 = (n + 2) - 50 by ring]; exact dvd_sub h25 ⟨2, by norm_num⟩
    have hcop : Nat.Coprime 49 25 := by decide
    have hd : (1225 : ℤ) ∣ n - 48 := by
      rw [show (1225 : ℤ) = ((49 * 25 : ℕ) : ℤ) by norm_num, Int.natCast_dvd]
      exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h49') (Int.natCast_dvd.mp h25')
    obtain ⟨j, hj⟩ := hd; exact ⟨j, by linarith⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨1 + 25 * j, by ring⟩, ⟨2 + 49 * j, by ring⟩⟩

/-- In the Subsection C counterexample, the modulus is $49 \cdot 25 = 1225$, whereas the least
positive (and least nonnegative) solution is $n_0 = 48$ ($0 < 48 < 1225$), and $48$ starts a run
of $2$ non-$2$-free integers ($49 = 7^2$, $50 = 2 \cdot 5^2$). -/
theorem counterexample_crt_least_pos :
    (0 : ℤ) < 48 ∧ (48 : ℤ) < 1225 ∧
      ((49 : ℤ) ∣ (48 : ℤ) + 1 ∧ (25 : ℤ) ∣ (48 : ℤ) + 2) ∧
      (∀ n : ℤ, 0 ≤ n → ((49 : ℤ) ∣ n + 1 ∧ (25 : ℤ) ∣ n + 2) → 48 ≤ n) ∧
      (48 : ℤ) ∈ runSet 2 2 := by
  refine ⟨by norm_num, by norm_num, ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩, ?_, ?_⟩
  · intro n hn hcong
    obtain ⟨j, rfl⟩ := (counterexample_crt_iff n).mp hcong
    omega
  · rw [mem_runSet_iff]; intro j hj1 hj2
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact ⟨7, by decide, fun _ ↦ ⟨1, by norm_num⟩⟩
    · exact ⟨5, by decide, fun _ ↦ ⟨2, by norm_num⟩⟩

/-- A lower bound on the covering modulus $M = \prod_{p \in P} p^r$ gives no nontrivial lower
bound on the least positive representative $n_0 < M$: for every bound $B \in \mathbb{N}$,
there exists a covering system for $r = 2, k = 2$ with modulus $M > B$ whose unique
nonnegative representative in $[0, M)$ is still $n_0 = 48$. -/
theorem exists_coveringSystem_large_modulus_small_rep (B : ℕ) :
    ∃ (P : Finset Nat.Primes) (ρ : Nat.Primes → ℤ),
      IsCoveringSystem 2 2 P ρ ∧
      B < coveringModulus 2 P ∧
      48 < coveringModulus 2 P ∧
      (∀ p ∈ P, ((p : ℕ) : ℤ) ^ 2 ∣ (48 : ℤ) - ρ p) ∧
      (∀ n : ℕ, n < coveringModulus 2 P →
        (∀ p ∈ P, ((p : ℕ) : ℤ) ^ 2 ∣ (n : ℤ) - ρ p) → n = 48) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max B 8)
  let p5 : Nat.Primes := ⟨5, by decide⟩
  let p7 : Nat.Primes := ⟨7, by decide⟩
  let pq : Nat.Primes := ⟨q, hq_prime⟩
  have h57 : p5 ≠ p7 := fun h ↦ by have : (5 : ℕ) = 7 := congrArg Subtype.val h; omega
  have h5q : p5 ≠ pq := fun h ↦ by have : (5 : ℕ) = q := congrArg Subtype.val h; omega
  have h7q : p7 ≠ pq := fun h ↦ by have : (7 : ℕ) = q := congrArg Subtype.val h; omega
  let P : Finset Nat.Primes := {p5, p7, pq}
  let ρ : Nat.Primes → ℤ := fun p ↦ if p = p5 then -2 else if p = p7 then -1 else 48
  have hM_eq : coveringModulus 2 P = 25 * (49 * q ^ 2) := by
    rw [coveringModulus_def, Finset.prod_insert (by simp [h57, h5q]),
      Finset.prod_insert (by simp [h7q]), Finset.prod_singleton]
    norm_num [p5, p7, pq]
  have hqB : B ≤ q := (le_max_left B 8).trans hq_ge
  have hq8 : 8 ≤ q := (le_max_right B 8).trans hq_ge
  have hB_lt : B < coveringModulus 2 P := by rw [hM_eq]; nlinarith
  have h48_lt : 48 < coveringModulus 2 P := by rw [hM_eq]; nlinarith
  have hcov : IsCoveringSystem 2 2 P ρ := by
    rw [isCoveringSystem_def]; intro i hi1 hi2
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · refine ⟨p7, by simp [P], ?_⟩
      change ((7 : ℤ) ^ 2) ∣ (if p7 = p5 then -2 else if p7 = p7 then -1 else 48) + 1
      split_ifs <;> simp_all [h57.symm]
    · refine ⟨p5, by simp [P], ?_⟩
      change ((5 : ℤ) ^ 2) ∣ (if p5 = p5 then -2 else if p5 = p7 then -1 else 48) + 2
      split_ifs <;> simp_all
  have h48_cong : ∀ p ∈ P, ((p : ℕ) : ℤ) ^ 2 ∣ (48 : ℤ) - ρ p := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · change ((5 : ℤ) ^ 2) ∣ 48 - (if p5 = p5 then -2 else if p5 = p7 then -1 else 48)
      split_ifs <;> norm_num
    · change ((7 : ℤ) ^ 2) ∣ 48 - (if p7 = p5 then -2 else if p7 = p7 then -1 else 48)
      split_ifs with h1 <;> [exact absurd h1 h57.symm; norm_num; norm_num]
    · change ((q : ℤ) ^ 2) ∣ 48 - (if pq = p5 then -2 else if pq = p7 then -1 else 48)
      split_ifs with h1 h2 <;> [exact absurd h1 h5q.symm; exact absurd h2 h7q.symm; simp]
  refine ⟨P, ρ, hcov, hB_lt, h48_lt, h48_cong, fun n hn_lt hn_cong ↦ ?_⟩
  obtain ⟨n₀, ⟨hn₀_lt, _, hiff⟩, _⟩ := coveringSystem_exists_unique_rep 2 P ρ
  obtain ⟨j₁, hj₁⟩ := (hiff (n : ℤ)).mp hn_cong
  obtain ⟨j₂, hj₂⟩ := (hiff (48 : ℤ)).mp h48_cong
  have hj1_0 : j₁ = 0 := by nlinarith
  have hj2_0 : j₂ = 0 := by nlinarith
  rw [hj1_0, mul_zero, add_zero] at hj₁
  rw [hj2_0, mul_zero, add_zero] at hj₂
  exact_mod_cast (hj₁.trans hj₂.symm)

end SubsectionC

end Papers.arxiv_2609_25457
