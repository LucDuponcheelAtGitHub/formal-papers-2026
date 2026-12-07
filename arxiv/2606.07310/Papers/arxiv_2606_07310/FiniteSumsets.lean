module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07310.Defs

import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2606_07310.FinitisticIntersectivity

/-!
# Lower Asymptotics for Finite Sumsets

This module establishes the asymptotic lower bounds for finite `k`-fold sumset patterns inside
dense subsets of `{1, ..., N}` and resolves the lower-rate half of the
Kra–Moreira–Richter–Robertson finite sumset growth conjecture:

1. **Eventual quantitative `k`-fold sumset lower bound (`eventually_le_phiK_div_rpow_log`,
   `exists_sumset_of_card_ge`)**: for `2 ≤ k`, `0 < δ < 1`, and every `α < (1 / log(1 / δ)) ^
   (1 / (k - 1))`, all sufficiently large `N` satisfy `α * (log N) ^ (1 / (k - 1)) ≤ ϕ_k(δ, N)`.
   Equivalently, every `A ⊆ {1, ..., N}` with `|A| ≥ δ N` contains a `k`-fold sumset
   `B₁ + ⋯ + B_k ⊆ A` with `B_i ⊆ {1, ..., N}` and `|B_i| ≥ α * (log N) ^ (1 / (k - 1))`.
2. **General `k`-fold sumset `liminf` growth rate (`theoremB_general_form`,
   `theoremB_general_form_real`)**: for `2 ≤ k` and `0 < δ < 1`,
   `((1 / log(1 / δ)) ^ (1 / (k - 1)) : EReal) ≤ liminf_{N → ∞} (ϕ_k(δ, N) / (log N) ^
   (1 / (k - 1)))` unconditionally in `EReal`, as well as in `ℝ` under upper coboundedness of the
   normalized ratio.
3. **Two-summand finite sumset growth rate and conjecture resolution (`finiteSumsetsGrowthRate`,
   `finiteSumsetsGrowthRate_real`, `finiteGrowthRateConjLower_of_mem_Ioo`)**: specializing `k = 2`
   gives `(1 / log(1 / δ) : EReal) ≤ liminf_{N → ∞} (ϕ_δ(N) / log N)` and proves
   `FiniteGrowthRateConjLower δ` for every `δ ∈ (0, 1)`.
4. **Concrete specialization (`eventually_log_le_phi_half`)**: at density `δ = 1 / 2`, every
   sufficiently large `N` and every `A ⊆ {1, ..., N}` with `|A| ≥ N / 2` admits `B, C ⊆ {1, ..., N}`
   with `B + C ⊆ A`, `log N ≤ |B|`, and `log N ≤ |C|`.

## Main declarations

* `Papers.arxiv_2606_07310.eventually_le_phiK_div_rpow_log`
* `Papers.arxiv_2606_07310.exists_sumset_of_card_ge`
* `Papers.arxiv_2606_07310.theoremB_general_form`
* `Papers.arxiv_2606_07310.theoremB_general_form_real`
* `Papers.arxiv_2606_07310.finiteSumsetsGrowthRate`
* `Papers.arxiv_2606_07310.finiteSumsetsGrowthRate_real`
* `Papers.arxiv_2606_07310.finiteGrowthRateConjLower_of_mem_Ioo`
* `Papers.arxiv_2606_07310.eventually_log_le_phi_half`

## Source correspondence

Corresponds to `main.tex`:
Conjecture 1.3 Eq. (1) (`main.tex:278-283`), Corollary C (`main.tex:308-311`),
and Theorem 4.3 (`main.tex:701-704`).
-/

public section

namespace Papers.arxiv_2606_07310

open Filter Set
open scoped Pointwise Topology

/-! ### Part 1: Auxiliary combinatorial and asymptotic lemmas -/

section Helpers

private lemma exists_mem_of_mem_sum_finset {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) {x : ℕ} (hx : x ∈ ∑ i ∈ s, B i) :
    ∃ m : ι → ℕ, (∀ i ∈ s, m i ∈ B i) ∧ x = ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty, Finset.mem_zero] at hx
    exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), hx⟩
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨m, hm, rfl⟩ := ih hv
    refine ⟨Function.update m a u, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simpa only [Function.update_self] using hu
      · have hia : i ≠ a := fun h ↦ has (h ▸ his)
        simpa only [Function.update_of_ne hia] using hm i his
    · rw [Finset.sum_insert has, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ has (h ▸ hi)
      rw [Function.update_of_ne hia]

private lemma isLittleOmega_floor_sqrt :
    IsLittleOmega (fun N : ℕ ↦ ((Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ)) : ℕ) : ℝ))
      (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) := by
  have hsqrt_tend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hquarter_tend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  refine isLittleOmega_iff.mpr ⟨?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1, hsqrt_tend.eventually_ge_atTop 2] with N hN1 hsq2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hfl_ge : (1 : ℝ) ≤ (Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ)) : ℝ) := by
      have hsub := Nat.sub_one_lt_floor ((N : ℝ) ^ (1 / 2 : ℝ))
      linarith
    exact ⟨lt_of_lt_of_le zero_lt_one hfl_ge, Real.rpow_pos_of_pos hN_pos _⟩
  · have hlow : Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) - ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add hquarter_tend
        ((tendsto_inv_atTop_zero.comp hquarter_tend).neg.congr fun _ ↦ rfl)
    refine tendsto_atTop_mono' Filter.atTop ?_ hlow
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hq_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hfl : (N : ℝ) ^ (1 / 2 : ℝ) - 1 ≤ (Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ)) : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hdiv_eq :
        ((N : ℝ) ^ (1 / 2 : ℝ) - 1) / (N : ℝ) ^ (1 / 4 : ℝ) =
          (N : ℝ) ^ (1 / 4 : ℝ) - ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [sub_div, ← Real.rpow_sub hN_pos, one_div]
      norm_num
    rw [← hdiv_eq]
    exact div_le_div_of_nonneg_right hfl hq_pos.le

private lemma exists_relaxed_densities {k : ℕ} {δ α : ℝ}
    (hk : 2 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα0 : 0 < α)
    (hα : α < (1 / Real.log (1 / δ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) :
    ∃ δ₁ δ₂ σ : ℝ,
      0 < δ₁ ∧ δ₁ < δ₂ ∧ δ₂ < δ ∧
      α ^ (k - 1) < σ ∧ σ < 1 / Real.log (δ₁⁻¹) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogδ_pos : 0 < Real.log (δ⁻¹) := Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  have hinv_pos : 0 < 1 / Real.log (δ⁻¹) := div_pos one_pos hlogδ_pos
  have hα_pow : α ^ (k - 1) < 1 / Real.log (δ⁻¹) := by
    have hlt := Real.rpow_lt_rpow hα0.le hα hk1_pos
    rw [one_div δ] at hlt
    rw [Real.rpow_natCast α (k - 1), ← Real.rpow_mul hinv_pos.le,
      one_div_mul_cancel hk1_pos.ne', Real.rpow_one] at hlt
    exact hlt
  let σ : ℝ := (α ^ (k - 1) + 1 / Real.log (δ⁻¹)) / 2
  have hσ_gt : α ^ (k - 1) < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < 1 / Real.log (δ⁻¹) := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := (pow_pos hα0 (k - 1)).trans hσ_gt
  let δ₀ : ℝ := (Real.exp (1 / σ))⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (Real.exp_pos _)
  have hδ₀_lt_δ : δ₀ < δ := by
    have hmul_lt : σ * Real.log (δ⁻¹) < 1 := (lt_div_iff₀ hlogδ_pos).mp hσ_lt
    have hlog_lt : Real.log (δ⁻¹) < 1 / σ := (lt_div_iff₀ hσ_pos).mpr (by linarith)
    have hexp_lt : δ⁻¹ < Real.exp (1 / σ) := by
      simpa only [Real.exp_log (inv_pos.mpr hδ0)] using Real.exp_lt_exp.mpr hlog_lt
    exact (inv_lt_comm₀ (Real.exp_pos _) hδ0).mpr hexp_lt
  let δ₁ : ℝ := (δ₀ + δ) / 2
  let δ₂ : ℝ := (δ₁ + δ) / 2
  have hδ₁_gt : δ₀ < δ₁ := by dsimp [δ₁]; linarith
  have hδ₁_lt_δ₂ : δ₁ < δ₂ := by dsimp [δ₁, δ₂]; linarith
  have hδ₂_lt_δ : δ₂ < δ := by dsimp [δ₁, δ₂]; linarith
  have hδ₁_pos : 0 < δ₁ := hδ₀_pos.trans hδ₁_gt
  have hδ₁_lt_one : δ₁ < 1 := (hδ₁_lt_δ₂.trans hδ₂_lt_δ).trans hδ1
  have hlogδ₁_pos : 0 < Real.log (δ₁⁻¹) := Real.log_pos ((one_lt_inv₀ hδ₁_pos).mpr hδ₁_lt_one)
  have hlogδ₁_lt : Real.log (δ₁⁻¹) < 1 / σ := by
    have hinv_lt : δ₁⁻¹ < Real.exp (1 / σ) := by
      have h := inv_strictAnti₀ hδ₀_pos hδ₁_gt
      simpa only [δ₀, inv_inv] using h
    simpa only [Real.log_exp] using Real.log_lt_log (inv_pos.mpr hδ₁_pos) hinv_lt
  have hmul_δ₁ : Real.log (δ₁⁻¹) * σ < 1 := (lt_div_iff₀ hσ_pos).mp hlogδ₁_lt
  have hσ_lt_δ₁ : σ < 1 / Real.log (δ₁⁻¹) := (lt_div_iff₀ hlogδ₁_pos).mpr (by linarith)
  exact ⟨δ₁, δ₂, σ, hδ₁_pos, hδ₁_lt_δ₂, hδ₂_lt_δ, hσ_gt, hσ_lt_δ₁⟩

private lemma card_shifted_inter_ge {N S : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    A.card ≤ S + ((A.filter (fun a ↦ S + 1 ≤ a)).image (fun a ↦ a - S)).card := by
  have hinj : Set.InjOn (fun a : ℕ ↦ a - S) ↑(A.filter (fun a ↦ S + 1 ≤ a)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    dsimp only at hxy
    omega
  rw [Finset.card_image_of_injOn hinj]
  have hpart := Finset.card_filter_add_card_filter_not (s := A) (p := fun a ↦ S + 1 ≤ a)
  have hsmall_sub : A.filter (fun a ↦ ¬ S + 1 ≤ a) ⊆ Finset.Icc 1 S := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have haIcc := Finset.mem_Icc.mp (hA ha.1)
    exact Finset.mem_Icc.mpr ⟨haIcc.1, by omega⟩
  have hsmall_card : (A.filter (fun a ↦ ¬ S + 1 ≤ a)).card ≤ S := by
    have hle := Finset.card_le_card hsmall_sub
    rw [Nat.card_Icc] at hle
    omega
  omega

end Helpers

/-! ### Part 2: Quantitative `k`-fold sumset bounds and `liminf` growth rates -/

section QuantitativeSumsetBounds

/-- **Eventual quantitative `k`-fold sumset lower bound (Theorem 4.3, `main.tex:699-704`)**:
for `2 ≤ k`, `0 < δ < 1`, and every `α < (1 / Real.log (1 / δ)) ^ (1 / (k - 1))`, all sufficiently
large `N` satisfy `α * (Real.log N) ^ (1 / (k - 1)) ≤ phiK k δ N`. -/
theorem eventually_le_phiK_div_rpow_log {k : ℕ} {δ α : ℝ}
    (hk : 2 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα : α < (1 / Real.log (1 / δ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      α * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (phiK k δ N : ℝ) := by
  rcases le_or_gt α 0 with hα_le | hα0
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    have hrpow_nn : 0 ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg hlog_nn _
    exact (mul_nonpos_of_nonpos_of_nonneg hα_le hrpow_nn).trans (Nat.cast_nonneg _)
  · obtain ⟨δ₁, δ₂, σ, hδ₁0, hδ₁δ₂, hδ₂δ, hα_σ, hσ_δ₁⟩ :=
      exists_relaxed_densities hk hδ0 hδ1 hα0 hα
    have hδ₂1 : δ₂ < 1 := hδ₂δ.trans hδ1
    have hk_sub : 1 ≤ k - 1 := by omega
    have hσ0 : 0 < σ := (pow_pos hα0 (k - 1)).trans hα_σ
    let M : ℕ → ℕ := fun N ↦ Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ))
    obtain ⟨N₀, hN₀⟩ := finitisticIntersectivityLemma_gen
      hδ₁0 hδ₁δ₂ hδ₂1 hk_sub hσ0 (by norm_num : (0 : ℝ) < 1 / 4) isLittleOmega_floor_sqrt
    have hlogδ₁_pos : 0 < Real.log (δ₁⁻¹) :=
      Real.log_pos ((one_lt_inv₀ hδ₁0).mpr ((hδ₁δ₂.trans hδ₂δ).trans hδ1))
    let β : ℝ := 1 - σ * Real.log (δ₁⁻¹)
    have hβ_pos : 0 < β := by
      dsimp [β]
      have hmul : σ * Real.log (δ₁⁻¹) < 1 := (lt_div_iff₀ hlogδ₁_pos).mp hσ_δ₁
      linarith
    have hev_inter : ∀ᶠ N : ℕ in Filter.atTop,
        (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ β := by
      have hbase_o : (fun N : ℕ ↦ σ * Real.log (N : ℝ)) =o[Filter.atTop]
          fun N : ℕ ↦ (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) * β) := by
        have hkβ_pos : 0 < ((k - 1 : ℕ) : ℝ) * β := by positivity
        exact ((isLittleO_log_rpow_atTop hkβ_pos).comp_tendsto
          tendsto_natCast_atTop_atTop).const_mul_left σ
      filter_upwards [Filter.eventually_ge_atTop 1,
          hbase_o.tendsto_div_nhds_zero.eventually (ge_mem_nhds zero_lt_one)] with N hN1 hdiv
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hden_pos : 0 < (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) * β) := Real.rpow_pos_of_pos hN_pos _
      have hle_pow : σ * Real.log (N : ℝ) ≤ (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) * β) :=
        (div_le_one hden_pos).mp hdiv
      have hlog_nn : 0 ≤ σ * Real.log (N : ℝ) :=
        mul_nonneg hσ0.le (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
      have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrpow := Real.rpow_le_rpow hlog_nn hle_pow (by positivity : (0 : ℝ) ≤ 1 / (k - 1 : ℕ))
      rwa [← Real.rpow_mul hN_pos.le, mul_comm (((k - 1 : ℕ) : ℝ)) β, mul_assoc,
        mul_one_div_cancel hk_ne, mul_one] at hrpow
    have hev_shift : ∀ᶠ N : ℕ in Filter.atTop,
        ((k - 1 : ℕ) : ℝ) * (M N : ℝ) ≤ (δ - δ₂) * (N : ℝ) := by
      have hgap_pos : 0 < δ - δ₂ := sub_pos.mpr hδ₂δ
      have hsqrt_o : (fun N : ℕ ↦ ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) =o[Filter.atTop]
          fun N : ℕ ↦ (δ - δ₂) * (N : ℝ) := by
        have ho := (isLittleOmega_rpow_of_lt (α := (1 / 2 : ℝ)) (β := (1 : ℝ))
          (by norm_num)).isLittleO
        have ho1 : (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) := by
          refine ho.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
          exact Filter.Eventually.of_forall fun N ↦ Real.rpow_one (N : ℝ)
        exact (ho1.const_mul_left ((k - 1 : ℕ) : ℝ)).const_mul_right hgap_pos.ne'
      filter_upwards [Filter.eventually_ge_atTop 1,
          hsqrt_o.tendsto_div_nhds_zero.eventually (ge_mem_nhds zero_lt_one)] with N hN1 hdiv
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hrhs_pos : 0 < (δ - δ₂) * (N : ℝ) := mul_pos hgap_pos hN_pos
      have hfl_le : (M N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
      have hmul_le : ((k - 1 : ℕ) : ℝ) * (M N : ℝ) ≤
          ((k - 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hfl_le (Nat.cast_nonneg _)
      exact hmul_le.trans ((div_le_one hrhs_pos).mp hdiv)
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1), hev_inter, hev_shift] with
      N hNmax hNinter hNshift
    have hNN₀ : N ≥ N₀ := (le_max_left N₀ 1).trans hNmax
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hNmax
    have hMN_le_N : M N ≤ N := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      have hrpow_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        calc
          (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      exact Nat.floor_le_of_le hrpow_le
    let u : ℕ := Nat.ceil (α * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)))
    have hα_le_σ : α * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
        (σ * Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
      have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hσ_rpow : α ≤ σ ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        have hlt := Real.rpow_le_rpow (pow_nonneg hα0.le _) hα_σ.le
          (by positivity : (0 : ℝ) ≤ 1 / (k - 1 : ℕ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hα0.le,
          mul_one_div_cancel hk_ne, Real.rpow_one] at hlt
      rw [Real.mul_rpow hσ0.le hlog_nn]
      exact mul_le_mul_of_nonneg_right hσ_rpow (Real.rpow_nonneg hlog_nn _)
    suffices hu_le : u ≤ phiK k δ N by
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hu_le)
    rw [le_phiK_iff (by omega : 1 ≤ k) hδ1.le]
    intro A hAsub hAcard
    let Am : (Fin (k - 1) → ℕ) → Finset ℕ := fun m ↦
      (A.filter (fun a ↦ (∑ j : Fin (k - 1), m j) + 1 ≤ a)).image
        (fun a ↦ a - ∑ j : Fin (k - 1), m j)
    have hAm_cond : ∀ m : Fin (k - 1) → ℕ, (∀ j, m j ∈ Finset.Icc 1 (M N)) →
        Am m ⊆ Finset.Icc 1 N ∧ δ₂ * (N : ℝ) ≤ ((Am m).card : ℝ) := by
      intro m hm
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter] at ha
        have haIcc := Finset.mem_Icc.mp (hAsub ha.1)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hsum_le : ∑ j : Fin (k - 1), m j ≤ (k - 1) * M N := by
          calc
            ∑ j : Fin (k - 1), m j ≤ ∑ _j : Fin (k - 1), M N :=
              Finset.sum_le_sum fun j _ ↦ (Finset.mem_Icc.mp (hm j)).2
            _ = (k - 1) * M N := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        have hcard_ge := card_shifted_inter_ge (S := ∑ j : Fin (k - 1), m j) A hAsub
        have hreal : (A.card : ℝ) ≤
            ((k - 1 : ℕ) : ℝ) * (M N : ℝ) + ((Am m).card : ℝ) := by
          have h1 : (A.card : ℝ) ≤ ((∑ j : Fin (k - 1), m j : ℕ) : ℝ) + ((Am m).card : ℝ) := by
            exact_mod_cast hcard_ge
          have h2 : ((∑ j : Fin (k - 1), m j : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (M N : ℝ) := by
            exact_mod_cast hsum_le
          linarith
        linarith
    obtain ⟨B', hB'sub_card, hB'inter⟩ := hN₀ N hNN₀ Am hAm_cond
    let I : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ ∀ m ∈ Fintype.piFinset B', n ∈ Am m)
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
    let B₀ : Fin ((k - 1) + 1) → Finset ℕ := Fin.snoc (α := fun _ ↦ Finset ℕ) B' I
    let B : Fin k → Finset ℕ := fun i ↦ B₀ (i.cast hk_eq.symm)
    have hB₀_sub : ∀ j : Fin ((k - 1) + 1), B₀ j ⊆ Finset.Icc 1 N := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · dsimp [B₀]
        rw [Fin.snoc_last]
        exact Finset.filter_subset _ _
      · intro r
        dsimp [B₀]
        rw [Fin.snoc_castSucc]
        exact (hB'sub_card r).1.trans (Finset.Icc_subset_Icc_right hMN_le_N)
    have hB₀_card : ∀ j : Fin ((k - 1) + 1), u ≤ (B₀ j).card := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · dsimp [B₀]
        rw [Fin.snoc_last]
        exact Nat.ceil_le.mpr ((hα_le_σ.trans hNinter).trans hB'inter)
      · intro r
        dsimp [B₀]
        rw [Fin.snoc_castSucc]
        exact Nat.ceil_le.mpr (hα_le_σ.trans (hB'sub_card r).2)
    refine ⟨B, fun i ↦ hB₀_sub (i.cast hk_eq.symm), ?_, fun i ↦ hB₀_card (i.cast hk_eq.symm)⟩
    intro x hx
    have hsum_cast : (∑ i : Fin k, B i) = ∑ j : Fin ((k - 1) + 1), B₀ j :=
      Fintype.sum_equiv (Fin.castOrderIso hk_eq.symm).toEquiv B B₀ fun _ ↦ rfl
    rw [hsum_cast, Fin.sum_univ_castSucc] at hx
    dsimp [B₀] at hx
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hx
    obtain ⟨s, hs, n, hnI, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨m, hm_mem, rfl⟩ := exists_mem_of_mem_sum_finset Finset.univ B' hs
    have hm_pi : m ∈ Fintype.piFinset B' :=
      Fintype.mem_piFinset.mpr fun j ↦ hm_mem j (Finset.mem_univ j)
    have hn_Am : n ∈ Am m := (Finset.mem_filter.mp hnI).2 m hm_pi
    obtain ⟨a, ha_filt, rfl⟩ := Finset.mem_image.mp hn_Am
    rw [Finset.mem_filter] at ha_filt
    have heq_a : (∑ j : Fin (k - 1), m j) + (a - ∑ j : Fin (k - 1), m j) = a := by omega
    rw [heq_a]
    exact ha_filt.1

/-- **Quantitative `k`-fold sumset existence in dense subsets of `{1, ..., N}`**: for `2 ≤ k`,
`0 < δ < 1`, and every `α < (1 / Real.log (1 / δ)) ^ (1 / (k - 1))`, there exists `N₀` such that
for all `N ≥ N₀` and every `A ⊆ Finset.Icc 1 N` with `δ * N ≤ A.card`, there exist `B₁, ..., B_k ⊆
Finset.Icc 1 N` with `B₁ + ⋯ + B_k ⊆ A` and `α * (Real.log N) ^ (1 / (k - 1)) ≤ (B i).card` for
every `i`. -/
theorem exists_sumset_of_card_ge {k : ℕ} {δ α : ℝ}
    (hk : 2 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα : α < (1 / Real.log (1 / δ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A ⊆ Finset.Icc 1 N, δ * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ B : Fin k → Finset ℕ,
        (∀ i, B i ⊆ Finset.Icc 1 N) ∧ (∑ i : Fin k, B i) ⊆ A ∧
        ∀ i, α * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ ((B i).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_le_phiK_div_rpow_log hk hδ0 hδ1 hα)
  refine ⟨N₀, fun N hN A hAsub hAcard ↦ ?_⟩
  have hceil : Nat.ceil (α * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ))) ≤ phiK k δ N :=
    Nat.ceil_le.mpr (hN₀ N hN)
  obtain ⟨B, hBsub, hBsum, hBcard⟩ := (le_phiK_iff (by omega : 1 ≤ k) hδ1.le).mp hceil A hAsub
    hAcard
  exact ⟨B, hBsub, hBsum, fun i ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr (hBcard i))⟩

/-- **General `k`-fold sumset `liminf` growth rate in `EReal` (Theorem 4.3, `main.tex:701-704`)**:
for `2 ≤ k` and `0 < δ < 1`,
`((1 / Real.log (1 / δ)) ^ (1 / (k - 1)) : EReal) ≤ liminf_{N → ∞}
(phiK k δ N / (log N) ^ (1 / (k - 1)))`. -/
theorem theoremB_general_form {k : ℕ} {δ : ℝ}
    (hk : 2 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (((1 / Real.log (1 / δ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) : ℝ) : EReal) ≤
      Filter.liminf
        (fun N : ℕ ↦
          (((phiK k δ N : ℝ) /
            (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) : ℝ) : EReal))
        Filter.atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.mp fun α hα_ereal ↦ ?_
  have hα : α < (1 / Real.log (1 / δ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
    EReal.coe_lt_coe_iff.mp hα_ereal
  refine Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ le_top) ?_
  filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_le_phiK_div_rpow_log hk hδ0 hδ1 hα] with N hN2 hphi
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrpow_pos : 0 < (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hlog_pos _
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hrpow_pos).mpr hphi)

/-- **General `k`-fold sumset `liminf` growth rate in `ℝ` (Theorem 4.3, `main.tex:701-704`)**:
for `2 ≤ k` and `0 < δ < 1`, under the real `Filter.liminf` upper-coboundedness guard,
`(1 / Real.log (1 / δ)) ^ (1 / (k - 1)) ≤ liminf_{N → ∞} (phiK k δ N / (log N) ^ (1 / (k - 1)))`. -/
theorem theoremB_general_form_real {k : ℕ} {δ : ℝ}
    (hk : 2 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (phiK k δ N : ℝ) / (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)))) :
    (1 / Real.log (1 / δ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤
      Filter.liminf
        (fun N : ℕ ↦ (phiK k δ N : ℝ) / (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)))
        Filter.atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun α hα ↦ ?_
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop 2,
      eventually_le_phiK_div_rpow_log hk hδ0 hδ1 hα] with N hN2 hphi
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrpow_pos : 0 < (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hlog_pos _
  exact (le_div_iff₀ hrpow_pos).mpr hphi

end QuantitativeSumsetBounds

/-! ### Part 3: Two-summand finite sumset growth rate and lower-rate conjecture -/

section TwoSummandGrowthRate

/-- **Two-summand finite sumset growth rate in `EReal` (Corollary C, `main.tex:308-311`)**:
for every `δ ∈ (0, 1)`, `((1 / Real.log (1 / δ)) : EReal) ≤ liminf_{N → ∞} (phi δ N / log N)`. -/
theorem finiteSumsetsGrowthRate {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (((1 / Real.log (1 / δ)) : ℝ) : EReal) ≤
      Filter.liminf
        (fun N : ℕ ↦ (((phi δ N : ℝ) / Real.log (N : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  have h := theoremB_general_form (by decide : 2 ≤ 2) hδ0 hδ1
  simpa only [Nat.reduceSub, Nat.cast_one, div_one, Real.rpow_one, phi_def] using h

/-- **Two-summand finite sumset growth rate in `ℝ` (Corollary C, `main.tex:308-311`)**:
for every `δ ∈ (0, 1)`, under the real `Filter.liminf` upper-coboundedness guard,
`1 / Real.log (1 / δ) ≤ liminf_{N → ∞} (phi δ N / log N)`. -/
theorem finiteSumsetsGrowthRate_real {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (phi δ N : ℝ) / Real.log (N : ℝ))) :
    1 / Real.log (1 / δ) ≤
      Filter.liminf (fun N : ℕ ↦ (phi δ N : ℝ) / Real.log (N : ℝ)) Filter.atTop := by
  have hcobdd' : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (phiK 2 δ N : ℝ) / (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ))) := by
    simpa only [Nat.reduceSub, Nat.cast_one, div_one, Real.rpow_one, phi_def] using hcobdd
  have h := theoremB_general_form_real (by decide : 2 ≤ 2) hδ0 hδ1 hcobdd'
  simpa only [Nat.reduceSub, Nat.cast_one, div_one, Real.rpow_one, phi_def] using h

/-- **Resolution of the lower-rate part of the Kra–Moreira–Richter–Robertson conjecture
(Conjecture 1.3 Eq. (1), `main.tex:278-283`)**: for every `δ ∈ (0, 1)`,
`0 < liminf_{N → ∞} (phi δ N / log N)` in `EReal`. -/
theorem finiteGrowthRateConjLower_of_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    FiniteGrowthRateConjLower δ := by
  rw [finiteGrowthRateConjLower_iff]
  have hlog_pos : 0 < Real.log (1 / δ) := by
    rw [one_div]
    exact Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  have hpos_ereal : (0 : EReal) < (((1 / Real.log (1 / δ)) : ℝ) : EReal) :=
    EReal.coe_pos.mpr (div_pos one_pos hlog_pos)
  exact hpos_ereal.trans_le (finiteSumsetsGrowthRate hδ0 hδ1)

/-- **Intended-domain specialization at `δ = 1 / 2`**: since `Real.log 2 < 1`, for all sufficiently
large `N` we have `Real.log N ≤ phi (1 / 2) N`, and every subset `A ⊆ Finset.Icc 1 N` with
`(N : ℝ) / 2 ≤ A.card` contains a sumset `B + C ⊆ A` with `B, C ⊆ Finset.Icc 1 N`,
`Real.log N ≤ B.card`, and `Real.log N ≤ C.card`. -/
theorem eventually_log_le_phi_half :
    ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (N : ℝ) ≤ (phi (1 / 2) N : ℝ) ∧
        ∀ A ⊆ Finset.Icc 1 N, (N : ℝ) / 2 ≤ (A.card : ℝ) →
          ∃ B C : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ C ⊆ Finset.Icc 1 N ∧
            ((B : Set ℕ) + (C : Set ℕ)) ⊆ (A : Set ℕ) ∧
            Real.log (N : ℝ) ≤ (B.card : ℝ) ∧ Real.log (N : ℝ) ≤ (C.card : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have hlt := Real.log_lt_log zero_lt_two Real.exp_one_gt_two
    rwa [Real.log_exp] at hlt
  have hα : (1 : ℝ) < (1 / Real.log (1 / (1 / 2 : ℝ))) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) := by
    norm_num [one_div]
    exact (one_lt_inv₀ hlog2_pos).mpr hlog2_lt_one
  have hev := eventually_le_phiK_div_rpow_log (by decide : 2 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα
  filter_upwards [hev] with N hN
  have hphi : Real.log (N : ℝ) ≤ (phi (1 / 2) N : ℝ) := by
    simpa only [Nat.reduceSub, Nat.cast_one, div_one, Real.rpow_one, one_mul, phi_def] using hN
  refine ⟨hphi, fun A hAsub hAcard ↦ ?_⟩
  have hceil : Nat.ceil (Real.log (N : ℝ)) ≤ phi (1 / 2) N := Nat.ceil_le.mpr hphi
  have hAcard' : (1 / 2 : ℝ) * (N : ℝ) ≤ (A.card : ℝ) := by linarith
  obtain ⟨B, C, hBsub, hCsub, hBCsum, hBcard, hCcard⟩ :=
    (le_phi_iff (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp hceil A hAsub hAcard'
  exact ⟨B, C, hBsub, hCsub, hBCsum,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hBcard),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hCcard)⟩

end TwoSummandGrowthRate

end Papers.arxiv_2606_07310
