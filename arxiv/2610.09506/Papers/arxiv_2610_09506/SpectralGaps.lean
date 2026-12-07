module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506 (v1),
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.ActiveRestriction

/-!
# Linear Dirichlet Energy Comparison and Two-Edge Spectral Gaps

This module establishes the linear block-to-two-edge Dirichlet energy comparison and the sharp
two-sided eigenvalue bounds for the simplicial switch chain $\mathbf{P}_2$ from `v4.tex`
(`arXiv:2610.09506v1`).

## Main declarations

- `Papers.arxiv_2610_09506.linear_comparison`,
  `Papers.arxiv_2610_09506.intro_linear_comparison`.
- `Papers.arxiv_2610_09506.two_edge_eigenvalue`,
  `Papers.arxiv_2610_09506.intro_two_edge_eigenvalue`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506v1`):
  - `\label{prop:linear-comparison}`,
    `\label{thm:intro-linear-comparison}`:
    `linear_comparison`, `intro_linear_comparison`.
  - `\label{thm:two-edge-eigenvalue}`, `\label{thm:intro-two-edge-eigenvalue}`:
    `two_edge_eigenvalue`, `intro_two_edge_eigenvalue`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### Linear Energy Comparison and Sharp Two-Edge Eigenvalue Bounds -/

section LinearComparisonAndTwoEdgeGap

private theorem local_linear_poincare_good {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k ℓ : ℕ} (hℓ_ge_k0 : k0Cutoff ≤ ℓ) (hℓ_le_k : ℓ ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g₀ : ((switchComplex d).link σ).Level k → ℝ) :
    probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
      (fun ρ ↦ if IsGoodRestriction d σ ρ.1 then
        probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
          (liftSlice hσ hℓ_le_k ρ g₀) else 0) ≤
      degTenConst * (ℓ : ℝ) *
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k 2) g₀ := by
  have hpure := isPureOfDim_switchComplex hd
  have hY : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link hpure hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hπ_r := ((switchComplex d).link σ).isProbDist_faceProb hY (Nat.sub_le k ℓ)
  have hℓ2 : 2 ≤ ℓ := (by rw [k0Cutoff_def]; norm_num : 2 ≤ k0Cutoff).trans hℓ_ge_k0
  rw [dirichlet_energy_decomposition_energy hpure hℓ2 hℓ_le_k hk hσ g₀, ← probExpect_smul]
  refine probExpect_mono hπ_r.nonneg fun ρ ↦ ?_
  have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
  have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
  obtain ⟨hdisj, hunion, hρcard⟩ :=
    (SimplicialComplex.mem_link_level_iff hσX (k - ℓ) ρ.1).mp ρ.2
  have hσρ_lvl : σ ∪ ρ.1 ∈ (switchComplex d).level (edgeCount d - ℓ) :=
    ((switchComplex d).mem_level_iff _ _).mpr
      ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hρcard]; omega⟩
  have hY_ρ : ((switchComplex d).link (σ ∪ ρ.1)).IsPureOfDim ℓ := by
    have hp := (switchComplex d).isPureOfDim_link hpure hσρ_lvl (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self (hℓ_le_k.trans hk)] at hp
  have hE2_nn : 0 ≤ dirichletEnergy (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
      (((switchComplex d).link (σ ∪ ρ.1)).downUpWalk ℓ 2) (liftSlice hσ hℓ_le_k ρ g₀) :=
    dirichletEnergy_nonneg
      (((switchComplex d).link (σ ∪ ρ.1)).isProbDist_faceProb hY_ρ le_rfl).nonneg
      (((switchComplex d).link (σ ∪ ρ.1)).isStochasticMatrix_downUpWalk hY_ρ hℓ2).nonneg _
  by_cases hgood : IsGoodRestriction d σ ρ.1
  · rw [ite_eq_left hgood]
    obtain ⟨hd_mod, hm_mod, hσ_mod⟩ :=
      isGraphical_modifiedResDeg hd (hℓ_le_k.trans hk) hσρ_lvl
    have hΔ_mod : maxDegree (modifiedResDeg d (σ ∪ ρ.1)) ≤ 10 := by
      rw [maxDegree_def]
      refine Finset.sup_le fun u _ ↦ ?_
      have hu := isGoodRestriction_def d σ ρ.1 ▸ hgood
      exact hu u
    have hpoin10 := degree_ten_poincare hd_mod hΔ_mod hℓ_ge_k0
      (by omega : ℓ ≤ edgeCount (modifiedResDeg d (σ ∪ ρ.1))) hσ_mod
      (liftSlice hσ hℓ_le_k ρ g₀ ∘ activeLinkLevelEquiv hd (hℓ_le_k.trans hk) hσρ_lvl ℓ)
    rwa [probVar_activeLink_eq hd (hℓ_le_k.trans hk) hσρ_lvl,
      dirichletEnergy_activeLink_eq hd hℓ2 (hℓ_le_k.trans hk) hσρ_lvl] at hpoin10
  · rw [ite_eq_right hgood]
    exact mul_nonneg (mul_nonneg degTenConst_pos.le (Nat.cast_nonneg _)) hE2_nn

private theorem local_linear_poincare_bad_swap {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k ℓ : ℕ} (hℓ_le_k : ℓ ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g₀ : ((switchComplex d).link σ).Level k → ℝ) :
    (∑ ρ : ((switchComplex d).link σ).Level (k - ℓ),
      if ¬ IsGoodRestriction d σ ρ.1 then
        ∑ η' : ((switchComplex d).link (σ ∪ ρ.1)).Level ℓ,
          (((switchComplex d).link σ).faceProb k (k - ℓ) ρ *
            ((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ η') *
            (liftSlice hσ hℓ_le_k ρ g₀ η') ^ 2
      else 0) =
    ∑ η : ((switchComplex d).link σ).Level k,
      ((switchComplex d).link σ).faceProb k k η * g₀ η ^ 2 *
        ((((η.1.powersetCard (k - ℓ)).filter
          (fun ρ₀ ↦ ¬ IsGoodRestriction d σ ρ₀)).card : ℝ) /
          (Nat.choose k (k - ℓ) : ℝ)) := by
  have hpure := isPureOfDim_switchComplex hd
  have hinner_eq : ∀ ρ : ((switchComplex d).link σ).Level (k - ℓ),
      (if ¬ IsGoodRestriction d σ ρ.1 then
        ∑ η' : ((switchComplex d).link (σ ∪ ρ.1)).Level ℓ,
          (((switchComplex d).link σ).faceProb k (k - ℓ) ρ *
            ((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ η') *
            (liftSlice hσ hℓ_le_k ρ g₀ η') ^ 2
      else 0) =
      ∑ η : ((switchComplex d).link σ).Level k,
        if ρ.1 ⊆ η.1 ∧ ¬ IsGoodRestriction d σ ρ.1 then
          (((switchComplex d).link σ).faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
            g₀ η ^ 2
        else 0 := fun ρ ↦ by
    by_cases hb : ¬ IsGoodRestriction d σ ρ.1
    · rw [ite_eq_left hb]
      have hrhs :
          (∑ η : ((switchComplex d).link σ).Level k,
            if ρ.1 ⊆ η.1 ∧ ¬ IsGoodRestriction d σ ρ.1 then
              (((switchComplex d).link σ).faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
                g₀ η ^ 2
            else 0) =
          ∑ η ∈ univ.filter (fun η : ((switchComplex d).link σ).Level k ↦ ρ.1 ⊆ η.1),
            (((switchComplex d).link σ).faceProb k k η / (Nat.choose k (k - ℓ) : ℝ)) *
              g₀ η ^ 2 := by
        rw [← sum_filter]
        exact sum_congr (by ext η; simp [hb]) fun _ _ ↦ rfl
      rw [hrhs]
      refine sum_bij
        (fun η' _ ↦ ⟨ρ.1 ∪ η'.1, union_mem_link_level hσ hℓ_le_k ρ.2 η'.2⟩)
        (fun η' _ ↦ mem_filter.mpr ⟨mem_univ _, subset_union_left⟩)
        (fun η₁ _ η₂ _ heq ↦ by
          have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
          have hρL := (((switchComplex d).link σ).mem_level_iff (k - ℓ) ρ.1).mp ρ.2 |>.1
          have hll := SimplicialComplex.link_link hσX hρL
          have hd1 : Disjoint ρ.1 η₁.1 := by
            have hm : η₁.1 ∈ (((switchComplex d).link σ).link ρ.1).level ℓ := by
              rw [hll]; exact η₁.2
            exact ((SimplicialComplex.mem_link_level_iff hρL ℓ η₁.1).mp hm).1
          have hd2 : Disjoint ρ.1 η₂.1 := by
            have hm : η₂.1 ∈ (((switchComplex d).link σ).link ρ.1).level ℓ := by
              rw [hll]; exact η₂.2
            exact ((SimplicialComplex.mem_link_level_iff hρL ℓ η₂.1).mp hm).1
          apply Subtype.ext
          rw [← union_sdiff_cancel_left hd1, Subtype.mk.inj heq,
            union_sdiff_cancel_left hd2])
        (fun η hη ↦ by
          have hsub := (mem_filter.mp hη).2
          exact ⟨⟨η.1 \ ρ.1, sdiff_mem_link_union_level hσ hℓ_le_k η.2 ρ.2 hsub⟩,
            mem_univ _, Subtype.ext (union_sdiff_of_subset hsub)⟩)
        (fun η' _ ↦ by
          let η : ((switchComplex d).link σ).Level k :=
            ⟨ρ.1 ∪ η'.1, union_mem_link_level hσ hℓ_le_k ρ.2 η'.2⟩
          have hprob_eq :=
            dirichlet_energy_decomposition_prob hpure hℓ_le_k hk hσ η ρ subset_union_left
          have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
          have hρL := (((switchComplex d).link σ).mem_level_iff (k - ℓ) ρ.1).mp ρ.2 |>.1
          have hm : η'.1 ∈ (((switchComplex d).link σ).link ρ.1).level ℓ := by
            rw [SimplicialComplex.link_link hσX hρL]; exact η'.2
          have hd_η' := ((SimplicialComplex.mem_link_level_iff hρL ℓ η'.1).mp hm).1
          have hsdiff_eq :
              (⟨η.1 \ ρ.1, sdiff_mem_link_union_level hσ hℓ_le_k η.2 ρ.2
                subset_union_left⟩ : ((switchComplex d).link (σ ∪ ρ.1)).Level ℓ) = η' :=
            Subtype.ext (union_sdiff_cancel_left hd_η')
          rw [hsdiff_eq] at hprob_eq
          rw [← hprob_eq, liftSlice_apply])
    · rw [ite_eq_right hb]
      symm
      exact sum_eq_zero fun η _ ↦ by simp [hb]
  rw [sum_congr rfl fun ρ _ ↦ hinner_eq ρ, sum_comm]
  refine sum_congr rfl fun η _ ↦ ?_
  have hηL := (((switchComplex d).link σ).mem_level_iff k η.1).mp η.2 |>.1
  have hcard_ρ :
      (univ.filter (fun ρ : ((switchComplex d).link σ).Level (k - ℓ) ↦
        ρ.1 ⊆ η.1 ∧ ¬ IsGoodRestriction d σ ρ.1)).card =
      ((η.1.powersetCard (k - ℓ)).filter (fun ρ₀ ↦ ¬ IsGoodRestriction d σ ρ₀)).card := by
    refine card_bij (fun ρ _ ↦ ρ.1)
      (fun ρ hρ ↦ by
        obtain ⟨_, hsub, hb⟩ := mem_filter.mp hρ
        have hρc := (((switchComplex d).link σ).mem_level_iff (k - ℓ) ρ.1).mp ρ.2 |>.2
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hρc⟩, hb⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ρ₀ hρ₀ ↦ by
        obtain ⟨hpow, hb⟩ := mem_filter.mp hρ₀
        obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hpow
        have hmem : ρ₀ ∈ ((switchComplex d).link σ).level (k - ℓ) :=
          (((switchComplex d).link σ).mem_level_iff (k - ℓ) ρ₀).mpr
            ⟨((switchComplex d).link σ).down_closed hηL hsub, hc⟩
        exact ⟨⟨ρ₀, hmem⟩, mem_filter.mpr ⟨mem_univ _, hsub, hb⟩, rfl⟩)
  rw [← sum_filter, sum_const, hcard_ρ, nsmul_eq_mul]
  ring

private theorem local_linear_poincare_bad {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k ℓ : ℕ} (hℓ_low : 10 ^ 6 * maxDegree d ^ 4 ≤ ℓ) (hℓ_sq : ℓ ^ 2 ≤ k)
    (hℓ_le_k : ℓ ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {g₀ : ((switchComplex d).link σ).Level k → ℝ}
    (hg₀_mean : probExpect (((switchComplex d).link σ).faceProb k k) g₀ = 0) :
    probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
      (fun ρ ↦ if ¬ IsGoodRestriction d σ ρ.1 then
        probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
          (liftSlice hσ hℓ_le_k ρ g₀) else 0) ≤
      ((ℓ : ℝ) / (4 * (k : ℝ))) * probVar (((switchComplex d).link σ).faceProb k k) g₀ := by
  have hpure := isPureOfDim_switchComplex hd
  have hY : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link hpure hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hπk := ((switchComplex d).link σ).isProbDist_faceProb hY le_rfl
  have hπ_r := ((switchComplex d).link σ).isProbDist_faceProb hY (Nat.sub_le k ℓ)
  have hstep_sm :
      probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
        (fun ρ ↦ if ¬ IsGoodRestriction d σ ρ.1 then
          probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
            (liftSlice hσ hℓ_le_k ρ g₀) else 0) ≤
      ∑ ρ : ((switchComplex d).link σ).Level (k - ℓ),
        if ¬ IsGoodRestriction d σ ρ.1 then
          ∑ η' : ((switchComplex d).link (σ ∪ ρ.1)).Level ℓ,
            (((switchComplex d).link σ).faceProb k (k - ℓ) ρ *
              ((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ η') *
              (liftSlice hσ hℓ_le_k ρ g₀ η') ^ 2
        else 0 := by
    rw [probExpect_def]
    refine sum_le_sum fun ρ _ ↦ ?_
    by_cases hb : ¬ IsGoodRestriction d σ ρ.1
    · rw [ite_eq_left hb, ite_eq_left hb]
      have hσX := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.1
      have hσcard := ((switchComplex d).mem_level_iff _ σ).mp hσ |>.2
      obtain ⟨hdisj, hunion, hρcard⟩ :=
        (SimplicialComplex.mem_link_level_iff hσX (k - ℓ) ρ.1).mp ρ.2
      have hσρ_lvl : σ ∪ ρ.1 ∈ (switchComplex d).level (edgeCount d - ℓ) :=
        ((switchComplex d).mem_level_iff _ _).mpr
          ⟨hunion, by rw [card_union_of_disjoint hdisj, hσcard, hρcard]; omega⟩
      have hY_ρ : ((switchComplex d).link (σ ∪ ρ.1)).IsPureOfDim ℓ := by
        have hp := (switchComplex d).isPureOfDim_link hpure hσρ_lvl (Nat.sub_le _ _)
        rwa [Nat.sub_sub_self (hℓ_le_k.trans hk)] at hp
      have hvar_le : probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
          (liftSlice hσ hℓ_le_k ρ g₀) ≤
          weightedNormSq (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
            (liftSlice hσ hℓ_le_k ρ g₀) := by
        rw [probVar_eq_weightedNormSq_sub_sq
          (((switchComplex d).link (σ ∪ ρ.1)).isProbDist_faceProb hY_ρ le_rfl)]
        linarith [sq_nonneg (probExpect (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
          (liftSlice hσ hℓ_le_k ρ g₀))]
      calc ((switchComplex d).link σ).faceProb k (k - ℓ) ρ *
            probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
              (liftSlice hσ hℓ_le_k ρ g₀)
          ≤ ((switchComplex d).link σ).faceProb k (k - ℓ) ρ *
              weightedNormSq (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
                (liftSlice hσ hℓ_le_k ρ g₀) :=
            mul_le_mul_of_nonneg_left hvar_le (hπ_r.nonneg ρ)
        _ = _ := by
            rw [weightedNormSq_def, mul_sum]
            exact sum_congr rfl fun η' _ ↦ by ring
    · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]
  calc probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
        (fun ρ ↦ if ¬ IsGoodRestriction d σ ρ.1 then
          probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
            (liftSlice hσ hℓ_le_k ρ g₀) else 0)
      ≤ _ := hstep_sm
    _ = ∑ η : ((switchComplex d).link σ).Level k,
          ((switchComplex d).link σ).faceProb k k η * g₀ η ^ 2 *
            ((((η.1.powersetCard (k - ℓ)).filter
              (fun ρ₀ ↦ ¬ IsGoodRestriction d σ ρ₀)).card : ℝ) /
              (Nat.choose k (k - ℓ) : ℝ)) :=
        local_linear_poincare_bad_swap hd hℓ_le_k hk hσ g₀
    _ ≤ ∑ η : ((switchComplex d).link σ).Level k,
          ((switchComplex d).link σ).faceProb k k η * g₀ η ^ 2 *
            ((ℓ : ℝ) / (4 * (k : ℝ))) := by
        refine sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left
          (good_restriction_probability hd hk hℓ_low hℓ_sq hσ η)
          (mul_nonneg (hπk.nonneg η) (sq_nonneg _))
    _ = ((ℓ : ℝ) / (4 * (k : ℝ))) *
          probVar (((switchComplex d).link σ).faceProb k k) g₀ := by
        rw [probVar_eq_weightedNormSq_of_mean_zero hπk hg₀_mean, weightedNormSq_def,
          mul_sum]
        exact sum_congr rfl fun η _ ↦ by ring

private theorem local_linear_poincare {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk_low : k0Cutoff ^ 2 * maxDegree d ^ 8 ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (g : ((switchComplex d).link σ).Level k → ℝ) :
    probVar (((switchComplex d).link σ).faceProb k k) g ≤
      4 * degTenConst * (k : ℝ) *
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k 2) g := by
  have hpure := isPureOfDim_switchComplex hd
  have hY : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link hpure hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hπk := ((switchComplex d).link σ).isProbDist_faceProb hY le_rfl
  rcases Nat.eq_zero_or_pos (maxDegree d) with hΔ0 | hΔ_pos
  · have hm0 : edgeCount d = 0 := by
      rw [edgeCount_def]
      have h0 : ∑ v : V, d v = 0 :=
        sum_eq_zero fun v _ ↦ Nat.le_zero.mp (hΔ0 ▸ le_maxDegree d v)
      rw [h0]
    have hk0 : k = 0 := by omega
    subst hk0
    have hsub : Subsingleton (((switchComplex d).link σ).Level 0) :=
      ⟨fun x y ↦ Subtype.ext (by
        have hx := (((switchComplex d).link σ).mem_level_iff 0 x.1).mp x.2 |>.2
        have hy := (((switchComplex d).link σ).mem_level_iff 0 y.1).mp y.2 |>.2
        exact (card_eq_zero.mp hx).trans (card_eq_zero.mp hy).symm)⟩
    rw [probVar_eq_half_sum_sq_sub hπk]
    have hsum0 : ∑ x : ((switchComplex d).link σ).Level 0,
        ∑ y : ((switchComplex d).link σ).Level 0,
          ((switchComplex d).link σ).faceProb 0 0 x *
            ((switchComplex d).link σ).faceProb 0 0 y * (g x - g y) ^ 2 = 0 :=
      sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by rw [hsub.elim x y, sub_self]; ring
    rw [hsum0]; simp
  · let μg := probExpect (((switchComplex d).link σ).faceProb k k) g
    let g₀ : ((switchComplex d).link σ).Level k → ℝ := fun η ↦ g η - μg
    have hg₀_mean : probExpect (((switchComplex d).link σ).faceProb k k) g₀ = 0 := by
      change probExpect _ (g - fun _ ↦ μg) = 0
      rw [probExpect_sub, probExpect_const hπk, sub_self]
    rw [← probVar_sub_const hπk g μg, ← dirichletEnergy_sub_const _ _ g μg]
    set ℓ := k0Cutoff * maxDegree d ^ 4
    have hℓ_ge_k0 : k0Cutoff ≤ ℓ :=
      le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hΔ_pos)
    have hℓ_pos : 1 ≤ ℓ := (by rw [k0Cutoff_def]; norm_num : 1 ≤ k0Cutoff).trans hℓ_ge_k0
    have hℓ_low : 10 ^ 6 * maxDegree d ^ 4 ≤ ℓ := by
      dsimp [ℓ]; rw [k0Cutoff_def]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hℓ_sq : ℓ ^ 2 ≤ k :=
      (by dsimp [ℓ]; ring : ℓ ^ 2 = k0Cutoff ^ 2 * maxDegree d ^ 8) ▸ hk_low
    have hℓ_le_k : ℓ ≤ k := by nlinarith
    have hk_pos : 0 < (k : ℝ) := by
      have : 1 ≤ k := hℓ_pos.trans hℓ_le_k
      positivity
    have hℓ_r_pos : 0 < (ℓ : ℝ) := by positivity
    have hpoin_ℓ := higher_order_poincare hd hℓ_pos hℓ_low hℓ_le_k hk hσ g₀
    have hsplit :
        probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
          (fun ρ ↦ probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
            (liftSlice hσ hℓ_le_k ρ g₀)) =
        probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
          (fun ρ ↦ if IsGoodRestriction d σ ρ.1 then
            probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
              (liftSlice hσ hℓ_le_k ρ g₀) else 0) +
        probExpect (((switchComplex d).link σ).faceProb k (k - ℓ))
          (fun ρ ↦ if ¬ IsGoodRestriction d σ ρ.1 then
            probVar (((switchComplex d).link (σ ∪ ρ.1)).faceProb ℓ ℓ)
              (liftSlice hσ hℓ_le_k ρ g₀) else 0) := by
      rw [← probExpect_add]
      congr 1; funext ρ
      by_cases hgood : IsGoodRestriction d σ ρ.1 <;> simp [hgood]
    have hE_le :
        dirichletEnergy (((switchComplex d).link σ).faceProb k k)
          (((switchComplex d).link σ).downUpWalk k ℓ) g₀ ≤
        degTenConst * (ℓ : ℝ) *
          dirichletEnergy (((switchComplex d).link σ).faceProb k k)
            (((switchComplex d).link σ).downUpWalk k 2) g₀ +
          ((ℓ : ℝ) / (4 * (k : ℝ))) *
            probVar (((switchComplex d).link σ).faceProb k k) g₀ := by
      rw [dirichlet_energy_decomposition_var hpure hℓ_le_k hk hσ g₀, hsplit]
      exact add_le_add (local_linear_poincare_good hd hℓ_ge_k0 hℓ_le_k hk hσ g₀)
        (local_linear_poincare_bad hd hℓ_low hℓ_sq hℓ_le_k hk hσ hg₀_mean)
    have hcomb :
        probVar (((switchComplex d).link σ).faceProb k k) g₀ ≤
          2 * degTenConst * (k : ℝ) *
            dirichletEnergy (((switchComplex d).link σ).faceProb k k)
              (((switchComplex d).link σ).downUpWalk k 2) g₀ +
            (1 / 2 : ℝ) * probVar (((switchComplex d).link σ).faceProb k k) g₀ := by
      calc probVar (((switchComplex d).link σ).faceProb k k) g₀
          ≤ (2 * (k : ℝ) / (ℓ : ℝ)) *
              dirichletEnergy (((switchComplex d).link σ).faceProb k k)
                (((switchComplex d).link σ).downUpWalk k ℓ) g₀ := hpoin_ℓ
        _ ≤ (2 * (k : ℝ) / (ℓ : ℝ)) *
              (degTenConst * (ℓ : ℝ) *
                dirichletEnergy (((switchComplex d).link σ).faceProb k k)
                  (((switchComplex d).link σ).downUpWalk k 2) g₀ +
                ((ℓ : ℝ) / (4 * (k : ℝ))) *
                  probVar (((switchComplex d).link σ).faceProb k k) g₀) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
        _ = 2 * degTenConst * (k : ℝ) *
              dirichletEnergy (((switchComplex d).link σ).faceProb k k)
                (((switchComplex d).link σ).downUpWalk k 2) g₀ +
              (1 / 2 : ℝ) * probVar (((switchComplex d).link σ).faceProb k k) g₀ := by
            field_simp [hℓ_r_pos.ne', hk_pos.ne']; ring
    linarith

private theorem link_empty_linear_comparison {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk2 : 2 ≤ k) (hk_low : k0Cutoff ^ 2 * maxDegree d ^ 8 ≤ k) (hk : k ≤ edgeCount d)
    (hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (edgeCount d - edgeCount d))
    (g : ((switchComplex d).link ∅).Level (edgeCount d) → ℝ) :
    dirichletEnergy (((switchComplex d).link ∅).faceProb (edgeCount d) (edgeCount d))
      (((switchComplex d).link ∅).downUpWalk (edgeCount d) k) g ≤
      4 * degTenConst * (k : ℝ) *
        dirichletEnergy (((switchComplex d).link ∅).faceProb (edgeCount d) (edgeCount d))
          (((switchComplex d).link ∅).downUpWalk (edgeCount d) 2) g := by
  have hpure := isPureOfDim_switchComplex hd
  rw [dirichlet_energy_decomposition_var hpure hk le_rfl hempty g,
    dirichlet_energy_decomposition_energy hpure hk2 hk le_rfl hempty g,
    ← probExpect_smul]
  have hY0 : ((switchComplex d).link ∅).IsPureOfDim (edgeCount d) := by
    rw [SimplicialComplex.link_empty]; exact hpure
  refine probExpect_mono
    (((switchComplex d).link ∅).isProbDist_faceProb hY0 (Nat.sub_le _ k)).nonneg
    fun σ ↦ ?_
  obtain ⟨_, hunion, hσcard⟩ :=
    (SimplicialComplex.mem_link_level_iff (by simp : (∅ : Finset (Sym2 V)) ∈ switchComplex d)
      (edgeCount d - k) σ.1).mp σ.2
  have hσ_lvl : ∅ ∪ σ.1 ∈ (switchComplex d).level (edgeCount d - k) :=
    ((switchComplex d).mem_level_iff _ _).mpr ⟨hunion, by simpa using hσcard⟩
  exact local_linear_poincare hd hk_low hk hσ_lvl (liftSlice hempty hk σ g)

/-- Linear Dirichlet energy comparison for block switch walks:
there exist absolute constants $C, C' > 0$ such that for every graphical degree sequence
$\mathbf{d}$, every integer $k$ with $C \Delta^8 \le k \le m$, and every
$f \in \ell^2(\mathcal{R}_{\mathbf{d}}(m), \pi_m)$,
$$\mathcal{E}_{\mathbf{P}_k}(f, f) \le C' k \, \mathcal{E}_{\mathbf{P}_2}(f, f).$$ -/
theorem linear_comparison.{u} :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        SimpleGraph.IsGraphical d →
        ∀ {k : ℕ}, C * (maxDegree d : ℝ) ^ 8 ≤ (k : ℝ) → k ≤ edgeCount d →
        ∀ f : (switchComplex d).Level (edgeCount d) → ℝ,
          dirichletEnergy ((switchComplex d).faceProb (edgeCount d) (edgeCount d))
            ((switchComplex d).downUpWalk (edgeCount d) k) f ≤
            C' * (k : ℝ) *
              dirichletEnergy ((switchComplex d).faceProb (edgeCount d) (edgeCount d))
                ((switchComplex d).downUpWalk (edgeCount d) 2) f := by
  refine ⟨(k0Cutoff : ℝ) ^ 2, 4 * degTenConst,
    by rw [k0Cutoff_def]; positivity, mul_pos (by norm_num) degTenConst_pos, ?_⟩
  intro V instFV instDV d hd k hkC hk
  have hpure := isPureOfDim_switchComplex hd
  have hkC_nat : k0Cutoff ^ 2 * maxDegree d ^ 8 ≤ k := by exact_mod_cast hkC
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · set m := edgeCount d
    intro f
    have hid : ∀ x y : (switchComplex d).Level m, x ≠ y →
        (switchComplex d).downUpWalk m 0 x y = 0 := by
      intro x y hxy
      rw [(switchComplex d).downUpWalk_apply, Nat.sub_zero]
      have h0 : ∑ ρ : (switchComplex d).Level m,
          (if ρ.1 ⊆ x.1 ∧ ρ.1 ⊆ y.1 then
            1 / ((((switchComplex d).link ρ.1).level 0).card : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun ρ _ ↦ ?_
        have hnot : ¬ (ρ.1 ⊆ x.1 ∧ ρ.1 ⊆ y.1) := by
          rintro ⟨h1, h2⟩
          have hcρ := ((switchComplex d).mem_level_iff m ρ.1).mp ρ.2 |>.2
          have hcx := ((switchComplex d).mem_level_iff m x.1).mp x.2 |>.2
          have hcy := ((switchComplex d).mem_level_iff m y.1).mp y.2 |>.2
          have hx_eq : ρ = x := Subtype.ext (eq_of_subset_of_card_le h1 (by omega))
          have hy_eq : ρ = y := Subtype.ext (eq_of_subset_of_card_le h2 (by omega))
          exact hxy (hx_eq.symm.trans hy_eq)
        rw [ite_eq_right hnot]
      rw [h0, mul_zero]
    have hE0 : dirichletEnergy ((switchComplex d).faceProb m m)
        ((switchComplex d).downUpWalk m 0) f = 0 := by
      rw [dirichletEnergy_def]
      have hs0 : ∑ x : (switchComplex d).Level m, ∑ y : (switchComplex d).Level m,
          (switchComplex d).faceProb m m x * (switchComplex d).downUpWalk m 0 x y *
            (f x - f y) ^ 2 = 0 :=
        sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [hid x y hxy]; ring
      rw [hs0, mul_zero]
    rw [hE0]; simp
  · intro f
    have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos (by omega)
    have hk2 : 2 ≤ k := by
      have : 1 ≤ maxDegree d ^ 8 := one_le_pow₀ hΔ
      have hk0_sq : 2 ≤ k0Cutoff ^ 2 := by rw [k0Cutoff_def]; norm_num
      nlinarith
    have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (edgeCount d - edgeCount d) := by
      simp
    have hall := link_empty_linear_comparison hd hk2 hkC_nat hk hempty
    rw [SimplicialComplex.link_empty] at hall
    exact hall f

/-- Introduction statement of the linear block-to-two-edge Dirichlet energy comparison. -/
theorem intro_linear_comparison.{u} :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        SimpleGraph.IsGraphical d →
        ∀ {k : ℕ}, C * (maxDegree d : ℝ) ^ 8 ≤ (k : ℝ) → k ≤ edgeCount d →
        ∀ f : (switchComplex d).Level (edgeCount d) → ℝ,
          dirichletEnergy ((switchComplex d).faceProb (edgeCount d) (edgeCount d))
            ((switchComplex d).downUpWalk (edgeCount d) k) f ≤
            C' * (k : ℝ) *
              dirichletEnergy ((switchComplex d).faceProb (edgeCount d) (edgeCount d))
                ((switchComplex d).downUpWalk (edgeCount d) 2) f :=
  linear_comparison

private theorem indicator_edge_prob_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    (hΔ : 1 ≤ maxDegree d) (hm_ge_6Δ2 : 6 * maxDegree d ^ 2 ≤ edgeCount d)
    {η₀ : Finset (Sym2 V)} (hη₀ : η₀ ∈ (switchComplex d).level (edgeCount d))
    {e₀ : Sym2 V} (he₀_η₀ : e₀ ∈ η₀) :
    let g : (switchComplex d).Level (edgeCount d) → ℝ := fun η ↦ if e₀ ∈ η.1 then 1 else 0
    let p : ℝ := probExpect ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) g
    0 < p ∧ p ≤ 1 / 3 ∧
      probVar ((switchComplex d).faceProb (edgeCount d) (edgeCount d)) g = p * (1 - p) := by
  have hpure := isPureOfDim_switchComplex hd
  have hreal_η₀ := (mem_switchComplex_level_top_iff hd η₀).mp hη₀
  have hnd_e₀ : ¬ e₀.IsDiag :=
    (isLooplessEdgeSet_def η₀ ▸ (isRealizationEdgeSet_def d η₀ ▸ hreal_η₀).1) e₀ he₀_η₀
  set m := edgeCount d
  have hπm_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  intro g p
  have hp_eq_card :
      p = ((univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1)).card : ℝ) /
        (((switchComplex d).level m).card : ℝ) := by
    rw [show p = probExpect ((switchComplex d).faceProb m m) g from rfl, probExpect_def]
    simp_rw [(switchComplex d).faceProb_top m, show ∀ η : (switchComplex d).Level m,
      g η = if e₀ ∈ η.1 then 1 else 0 from fun _ ↦ rfl]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hp_pos : 0 < p := by
    rw [hp_eq_card]
    have hcnt_pos : 0 < (univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1)).card :=
      card_pos.mpr ⟨⟨η₀, hη₀⟩, mem_filter.mpr ⟨mem_univ _, he₀_η₀⟩⟩
    have htot_pos : 0 < ((switchComplex d).level m).card := card_pos.mpr ⟨η₀, hη₀⟩
    positivity
  have hp_le_third : p ≤ 1 / 3 := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd_e₀
      have hempty : (∅ : Finset (Sym2 V)) ∈ (switchComplex d).level (m - m) := by simp
      have hne_vp : Nonempty (ValidPairing d ∅) := validPairing_nonempty hd le_rfl hempty
      let g' : ((switchComplex d).link ∅).Level m → ℝ :=
        fun η ↦ if s(u, v) ∈ η.1 then 1 else 0
      have hc_eq :
          ((switchComplex d).level m).card = (((switchComplex d).link ∅).level m).card := by
        rw [SimplicialComplex.link_empty]
      let e0 : (switchComplex d).Level m ≃ ((switchComplex d).link ∅).Level m :=
        { toFun := fun x ↦
            ⟨x.1, by
              let x0 : Finset (Sym2 V) := x.1
              have hx : x0 ∈ (switchComplex d).level m := x.2
              rwa [SimplicialComplex.link_empty]⟩
          invFun := fun y ↦
            ⟨y.1, by
              let y0 : Finset (Sym2 V) := y.1
              have hy : y0 ∈ ((switchComplex d).link ∅).level m := y.2
              rwa [SimplicialComplex.link_empty] at hy⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hp_link : p = probExpect (((switchComplex d).link ∅).faceProb m m) g' := by
        rw [show p = probExpect ((switchComplex d).faceProb m m) g from rfl,
          probExpect_def, probExpect_def]
        refine Fintype.sum_equiv e0 _ _ fun x ↦ ?_
        rw [SimplicialComplex.faceProb_top, SimplicialComplex.faceProb_top, hc_eq]
        rfl
      rw [hp_link, ← probExpect_projPairing hd le_rfl hempty g']
      have hvp_card :
          probExpect (validPairingProb d ∅)
            (fun X ↦ g' ⟨projPairing X.1, projPairing_mem_link_level hd le_rfl hempty X.2⟩) =
            ((univ.filter (fun X : ValidPairing d ∅ ↦ s(u, v) ∈ projPairing X.1)).card : ℝ) /
              (Fintype.card (ValidPairing d ∅) : ℝ) := by
        rw [probExpect_def]
        simp_rw [validPairingProb_apply, show ∀ X : ValidPairing d ∅,
          g' ⟨projPairing X.1, projPairing_mem_link_level hd le_rfl hempty X.2⟩ =
            if s(u, v) ∈ projPairing X.1 then 1 else 0 from fun _ ↦ rfl]
        simp only [mul_ite, mul_one, mul_zero]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        ring
      rw [hvp_card]
      have hcnt := card_projPairing_mem_le hd le_rfl hΔ hempty huv
      have h3Δ2 : 3 * maxDegree d ^ 2 ≤ 2 * m - 2 - 4 * maxDegree d ^ 2 := by
        have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
        omega
      have h3_mul :
          3 * (univ.filter (fun X : ValidPairing d ∅ ↦ s(u, v) ∈ projPairing X.1)).card ≤
            Fintype.card (ValidPairing d ∅) := by
        have hΔ2_pos : 0 < maxDegree d ^ 2 := by positivity
        apply Nat.le_of_mul_le_mul_left _ hΔ2_pos
        calc maxDegree d ^ 2 *
              (3 * (univ.filter (fun X : ValidPairing d ∅ ↦ s(u, v) ∈ projPairing X.1)).card)
            = (3 * maxDegree d ^ 2) *
                (univ.filter (fun X : ValidPairing d ∅ ↦ s(u, v) ∈ projPairing X.1)).card := by
              ring
          _ ≤ (2 * m - 2 - 4 * maxDegree d ^ 2) *
                (univ.filter (fun X : ValidPairing d ∅ ↦ s(u, v) ∈ projPairing X.1)).card :=
              Nat.mul_le_mul_right _ h3Δ2
          _ ≤ maxDegree d ^ 2 * Fintype.card (ValidPairing d ∅) := hcnt
      have hQ_pos : 0 < (Fintype.card (ValidPairing d ∅) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [div_le_div_iff₀ hQ_pos (by norm_num)]
      have hreal3 : 3 *
          ((univ.filter (fun X : ValidPairing d ∅ ↦ s(u, v) ∈ projPairing X.1)).card : ℝ) ≤
          (Fintype.card (ValidPairing d ∅) : ℝ) := by exact_mod_cast h3_mul
      linarith
  have hvar_g : probVar ((switchComplex d).faceProb m m) g = p * (1 - p) := by
    rw [probVar_eq_weightedNormSq_sub_sq hπm_prob, weightedNormSq_def]
    have hsq_eq : ∀ η : (switchComplex d).Level m, g η ^ 2 = g η := fun η ↦ by
      dsimp [g]; split_ifs <;> ring
    simp_rw [hsq_eq, ← probExpect_def]
    change p - p ^ 2 = p * (1 - p); ring
  exact ⟨hp_pos, hp_le_third, hvar_g⟩

private theorem indicator_edge_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (e₀ : Sym2 V) :
    let m := edgeCount d
    let g : (switchComplex d).Level m → ℝ := fun η ↦ if e₀ ∈ η.1 then 1 else 0
    dirichletEnergy ((switchComplex d).faceProb m m) ((switchComplex d).downUpWalk m 2) g =
      ∑ η ∈ univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1),
        (switchComplex d).faceProb m m η *
          ∑ τ ∈ univ.filter (fun τ : (switchComplex d).Level m ↦ e₀ ∉ τ.1),
            (switchComplex d).downUpWalk m 2 η τ := by
  intro m g
  have hP2_rev := (switchComplex d).isReversibleMeasure_downUpWalk m 2
  rw [dirichletEnergy_def]
  set A1 := univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1)
  set A0 := univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∉ η.1)
  have hdisjA : Disjoint A1 A0 :=
    disjoint_left.mpr fun η h1 h0 ↦ (mem_filter.mp h0).2 (mem_filter.mp h1).2
  have hunionA : A1 ∪ A0 = univ := by
    ext η; simp only [A1, A0, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hsplit_sum :
      (∑ η : (switchComplex d).Level m, ∑ τ : (switchComplex d).Level m,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
          (g η - g τ) ^ 2) =
      (∑ η ∈ A1, ∑ τ ∈ A0,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ) +
      (∑ η ∈ A0, ∑ τ ∈ A1,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ) := by
    have hout := sum_union hdisjA (f := fun η ↦ ∑ τ : (switchComplex d).Level m,
      (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
        (g η - g τ) ^ 2)
    rw [hunionA] at hout
    rw [hout]
    have h1 : ∀ η ∈ A1, (∑ τ : (switchComplex d).Level m,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
          (g η - g τ) ^ 2) =
        ∑ τ ∈ A0, (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ :=
      fun η hη ↦ by
        rw [← hunionA, sum_union hdisjA]
        have hg1 : g η = 1 := by simp [g, (mem_filter.mp hη).2]
        have hs1 : ∑ τ ∈ A1,
            (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
              (g η - g τ) ^ 2 = 0 :=
          sum_eq_zero fun τ hτ ↦ by
            have hgτ : g τ = 1 := by simp [g, (mem_filter.mp hτ).2]
            rw [hg1, hgτ]; ring
        have hs0 : ∑ τ ∈ A0,
            (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
              (g η - g τ) ^ 2 =
            ∑ τ ∈ A0,
              (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ :=
          sum_congr rfl fun τ hτ ↦ by
            have hgτ : g τ = 0 := by simp [g, (mem_filter.mp hτ).2]
            rw [hg1, hgτ]; ring
        rw [hs1, hs0, zero_add]
    have h0 : ∀ η ∈ A0, (∑ τ : (switchComplex d).Level m,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
          (g η - g τ) ^ 2) =
        ∑ τ ∈ A1, (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ :=
      fun η hη ↦ by
        rw [← hunionA, sum_union hdisjA]
        have hg0 : g η = 0 := by simp [g, (mem_filter.mp hη).2]
        have hs1 : ∑ τ ∈ A1,
            (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
              (g η - g τ) ^ 2 =
            ∑ τ ∈ A1,
              (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ :=
          sum_congr rfl fun τ hτ ↦ by
            have hgτ : g τ = 1 := by simp [g, (mem_filter.mp hτ).2]
            rw [hg0, hgτ]; ring
        have hs0 : ∑ τ ∈ A0,
            (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ *
              (g η - g τ) ^ 2 = 0 :=
          sum_eq_zero fun τ hτ ↦ by
            have hgτ : g τ = 0 := by simp [g, (mem_filter.mp hτ).2]
            rw [hg0, hgτ]; ring
        rw [hs1, hs0, add_zero]
    rw [sum_congr rfl h1, sum_congr rfl h0]
  have hrev_eq :
      (∑ η ∈ A0, ∑ τ ∈ A1,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ) =
      ∑ τ ∈ A1, ∑ η ∈ A0,
        (switchComplex d).faceProb m m τ * (switchComplex d).downUpWalk m 2 τ η := by
    rw [sum_comm]
    exact sum_congr rfl fun τ _ ↦ sum_congr rfl fun η _ ↦ hP2_rev η τ
  rw [hsplit_sum, hrev_eq]
  have hfactor :
      (∑ η ∈ A1, ∑ τ ∈ A0,
        (switchComplex d).faceProb m m η * (switchComplex d).downUpWalk m 2 η τ) =
      ∑ η ∈ A1, (switchComplex d).faceProb m m η *
        ∑ τ ∈ A0, (switchComplex d).downUpWalk m 2 η τ :=
    sum_congr rfl fun η _ ↦ (mul_sum _ _ _).symm
  linarith

private theorem indicator_edge_exit_le {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : SimpleGraph.IsGraphical d) (hm2 : 2 ≤ edgeCount d)
    {e₀ : Sym2 V} {η : (switchComplex d).Level (edgeCount d)} (he₀_in : e₀ ∈ η.1) :
    (∑ τ ∈ univ.filter (fun τ : (switchComplex d).Level (edgeCount d) ↦ e₀ ∉ τ.1),
      (switchComplex d).downUpWalk (edgeCount d) 2 η τ) ≤
      4 / (3 * (edgeCount d : ℝ)) := by
  revert hm2 η
  set m := edgeCount d
  intro hm2 η he₀_in
  have hm_pos_nat : 1 ≤ m := by omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hηX := ((switchComplex d).mem_level_iff m η.1).mp η.2 |>.1
  have hηc := ((switchComplex d).mem_level_iff m η.1).mp η.2 |>.2
  set A0 := univ.filter (fun τ : (switchComplex d).Level m ↦ e₀ ∉ τ.1)
  have hsum_swap :
      (∑ τ ∈ A0, (switchComplex d).downUpWalk m 2 η τ) =
      (1 / (Nat.choose m (m - 2) : ℝ)) *
        ∑ ρ ∈ univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
          ρ.1 ⊆ η.1 \ {e₀}),
          ∑ τ ∈ A0,
            if ρ.1 ⊆ τ.1 then
              1 / ((((switchComplex d).link ρ.1).level 2).card : ℝ)
            else 0 := by
    simp_rw [(switchComplex d).downUpWalk_apply, ← mul_sum]
    congr 1
    rw [sum_comm]
    let R_sub := univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
      ρ.1 ⊆ η.1 \ {e₀})
    rw [← sum_subset (subset_univ R_sub)]
    · refine sum_congr rfl fun ρ hρ ↦ sum_congr rfl fun τ _ ↦ ?_
      have hρη : ρ.1 ⊆ η.1 := ((mem_filter.mp hρ).2).trans sdiff_subset
      simp [hρη]
    · intro ρ _ hnot_R
      refine sum_eq_zero fun τ hτ ↦ ?_
      have he₀_not_τ : e₀ ∉ τ.1 := (mem_filter.mp hτ).2
      have hnot_both : ¬ (ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1) := by
        rintro ⟨h1, h2⟩
        apply hnot_R
        refine mem_filter.mpr ⟨mem_univ _, subset_sdiff.mpr ⟨h1, ?_⟩⟩
        rw [disjoint_singleton_right]
        exact fun hm ↦ he₀_not_τ (h2 hm)
      rw [ite_eq_right hnot_both]
  rw [hsum_swap]
  have hρ_term : ∀ ρ ∈ univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
      ρ.1 ⊆ η.1 \ {e₀}),
      (∑ τ ∈ A0,
        if ρ.1 ⊆ τ.1 then
          1 / ((((switchComplex d).link ρ.1).level 2).card : ℝ)
        else 0) ≤ 2 / 3 := by
    intro ρ hρ
    have hρη : ρ.1 ⊆ η.1 := ((mem_filter.mp hρ).2).trans sdiff_subset
    set Nρ := (((switchComplex d).link ρ.1).level 2).card
    have hNρ_le3 : Nρ ≤ 3 := card_switchComplex_link_two_le_three hd hm2 ρ.2
    have hNρ_eq : Nρ =
        (univ.filter (fun τ : (switchComplex d).Level m ↦ ρ.1 ⊆ τ.1)).card := by
      dsimp [Nρ]
      rw [card_link_level_eq_card_superset hm2 ρ.2]
      refine card_bij (fun τ hτ ↦ ⟨τ, (mem_filter.mp hτ).1⟩)
        (fun τ hτ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2⟩)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun τ hτ ↦ ⟨τ.1, mem_filter.mpr ⟨τ.2, (mem_filter.mp hτ).2⟩, rfl⟩)
    have hη_in_sup : η ∈ univ.filter (fun τ : (switchComplex d).Level m ↦ ρ.1 ⊆ τ.1) :=
      mem_filter.mpr ⟨mem_univ _, hρη⟩
    have hA0_sub : A0.filter (fun τ ↦ ρ.1 ⊆ τ.1) ⊆
        (univ.filter (fun τ : (switchComplex d).Level m ↦ ρ.1 ⊆ τ.1)).erase η := by
      intro τ hτ
      obtain ⟨hτA0, hρτ⟩ := mem_filter.mp hτ
      refine mem_erase.mpr ⟨fun h ↦ (mem_filter.mp hτA0).2 (h ▸ he₀_in),
        mem_filter.mpr ⟨mem_univ _, hρτ⟩⟩
    have hcard_le : (A0.filter (fun τ ↦ ρ.1 ⊆ τ.1)).card ≤ Nρ - 1 := by
      have hc := card_le_card hA0_sub
      rw [card_erase_of_mem hη_in_sup, ← hNρ_eq] at hc
      exact hc
    have hNρ_pos : 1 ≤ Nρ := by
      rw [hNρ_eq]; exact card_pos.mpr ⟨η, hη_in_sup⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hNρ_r_pos : 0 < (Nρ : ℝ) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hNρ_r_pos (by norm_num)]
    have h1 : ((A0.filter (fun τ ↦ ρ.1 ⊆ τ.1)).card : ℝ) ≤ (Nρ : ℝ) - 1 := by
      have hsub_cast : ((Nρ - 1 : ℕ) : ℝ) = (Nρ : ℝ) - 1 := by
        rw [Nat.cast_sub hNρ_pos, Nat.cast_one]
      rw [← hsub_cast]; exact_mod_cast hcard_le
    have h3_r : (Nρ : ℝ) ≤ 3 := by exact_mod_cast hNρ_le3
    linarith
  have hR_card :
      (univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
        ρ.1 ⊆ η.1 \ {e₀})).card = m - 1 := by
    have hsdiff_c : (η.1 \ {e₀}).card = m - 1 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr he₀_in), hηc, card_singleton]
    have hbij :
        (univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
          ρ.1 ⊆ η.1 \ {e₀})).card =
          ((η.1 \ {e₀}).powersetCard (m - 2)).card := by
      refine card_bij (fun ρ _ ↦ ρ.1)
        (fun ρ hρ ↦ mem_powersetCard.mpr
          ⟨(mem_filter.mp hρ).2,
           (((switchComplex d).mem_level_iff (m - 2) ρ.1).mp ρ.2).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ρ₀ hρ₀ ↦ by
          obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hρ₀
          have hmem : ρ₀ ∈ (switchComplex d).level (m - 2) :=
            ((switchComplex d).mem_level_iff (m - 2) ρ₀).mpr
              ⟨(switchComplex d).down_closed hηX (hsub.trans sdiff_subset), hc⟩
          exact ⟨⟨ρ₀, hmem⟩, mem_filter.mpr ⟨mem_univ _, hsub⟩, rfl⟩)
    rw [hbij, card_powersetCard, hsdiff_c]
    have hm1 : m - 1 - (m - 2) = 1 := by omega
    rw [← Nat.choose_symm (by omega : m - 2 ≤ m - 1), hm1, Nat.choose_one_right]
  have hch_m2 : (Nat.choose m (m - 2) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [Nat.choose_symm hm2]
    have h2 : 2 * Nat.choose m 2 = m * (m - 1) := by
      have hd2 := Nat.descFactorial_eq_factorial_mul_choose m 2
      simp [Nat.descFactorial_succ] at hd2
      linarith
    have h2r : 2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos_nat, Nat.cast_one]
      rw [← hc1]; exact_mod_cast h2
    linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  calc (1 / (Nat.choose m (m - 2) : ℝ)) *
        ∑ ρ ∈ univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
          ρ.1 ⊆ η.1 \ {e₀}),
          ∑ τ ∈ A0,
            (if ρ.1 ⊆ τ.1 then
              1 / ((((switchComplex d).link ρ.1).level 2).card : ℝ) else 0)
      ≤ (1 / (Nat.choose m (m - 2) : ℝ)) *
          ∑ ρ ∈ univ.filter (fun ρ : (switchComplex d).Level (m - 2) ↦
            ρ.1 ⊆ η.1 \ {e₀}), (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hρ_term) (by positivity)
    _ = (1 / ((m : ℝ) * ((m : ℝ) - 1) / 2)) * (((m : ℝ) - 1) * (2 / 3 : ℝ)) := by
        rw [sum_const, hR_card, nsmul_eq_mul, hch_m2,
          Nat.cast_sub hm_pos_nat, Nat.cast_one]
    _ = 4 / (3 * (m : ℝ)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']; ring

private theorem two_edge_eigenvalue_lower {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd2 : HasTwoRealizations d)
    (hm_ge_6Δ2 : 6 * maxDegree d ^ 2 ≤ edgeCount d) :
    1 - 2 / (edgeCount d : ℝ) ≤
      ((switchComplex d).downUpWalk (edgeCount d) 2).secondEigenvalue := by
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have hcard2 : 2 ≤ ((switchComplex d).level (edgeCount d)).card :=
    (hasTwoRealizations_def d ▸ hd2).2
  have hnt : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  set m := edgeCount d
  have hm_pos_nat : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hsub : ((switchComplex d).level m) ⊆ {∅} := fun τ hτ ↦
      mem_singleton.mpr
        (card_eq_zero.mp (hm_zero ▸ ((switchComplex d).mem_level_iff m τ).mp hτ |>.2))
    have hle1 : ((switchComplex d).level m).card ≤ 1 :=
      (card_le_card hsub).trans (card_singleton ∅).le
    omega
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos hm_pos_nat
  have hm2 : 2 ≤ m := by
    have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
    omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hπm_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hπm_pos := (switchComplex d).faceProb_pos hpure le_rfl
  have hP2_stoch := (switchComplex d).isStochasticMatrix_downUpWalk hpure hm2
  have hP2_rev := (switchComplex d).isReversibleMeasure_downUpWalk m 2
  obtain ⟨η₀, hη₀⟩ := SimplicialComplex.level_nonempty_of_isPureOfDim hpure le_rfl
  have hη₀_card := ((switchComplex d).mem_level_iff m η₀).mp hη₀ |>.2
  obtain ⟨e₀, he₀_η₀⟩ := card_pos.mp (by omega : 0 < η₀.card)
  let g : (switchComplex d).Level m → ℝ := fun η ↦ if e₀ ∈ η.1 then 1 else 0
  set p : ℝ := probExpect ((switchComplex d).faceProb m m) g
  obtain ⟨hp_pos, hp_le_third, hvar_g⟩ :=
    indicator_edge_prob_bounds hd hΔ hm_ge_6Δ2 hη₀ he₀_η₀
  have hp_sum :
      (∑ η ∈ univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1),
        (switchComplex d).faceProb m m η) = p := by
    rw [show p = probExpect ((switchComplex d).faceProb m m) g from rfl, probExpect_def]
    simp_rw [show ∀ η : (switchComplex d).Level m,
      g η = if e₀ ∈ η.1 then 1 else 0 from fun _ ↦ rfl]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
  have henergy_g :
      dirichletEnergy ((switchComplex d).faceProb m m) ((switchComplex d).downUpWalk m 2) g ≤
        4 * p / (3 * (m : ℝ)) := by
    rw [indicator_edge_quad_eq e₀]
    calc ∑ η ∈ univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1),
          (switchComplex d).faceProb m m η *
            ∑ τ ∈ univ.filter (fun τ : (switchComplex d).Level m ↦ e₀ ∉ τ.1),
              (switchComplex d).downUpWalk m 2 η τ
        ≤ ∑ η ∈ univ.filter (fun η : (switchComplex d).Level m ↦ e₀ ∈ η.1),
            (switchComplex d).faceProb m m η * (4 / (3 * (m : ℝ))) :=
          sum_le_sum fun η hη ↦
            mul_le_mul_of_nonneg_left
              (indicator_edge_exit_le hd hm2 (mem_filter.mp hη).2) (hπm_prob.nonneg η)
      _ = p * (4 / (3 * (m : ℝ))) := by rw [← sum_mul, hp_sum]
      _ = 4 * p / (3 * (m : ℝ)) := by ring
  have hpoin := spectralGap_mul_probVar_le_dirichletEnergy hP2_stoch hP2_rev hπm_prob hπm_pos g
  rw [hvar_g] at hpoin
  have hstep := hpoin.trans henergy_g
  have h1_sub_p : 2 / 3 ≤ 1 - p := by linarith
  have hgap_nn : 0 ≤ 1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue := by
    have hle1 := Matrix.secondEigenvalue_le_one hP2_stoch
    linarith
  have hcancel_p :
      (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) * (1 - p) ≤
        4 / (3 * (m : ℝ)) := by
    apply le_of_mul_le_mul_left _ hp_pos
    calc p * ((1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) * (1 - p))
        = (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) * (p * (1 - p)) := by ring
      _ ≤ 4 * p / (3 * (m : ℝ)) := hstep
      _ = p * (4 / (3 * (m : ℝ))) := by ring
  have h23 :
      (1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) * (2 / 3 : ℝ) ≤
        4 / (3 * (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left h1_sub_p hgap_nn).trans hcancel_p
  have hgap_le : 1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue ≤ 2 / (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h23 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hl : (3 / 2 : ℝ) *
        ((1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue) * (2 / 3 : ℝ)) =
        1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue := by ring
    have hr : (3 / 2 : ℝ) * (4 / (3 * (m : ℝ))) = 2 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    rwa [hl, hr] at hmul
  linarith

/-- Sharp two-sided eigenvalue bounds for the simplicial switch chain $\mathbf{P}_2$:
there exists an absolute constant $C > 0$ such that for any graphical degree sequence $\mathbf{d}$
with at least two realizations satisfying $m \ge C \Delta^8$,
$$1 - \frac{2}{m} \le \lambda_2(\mathbf{P}_2) \le 1 - \frac{1}{C m}.$$ -/
theorem two_edge_eigenvalue.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        1 - 2 / (edgeCount d : ℝ) ≤
          ((switchComplex d).downUpWalk (edgeCount d) 2).secondEigenvalue ∧
        ((switchComplex d).downUpWalk (edgeCount d) 2).secondEigenvalue ≤
          1 - 1 / (C * (edgeCount d : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hlin⟩ := linear_comparison.{u}
  let C : ℝ := max C₁ (max C₂ 6)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have hC_ge1 : C₁ ≤ C := le_max_left _ _
  have hC_ge2 : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge6 : 6 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro V instFV instDV d hd2 hmC
  have hd : SimpleGraph.IsGraphical d := (hasTwoRealizations_def d ▸ hd2).1
  have hcard2 : 2 ≤ ((switchComplex d).level (edgeCount d)).card :=
    (hasTwoRealizations_def d ▸ hd2).2
  have hnt : Nontrivial ((switchComplex d).Level (edgeCount d)) :=
    nontrivial_switchComplex_top_of_hasTwoRealizations hd2
  have hpure := isPureOfDim_switchComplex hd
  set m := edgeCount d
  have hm_pos_nat : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hsub : ((switchComplex d).level m) ⊆ {∅} := fun τ hτ ↦
      mem_singleton.mpr
        (card_eq_zero.mp (hm_zero ▸ ((switchComplex d).mem_level_iff m τ).mp hτ |>.2))
    have hle1 : ((switchComplex d).level m).card ≤ 1 :=
      (card_le_card hsub).trans (card_singleton ∅).le
    omega
  have hΔ : 1 ≤ maxDegree d := one_le_maxDegree_of_edgeCount_pos hm_pos_nat
  have hm_ge_6Δ2 : 6 * maxDegree d ^ 2 ≤ m := by
    have hΔ2_le_Δ8 : (maxDegree d : ℝ) ^ 2 ≤ (maxDegree d : ℝ) ^ 8 := by
      have h1 : 1 ≤ maxDegree d ^ 6 := one_le_pow₀ hΔ
      have h1r : (1 : ℝ) ≤ (maxDegree d : ℝ) ^ 6 := by exact_mod_cast h1
      nlinarith [sq_nonneg (maxDegree d : ℝ)]
    have hreal : 6 * (maxDegree d : ℝ) ^ 2 ≤ (m : ℝ) := by
      calc 6 * (maxDegree d : ℝ) ^ 2
          ≤ C * (maxDegree d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_ge6 (sq_nonneg _)
        _ ≤ C * (maxDegree d : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_left hΔ2_le_Δ8 hC_pos.le
        _ ≤ (m : ℝ) := hmC
    exact_mod_cast hreal
  have hm2 : 2 ≤ m := by
    have : 1 ≤ maxDegree d ^ 2 := one_le_pow₀ hΔ
    omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hπm_prob := (switchComplex d).isProbDist_faceProb hpure le_rfl
  have hπm_pos := (switchComplex d).faceProb_pos hpure le_rfl
  have hP2_stoch := (switchComplex d).isStochasticMatrix_downUpWalk hpure hm2
  have hP2_rev := (switchComplex d).isReversibleMeasure_downUpWalk m 2
  refine ⟨two_edge_eigenvalue_lower hd2 hm_ge_6Δ2, ?_⟩
  have hm_C1 : C₁ * (maxDegree d : ℝ) ^ 8 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right hC_ge1 (by positivity)).trans hmC
  have hgap :
      1 / (C * (m : ℝ)) ≤ 1 - ((switchComplex d).downUpWalk m 2).secondEigenvalue := by
    refine le_one_sub_secondEigenvalue_of_poincare hP2_stoch hP2_rev hπm_prob hπm_pos fun f ↦ ?_
    have hcomp := hlin hd hm_C1 le_rfl f
    rw [(switchComplex d).dirichletEnergy_downUpWalk_self hpure f] at hcomp
    have hE2_nn : 0 ≤ dirichletEnergy ((switchComplex d).faceProb m m)
        ((switchComplex d).downUpWalk m 2) f :=
      dirichletEnergy_nonneg hπm_prob.nonneg hP2_stoch.nonneg f
    have hcomp_C :
        probVar ((switchComplex d).faceProb m m) f ≤
          (C * (m : ℝ)) *
            dirichletEnergy ((switchComplex d).faceProb m m)
              ((switchComplex d).downUpWalk m 2) f :=
      hcomp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge2 hm_pos.le) hE2_nn)
    have hCm_pos : 0 < C * (m : ℝ) := mul_pos hC_pos hm_pos
    have hmul := mul_le_mul_of_nonneg_left hcomp_C (by positivity : 0 ≤ 1 / (C * (m : ℝ)))
    have hcancel :
        (1 / (C * (m : ℝ))) * ((C * (m : ℝ)) *
          dirichletEnergy ((switchComplex d).faceProb m m)
            ((switchComplex d).downUpWalk m 2) f) =
        dirichletEnergy ((switchComplex d).faceProb m m)
          ((switchComplex d).downUpWalk m 2) f := by
      field_simp [hCm_pos.ne']
    rwa [hcancel] at hmul
  linarith

/-- Introduction statement of the sharp two-edge simplicial switch chain eigenvalue bounds. -/
theorem intro_two_edge_eigenvalue.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {d : V → ℕ},
        HasTwoRealizations d →
        C * (maxDegree d : ℝ) ^ 8 ≤ (edgeCount d : ℝ) →
        1 - 2 / (edgeCount d : ℝ) ≤
          ((switchComplex d).downUpWalk (edgeCount d) 2).secondEigenvalue ∧
        ((switchComplex d).downUpWalk (edgeCount d) 2).secondEigenvalue ≤
          1 - 1 / (C * (edgeCount d : ℝ)) :=
  two_edge_eigenvalue

end LinearComparisonAndTwoEdgeGap

end Papers.arxiv_2610_09506
