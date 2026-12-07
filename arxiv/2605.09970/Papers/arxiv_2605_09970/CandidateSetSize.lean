module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_09970.HierarchicalSplitting
public import Papers.arxiv_2605_09970.LevelAnalysis
public import Papers.arxiv_2605_09970.LevelHypergraph
public import Papers.arxiv_2605_09970.SingleRoundFiber

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Candidate Set Size Bound Across All Levels (Lemma 5)

This module formalizes Section 3.3, Lemma 5 (`\label{lem:bounds_size_PD}`) of Pham and Ta
(arXiv:2605.09970v2), proving that for any typical $3$-uniform hypergraph $H$ and parameters
$C_1 \ge 155$, $C_2 = C_1^3$, the possibly defective candidate sets $\mathcal{PD}^{(\ell)}$
satisfy $|\mathcal{PD}^{(\ell)}| \le 168 E_{\max}$ simultaneously across all levels
$\ell \in [\ell_{\min}, L]$ with high probability over the full hierarchical test design:

1. **Full-design uniform probability space and coordinate-splitting fiber bounds**:
   `fullUnifMeasure L R B M_fin` on `FullDesign L R B M_fin`, finite-sample Chebyshev inequality
   `chebyshev_finset_prob_le`, coordinate-splitting equivalence `splitFullDesignEquiv`, and
   fiber probability bounds `prob_fullUnifMeasure_le_of_fiber` and
   `prob_fullUnifMeasure_le_of_snd_fiber`.
2. **Prefix independence of recursive candidate sets**:
   `pdSetAtStep_indep_of_gt`, `pdSetAtStep_indep_snd`, and `pdSet_indep_snd`, showing that
   $\mathcal{PD}^{(\ell)}$ depends only on the test designs at levels strictly below $\ell$.
3. **Lemma 5 (`lem:bounds_size_PD`)**:
   `card_initPD_le_168_eMax` (base bound $|\mathcal{PD}^{(\ell_{\min})}| \le 27 \overline{m}
   \le 168 E_{\max}$), `lemma_bounds_size_PD_prob` (finite-sample union-bound form), and
   `lemma_bounds_size_PD` (`1 - 225796 * (log_3 n / mBar^(1/3))` lower bound).

## Main declarations

- `Papers.«arxiv-2605.09970».fullUnifMeasure`: uniform probability measure on `FullDesign`.
- `Papers.«arxiv-2605.09970».goodPDSet`: event that `|𝒫𝒟^{(ℓ)}| ≤ 168 * E_max` for all
  `ℓ ∈ [ℓ_min, L]`.
- `Papers.«arxiv-2605.09970».lemma_bounds_size_PD_prob`,
  `Papers.«arxiv-2605.09970».lemma_bounds_size_PD`: Lemma 5 (`\label{lem:bounds_size_PD}`).

## Source correspondence

- `main_v1.tex`:
  - Section 3.3, Lemma 5 (`\label{lem:bounds_size_PD}`): `lemma_bounds_size_PD_prob`,
    `lemma_bounds_size_PD`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09970

/-! ### 1. Full-design uniform measure, Chebyshev, and fiber-counting bounds -/

section FullDesignMeasures

/-- Uniform probability measure on full hierarchical test designs `FullDesign L R B M_fin`. -/
noncomputable def fullUnifMeasure (L R B M_fin : ℕ) : Measure (FullDesign L R B M_fin) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (FullDesign L R B M_fin))

lemma fullUnifMeasure_def (L R B M_fin : ℕ) :
    fullUnifMeasure L R B M_fin =
      ProbabilityTheory.uniformOn (Set.univ : Set (FullDesign L R B M_fin)) := rfl

lemma chebyshev_finset_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t)
    (S : Finset Ω) (hS : ∀ ω ∈ S, t ≤ |X ω - μ[X]|) :
    μ.real (S : Set Ω) ≤ ProbabilityTheory.variance X μ / t ^ 2 := by
  have hsub : (S : Set Ω) ⊆ {ω | t ≤ |X ω - μ[X]|} := fun ω hω ↦ hS ω hω
  have hle : μ (S : Set Ω) ≤ ENNReal.ofReal (ProbabilityTheory.variance X μ / t ^ 2) :=
    (measure_mono hsub).trans (ProbabilityTheory.meas_ge_le_variance_div_sq hX ht)
  have hnn : 0 ≤ ProbabilityTheory.variance X μ / t ^ 2 :=
    div_nonneg (ProbabilityTheory.variance_nonneg X μ) (sq_nonneg t)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hnn)

/-- Remaining coordinates of `FullDesign L R B M_fin` after projecting out level `i₀ : Fin L`. -/
abbrev OtherDesign (L R B M_fin : ℕ) (i₀ : Fin L) :=
  ((j : {j : Fin L // j ≠ i₀}) → LevelDesign j.1 R B) × (Fin M_fin → LevelDesign L R B)

/-- Equivalence splitting `FullDesign L R B M_fin` into level `i₀ : Fin L` and the remaining
coordinates. -/
def splitFullDesignEquiv (L R B M_fin : ℕ) (i₀ : Fin L) :
    FullDesign L R B M_fin ≃ LevelDesign i₀.1 R B × OtherDesign L R B M_fin i₀ where
  toFun D := (D.1 i₀, (fun j ↦ D.1 j.1, D.2))
  invFun p := (fun j ↦ if h : j = i₀ then h ▸ p.1 else p.2.1 ⟨j, h⟩, p.2.2)
  left_inv D := by
    ext j
    · by_cases h : j = i₀
      · subst h; simp
      · simp [h]
    · rfl
  right_inv p := by
    ext j
    · simp
    · simp [j.2]
    · rfl

lemma prob_fullUnifMeasure_le_of_fiber {L R B M_fin : ℕ} (hB : 0 < B) (i₀ : Fin L)
    (S : Finset (FullDesign L R B M_fin))
    (P_other : OtherDesign L R B M_fin i₀ → Prop)
    (Q_level : OtherDesign L R B M_fin i₀ → Finset (LevelDesign i₀.1 R B))
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hS : ∀ D ∈ S,
      P_other (fun j ↦ D.1 j.1, D.2) ∧ D.1 i₀ ∈ Q_level (fun j ↦ D.1 j.1, D.2))
    (hQ : ∀ o, P_other o → (#(Q_level o) : ℝ) ≤ K) :
    (fullUnifMeasure L R B M_fin).real (S : Set (FullDesign L R B M_fin)) ≤
      K / (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := by
  classical
  let e := splitFullDesignEquiv L R B M_fin i₀
  let O_good : Finset (OtherDesign L R B M_fin i₀) := Finset.univ.filter P_other
  let E_prod : Finset (LevelDesign i₀.1 R B × OtherDesign L R B M_fin i₀) :=
    O_good.biUnion (fun o ↦ (Q_level o).image (fun d ↦ (d, o)))
  have hsub : S.map e.toEmbedding ⊆ E_prod := by
    intro p hp
    obtain ⟨D, hDS, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hPo, hQo⟩ := hS D hDS
    refine Finset.mem_biUnion.mpr ⟨(fun j ↦ D.1 j.1, D.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPo⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨D.1 i₀, hQo, rfl⟩
  have hcard_S : (#S : ℝ) ≤ K * (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ) := by
    have h1 : #S ≤ #E_prod := by
      simpa [Finset.card_map] using Finset.card_le_card hsub
    have h1r : (#S : ℝ) ≤ (#E_prod : ℝ) := by exact_mod_cast h1
    have h2 : (#E_prod : ℝ) ≤ ∑ o ∈ O_good, (#(Q_level o) : ℝ) := by
      have hbi : #E_prod ≤ ∑ o ∈ O_good, #((Q_level o).image (fun d ↦ (d, o))) :=
        Finset.card_biUnion_le
      have himg : ∀ o ∈ O_good, #((Q_level o).image (fun d ↦ (d, o))) ≤ #(Q_level o) :=
        fun _ _ ↦ Finset.card_image_le
      exact_mod_cast hbi.trans (Finset.sum_le_sum himg)
    have h3 : (∑ o ∈ O_good, (#(Q_level o) : ℝ)) ≤ (#O_good : ℝ) * K := by
      calc ∑ o ∈ O_good, (#(Q_level o) : ℝ)
          ≤ ∑ _o ∈ O_good, K :=
            Finset.sum_le_sum fun o ho ↦ hQ o (Finset.mem_filter.mp ho).2
        _ = (#O_good : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : (#O_good : ℝ) ≤ (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ) := by
      exact_mod_cast Finset.card_le_univ O_good
    calc (#S : ℝ) ≤ (#E_prod : ℝ) := h1r
      _ ≤ ∑ o ∈ O_good, (#(Q_level o) : ℝ) := h2
      _ ≤ (#O_good : ℝ) * K := h3
      _ ≤ (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ) * K :=
          mul_le_mul_of_nonneg_right h4 hK_nn
      _ = K * (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ) := mul_comm _ _
  have : Nonempty (LevelDesign i₀.1 R B) := nonemptyLevelDesign i₀.1 R hB
  have : Nonempty (FullDesign L R B M_fin) := nonemptyFullDesign L R hB M_fin
  have hcard_full : Fintype.card (FullDesign L R B M_fin) =
      Fintype.card (LevelDesign i₀.1 R B) * Fintype.card (OtherDesign L R B M_fin i₀) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hpos_lvl : (0 : ℝ) < (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpos_oth : (0 : ℝ) < (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ) := by
    have : Nonempty (OtherDesign L R B M_fin i₀) := ⟨(e (Classical.arbitrary _)).2⟩
    exact_mod_cast Fintype.card_pos
  dsimp only [fullUnifMeasure]
  rw [uniformOn_univ_real_finset, hcard_full, Nat.cast_mul]
  calc (#S : ℝ) / ((Fintype.card (LevelDesign i₀.1 R B) : ℝ) *
          (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ))
      ≤ (K * (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ)) /
          ((Fintype.card (LevelDesign i₀.1 R B) : ℝ) *
            (Fintype.card (OtherDesign L R B M_fin i₀) : ℝ)) :=
        div_le_div_of_nonneg_right hcard_S (mul_nonneg hpos_lvl.le hpos_oth.le)
    _ = K / (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := by
        field_simp [hpos_lvl.ne', hpos_oth.ne']

lemma prob_fullUnifMeasure_le_of_snd_fiber {L R B M_fin : ℕ} (hB : 0 < B)
    (S : Finset (FullDesign L R B M_fin))
    (P_fst : ((ℓ : Fin L) → LevelDesign ℓ.1 R B) → Prop)
    (Q_snd : ((ℓ : Fin L) → LevelDesign ℓ.1 R B) → Finset (Fin M_fin → LevelDesign L R B))
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hS : ∀ D ∈ S, P_fst D.1 ∧ D.2 ∈ Q_snd D.1)
    (hQ : ∀ d₁, P_fst d₁ → (#(Q_snd d₁) : ℝ) ≤ K) :
    (fullUnifMeasure L R B M_fin).real (S : Set (FullDesign L R B M_fin)) ≤
      K / (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by
  classical
  let F_good : Finset ((ℓ : Fin L) → LevelDesign ℓ.1 R B) := Finset.univ.filter P_fst
  let E_prod : Finset (FullDesign L R B M_fin) :=
    F_good.biUnion (fun d₁ ↦ (Q_snd d₁).image (fun d₂ ↦ (d₁, d₂)))
  have hsub : S ⊆ E_prod := by
    intro D hDS
    obtain ⟨hP, hQmem⟩ := hS D hDS
    refine Finset.mem_biUnion.mpr ⟨D.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨D.2, hQmem, rfl⟩
  have hcard_S : (#S : ℝ) ≤
      (Fintype.card ((ℓ : Fin L) → LevelDesign ℓ.1 R B) : ℝ) * K := by
    have h1r : (#S : ℝ) ≤ (#E_prod : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have h2 : (#E_prod : ℝ) ≤ ∑ d₁ ∈ F_good, (#(Q_snd d₁) : ℝ) := by
      have hbi : #E_prod ≤ ∑ d₁ ∈ F_good, #((Q_snd d₁).image (fun d₂ ↦ (d₁, d₂))) :=
        Finset.card_biUnion_le
      have himg : ∀ d₁ ∈ F_good, #((Q_snd d₁).image (fun d₂ ↦ (d₁, d₂))) ≤ #(Q_snd d₁) :=
        fun _ _ ↦ Finset.card_image_le
      exact_mod_cast hbi.trans (Finset.sum_le_sum himg)
    have h3 : (∑ d₁ ∈ F_good, (#(Q_snd d₁) : ℝ)) ≤ (#F_good : ℝ) * K := by
      calc ∑ d₁ ∈ F_good, (#(Q_snd d₁) : ℝ)
          ≤ ∑ _d₁ ∈ F_good, K :=
            Finset.sum_le_sum fun d₁ hd₁ ↦ hQ d₁ (Finset.mem_filter.mp hd₁).2
        _ = (#F_good : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : (#F_good : ℝ) ≤ (Fintype.card ((ℓ : Fin L) → LevelDesign ℓ.1 R B) : ℝ) := by
      exact_mod_cast Finset.card_le_univ F_good
    exact h1r.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right h4 hK_nn)))
  have : Nonempty ((ℓ : Fin L) → LevelDesign ℓ.1 R B) := ⟨fun ℓ _ _ ↦ ⟨0, hB⟩⟩
  have : Nonempty (Fin M_fin → LevelDesign L R B) := ⟨fun _ _ _ ↦ ⟨0, hB⟩⟩
  have hpos_fst : (0 : ℝ) < (Fintype.card ((ℓ : Fin L) → LevelDesign ℓ.1 R B) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpos_snd : (0 : ℝ) < (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  dsimp only [fullUnifMeasure]
  rw [uniformOn_univ_real_finset, Fintype.card_prod, Nat.cast_mul]
  calc (#S : ℝ) / ((Fintype.card ((ℓ : Fin L) → LevelDesign ℓ.1 R B) : ℝ) *
          (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ))
      ≤ ((Fintype.card ((ℓ : Fin L) → LevelDesign ℓ.1 R B) : ℝ) * K) /
          ((Fintype.card ((ℓ : Fin L) → LevelDesign ℓ.1 R B) : ℝ) *
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ)) :=
        div_le_div_of_nonneg_right hcard_S (mul_nonneg hpos_fst.le hpos_snd.le)
    _ = K / (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by
        field_simp [hpos_fst.ne', hpos_snd.ne']

lemma pdSetAtStep_indep_of_gt (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (D D' : FullDesign L R B M_fin) :
    ∀ k : ℕ, (∀ (r : Fin L), r.1 < ℓ_min + k → D.1 r = D'.1 r) →
      pdSetAtStep L ℓ_min R B M_fin H D k = pdSetAtStep L ℓ_min R B M_fin H D' k
  | 0, _ => rfl
  | k + 1, hagree => by
      dsimp only [pdSetAtStep]
      split_ifs with hk
      · have ih := pdSetAtStep_indep_of_gt L ℓ_min R B M_fin H D D' k
          (fun r hr ↦ hagree r (by omega))
        have hstep : D.1 ⟨ℓ_min + k, hk⟩ = D'.1 ⟨ℓ_min + k, hk⟩ :=
          hagree ⟨ℓ_min + k, hk⟩ (by simp)
        rw [ih, hstep]
      · rfl

lemma pdSetAtStep_indep_snd (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (d₁ : (ℓ : Fin L) → LevelDesign ℓ.1 R B)
    (d₂ d₂' : Fin M_fin → LevelDesign L R B) (k : ℕ) :
    pdSetAtStep L ℓ_min R B M_fin H (d₁, d₂) k =
      pdSetAtStep L ℓ_min R B M_fin H (d₁, d₂') k :=
  pdSetAtStep_indep_of_gt L ℓ_min R B M_fin H (d₁, d₂) (d₁, d₂') k (fun _ _ ↦ rfl)

lemma pdSet_indep_snd (L ℓ_min R B M_fin : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L)))
    (d₁ : (ℓ : Fin L) → LevelDesign ℓ.1 R B)
    (d₂ d₂' : Fin M_fin → LevelDesign L R B) (ℓ : ℕ) :
    pdSet L ℓ_min R B M_fin H (d₁, d₂) ℓ = pdSet L ℓ_min R B M_fin H (d₁, d₂') ℓ := by
  rw [pdSet_def, pdSet_def]
  split_ifs with hℓ
  · rw [pdSetAtStep_indep_snd]
  · rfl

end FullDesignMeasures

/-! ### 2. Candidate set size bound (Lemma 5, `lem:bounds_size_PD`) -/

section Lemma5BoundsSizePD

private lemma choose_two_le_sq : ∀ n : ℕ, n.choose 2 ≤ n ^ 2
  | 0 => by simp
  | n + 1 => by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      have ih := choose_two_le_sq n
      nlinarith

private lemma choose_three_le_cube : ∀ n : ℕ, n.choose 3 ≤ n ^ 3
  | 0 => by simp
  | n + 1 => by
      rw [Nat.choose_succ_succ]
      have ih3 := choose_three_le_cube n
      have ih2 := choose_two_le_sq n
      nlinarith

private lemma two_mul_le_eMax (θ : ℝ) {mBar : ℝ} (hm : 8 ≤ mBar) :
    2 * mBar ≤ eMax θ mBar := by
  rw [eMax_def]
  split_ifs with hθ
  · linarith
  · have hlog : 1 ≤ Real.log mBar := by
      have hexp : Real.exp 1 ≤ mBar := Real.exp_one_lt_three.le.trans (by linarith)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hlogsq : 1 ≤ (Real.log mBar) ^ 2 := by nlinarith
    nlinarith

lemma card_initPD_le_168_eMax (θ : ℝ) {mBar : ℝ} (hm : 8 ≤ mBar) :
    (#(initPD (minLevel mBar)) : ℝ) ≤ 168 * eMax θ mBar := by
  have hm_pos : 0 < mBar := by linarith
  have hr1_ge : 2 ≤ mBar ^ ((1 : ℝ) / 3) := two_le_rpow_one_third hm
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogb_pos : 0 < Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by linarith)) hlog3
  have hceil_lt : (minLevel mBar : ℝ) < Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) + 1 := by
    rw [minLevel_def]
    exact Nat.ceil_lt_add_one hlogb_pos.le
  have h3pow_le : ((3 ^ minLevel mBar : ℕ) : ℝ) ≤ 3 * mBar ^ ((1 : ℝ) / 3) := by
    calc ((3 ^ minLevel mBar : ℕ) : ℝ)
        = (3 : ℝ) ^ (minLevel mBar : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (3 : ℝ) ^ (Real.logb 3 (mBar ^ ((1 : ℝ) / 3)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_lt.le
      _ = (3 : ℝ) ^ (Real.logb 3 (mBar ^ ((1 : ℝ) / 3))) * (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 3 * mBar ^ ((1 : ℝ) / 3) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hr1_pos, Real.rpow_one]
          ring
  have hr_cube : (mBar ^ ((1 : ℝ) / 3)) ^ 3 = mBar := by
    rw [pow_succ, sq, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
    norm_num
  have hch_le : (#(initPD (minLevel mBar)) : ℝ) ≤ ((3 ^ minLevel mBar : ℕ) : ℝ) ^ 3 := by
    rw [card_initPD]
    exact_mod_cast choose_three_le_cube (3 ^ minLevel mBar)
  have hcube_le : ((3 ^ minLevel mBar : ℕ) : ℝ) ^ 3 ≤ 27 * mBar := by
    calc ((3 ^ minLevel mBar : ℕ) : ℝ) ^ 3
        ≤ (3 * mBar ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3pow_le 3
      _ = 27 * (mBar ^ ((1 : ℝ) / 3)) ^ 3 := by ring
      _ = 27 * mBar := by rw [hr_cube]
  have hemax := two_mul_le_eMax θ hm
  linarith

private lemma sum_unidentifiedTripleIndicator_eq_card (L ℓ R B : ℕ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (PD : Finset (Finset (Fin (3 ^ ℓ))))
    (D : LevelDesign ℓ R B) :
    (∑ T ∈ (@Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
      (Classical.decPred _) PD), unidentifiedTripleIndicator L ℓ R B H T D) =
      (#(nonDefectiveSurvivingPD L ℓ R B H D PD) : ℝ) := by
  classical
  let PD_nd := @Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L ℓ H T)
    (Classical.decPred _) PD
  have hterm : ∀ T ∈ PD_nd,
      unidentifiedTripleIndicator L ℓ R B H T D =
        if ¬ isEliminatedAtLevel L ℓ R B H D T then (1 : ℝ) else 0 := by
    intro T _
    rw [unidentifiedTripleIndicator_eq_ite]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 2
  ext T
  rw [Finset.mem_filter, mem_nonDefectiveSurvivingPD_iff]
  simp only [PD_nd, Finset.mem_filter]
  tauto

/-- Prefix candidate-size good event up to step `m` (`#𝒫𝒟^{(ℓ_min + j)} ≤ 168 * E_max` for all
`j ≤ m`). -/
noncomputable def goodPDAtStepSet (L ℓ_min R B M_fin : ℕ) (θ mBar : ℝ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) (m : ℕ) :
    Finset (FullDesign L R B M_fin) := by
  classical
  exact Finset.univ.filter (fun D ↦
    ∀ j ≤ m, (#(pdSetAtStep L ℓ_min R B M_fin H D j) : ℝ) ≤ 168 * eMax θ mBar)

/-- Full multi-level candidate-size good event: `#𝒫𝒟^{(ℓ)} ≤ 168 * E_max` simultaneously for
all levels `ℓ ∈ [ℓ_min, L]`. -/
noncomputable def goodPDSet (L ℓ_min R B M_fin : ℕ) (θ mBar : ℝ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    Finset (FullDesign L R B M_fin) := by
  classical
  exact Finset.univ.filter (fun D ↦
    ∀ ℓ : ℕ, ℓ_min ≤ ℓ → ℓ ≤ L → (#(pdSet L ℓ_min R B M_fin H D ℓ) : ℝ) ≤ 168 * eMax θ mBar)

private lemma prob_step_failure_le {L C₁ M_fin k : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hmin : minLevel mBar ≤ minLevel mBar + k) (hk : minLevel mBar + k < L)
    (htyp : IsUpperTypical θ mBar ε H) :
    (fullUnifMeasure L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin).real
        ((goodPDAtStepSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)
            M_fin θ mBar H k \
          goodPDAtStepSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)
            M_fin θ mBar H (k + 1) :
            Finset (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) :
          Set (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) ≤
      225796 / mBar ^ ((1 : ℝ) / 3) := by
  classical
  let ℓ_min := minLevel mBar
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  let i₀ : Fin L := ⟨ℓ_min + k, hk⟩
  let e := splitFullDesignEquiv L R B M_fin i₀
  have hB_pos : 0 < B := numBuckets_pos C₁ mBar
  let d₀ : LevelDesign i₀.1 R B := fun _ _ ↦ ⟨0, hB_pos⟩
  let P_other : OtherDesign L R B M_fin i₀ → Prop := fun o ↦
    ∀ j ≤ k, (#(pdSetAtStep L ℓ_min R B M_fin H (e.symm (d₀, o)) j) : ℝ) ≤ 168 * eMax θ mBar
  let Q_level : OtherDesign L R B M_fin i₀ → Finset (LevelDesign i₀.1 R B) := fun o ↦
    Finset.univ.filter (fun d ↦
      eMax θ mBar <
        (#(nonDefectiveSurvivingPD L i₀.1 R B H d
          (pdSetAtStep L ℓ_min R B M_fin H (e.symm (d₀, o)) k)) : ℝ))
  have hm_pos : 0 < mBar := by linarith
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have heMax_pos : 0 < eMax θ mBar := lt_of_lt_of_le hr1_pos (mBar_rpow_one_third_le_eMax θ hm)
  have hK_nn : 0 ≤ (225796 / mBar ^ ((1 : ℝ) / 3)) * (Fintype.card (LevelDesign i₀.1 R B) : ℝ) :=
    by positivity
  have hS : ∀ D ∈ goodPDAtStepSet L ℓ_min R B M_fin θ mBar H k \
      goodPDAtStepSet L ℓ_min R B M_fin θ mBar H (k + 1),
      P_other (fun j ↦ D.1 j.1, D.2) ∧ D.1 i₀ ∈ Q_level (fun j ↦ D.1 j.1, D.2) := by
    intro D hD
    obtain ⟨hDk, hnotDk1⟩ := Finset.mem_sdiff.mp hD
    have hDk_all := (Finset.mem_filter.mp hDk).2
    have hagree : ∀ j ≤ k,
        pdSetAtStep L ℓ_min R B M_fin H (e.symm (d₀, (fun j ↦ D.1 j.1, D.2))) j =
          pdSetAtStep L ℓ_min R B M_fin H D j := by
      intro j hj
      refine pdSetAtStep_indep_of_gt L ℓ_min R B M_fin H _ D j fun r hr ↦ ?_
      have hne : r ≠ i₀ := fun heq ↦ by
        have : r.1 = ℓ_min + k := congrArg Fin.val heq
        omega
      simp [e, splitFullDesignEquiv, hne]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [hagree j hj]
      exact hDk_all j hj
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hagree k le_rfl]
      by_contra hle_nd
      push Not at hle_nd
      apply hnotDk1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      by_cases hjk : j ≤ k
      · exact hDk_all j hjk
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        have hstep_eq : pdSetAtStep L ℓ_min R B M_fin H D (k + 1) =
            refineStep L i₀.1 R B H (D.1 i₀) (pdSetAtStep L ℓ_min R B M_fin H D k) := by
          rw [pdSetAtStep_succ]
          split_ifs with hlt
          · rfl
          · exact absurd hk hlt
        rw [hstep_eq]
        have hcard_PD : ∀ T ∈ pdSetAtStep L ℓ_min R B M_fin H D k, #T = 3 :=
          mem_pdSetAtStep_card_three L ℓ_min R B M_fin H D k
        have hdecomp : (#(refineStep L i₀.1 R B H (D.1 i₀)
              (pdSetAtStep L ℓ_min R B M_fin H D k)) : ℝ) ≤
            84 * ((#(levelHypergraph H i₀.1).edges : ℝ) +
              (#(nonDefectiveSurvivingPD L i₀.1 R B H (D.1 i₀)
                (pdSetAtStep L ℓ_min R B M_fin H D k)) : ℝ)) := by
          exact_mod_cast card_refineStep_decomp_le L i₀.1 R B H (D.1 i₀) hcard_PD
        have hE_le : (#(levelHypergraph H i₀.1).edges : ℝ) ≤ eMax θ mBar :=
          (htyp.2 i₀.1 hmin hk.le).1
        linarith
  have hQ : ∀ o, P_other o →
      (#(Q_level o) : ℝ) ≤
        (225796 / mBar ^ ((1 : ℝ) / 3)) * (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := by
    intro o ho
    let PD := pdSetAtStep L ℓ_min R B M_fin H (e.symm (d₀, o)) k
    have hPD_card : ∀ T ∈ PD, #T = 3 :=
      mem_pdSetAtStep_card_three L ℓ_min R B M_fin H (e.symm (d₀, o)) k
    have hPD_size : (#PD : ℝ) ≤ 168 * eMax θ mBar := ho k le_rfl
    let μ := levelUnifMeasure i₀.1 R B
    have hne_lvl : Nonempty (LevelDesign i₀.1 R B) := nonemptyLevelDesign i₀.1 R hB_pos
    have : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
    let PD_nd := @Finset.filter _ (fun T ↦ ¬ isDefectiveTripleSet L i₀.1 H T)
      (Classical.decPred _) PD
    let X : LevelDesign i₀.1 R B → ℝ :=
      fun d ↦ ∑ T ∈ PD_nd, unidentifiedTripleIndicator L i₀.1 R B H T d
    have hX_mem : MemLp X 2 μ := by
      have hsum_fn : X = ∑ T ∈ PD_nd, unidentifiedTripleIndicator L i₀.1 R B H T := by
        funext d; simp [X]
      rw [hsum_fn]
      exact memLp_finsetSum' PD_nd fun T _ ↦ memLp_indFinset μ _
    have hEX : μ[X] ≤ eMax θ mBar / 2 :=
      lemma_expectation_unidentified_le hC₁ hm hε hmin hk.le htyp hPD_card hPD_size
    have hVarX : ProbabilityTheory.variance X μ ≤
        56449 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3) :=
      lemma_variance_unidentified_le hC₁ hm hε hmin hk.le htyp hPD_card hPD_size
    have ht_pos : 0 < eMax θ mBar / 2 := by linarith
    have hdev : ∀ d ∈ Q_level o, eMax θ mBar / 2 ≤ |X d - μ[X]| := by
      intro d hd
      have hgt : eMax θ mBar < (#(nonDefectiveSurvivingPD L i₀.1 R B H d PD) : ℝ) :=
        (Finset.mem_filter.mp hd).2
      have hXd : X d = (#(nonDefectiveSurvivingPD L i₀.1 R B H d PD) : ℝ) :=
        sum_unidentifiedTripleIndicator_eq_card L i₀.1 R B H PD d
      have hdiff : eMax θ mBar / 2 ≤ X d - μ[X] := by linarith
      exact hdiff.trans (le_abs_self _)
    have hcheb := (chebyshev_finset_prob_le μ hX_mem ht_pos (Q_level o) hdev).trans
      (div_le_div_of_nonneg_right hVarX (sq_nonneg _))
    have hconst : (56449 * (eMax θ mBar) ^ 2 / mBar ^ ((1 : ℝ) / 3)) /
        (eMax θ mBar / 2) ^ 2 = 225796 / mBar ^ ((1 : ℝ) / 3) := by
      field_simp [heMax_pos.ne', hr1_pos.ne']
      ring
    rw [hconst] at hcheb
    dsimp only [μ] at hcheb
    rw [levelUnifMeasure_def, uniformOn_univ_real_finset] at hcheb
    have hcard_pos : (0 : ℝ) < (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := by
      exact_mod_cast @Fintype.card_pos _ _ hne_lvl
    exact (div_le_iff₀ hcard_pos).mp hcheb
  have hfib := prob_fullUnifMeasure_le_of_fiber hB_pos i₀
    (goodPDAtStepSet L ℓ_min R B M_fin θ mBar H k \
      goodPDAtStepSet L ℓ_min R B M_fin θ mBar H (k + 1))
    P_other Q_level hK_nn hS hQ
  have hne_lvl : Nonempty (LevelDesign i₀.1 R B) := nonemptyLevelDesign i₀.1 R hB_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := by
    exact_mod_cast @Fintype.card_pos _ _ hne_lvl
  calc (fullUnifMeasure L R B M_fin).real _
      ≤ ((225796 / mBar ^ ((1 : ℝ) / 3)) *
          (Fintype.card (LevelDesign i₀.1 R B) : ℝ)) /
          (Fintype.card (LevelDesign i₀.1 R B) : ℝ) := hfib
    _ = 225796 / mBar ^ ((1 : ℝ) / 3) := by field_simp [hcard_pos.ne']

lemma prob_not_goodPDSet_le {L C₁ M_fin : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hminL : minLevel mBar ≤ L) (htyp : IsUpperTypical θ mBar ε H) :
    (fullUnifMeasure L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin).real
        ((Finset.univ \ goodPDSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar)
            (numBuckets C₁ mBar) M_fin θ mBar H :
            Finset (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) :
          Set (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) ≤
      ((L - minLevel mBar : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) := by
  classical
  let ℓ_min := minLevel mBar
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  let μ := fullUnifMeasure L R B M_fin
  have hB_pos : 0 < B := numBuckets_pos C₁ mBar
  have : Nonempty (FullDesign L R B M_fin) := nonemptyFullDesign L R hB_pos M_fin
  have : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let G : ℕ → Finset (FullDesign L R B M_fin) := goodPDAtStepSet L ℓ_min R B M_fin θ mBar H
  have hG0 : G 0 = Finset.univ := by
    ext D
    simp only [G, goodPDAtStepSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simpa [pdSetAtStep_zero] using card_initPD_le_168_eMax θ hm
  have hsub_good : G (L - ℓ_min) ⊆ goodPDSet L ℓ_min R B M_fin θ mBar H := by
    intro D hD
    have hD_all := (Finset.mem_filter.mp hD).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ hmin hℓL ↦ ?_⟩
    have hℓ_eq : ℓ = ℓ_min + (ℓ - ℓ_min) := (Nat.add_sub_of_le hmin).symm
    have h1 := hD_all (ℓ - ℓ_min) (by omega)
    rw [← pdSet_eq_pdSetAtStep, ← hℓ_eq] at h1
    exact h1
  let F : ℕ → Finset (FullDesign L R B M_fin) := fun k ↦ G k \ G (k + 1)
  have hcover : Finset.univ \ goodPDSet L ℓ_min R B M_fin θ mBar H ⊆
      (Finset.range (L - ℓ_min)).biUnion F := by
    intro D hD
    have hnot : D ∉ G (L - ℓ_min) := fun hmem ↦ (Finset.mem_sdiff.mp hD).2 (hsub_good hmem)
    have hex : ∃ k < L - ℓ_min, D ∈ G k ∧ D ∉ G (k + 1) := by
      by_contra hall
      push Not at hall
      have hind : ∀ m ≤ L - ℓ_min, D ∈ G m := by
        intro m
        induction m with
        | zero => intro _; rw [hG0]; exact Finset.mem_univ D
        | succ m ih =>
            intro hmL
            exact hall m (by omega) (ih (by omega))
      exact hnot (hind (L - ℓ_min) le_rfl)
    obtain ⟨k, hk, hGk, hnotGk1⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_sdiff.mpr ⟨hGk, hnotGk1⟩⟩
  have hcard_le : (#(Finset.univ \ goodPDSet L ℓ_min R B M_fin θ mBar H) : ℝ) ≤
      ∑ k ∈ Finset.range (L - ℓ_min), (#(F k) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard_pos : (0 : ℝ) < (Fintype.card (FullDesign L R B M_fin) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hdiv : μ.real ((Finset.univ \ goodPDSet L ℓ_min R B M_fin θ mBar H :
        Finset (FullDesign L R B M_fin)) : Set (FullDesign L R B M_fin)) ≤
      ∑ k ∈ Finset.range (L - ℓ_min), μ.real (F k : Set (FullDesign L R B M_fin)) := by
    dsimp only [μ, fullUnifMeasure]
    simp_rw [uniformOn_univ_real_finset]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcard_le hcard_pos.le
  refine hdiv.trans ?_
  calc ∑ k ∈ Finset.range (L - ℓ_min), μ.real (F k : Set (FullDesign L R B M_fin))
      ≤ ∑ _k ∈ Finset.range (L - ℓ_min), (225796 / mBar ^ ((1 : ℝ) / 3)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < L - ℓ_min := Finset.mem_range.mp hk
        exact prob_step_failure_le hC₁ hm hε (Nat.le_add_right ℓ_min k) (by omega) htyp
    _ = ((L - ℓ_min : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Lemma 5 (`lem:bounds_size_PD`)**, finite-sample probability form: for any upper-typical
hypergraph `H` (`IsUpperTypical θ mBar ε H`) and `C₁ ≥ 155`, `C₂ = C₁^3`, the candidate set sizes
satisfy `#𝒫𝒟^{(ℓ)} ≤ 168 * E_max` across all levels `ℓ ∈ [minLevel mBar, L]` with probability at
least `1 - (L - minLevel mBar) * 225796 / mBar^(1/3)`. -/
theorem lemma_bounds_size_PD_prob {L C₁ M_fin : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hminL : minLevel mBar ≤ L) (htyp : IsUpperTypical θ mBar ε H) :
    1 - ((L - minLevel mBar : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) ≤
      (fullUnifMeasure L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin).real
        (goodPDSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)
            M_fin θ mBar H :
          Set (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) := by
  classical
  let ℓ_min := minLevel mBar
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  let μ := fullUnifMeasure L R B M_fin
  have hB_pos : 0 < B := numBuckets_pos C₁ mBar
  have : Nonempty (FullDesign L R B M_fin) := nonemptyFullDesign L R hB_pos M_fin
  have : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  have hpart : #(goodPDSet L ℓ_min R B M_fin θ mBar H) +
      #(Finset.univ \ goodPDSet L ℓ_min R B M_fin θ mBar H) =
      Fintype.card (FullDesign L R B M_fin) := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hcard_pos : (0 : ℝ) < (Fintype.card (FullDesign L R B M_fin) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum_one : μ.real (goodPDSet L ℓ_min R B M_fin θ mBar H :
        Set (FullDesign L R B M_fin)) +
      μ.real ((Finset.univ \ goodPDSet L ℓ_min R B M_fin θ mBar H :
        Finset (FullDesign L R B M_fin)) : Set (FullDesign L R B M_fin)) = 1 := by
    dsimp only [μ, fullUnifMeasure]
    rw [uniformOn_univ_real_finset, uniformOn_univ_real_finset, ← add_div]
    have hreal : (#(goodPDSet L ℓ_min R B M_fin θ mBar H) : ℝ) +
        (#(Finset.univ \ goodPDSet L ℓ_min R B M_fin θ mBar H) : ℝ) =
        (Fintype.card (FullDesign L R B M_fin) : ℝ) := by exact_mod_cast hpart
    rw [hreal, div_self hcard_pos.ne']
  have hfail := prob_not_goodPDSet_le (M_fin := M_fin) hC₁ hm hε hminL htyp
  linarith

/-- **Lemma 5 (`lem:bounds_size_PD`)**: for any typical hypergraph `H` (`IsTypical θ mBar ε H`)
with `n = 3 ^ L` vertices, `C₁ ≥ 155`, and `C₂ = C₁^3`,
`ℙ[∀ ℓ ∈ [ℓ_min, L], |𝒫𝒟^{(ℓ)}| ≤ 168 * E_max] ≥ 1 - 225796 * (log_3 n / mBar^(1/3))`. -/
theorem lemma_bounds_size_PD {L C₁ M_fin : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hminL : minLevel mBar ≤ L) (htyp : IsTypical θ mBar ε H) :
    1 - 225796 * (Real.logb 3 ((3 ^ L : ℕ) : ℝ) / mBar ^ ((1 : ℝ) / 3)) ≤
      (fullUnifMeasure L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin).real
        (goodPDSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)
            M_fin θ mBar H :
          Set (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) := by
  have hm_pos : 0 < mBar := by linarith
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have hlog_eq : Real.logb 3 ((3 ^ L : ℕ) : ℝ) = (L : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hsub_le : ((L - minLevel mBar : ℕ) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.sub_le L (minLevel mBar)
  have hbound : ((L - minLevel mBar : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) ≤
      225796 * (Real.logb 3 ((3 ^ L : ℕ) : ℝ) / mBar ^ ((1 : ℝ) / 3)) := by
    rw [hlog_eq]
    calc ((L - minLevel mBar : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3))
        ≤ (L : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hsub_le (by positivity)
      _ = 225796 * ((L : ℝ) / mBar ^ ((1 : ℝ) / 3)) := by ring
  linarith [lemma_bounds_size_PD_prob (M_fin := M_fin) hC₁ hm hε hminL htyp.isUpperTypical]

end Lemma5BoundsSizePD

end Papers.arxiv_2605_09970
