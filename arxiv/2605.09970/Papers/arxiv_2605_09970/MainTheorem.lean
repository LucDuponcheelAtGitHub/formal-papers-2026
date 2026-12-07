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
public import PaperLib.Combinatorics.RandomHypergraph.Binomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2605_09970.CandidateSetSize
public import Papers.arxiv_2605_09970.HierarchicalSplitting
public import Papers.arxiv_2605_09970.LevelAnalysis
public import Papers.arxiv_2605_09970.LevelHypergraph
public import Papers.arxiv_2605_09970.SingleRoundFiber
public import Papers.arxiv_2605_09970.TypicalAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Recovery Theorem (Theorem 1) and General $k$-Uniform Scaling

This module completes the formalization of Pham and Ta (arXiv:2605.09970v2), proving Theorem 1
(`\label{thm:main}`) on both power-of-three vertex counts `n = 3 ^ L` and general vertex counts
`n : ℕ` via dummy-vertex padding (`Section 2.1`), as well as the combinatorial scaling bound
`\binom{k^2}{k} \ge k^k` (`Section 4.1`):

1. **Fixed-`H` exact recovery and complexity bounds**:
   `successSet`, `prob_not_successSet_le`, `fixed_hypergraph_recovery_prob`,
   `totalTestCount_le_bound`, `decodingOps_regime_gt_two_thirds`, and
   `decodingOps_regime_le_two_thirds`.
2. **Theorem 1 (`thm:main`) on `3 ^ L` and general `n` via dummy-vertex padding**:
   `decodeHypergraphPadded`, `decodingOpsPadded`, `theorem_main_pow_three`, and `theorem_main`
   establishing exact recovery `Ĥ = H₀` with `O(mBar log n)` tests and `O(mBar^(5/3) log n)`
   (`θ > 2/3`) or `O(mBar^(5/3) log^2 mBar log n)` (`θ ≤ 2/3`) decoding operations with joint
   `(H, D)` probability `1 - o(1)` as `n → ∞`.
3. **General `k`-uniform discussion bound (`Section 4.1`)**:
   `k_pow_k_le_choose_sq` proving `k ^ k ≤ Nat.choose (k ^ 2) k`.

## Main declarations

- `Papers.«arxiv-2605.09970».fixed_hypergraph_recovery_prob`: finite-sample fixed-`H` exact
  recovery and decoding-operation bound.
- `Papers.«arxiv-2605.09970».decodeHypergraphPadded`,
  `Papers.«arxiv-2605.09970».decodingOpsPadded`: dummy-vertex padded decoder (`Section 2.1`).
- `Papers.«arxiv-2605.09970».theorem_main_pow_three`,
  `Papers.«arxiv-2605.09970».theorem_main`: Theorem 1 (`\label{thm:main}`).
- `Papers.«arxiv-2605.09970».k_pow_k_le_choose_sq`: Section 4.1 binomial lower bound
  `k^k ≤ C(k^2, k)`.

## Source correspondence

- `main_v1.tex`:
  - Section 2.1 (`\label{sec:setup}`): dummy-vertex padding `decodeHypergraphPadded`.
  - Section 3.3, Theorem 1 (`\label{thm:main}`): `theorem_main_pow_three`, `theorem_main`.
  - Section 4.1: `k_pow_k_le_choose_sq`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.UniformHypergraph
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_09970

/-! ### 1. Fixed-`H` exact recovery and complexity bounds -/

section FixedHypergraphRecovery

private lemma six_mul_choose_three_aux : ∀ n : ℕ, 6 * n.choose 3 = n * (n - 1) * (n - 2)
  | 0 => by simp
  | 1 => by decide
  | 2 => by simp
  | m + 3 => by
      have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd
      have hrec : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 :=
        Nat.choose_succ_succ (m + 2) 2
      have ih := six_mul_choose_three_aux (m + 2)
      have hsub1 : m + 3 - 1 = m + 2 := rfl
      have hsub2 : m + 3 - 2 = m + 1 := rfl
      have hsub1' : m + 2 - 1 = m + 1 := rfl
      have hsub2' : m + 2 - 2 = m := rfl
      rw [hsub1, hsub2, hrec]
      rw [hsub1', hsub2'] at ih
      calc 6 * ((m + 2).choose 2 + (m + 2).choose 3)
          = 3 * (2 * (m + 2).choose 2) + 6 * (m + 2).choose 3 := by ring
        _ = 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m := by rw [h2, ih]
        _ = (m + 3) * (m + 2) * (m + 1) := by ring

private lemma cube_le_choose_three_aux {n : ℕ} (hn : 6 ≤ n) :
    n ^ 3 ≤ 12 * n.choose 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  suffices h : (k + 6) ^ 3 ≤ 2 * (6 * (k + 6).choose 3) by omega
  rw [six_mul_choose_three_aux]
  have h1 : k + 6 - 1 = k + 5 := rfl
  have h2 : k + 6 - 2 = k + 4 := rfl
  rw [h1, h2]
  have heq : 2 * ((k + 6) * (k + 5) * (k + 4)) =
      (k + 6) ^ 3 + (k ^ 3 + 12 * k ^ 2 + 40 * k + 24) := by ring
  omega

private lemma choose_three_le_cube_aux {n : ℕ} :
    6 * n.choose 3 ≤ n ^ 3 := by
  rw [six_mul_choose_three_aux]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)).trans_eq
    (by ring)

private lemma choose_three_le_cube (n : ℕ) : n.choose 3 ≤ n ^ 3 := by
  have := choose_three_le_cube_aux (n := n)
  omega

/-- Designs `D : FullDesign L R B M_fin` on which Algorithm 2 recovers `H` exactly and conducts
at most `((L - ℓ_min) + M_fin) * R * (168 * eMax θ mBar)` single-round triple checks. -/
noncomputable def successSet (L ℓ_min R B M_fin : ℕ) (θ mBar : ℝ)
    (H : UniformHypergraph 3 (Fin (3 ^ L))) :
    Finset (FullDesign L R B M_fin) := by
  classical
  exact Finset.univ.filter (fun D ↦
    decodeHypergraph L ℓ_min R B M_fin H D = H ∧
      (decodingOps L ℓ_min R B M_fin H D : ℝ) ≤
        (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (R : ℝ) * (168 * eMax θ mBar))

lemma prob_not_successSet_le {L C₁ M_fin : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hminL : minLevel mBar ≤ L) (htyp : IsUpperTypical θ mBar ε H) :
    (fullUnifMeasure L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin).real
        ((Finset.univ \ successSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar)
            (numBuckets C₁ mBar) M_fin θ mBar H :
            Finset (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) :
          Set (FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin)) ≤
      ((L - minLevel mBar : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) +
        168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin := by
  classical
  let ℓ_min := minLevel mBar
  let B := numBuckets C₁ mBar
  let R := numRounds (C₁ ^ 3) mBar
  let μ := fullUnifMeasure L R B M_fin
  have hB_pos : 0 < B := numBuckets_pos C₁ mBar
  have : Nonempty (FullDesign L R B M_fin) := nonemptyFullDesign L R hB_pos M_fin
  have : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let G := goodPDSet L ℓ_min R B M_fin θ mBar H
  let BadFinal : Finset (FullDesign L R B M_fin) :=
    G.filter (fun D ↦ decodeHypergraph L ℓ_min R B M_fin H D ≠ H)
  have hm_pos : 0 < mBar := by linarith
  have hr1_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
  have heMax_nn : 0 ≤ eMax θ mBar := hr1_pos.le.trans (mBar_rpow_one_third_le_eMax θ hm)
  have hsub_union : Finset.univ \ successSet L ℓ_min R B M_fin θ mBar H ⊆
      (Finset.univ \ G) ∪ BadFinal := by
    intro D hD
    have hnotS := (Finset.mem_sdiff.mp hD).2
    by_cases hDG : D ∈ G
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hDG, ?_⟩)
      intro heq
      apply hnotS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, ?_⟩
      exact decodingOps_le_of_pdSet_le (by positivity) (Finset.mem_filter.mp hDG).2
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hDG⟩)
  have hcard_pos : (0 : ℝ) < (Fintype.card (FullDesign L R B M_fin) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hunion_prob : μ.real ((Finset.univ \ successSet L ℓ_min R B M_fin θ mBar H :
        Finset (FullDesign L R B M_fin)) : Set (FullDesign L R B M_fin)) ≤
      μ.real ((Finset.univ \ G : Finset (FullDesign L R B M_fin)) :
        Set (FullDesign L R B M_fin)) +
      μ.real (BadFinal : Set (FullDesign L R B M_fin)) := by
    dsimp only [μ]
    rw [fullUnifMeasure_def]
    simp_rw [uniformOn_univ_real_finset]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
  let d₂₀ : Fin M_fin → LevelDesign L R B := fun _ _ _ ↦ ⟨0, hB_pos⟩
  let P_fst : ((ℓ : Fin L) → LevelDesign ℓ.1 R B) → Prop := fun d₁ ↦
    (#(pdSet L ℓ_min R B M_fin H (d₁, d₂₀) L) : ℝ) ≤ 168 * eMax θ mBar
  let Q_snd : ((ℓ : Fin L) → LevelDesign ℓ.1 R B) → Finset (Fin M_fin → LevelDesign L R B) :=
    fun d₁ ↦ ((pdSet L ℓ_min R B M_fin H (d₁, d₂₀) L).filter (fun T ↦ T ∉ H.edges)).biUnion
      (fun T ↦ Fintype.piFinset (fun _ : Fin M_fin ↦ notElimLevelSet L L R B H T))
  have hS : ∀ D ∈ BadFinal, P_fst D.1 ∧ D.2 ∈ Q_snd D.1 := by
    intro D hD
    obtain ⟨hDG, hneq⟩ := Finset.mem_filter.mp hD
    have hDG_all := (Finset.mem_filter.mp hDG).2
    have hpd_eq : pdSet L ℓ_min R B M_fin H D L = pdSet L ℓ_min R B M_fin H (D.1, d₂₀) L :=
      pdSet_indep_snd L ℓ_min R B M_fin H D.1 D.2 d₂₀ L
    refine ⟨?_, ?_⟩
    · dsimp only [P_fst]
      rw [← hpd_eq]
      exact hDG_all L hminL le_rfl
    · have hfn : H.edges ⊆ (decodeHypergraph L ℓ_min R B M_fin H D).edges :=
        lemma_no_false_negatives (one_le_minLevel_of_eight_le hm) hminL H D
      have hex_not : ∃ T ∈ (decodeHypergraph L ℓ_min R B M_fin H D).edges, T ∉ H.edges := by
        by_contra hall
        push Not at hall
        apply hneq
        ext T
        exact ⟨fun hT ↦ hall T hT, fun hT ↦ hfn hT⟩
      obtain ⟨T, hTdec, hTnotH⟩ := hex_not
      rw [decodeHypergraph_edges, mem_finalSurvivingPD_iff] at hTdec
      obtain ⟨hTPD, hTsurv⟩ := hTdec
      rw [hpd_eq] at hTPD
      refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTPD, hTnotH⟩, ?_⟩
      exact Fintype.mem_piFinset.mpr fun m ↦ mem_notElimLevelSet_iff.mpr (hTsurv m)
  have hK_nn : 0 ≤ (168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin) *
      (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by positivity
  have hQ : ∀ d₁, P_fst d₁ →
      (#(Q_snd d₁) : ℝ) ≤
        (168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin) *
          (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by
    intro d₁ hd₁
    let cand := (pdSet L ℓ_min R B M_fin H (d₁, d₂₀) L).filter (fun T ↦ T ∉ H.edges)
    have hcand_le : (#cand : ℝ) ≤ 168 * eMax θ mBar :=
      (by exact_mod_cast Finset.card_filter_le _ _ :
        (#cand : ℝ) ≤ (#(pdSet L ℓ_min R B M_fin H (d₁, d₂₀) L) : ℝ)).trans hd₁
    have hterm_le : ∀ T ∈ cand,
        (#(Fintype.piFinset (fun _ : Fin M_fin ↦ notElimLevelSet L L R B H T)) : ℝ) ≤
          ((1 : ℝ) / 336) ^ M_fin *
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by
      intro T hT
      obtain ⟨hTPD, hTnotH⟩ := Finset.mem_filter.mp hT
      have hT3 : #T = 3 := mem_pdSet_card_three L ℓ_min R B M_fin H (d₁, d₂₀) L T hTPD
      have hTnd : ¬ isDefectiveTripleSet L L H T := by
        rw [isDefectiveTripleSet_iff_mem_levelHypergraph hT3, levelHypergraph_self]
        exact hTnotH
      have hp_le := prob_notElimLevelSet_le_inv_336 hC₁ hm hε hminL le_rfl htyp hT3 hTnd
      rw [levelUnifMeasure_def, uniformOn_univ_real_finset] at hp_le
      have hcard_lvl_pos : (0 : ℝ) < (Fintype.card (LevelDesign L R B) : ℝ) := by
        have : Nonempty (LevelDesign L R B) := nonemptyLevelDesign L R hB_pos
        exact_mod_cast Fintype.card_pos
      have hnot_le : (#(notElimLevelSet L L R B H T) : ℝ) ≤
          ((1 : ℝ) / 336) * (Fintype.card (LevelDesign L R B) : ℝ) :=
        (div_le_iff₀ hcard_lvl_pos).mp hp_le
      have hpi : #(Fintype.piFinset (fun _ : Fin M_fin ↦ notElimLevelSet L L R B H T)) =
          (#(notElimLevelSet L L R B H T)) ^ M_fin := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpi, Nat.cast_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnot_le M_fin
    have hbi : (#(Q_snd d₁) : ℝ) ≤
        ∑ T ∈ cand,
          (#(Fintype.piFinset (fun _ : Fin M_fin ↦ notElimLevelSet L L R B H T)) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (#(Q_snd d₁) : ℝ)
        ≤ ∑ T ∈ cand,
            (#(Fintype.piFinset (fun _ : Fin M_fin ↦ notElimLevelSet L L R B H T)) : ℝ) := hbi
      _ ≤ ∑ _T ∈ cand,
            (((1 : ℝ) / 336) ^ M_fin *
              (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (#cand : ℝ) * (((1 : ℝ) / 336) ^ M_fin *
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (168 * eMax θ mBar) * (((1 : ℝ) / 336) ^ M_fin *
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcand_le (by positivity)
      _ = (168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin) *
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by ring
  have hbad_le : μ.real (BadFinal : Set (FullDesign L R B M_fin)) ≤
      168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin := by
    have hfib := prob_fullUnifMeasure_le_of_snd_fiber hB_pos BadFinal P_fst Q_snd hK_nn hS hQ
    have hsnd_pos : (0 : ℝ) < (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := by
      have : Nonempty (Fin M_fin → LevelDesign L R B) := ⟨d₂₀⟩
      exact_mod_cast Fintype.card_pos
    calc μ.real (BadFinal : Set (FullDesign L R B M_fin))
        ≤ ((168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin) *
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ)) /
            (Fintype.card (Fin M_fin → LevelDesign L R B) : ℝ) := hfib
      _ = 168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin := by field_simp [hsnd_pos.ne']
  have hgood_fail := prob_not_goodPDSet_le (M_fin := M_fin) hC₁ hm hε hminL htyp
  linarith

/-- Finite-sample exact recovery and decoding-operation bound for any fixed upper-typical
hypergraph `H` (`IsUpperTypical θ mBar ε H`). -/
theorem fixed_hypergraph_recovery_prob {L C₁ M_fin : ℕ} {θ mBar ε : ℝ}
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    (hC₁ : 155 ≤ C₁) (hm : 8 ≤ mBar) (hε : ε ≤ 1)
    (hminL : minLevel mBar ≤ L) (htyp : IsUpperTypical θ mBar ε H) :
    1 - (((L - minLevel mBar : ℕ) : ℝ) * (225796 / mBar ^ ((1 : ℝ) / 3)) +
          168 * eMax θ mBar * ((1 : ℝ) / 336) ^ M_fin) ≤
      (fullUnifMeasure L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin).real
        (successSet L (minLevel mBar) (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar)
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
  have hpart : #(successSet L ℓ_min R B M_fin θ mBar H) +
      #(Finset.univ \ successSet L ℓ_min R B M_fin θ mBar H) =
      Fintype.card (FullDesign L R B M_fin) := by
    rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hcard_pos : (0 : ℝ) < (Fintype.card (FullDesign L R B M_fin) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum_one : μ.real (successSet L ℓ_min R B M_fin θ mBar H :
        Set (FullDesign L R B M_fin)) +
      μ.real ((Finset.univ \ successSet L ℓ_min R B M_fin θ mBar H :
        Finset (FullDesign L R B M_fin)) : Set (FullDesign L R B M_fin)) = 1 := by
    dsimp only [μ]
    rw [fullUnifMeasure_def, uniformOn_univ_real_finset, uniformOn_univ_real_finset, ← add_div]
    have hreal : (#(successSet L ℓ_min R B M_fin θ mBar H) : ℝ) +
        (#(Finset.univ \ successSet L ℓ_min R B M_fin θ mBar H) : ℝ) =
        (Fintype.card (FullDesign L R B M_fin) : ℝ) := by exact_mod_cast hpart
    rw [hreal, div_self hcard_pos.ne']
  have hfail := prob_not_successSet_le (M_fin := M_fin) hC₁ hm hε hminL htyp
  linarith

lemma minLevel_expectedEdges_le (L : ℕ) (q : unitInterval) :
    minLevel (expectedEdges (3 ^ L) q) ≤ L := by
  rw [minLevel_def, Nat.ceil_le]
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  have hch : ((3 ^ L).choose 3 : ℝ) ≤ ((3 ^ L : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast choose_three_le_cube (3 ^ L)
  have hm_nn : 0 ≤ expectedEdges (3 ^ L) q := expectedEdges_nonneg (3 ^ L) q
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · rw [← hm0]
    simp
  · have hm_le : expectedEdges (3 ^ L) q ≤ (3 : ℝ) ^ (3 * L) := by
      rw [expectedEdges_def]
      calc (q : ℝ) * ((3 ^ L).choose 3 : ℝ)
          ≤ 1 * ((3 ^ L : ℕ) : ℝ) ^ 3 := mul_le_mul hq1 hch (Nat.cast_nonneg _) zero_le_one
        _ = ((3 : ℝ) ^ L) ^ 3 := by simp
        _ = (3 : ℝ) ^ (3 * L) := by rw [← pow_mul, mul_comm]
    have hr1_le : (expectedEdges (3 ^ L) q) ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ L := by
      calc (expectedEdges (3 ^ L) q) ^ ((1 : ℝ) / 3)
          ≤ ((3 : ℝ) ^ (3 * L)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hm_pos.le hm_le (by norm_num)
        _ = ((3 : ℝ) ^ ((3 * L : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_natCast]
        _ = (3 : ℝ) ^ (((3 * L : ℕ) : ℝ) * ((1 : ℝ) / 3)) :=
            (Real.rpow_mul (by norm_num) _ _).symm
        _ = (3 : ℝ) ^ (L : ℝ) := by
            congr 1
            push_cast
            ring
        _ = (3 : ℝ) ^ L := Real.rpow_natCast 3 L
    calc Real.logb 3 ((expectedEdges (3 ^ L) q) ^ ((1 : ℝ) / 3))
        ≤ Real.logb 3 ((3 : ℝ) ^ L) :=
          (Real.logb_le_logb (by norm_num) (Real.rpow_pos_of_pos hm_pos _) (by positivity)).mpr
            hr1_le
      _ = (L : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma totalTestCount_le_bound {L ℓ_min C₁ M_fin : ℕ} (hC₁ : 1 ≤ C₁) {mBar : ℝ}
    (hm : 8 ≤ mBar) :
    (totalTestCount L ℓ_min (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin : ℝ) ≤
      ((L + M_fin : ℕ) : ℝ) * ((C₁ : ℝ) ^ 3 + 1) * ((C₁ : ℝ) + 1) * mBar := by
  have hm_pos : 0 < mBar := by linarith
  have hr1_ge : 2 ≤ mBar ^ ((1 : ℝ) / 3) := two_le_rpow_one_third hm
  have hr2_ge : 4 ≤ mBar ^ ((2 : ℝ) / 3) := four_le_rpow_two_thirds hm
  have hC₁_ge : (1 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC₁
  have hR_le : (numRounds (C₁ ^ 3) mBar : ℝ) ≤ ((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3) := by
    have hlt := numRounds_lt_add_one (C₂ := C₁ ^ 3) (Nat.one_le_pow 3 C₁ hC₁) hm_pos
    push_cast at hlt
    nlinarith
  have hB_le : (numBuckets C₁ mBar : ℝ) ≤ ((C₁ : ℝ) + 1) * mBar ^ ((1 : ℝ) / 3) := by
    have hlt := numBuckets_lt_add_one hC₁ hm_pos
    nlinarith
  have hr_mul : mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3) = mBar := by
    rw [← Real.rpow_add hm_pos]
    norm_num
  have hRB : (numRounds (C₁ ^ 3) mBar : ℝ) * (numBuckets C₁ mBar : ℝ) ≤
      ((C₁ : ℝ) ^ 3 + 1) * ((C₁ : ℝ) + 1) * mBar := by
    calc (numRounds (C₁ ^ 3) mBar : ℝ) * (numBuckets C₁ mBar : ℝ)
        ≤ (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) *
            (((C₁ : ℝ) + 1) * mBar ^ ((1 : ℝ) / 3)) :=
          mul_le_mul hR_le hB_le (Nat.cast_nonneg _) (by positivity)
      _ = ((C₁ : ℝ) ^ 3 + 1) * ((C₁ : ℝ) + 1) *
            (mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3)) := by ring
      _ = ((C₁ : ℝ) ^ 3 + 1) * ((C₁ : ℝ) + 1) * mBar := by rw [hr_mul]
  have hsub_le : ((L - ℓ_min) + M_fin : ℕ) ≤ L + M_fin :=
    Nat.add_le_add_right (Nat.sub_le L ℓ_min) M_fin
  have hsub_real : (((L - ℓ_min) + M_fin : ℕ) : ℝ) ≤ ((L + M_fin : ℕ) : ℝ) := by
    exact_mod_cast hsub_le
  rw [totalTestCount_def]
  push_cast
  calc (((L - ℓ_min : ℕ) : ℝ) * ((numRounds (C₁ ^ 3) mBar : ℝ) * (numBuckets C₁ mBar : ℝ)) +
        (M_fin : ℝ) * ((numRounds (C₁ ^ 3) mBar : ℝ) * (numBuckets C₁ mBar : ℝ)))
      = (((L - ℓ_min) + M_fin : ℕ) : ℝ) *
          ((numRounds (C₁ ^ 3) mBar : ℝ) * (numBuckets C₁ mBar : ℝ)) := by
        push_cast; ring
    _ ≤ ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * ((C₁ : ℝ) + 1) * mBar) :=
        mul_le_mul hsub_real hRB (by positivity) (Nat.cast_nonneg _)
    _ = ((L : ℝ) + (M_fin : ℝ)) * ((C₁ : ℝ) ^ 3 + 1) * ((C₁ : ℝ) + 1) * mBar := by
        push_cast; ring

lemma decodingOps_regime_gt_two_thirds {L ℓ_min C₁ M_fin : ℕ} {θ mBar : ℝ}
    (hC₁ : 1 ≤ C₁) (hm : 8 ≤ mBar) (hθ : θ > 2 / 3)
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {D : FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin}
    (hops : (decodingOps L ℓ_min (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin H D : ℝ) ≤
      (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) * (168 * eMax θ mBar)) :
    (decodingOps L ℓ_min (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin H D : ℝ) ≤
      2016 * ((C₁ : ℝ) ^ 3 + 1) * ((L + M_fin : ℕ) : ℝ) * mBar ^ ((5 : ℝ) / 3) := by
  have hm_pos : 0 < mBar := by linarith
  have hr2_ge : 4 ≤ mBar ^ ((2 : ℝ) / 3) := four_le_rpow_two_thirds hm
  have hR_le : (numRounds (C₁ ^ 3) mBar : ℝ) ≤ ((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3) := by
    have hlt := numRounds_lt_add_one (C₂ := C₁ ^ 3) (Nat.one_le_pow 3 C₁ hC₁) hm_pos
    push_cast at hlt
    nlinarith
  have hemax : eMax θ mBar = 12 * mBar := by
    rw [eMax_def]
    split_ifs
    rfl
  have hsub_real : (((L - ℓ_min) + M_fin : ℕ) : ℝ) ≤ ((L + M_fin : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le L ℓ_min) M_fin
  have hr_53 : mBar ^ ((2 : ℝ) / 3) * mBar = mBar ^ ((5 : ℝ) / 3) := by
    calc mBar ^ ((2 : ℝ) / 3) * mBar
        = mBar ^ ((2 : ℝ) / 3) * mBar ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = mBar ^ ((2 : ℝ) / 3 + 1) := (Real.rpow_add hm_pos _ _).symm
      _ = mBar ^ ((5 : ℝ) / 3) := by norm_num
  refine hops.trans ?_
  rw [hemax]
  calc (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) * (168 * (12 * mBar))
      ≤ ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) *
          (2016 * mBar) := by
        have h1 : (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) ≤
            ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) :=
          mul_le_mul hsub_real hR_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) * (168 * (12 * mBar))
            = (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) * (2016 * mBar) := by
              ring
          _ ≤ ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) *
                (2016 * mBar) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2016 * ((C₁ : ℝ) ^ 3 + 1) * ((L + M_fin : ℕ) : ℝ) *
          (mBar ^ ((2 : ℝ) / 3) * mBar) := by ring
    _ = 2016 * ((C₁ : ℝ) ^ 3 + 1) * ((L + M_fin : ℕ) : ℝ) * mBar ^ ((5 : ℝ) / 3) := by
        rw [hr_53]

lemma decodingOps_regime_le_two_thirds {L ℓ_min C₁ M_fin : ℕ} {θ mBar : ℝ}
    (hC₁ : 1 ≤ C₁) (hm : 8 ≤ mBar) (hθ : θ ≤ 2 / 3)
    {H : UniformHypergraph 3 (Fin (3 ^ L))}
    {D : FullDesign L (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin}
    (hops : (decodingOps L ℓ_min (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin H D : ℝ) ≤
      (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) * (168 * eMax θ mBar)) :
    (decodingOps L ℓ_min (numRounds (C₁ ^ 3) mBar) (numBuckets C₁ mBar) M_fin H D : ℝ) ≤
      336 * ((C₁ : ℝ) ^ 3 + 1) * ((L + M_fin : ℕ) : ℝ) *
        (mBar ^ ((5 : ℝ) / 3) * (Real.log mBar) ^ 2) := by
  have hm_pos : 0 < mBar := by linarith
  have hr2_ge : 4 ≤ mBar ^ ((2 : ℝ) / 3) := four_le_rpow_two_thirds hm
  have hR_le : (numRounds (C₁ ^ 3) mBar : ℝ) ≤ ((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3) := by
    have hlt := numRounds_lt_add_one (C₂ := C₁ ^ 3) (Nat.one_le_pow 3 C₁ hC₁) hm_pos
    push_cast at hlt
    nlinarith
  have hemax : eMax θ mBar = 2 * mBar * (Real.log mBar) ^ 2 := by
    rw [eMax_def]
    split_ifs with hgt
    · linarith
    · rfl
  have hsub_real : (((L - ℓ_min) + M_fin : ℕ) : ℝ) ≤ ((L + M_fin : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le L ℓ_min) M_fin
  have hr_53 : mBar ^ ((2 : ℝ) / 3) * mBar = mBar ^ ((5 : ℝ) / 3) := by
    calc mBar ^ ((2 : ℝ) / 3) * mBar
        = mBar ^ ((2 : ℝ) / 3) * mBar ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = mBar ^ ((2 : ℝ) / 3 + 1) := (Real.rpow_add hm_pos _ _).symm
      _ = mBar ^ ((5 : ℝ) / 3) := by norm_num
  refine hops.trans ?_
  rw [hemax]
  calc (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) *
          (168 * (2 * mBar * (Real.log mBar) ^ 2))
      ≤ ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) *
          (336 * mBar * (Real.log mBar) ^ 2) := by
        have h1 : (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) ≤
            ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) :=
          mul_le_mul hsub_real hR_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) *
                (168 * (2 * mBar * (Real.log mBar) ^ 2))
            = (((L - ℓ_min) + M_fin : ℕ) : ℝ) * (numRounds (C₁ ^ 3) mBar : ℝ) *
                (336 * mBar * (Real.log mBar) ^ 2) := by ring
          _ ≤ ((L + M_fin : ℕ) : ℝ) * (((C₁ : ℝ) ^ 3 + 1) * mBar ^ ((2 : ℝ) / 3)) *
                (336 * mBar * (Real.log mBar) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 336 * ((C₁ : ℝ) ^ 3 + 1) * ((L + M_fin : ℕ) : ℝ) *
          ((mBar ^ ((2 : ℝ) / 3) * mBar) * (Real.log mBar) ^ 2) := by ring
    _ = 336 * ((C₁ : ℝ) ^ 3 + 1) * ((L + M_fin : ℕ) : ℝ) *
          (mBar ^ ((5 : ℝ) / 3) * (Real.log mBar) ^ 2) := by rw [hr_53]

end FixedHypergraphRecovery

/-! ### 2. Joint `(H, D)` recovery and Theorem 1 (`thm:main`) -/

section MainTheorem

/-- Padded decoder (`Section 2.1`): embeds `H₀ : UniformHypergraph 3 (Fin n)` into
`Fin (3 ^ padLevel n)` with isolated dummy vertices, runs `decodeHypergraph`, and restricts
back to `Fin n` via `comapEmbedding (padEmbed n)`. -/
noncomputable def decodeHypergraphPadded (n ℓ_min R B M_fin : ℕ)
    (H₀ : UniformHypergraph 3 (Fin n)) (D : FullDesign (padLevel n) R B M_fin) :
    UniformHypergraph 3 (Fin n) :=
  comapEmbedding (padEmbed n)
    (decodeHypergraph (padLevel n) ℓ_min R B M_fin (mapEmbedding (padEmbed n) H₀) D)

/-- Operation count of the padded decoder on `H₀ : UniformHypergraph 3 (Fin n)`. -/
noncomputable def decodingOpsPadded (n ℓ_min R B M_fin : ℕ)
    (H₀ : UniformHypergraph 3 (Fin n)) (D : FullDesign (padLevel n) R B M_fin) : ℕ :=
  decodingOps (padLevel n) ℓ_min R B M_fin (mapEmbedding (padEmbed n) H₀) D

@[simp]
lemma comapEmbedding_mapEmbedding {r : ℕ} {U V : Type*}
    (ι : U ↪ V) (H : UniformHypergraph r U) :
    comapEmbedding ι (mapEmbedding ι H) = H := by
  ext e
  simp [mem_comapEmbedding_edges_iff, mem_mapEmbedding_edges_iff]

private lemma measurableSet_uniformHypergraph_fin {r n : ℕ}
    (S : Set (UniformHypergraph r (Fin n))) :
    MeasurableSet S := by
  classical
  let F : Finset (Finset (Finset (Fin n))) :=
    (Finset.univ : Finset (Finset (Fin n))).powerset.filter
      (fun E : Finset (Finset (Fin n)) ↦ ofEdgeSet r (Fin n) (E : Set (Finset (Fin n))) ∈ S)
  have hS : S = ⋃ E ∈ F,
      ({ofEdgeSet r (Fin n) (E : Set (Finset (Fin n)))} :
        Set (UniformHypergraph r (Fin n))) := by
    ext H
    simp only [F, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Set.mem_singleton_iff, exists_prop]
    refine ⟨fun hH ↦ ⟨H.edges, ?_, ?_⟩, ?_⟩
    · simpa [ofEdgeSet_edges] using hH
    · exact (ofEdgeSet_edges H).symm
    · rintro ⟨E, hES, rfl⟩
      exact hES
  rw [hS]
  exact Finset.measurableSet_biUnion _ fun E _ ↦ measurableSet_singleton _

private lemma measurableSet_prod_uniformHypergraph_fin {r n : ℕ} {β : Type*}
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (E : Set (UniformHypergraph r (Fin n) × β)) :
    MeasurableSet E := by
  let fβ : Fintype β := Fintype.ofFinite β
  have hE : E = ⋃ b ∈ @Finset.univ β fβ,
      ({H : UniformHypergraph r (Fin n) | (H, b) ∈ E} ×ˢ ({b} : Set β)) := by
    ext ⟨H, b⟩
    simp [@Finset.mem_univ β fβ]
  rw [hE]
  exact Finset.measurableSet_biUnion (@Finset.univ β fβ) fun b _ ↦
    (measurableSet_uniformHypergraph_fin _).prod (measurableSet_singleton b)

private lemma prod_measureReal_le_of_fiber {r n : ℕ} {β : Type*}
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P_H : Measure (UniformHypergraph r (Fin n))) [IsProbabilityMeasure P_H]
    (P_D : Measure β) [IsProbabilityMeasure P_D]
    (S_typ : Set (UniformHypergraph r (Fin n)))
    (E : Set (UniformHypergraph r (Fin n) × β))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hfib : ∀ H ∈ S_typ, P_D.real (Prod.mk H ⁻¹' E) ≤ δ) :
    (P_H.prod P_D).real E ≤ P_H.real S_typᶜ + δ := by
  have hE_meas : MeasurableSet E := measurableSet_prod_uniformHypergraph_fin E
  have hS_meas : MeasurableSet S_typᶜ := (measurableSet_uniformHypergraph_fin S_typ).compl
  have hpt : ∀ H : UniformHypergraph r (Fin n),
      P_D (Prod.mk H ⁻¹' E) ≤ S_typᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) H +
        ENNReal.ofReal δ := by
    intro H
    by_cases hH : H ∈ S_typ
    · have hnot : H ∉ S_typᶜ := Set.notMem_compl_iff.mpr hH
      rw [Set.indicator_of_notMem hnot, zero_add, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hfib H hH)
    · have hmem : H ∈ S_typᶜ := hH
      rw [Set.indicator_of_mem hmem]
      calc P_D (Prod.mk H ⁻¹' E)
          ≤ P_D Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ 1 + ENNReal.ofReal δ := le_self_add
  have hlint : (P_H.prod P_D) E ≤ P_H S_typᶜ + ENNReal.ofReal δ := by
    calc (P_H.prod P_D) E
        = ∫⁻ H, P_D (Prod.mk H ⁻¹' E) ∂P_H := MeasureTheory.Measure.prod_apply hE_meas
      _ ≤ ∫⁻ H, (S_typᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) H + ENNReal.ofReal δ) ∂P_H :=
          lintegral_mono hpt
      _ = (∫⁻ H, S_typᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) H ∂P_H) +
            (∫⁻ _H, ENNReal.ofReal δ ∂P_H) :=
          lintegral_add_left (measurable_const.indicator hS_meas) _
      _ = P_H S_typᶜ + ENNReal.ofReal δ := by
          rw [lintegral_indicator hS_meas]
          simp
  rw [measureReal_def, measureReal_def]
  have htop : P_H S_typᶜ + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P_H _, ENNReal.ofReal_ne_top⟩
  exact (ENNReal.toReal_mono htop hlint).trans_eq
    (by rw [ENNReal.toReal_add (measure_ne_top P_H _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ])

private lemma exp_five_lt_336 : Real.exp 5 < 336 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h5]
  calc (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
    _ < 336 := by norm_num

private lemma final_term_bound {θ mBar : ℝ} {N : ℕ} (hN8 : 8 ≤ N) (hm1 : 1 ≤ mBar)
    (hmN : mBar ≤ (N : ℝ) ^ 3) :
    168 * eMax θ mBar * ((1 : ℝ) / 336) ^ (finalMacroRounds 5 N) ≤ 2016 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hm_pos : 0 < mBar := by linarith
  have hemax_le : eMax θ mBar ≤ 12 * (N : ℝ) ^ 9 := by
    rw [eMax_def]
    split_ifs with hθ
    · have hN3_le : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 9 := pow_le_pow_right₀ hN1 (by decide)
      linarith
    · have hlog_nn : 0 ≤ Real.log mBar := Real.log_nonneg hm1
      have hlog_le : Real.log mBar ≤ mBar :=
        (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
      have hlogsq : (Real.log mBar) ^ 2 ≤ mBar ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have hm3 : mBar ^ 3 ≤ ((N : ℝ) ^ 3) ^ 3 := pow_le_pow_left₀ hm_pos.le hmN 3
      calc 2 * mBar * (Real.log mBar) ^ 2
          ≤ 2 * mBar * mBar ^ 2 := mul_le_mul_of_nonneg_left hlogsq (by positivity)
        _ = 2 * mBar ^ 3 := by ring
        _ ≤ 2 * ((N : ℝ) ^ 3) ^ 3 := by linarith
        _ = 2 * (N : ℝ) ^ 9 := by ring
        _ ≤ 12 * (N : ℝ) ^ 9 := by linarith [pow_nonneg hN_pos.le 9]
  have hlog336 : 5 < Real.log 336 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 5) exp_five_lt_336
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hM_ge : 5 * Real.log (N : ℝ) ≤ (finalMacroRounds 5 N : ℝ) := le_finalMacroRounds 5 N
  have hpow_le : ((1 : ℝ) / 336) ^ (finalMacroRounds 5 N) ≤ 1 / (N : ℝ) ^ 25 := by
    have h1_lt : (1 : ℝ) / 336 ≤ 1 := by norm_num
    have hpos336 : (0 : ℝ) < (1 : ℝ) / 336 := by norm_num
    calc ((1 : ℝ) / 336) ^ (finalMacroRounds 5 N)
        = ((1 : ℝ) / 336) ^ ((finalMacroRounds 5 N : ℝ)) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ ((1 : ℝ) / 336) ^ (5 * Real.log (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hpos336 h1_lt hM_ge
      _ = Real.exp (Real.log ((1 : ℝ) / 336) * (5 * Real.log (N : ℝ))) :=
          Real.rpow_def_of_pos hpos336 _
      _ ≤ Real.exp (-25 * Real.log (N : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hlog_inv : Real.log ((1 : ℝ) / 336) = -Real.log 336 := by
            rw [one_div, Real.log_inv]
          rw [hlog_inv]
          nlinarith
      _ = ((N : ℝ) ^ (-25 : ℝ)) := by
          rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      _ = 1 / (N : ℝ) ^ (25 : ℕ) := by
          rw [show (-25 : ℝ) = -((25 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
            Real.rpow_natCast, ← one_div]
  have hN16 : (N : ℝ) ^ 9 / (N : ℝ) ^ 25 ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    have hpow25 : (N : ℝ) ^ 25 = (N : ℝ) ^ 10 * (N : ℝ) ^ 15 := by ring
    have hpow15 : (1 : ℝ) ≤ (N : ℝ) ^ 15 := one_le_pow₀ hN1
    calc (N : ℝ) ^ 9 * (N : ℝ) = (N : ℝ) ^ 10 * 1 := by ring
      _ ≤ (N : ℝ) ^ 10 * (N : ℝ) ^ 15 := mul_le_mul_of_nonneg_left hpow15 (by positivity)
      _ = 1 * (N : ℝ) ^ 25 := by rw [one_mul, hpow25]
  calc 168 * eMax θ mBar * ((1 : ℝ) / 336) ^ (finalMacroRounds 5 N)
      ≤ (168 * (12 * (N : ℝ) ^ 9)) * (1 / (N : ℝ) ^ 25) :=
        mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
    _ = 2016 * ((N : ℝ) ^ 9 / (N : ℝ) ^ 25) := by ring
    _ ≤ 2016 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hN16 (by norm_num)
    _ = 2016 / (N : ℝ) := by ring

/-- **Theorem 1 (`thm:main`) on power-of-three vertex counts `N_L = 3 ^ L`**:
there exist `C₁ ≥ 155`, `C₂ = C₁^3`, and `C' > 4` such that Algorithm 1 uses `O(m_L log (3^L))`
tests and, with joint `(H, D)` probability tending to `1` as `L → ∞`, Algorithm 2 recovers `H`
exactly (`Ĥ = H`) in `O(m_L^(5/3) log (3^L))` operations when `θ > 2/3` and
`O(m_L^(5/3) log^2 m_L log (3^L))` operations when `θ ≤ 2/3`. -/
theorem theorem_main_pow_three {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℕ → unitInterval}
    (hq : (fun L : ℕ ↦ (q L : ℝ)) =Θ[atTop]
      (fun L : ℕ ↦ ((3 ^ L : ℕ) : ℝ) ^ (-3 * (1 - θ)))) :
    ∃ (C₁ : ℕ) (C₂ : ℕ) (C' : ℝ),
      155 ≤ C₁ ∧ C₂ = C₁ ^ 3 ∧ 4 < C' ∧
      let m : ℕ → ℝ := fun L ↦ expectedEdges (3 ^ L) (q L)
      let R : ℕ → ℕ := fun L ↦ numRounds C₂ (m L)
      let B : ℕ → ℕ := fun L ↦ numBuckets C₁ (m L)
      let M_fin : ℕ → ℕ := fun L ↦ finalMacroRounds C' (3 ^ L)
      let ℓ_min : ℕ → ℕ := fun L ↦ minLevel (m L)
      ((fun L : ℕ ↦ (totalTestCount L (ℓ_min L) (R L) (B L) (M_fin L) : ℝ))
          =O[atTop] (fun L : ℕ ↦ m L * Real.log ((3 ^ L : ℕ) : ℝ))) ∧
      (θ > 2 / 3 → ∃ K_dec > 0,
        Tendsto (fun L : ℕ ↦
          ((binomialRandomMeasure 3 (Fin (3 ^ L)) (q L)).prod
              (fullUnifMeasure L (R L) (B L) (M_fin L))).real
            {p : UniformHypergraph 3 (Fin (3 ^ L)) × FullDesign L (R L) (B L) (M_fin L) |
              decodeHypergraph L (ℓ_min L) (R L) (B L) (M_fin L) p.1 p.2 = p.1 ∧
              (decodingOps L (ℓ_min L) (R L) (B L) (M_fin L) p.1 p.2 : ℝ) ≤
                K_dec * ((m L) ^ ((5 : ℝ) / 3) * Real.log ((3 ^ L : ℕ) : ℝ))})
          atTop (nhds 1)) ∧
      (θ ≤ 2 / 3 → ∃ K_dec > 0,
        Tendsto (fun L : ℕ ↦
          ((binomialRandomMeasure 3 (Fin (3 ^ L)) (q L)).prod
              (fullUnifMeasure L (R L) (B L) (M_fin L))).real
            {p : UniformHypergraph 3 (Fin (3 ^ L)) × FullDesign L (R L) (B L) (M_fin L) |
              decodeHypergraph L (ℓ_min L) (R L) (B L) (M_fin L) p.1 p.2 = p.1 ∧
              (decodingOps L (ℓ_min L) (R L) (B L) (M_fin L) p.1 p.2 : ℝ) ≤
                K_dec * ((m L) ^ ((5 : ℝ) / 3) * (Real.log (m L)) ^ 2 *
                  Real.log ((3 ^ L : ℕ) : ℝ))})
          atTop (nhds 1)) := by
  classical
  refine ⟨155, 155 ^ 3, 5, le_rfl, rfl, by norm_num, ?_⟩
  dsimp only
  let N : ℕ → ℕ := fun L ↦ 3 ^ L
  let m : ℕ → ℝ := fun L ↦ expectedEdges (N L) (q L)
  let R : ℕ → ℕ := fun L ↦ numRounds (155 ^ 3) (m L)
  let B : ℕ → ℕ := fun L ↦ numBuckets 155 (m L)
  let M_fin : ℕ → ℕ := fun L ↦ finalMacroRounds 5 (N L)
  let ℓ_min : ℕ → ℕ := fun L ↦ minLevel (m L)
  have hN_tendsto : Tendsto N atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)
  have hm_bounds : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
      ∀ᶠ L : ℕ in atTop,
        a₁ * ((N L : ℕ) : ℝ) ^ (3 * θ) ≤ m L ∧ m L ≤ a₂ * ((N L : ℕ) : ℝ) ^ (3 * θ) := by
    obtain ⟨hO1, hO2⟩ := hq
    rw [Asymptotics.isBigO_iff] at hO1 hO2
    obtain ⟨C₂, hC₂⟩ := hO1
    obtain ⟨C₁, hC₁⟩ := hO2
    refine ⟨(1 / max C₁ 1) / 12, max C₂ 1 / 6, by positivity, by positivity, ?_⟩
    filter_upwards [hC₁, hC₂, eventually_ge_atTop 2] with L hL1 hL2 hL2_ge
    have hN6 : 6 ≤ N L := by
      have : 3 ^ 2 ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL2_ge
      dsimp only [N]
      omega
    have hN_pos : (0 : ℝ) < ((N L : ℕ) : ℝ) := by positivity
    have hr_pos : 0 < ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) := Real.rpow_pos_of_pos hN_pos _
    have hq_nn : 0 ≤ (q L : ℝ) := unitInterval.nonneg (q L)
    rw [Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hq_nn] at hL1 hL2
    have hmax1 : 0 < max C₁ 1 := by positivity
    have hql : (1 / max C₁ 1) * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) ≤ (q L : ℝ) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hmax1]
      calc ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ))
          ≤ C₁ * (q L : ℝ) := hL1
        _ ≤ max C₁ 1 * (q L : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C₁ 1) hq_nn
        _ = (q L : ℝ) * max C₁ 1 := mul_comm _ _
    have hqu : (q L : ℝ) ≤ max C₂ 1 * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) :=
      hL2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) hr_pos.le)
    have hch_low : ((N L : ℕ) : ℝ) ^ 3 ≤ 12 * ((N L).choose 3 : ℝ) := by
      exact_mod_cast cube_le_choose_three_aux hN6
    have hch_hi : 6 * ((N L).choose 3 : ℝ) ≤ ((N L : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast (choose_three_le_cube_aux (n := N L))
    have hrpow_eq : ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) * ((N L : ℕ) : ℝ) ^ 3 =
        ((N L : ℕ) : ℝ) ^ (3 * θ) := by
      rw [show ((N L : ℕ) : ℝ) ^ (3 : ℕ) = ((N L : ℕ) : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_add hN_pos]
      congr 1
      ring
    refine ⟨?_, ?_⟩
    · calc ((1 / max C₁ 1) / 12) * ((N L : ℕ) : ℝ) ^ (3 * θ)
          = ((1 / max C₁ 1) * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ))) *
              (((N L : ℕ) : ℝ) ^ 3 / 12) := by rw [← hrpow_eq]; ring
        _ ≤ (q L : ℝ) * ((N L).choose 3 : ℝ) :=
            mul_le_mul hql (by linarith) (by positivity) hq_nn
    · calc (q L : ℝ) * ((N L).choose 3 : ℝ)
          ≤ (max C₂ 1 * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ))) *
              (((N L : ℕ) : ℝ) ^ 3 / 6) :=
            mul_le_mul hqu (by linarith) (Nat.cast_nonneg _) (by positivity)
        _ = (max C₂ 1 / 6) * ((N L : ℕ) : ℝ) ^ (3 * θ) := by rw [← hrpow_eq]; ring
  obtain ⟨a₁, a₂, ha₁, ha₂, hm_b⟩ := hm_bounds
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by linarith : 0 < 3 * θ)).comp
        (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul_atTop ha₁)
    filter_upwards [hm_b] with L hL
    exact hL.1
  have hm8_ev : ∀ᶠ L : ℕ in atTop, 8 ≤ m L := hm_tendsto.eventually (eventually_ge_atTop (8 : ℝ))
  have hL_log_bound : ∀ L : ℕ, 1 ≤ L → ((L + M_fin L : ℕ) : ℝ) ≤ 7 * Real.log ((N L : ℕ) : ℝ) := by
    intro L hL1
    have hlog3_ge1 : 1 ≤ Real.log 3 := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    have hlogN_eq : Real.log ((N L : ℕ) : ℝ) = (L : ℝ) * Real.log 3 := by
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hL_le_log : (L : ℝ) ≤ Real.log ((N L : ℕ) : ℝ) := by
      rw [hlogN_eq]
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
    have hlogN_ge1 : 1 ≤ Real.log ((N L : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    have hM_le : (M_fin L : ℝ) ≤ 5 * Real.log ((N L : ℕ) : ℝ) + 1 :=
      finalMacroRounds_le_add_one (by norm_num) (Nat.one_le_pow L 3 (by decide))
    push_cast
    linarith
  have htests : (fun L : ℕ ↦ (totalTestCount L (ℓ_min L) (R L) (B L) (M_fin L) : ℝ)) =O[atTop]
      (fun L : ℕ ↦ m L * Real.log ((N L : ℕ) : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨7 * ((155 : ℝ) ^ 3 + 1) * 156, ?_⟩
    filter_upwards [hm8_ev, eventually_ge_atTop 1] with L hm8 hL1
    have htc := totalTestCount_le_bound (L := L) (ℓ_min := ℓ_min L) (C₁ := 155)
      (M_fin := M_fin L) (by decide) hm8
    have hLlog := hL_log_bound L hL1
    have hm_nn : 0 ≤ m L := by linarith
    have hlog_nn : 0 ≤ Real.log ((N L : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow L 3 (by decide))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg hm_nn hlog_nn)]
    calc (totalTestCount L (ℓ_min L) (R L) (B L) (M_fin L) : ℝ)
        ≤ ((L + M_fin L : ℕ) : ℝ) * ((155 : ℝ) ^ 3 + 1) * ((155 : ℝ) + 1) * m L := htc
      _ ≤ (7 * Real.log ((N L : ℕ) : ℝ)) * ((155 : ℝ) ^ 3 + 1) * 156 * m L := by
          have : ((L + M_fin L : ℕ) : ℝ) * (((155 : ℝ) ^ 3 + 1) * ((155 : ℝ) + 1) * m L) ≤
              (7 * Real.log ((N L : ℕ) : ℝ)) * (((155 : ℝ) ^ 3 + 1) * 156 * m L) :=
            mul_le_mul hLlog (by nlinarith) (by positivity) (by positivity)
          linarith
      _ = 7 * ((155 : ℝ) ^ 3 + 1) * 156 * (m L * Real.log ((N L : ℕ) : ℝ)) := by ring
  obtain ⟨ε, hε_zero, htyp_tendsto⟩ := lemma_typical_pow_three hθ0 hθ1 hq
  have htyp_fail : Tendsto (fun L : ℕ ↦
      (binomialRandomMeasure 3 (Fin (N L)) (q L)).real
        {H : UniformHypergraph 3 (Fin (N L)) | ¬ IsUpperTypical θ (m L) (ε L) H})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun L ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htyp_tendsto)
    let P := binomialRandomMeasure 3 (Fin (N L)) (q L)
    let S : Set (UniformHypergraph 3 (Fin (N L))) := {H | IsTypical θ (m L) (ε L) H}
    have hS_meas : MeasurableSet S := measurableSet_uniformHypergraph_fin S
    have hsub : {H : UniformHypergraph 3 (Fin (N L)) | ¬ IsUpperTypical θ (m L) (ε L) H} ⊆ Sᶜ :=
      fun H hH hS ↦ hH hS.isUpperTypical
    have hcompl : P.real Sᶜ = 1 - P.real S := by
      rw [probReal_compl_eq_one_sub hS_meas]
    exact (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans_eq hcompl
  have hL_div_m : Tendsto (fun L : ℕ ↦ (L : ℝ) * (225796 / (m L) ^ ((1 : ℝ) / 3)))
      atTop (nhds 0) := by
    have hlog_div := ((isLittleO_log_rpow_atTop hθ0).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop.comp hN_tendsto)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    let C_const : ℝ := 225796 / (Real.log 3 * a₁ ^ ((1 : ℝ) / 3))
    refine squeeze_zero' (Eventually.of_forall fun L ↦ ?_) ?_
      (by simpa using hlog_div.const_mul C_const)
    · have hm_nn : 0 ≤ m L := expectedEdges_nonneg (N L) (q L)
      positivity
    filter_upwards [hm_b, hm8_ev, eventually_ge_atTop 1] with L ⟨hml, _⟩ hm8 hL1
    have hN_pos : (0 : ℝ) < ((N L : ℕ) : ℝ) := by positivity
    have hlogN_eq : Real.log ((N L : ℕ) : ℝ) = (L : ℝ) * Real.log 3 := by
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hm13_ge : a₁ ^ ((1 : ℝ) / 3) * ((N L : ℕ) : ℝ) ^ θ ≤ (m L) ^ ((1 : ℝ) / 3) := by
      calc a₁ ^ ((1 : ℝ) / 3) * ((N L : ℕ) : ℝ) ^ θ
          = a₁ ^ ((1 : ℝ) / 3) * (((N L : ℕ) : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 2; ring
        _ = (a₁ * ((N L : ℕ) : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.mul_rpow ha₁.le (Real.rpow_nonneg hN_pos.le _)]
        _ ≤ (m L) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hml (by norm_num)
    have hden_pos : 0 < a₁ ^ ((1 : ℝ) / 3) * ((N L : ℕ) : ℝ) ^ θ := by positivity
    have h1 : 225796 / (m L) ^ ((1 : ℝ) / 3) ≤
        225796 / (a₁ ^ ((1 : ℝ) / 3) * ((N L : ℕ) : ℝ) ^ θ) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hm13_ge
    calc (L : ℝ) * (225796 / (m L) ^ ((1 : ℝ) / 3))
        ≤ (L : ℝ) * (225796 / (a₁ ^ ((1 : ℝ) / 3) * ((N L : ℕ) : ℝ) ^ θ)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
      _ = C_const * (Real.log ((N L : ℕ) : ℝ) / ((N L : ℕ) : ℝ) ^ θ) := by
          dsimp only [C_const]
          rw [hlogN_eq]
          field_simp [hlog3_pos.ne', hden_pos.ne']
  have hfin_zero : Tendsto (fun L : ℕ ↦ 168 * eMax θ (m L) * ((1 : ℝ) / 336) ^ (M_fin L))
      atTop (nhds 0) := by
    have h2016 : Tendsto (fun L : ℕ ↦ (2016 : ℝ) / ((N L : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_tendsto)
    refine squeeze_zero' (Eventually.of_forall fun L ↦ ?_) ?_ h2016
    · have hm_nn : 0 ≤ m L := expectedEdges_nonneg (N L) (q L)
      have hemax_nn : 0 ≤ eMax θ (m L) := by
        rw [eMax_def]; split_ifs <;> positivity
      positivity
    · filter_upwards [hm8_ev, eventually_ge_atTop 2] with L hm8 hL2
      have hN8 : 8 ≤ N L := by
        have : 3 ^ 2 ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL2
        dsimp only [N]
        omega
      have hmN : m L ≤ ((N L : ℕ) : ℝ) ^ 3 := by
        dsimp only [m]
        rw [expectedEdges_def]
        have hch : ((N L).choose 3 : ℝ) ≤ ((N L : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast choose_three_le_cube (N L)
        calc (q L : ℝ) * ((N L).choose 3 : ℝ)
            ≤ 1 * ((N L : ℕ) : ℝ) ^ 3 :=
              mul_le_mul (unitInterval.le_one _) hch (Nat.cast_nonneg _) zero_le_one
          _ = ((N L : ℕ) : ℝ) ^ 3 := one_mul _
      exact final_term_bound hN8 (by linarith) hmN
  have hε1_ev : ∀ᶠ L : ℕ in atTop, ε L ≤ 1 :=
    hε_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hjoint_succ : Tendsto (fun L : ℕ ↦
      ((binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
          (fullUnifMeasure L (R L) (B L) (M_fin L))).real
        {p : UniformHypergraph 3 (Fin (N L)) × FullDesign L (R L) (B L) (M_fin L) |
          p.2 ∈ successSet L (ℓ_min L) (R L) (B L) (M_fin L) θ (m L) p.1})
      atTop (nhds 1) := by
    have hfail_zero : Tendsto (fun L : ℕ ↦
        ((binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
            (fullUnifMeasure L (R L) (B L) (M_fin L))).real
          ({p : UniformHypergraph 3 (Fin (N L)) × FullDesign L (R L) (B L) (M_fin L) |
            p.2 ∈ successSet L (ℓ_min L) (R L) (B L) (M_fin L) θ (m L) p.1})ᶜ)
        atTop (nhds 0) := by
      have hLsub_div_m : Tendsto (fun L : ℕ ↦
          ((L - ℓ_min L : ℕ) : ℝ) * (225796 / (m L) ^ ((1 : ℝ) / 3))) atTop (nhds 0) := by
        refine squeeze_zero' (Eventually.of_forall fun L ↦ ?_) (Eventually.of_forall fun L ↦ ?_)
          hL_div_m
        · have hm_nn : 0 ≤ m L := expectedEdges_nonneg (N L) (q L)
          positivity
        · have hm_nn : 0 ≤ m L := expectedEdges_nonneg (N L) (q L)
          have hsub : ((L - ℓ_min L : ℕ) : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast Nat.sub_le L (ℓ_min L)
          exact mul_le_mul_of_nonneg_right hsub (by positivity)
      have hsum_zero : Tendsto (fun L : ℕ ↦
          (binomialRandomMeasure 3 (Fin (N L)) (q L)).real
            {H | ¬ IsUpperTypical θ (m L) (ε L) H} +
          (((L - ℓ_min L : ℕ) : ℝ) * (225796 / (m L) ^ ((1 : ℝ) / 3)) +
            168 * eMax θ (m L) * ((1 : ℝ) / 336) ^ (M_fin L))) atTop (nhds 0) := by
        simpa using htyp_fail.add (hLsub_div_m.add hfin_zero)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
      filter_upwards [hm8_ev, hε1_ev] with L hm8 hε1
      have hB_pos : 0 < B L := numBuckets_pos 155 (m L)
      have : Nonempty (FullDesign L (R L) (B L) (M_fin L)) :=
        nonemptyFullDesign L (R L) hB_pos (M_fin L)
      have : IsProbabilityMeasure (fullUnifMeasure L (R L) (B L) (M_fin L)) :=
        ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
      have hδ_nn : 0 ≤ ((L - ℓ_min L : ℕ) : ℝ) * (225796 / (m L) ^ ((1 : ℝ) / 3)) +
          168 * eMax θ (m L) * ((1 : ℝ) / 336) ^ (M_fin L) := by
        have hm_nn : 0 ≤ m L := expectedEdges_nonneg (N L) (q L)
        have hemax_nn : 0 ≤ eMax θ (m L) := by rw [eMax_def]; split_ifs <;> positivity
        positivity
      refine prod_measureReal_le_of_fiber _ _
        {H | IsUpperTypical θ (m L) (ε L) H} _ hδ_nn fun H hH ↦ ?_
      have hpre_eq : Prod.mk H ⁻¹' ({p : UniformHypergraph 3 (Fin (N L)) ×
            FullDesign L (R L) (B L) (M_fin L) |
            p.2 ∈ successSet L (ℓ_min L) (R L) (B L) (M_fin L) θ (m L) p.1})ᶜ =
          ((Finset.univ \ successSet L (ℓ_min L) (R L) (B L) (M_fin L) θ (m L) H :
            Finset (FullDesign L (R L) (B L) (M_fin L))) :
            Set (FullDesign L (R L) (B L) (M_fin L))) := by
        ext D
        simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        rfl
      rw [hpre_eq]
      exact prob_not_successSet_le (M_fin := M_fin L) le_rfl hm8 hε1
        (minLevel_expectedEdges_le L (q L)) hH
    have h1 : Tendsto (fun L : ℕ ↦
        1 - ((binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
            (fullUnifMeasure L (R L) (B L) (M_fin L))).real
          ({p : UniformHypergraph 3 (Fin (N L)) × FullDesign L (R L) (B L) (M_fin L) |
            p.2 ∈ successSet L (ℓ_min L) (R L) (B L) (M_fin L) θ (m L) p.1})ᶜ)
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail_zero
    refine h1.congr fun L ↦ ?_
    let P_j := (binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
      (fullUnifMeasure L (R L) (B L) (M_fin L))
    let E_j : Set (UniformHypergraph 3 (Fin (N L)) × FullDesign L (R L) (B L) (M_fin L)) :=
      {p | p.2 ∈ successSet L (ℓ_min L) (R L) (B L) (M_fin L) θ (m L) p.1}
    have hB_pos : 0 < B L := numBuckets_pos 155 (m L)
    have : Nonempty (FullDesign L (R L) (B L) (M_fin L)) :=
      nonemptyFullDesign L (R L) hB_pos (M_fin L)
    have : IsProbabilityMeasure (fullUnifMeasure L (R L) (B L) (M_fin L)) :=
      ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
    have hE_meas : MeasurableSet E_j := measurableSet_prod_uniformHypergraph_fin E_j
    change 1 - P_j.real E_jᶜ = P_j.real E_j
    rw [probReal_compl_eq_one_sub hE_meas]
    ring
  refine ⟨htests, fun hθ_gt ↦ ?_, fun hθ_le ↦ ?_⟩
  · refine ⟨7 * (2016 * ((155 : ℝ) ^ 3 + 1)), by positivity, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoint_succ
      (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hm8_ev, eventually_ge_atTop 1] with L hm8 hL1
      let P_j := (binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
        (fullUnifMeasure L (R L) (B L) (M_fin L))
      have hB_pos : 0 < B L := numBuckets_pos 155 (m L)
      have : Nonempty (FullDesign L (R L) (B L) (M_fin L)) :=
        nonemptyFullDesign L (R L) hB_pos (M_fin L)
      have : IsProbabilityMeasure (fullUnifMeasure L (R L) (B L) (M_fin L)) :=
        ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
      refine measureReal_mono (μ := P_j) (fun p hp ↦ ?_) (measure_ne_top P_j _)
      rw [Set.mem_ofPred_eq, successSet, Finset.mem_filter] at hp
      obtain ⟨_, heq, hops⟩ := hp
      refine ⟨heq, ?_⟩
      have hdec := decodingOps_regime_gt_two_thirds (by decide : 1 ≤ 155) hm8 hθ_gt hops
      have hLlog := hL_log_bound L hL1
      have hm_nn : 0 ≤ m L := by linarith
      calc (decodingOps L (ℓ_min L) (R L) (B L) (M_fin L) p.1 p.2 : ℝ)
          ≤ 2016 * ((155 : ℝ) ^ 3 + 1) * ((L + M_fin L : ℕ) : ℝ) * (m L) ^ ((5 : ℝ) / 3) := hdec
        _ ≤ 2016 * ((155 : ℝ) ^ 3 + 1) * (7 * Real.log ((N L : ℕ) : ℝ)) *
              (m L) ^ ((5 : ℝ) / 3) := by
            have h1 : 2016 * ((155 : ℝ) ^ 3 + 1) * ((L + M_fin L : ℕ) : ℝ) ≤
                2016 * ((155 : ℝ) ^ 3 + 1) * (7 * Real.log ((N L : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLlog (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm_nn _)
        _ = 7 * (2016 * ((155 : ℝ) ^ 3 + 1)) *
              ((m L) ^ ((5 : ℝ) / 3) * Real.log ((N L : ℕ) : ℝ)) := by ring
    · filter_upwards [hm8_ev] with L _
      let P_j := (binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
        (fullUnifMeasure L (R L) (B L) (M_fin L))
      have hB_pos : 0 < B L := numBuckets_pos 155 (m L)
      have : Nonempty (FullDesign L (R L) (B L) (M_fin L)) :=
        nonemptyFullDesign L (R L) hB_pos (M_fin L)
      have : IsProbabilityMeasure (fullUnifMeasure L (R L) (B L) (M_fin L)) :=
        ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
      rw [← probReal_univ (μ := P_j)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top P_j _)
  · refine ⟨7 * (336 * ((155 : ℝ) ^ 3 + 1)), by positivity, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoint_succ
      (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hm8_ev, eventually_ge_atTop 1] with L hm8 hL1
      let P_j := (binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
        (fullUnifMeasure L (R L) (B L) (M_fin L))
      have hB_pos : 0 < B L := numBuckets_pos 155 (m L)
      have : Nonempty (FullDesign L (R L) (B L) (M_fin L)) :=
        nonemptyFullDesign L (R L) hB_pos (M_fin L)
      have : IsProbabilityMeasure (fullUnifMeasure L (R L) (B L) (M_fin L)) :=
        ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
      refine measureReal_mono (μ := P_j) (fun p hp ↦ ?_) (measure_ne_top P_j _)
      rw [Set.mem_ofPred_eq, successSet, Finset.mem_filter] at hp
      obtain ⟨_, heq, hops⟩ := hp
      refine ⟨heq, ?_⟩
      have hdec := decodingOps_regime_le_two_thirds (by decide : 1 ≤ 155) hm8 hθ_le hops
      have hLlog := hL_log_bound L hL1
      have hm_nn : 0 ≤ m L := by linarith
      calc (decodingOps L (ℓ_min L) (R L) (B L) (M_fin L) p.1 p.2 : ℝ)
          ≤ 336 * ((155 : ℝ) ^ 3 + 1) * ((L + M_fin L : ℕ) : ℝ) *
              ((m L) ^ ((5 : ℝ) / 3) * (Real.log (m L)) ^ 2) := hdec
        _ ≤ 336 * ((155 : ℝ) ^ 3 + 1) * (7 * Real.log ((N L : ℕ) : ℝ)) *
              ((m L) ^ ((5 : ℝ) / 3) * (Real.log (m L)) ^ 2) := by
            have h1 : 336 * ((155 : ℝ) ^ 3 + 1) * ((L + M_fin L : ℕ) : ℝ) ≤
                336 * ((155 : ℝ) ^ 3 + 1) * (7 * Real.log ((N L : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hLlog (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 7 * (336 * ((155 : ℝ) ^ 3 + 1)) *
              ((m L) ^ ((5 : ℝ) / 3) * (Real.log (m L)) ^ 2 * Real.log ((N L : ℕ) : ℝ)) := by ring
    · filter_upwards [hm8_ev] with L _
      let P_j := (binomialRandomMeasure 3 (Fin (N L)) (q L)).prod
        (fullUnifMeasure L (R L) (B L) (M_fin L))
      have hB_pos : 0 < B L := numBuckets_pos 155 (m L)
      have : Nonempty (FullDesign L (R L) (B L) (M_fin L)) :=
        nonemptyFullDesign L (R L) hB_pos (M_fin L)
      have : IsProbabilityMeasure (fullUnifMeasure L (R L) (B L) (M_fin L)) :=
        ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
      rw [← probReal_univ (μ := P_j)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top P_j _)

/-- **Theorem 1 (`thm:main`) for general vertex counts `n : ℕ`** via dummy-vertex padding
(`Section 2.1`): embedding `H₀ ~ ER(n, q_n)` into `Fin (3 ^ padLevel n)` with isolated dummy
vertices and running the hierarchical splitting scheme uses `O(m_n log n)` tests and, with
joint `(H₀, D)` probability tending to `1` as `n → ∞`, recovers `H₀` exactly (`Ĥ = H₀`) in
`O(m_n^(5/3) log n)` operations when `θ > 2/3` and `O(m_n^(5/3) log^2 m_n log n)` operations
when `θ ≤ 2/3`. -/
theorem theorem_main {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-3 * (1 - θ)))) :
    ∃ (C₁ : ℕ) (C₂ : ℕ) (C' : ℝ),
      155 ≤ C₁ ∧ C₂ = C₁ ^ 3 ∧ 4 < C' ∧
      let m : ℕ → ℝ := fun n ↦ expectedEdges n (q n)
      let L : ℕ → ℕ := fun n ↦ padLevel n
      let m_pad : ℕ → ℝ := fun n ↦ expectedEdges (3 ^ L n) (q n)
      let R : ℕ → ℕ := fun n ↦ numRounds C₂ (m_pad n)
      let B : ℕ → ℕ := fun n ↦ numBuckets C₁ (m_pad n)
      let M_fin : ℕ → ℕ := fun n ↦ finalMacroRounds C' (3 ^ L n)
      let ℓ_min : ℕ → ℕ := fun n ↦ minLevel (m_pad n)
      ((fun n : ℕ ↦ (totalTestCount (L n) (ℓ_min n) (R n) (B n) (M_fin n) : ℝ))
          =O[atTop] (fun n : ℕ ↦ m n * Real.log (n : ℝ))) ∧
      (θ > 2 / 3 → ∃ K_dec > 0,
        Tendsto (fun n : ℕ ↦
          ((binomialRandomMeasure 3 (Fin n) (q n)).prod
              (fullUnifMeasure (L n) (R n) (B n) (M_fin n))).real
            {p : UniformHypergraph 3 (Fin n) × FullDesign (L n) (R n) (B n) (M_fin n) |
              decodeHypergraphPadded n (ℓ_min n) (R n) (B n) (M_fin n) p.1 p.2 = p.1 ∧
              (decodingOpsPadded n (ℓ_min n) (R n) (B n) (M_fin n) p.1 p.2 : ℝ) ≤
                K_dec * ((m n) ^ ((5 : ℝ) / 3) * Real.log (n : ℝ))})
          atTop (nhds 1)) ∧
      (θ ≤ 2 / 3 → ∃ K_dec > 0,
        Tendsto (fun n : ℕ ↦
          ((binomialRandomMeasure 3 (Fin n) (q n)).prod
              (fullUnifMeasure (L n) (R n) (B n) (M_fin n))).real
            {p : UniformHypergraph 3 (Fin n) × FullDesign (L n) (R n) (B n) (M_fin n) |
              decodeHypergraphPadded n (ℓ_min n) (R n) (B n) (M_fin n) p.1 p.2 = p.1 ∧
              (decodingOpsPadded n (ℓ_min n) (R n) (B n) (M_fin n) p.1 p.2 : ℝ) ≤
                K_dec * ((m n) ^ ((5 : ℝ) / 3) * (Real.log (m n)) ^ 2 *
                  Real.log (n : ℝ))})
          atTop (nhds 1)) := by
  classical
  refine ⟨155, 155 ^ 3, 5, le_rfl, rfl, by norm_num, ?_⟩
  dsimp only
  let m : ℕ → ℝ := fun n ↦ expectedEdges n (q n)
  let L : ℕ → ℕ := fun n ↦ padLevel n
  let N : ℕ → ℕ := fun n ↦ 3 ^ L n
  let m_pad : ℕ → ℝ := fun n ↦ expectedEdges (N n) (q n)
  let R : ℕ → ℕ := fun n ↦ numRounds (155 ^ 3) (m_pad n)
  let B : ℕ → ℕ := fun n ↦ numBuckets 155 (m_pad n)
  let M_fin : ℕ → ℕ := fun n ↦ finalMacroRounds 5 (N n)
  let ℓ_min : ℕ → ℕ := fun n ↦ minLevel (m_pad n)
  have hfull_prob : ∀ n : ℕ,
      IsProbabilityMeasure (fullUnifMeasure (L n) (R n) (B n) (M_fin n)) := by
    intro n
    have : Nonempty (FullDesign (L n) (R n) (B n) (M_fin n)) :=
      nonemptyFullDesign (L n) (R n) (numBuckets_pos 155 (m_pad n)) (M_fin n)
    exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  obtain ⟨a₁, a₂, ha₁, ha₂, hm_b⟩ := expectedEdges_bounds hq
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by linarith : 0 < 3 * θ)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop ha₁)
    filter_upwards [hm_b] with n hn
    exact hn.1
  have hm8_ev : ∀ᶠ n : ℕ in atTop, 8 ≤ m n := hm_tendsto.eventually (eventually_ge_atTop (8 : ℝ))
  have hlog_ge1 : ∀ n : ℕ, 6 ≤ n → 1 ≤ Real.log (n : ℝ) := by
    intro n hn6
    have hexp_le : Real.exp 1 ≤ (n : ℝ) :=
      Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ n))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have hL_bound : ∀ n : ℕ, 6 ≤ n → (L n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    intro n hn6
    have hL1 : 1 ≤ L n := by
      by_contra h0
      have hp0 : L n = 0 := by omega
      have hle := le_three_pow_padLevel n
      change n ≤ 3 ^ L n at hle
      rw [hp0, pow_zero] at hle
      omega
    have hlt : 3 ^ (L n - 1) < n := Nat.pow_pred_clog_lt_self 3 (by omega)
    have hcast : ((3 ^ (L n - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
    have hlog3_ge1 : 1 ≤ Real.log 3 := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    have hlog_le : ((L n - 1 : ℕ) : ℝ) * Real.log 3 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hcast
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have hsub_le : ((L n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
      nlinarith [(Nat.cast_nonneg (L n - 1) : (0 : ℝ) ≤ ((L n - 1 : ℕ) : ℝ))]
    have hL_eq : (L n : ℝ) = ((L n - 1 : ℕ) : ℝ) + 1 := by
      have : L n = (L n - 1) + 1 := (Nat.sub_add_cancel hL1).symm
      conv_lhs => rw [this]
      push_cast
      ring
    linarith [hlog_ge1 n hn6]
  have hLM_bound : ∀ n : ℕ, 6 ≤ n → ((L n + M_fin n : ℕ) : ℝ) ≤ 18 * Real.log (n : ℝ) := by
    intro n hn6
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_le : ((N n : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      exact_mod_cast three_pow_padLevel_le_three_mul (by omega)
    have hlog3_le2 : Real.log 3 ≤ 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
    have hlogN_le : Real.log ((N n : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
      calc Real.log ((N n : ℕ) : ℝ)
          ≤ Real.log (3 * (n : ℝ)) := Real.log_le_log (by positivity) hN_le
        _ = Real.log 3 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
        _ ≤ 3 * Real.log (n : ℝ) := by linarith [hlog_ge1 n hn6]
    have hM_le : (M_fin n : ℝ) ≤ 5 * Real.log ((N n : ℕ) : ℝ) + 1 :=
      finalMacroRounds_le_add_one (by norm_num) (Nat.one_le_pow (L n) 3 (by decide))
    push_cast
    linarith [hL_bound n hn6, hlog_ge1 n hn6]
  have htests :
      (fun n : ℕ ↦ (totalTestCount (L n) (ℓ_min n) (R n) (B n) (M_fin n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ m n * Real.log (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨18 * 54 * ((155 : ℝ) ^ 3 + 1) * 156, ?_⟩
    filter_upwards [hm8_ev, eventually_ge_atTop 6] with n hm8 hn6
    obtain ⟨hmp_ge, hmp_le⟩ := expectedEdges_padLevel_bounds hn6 (q n)
    have hmp8 : 8 ≤ m_pad n := hm8.trans hmp_ge
    have htc := totalTestCount_le_bound (L := L n) (ℓ_min := ℓ_min n) (C₁ := 155)
      (M_fin := M_fin n) (by decide) hmp8
    have hLM := hLM_bound n hn6
    have hm_nn : 0 ≤ m n := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (zero_le_one.trans (hlog_ge1 n hn6))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg hm_nn hlog_nn)]
    calc (totalTestCount (L n) (ℓ_min n) (R n) (B n) (M_fin n) : ℝ)
        ≤ ((L n + M_fin n : ℕ) : ℝ) * ((155 : ℝ) ^ 3 + 1) * ((155 : ℝ) + 1) * m_pad n := htc
      _ ≤ (18 * Real.log (n : ℝ)) * ((155 : ℝ) ^ 3 + 1) * 156 * (54 * m n) := by
          have h1 : ((L n + M_fin n : ℕ) : ℝ) * (((155 : ℝ) ^ 3 + 1) * ((155 : ℝ) + 1)) ≤
              (18 * Real.log (n : ℝ)) * (((155 : ℝ) ^ 3 + 1) * 156) :=
            mul_le_mul hLM (by norm_num) (by positivity) (by positivity)
          calc ((L n + M_fin n : ℕ) : ℝ) * ((155 : ℝ) ^ 3 + 1) * ((155 : ℝ) + 1) * m_pad n
              = (((L n + M_fin n : ℕ) : ℝ) * (((155 : ℝ) ^ 3 + 1) * ((155 : ℝ) + 1))) *
                  m_pad n := by ring
            _ ≤ ((18 * Real.log (n : ℝ)) * (((155 : ℝ) ^ 3 + 1) * 156)) * (54 * m n) :=
                mul_le_mul h1 hmp_le (by linarith) (by positivity)
            _ = (18 * Real.log (n : ℝ)) * ((155 : ℝ) ^ 3 + 1) * 156 * (54 * m n) := by ring
      _ = 18 * 54 * ((155 : ℝ) ^ 3 + 1) * 156 * (m n * Real.log (n : ℝ)) := by ring
  obtain ⟨ε, hε_zero, htyp_tendsto⟩ := lemma_padded_upperTypical hθ0 hθ1 hq
  have htyp_fail : Tendsto (fun n : ℕ ↦
      (binomialRandomMeasure 3 (Fin n) (q n)).real
        {H₀ : UniformHypergraph 3 (Fin n) |
          ¬ IsUpperTypical θ (m_pad n) (ε n) (mapEmbedding (padEmbed n) H₀)})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htyp_tendsto)
    let P := binomialRandomMeasure 3 (Fin n) (q n)
    let S : Set (UniformHypergraph 3 (Fin n)) :=
      {H₀ | IsUpperTypical θ (m_pad n) (ε n) (mapEmbedding (padEmbed n) H₀)}
    have hS_meas : MeasurableSet S := measurableSet_uniformHypergraph_fin S
    have hcompl : P.real Sᶜ = 1 - P.real S := by
      rw [probReal_compl_eq_one_sub hS_meas]
    exact hcompl.le
  have hL_div_m : Tendsto (fun n : ℕ ↦
      ((L n - ℓ_min n : ℕ) : ℝ) * (225796 / (m_pad n) ^ ((1 : ℝ) / 3)))
      atTop (nhds 0) := by
    have hlog_div := (isLittleO_log_rpow_atTop hθ0).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    let C_const : ℝ := 2 * (225796 / a₁ ^ ((1 : ℝ) / 3))
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_
      (by simpa using hlog_div.const_mul C_const)
    · have hm_nn : 0 ≤ m_pad n := expectedEdges_nonneg (N n) (q n)
      positivity
    filter_upwards [hm_b, hm8_ev, eventually_ge_atTop 6] with n ⟨hml, _⟩ hm8 hn6
    obtain ⟨hmp_ge, _⟩ := expectedEdges_padLevel_bounds hn6 (q n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hm13_ge : a₁ ^ ((1 : ℝ) / 3) * (n : ℝ) ^ θ ≤ (m_pad n) ^ ((1 : ℝ) / 3) := by
      calc a₁ ^ ((1 : ℝ) / 3) * (n : ℝ) ^ θ
          = a₁ ^ ((1 : ℝ) / 3) * ((n : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 2; ring
        _ = (a₁ * (n : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.mul_rpow ha₁.le (Real.rpow_nonneg hn_pos.le _)]
        _ ≤ (m n) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hml (by norm_num)
        _ ≤ (m_pad n) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hmp_ge (by norm_num)
    have hden_pos : 0 < a₁ ^ ((1 : ℝ) / 3) * (n : ℝ) ^ θ := by positivity
    have h1 : 225796 / (m_pad n) ^ ((1 : ℝ) / 3) ≤
        225796 / (a₁ ^ ((1 : ℝ) / 3) * (n : ℝ) ^ θ) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hm13_ge
    have hsub_le : ((L n - ℓ_min n : ℕ) : ℝ) ≤ (L n : ℝ) := by
      exact_mod_cast Nat.sub_le (L n) (ℓ_min n)
    have hL2 : ((L n - ℓ_min n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      hsub_le.trans (hL_bound n hn6)
    have hm_nn : 0 ≤ m_pad n := by linarith
    calc ((L n - ℓ_min n : ℕ) : ℝ) * (225796 / (m_pad n) ^ ((1 : ℝ) / 3))
        ≤ (2 * Real.log (n : ℝ)) * (225796 / (a₁ ^ ((1 : ℝ) / 3) * (n : ℝ) ^ θ)) :=
          mul_le_mul hL2 h1 (by positivity) (by positivity)
      _ = C_const * (Real.log (n : ℝ) / (n : ℝ) ^ θ) := by
          dsimp only [C_const]
          field_simp [hden_pos.ne']
  have hfin_zero : Tendsto (fun n : ℕ ↦ 168 * eMax θ (m_pad n) * ((1 : ℝ) / 336) ^ (M_fin n))
      atTop (nhds 0) := by
    have h2016 : Tendsto (fun n : ℕ ↦ (2016 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ h2016
    · have hm_nn : 0 ≤ m_pad n := expectedEdges_nonneg (N n) (q n)
      have hemax_nn : 0 ≤ eMax θ (m_pad n) := by
        rw [eMax_def]; split_ifs <;> positivity
      positivity
    · filter_upwards [hm8_ev, eventually_ge_atTop 6] with n hm8 hn6
      obtain ⟨hmp_ge, _⟩ := expectedEdges_padLevel_bounds hn6 (q n)
      have hnN : n ≤ N n := le_three_pow_padLevel n
      have hN8 : 8 ≤ N n := by
        have hL2 : 2 ≤ L n := by
          by_contra hlt
          have hL1 : L n ≤ 1 := by omega
          have hpow : 3 ^ L n ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hL1
          change N n ≤ 3 at hpow
          omega
        have : 3 ^ 2 ≤ 3 ^ L n := Nat.pow_le_pow_right (by decide) hL2
        dsimp only [N]
        omega
      have hmN : m_pad n ≤ ((N n : ℕ) : ℝ) ^ 3 := by
        dsimp only [m_pad]
        rw [expectedEdges_def]
        have hch : ((N n).choose 3 : ℝ) ≤ ((N n : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast choose_three_le_cube (N n)
        calc (q n : ℝ) * ((N n).choose 3 : ℝ)
            ≤ 1 * ((N n : ℕ) : ℝ) ^ 3 :=
              mul_le_mul (unitInterval.le_one _) hch (Nat.cast_nonneg _) zero_le_one
          _ = ((N n : ℕ) : ℝ) ^ 3 := one_mul _
      calc 168 * eMax θ (m_pad n) * ((1 : ℝ) / 336) ^ (M_fin n)
          ≤ 2016 / ((N n : ℕ) : ℝ) := final_term_bound hN8 (by linarith) hmN
        _ ≤ 2016 / (n : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hnN)
  have hε1_ev : ∀ᶠ n : ℕ in atTop, ε n ≤ 1 :=
    hε_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hjoint_succ : Tendsto (fun n : ℕ ↦
      ((binomialRandomMeasure 3 (Fin n) (q n)).prod
          (fullUnifMeasure (L n) (R n) (B n) (M_fin n))).real
        {p : UniformHypergraph 3 (Fin n) × FullDesign (L n) (R n) (B n) (M_fin n) |
          p.2 ∈ successSet (L n) (ℓ_min n) (R n) (B n) (M_fin n) θ (m_pad n)
            (mapEmbedding (padEmbed n) p.1)})
      atTop (nhds 1) := by
    have hfail_zero : Tendsto (fun n : ℕ ↦
        ((binomialRandomMeasure 3 (Fin n) (q n)).prod
            (fullUnifMeasure (L n) (R n) (B n) (M_fin n))).real
          ({p : UniformHypergraph 3 (Fin n) × FullDesign (L n) (R n) (B n) (M_fin n) |
            p.2 ∈ successSet (L n) (ℓ_min n) (R n) (B n) (M_fin n) θ (m_pad n)
              (mapEmbedding (padEmbed n) p.1)})ᶜ)
        atTop (nhds 0) := by
      have hsum_zero : Tendsto (fun n : ℕ ↦
          (binomialRandomMeasure 3 (Fin n) (q n)).real
            {H₀ | ¬ IsUpperTypical θ (m_pad n) (ε n) (mapEmbedding (padEmbed n) H₀)} +
          (((L n - ℓ_min n : ℕ) : ℝ) * (225796 / (m_pad n) ^ ((1 : ℝ) / 3)) +
            168 * eMax θ (m_pad n) * ((1 : ℝ) / 336) ^ (M_fin n))) atTop (nhds 0) := by
        simpa using htyp_fail.add (hL_div_m.add hfin_zero)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
      filter_upwards [hm8_ev, hε1_ev, eventually_ge_atTop 6] with n hm8 hε1 hn6
      obtain ⟨hmp_ge, _⟩ := expectedEdges_padLevel_bounds hn6 (q n)
      have hmp8 : 8 ≤ m_pad n := hm8.trans hmp_ge
      have := hfull_prob n
      have hδ_nn : 0 ≤ ((L n - ℓ_min n : ℕ) : ℝ) * (225796 / (m_pad n) ^ ((1 : ℝ) / 3)) +
          168 * eMax θ (m_pad n) * ((1 : ℝ) / 336) ^ (M_fin n) := by
        have hm_nn : 0 ≤ m_pad n := expectedEdges_nonneg (N n) (q n)
        have hemax_nn : 0 ≤ eMax θ (m_pad n) := by rw [eMax_def]; split_ifs <;> positivity
        positivity
      refine prod_measureReal_le_of_fiber _ _
        {H₀ | IsUpperTypical θ (m_pad n) (ε n) (mapEmbedding (padEmbed n) H₀)} _ hδ_nn
        fun H₀ hH₀ ↦ ?_
      have hpre_eq : Prod.mk H₀ ⁻¹' ({p : UniformHypergraph 3 (Fin n) ×
            FullDesign (L n) (R n) (B n) (M_fin n) |
            p.2 ∈ successSet (L n) (ℓ_min n) (R n) (B n) (M_fin n) θ (m_pad n)
              (mapEmbedding (padEmbed n) p.1)})ᶜ =
          ((Finset.univ \ successSet (L n) (ℓ_min n) (R n) (B n) (M_fin n) θ (m_pad n)
              (mapEmbedding (padEmbed n) H₀) :
            Finset (FullDesign (L n) (R n) (B n) (M_fin n))) :
            Set (FullDesign (L n) (R n) (B n) (M_fin n))) := by
        ext D
        simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        rfl
      rw [hpre_eq]
      exact prob_not_successSet_le (M_fin := M_fin n) le_rfl hmp8 hε1
        (minLevel_expectedEdges_le (L n) (q n)) hH₀
    have h1 : Tendsto (fun n : ℕ ↦
        1 - ((binomialRandomMeasure 3 (Fin n) (q n)).prod
            (fullUnifMeasure (L n) (R n) (B n) (M_fin n))).real
          ({p : UniformHypergraph 3 (Fin n) × FullDesign (L n) (R n) (B n) (M_fin n) |
            p.2 ∈ successSet (L n) (ℓ_min n) (R n) (B n) (M_fin n) θ (m_pad n)
              (mapEmbedding (padEmbed n) p.1)})ᶜ)
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail_zero
    refine h1.congr fun n ↦ ?_
    let P_j := (binomialRandomMeasure 3 (Fin n) (q n)).prod
      (fullUnifMeasure (L n) (R n) (B n) (M_fin n))
    let E_j : Set (UniformHypergraph 3 (Fin n) × FullDesign (L n) (R n) (B n) (M_fin n)) :=
      {p | p.2 ∈ successSet (L n) (ℓ_min n) (R n) (B n) (M_fin n) θ (m_pad n)
        (mapEmbedding (padEmbed n) p.1)}
    have := hfull_prob n
    have hE_meas : MeasurableSet E_j := measurableSet_prod_uniformHypergraph_fin E_j
    change 1 - P_j.real E_jᶜ = P_j.real E_j
    rw [probReal_compl_eq_one_sub hE_meas]
    ring
  refine ⟨htests, fun hθ_gt ↦ ?_, fun hθ_le ↦ ?_⟩
  · refine ⟨18 * (54 : ℝ) ^ ((5 : ℝ) / 3) * (2016 * ((155 : ℝ) ^ 3 + 1)), by positivity, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoint_succ
      (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hm8_ev, eventually_ge_atTop 6] with n hm8 hn6
      obtain ⟨hmp_ge, hmp_le⟩ := expectedEdges_padLevel_bounds hn6 (q n)
      have hmp8 : 8 ≤ m_pad n := hm8.trans hmp_ge
      let P_j := (binomialRandomMeasure 3 (Fin n) (q n)).prod
        (fullUnifMeasure (L n) (R n) (B n) (M_fin n))
      have := hfull_prob n
      refine measureReal_mono (μ := P_j) (fun p hp ↦ ?_) (measure_ne_top P_j _)
      rw [Set.mem_ofPred_eq, successSet, Finset.mem_filter] at hp
      obtain ⟨_, heq, hops⟩ := hp
      refine ⟨?_, ?_⟩
      · dsimp only [decodeHypergraphPadded]
        rw [heq, comapEmbedding_mapEmbedding]
      · have hdec := decodingOps_regime_gt_two_thirds (by decide : 1 ≤ 155) hmp8 hθ_gt hops
        have hLM := hLM_bound n hn6
        have hm_nn : 0 ≤ m n := by linarith
        have hmp_pow : (m_pad n) ^ ((5 : ℝ) / 3) ≤
            (54 : ℝ) ^ ((5 : ℝ) / 3) * (m n) ^ ((5 : ℝ) / 3) := by
          calc (m_pad n) ^ ((5 : ℝ) / 3)
              ≤ (54 * m n) ^ ((5 : ℝ) / 3) :=
                Real.rpow_le_rpow (by linarith) hmp_le (by norm_num)
            _ = (54 : ℝ) ^ ((5 : ℝ) / 3) * (m n) ^ ((5 : ℝ) / 3) :=
                Real.mul_rpow (by norm_num) hm_nn
        calc (decodingOpsPadded n (ℓ_min n) (R n) (B n) (M_fin n) p.1 p.2 : ℝ)
            ≤ 2016 * ((155 : ℝ) ^ 3 + 1) * ((L n + M_fin n : ℕ) : ℝ) *
                (m_pad n) ^ ((5 : ℝ) / 3) := hdec
          _ ≤ 2016 * ((155 : ℝ) ^ 3 + 1) * (18 * Real.log (n : ℝ)) *
                ((54 : ℝ) ^ ((5 : ℝ) / 3) * (m n) ^ ((5 : ℝ) / 3)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hLM (by positivity)) hmp_pow
                (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = 18 * (54 : ℝ) ^ ((5 : ℝ) / 3) * (2016 * ((155 : ℝ) ^ 3 + 1)) *
                ((m n) ^ ((5 : ℝ) / 3) * Real.log (n : ℝ)) := by ring
    · filter_upwards [hm8_ev] with n _
      let P_j := (binomialRandomMeasure 3 (Fin n) (q n)).prod
        (fullUnifMeasure (L n) (R n) (B n) (M_fin n))
      have := hfull_prob n
      rw [← probReal_univ (μ := P_j)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top P_j _)
  · refine ⟨18 * 9 * (54 : ℝ) ^ ((5 : ℝ) / 3) * (336 * ((155 : ℝ) ^ 3 + 1)), by positivity, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoint_succ
      (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hm8_ev, eventually_ge_atTop 6] with n hm8 hn6
      obtain ⟨hmp_ge, hmp_le⟩ := expectedEdges_padLevel_bounds hn6 (q n)
      have hmp8 : 8 ≤ m_pad n := hm8.trans hmp_ge
      let P_j := (binomialRandomMeasure 3 (Fin n) (q n)).prod
        (fullUnifMeasure (L n) (R n) (B n) (M_fin n))
      have := hfull_prob n
      refine measureReal_mono (μ := P_j) (fun p hp ↦ ?_) (measure_ne_top P_j _)
      rw [Set.mem_ofPred_eq, successSet, Finset.mem_filter] at hp
      obtain ⟨_, heq, hops⟩ := hp
      refine ⟨?_, ?_⟩
      · dsimp only [decodeHypergraphPadded]
        rw [heq, comapEmbedding_mapEmbedding]
      · have hdec := decodingOps_regime_le_two_thirds (by decide : 1 ≤ 155) hmp8 hθ_le hops
        have hLM := hLM_bound n hn6
        have hm_nn : 0 ≤ m n := by linarith
        have hmp_pow : (m_pad n) ^ ((5 : ℝ) / 3) ≤
            (54 : ℝ) ^ ((5 : ℝ) / 3) * (m n) ^ ((5 : ℝ) / 3) := by
          calc (m_pad n) ^ ((5 : ℝ) / 3)
              ≤ (54 * m n) ^ ((5 : ℝ) / 3) :=
                Real.rpow_le_rpow (by linarith) hmp_le (by norm_num)
            _ = (54 : ℝ) ^ ((5 : ℝ) / 3) * (m n) ^ ((5 : ℝ) / 3) :=
                Real.mul_rpow (by norm_num) hm_nn
        have hmp_cube : m_pad n ≤ (m n) ^ 3 := by
          have h54 : (54 : ℝ) ≤ (m n) ^ 2 := by nlinarith
          calc m_pad n ≤ 54 * m n := hmp_le
            _ ≤ (m n) ^ 2 * m n := mul_le_mul_of_nonneg_right h54 hm_nn
            _ = (m n) ^ 3 := by ring
        have hlog_sq : (Real.log (m_pad n)) ^ 2 ≤ 9 * (Real.log (m n)) ^ 2 := by
          have hlog_nn : 0 ≤ Real.log (m_pad n) := Real.log_nonneg (by linarith)
          have hlog_le : Real.log (m_pad n) ≤ 3 * Real.log (m n) := by
            calc Real.log (m_pad n)
                ≤ Real.log ((m n) ^ 3) := Real.log_le_log (by linarith) hmp_cube
              _ = 3 * Real.log (m n) := by rw [Real.log_pow]; ring
          calc (Real.log (m_pad n)) ^ 2
              ≤ (3 * Real.log (m n)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
            _ = 9 * (Real.log (m n)) ^ 2 := by ring
        have hprod_le : (m_pad n) ^ ((5 : ℝ) / 3) * (Real.log (m_pad n)) ^ 2 ≤
            9 * (54 : ℝ) ^ ((5 : ℝ) / 3) * ((m n) ^ ((5 : ℝ) / 3) * (Real.log (m n)) ^ 2) := by
          calc (m_pad n) ^ ((5 : ℝ) / 3) * (Real.log (m_pad n)) ^ 2
              ≤ ((54 : ℝ) ^ ((5 : ℝ) / 3) * (m n) ^ ((5 : ℝ) / 3)) *
                  (9 * (Real.log (m n)) ^ 2) :=
                mul_le_mul hmp_pow hlog_sq (sq_nonneg _) (by positivity)
            _ = 9 * (54 : ℝ) ^ ((5 : ℝ) / 3) *
                  ((m n) ^ ((5 : ℝ) / 3) * (Real.log (m n)) ^ 2) := by ring
        calc (decodingOpsPadded n (ℓ_min n) (R n) (B n) (M_fin n) p.1 p.2 : ℝ)
            ≤ 336 * ((155 : ℝ) ^ 3 + 1) * ((L n + M_fin n : ℕ) : ℝ) *
                ((m_pad n) ^ ((5 : ℝ) / 3) * (Real.log (m_pad n)) ^ 2) := hdec
          _ ≤ 336 * ((155 : ℝ) ^ 3 + 1) * (18 * Real.log (n : ℝ)) *
                (9 * (54 : ℝ) ^ ((5 : ℝ) / 3) *
                  ((m n) ^ ((5 : ℝ) / 3) * (Real.log (m n)) ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hLM (by positivity)) hprod_le
                (by positivity) (by positivity)
          _ = 18 * 9 * (54 : ℝ) ^ ((5 : ℝ) / 3) * (336 * ((155 : ℝ) ^ 3 + 1)) *
                ((m n) ^ ((5 : ℝ) / 3) * (Real.log (m n)) ^ 2 * Real.log (n : ℝ)) := by ring
    · filter_upwards [hm8_ev] with n _
      let P_j := (binomialRandomMeasure 3 (Fin n) (q n)).prod
        (fullUnifMeasure (L n) (R n) (B n) (M_fin n))
      have := hfull_prob n
      rw [← probReal_univ (μ := P_j)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top P_j _)

end MainTheorem

/-! ### 3. General `k`-uniform discussion bound (`Section 4.1`) -/

section GeneralKUniformScaling

private lemma descFactorial_eq_prod_range (n : ℕ) :
    ∀ k : ℕ, n.descFactorial k = ∏ i ∈ Finset.range k, (n - i)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, descFactorial_eq_prod_range n k, mul_comm]

private lemma factorial_eq_prod_range :
    ∀ k : ℕ, Nat.factorial k = ∏ i ∈ Finset.range k, (k - i)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.prod_range_succ', Nat.factorial_succ, mul_comm]
      simp [factorial_eq_prod_range k]

/-- **Section 4.1 binomial lower bound**: for every `k : ℕ`,
`k ^ k ≤ Nat.choose (k ^ 2) k`. -/
theorem k_pow_k_le_choose_sq (k : ℕ) : k ^ k ≤ Nat.choose (k ^ 2) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hterm : ∀ i ∈ Finset.range k, k * (k - i) ≤ k ^ 2 - i := by
      intro i _
      rw [Nat.mul_sub_left_distrib, sq]
      exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left i hk) (k * k)
    have hprod_le : (∏ i ∈ Finset.range k, k * (k - i)) ≤ ∏ i ∈ Finset.range k, (k ^ 2 - i) :=
      Finset.prod_le_prod hterm
    have hlhs : (∏ i ∈ Finset.range k, k * (k - i)) = k ^ k * Nat.factorial k := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← factorial_eq_prod_range k]
    have hrhs : (∏ i ∈ Finset.range k, (k ^ 2 - i)) = Nat.factorial k * Nat.choose (k ^ 2) k := by
      rw [← descFactorial_eq_prod_range (k ^ 2) k, Nat.descFactorial_eq_factorial_mul_choose]
    rw [hlhs, hrhs] at hprod_le
    exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hprod_le) (Nat.factorial_pos k)

end GeneralKUniformScaling

end Papers.arxiv_2605_09970
