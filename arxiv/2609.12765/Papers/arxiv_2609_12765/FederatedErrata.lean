/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12765.Errata
public import Papers.arxiv_2609_12765.Federated

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Pairwise-Independence Counterexample for `Batched FL` (Assumption 7)

Concrete counterexample establishing why the printed pairwise-independence phrasing of Assumption 7
in Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *High-Probability Convergence of SGD via
Batched Updates* (`arXiv:2609.12765v1`, `main_v4.tex:606–608`) requires mutual independence across
agent processes (`iIndepFun (fun i ω t ↦ ξ i t ω) P`) as invoked in the proof of Theorem 3
(`main_v4.tex:678–680`) and formalized in `Federated.lean`.

Using pairwise-independent odd-subset Walsh-Rademacher streams across `M = 2 ^ (r + 1)` agents
satisfies every standing and local hypothesis of Theorem 3 under literal pairwise independence yet
violates the Theorem 3 bound for every constant `c : ℝ` once `r` is sufficiently large
(`Optimization.not_batchedFl_stronglyConvex_pairwise_indep`).

## Main declarations

* `Optimization.oddSubsetFin`, `Optimization.oddSubsetFin_odd`,
  `Optimization.oddSubsetFin_injective`: explicit indexing of `2 ^ (r + 1)` distinct odd subsets
  of `Fin (r + 2)`.
* `Optimization.walshProd`, `Optimization.walshProd_def`: Walsh character product on `Fin n → ℝ`.
* `Optimization.rademacherFinMeasure`, `Optimization.rademacherMatMeasure`,
  `Optimization.pairwiseFlCoord`, `Optimization.addNoiseGradOracle`: pairwise-independent across
  agents, per-agent i.i.d. Rademacher gradient oracle model.
* `Optimization.batchedFl_stronglyConvex_pairwise_indep_counterexample`,
  `Optimization.not_batchedFl_stronglyConvex_pairwise_indep`: explicit counterexample and refutation
  of Theorem 3 under weakened pairwise independence across agents.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Assumption 7 (`main_v4.tex:606–608, 678–680`) and Theorem 3 / Eq. (36)
  (`main_v4.tex:655–660`):
  `Optimization.batchedFl_stronglyConvex_pairwise_indep_counterexample`,
  `Optimization.not_batchedFl_stronglyConvex_pairwise_indep`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2609_12765.Optimization

section Assumption7Counterexample

private def boolFinEquiv (r : ℕ) : (Fin (r + 1) → Bool) ≃ Fin (2 ^ (r + 1)) :=
  Fintype.equivFinOfCardEq (by simp)

private def oddSubsetOfBool {r : ℕ} (b : Fin (r + 1) → Bool) : Finset (Fin (r + 2)) :=
  let S₀ : Finset (Fin (r + 2)) :=
    (Finset.univ.filter fun j : Fin (r + 1) ↦ b j = true).image Fin.succ
  if Odd S₀.card then S₀ else insert 0 S₀

private lemma oddSubsetOfBool_odd {r : ℕ} (b : Fin (r + 1) → Bool) :
    Odd (oddSubsetOfBool b).card := by
  dsimp only [oddSubsetOfBool]
  split_ifs with h
  · exact h
  · have h0 : (0 : Fin (r + 2)) ∉
        (Finset.univ.filter fun j : Fin (r + 1) ↦ b j = true).image Fin.succ := by
      simp [Fin.succ_ne_zero]
    rw [Finset.card_insert_of_notMem h0]
    exact (Nat.not_odd_iff_even.mp h).add_one

private lemma oddSubsetOfBool_injective (r : ℕ) :
    Function.Injective (oddSubsetOfBool (r := r)) := by
  intro b₁ b₂ hEq
  ext j
  have hmem (b : Fin (r + 1) → Bool) :
      Fin.succ j ∈ oddSubsetOfBool b ↔ b j = true := by
    dsimp only [oddSubsetOfBool]
    split_ifs <;> simp [Fin.succ_ne_zero]
  have hiff : b₁ j = true ↔ b₂ j = true := by
    rw [← hmem b₁, hEq, hmem b₂]
  cases hb₁ : b₁ j <;> cases hb₂ : b₂ j <;> simp_all

/-- Explicit indexing of `2 ^ (r + 1)` distinct odd-cardinality subsets of `Fin (r + 2)`. -/
def oddSubsetFin (r : ℕ) (i : Fin (2 ^ (r + 1))) : Finset (Fin (r + 2)) :=
  oddSubsetOfBool ((boolFinEquiv r).symm i)

/-- Every `Optimization.oddSubsetFin r i` has odd cardinality. -/
theorem oddSubsetFin_odd (r : ℕ) (i : Fin (2 ^ (r + 1))) :
    Odd (oddSubsetFin r i).card :=
  oddSubsetOfBool_odd _

/-- Distinct agent indices map to distinct odd subsets under `Optimization.oddSubsetFin r`. -/
theorem oddSubsetFin_injective (r : ℕ) : Function.Injective (oddSubsetFin r) :=
  (oddSubsetOfBool_injective r).comp (boolFinEquiv r).symm.injective

/-- Product (Walsh) character `u ↦ ∏ j ∈ S, u j` on `Fin n → ℝ`. -/
@[expose] def walshProd {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℝ) : ℝ := ∏ j ∈ S, u j

/-- Defining formula for `Optimization.walshProd`. -/
theorem walshProd_def {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℝ) :
    walshProd S u = ∏ j ∈ S, u j := rfl

private lemma measurable_walshProd {n : ℕ} (S : Finset (Fin n)) :
    Measurable (walshProd S) := by
  rw [show walshProd S = fun u ↦ ∏ j ∈ S, u j from rfl]
  exact Finset.measurable_prod S fun j _ ↦ measurable_pi_apply j

private lemma walshProd_neg {n : ℕ} {S : Finset (Fin n)} (hS : Odd S.card) (u : Fin n → ℝ) :
    walshProd S (-u) = -walshProd S u := by
  rw [walshProd_def, walshProd_def]
  simp only [Pi.neg_apply, Finset.prod_neg, hS.neg_one_pow, neg_one_mul]

private lemma walshProd_ones {n : ℕ} (S : Finset (Fin n)) :
    walshProd S (fun _ ↦ (1 : ℝ)) = 1 := by
  simp [walshProd_def]

/-- Product of `n` independent Rademacher laws on `Fin n → ℝ`. -/
@[expose] def rademacherFinMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)

/-- Defining formula for `Optimization.rademacherFinMeasure`. -/
theorem rademacherFinMeasure_def (n : ℕ) :
    rademacherFinMeasure n =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := rfl

/-- `Optimization.rademacherFinMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureRademacherFinMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherFinMeasure n) := by
  rw [rademacherFinMeasure_def]
  infer_instance

private lemma rademacherFinMeasure_map_neg (n : ℕ) :
    (rademacherFinMeasure n).map (fun u : Fin n → ℝ ↦ -u) = rademacherFinMeasure n := by
  rw [rademacherFinMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_neg (.univ_pi hs)]
  have hpre : (fun u : Fin n → ℝ ↦ -u) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j ↦ (fun x : ℝ ↦ -x) ⁻¹' s j) := by
    ext u
    simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Measure.map_apply measurable_neg (hs j), TauCeti.Probability.rademacherMeasure_map_neg]

private lemma ae_pm_one_rademacherMeasure :
    ∀ᵐ x : ℝ ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬(a = 1 ∨ a = -1)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ := by
    ext a
    simp [or_comm]
  rw [hset]
  have hm : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ) :=
    (MeasurableSet.singleton _).union (MeasurableSet.singleton _)
  rw [prob_compl_eq_one_sub hm]
  have hdisj : Disjoint ({(-1 : ℝ)} : Set ℝ) {1} := by
    simp only [Set.disjoint_singleton]
    norm_num
  have hu : ({(-1 : ℝ), 1} : Set ℝ) = {-1} ∪ {1} := rfl
  rw [hu, measure_union hdisj (MeasurableSet.singleton _),
    TauCeti.Probability.rademacherMeasure_singleton,
    TauCeti.Probability.rademacherMeasure_singleton]
  simp only [true_or, or_true, ↓reduceIte]
  rw [ENNReal.add_halves 1, tsub_self]

private lemma ae_pm_one_rademacherFinMeasure (n : ℕ) :
    ∀ᵐ v : Fin n → ℝ ∂rademacherFinMeasure n, ∀ k : Fin n, v k = 1 ∨ v k = -1 := by
  rw [ae_all_iff]
  intro k
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) k
  rw [rademacherFinMeasure_def]
  exact hmp.quasiMeasurePreserving.ae ae_pm_one_rademacherMeasure

private lemma walshProd_split_indep {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1))) (j₀ : Fin (n + 1))
    (hj₁ : j₀ ∈ S₁) (hj₂ : j₀ ∉ S₂) :
    (rademacherFinMeasure (n + 1)).map (walshProd S₁) = TauCeti.Probability.rademacherMeasure ∧
      IndepFun (walshProd S₁) (walshProd S₂) (rademacherFinMeasure (n + 1)) := by
  let S₁' : Finset (Fin n) := Finset.univ.filter fun k ↦ j₀.succAbove k ∈ S₁
  let S₂' : Finset (Fin n) := Finset.univ.filter fun k ↦ j₀.succAbove k ∈ S₂
  have hS₁_eq : S₁ = insert j₀ (S₁'.image j₀.succAbove) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S₁']
    constructor
    · intro hj
      by_cases hjj : j = j₀
      · exact Or.inl hjj
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjj
        exact Or.inr ⟨k, hj, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact hj₁
      · exact hk
  have hj₀_not : j₀ ∉ S₁'.image j₀.succAbove := by
    simp [Fin.succAbove_ne]
  have hS₂_eq : S₂ = S₂'.image j₀.succAbove := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S₂']
    constructor
    · intro hj
      have hne : j ≠ j₀ := fun h ↦ hj₂ (h ▸ hj)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨k, hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  have hw₁ : ∀ u : Fin (n + 1) → ℝ,
      walshProd S₁ u = u j₀ * walshProd S₁' (fun k ↦ u (j₀.succAbove k)) := by
    intro u
    rw [walshProd_def, walshProd_def]
    conv_lhs => rw [hS₁_eq, Finset.prod_insert hj₀_not,
      Finset.prod_image (fun a _ b _ hab ↦ Fin.succAbove_right_injective hab)]
  have hw₂ : ∀ u : Fin (n + 1) → ℝ,
      walshProd S₂ u = walshProd S₂' (fun k ↦ u (j₀.succAbove k)) := by
    intro u
    rw [walshProd_def, walshProd_def]
    conv_lhs => rw [hS₂_eq, Finset.prod_image (fun a _ b _ hab ↦ Fin.succAbove_right_injective hab)]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j₀
  have hmp : MeasurePreserving e (rademacherFinMeasure (n + 1))
      (TauCeti.Probability.rademacherMeasure.prod (rademacherFinMeasure n)) := by
    rw [rademacherFinMeasure_def, rademacherFinMeasure_def]
    exact MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) j₀
  let Pprod : Measure (ℝ × (Fin n → ℝ)) :=
    TauCeti.Probability.rademacherMeasure.prod (rademacherFinMeasure n)
  let X : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ p.1 * walshProd S₁' p.2
  let Y : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ walshProd S₂' p.2
  have hrem : ∀ u : Fin (n + 1) → ℝ, (fun k ↦ u (j₀.succAbove k)) = j₀.removeNth u :=
    fun u ↦ funext fun k ↦ (Fin.removeNth_apply j₀ u k).symm
  have hX_eq : walshProd S₁ = X ∘ e := by
    ext u
    simp [X, e, hw₁, hrem]
  have hY_eq : walshProd S₂ = Y ∘ e := by
    ext u
    simp [Y, e, hw₂, hrem]
  have hX_meas : Measurable X := measurable_fst.mul ((measurable_walshProd S₁').comp measurable_snd)
  have hY_meas : Measurable Y := (measurable_walshProd S₂').comp measurable_snd
  have hae_pm : ∀ᵐ v : Fin n → ℝ ∂rademacherFinMeasure n,
      walshProd S₁' v = 1 ∨ walshProd S₁' v = -1 := by
    filter_upwards [ae_pm_one_rademacherFinMeasure n] with v hv
    rw [walshProd_def]
    induction S₁' using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.prod_insert hks]
      rcases hv k with hk | hk <;> rcases ih with hs | hs
      · left; rw [hk, hs, one_mul]
      · right; rw [hk, hs, one_mul]
      · right; rw [hk, hs]; norm_num
      · left; rw [hk, hs]; norm_num
  have hjoint : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      Pprod (X ⁻¹' A ∩ Y ⁻¹' B) =
        TauCeti.Probability.rademacherMeasure A *
          (rademacherFinMeasure n) (walshProd S₂' ⁻¹' B) := by
    intro A B hA hB
    have hpre_meas : MeasurableSet (X ⁻¹' A ∩ Y ⁻¹' B) :=
      (hX_meas hA).inter (hY_meas hB)
    have hprod_swap := MeasureTheory.Measure.prod_apply_symm
      (μ := TauCeti.Probability.rademacherMeasure) (ν := rademacherFinMeasure n) hpre_meas
    rw [show Pprod (X ⁻¹' A ∩ Y ⁻¹' B) =
        ∫⁻ v : Fin n → ℝ,
          TauCeti.Probability.rademacherMeasure {x : ℝ | (x, v) ∈ X ⁻¹' A ∩ Y ⁻¹' B}
            ∂rademacherFinMeasure n from hprod_swap]
    have hae_slice : ∀ᵐ v : Fin n → ℝ ∂rademacherFinMeasure n,
        TauCeti.Probability.rademacherMeasure {x : ℝ | (x, v) ∈ X ⁻¹' A ∩ Y ⁻¹' B} =
          (walshProd S₂' ⁻¹' B).indicator
            (fun _ ↦ TauCeti.Probability.rademacherMeasure A) v := by
      filter_upwards [hae_pm] with v hv
      by_cases hvB : walshProd S₂' v ∈ B
      · rw [Set.indicator_of_mem (show v ∈ walshProd S₂' ⁻¹' B from hvB)]
        rcases hv with h1 | hneg1
        · have hs : {x : ℝ | (x, v) ∈ X ⁻¹' A ∩ Y ⁻¹' B} = A := by
            ext x
            simp [X, Y, h1, hvB]
          rw [hs]
        · have hs : {x : ℝ | (x, v) ∈ X ⁻¹' A ∩ Y ⁻¹' B} = (fun x : ℝ ↦ -x) ⁻¹' A := by
            ext x
            simp [X, Y, hneg1, hvB]
          rw [hs, ← Measure.map_apply measurable_neg hA,
            TauCeti.Probability.rademacherMeasure_map_neg]
      · rw [Set.indicator_of_notMem (show v ∉ walshProd S₂' ⁻¹' B from hvB)]
        have hs : {x : ℝ | (x, v) ∈ X ⁻¹' A ∩ Y ⁻¹' B} = ∅ := by
          ext x
          simp [Y, hvB]
        rw [hs, measure_empty]
    rw [lintegral_congr_ae hae_slice, lintegral_indicator ((measurable_walshProd S₂') hB),
      lintegral_const, Measure.restrict_apply_univ]
  have hmap_X : Pprod.map X = TauCeti.Probability.rademacherMeasure := by
    ext A hA
    rw [Measure.map_apply hX_meas hA]
    have heq : X ⁻¹' A = X ⁻¹' A ∩ Y ⁻¹' Set.univ := by simp
    rw [heq, hjoint hA MeasurableSet.univ, show walshProd S₂' ⁻¹' Set.univ = Set.univ from rfl,
      measure_univ, mul_one]
  have hmap_Y : ∀ {B : Set ℝ}, MeasurableSet B →
      Pprod (Y ⁻¹' B) = (rademacherFinMeasure n) (walshProd S₂' ⁻¹' B) := by
    intro B hB
    have heq : Y ⁻¹' B = X ⁻¹' Set.univ ∩ Y ⁻¹' B := by simp
    rw [heq, hjoint MeasurableSet.univ hB, measure_univ, one_mul]
  have hindep_XY : IndepFun X Y Pprod := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    rw [hjoint hA hB, hmap_Y hB, ← Measure.map_apply hX_meas hA, hmap_X]
  refine ⟨?_, ?_⟩
  · rw [hX_eq, ← Measure.map_map hX_meas e.measurable, hmp.map_eq, hmap_X]
  · rw [hX_eq, hY_eq]
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hp1 : (X ∘ e) ⁻¹' A = e ⁻¹' (X ⁻¹' A) := rfl
    have hp2 : (Y ∘ e) ⁻¹' B = e ⁻¹' (Y ⁻¹' B) := rfl
    rw [hp1, hp2, ← Set.preimage_inter,
      ← Measure.map_apply e.measurable ((hX_meas hA).inter (hY_meas hB)),
      ← Measure.map_apply e.measurable (hX_meas hA),
      ← Measure.map_apply e.measurable (hY_meas hB), hmp.map_eq]
    exact hindep_XY.measure_inter_preimage_eq_mul A B hA hB

private lemma map_walshProd_odd {n : ℕ} {S : Finset (Fin (n + 1))} (hS : Odd S.card) :
    (rademacherFinMeasure (n + 1)).map (walshProd S) = TauCeti.Probability.rademacherMeasure := by
  have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (by
    intro hc
    rw [hc] at hS
    exact Nat.not_odd_zero hS))
  obtain ⟨j₀, hj₀⟩ := hne
  exact (walshProd_split_indep S ∅ j₀ hj₀ (Finset.notMem_empty j₀)).1

private lemma indepFun_walshProd_ne {n : ℕ} {S₁ S₂ : Finset (Fin (n + 1))} (hne : S₁ ≠ S₂) :
    IndepFun (walshProd S₁) (walshProd S₂) (rademacherFinMeasure (n + 1)) := by
  by_cases h1 : (S₁ \ S₂).Nonempty
  · obtain ⟨j₀, hj₀⟩ := h1
    rw [Finset.mem_sdiff] at hj₀
    exact (walshProd_split_indep S₁ S₂ j₀ hj₀.1 hj₀.2).2
  · have h2 : (S₂ \ S₁).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h1
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h2
      exact hne (Finset.Subset.antisymm h1 h2)
    obtain ⟨j₀, hj₀⟩ := h2
    rw [Finset.mem_sdiff] at hj₀
    exact (walshProd_split_indep S₂ S₁ j₀ hj₀.1 hj₀.2).2.symm

/-- Countable product of `Optimization.rademacherFinMeasure (r + 2)` on
`ℕ → Fin (r + 2) → ℝ`. -/
@[expose] def rademacherMatMeasure (r : ℕ) : Measure (ℕ → Fin (r + 2) → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherFinMeasure (r + 2))

/-- Defining formula for `Optimization.rademacherMatMeasure`. -/
theorem rademacherMatMeasure_def (r : ℕ) :
    rademacherMatMeasure r =
      Measure.infinitePi (fun _ : ℕ ↦ rademacherFinMeasure (r + 2)) := rfl

/-- `Optimization.rademacherMatMeasure r` is a probability measure. -/
instance instIsProbabilityMeasureRademacherMatMeasure (r : ℕ) :
    IsProbabilityMeasure (rademacherMatMeasure r) := by
  rw [rademacherMatMeasure_def]
  infer_instance

/-- Pairwise-independent across-agent Rademacher stream coordinate
`ω ↦ walshProd (oddSubsetFin r i) (ω t)`. -/
@[expose] def pairwiseFlCoord (r : ℕ) (i : Fin (2 ^ (r + 1))) (t : ℕ)
    (ω : ℕ → Fin (r + 2) → ℝ) : ℝ :=
  walshProd (oddSubsetFin r i) (ω t)

/-- Defining formula for `Optimization.pairwiseFlCoord`. -/
theorem pairwiseFlCoord_def (r : ℕ) (i : Fin (2 ^ (r + 1))) (t : ℕ) :
    pairwiseFlCoord r i t = fun ω ↦ walshProd (oddSubsetFin r i) (ω t) := rfl

/-- Additive scalar-noise gradient oracle on `EuclideanSpace ℝ (Fin 1)`:
`g x u = x + WithLp.toLp 2 (fun _ ↦ u)`. -/
@[expose] def addNoiseGradOracle (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  x + WithLp.toLp 2 (fun _ : Fin 1 ↦ u)

/-- Defining formula for `Optimization.addNoiseGradOracle`. -/
theorem addNoiseGradOracle_def (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    addNoiseGradOracle x u = x + WithLp.toLp 2 (fun _ : Fin 1 ↦ u) := rfl

private lemma measurable_pairwiseFlCoord (r : ℕ) (i : Fin (2 ^ (r + 1))) (t : ℕ) :
    Measurable (pairwiseFlCoord r i t) := by
  rw [pairwiseFlCoord_def]
  exact (measurable_walshProd _).comp (measurable_pi_apply t)

private lemma map_pairwiseFlCoord (r : ℕ) (i : Fin (2 ^ (r + 1))) (t : ℕ) :
    (rademacherMatMeasure r).map (pairwiseFlCoord r i t) =
      TauCeti.Probability.rademacherMeasure := by
  rw [rademacherMatMeasure_def, pairwiseFlCoord_def]
  change (Measure.infinitePi (fun _ : ℕ ↦ rademacherFinMeasure (r + 2))).map
      (walshProd (oddSubsetFin r i) ∘ fun ω ↦ ω t) =
    TauCeti.Probability.rademacherMeasure
  rw [← Measure.map_map (measurable_walshProd _) (measurable_pi_apply t),
    Measure.infinitePi_map_eval]
  exact map_walshProd_odd (oddSubsetFin_odd r i)

private lemma iIndepFun_pairwiseFlCoord (r : ℕ) (i : Fin (2 ^ (r + 1))) :
    iIndepFun (pairwiseFlCoord r i) (rademacherMatMeasure r) := by
  rw [rademacherMatMeasure_def]
  have hfun : pairwiseFlCoord r i =
      fun t ω ↦ walshProd (oddSubsetFin r i) (ω t) := rfl
  rw [hfun]
  exact iIndepFun_infinitePi fun _ ↦ measurable_walshProd _

private lemma identDistrib_pairwiseFlCoord (r : ℕ) (i : Fin (2 ^ (r + 1))) (t : ℕ) :
    IdentDistrib (pairwiseFlCoord r i t) (pairwiseFlCoord r i 0)
      (rademacherMatMeasure r) (rademacherMatMeasure r) :=
  ⟨(measurable_pairwiseFlCoord r i t).aemeasurable,
    (measurable_pairwiseFlCoord r i 0).aemeasurable,
    by rw [map_pairwiseFlCoord r i t, map_pairwiseFlCoord r i 0]⟩

private lemma pairwise_indepFun_pairwiseFlCoord (r : ℕ) :
    Pairwise (fun i j : Fin (2 ^ (r + 1)) ↦
      IndepFun (fun ω t ↦ pairwiseFlCoord r i t ω) (fun ω t ↦ pairwiseFlCoord r j t ω)
        (rademacherMatMeasure r)) := by
  classical
  intro i j hij
  let Z : Bool × ℕ → (ℕ → Fin (r + 2) → ℝ) → ℝ := fun p ω ↦
    if p.1 then pairwiseFlCoord r j p.2 ω else pairwiseFlCoord r i p.2 ω
  have hZ_meas : ∀ p, Measurable (Z p) := by
    rintro ⟨b, t⟩
    cases b
    · exact measurable_pairwiseFlCoord r i t
    · exact measurable_pairwiseFlCoord r j t
  have hindep_row : IndepFun (walshProd (oddSubsetFin r i)) (walshProd (oddSubsetFin r j))
      (rademacherFinMeasure (r + 2)) :=
    indepFun_walshProd_ne ((oddSubsetFin_injective r).ne hij)
  have hZ_indep : iIndepFun Z (rademacherMatMeasure r) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let T : Finset ℕ := S.image Prod.snd
    let E : ℕ → Set (Fin (r + 2) → ℝ) := fun t ↦
      (if (false, t) ∈ S then walshProd (oddSubsetFin r i) ⁻¹' sets (false, t) else Set.univ) ∩
      (if (true, t) ∈ S then walshProd (oddSubsetFin r j) ⁻¹' sets (true, t) else Set.univ)
    have hE_meas : ∀ t ∈ T, MeasurableSet (E t) := by
      intro t _
      refine MeasurableSet.inter ?_ ?_
      · split_ifs with h
        · exact measurable_walshProd _ (hsets (false, t) h)
        · exact MeasurableSet.univ
      · split_ifs with h
        · exact measurable_walshProd _ (hsets (true, t) h)
        · exact MeasurableSet.univ
    have h_inter : (⋂ p ∈ S, Z p ⁻¹' sets p) = ⋂ t ∈ T, (fun ω ↦ ω t) ⁻¹' E t := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, E, T, Finset.mem_image]
      constructor
      · intro hω t _
        constructor
        · split_ifs with hf
          · simpa [Z, pairwiseFlCoord_def] using hω (false, t) hf
          · trivial
        · split_ifs with ht
          · simpa [Z, pairwiseFlCoord_def] using hω (true, t) ht
          · trivial
      · rintro hω ⟨b, t⟩ hmem
        have hEt := hω t ⟨(b, t), hmem, rfl⟩
        cases b
        · simpa [Z, pairwiseFlCoord_def, hmem] using hEt.1
        · simpa [Z, pairwiseFlCoord_def, hmem] using hEt.2
    have hpi_indep : iIndepFun (fun t (ω : ℕ → Fin (r + 2) → ℝ) ↦ ω t)
        (rademacherMatMeasure r) := by
      rw [rademacherMatMeasure_def]
      exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
    rw [h_inter, hpi_indep.measure_inter_preimage_eq_mul T hE_meas]
    have h_factor : ∀ t ∈ T,
        rademacherMatMeasure r ((fun ω ↦ ω t) ⁻¹' E t) =
          (if (false, t) ∈ S then rademacherMatMeasure r (Z (false, t) ⁻¹' sets (false, t))
            else 1) *
          (if (true, t) ∈ S then rademacherMatMeasure r (Z (true, t) ⁻¹' sets (true, t))
            else 1) := by
      intro t htT
      have heval : rademacherMatMeasure r ((fun ω ↦ ω t) ⁻¹' E t) =
          rademacherFinMeasure (r + 2) (E t) := by
        rw [← Measure.map_apply (measurable_pi_apply t) (hE_meas t htT),
          rademacherMatMeasure_def, Measure.infinitePi_map_eval]
      have heval_i (A : Set (Fin (r + 2) → ℝ)) (hA : MeasurableSet A) :
          rademacherMatMeasure r ((fun ω ↦ ω t) ⁻¹' A) =
            rademacherFinMeasure (r + 2) A := by
        rw [← Measure.map_apply (measurable_pi_apply t) hA, rademacherMatMeasure_def,
          Measure.infinitePi_map_eval]
      rw [heval]
      dsimp only [E]
      by_cases hf : (false, t) ∈ S <;> by_cases ht : (true, t) ∈ S
      · simp only [hf, ht, ↓reduceIte]
        have hf_eq : Z (false, t) ⁻¹' sets (false, t) =
            (fun ω ↦ ω t) ⁻¹' (walshProd (oddSubsetFin r i) ⁻¹' sets (false, t)) := rfl
        have ht_eq : Z (true, t) ⁻¹' sets (true, t) =
            (fun ω ↦ ω t) ⁻¹' (walshProd (oddSubsetFin r j) ⁻¹' sets (true, t)) := rfl
        rw [hf_eq, ht_eq,
          heval_i _ (measurable_walshProd _ (hsets _ hf)),
          heval_i _ (measurable_walshProd _ (hsets _ ht))]
        exact hindep_row.measure_inter_preimage_eq_mul _ _ (hsets _ hf) (hsets _ ht)
      · simp only [hf, ht, ↓reduceIte, Set.inter_univ, mul_one]
        have hf_eq : Z (false, t) ⁻¹' sets (false, t) =
            (fun ω ↦ ω t) ⁻¹' (walshProd (oddSubsetFin r i) ⁻¹' sets (false, t)) := rfl
        rw [hf_eq, heval_i _ (measurable_walshProd _ (hsets _ hf))]
      · simp only [hf, ht, ↓reduceIte, Set.univ_inter, one_mul]
        have ht_eq : Z (true, t) ⁻¹' sets (true, t) =
            (fun ω ↦ ω t) ⁻¹' (walshProd (oddSubsetFin r j) ⁻¹' sets (true, t)) := rfl
        rw [ht_eq, heval_i _ (measurable_walshProd _ (hsets _ ht))]
      · simp only [hf, ht, ↓reduceIte, Set.univ_inter, measure_univ, mul_one]
    have h_t_prod : ∏ t ∈ T, rademacherMatMeasure r ((fun ω ↦ ω t) ⁻¹' E t) =
        (∏ t ∈ T, if (false, t) ∈ S then
          rademacherMatMeasure r (Z (false, t) ⁻¹' sets (false, t)) else 1) *
        (∏ t ∈ T, if (true, t) ∈ S then
          rademacherMatMeasure r (Z (true, t) ⁻¹' sets (true, t)) else 1) := by
      rw [Finset.prod_congr rfl h_factor, Finset.prod_mul_distrib]
    rw [h_t_prod]
    have hsplit_bool (b : Bool) :
        (∏ t ∈ T, if (b, t) ∈ S then rademacherMatMeasure r (Z (b, t) ⁻¹' sets (b, t)) else 1) =
          ∏ p ∈ S.filter (fun p : Bool × ℕ ↦ p.1 = b),
            rademacherMatMeasure r (Z p ⁻¹' sets p) := by
      rw [← Finset.prod_filter (p := fun t ↦ (b, t) ∈ S)]
      refine Finset.prod_bij (fun t _ ↦ (b, t)) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        exact Finset.mem_filter.mpr ⟨ht.2, rfl⟩
      · intro t₁ _ t₂ _ hEq
        exact (Prod.ext_iff.mp hEq).2
      · rintro ⟨b', t'⟩ hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpS, rfl⟩
        refine ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(b', t'), hpS, rfl⟩, hpS⟩, rfl⟩
      · intro t _
        rfl
    rw [hsplit_bool false, hsplit_bool true]
    have hdisj : Disjoint (S.filter fun p : Bool × ℕ ↦ p.1 = false)
        (S.filter fun p : Bool × ℕ ↦ p.1 = true) := by
      rw [Finset.disjoint_left]
      rintro ⟨b, t⟩ h1 h2
      rw [Finset.mem_filter] at h1 h2
      have : false = true := h1.2.symm.trans h2.2
      exact Bool.false_ne_true this
    rw [← Finset.prod_union hdisj]
    congr 1
    ext ⟨b, t⟩
    cases b <;> simp
  let Sset : Set (Bool × ℕ) := {p | p.1 = false}
  let Tset : Set (Bool × ℕ) := {p | p.1 = true}
  have hST : Disjoint Sset Tset := by
    rw [Set.disjoint_left]
    rintro ⟨b, t⟩ h1 h2
    have h1' : b = false := h1
    have h2' : b = true := h2
    exact Bool.false_ne_true (h1'.symm.trans h2')
  have hind_set := hZ_indep.indepFun_set Sset Tset hST hZ_meas
  let projF : (Sset → ℝ) → (ℕ → ℝ) := fun f t ↦ f ⟨(false, t), rfl⟩
  let projT : (Tset → ℝ) → (ℕ → ℝ) := fun f t ↦ f ⟨(true, t), rfl⟩
  have hprojF : Measurable projF := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hprojT : Measurable projT := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hc := hind_set.comp hprojF hprojT
  have hL : projF ∘ (fun ω (p : Sset) ↦ Z p.1 ω) = fun ω t ↦ pairwiseFlCoord r i t ω := by
    ext ω t
    simp [projF, Z]
  have hR : projT ∘ (fun ω (p : Tset) ↦ Z p.1 ω) = fun ω t ↦ pairwiseFlCoord r j t ω := by
    ext ω t
    simp [projT, Z]
  rwa [hL, hR] at hc

private lemma measurable_uncurry_addNoiseGradOracle :
    Measurable (Function.uncurry addNoiseGradOracle) := by
  have hvec : Continuous (fun u : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ u) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have heq : Function.uncurry addNoiseGradOracle =
      fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        q.1 + WithLp.toLp 2 (fun _ : Fin 1 ↦ q.2) := rfl
  rw [heq]
  exact measurable_fst.add (hvec.measurable.comp measurable_snd)

private lemma integral_addNoiseGradOracle (r : ℕ) (i : Fin (2 ^ (r + 1)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω, addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) ∂rademacherMatMeasure r = id x := by
  let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u)
  have hv_cont : Continuous v :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hmeas_c := measurable_pairwiseFlCoord r i 0
  have hmap := map_pairwiseFlCoord r i 0
  have hint : Integrable (fun ω ↦ v (pairwiseFlCoord r i 0 ω)) (rademacherMatMeasure r) := by
    change Integrable (v ∘ pairwiseFlCoord r i 0) (rademacherMatMeasure r)
    rw [← integrable_map_measure hv_cont.measurable.aestronglyMeasurable hmeas_c.aemeasurable,
      hmap]
    exact TauCeti.Probability.integrable_rademacherMeasure v
  have hv_zero : ∫ u, v u ∂TauCeti.Probability.rademacherMeasure = 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    ext k
    simp [v]
  have hadd : (fun ω ↦ addNoiseGradOracle x (pairwiseFlCoord r i 0 ω)) =
      fun ω ↦ id x + v (pairwiseFlCoord r i 0 ω) := rfl
  rw [hadd, integral_add (integrable_const _) hint, integral_const,
    show (rademacherMatMeasure r).real Set.univ = 1 by simp [measureReal_def],
    one_smul, ← integral_map hmeas_c.aemeasurable
      (by rw [hmap]; exact hv_cont.measurable.aestronglyMeasurable),
    hmap, hv_zero, add_zero]

private lemma hasNormSubgaussian_addNoiseGradOracle (r : ℕ) (i : Fin (2 ^ (r + 1)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasNormSubgaussian
      (fun ω ↦ addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) - id x) 1
      (rademacherMatMeasure r) := by
  let fExp : ℝ → ℝ := fun u ↦ Real.exp (u ^ 2)
  have hfExp_meas : Measurable fExp := (Real.continuous_exp.comp (continuous_id.pow 2)).measurable
  have hmeas_c := measurable_pairwiseFlCoord r i 0
  have hmap := map_pairwiseFlCoord r i 0
  have hnoise_eq : ∀ ω,
      ‖addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) - id x‖ ^ 2 / (1 : ℝ) ^ 2 =
        (pairwiseFlCoord r i 0 ω) ^ 2 := by
    intro ω
    rw [addNoiseGradOracle_def, id_eq, add_sub_cancel_left, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, one_pow, div_one]
  have hcomp : (fun ω ↦ Real.exp
      (‖addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) - id x‖ ^ 2 / 1 ^ 2)) =
      fun ω ↦ fExp (pairwiseFlCoord r i 0 ω) := by
    ext ω
    dsimp only [fExp]
    rw [hnoise_eq]
  have hint_rad : Integrable fExp TauCeti.Probability.rademacherMeasure :=
    TauCeti.Probability.integrable_rademacherMeasure fExp
  have hint_stream :
      Integrable (fun ω ↦ Real.exp
        (‖addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) - id x‖ ^ 2 / 1 ^ 2))
        (rademacherMatMeasure r) := by
    rw [hcomp]
    exact (hmap ▸ hint_rad).comp_measurable hmeas_c
  have hint_le :
      ∫ ω, Real.exp (‖addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) - id x‖ ^ 2 / 1 ^ 2)
          ∂rademacherMatMeasure r ≤ Real.exp 1 := by
    rw [hcomp, ← integral_map hmeas_c.aemeasurable
        (by rw [hmap]; exact hfExp_meas.aestronglyMeasurable),
      hmap, TauCeti.Probability.integral_rademacherMeasure]
    simp only [fExp, smul_eq_mul, neg_sq, one_pow]
    linarith
  exact ProbabilityTheory.hasNormSubgaussian_iff.mpr ⟨by norm_num, hint_stream, hint_le⟩

private def flPrefixIter (r : ℕ) (α : ℝ) :
    (k : ℕ) → (Fin k → Fin (r + 2) → ℝ) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | k + 1, v =>
      let prev := flPrefixIter r α k (fun t ↦ v t.castSucc)
      prev - α • (((2 ^ (r + 1) : ℕ) : ℝ)⁻¹ • ∑ i : Fin (2 ^ (r + 1)),
        addNoiseGradOracle prev (walshProd (oddSubsetFin r i) (v (Fin.last k))))

private lemma measurable_flPrefixIter (r : ℕ) (α : ℝ) (k : ℕ) :
    Measurable (flPrefixIter r α k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    dsimp only [flPrefixIter]
    have hprev : Measurable (fun v : Fin (k + 1) → Fin (r + 2) → ℝ ↦
        flPrefixIter r α k (fun t ↦ v t.castSucc)) :=
      ih.comp (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Fin.castSucc t))
    have hsum : Measurable (fun v : Fin (k + 1) → Fin (r + 2) → ℝ ↦
        ∑ i : Fin (2 ^ (r + 1)),
          addNoiseGradOracle (flPrefixIter r α k (fun t ↦ v t.castSucc))
            (walshProd (oddSubsetFin r i) (v (Fin.last k)))) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_uncurry_addNoiseGradOracle.comp
          (hprev.prodMk ((measurable_walshProd _).comp (measurable_pi_apply (Fin.last k))))
    exact hprev.sub ((hsum.const_smul (((2 ^ (r + 1) : ℕ) : ℝ)⁻¹)).const_smul α)

private lemma flPrefixIter_neg (r : ℕ) (α : ℝ) (k : ℕ) (v : Fin k → Fin (r + 2) → ℝ) :
    flPrefixIter r α k (-v) = -flPrefixIter r α k v := by
  induction k with
  | zero => simp [flPrefixIter]
  | succ k ih =>
    dsimp only [flPrefixIter]
    have hsub : (fun t : Fin k ↦ (-v) t.castSucc) = -(fun t : Fin k ↦ v t.castSucc) := rfl
    rw [hsub, ih]
    have hadd_neg (x : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
        addNoiseGradOracle (-x) (-u) = -addNoiseGradOracle x u := by
      ext j
      simp [addNoiseGradOracle_def]
      ring
    have hsum : (∑ i : Fin (2 ^ (r + 1)),
        addNoiseGradOracle (-flPrefixIter r α k (fun t ↦ v t.castSucc))
          (walshProd (oddSubsetFin r i) ((-v) (Fin.last k)))) =
        -∑ i : Fin (2 ^ (r + 1)),
          addNoiseGradOracle (flPrefixIter r α k (fun t ↦ v t.castSucc))
            (walshProd (oddSubsetFin r i) (v (Fin.last k))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change addNoiseGradOracle (-flPrefixIter r α k (fun t ↦ v t.castSucc))
          (walshProd (oddSubsetFin r i) (-(v (Fin.last k)))) = _
      rw [walshProd_neg (oddSubsetFin_odd r i), hadd_neg]
    rw [hsum, smul_neg, smul_neg, sub_neg_eq_add, neg_sub, add_comm, ← sub_eq_add_neg]

private lemma batchedFlGlobalIter_eq_flPrefixIter (r : ℕ) (α : ℝ) (k : ℕ)
    (ω : ℕ → Fin (r + 2) → ℝ) :
    batchedFlGlobalIter (2 ^ (r + 1)) (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0
        k ω =
      flPrefixIter r α k (fun t ↦ ω t.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batchedFlGlobalIter_succ_eq (M := 2 ^ (r + 1)) Nat.one_le_two_pow, ih]
    dsimp only [flPrefixIter]
    congr 1
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [batchedFlLocalGrad_def]
    simp [pairwiseFlCoord_def, Fin.last]

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_half : Real.exp ((1 / 2 : ℝ)) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      simpa using hexp1
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp_half

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa using Real.log_lt_log (by norm_num) h2

private lemma prob_negPrefix_inter_lastOnes (r : ℕ) (α : ℝ) (K' : ℕ) :
    (1 / 2 : ℝ) ^ (r + 3) ≤
      (rademacherMatMeasure r).real
        ({ω | (flPrefixIter r α K' (fun t : Fin K' ↦ ω t.1)) 0 ≤ 0} ∩
          {ω | ω K' = fun _ ↦ (1 : ℝ)}) ∧
      MeasurableSet ({ω : ℕ → Fin (r + 2) → ℝ |
        (flPrefixIter r α K' (fun t : Fin K' ↦ ω t.1)) 0 ≤ 0} ∩
        {ω | ω K' = fun _ ↦ (1 : ℝ)}) := by
  let ωNeg : (ℕ → Fin (r + 2) → ℝ) → (ℕ → Fin (r + 2) → ℝ) := fun ω t ↦
    if t < K' then -ω t else ω t
  have hωNeg_meas : Measurable ωNeg := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    dsimp only [ωNeg]
    split_ifs
    · exact (measurable_pi_apply t).neg
    · exact measurable_pi_apply t
  have hmp_neg : MeasurePreserving ωNeg (rademacherMatMeasure r) (rademacherMatMeasure r) := by
    refine ⟨hωNeg_meas, ?_⟩
    rw [rademacherMatMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ rademacherFinMeasure (r + 2)) fun s t ht ↦ ?_
    rw [Measure.map_apply hωNeg_meas (.pi s.countable_toSet fun i _ ↦ ht i)]
    have hpre : ωNeg ⁻¹' Set.pi s t =
        Set.pi s (fun i ↦ if i < K' then (fun u : Fin (r + 2) → ℝ ↦ -u) ⁻¹' t i else t i) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, ωNeg]
      constructor
      · intro h i hi
        split_ifs with hlt <;> simpa [hlt] using h i hi
      · intro h i hi
        have hi' := h i hi
        split_ifs at hi' with hlt <;> simpa [hlt] using hi'
    rw [hpre, Measure.infinitePi_pi]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [← Measure.map_apply measurable_neg (ht i), rademacherFinMeasure_map_neg]
      · rfl
    · intro i _
      split_ifs
      · exact measurable_neg (ht i)
      · exact ht i
  let A_neg : Set (ℕ → Fin (r + 2) → ℝ) :=
    {ω | (flPrefixIter r α K' (fun t : Fin K' ↦ ω t.1)) 0 ≤ 0}
  let B_ones : Set (ℕ → Fin (r + 2) → ℝ) :=
    {ω | ω K' = fun _ ↦ (1 : ℝ)}
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hA_meas : MeasurableSet A_neg := by
    have hm : Measurable (fun ω : ℕ → Fin (r + 2) → ℝ ↦
        (flPrefixIter r α K' (fun t : Fin K' ↦ ω t.1)) 0) :=
      hcoord.comp ((measurable_flPrefixIter r α K').comp
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1))
    exact hm measurableSet_Iic
  have hB_meas : MeasurableSet B_ones :=
    (measurable_pi_apply K') (MeasurableSet.singleton _)
  have hA_union : A_neg ∪ ωNeg ⁻¹' A_neg = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, A_neg, Set.mem_ofPred_eq]
    have hsub : (fun t : Fin K' ↦ ωNeg ω t.1) = -(fun t : Fin K' ↦ ω t.1) := by
      ext t j
      simp [ωNeg, t.isLt]
    rw [hsub, flPrefixIter_neg]
    simp only [PiLp.neg_apply]
    rcases le_total ((flPrefixIter r α K' (fun t : Fin K' ↦ ω t.1)) 0) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hA_half : (1 / 2 : ℝ≥0∞) ≤ rademacherMatMeasure r A_neg := by
    have hle : (1 : ℝ≥0∞) ≤ rademacherMatMeasure r A_neg + rademacherMatMeasure r A_neg := by
      calc (1 : ℝ≥0∞) = rademacherMatMeasure r Set.univ := measure_univ.symm
        _ = rademacherMatMeasure r (A_neg ∪ ωNeg ⁻¹' A_neg) := by rw [hA_union]
        _ ≤ rademacherMatMeasure r A_neg + rademacherMatMeasure r (ωNeg ⁻¹' A_neg) :=
            measure_union_le _ _
        _ = rademacherMatMeasure r A_neg + rademacherMatMeasure r A_neg := by
            rw [hmp_neg.measure_preimage hA_meas.nullMeasurableSet]
    rw [← two_mul] at hle
    calc (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ (1 / 2 : ℝ≥0∞) * (2 * rademacherMatMeasure r A_neg) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = rademacherMatMeasure r A_neg := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hB_val : rademacherMatMeasure r B_ones = (1 / 2 : ℝ≥0∞) ^ (r + 2) := by
    have hpre : B_ones = (fun ω : ℕ → Fin (r + 2) → ℝ ↦ ω K') ⁻¹' {fun _ ↦ (1 : ℝ)} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply K') (MeasurableSet.singleton _),
      rademacherMatMeasure_def, Measure.infinitePi_map_eval, rademacherFinMeasure_def]
    have hsing : ({fun _ : Fin (r + 2) ↦ (1 : ℝ)} : Set (Fin (r + 2) → ℝ)) =
        Set.univ.pi (fun _ : Fin (r + 2) ↦ {(1 : ℝ)}) := by
      ext u
      simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    simp [TauCeti.Probability.rademacherMeasure_singleton]
  have hAB_indep : rademacherMatMeasure r (A_neg ∩ B_ones) =
      rademacherMatMeasure r A_neg * rademacherMatMeasure r B_ones := by
    let S₁ : Set ℕ := {t | t < K'}
    let S₂ : Set ℕ := {K'}
    have hS₁₂ : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      change t < K' at ht1
      change t = K' at ht2
      omega
    have hpi : iIndepFun (fun t (ω : ℕ → Fin (r + 2) → ℝ) ↦ ω t) (rademacherMatMeasure r) := by
      rw [rademacherMatMeasure_def]
      exact iIndepFun_infinitePi fun _ ↦ measurable_id
    have hind_set := hpi.indepFun_set S₁ S₂ hS₁₂ (fun t ↦ measurable_pi_apply t)
    let fA : (S₁ → Fin (r + 2) → ℝ) → ℝ := fun v ↦
      (flPrefixIter r α K' (fun t : Fin K' ↦ v ⟨t.1, t.isLt⟩)) 0
    let fB : (S₂ → Fin (r + 2) → ℝ) → (Fin (r + 2) → ℝ) := fun v ↦ v ⟨K', rfl⟩
    have hfA_m : Measurable fA :=
      hcoord.comp ((measurable_flPrefixIter r α K').comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
    have hfB_m : Measurable fB := measurable_pi_apply _
    have hc := hind_set.comp hfA_m hfB_m
    have hA_pre : A_neg = (fA ∘ fun ω (t : S₁) ↦ ω t.1) ⁻¹' Set.Iic (0 : ℝ) := rfl
    have hB_pre : B_ones = (fB ∘ fun ω (t : S₂) ↦ ω t.1) ⁻¹' {fun _ ↦ (1 : ℝ)} := rfl
    rw [hA_pre, hB_pre]
    exact hc.measure_inter_preimage_eq_mul _ _ measurableSet_Iic (MeasurableSet.singleton _)
  refine ⟨?_, hA_meas.inter hB_meas⟩
  have hle : (1 / 2 : ℝ≥0∞) ^ (r + 3) ≤ rademacherMatMeasure r (A_neg ∩ B_ones) := by
    rw [hAB_indep, hB_val]
    calc (1 / 2 : ℝ≥0∞) ^ (r + 3) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (r + 2) := by
          rw [pow_succ']
      _ ≤ rademacherMatMeasure r A_neg * (1 / 2 : ℝ≥0∞) ^ (r + 2) :=
          mul_le_mul_of_nonneg_right hA_half (by positivity)
  rw [measureReal_def]
  have hne : rademacherMatMeasure r (A_neg ∩ B_ones) ≠ ⊤ := measure_ne_top _ _
  have hto := ENNReal.toReal_mono hne hle
  simpa [ENNReal.toReal_pow] using hto

/-- Concrete pairwise-independence counterexample for Theorem 3 (`main_v4.tex:655–660`) under
literal Assumption 7 (`main_v4.tex:606–608`): for every `c : ℝ`, choosing `r : ℕ` sufficiently
large and setting `M = 2 ^ (r + 1)`, `K = 16 * (r + 2)`, `H = 1`, `T = K`,
`L = K / (4 * log (M * K))`, `μ = 1`, `σ = 1`, `δ = (1 / 2) ^ (r + 4)`, `α = 1 / (2 * L)`,
`x₀ = xStar = 0`, `f_i x = ‖x‖ ^ 2 / 2`, and `g_i x u = x + u` on the pairwise-independent
Walsh-Rademacher streams `pairwiseFlCoord r` satisfies all standing and local hypotheses while
failing the Theorem 3 bound. -/
theorem batchedFl_stronglyConvex_pairwise_indep_counterexample (c : ℝ) :
    ∃ (r : ℕ) (L α δ : ℝ),
      let M : ℕ := 2 ^ (r + 1)
      let K : ℕ := 16 * (r + 2)
      let T : ℕ := K * 1
      1 ≤ (1 : ℕ) ∧ 1 ≤ M ∧ 1 ≤ K ∧ 1 ≤ (1 : ℕ) ∧ T = K * 1 ∧
        (K : ℝ) = 4 * (L / 1) * Real.log ((M : ℝ) * (T : ℝ)) ∧
        0 < L ∧ (0 : ℝ) < 1 ∧
        (∀ (i : Fin M) (x : EuclideanSpace ℝ (Fin 1)),
          HasFDerivAt ((fun _ ↦ nonconvexQuadObj) i)
            (innerSL ℝ ((fun _ ↦ (id : EuclideanSpace ℝ (Fin 1) → _)) i x)) x) ∧
        TauCeti.HasLipschitzGrad L (flGlobalObj M (fun _ ↦ nonconvexQuadObj))
          (flGlobalGrad M (fun _ ↦ id)) ∧
        StrongConvexOn Set.univ 1 (flGlobalObj M (fun _ ↦ nonconvexQuadObj)) ∧
        IsMinOn (flGlobalObj M (fun _ ↦ nonconvexQuadObj)) Set.univ 0 ∧
        (∀ i : Fin M, Measurable (Function.uncurry ((fun _ ↦ addNoiseGradOracle) i))) ∧
        (∀ (i : Fin M) (t : ℕ), Measurable (pairwiseFlCoord r i t)) ∧
        Pairwise (fun i j : Fin M ↦
          IndepFun (fun ω t ↦ pairwiseFlCoord r i t ω) (fun ω t ↦ pairwiseFlCoord r j t ω)
            (rademacherMatMeasure r)) ∧
        (∀ i : Fin M, iIndepFun (pairwiseFlCoord r i) (rademacherMatMeasure r)) ∧
        (∀ (i : Fin M) (t : ℕ), IdentDistrib (pairwiseFlCoord r i t) (pairwiseFlCoord r i 0)
          (rademacherMatMeasure r) (rademacherMatMeasure r)) ∧
        (∀ (i : Fin M) (x : EuclideanSpace ℝ (Fin 1)),
          ∫ ω, addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) ∂rademacherMatMeasure r =
            (fun _ : Fin M ↦ (id : EuclideanSpace ℝ (Fin 1) → _)) i x) ∧
        (∀ (i : Fin M) (x : EuclideanSpace ℝ (Fin 1)), HasNormSubgaussian
          (fun ω ↦ addNoiseGradOracle x (pairwiseFlCoord r i 0 ω) -
            (fun _ : Fin M ↦ (id : EuclideanSpace ℝ (Fin 1) → _)) i x)
          1 (rademacherMatMeasure r)) ∧
        0 < δ ∧ δ < 1 ∧ α = 1 / (2 * L) ∧
        (rademacherMatMeasure r).real {ω |
          flGlobalObj M (fun _ ↦ nonconvexQuadObj)
            (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K ω) -
            flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 ≤
            (flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 -
              flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0) / ((M : ℝ) * (T : ℝ)) +
              16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((M : ℝ) * (T : ℝ))) *
                Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (1 : ℝ) * (T : ℝ) / δ)} <
          1 - δ := by
  have htend1 : Tendsto (fun r : ℕ ↦ (r : ℝ) * (1 / 2 : ℝ) ^ r) atTop (nhds 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_atTop_zero.congr
      fun r ↦ by simp
  have htend2 : Tendsto (fun r : ℕ ↦ ((1 / 2 : ℝ) ^ r)) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Tendsto (fun r : ℕ ↦
      4 * c ^ 2 * ((r : ℝ) + 5) * (1 / 2 : ℝ) ^ r) atTop (nhds 0) := by
    have hfun : (fun r : ℕ ↦ 4 * c ^ 2 * ((r : ℝ) + 5) * (1 / 2 : ℝ) ^ r) =
        fun r : ℕ ↦ 4 * c ^ 2 * ((r : ℝ) * (1 / 2 : ℝ) ^ r + 5 * (1 / 2 : ℝ) ^ r) := by
      ext r; ring
    rw [hfun]
    simpa using ((htend1.add (htend2.const_mul 5)).const_mul (4 * c ^ 2))
  obtain ⟨r, hr⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2048))).exists
  let M : ℕ := 2 ^ (r + 1)
  let K : ℕ := 16 * (r + 2)
  let T : ℕ := K * 1
  let L : ℝ := (K : ℝ) / (4 * Real.log ((M : ℝ) * (T : ℝ)))
  let α : ℝ := 1 / (2 * L)
  let δ : ℝ := (1 / 2 : ℝ) ^ (r + 4)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by
    have : 2 ≤ M := Nat.le_self_pow (Nat.succ_ne_zero r) 2
    exact_mod_cast this
  have hK_ge32 : (32 : ℝ) ≤ (K : ℝ) := by
    have : 32 ≤ K := by omega
    exact_mod_cast this
  have hT_eq : (T : ℝ) = (K : ℝ) := by simp [T]
  have hMT_gt1 : (1 : ℝ) < (M : ℝ) * (T : ℝ) := by nlinarith
  have hlog_pos : 0 < Real.log ((M : ℝ) * (T : ℝ)) := Real.log_pos hMT_gt1
  have hlog_le : Real.log ((M : ℝ) * (T : ℝ)) ≤ 2 * (r : ℝ) + 6 := by
    have hM_cast : (M : ℝ) = (2 : ℝ) ^ (r + 1) := by simp [M]
    have hK_cast : (K : ℝ) = (2 : ℝ) ^ (4 : ℕ) * ((r : ℝ) + 2) := by
      dsimp only [K]; push_cast; ring
    rw [hT_eq, Real.log_mul (by positivity) (by positivity), hM_cast, Real.log_pow,
      hK_cast, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlogM : ((r + 1 : ℕ) : ℝ) * Real.log 2 ≤ (r : ℝ) + 1 := by
      have h1 : Real.log 2 ≤ 1 := log_two_lt_one.le
      have hnn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
      calc ((r + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((r + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left h1 hnn
        _ = (r : ℝ) + 1 := by push_cast; ring
    have hlog16 : ((4 : ℕ) : ℝ) * Real.log 2 ≤ 4 := by
      norm_num
      linarith [log_two_lt_one]
    have hlogr2 : Real.log ((r : ℝ) + 2) ≤ (r : ℝ) + 1 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 2)]
    linarith
  have hK_ge_4log : 4 * Real.log ((M : ℝ) * (T : ℝ)) ≤ (K : ℝ) := by
    have hK_cast : (K : ℝ) = 16 * (r : ℝ) + 32 := by
      dsimp only [K]; push_cast; ring
    linarith
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rwa [one_le_div (by positivity)]
  have hL_pos : 0 < L := by linarith
  have hK_eq_formula : (K : ℝ) = 4 * (L / 1) * Real.log ((M : ℝ) * (T : ℝ)) := by
    dsimp only [L]
    have hlog_ne : Real.log ((M : ℝ) * (T : ℝ)) ≠ 0 := hlog_pos.ne'
    field_simp
  have hflObj_eq : flGlobalObj M (fun _ ↦ nonconvexQuadObj) = nonconvexQuadObj := by
    ext x
    rw [flGlobalObj_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM0 : (M : ℝ) ≠ 0 := by
      have : 1 ≤ M := Nat.one_le_two_pow
      exact_mod_cast (by omega : M ≠ 0)
    field_simp
  have hflGrad_eq : flGlobalGrad M (fun _ ↦ (id : EuclideanSpace ℝ (Fin 1) → _)) = id := by
    ext x j
    rw [flGlobalGrad_def, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
      smul_smul]
    have hM0 : (M : ℝ) ≠ 0 := by
      have : 1 ≤ M := Nat.one_le_two_pow
      exact_mod_cast (by omega : M ≠ 0)
    rw [inv_mul_cancel₀ hM0, one_smul]
  have hsmooth1 : TauCeti.HasLipschitzGrad 1 nonconvexQuadObj id := by
    rw [nonconvexQuadObj_def]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hsmoothL : TauCeti.HasLipschitzGrad L (flGlobalObj M (fun _ ↦ nonconvexQuadObj))
      (flGlobalGrad M (fun _ ↦ id)) := by
    rw [hflObj_eq, hflGrad_eq]
    exact hsmooth1.mono hL_ge1
  have hconv : StrongConvexOn Set.univ 1 (flGlobalObj M (fun _ ↦ nonconvexQuadObj)) := by
    rw [hflObj_eq]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    rw [nonconvexQuadObj_apply, nonconvexQuadObj_apply, nonconvexQuadObj_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hmin : IsMinOn (flGlobalObj M (fun _ ↦ nonconvexQuadObj)) Set.univ 0 := by
    rw [hflObj_eq]
    intro x _
    dsimp only [mem_ofPred_eq]
    rw [nonconvexQuadObj_apply, nonconvexQuadObj_apply, norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hderiv : ∀ (i : Fin M) (x : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt nonconvexQuadObj (innerSL ℝ (id x)) x :=
    fun _ x ↦ hsmooth1.hasFDerivAt x
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hα_ge : (1 / 32 : ℝ) ≤ α := by
    have hlogM_ge : ((r : ℝ) + 1) / 2 ≤ Real.log ((M : ℝ) * (T : ℝ)) := by
      have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by linarith
      have hMT_ge : (M : ℝ) ≤ (M : ℝ) * (T : ℝ) := le_mul_of_one_le_right (by positivity) hT_ge1
      have hM_log : ((r : ℝ) + 1) / 2 ≤ Real.log (M : ℝ) := by
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ (r + 1) := by simp [M]
        rw [hM_cast, Real.log_pow]
        have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_gt_half.le
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ))
        calc ((r : ℝ) + 1) / 2 = ((r + 1 : ℕ) : ℝ) * (1 / 2) := by push_cast; ring
          _ ≤ ((r + 1 : ℕ) : ℝ) * Real.log 2 := hmul
      exact hM_log.trans (Real.log_le_log (by positivity) hMT_ge)
    have hK_le : (K : ℝ) ≤ 32 * ((r : ℝ) + 1) := by
      have hK_cast : (K : ℝ) = 16 * (r : ℝ) + 32 := by dsimp only [K]; push_cast; ring
      linarith
    have hα_eq : α = 2 * Real.log ((M : ℝ) * (T : ℝ)) / (K : ℝ) := by
      dsimp only [α, L]
      have hK0 : (K : ℝ) ≠ 0 := by linarith
      have hlog0 : Real.log ((M : ℝ) * (T : ℝ)) ≠ 0 := hlog_pos.ne'
      field_simp
      ring
    rw [hα_eq, le_div_iff₀ (by linarith)]
    linarith
  let K' : ℕ := K - 1
  have hK_eq_succ : K = K' + 1 := by omega
  let A_neg : Set (ℕ → Fin (r + 2) → ℝ) :=
    {ω | (flPrefixIter r α K' (fun t : Fin K' ↦ ω t.1)) 0 ≤ 0}
  let B_ones : Set (ℕ → Fin (r + 2) → ℝ) :=
    {ω | ω K' = fun _ ↦ (1 : ℝ)}
  obtain ⟨hAB_ge, hAB_meas⟩ := prob_negPrefix_inter_lastOnes r α K'
  let RHS : ℝ :=
    (flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 -
      flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0) / ((M : ℝ) * (T : ℝ)) +
      16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((M : ℝ) * (T : ℝ))) *
        Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (1 : ℝ) * (T : ℝ) / δ)
  have hRHS_lt : RHS < 1 / 2048 := by
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    have hL_mul : L * Real.log ((M : ℝ) * (T : ℝ)) = (K : ℝ) / 4 := by
      dsimp only [L]
      have hlog_ne : Real.log ((M : ℝ) * (T : ℝ)) ≠ 0 := hlog_pos.ne'
      field_simp
    have hRHS_simp : RHS =
        4 * c ^ 2 / (M : ℝ) * Real.log (2 * (K : ℝ) / δ) := by
      dsimp only [RHS]
      rw [sub_self, zero_div, zero_add]
      calc 16 * c ^ 2 * (L / 1) * (1 : ℝ) ^ 2 / (1 * ((M : ℝ) * (T : ℝ))) *
            Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (1 : ℝ) * (T : ℝ) / δ)
        = 16 * c ^ 2 * (L * Real.log ((M : ℝ) * (T : ℝ))) / ((M : ℝ) * (T : ℝ)) *
            Real.log (2 * (T : ℝ) / δ) := by simp only [mul_one, one_mul, div_one, one_pow]; ring
        _ = 16 * c ^ 2 * ((K : ℝ) / 4) / ((M : ℝ) * (K : ℝ)) *
              Real.log (2 * (K : ℝ) / δ) := by rw [hL_mul, hT_eq]
        _ = 4 * c ^ 2 / (M : ℝ) * Real.log (2 * (K : ℝ) / δ) := by
            field_simp
            ring
    have hlog_bd : Real.log (2 * (K : ℝ) / δ) ≤ 2 * (r : ℝ) + 10 := by
      have hK_cast : (K : ℝ) = (2 : ℝ) ^ (4 : ℕ) * ((r : ℝ) + 2) := by
        dsimp only [K]; push_cast; ring
      have hδ_cast : δ = (2 : ℝ)⁻¹ ^ (r + 4) := by simp [δ, one_div]
      have h_eq : 2 * (K : ℝ) / δ = (2 : ℝ) ^ (r + 9) * ((r : ℝ) + 2) := by
        rw [hK_cast, hδ_cast, div_eq_mul_inv, inv_pow, inv_inv]
        rw [show r + 9 = 1 + 4 + (r + 4) by omega, pow_add, pow_add]
        ring
      rw [h_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog_pow : ((r + 9 : ℕ) : ℝ) * Real.log 2 ≤ (r : ℝ) + 9 := by
        have h1 : Real.log 2 ≤ 1 := log_two_lt_one.le
        have hnn : (0 : ℝ) ≤ ((r + 9 : ℕ) : ℝ) := by positivity
        calc ((r + 9 : ℕ) : ℝ) * Real.log 2 ≤ ((r + 9 : ℕ) : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left h1 hnn
          _ = (r : ℝ) + 9 := by push_cast; ring
      have hlog_r2 : Real.log ((r : ℝ) + 2) ≤ (r : ℝ) + 1 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 2)]
      linarith
    have hRHS_le : RHS ≤ 4 * c ^ 2 * ((r : ℝ) + 5) * (1 / 2 : ℝ) ^ r := by
      rw [hRHS_simp]
      have hM_cast : (M : ℝ) = (2 : ℝ) ^ (r + 1) := by simp [M]
      have hinv : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by
        rw [← mul_pow]; norm_num
      have hmul : 4 * c ^ 2 / (M : ℝ) * Real.log (2 * (K : ℝ) / δ) ≤
          4 * c ^ 2 / (M : ℝ) * (2 * (r : ℝ) + 10) :=
        mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      calc 4 * c ^ 2 / (M : ℝ) * Real.log (2 * (K : ℝ) / δ)
          ≤ 4 * c ^ 2 / (M : ℝ) * (2 * (r : ℝ) + 10) := hmul
        _ = 4 * c ^ 2 * ((r : ℝ) + 5) * (1 / 2 : ℝ) ^ r := by
            rw [hM_cast, pow_succ']
            field_simp
            linear_combination (2 * c ^ 2 * (r : ℝ) + 10 * c ^ 2) * hinv.symm
    exact hRHS_le.trans_lt hr
  have hbad_sub : A_neg ∩ B_ones ⊆ {ω | ¬(flGlobalObj M (fun _ ↦ nonconvexQuadObj)
      (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K ω) -
      flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 ≤ RHS)} := by
    intro ω ⟨hAω, hBω⟩
    simp only [Set.mem_ofPred_eq, not_le]
    have hiterK' : batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0
        K' ω 0 ≤ 0 := by
      rw [batchedFlGlobalIter_eq_flPrefixIter]
      exact hAω
    have hiterK : batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0
        K ω 0 ≤ -α := by
      rw [hK_eq_succ, batchedFlGlobalIter_succ_eq (M := M) Nat.one_le_two_pow]
      have hones : ∀ i : Fin M, pairwiseFlCoord r i K' ω = 1 := by
        intro i
        change walshProd (oddSubsetFin r i) (ω K') = 1
        rw [hBω, walshProd_ones]
      have hloc : ∀ i : Fin M,
          batchedFlLocalGrad M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) 1 i
            (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K' ω)
            K' ω =
          batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K' ω +
            WithLp.toLp 2 (fun _ : Fin 1 ↦ 1) := by
        intro i
        rw [batchedFlLocalGrad_def]
        simp [hones i, addNoiseGradOracle_def]
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      have havg : ((M : ℝ)⁻¹ • ∑ i : Fin M,
          batchedFlLocalGrad M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) 1 i
            (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K' ω)
            K' ω) 0 =
          batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K' ω 0 +
            1 := by
        simp_rw [hloc, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hM0, one_smul]
        simp
      have hsub_apply : ∀ a b : EuclideanSpace ℝ (Fin 1), (a - α • b) 0 = a 0 - α * b 0 :=
        fun _ _ ↦ rfl
      rw [hsub_apply, havg]
      nlinarith
    have hobj0 : flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 = 0 := by
      rw [hflObj_eq]
      simp
    have hobjK : 1 / 2048 ≤ flGlobalObj M (fun _ ↦ nonconvexQuadObj)
        (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K ω) := by
      rw [hflObj_eq, nonconvexQuadObj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have hsq : α ^ 2 ≤
          ‖batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle)
            (pairwiseFlCoord r) α 1 0 K ω 0‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
      have hα2 : (1 / 1024 : ℝ) ≤ α ^ 2 := by nlinarith
      linarith
    linarith
  have hgood_lt : (rademacherMatMeasure r).real {ω |
      flGlobalObj M (fun _ ↦ nonconvexQuadObj)
        (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K ω) -
        flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 ≤ RHS} < 1 - δ := by
    let G : Set (ℕ → Fin (r + 2) → ℝ) := {ω |
      flGlobalObj M (fun _ ↦ nonconvexQuadObj)
        (batchedFlGlobalIter M (fun _ ↦ addNoiseGradOracle) (pairwiseFlCoord r) α 1 0 K ω) -
        flGlobalObj M (fun _ ↦ nonconvexQuadObj) 0 ≤ RHS}
    have hdisj : G ⊆ (A_neg ∩ B_ones)ᶜ := fun ω hG hAB ↦ (hbad_sub hAB) hG
    have hcompl : (rademacherMatMeasure r).real (A_neg ∩ B_ones)ᶜ =
        1 - (rademacherMatMeasure r).real (A_neg ∩ B_ones) := by
      rw [measureReal_compl hAB_meas]
      simp [measureReal_def, A_neg, B_ones]
    have hle_good : (rademacherMatMeasure r).real G ≤ 1 - (1 / 2 : ℝ) ^ (r + 3) := by
      calc (rademacherMatMeasure r).real G
          ≤ (rademacherMatMeasure r).real (A_neg ∩ B_ones)ᶜ := measureReal_mono hdisj
        _ = 1 - (rademacherMatMeasure r).real (A_neg ∩ B_ones) := hcompl
        _ ≤ 1 - (1 / 2 : ℝ) ^ (r + 3) := by linarith
    have hpow_lt : (1 / 2 : ℝ) ^ (r + 4) < (1 / 2 : ℝ) ^ (r + 3) := by
      rw [pow_succ']
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 3) := by positivity
      linarith
    dsimp only [δ]
    linarith
  refine ⟨r, L, α, δ, le_rfl, Nat.one_le_two_pow, by omega, le_rfl, rfl, hK_eq_formula, hL_pos,
    one_pos, hderiv, hsmoothL, hconv, hmin, fun _ ↦ measurable_uncurry_addNoiseGradOracle,
    measurable_pairwiseFlCoord r, pairwise_indepFun_pairwiseFlCoord r,
    iIndepFun_pairwiseFlCoord r, identDistrib_pairwiseFlCoord r,
    fun i x ↦ integral_addNoiseGradOracle r i x,
    fun i x ↦ hasNormSubgaussian_addNoiseGradOracle r i x,
    by positivity, ?_, rfl, hgood_lt⟩
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- Explicit refutation of Theorem 3 (`main_v4.tex:655–660`) when mutual independence across agents
in Assumption 7 (`main_v4.tex:606–608`) is weakened to literal pairwise independence across agent
processes. -/
theorem not_batchedFl_stronglyConvex_pairwise_indep :
    ¬ (∃ c : ℝ, ∀ {Ξ Ω : Type} {d M T K H : ℕ} [MeasurableSpace Ξ] [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P]
      {f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
      {gradFi : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {g : Fin M → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
      {ξ : Fin M → ℕ → Ω → Ξ} {L μ σ δ α : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)},
      1 ≤ d → 1 ≤ M → 1 ≤ K → 1 ≤ H → T = K * H →
      (K : ℝ) = 4 * (L / μ) * Real.log ((M : ℝ) * (T : ℝ)) →
      0 < L → 0 < μ →
      (∀ i x, HasFDerivAt (f i) (innerSL ℝ (gradFi i x)) x) →
      TauCeti.HasLipschitzGrad L (flGlobalObj M f) (flGlobalGrad M gradFi) →
      StrongConvexOn Set.univ μ (flGlobalObj M f) →
      IsMinOn (flGlobalObj M f) Set.univ xStar →
      (∀ i, Measurable (Function.uncurry (g i))) →
      (∀ i t, Measurable (ξ i t)) →
      Pairwise (fun i j ↦ IndepFun (fun ω (t : ℕ) ↦ ξ i t ω) (fun ω (t : ℕ) ↦ ξ j t ω) P) →
      (∀ i, iIndepFun (ξ i) P) →
      (∀ i t, IdentDistrib (ξ i t) (ξ i 0) P P) →
      (∀ i x, ∫ ω, g i x (ξ i 0 ω) ∂P = gradFi i x) →
      (∀ i x, HasNormSubgaussian (fun ω ↦ g i x (ξ i 0 ω) - gradFi i x) σ P) →
      0 < δ → δ < 1 → α = 1 / (2 * L) →
      1 - δ ≤ P.real {ω |
        flGlobalObj M f (batchedFlGlobalIter M g ξ α H x₀ K ω) - flGlobalObj M f xStar ≤
          (flGlobalObj M f x₀ - flGlobalObj M f xStar) / ((M : ℝ) * (T : ℝ)) +
            16 * c ^ 2 * (L / μ) * σ ^ 2 / (μ * ((M : ℝ) * (T : ℝ))) *
              Real.log ((M : ℝ) * (T : ℝ)) * Real.log (2 * (d : ℝ) * (T : ℝ) / δ)}) := by
  rintro ⟨c, hc⟩
  rcases batchedFl_stronglyConvex_pairwise_indep_counterexample c with
    ⟨r, L, α, δ, hd, hM, hK, hH, hT, hK_eq, hL, hμ, hderiv, hsmooth, hconv, hmin, hg, hξ,
      hpair, htime, hid, hunbiased, hnsg, hδ0, hδ1, hα, hlt⟩
  have hge := hc (x₀ := 0) (xStar := 0) hd hM hK hH hT hK_eq hL hμ hderiv hsmooth hconv hmin hg hξ
    hpair htime hid hunbiased hnsg hδ0 hδ1 hα
  simp only [Nat.cast_one] at hge
  linarith

end Assumption7Counterexample

end Papers.arxiv_2609_12765.Optimization

end

end
