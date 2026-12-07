module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tati V D N Eswar and Jithin Ravi, "Heterogeneous Demand-Private Coded Caching: Exact
Characterization for Two Users and Two Files", arXiv:2610.13914 (v1),
https://arxiv.org/abs/2610.13914. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_13914.VertexSchemes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex-Hull Memory-Sharing Achievability and File-Swap Symmetry

Formalizes the convex-hull memory-sharing synthesis (`results.tex`, Section IV-A, Theorem 2
achievability) and the file-relabeling symmetry for Corollary 1 of Eswar and Ravi
(`arXiv:2610.13914v1`).

## Main declarations

- `Papers.arxiv_2610_13914.isAchievablePrivateTuple_of_satisfiesDPBounds`: convex-hull
  block-concatenation achievability proving that every tuple $(M_0, M_1, R) \ge 0$ satisfying
  `(DP1)`–`(DP8)` for $0 \le F_1 \le F_0$ is achievable with demand privacy at $N = K = 2$.
- `Papers.arxiv_2610_13914.DemandPrivateScheme.swapFiles`,
  `Papers.arxiv_2610_13914.DemandPrivateScheme.swapFiles_maxRate`,
  `Papers.arxiv_2610_13914.DemandPrivateScheme.swapFiles_randCard`: file-relabeling
  involution $W_0' = W_1, W_1' = W_0$ with $D_k' = 1 - D_k$ preserving worst-case rate,
  shared-randomness alphabets, decodability, and demand privacy under uniform demands.
- `Papers.arxiv_2610_13914.isAchievablePrivateTuple_swap_files`,
  `Papers.arxiv_2610_13914.isAchievablePrivateTuple_of_satisfiesDPBounds_swap`: invariance of
  the normalized achievable region under exchanging $F_0$ and $F_1$ (Corollary 1 achievability).

## Source correspondence

In `results.tex`:
- Section IV-A (convex-hull memory-sharing synthesis) and Theorem 2 (achievability):
  `isAchievablePrivateTuple_of_satisfiesDPBounds`.
- Corollary 1: `DemandPrivateScheme.swapFiles`,
  `isAchievablePrivateTuple_swap_files`, `isAchievablePrivateTuple_of_satisfiesDPBounds_swap`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_13914

section ConvexHullAchievability

private lemma dpVertex_add_linear (s F₀ F₁ δ₀ δ₁ : ℝ) (v : Fin 14) :
    (dpVertex (s * F₀ + δ₀) (s * F₁ + δ₁) v).1 =
      s * (dpVertex F₀ F₁ v).1 + (dpVertex δ₀ δ₁ v).1 ∧
    (dpVertex (s * F₀ + δ₀) (s * F₁ + δ₁) v).2.1 =
      s * (dpVertex F₀ F₁ v).2.1 + (dpVertex δ₀ δ₁ v).2.1 ∧
    (dpVertex (s * F₀ + δ₀) (s * F₁ + δ₁) v).2.2 =
      s * (dpVertex F₀ F₁ v).2.2 + (dpVertex δ₀ δ₁ v).2.2 := by
  rw [dpVertex_def, dpVertex_def, dpVertex_def]
  fin_cases v <;> dsimp only <;> refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma dpVertex_bounds_on_box {δ₀ δ₁ : ℝ}
    (h0_nonneg : 0 ≤ δ₀) (h0_le : δ₀ ≤ 6) (h1_nonneg : 0 ≤ δ₁) (h1_le : δ₁ ≤ 6)
    (v : Fin 14) :
    (0 ≤ (dpVertex δ₀ δ₁ v).1 ∧ (dpVertex δ₀ δ₁ v).1 ≤ 12) ∧
    (0 ≤ (dpVertex δ₀ δ₁ v).2.1 ∧ (dpVertex δ₀ δ₁ v).2.1 ≤ 12) ∧
    (0 ≤ (dpVertex δ₀ δ₁ v).2.2 ∧ (dpVertex δ₀ δ₁ v).2.2 ≤ 12) := by
  rw [dpVertex_def]
  fin_cases v <;> dsimp only <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private def discQ (F₁ : ℝ) (s : ℕ) : ℕ :=
  ⌈(s : ℝ) * F₁ / 6⌉₊

private def discR (F₀ F₁ : ℝ) (s : ℕ) : ℕ :=
  ⌈max 0 ((s : ℝ) * F₀ - 6 * (discQ F₁ s : ℝ))⌉₊

private lemma discQ_bounds {F₁ : ℝ} (hF₁ : 0 ≤ F₁) (s : ℕ) :
    (s : ℝ) * F₁ ≤ ((6 * discQ F₁ s : ℕ) : ℝ) ∧
      ((6 * discQ F₁ s : ℕ) : ℝ) ≤ (s : ℝ) * F₁ + 6 := by
  have hnonneg : 0 ≤ (s : ℝ) * F₁ / 6 := by positivity
  have h1 : (s : ℝ) * F₁ / 6 ≤ (discQ F₁ s : ℝ) := Nat.le_ceil _
  have h2 : (discQ F₁ s : ℝ) < (s : ℝ) * F₁ / 6 + 1 := Nat.ceil_lt_add_one hnonneg
  push_cast
  constructor <;> linarith

private lemma discR_bounds {F₀ F₁ : ℝ} (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (s : ℕ) :
    (s : ℝ) * F₀ ≤ ((6 * discQ F₁ s + discR F₀ F₁ s : ℕ) : ℝ) ∧
      ((6 * discQ F₁ s + discR F₀ F₁ s : ℕ) : ℝ) ≤ (s : ℝ) * F₀ + 6 := by
  have hq := discQ_bounds hF₁ s
  push_cast at hq ⊢
  have h1 : max 0 ((s : ℝ) * F₀ - 6 * (discQ F₁ s : ℝ)) ≤ (discR F₀ F₁ s : ℝ) :=
    Nat.le_ceil _
  have h2 : (discR F₀ F₁ s : ℝ) < max 0 ((s : ℝ) * F₀ - 6 * (discQ F₁ s : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (le_max_left 0 _)
  have hF_mul : (s : ℝ) * F₁ ≤ (s : ℝ) * F₀ :=
    mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg s)
  rcases le_total 0 ((s : ℝ) * F₀ - 6 * (discQ F₁ s : ℝ)) with hpos | hneg
  · rw [max_eq_right hpos] at h1 h2
    constructor <;> linarith
  · have hr0 : discR F₀ F₁ s = 0 := by simp [discR, max_eq_left hneg]
    rw [hr0]
    simp only [Nat.cast_zero, add_zero]
    constructor <;> linarith

private def quantWeights {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ) (s : ℕ) (r : Fin m) : ℕ :=
  let r₀ : Fin m := ⟨0, hm⟩
  let other : Finset (Fin m) := Finset.univ.filter (· ≠ r₀)
  if r = r₀ then s - ∑ r' ∈ other, ⌊(s : ℝ) * w r'⌋₊
  else ⌊(s : ℝ) * w r⌋₊

private lemma sum_quantWeights {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ}
    (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1) (s : ℕ) :
    ∑ r : Fin m, quantWeights hm w s r = s := by
  let r₀ : Fin m := ⟨0, hm⟩
  let other : Finset (Fin m) := Finset.univ.filter (· ≠ r₀)
  have herase : Finset.univ.erase r₀ = other := by
    ext r; simp [other]
  have hle_real : ((∑ r' ∈ other, ⌊(s : ℝ) * w r'⌋₊ : ℕ) : ℝ) ≤ (s : ℝ) := by
    rw [Nat.cast_sum]
    have hsplit_w : ∑ r' : Fin m, (s : ℝ) * w r' =
        (s : ℝ) * w r₀ + ∑ r' ∈ other, (s : ℝ) * w r' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), herase]
    have hsum_s : ∑ r' : Fin m, (s : ℝ) * w r' = (s : ℝ) := by
      rw [← Finset.mul_sum, hsum, mul_one]
    have hr₀_nonneg : 0 ≤ (s : ℝ) * w r₀ := mul_nonneg (Nat.cast_nonneg s) (hw r₀)
    calc ∑ r' ∈ other, (⌊(s : ℝ) * w r'⌋₊ : ℝ)
        ≤ ∑ r' ∈ other, (s : ℝ) * w r' :=
          Finset.sum_le_sum fun r' _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg s) (hw r'))
      _ ≤ (s : ℝ) := by linarith
  have hle : ∑ r' ∈ other, ⌊(s : ℝ) * w r'⌋₊ ≤ s := Nat.cast_le.mp hle_real
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), herase]
  have hr₀ : quantWeights hm w s r₀ = s - ∑ r' ∈ other, ⌊(s : ℝ) * w r'⌋₊ := by
    simp [quantWeights, r₀, other]
  have hother : ∑ r ∈ other, quantWeights hm w s r = ∑ r ∈ other, ⌊(s : ℝ) * w r⌋₊ := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : r ≠ r₀ := (Finset.mem_filter.mp hr).2
    simp [quantWeights, r₀, hne]
  rw [hr₀, hother, Nat.sub_add_cancel hle]

private lemma tendsto_natCast_succ_atTop :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.cast_le.mpr (Nat.le_succ k)) tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_natCast_succ (C : ℝ) :
    Tendsto (fun k : ℕ => C / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_succ_atTop

private lemma tendsto_quantWeights_div {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ}
    (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1) (r : Fin m) :
    Tendsto (fun k : ℕ => (quantWeights hm w (k + 1) r : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (nhds (w r)) := by
  let r₀ : Fin m := ⟨0, hm⟩
  let other : Finset (Fin m) := Finset.univ.filter (· ≠ r₀)
  have herase : Finset.univ.erase r₀ = other := by
    ext r'; simp [other]
  by_cases hr : r = r₀
  · subst hr
    have hlow : ∀ k : ℕ,
        w r₀ ≤ (quantWeights hm w (k + 1) r₀ : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k => by
      let sr : ℝ := ((k + 1 : ℕ) : ℝ)
      have hsr : 0 < sr := by positivity
      have hsr_ne : sr ≠ 0 := hsr.ne'
      have hsum_c : (quantWeights hm w (k + 1) r₀ : ℝ) +
          ∑ r' ∈ other, (quantWeights hm w (k + 1) r' : ℝ) = sr := by
        have h := congrArg (Nat.cast (R := ℝ)) (sum_quantWeights hm hw hsum (k + 1))
        rw [Nat.cast_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), herase] at h
        exact h
      have hsum_w : sr * w r₀ + ∑ r' ∈ other, sr * w r' = sr := by
        have h := congrArg (sr * ·) hsum
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
          herase, mul_one] at h
        exact h
      have hother_le : ∑ r' ∈ other, (quantWeights hm w (k + 1) r' : ℝ) ≤
          ∑ r' ∈ other, sr * w r' := by
        refine Finset.sum_le_sum fun r' hr' => ?_
        have hne : r' ≠ r₀ := (Finset.mem_filter.mp hr').2
        simp only [quantWeights, r₀, hne, ↓reduceIte]
        exact Nat.floor_le (mul_nonneg hsr.le (hw r'))
      have hmul : sr * w r₀ ≤ (quantWeights hm w (k + 1) r₀ : ℝ) := by linarith
      calc w r₀ = (sr * w r₀) / sr := by field_simp
        _ ≤ (quantWeights hm w (k + 1) r₀ : ℝ) / sr :=
          div_le_div_of_nonneg_right hmul hsr.le
    have hhigh : ∀ k : ℕ,
        (quantWeights hm w (k + 1) r₀ : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          w r₀ + (other.card : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k => by
      let sr : ℝ := ((k + 1 : ℕ) : ℝ)
      have hsr : 0 < sr := by positivity
      have hsr_ne : sr ≠ 0 := hsr.ne'
      have hsum_c : (quantWeights hm w (k + 1) r₀ : ℝ) +
          ∑ r' ∈ other, (quantWeights hm w (k + 1) r' : ℝ) = sr := by
        have h := congrArg (Nat.cast (R := ℝ)) (sum_quantWeights hm hw hsum (k + 1))
        rw [Nat.cast_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), herase] at h
        exact h
      have hsum_w : sr * w r₀ + ∑ r' ∈ other, sr * w r' = sr := by
        have h := congrArg (sr * ·) hsum
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
          herase, mul_one] at h
        exact h
      have hother_ge : (∑ r' ∈ other, sr * w r') - (other.card : ℝ) ≤
          ∑ r' ∈ other, (quantWeights hm w (k + 1) r' : ℝ) := by
        have h1 : ∑ r' ∈ other, (sr * w r' - 1) ≤
            ∑ r' ∈ other, (quantWeights hm w (k + 1) r' : ℝ) := by
          refine Finset.sum_le_sum fun r' hr' => ?_
          have hne : r' ≠ r₀ := (Finset.mem_filter.mp hr').2
          simp only [quantWeights, r₀, hne, ↓reduceIte]
          linarith [Nat.lt_floor_add_one (sr * w r')]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        exact h1
      have hmul : (quantWeights hm w (k + 1) r₀ : ℝ) ≤ sr * w r₀ + (other.card : ℝ) := by
        linarith
      calc (quantWeights hm w (k + 1) r₀ : ℝ) / sr
          ≤ (sr * w r₀ + (other.card : ℝ)) / sr :=
            div_le_div_of_nonneg_right hmul hsr.le
        _ = w r₀ + (other.card : ℝ) / sr := by field_simp
    have hupper : Tendsto (fun k : ℕ => w r₀ + (other.card : ℝ) / ((k + 1 : ℕ) : ℝ))
        atTop (nhds (w r₀)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_succ (other.card : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhigh
  · have hlow : ∀ k : ℕ,
        w r - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (quantWeights hm w (k + 1) r : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k => by
      let sr : ℝ := ((k + 1 : ℕ) : ℝ)
      have hsr : 0 < sr := by positivity
      have hsr_ne : sr ≠ 0 := hsr.ne'
      have hfl : sr * w r - 1 ≤ (quantWeights hm w (k + 1) r : ℝ) := by
        simp only [quantWeights, r₀, hr, ↓reduceIte]
        linarith [Nat.lt_floor_add_one (sr * w r)]
      calc w r - 1 / sr = (sr * w r - 1) / sr := by field_simp
        _ ≤ (quantWeights hm w (k + 1) r : ℝ) / sr :=
          div_le_div_of_nonneg_right hfl hsr.le
    have hhigh : ∀ k : ℕ,
        (quantWeights hm w (k + 1) r : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ w r := fun k => by
      let sr : ℝ := ((k + 1 : ℕ) : ℝ)
      have hsr : 0 < sr := by positivity
      have hsr_ne : sr ≠ 0 := hsr.ne'
      have hfl : (quantWeights hm w (k + 1) r : ℝ) ≤ sr * w r := by
        simp only [quantWeights, r₀, hr, ↓reduceIte]
        exact Nat.floor_le (mul_nonneg hsr.le (hw r))
      calc (quantWeights hm w (k + 1) r : ℝ) / sr ≤ (sr * w r) / sr :=
            div_le_div_of_nonneg_right hfl hsr.le
        _ = w r := by field_simp
    have hlower : Tendsto (fun k : ℕ => w r - 1 / ((k + 1 : ℕ) : ℝ))
        atTop (nhds (w r)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast_succ 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds hlow hhigh

private lemma tendsto_sum_fin {m : ℕ} (f : Fin m → ℕ → ℝ) (L : Fin m → ℝ)
    (hf : ∀ r : Fin m, Tendsto (f r) atTop (nhds (L r))) :
    Tendsto (fun k => ∑ r : Fin m, f r k) atTop (nhds (∑ r : Fin m, L r)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp_rw [Fin.sum_univ_succ]
      exact (hf 0).add (ih (fun r => f r.succ) (fun r => L r.succ) (fun r => hf r.succ))

private lemma tendsto_weighted_affine_div {m : ℕ} {w : Fin m → ℝ} {c : ℕ → Fin m → ℕ}
    (hc_sum : ∀ k, ∑ r : Fin m, c k r = k + 1)
    (hc_tend : ∀ r : Fin m, Tendsto (fun k => (c k r : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (nhds (w r)))
    (A : Fin m → ℝ) (B : ℕ → Fin m → ℝ)
    (hB_nonneg : ∀ k r, 0 ≤ B k r) (hB_le : ∀ k r, B k r ≤ 12) :
    Tendsto
      (fun k => (∑ r : Fin m, (c k r : ℝ) * (((k + 1 : ℕ) : ℝ) * A r + B k r)) /
        (((k + 1) * (k + 1) : ℕ) : ℝ))
      atTop (nhds (∑ r : Fin m, w r * A r)) := by
  have hsplit : ∀ k : ℕ,
      (∑ r : Fin m, (c k r : ℝ) * (((k + 1 : ℕ) : ℝ) * A r + B k r)) /
        (((k + 1) * (k + 1) : ℕ) : ℝ) =
      (∑ r : Fin m, ((c k r : ℝ) / ((k + 1 : ℕ) : ℝ)) * A r) +
        (∑ r : Fin m, ((c k r : ℝ) / ((k + 1 : ℕ) : ℝ)) * (B k r / ((k + 1 : ℕ) : ℝ))) := by
    intro k
    let sr : ℝ := ((k + 1 : ℕ) : ℝ)
    have hsr : 0 < sr := by positivity
    have hsr_ne : sr ≠ 0 := hsr.ne'
    have hsq : (((k + 1) * (k + 1) : ℕ) : ℝ) = sr * sr := by dsimp [sr]; push_cast; ring
    rw [hsq, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change ((c k r : ℝ) * (sr * A r + B k r)) / (sr * sr) =
      ((c k r : ℝ) / sr) * A r + ((c k r : ℝ) / sr) * (B k r / sr)
    field_simp
  simp_rw [hsplit]
  have hS1 : Tendsto (fun k : ℕ => ∑ r : Fin m, ((c k r : ℝ) / ((k + 1 : ℕ) : ℝ)) * A r)
      atTop (nhds (∑ r : Fin m, w r * A r)) :=
    tendsto_sum_fin _ _ fun r => (hc_tend r).mul_const (A r)
  have hS2_low : ∀ k : ℕ, 0 ≤ ∑ r : Fin m,
      ((c k r : ℝ) / ((k + 1 : ℕ) : ℝ)) * (B k r / ((k + 1 : ℕ) : ℝ)) := fun k =>
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (hB_nonneg k r) (Nat.cast_nonneg _))
  have hS2_high : ∀ k : ℕ,
      (∑ r : Fin m, ((c k r : ℝ) / ((k + 1 : ℕ) : ℝ)) * (B k r / ((k + 1 : ℕ) : ℝ))) ≤
        12 / ((k + 1 : ℕ) : ℝ) := fun k => by
    let sr : ℝ := ((k + 1 : ℕ) : ℝ)
    have hsr : 0 < sr := by positivity
    have hsr_ne : sr ≠ 0 := hsr.ne'
    have hsum_r : ∑ r : Fin m, (c k r : ℝ) = sr := by
      have h := congrArg (Nat.cast (R := ℝ)) (hc_sum k)
      rwa [Nat.cast_sum] at h
    calc ∑ r : Fin m, ((c k r : ℝ) / sr) * (B k r / sr)
        ≤ ∑ r : Fin m, ((c k r : ℝ) / sr) * (12 / sr) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hB_le k r) hsr.le)
            (div_nonneg (Nat.cast_nonneg _) hsr.le)
      _ = ((∑ r : Fin m, (c k r : ℝ)) / sr) * (12 / sr) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = 12 / sr := by
          rw [hsum_r, div_self hsr_ne, one_mul]
  have hS2 : Tendsto
      (fun k : ℕ => ∑ r : Fin m, ((c k r : ℝ) / ((k + 1 : ℕ) : ℝ)) * (B k r / ((k + 1 : ℕ) : ℝ)))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_natCast_succ 12) hS2_low hS2_high
  simpa using hS1.add hS2

/-- **Convex-hull memory-sharing achievability**: for $0 \le F_1 \le F_0$ and nonnegative
$(M_0, M_1, R)$ satisfying `(DP1)`–`(DP8)`, the normalized tuple $(M_0, M_1, R)$ is achievable with
demand privacy for $N = K = 2$. -/
theorem isAchievablePrivateTuple_of_satisfiesDPBounds {F₀ F₁ M₀ M₁ R : ℝ}
    (hF₁ : 0 ≤ F₁) (hF : F₁ ≤ F₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hR : 0 ≤ R)
    (hDP : SatisfiesDPBounds F₀ F₁ M₀ M₁ R) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R := by
  let M₀' := min M₀ (F₀ + F₁)
  let M₁' := min M₁ (F₀ + F₁)
  let R' := dpMinRate F₀ F₁ M₀' M₁'
  have hM₀_le : M₀' ≤ M₀ := min_le_left _ _
  have hM₁_le : M₁' ≤ M₁ := min_le_left _ _
  have hM₀'_mem : M₀' ∈ Icc 0 (F₀ + F₁) := ⟨le_min hM₀ (by linarith), min_le_right _ _⟩
  have hM₁'_mem : M₁' ∈ Icc 0 (F₀ + F₁) := ⟨le_min hM₁ (by linarith), min_le_right _ _⟩
  have hR'_eq : R' = max 0 (dpMinRate F₀ F₁ M₀ M₁) :=
    (max_zero_dpMinRate_eq_clamp hF₁ hF hM₀ hM₁).symm
  have hR'_le : R' ≤ R := by
    rw [hR'_eq]
    exact max_le hR ((satisfiesDPBounds_iff_dpMinRate_le _ _ _ _ _).1 hDP)
  suffices hach : IsAchievablePrivateTuple 2 2 ![M₀', M₁'] ![F₀, F₁] R' by
    exact (hach.mono_rate hR'_le).mono_cache fun k => by fin_cases k <;> simp [hM₀_le, hM₁_le]
  obtain ⟨m, idx, w, hw, hsum, hM₀_eq, hM₁_eq, hR_eq⟩ :=
    exists_convex_comb_dpVertex hF₁ hF hM₀'_mem hM₁'_mem
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hsum
    · exact hm
  let q : ℕ → ℕ := fun k => discQ F₁ (k + 1)
  let r : ℕ → ℕ := fun k => discR F₀ F₁ (k + 1)
  let c : ℕ → Fin m → ℕ := fun k => quantWeights hm w (k + 1)
  have h_ex : ∀ (k : ℕ) (j : Fin m),
      ∃ (M_v : Fin 2 → ℕ) (R_v : ℕ),
        (M_v 0 : ℝ) = (dpVertex ((6 * q k + r k : ℕ) : ℝ) ((6 * q k : ℕ) : ℝ) (idx j)).1 ∧
        (M_v 1 : ℝ) = (dpVertex ((6 * q k + r k : ℕ) : ℝ) ((6 * q k : ℕ) : ℝ) (idx j)).2.1 ∧
        (R_v : ℝ) = (dpVertex ((6 * q k + r k : ℕ) : ℝ) ((6 * q k : ℕ) : ℝ) (idx j)).2.2 ∧
        Nonempty (RestrictedDemandNonPrivateScheme 2 2 M_v ![6 * q k + r k, 6 * q k] R_v) :=
    fun k j => exists_vertex_drs_scheme (q k) (r k) (idx j)
  let M_v : ℕ → Fin m → Fin 2 → ℕ := fun k j => (h_ex k j).choose
  let R_v : ℕ → Fin m → ℕ := fun k j => (h_ex k j).choose_spec.choose
  have h_spec : ∀ (k : ℕ) (j : Fin m),
      (M_v k j 0 : ℝ) =
        (dpVertex ((6 * q k + r k : ℕ) : ℝ) ((6 * q k : ℕ) : ℝ) (idx j)).1 ∧
      (M_v k j 1 : ℝ) =
        (dpVertex ((6 * q k + r k : ℕ) : ℝ) ((6 * q k : ℕ) : ℝ) (idx j)).2.1 ∧
      (R_v k j : ℝ) =
        (dpVertex ((6 * q k + r k : ℕ) : ℝ) ((6 * q k : ℕ) : ℝ) (idx j)).2.2 ∧
      Nonempty (RestrictedDemandNonPrivateScheme 2 2 (M_v k j)
        ![6 * q k + r k, 6 * q k] (R_v k j)) :=
    fun k j => (h_ex k j).choose_spec.choose_spec
  let np_v : ∀ (k : ℕ) (j : Fin m),
      RestrictedDemandNonPrivateScheme 2 2 (M_v k j) ![6 * q k + r k, 6 * q k] (R_v k j) :=
    fun k j => Classical.choice (h_spec k j).2.2.2
  let n : ℕ → ℕ := fun k => (k + 1) * (k + 1)
  let F_seq : ℕ → Fin 2 → ℕ := fun k i => (k + 1) * (![6 * q k + r k, 6 * q k] i)
  let M_seq : ℕ → Fin 2 → ℕ := fun k u => ∑ j : Fin m, c k j * M_v k j u
  let R_seq : ℕ → ℕ := fun k => ∑ j : Fin m, c k j * R_v k j
  let np : ∀ k : ℕ, RestrictedDemandNonPrivateScheme 2 2 (M_seq k) (F_seq k) (R_seq k) :=
    fun k =>
      (RestrictedDemandNonPrivateScheme.sumFin m (M_v k) (R_v k) (c k) (np_v k)).castParams
        (fun _ => rfl) (fun i => by dsimp [F_seq]; rw [sum_quantWeights hm hw hsum (k + 1)]) rfl
  let δ₀ : ℕ → ℝ := fun k => ((6 * q k + r k : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * F₀
  let δ₁ : ℕ → ℝ := fun k => ((6 * q k : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * F₁
  have hδ₀_nonneg : ∀ k, 0 ≤ δ₀ k := fun k => sub_nonneg.mpr (discR_bounds hF₁ hF (k + 1)).1
  have hδ₀_le : ∀ k, δ₀ k ≤ 6 := fun k => by
    dsimp [δ₀]; linarith [(discR_bounds hF₁ hF (k + 1)).2]
  have hδ₁_nonneg : ∀ k, 0 ≤ δ₁ k := fun k => sub_nonneg.mpr (discQ_bounds hF₁ (k + 1)).1
  have hδ₁_le : ∀ k, δ₁ k ≤ 6 := fun k => by
    dsimp [δ₁]; linarith [(discQ_bounds hF₁ (k + 1)).2]
  have hF0_decomp : ∀ k : ℕ, ((6 * q k + r k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * F₀ + δ₀ k :=
    fun k => by dsimp [δ₀]; ring
  have hF1_decomp : ∀ k : ℕ, ((6 * q k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * F₁ + δ₁ k :=
    fun k => by dsimp [δ₁]; ring
  have hc_sum : ∀ k : ℕ, ∑ j : Fin m, c k j = k + 1 := fun k => sum_quantWeights hm hw hsum (k + 1)
  have hc_tend : ∀ j : Fin m, Tendsto (fun k => (c k j : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (nhds (w j)) := fun j => tendsto_quantWeights_div hm hw hsum j
  have hM0_tend : Tendsto (fun k => (M_seq k 0 : ℝ) / (n k : ℝ)) atTop (nhds M₀') := by
    have h := tendsto_weighted_affine_div hc_sum hc_tend
      (fun j => (dpVertex F₀ F₁ (idx j)).1)
      (fun k j => (dpVertex (δ₀ k) (δ₁ k) (idx j)).1)
      (fun k j => (dpVertex_bounds_on_box (hδ₀_nonneg k) (hδ₀_le k) (hδ₁_nonneg k) (hδ₁_le k)
        (idx j)).1.1)
      (fun k j => (dpVertex_bounds_on_box (hδ₀_nonneg k) (hδ₀_le k) (hδ₁_nonneg k) (hδ₁_le k)
        (idx j)).1.2)
    rw [hM₀_eq] at h
    refine h.congr fun k => ?_
    dsimp only [M_seq, n]
    rw [Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, (h_spec k j).1, hF0_decomp k, hF1_decomp k,
      (dpVertex_add_linear ((k + 1 : ℕ) : ℝ) F₀ F₁ (δ₀ k) (δ₁ k) (idx j)).1]
  have hM1_tend : Tendsto (fun k => (M_seq k 1 : ℝ) / (n k : ℝ)) atTop (nhds M₁') := by
    have h := tendsto_weighted_affine_div hc_sum hc_tend
      (fun j => (dpVertex F₀ F₁ (idx j)).2.1)
      (fun k j => (dpVertex (δ₀ k) (δ₁ k) (idx j)).2.1)
      (fun k j => (dpVertex_bounds_on_box (hδ₀_nonneg k) (hδ₀_le k) (hδ₁_nonneg k) (hδ₁_le k)
        (idx j)).2.1.1)
      (fun k j => (dpVertex_bounds_on_box (hδ₀_nonneg k) (hδ₀_le k) (hδ₁_nonneg k) (hδ₁_le k)
        (idx j)).2.1.2)
    rw [hM₁_eq] at h
    refine h.congr fun k => ?_
    dsimp only [M_seq, n]
    rw [Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, (h_spec k j).2.1, hF0_decomp k, hF1_decomp k,
      (dpVertex_add_linear ((k + 1 : ℕ) : ℝ) F₀ F₁ (δ₀ k) (δ₁ k) (idx j)).2.1]
  have hR_tend : Tendsto (fun k => (R_seq k : ℝ) / (n k : ℝ)) atTop (nhds R') := by
    have h := tendsto_weighted_affine_div hc_sum hc_tend
      (fun j => (dpVertex F₀ F₁ (idx j)).2.2)
      (fun k j => (dpVertex (δ₀ k) (δ₁ k) (idx j)).2.2)
      (fun k j => (dpVertex_bounds_on_box (hδ₀_nonneg k) (hδ₀_le k) (hδ₁_nonneg k) (hδ₁_le k)
        (idx j)).2.2.1)
      (fun k j => (dpVertex_bounds_on_box (hδ₀_nonneg k) (hδ₀_le k) (hδ₁_nonneg k) (hδ₁_le k)
        (idx j)).2.2.2)
    rw [hR_eq] at h
    refine h.congr fun k => ?_
    dsimp only [R_seq, n]
    rw [Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, (h_spec k j).2.2.1, hF0_decomp k, hF1_decomp k,
      (dpVertex_add_linear ((k + 1 : ℕ) : ℝ) F₀ F₁ (δ₀ k) (δ₁ k) (idx j)).2.2]
  refine IsAchievablePrivateTuple.of_restrictedDemand_seq n F_seq M_seq R_seq np
    (fun k => by dsimp [n]; positivity)
    (tendsto_atTop_mono (fun k => Nat.cast_le.mpr (by dsimp [n]; nlinarith))
      tendsto_natCast_atTop_atTop)
    ?_ ?_ ?_ ?_
  · intro i k
    fin_cases i
    · dsimp only [n, F_seq, Matrix.cons_val_zero]
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (discR_bounds hF₁ hF (k + 1)).1 (Nat.cast_nonneg _)
    · dsimp only [n, F_seq, Matrix.cons_val_one]
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (discQ_bounds hF₁ (k + 1)).1 (Nat.cast_nonneg _)
  · intro i
    fin_cases i
    · have hlow : ∀ k : ℕ, (![F₀, F₁] : Fin 2 → ℝ) 0 ≤ (F_seq k 0 : ℝ) / (n k : ℝ) :=
        fun k => by
          dsimp only [n, F_seq, Matrix.cons_val_zero]
          let sr : ℝ := ((k + 1 : ℕ) : ℝ)
          have hsr : 0 < sr := by positivity
          have hsr_ne : sr ≠ 0 := hsr.ne'
          have h1 := (discR_bounds hF₁ hF (k + 1)).1
          rw [Nat.cast_mul, Nat.cast_mul]
          calc F₀ = (sr * F₀) / sr := by field_simp
            _ ≤ ((6 * q k + r k : ℕ) : ℝ) / sr := div_le_div_of_nonneg_right h1 hsr.le
            _ = (sr * ((6 * q k + r k : ℕ) : ℝ)) / (sr * sr) := by field_simp
      have hhigh : ∀ k : ℕ,
          (F_seq k 0 : ℝ) / (n k : ℝ) ≤ (![F₀, F₁] : Fin 2 → ℝ) 0 + 6 / ((k + 1 : ℕ) : ℝ) :=
        fun k => by
          dsimp only [n, F_seq, Matrix.cons_val_zero]
          let sr : ℝ := ((k + 1 : ℕ) : ℝ)
          have hsr : 0 < sr := by positivity
          have hsr_ne : sr ≠ 0 := hsr.ne'
          have h2 := (discR_bounds hF₁ hF (k + 1)).2
          rw [Nat.cast_mul, Nat.cast_mul]
          calc (sr * ((6 * q k + r k : ℕ) : ℝ)) / (sr * sr)
              = ((6 * q k + r k : ℕ) : ℝ) / sr := by field_simp
            _ ≤ (sr * F₀ + 6) / sr := div_le_div_of_nonneg_right h2 hsr.le
            _ = F₀ + 6 / sr := by field_simp
      have hupper : Tendsto (fun k : ℕ => (![F₀, F₁] : Fin 2 → ℝ) 0 + 6 / ((k + 1 : ℕ) : ℝ))
          atTop (nhds ((![F₀, F₁] : Fin 2 → ℝ) 0)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_succ 6)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhigh
    · have hlow : ∀ k : ℕ, (![F₀, F₁] : Fin 2 → ℝ) 1 ≤ (F_seq k 1 : ℝ) / (n k : ℝ) :=
        fun k => by
          dsimp only [n, F_seq, Matrix.cons_val_one]
          let sr : ℝ := ((k + 1 : ℕ) : ℝ)
          have hsr : 0 < sr := by positivity
          have hsr_ne : sr ≠ 0 := hsr.ne'
          have h1 := (discQ_bounds hF₁ (k + 1)).1
          rw [Nat.cast_mul, Nat.cast_mul]
          calc F₁ = (sr * F₁) / sr := by field_simp
            _ ≤ ((6 * q k : ℕ) : ℝ) / sr := div_le_div_of_nonneg_right h1 hsr.le
            _ = (sr * ((6 * q k : ℕ) : ℝ)) / (sr * sr) := by field_simp
      have hhigh : ∀ k : ℕ,
          (F_seq k 1 : ℝ) / (n k : ℝ) ≤ (![F₀, F₁] : Fin 2 → ℝ) 1 + 6 / ((k + 1 : ℕ) : ℝ) :=
        fun k => by
          dsimp only [n, F_seq, Matrix.cons_val_one]
          let sr : ℝ := ((k + 1 : ℕ) : ℝ)
          have hsr : 0 < sr := by positivity
          have hsr_ne : sr ≠ 0 := hsr.ne'
          have h2 := (discQ_bounds hF₁ (k + 1)).2
          rw [Nat.cast_mul, Nat.cast_mul]
          calc (sr * ((6 * q k : ℕ) : ℝ)) / (sr * sr)
              = ((6 * q k : ℕ) : ℝ) / sr := by field_simp
            _ ≤ (sr * F₁ + 6) / sr := div_le_div_of_nonneg_right h2 hsr.le
            _ = F₁ + 6 / sr := by field_simp
      have hupper : Tendsto (fun k : ℕ => (![F₀, F₁] : Fin 2 → ℝ) 1 + 6 / ((k + 1 : ℕ) : ℝ))
          atTop (nhds ((![F₀, F₁] : Fin 2 → ℝ) 1)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_succ 6)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhigh
  · intro u ε hε
    fin_cases u
    · exact hM0_tend.eventually (Iic_mem_nhds (by simp [hε]))
    · exact hM1_tend.eventually (Iic_mem_nhds (by simp [hε]))
  · intro ε hε
    exact hR_tend.eventually (Iic_mem_nhds (by linarith))

end ConvexHullAchievability

section FileSwapSymmetry

private lemma fin_dep_val_congr {α : Type*} {f : α → ℕ} (w : ∀ a, Fin (2 ^ f a))
    {a b : α} (h : a = b) : (w a).1 = (w b).1 := by
  subst h; rfl

private lemma fileMeasure_singleton_fin_two (F : Fin 2 → ℕ) (w : FileLibrary F) :
    fileMeasure F {w} = (2 ^ F 0 : ℝ≥0∞)⁻¹ * (2 ^ F 1 : ℝ≥0∞)⁻¹ := by
  have hpi : ({w} : Set (FileLibrary F)) = Set.pi Set.univ (fun i => {w i}) := by
    ext x; simp [funext_iff]
  rw [fileMeasure_def, hpi, Measure.pi_pi, Fin.prod_univ_two]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply]

private lemma demandMeasure_singleton_fin_two (d : DemandSpace 2 2) :
    demandMeasure 2 2 (uniformDemandPMF 2 2) {d} = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
  have hpi : ({d} : Set (DemandSpace 2 2)) = Set.pi Set.univ (fun k => {d k}) := by
    ext x; simp [funext_iff]
  rw [demandMeasure_def, hpi, Measure.pi_pi, Fin.prod_univ_two]
  change (PMF.uniformFintype (Fin 2)).toMeasure {d 0} *
      (PMF.uniformFintype (Fin 2)).toMeasure {d 1} = _
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply]

private lemma jointMeasure_map_perm {F₁ F₂ : Fin 2 → ℕ} {S : Fin 2 → ℕ}
    (pS : ∀ k, PMF (Fin (S k))) (e : Fin 2 ≃ Fin 2) (hF : ∀ i, F₁ (e i) = F₂ i)
    (wOf : FileLibrary F₂ → FileLibrary F₁)
    (hwOf : ∀ (w₂ : FileLibrary F₂) (i : Fin 2), (wOf w₂ i).1 = (w₂ (e.symm i)).1) :
    (jointMeasure F₂ pS (uniformDemandPMF 2 2)).map
        (fun ω : SampleSpace F₂ S => (wOf ω.1, ω.2.1, fun k => e (ω.2.2 k))) =
      jointMeasure F₁ pS (uniformDemandPMF 2 2) := by
  let wInv : FileLibrary F₁ → FileLibrary F₂ :=
    fun w₁ j => (w₁ (e j)).cast (congrArg (2 ^ ·) (hF j))
  let φ : SampleSpace F₂ S → SampleSpace F₁ S :=
    fun ω => (wOf ω.1, ω.2.1, fun k => e (ω.2.2 k))
  let ψ : SampleSpace F₁ S → SampleSpace F₂ S :=
    fun ω => (wInv ω.1, ω.2.1, fun k => e.symm (ω.2.2 k))
  have hφψ : ∀ ω : SampleSpace F₁ S, φ (ψ ω) = ω := fun ω => by
    refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext rfl (funext fun k => ?_))
    · rw [hwOf]
      change (wInv ω.1 (e.symm i)).1 = (ω.1 i).1
      simp only [wInv, Fin.val_cast]
      exact fin_dep_val_congr ω.1 (e.apply_symm_apply i)
    · exact e.apply_symm_apply (ω.2.2 k)
  have hψφ : ∀ ω : SampleSpace F₂ S, ψ (φ ω) = ω := fun ω => by
    refine Prod.ext (funext fun j => Fin.ext ?_) (Prod.ext rfl (funext fun k => ?_))
    · simp only [ψ, φ, wInv, Fin.val_cast, hwOf]
      exact fin_dep_val_congr ω.1 (e.symm_apply_apply j)
    · exact e.symm_apply_apply (ω.2.2 k)
  have hF_prod : (2 ^ F₂ 0 : ℝ≥0∞)⁻¹ * (2 ^ F₂ 1 : ℝ≥0∞)⁻¹ =
      (2 ^ F₁ 0 : ℝ≥0∞)⁻¹ * (2 ^ F₁ 1 : ℝ≥0∞)⁻¹ := by
    rw [← hF 0, ← hF 1]
    rcases fin_two_eq_zero_or_one (e 0) with h0 | h0 <;>
      rcases fin_two_eq_zero_or_one (e 1) with h1 | h1
    · exact absurd (e.injective (h0.trans h1.symm)) (by decide)
    · rw [h0, h1]
    · rw [h0, h1, mul_comm]
    · exact absurd (e.injective (h0.trans h1.symm)) (by decide)
  refine Measure.ext_iff_singleton.mpr fun ω => ?_
  change (jointMeasure F₂ pS (uniformDemandPMF 2 2)).map φ {ω} = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ω)]
  have hpre : φ ⁻¹' ({ω} : Set (SampleSpace F₁ S)) = {ψ ω} := by
    ext ω'; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => by rw [← h, hψφ], fun h => by rw [h, hφψ]⟩
  rw [hpre, jointMeasure_def, jointMeasure_def,
    ← Set.singleton_prod_singleton (a := (ψ ω).1) (b := (ψ ω).2),
    ← Set.singleton_prod_singleton (a := (ψ ω).2.1) (b := (ψ ω).2.2),
    ← Set.singleton_prod_singleton (a := ω.1) (b := ω.2),
    ← Set.singleton_prod_singleton (a := ω.2.1) (b := ω.2.2),
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  dsimp only [ψ]
  rw [fileMeasure_singleton_fin_two, fileMeasure_singleton_fin_two, hF_prod,
    demandMeasure_singleton_fin_two, demandMeasure_singleton_fin_two]

private lemma indepFun_comp_of_map {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω₂} [IsProbabilityMeasure P]
    {φ : Ω₂ → Ω₁} (hφ : Measurable φ) {U : Ω₁ → α} {V : Ω₁ → β}
    (hU : Measurable U) (hV : Measurable V)
    (hind : U ⟂ᵢ[P.map φ] V) :
    (U ∘ φ) ⟂ᵢ[P] (V ∘ φ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable,
    Measure.map_map (hU.prodMk hV) hφ, Measure.map_map hU hφ, Measure.map_map hV hφ] at hind
  rwa [indepFun_iff_map_prod_eq_prod_map_map (hU.comp hφ).aemeasurable (hV.comp hφ).aemeasurable]

private def DemandPrivateScheme.castFiles {M : Fin 2 → ℕ} {F₁ F₂ : Fin 2 → ℕ}
    (hF : ∀ i, F₁ i = F₂ i)
    (sch : DemandPrivateScheme 2 2 M F₁ (uniformDemandPMF 2 2)) :
    DemandPrivateScheme 2 2 M F₂ (uniformDemandPMF 2 2) where
  randCard := sch.randCard
  randCard_pos := sch.randCard_pos
  randPMF := sch.randPMF
  rate := sch.rate
  cacheEnc k s_k w := sch.cacheEnc k s_k (castFileLibrary (fun i => (hF i).symm) w)
  deliveryEnc d w s := sch.deliveryEnc d (castFileLibrary (fun i => (hF i).symm) w) s
  dec k d_k s_k x c_k := (sch.dec k d_k s_k x c_k).cast (congrArg (2 ^ ·) (hF d_k))
  dec_eq k w s d := by
    have hdec := sch.dec_eq k (castFileLibrary (fun i => (hF i).symm) w) s d
    ext
    simp only [Fin.val_cast, hdec, castFileLibrary_val]
  private_cond k := by
    let φ : SampleSpace F₂ sch.randCard → SampleSpace F₁ sch.randCard :=
      fun ω => (castFileLibrary (fun i => (hF i).symm) ω.1, ω.2.1,
        fun j => Equiv.refl (Fin 2) (ω.2.2 j))
    have hmap : (jointMeasure F₂ sch.randPMF (uniformDemandPMF 2 2)).map φ =
        jointMeasure F₁ sch.randPMF (uniformDemandPMF 2 2) :=
      jointMeasure_map_perm sch.randPMF (Equiv.refl (Fin 2)) hF
        (castFileLibrary (fun i => (hF i).symm))
        (fun w₂ i => castFileLibrary_val (fun j => (hF j).symm) w₂ i)
    have hind := (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).1 (sch.private_cond k)
    rw [← hmap] at hind
    have hcomp := indepFun_comp_of_map Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete hind
    exact (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).2 hcomp

/-- File-swapping symmetry for two-user two-file demand-private coded caching schemes: relabeling
$W_0' = W_1$, $W_1' = W_0$ and $D_k' = 1 - D_k$ preserves decodability, demand privacy under
uniform demands, shared-randomness alphabets, and worst-case transmission rate. -/
@[expose] def DemandPrivateScheme.swapFiles {M : Fin 2 → ℕ} {F₀ F₁ : ℕ}
    (sch : DemandPrivateScheme 2 2 M ![F₀, F₁] (uniformDemandPMF 2 2)) :
    DemandPrivateScheme 2 2 M ![F₁, F₀] (uniformDemandPMF 2 2) :=
  let hF10 : ∀ i : Fin 2, (![F₁, F₀] : Fin 2 → ℕ) (otherUser i) = (![F₀, F₁] : Fin 2 → ℕ) i :=
    fun i => by fin_cases i <;> rfl
  let hF01 : ∀ i : Fin 2, (![F₀, F₁] : Fin 2 → ℕ) (otherUser i) = (![F₁, F₀] : Fin 2 → ℕ) i :=
    fun i => by fin_cases i <;> rfl
  let wOf : FileLibrary ![F₁, F₀] → FileLibrary ![F₀, F₁] :=
    fun w' i => (w' (otherUser i)).cast (congrArg (2 ^ ·) (hF10 i))
  let dOf : DemandSpace 2 2 → DemandSpace 2 2 :=
    fun d' k => otherUser (d' k)
  let hsup : Finset.univ.sup (fun d' : DemandSpace 2 2 => sch.rate (dOf d')) =
      Finset.univ.sup sch.rate := by
    refine le_antisymm (Finset.sup_le fun d' _ => Finset.le_sup (Finset.mem_univ (dOf d'))) ?_
    refine Finset.sup_le fun d _ => ?_
    have hd : dOf (dOf d) = d := by funext k; exact otherUser_otherUser (d k)
    exact hd ▸ Finset.le_sup (f := fun d' => sch.rate (dOf d')) (Finset.mem_univ (dOf d))
  { randCard := sch.randCard
    randCard_pos := sch.randCard_pos
    randPMF := sch.randPMF
    rate := fun d' => sch.rate (dOf d')
    cacheEnc := fun k s_k w' => sch.cacheEnc k s_k (wOf w')
    deliveryEnc := fun d' w' s => sch.deliveryEnc (dOf d') (wOf w') s
    dec := fun k d_k' s_k x c_k =>
      (sch.dec k (otherUser d_k') s_k (x.cast (congrArg (2 ^ ·) hsup)) c_k).cast
        (congrArg (2 ^ ·) (hF01 d_k'))
    dec_eq := fun k w' s d' => by
      have hcast :
          (Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (f := fun d'' : DemandSpace 2 2 => sch.rate (dOf d''))
              (Finset.mem_univ d')))
            (sch.deliveryEnc (dOf d') (wOf w') s)).cast (congrArg (2 ^ ·) hsup) =
          Fin.castLE (Nat.pow_le_pow_right (by decide)
            (Finset.le_sup (f := sch.rate) (Finset.mem_univ (dOf d'))))
            (sch.deliveryEnc (dOf d') (wOf w') s) := by
        ext; simp only [Fin.val_cast, Fin.val_castLE]
      have hdec := sch.dec_eq k (wOf w') s (dOf d')
      ext
      rw [Fin.val_cast, hcast]
      change (sch.dec k (dOf d' k) (s k) _ (sch.cacheEnc k (s k) (wOf w'))).1 = (w' (d' k)).1
      rw [hdec]
      simp only [wOf, dOf, Fin.val_cast]
      exact fin_dep_val_congr w' (otherUser_otherUser (d' k))
    private_cond := fun k => by
      let φ : SampleSpace ![F₁, F₀] sch.randCard → SampleSpace ![F₀, F₁] sch.randCard :=
        fun ω' => (wOf ω'.1, ω'.2.1, dOf ω'.2.2)
      have hmap : (jointMeasure ![F₁, F₀] sch.randPMF (uniformDemandPMF 2 2)).map φ =
          jointMeasure ![F₀, F₁] sch.randPMF (uniformDemandPMF 2 2) :=
        jointMeasure_map_perm sch.randPMF otherUser hF01 wOf
          (fun w' i => by simp only [wOf, Fin.val_cast]; rfl)
      have hind := (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).1 (sch.private_cond k)
      rw [← hmap] at hind
      have hcomp := indepFun_comp_of_map Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete hind
      let g₁ : ({j : Fin 2 // j ≠ k} → Fin 2) → ({j : Fin 2 // j ≠ k} → Fin 2) :=
        fun f j => otherUser (f j)
      let g₂ : (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin 2 ×
          Fin (2 ^ Finset.univ.sup sch.rate) →
          (Fin (2 ^ M k) × Fin (sch.randCard k)) × Fin 2 ×
            Fin (2 ^ Finset.univ.sup (fun d' : DemandSpace 2 2 => sch.rate (dOf d'))) :=
        fun t => (t.1, otherUser t.2.1, t.2.2.cast (congrArg (2 ^ ·) hsup.symm))
      have hcomp' := hcomp.comp (φ := g₁) (ψ := g₂) Measurable.of_discrete Measurable.of_discrete
      have hg1 : g₁ ∘ (otherDemandsRV (F := ![F₀, F₁]) (S := sch.randCard) k ∘ φ) =
          otherDemandsRV (F := ![F₁, F₀]) (S := sch.randCard) k := by
        funext ω' j
        exact otherUser_otherUser (ω'.2.2 j.1)
      have hg2 : g₂ ∘ ((fun ω : SampleSpace ![F₀, F₁] sch.randCard =>
          ((sch.cacheEnc k (ω.2.1 k) ω.1, ω.2.1 k), ω.2.2 k,
            Fin.castLE (Nat.pow_le_pow_right (by decide)
              (Finset.le_sup (Finset.mem_univ ω.2.2)))
              (sch.deliveryEnc ω.2.2 ω.1 ω.2.1))) ∘ φ) =
          fun ω' : SampleSpace ![F₁, F₀] sch.randCard =>
            ((sch.cacheEnc k (ω'.2.1 k) (wOf ω'.1), ω'.2.1 k), ω'.2.2 k,
              Fin.castLE (Nat.pow_le_pow_right (by decide)
                (Finset.le_sup (f := fun d' : DemandSpace 2 2 => sch.rate (dOf d'))
                  (Finset.mem_univ ω'.2.2)))
                (sch.deliveryEnc (dOf ω'.2.2) (wOf ω'.1) ω'.2.1)) := by
        funext ω'
        refine Prod.ext rfl (Prod.ext (otherUser_otherUser (ω'.2.2 k)) ?_)
        ext
        simp only [Function.comp_apply, g₂, φ, Fin.val_cast, Fin.val_castLE]
      rw [hg1, hg2] at hcomp'
      exact (mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).2 hcomp' }

/-- `DemandPrivateScheme.swapFiles` preserves the worst-case transmission rate `maxRate`. -/
@[simp] theorem DemandPrivateScheme.swapFiles_maxRate {M : Fin 2 → ℕ} {F₀ F₁ : ℕ}
    (sch : DemandPrivateScheme 2 2 M ![F₀, F₁] (uniformDemandPMF 2 2)) :
    sch.swapFiles.maxRate = sch.maxRate := by
  let dOf : DemandSpace 2 2 → DemandSpace 2 2 := fun d' k => otherUser (d' k)
  change Finset.univ.sup (fun d' : DemandSpace 2 2 => sch.rate (dOf d')) = Finset.univ.sup sch.rate
  refine le_antisymm (Finset.sup_le fun d' _ => Finset.le_sup (Finset.mem_univ (dOf d'))) ?_
  refine Finset.sup_le fun d _ => ?_
  have hd : dOf (dOf d) = d := by funext k; exact otherUser_otherUser (d k)
  exact hd ▸ Finset.le_sup (f := fun d' => sch.rate (dOf d')) (Finset.mem_univ (dOf d))

/-- `DemandPrivateScheme.swapFiles` preserves the shared-randomness alphabet sizes `randCard`. -/
@[simp] theorem DemandPrivateScheme.swapFiles_randCard {M : Fin 2 → ℕ} {F₀ F₁ : ℕ}
    (sch : DemandPrivateScheme 2 2 M ![F₀, F₁] (uniformDemandPMF 2 2)) :
    sch.swapFiles.randCard = sch.randCard := rfl

private lemma isAchievablePrivateTuple_swap_files_imp (M₀ M₁ F₀ F₁ R : ℝ)
    (h : IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₁, F₀] R := by
  obtain ⟨n, F_seq, M_seq, sch, hn, hntend, hFle, hFtend, hM, hR, hS⟩ := h
  let F_seq' : ℕ → Fin 2 → ℕ := fun m => ![F_seq m 1, F_seq m 0]
  let sch' : ∀ m : ℕ, DemandPrivateScheme 2 2 (M_seq m) (F_seq' m) (uniformDemandPMF 2 2) :=
    fun m => ((sch m).castFiles (fun i => by fin_cases i <;> rfl)).swapFiles
  refine ⟨n, F_seq', M_seq, sch', hn, hntend, ?_, ?_, hM, ?_, ?_⟩
  · intro i m
    fin_cases i
    · simpa [F_seq'] using hFle 1 m
    · simpa [F_seq'] using hFle 0 m
  · intro i
    fin_cases i
    · simpa [F_seq'] using hFtend 1
    · simpa [F_seq'] using hFtend 0
  · intro ε hε
    refine (hR ε hε).mono fun m hm => ?_
    have hmax : (sch' m).maxRate = (sch m).maxRate := by
      dsimp only [sch']
      rw [DemandPrivateScheme.swapFiles_maxRate]
      rfl
    rwa [hmax]
  · intro k
    have hcard : ∀ m : ℕ, (sch' m).randCard k = (sch m).randCard k := fun _ => rfl
    simp_rw [hcard]
    exact hS k

/-- **File-swap symmetry**: exchanging $F_0$ and $F_1$ preserves the normalized demand-private
achievable memory–rate region for $N = K = 2$. -/
theorem isAchievablePrivateTuple_swap_files (M₀ M₁ F₀ F₁ R : ℝ) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₁, F₀] R ↔
      IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R :=
  ⟨isAchievablePrivateTuple_swap_files_imp M₀ M₁ F₁ F₀ R,
   isAchievablePrivateTuple_swap_files_imp M₀ M₁ F₀ F₁ R⟩

/-- **Achievability for $F_1 \ge F_0$**: for $0 \le F_0 \le F_1$ and nonnegative $(M_0, M_1, R)$
satisfying `(DP1)`–`(DP8)` with $F_0$ and $F_1$ exchanged, the normalized tuple $(M_0, M_1, R)$ is
achievable with demand privacy for $N = K = 2$. -/
theorem isAchievablePrivateTuple_of_satisfiesDPBounds_swap {F₀ F₁ M₀ M₁ R : ℝ}
    (hF₀ : 0 ≤ F₀) (hF : F₀ ≤ F₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hR : 0 ≤ R)
    (hDP : SatisfiesDPBounds F₁ F₀ M₀ M₁ R) :
    IsAchievablePrivateTuple 2 2 ![M₀, M₁] ![F₀, F₁] R :=
  (isAchievablePrivateTuple_swap_files M₀ M₁ F₁ F₀ R).2
    (isAchievablePrivateTuple_of_satisfiesDPBounds hF₀ hF hM₀ hM₁ hR hDP)

end FileSwapSymmetry

end Papers.arxiv_2610_13914
end
