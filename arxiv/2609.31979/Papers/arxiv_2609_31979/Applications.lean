module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, "A component-wise
   inequality for permutation matches", arXiv:2609.31979 (v1),
   https://arxiv.org/abs/2609.31979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31979.MainTheorem

import Mathlib.Topology.Order.Compact

/-!
# Applications: Extremal Property of the Uniform Distribution and Rearrangements

This module formalizes Section 2 (`\label{sec:Applications}`, Corollaries `cor:family` and
`cor:BCF`) of Felipe Gonçalves, *A component-wise inequality for permutation matches*
(`arXiv:2609.31979v1`):

1. **Corollary `cor:family`**: For any sample size `d ≥ 2`, alphabet size `q ≥ 1`, probability
   vector `θ` on `Fin q`, uniform distribution `θ₀ = uniformSimplex q`, interval `I ⊆ ℝ`, and
   nonincreasing maps `φ : [0, 1] → I` and `g : I → ℝ`, we have
   `𝔼_{θ₀}[g(A_φ(n(T)))] ≤ 𝔼_θ[g(A_φ(n(T)))]`.
   When `g` is strictly decreasing on `I` and `φ(1 - 2 / d) > φ(1)`, equality holds if and only
   if `θ = θ₀`. We formalize this at the multinomial-law level, on the canonical product measure
   `Measure.pi`, and for general i.i.d. random samples `(T, P)` with `HasLaw`.
2. **Corollary `cor:BCF`**: Taking `φ(x) = min(1, (d / 2)(1 - x))` and `g(x) = 1 / (x - 1)` on
   `I = (-∞, 1)`, we recover `[BCF, Theorem 3]`: `𝔼_θ[M(T)] ≤ 𝔼_{θ₀}[M(T)]` for the number
   `M(T)` of distinct rearrangements of `T`, with equality if and only if `θ = θ₀`.
3. **Non-vacuity witnesses**: Explicit finite checks instantiating `thm:main`, `cor:family`, and
   `cor:BCF` on concrete `d ≥ 2, q ≥ 2`.

## Main declarations

- `Papers.«arxiv-2609.31979».expectation_avgMatchStat_le_uniform`
- `Papers.«arxiv-2609.31979».expectation_avgMatchStat_eq_uniform_iff`
- `Papers.«arxiv-2609.31979».pi_categoricalMeasure_integral_avgMatchStat_le`
- `Papers.«arxiv-2609.31979».pi_categoricalMeasure_integral_avgMatchStat_eq_iff`
- `Papers.«arxiv-2609.31979».iIndepFun_integral_avgMatchStat_le`
- `Papers.«arxiv-2609.31979».iIndepFun_integral_avgMatchStat_eq_iff`
- `Papers.«arxiv-2609.31979».pi_categoricalMeasure_integral_rearrangementCount_le`
- `Papers.«arxiv-2609.31979».pi_categoricalMeasure_integral_rearrangementCount_eq_iff`
- `Papers.«arxiv-2609.31979».iIndepFun_integral_rearrangementCount_le`
- `Papers.«arxiv-2609.31979».iIndepFun_integral_rearrangementCount_eq_iff`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Nat NNReal

namespace Papers.arxiv_2609_31979

section MajorizationBridge

private lemma prefixSum_min_eq_app {q : ℕ} (k : ℕ) (u : Fin q → ℝ) :
    TauCeti.prefixSum (min k q) u = TauCeti.prefixSum k u := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : i.val < q := i.2
  omega

private lemma card_filter_val_lt_eq_min_app (q k : ℕ) :
    #{i : Fin q | i.val < k} = min k q := by
  let S : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.val < k
  have hbij : S = (Finset.univ : Finset (Fin (min k q))).map
      ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 (min_le_right k q)⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hik ↦ ⟨⟨i.1, lt_min hik i.2⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ lt_of_lt_of_le j.2 (min_le_left k q)⟩
  rw [show #{i : Fin q | i.val < k} = S.card from rfl, hbij, Finset.card_map, Finset.card_fin]

private lemma majorizedBy_convex_swap_app {q : ℕ} (u : Fin q → ℝ) (σ : Equiv.Perm (Fin q))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.MajorizedBy (t • u + (1 - t) • (u ∘ σ)) u := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · set v : Fin q → ℝ := t • u + (1 - t) • (u ∘ σ)
    obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort v
    let F : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ i.val < k
    let S : Finset (Fin q) := F.map τ.toEmbedding
    have hScard : S.card = min k q := by
      rw [Finset.card_map]
      exact card_filter_val_lt_eq_min_app q k
    have hsum_v : TauCeti.prefixSum k (TauCeti.decSort v) =
        t * ∑ i ∈ S, u i + (1 - t) * ∑ i ∈ S, (u ∘ σ) i := by
      rw [TauCeti.prefixSum_def, hτ]
      calc ∑ i ∈ F, v (τ i)
          = ∑ j ∈ S, v j := (Finset.sum_map F τ.toEmbedding v).symm
        _ = ∑ j ∈ S, (t * u j + (1 - t) * (u ∘ σ) j) := rfl
        _ = t * ∑ j ∈ S, u j + (1 - t) * ∑ j ∈ S, (u ∘ σ) j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i ∈ S, u i ≤ TauCeti.prefixSum k (TauCeti.decSort u) := by
      rw [← prefixSum_min_eq_app k (TauCeti.decSort u), ← hScard]
      exact TauCeti.sum_le_prefixSum_decSort u S
    have h2 : ∑ i ∈ S, (u ∘ σ) i ≤ TauCeti.prefixSum k (TauCeti.decSort u) := by
      have h' := TauCeti.sum_le_prefixSum_decSort (u ∘ σ) S
      rw [TauCeti.decSort_comp_perm, hScard, prefixSum_min_eq_app] at h'
      exact h'
    rw [hsum_v]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [Function.comp_def]
    rw [Equiv.sum_comp σ u]
    ring

private def twoCoord {q : ℕ} (i₁ i₂ : Fin q) (r : Fin q → ℕ) (k j : ℕ) : Fin q → ℕ :=
  fun i ↦ if i = i₁ then j else if i = i₂ then k - j else r i

private lemma twoCoord_sum {q : ℕ} {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂) {r : Fin q → ℕ}
    (hr1 : r i₁ = 0) (hr2 : r i₂ = 0) {k j : ℕ} (hj : j ≤ k) :
    ∑ i : Fin q, twoCoord i₁ i₂ r k j i = k + ∑ i : Fin q, r i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩),
    ← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ r (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩)]
  have h1 : twoCoord i₁ i₂ r k j i₁ = j := by simp [twoCoord]
  have h2 : twoCoord i₁ i₂ r k j i₂ = k - j := by simp [twoCoord, hij.symm]
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, twoCoord i₁ i₂ r k j i =
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, r i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    simp [twoCoord, hi1, hi2]
  rw [h1, h2, hr1, hr2, hrest]
  omega

private lemma twoCoord_reflect {q : ℕ} {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂) {r : Fin q → ℕ}
    (hr1 : r i₁ = 0) (hr2 : r i₂ = 0) {k j : ℕ} (hj : j ≤ k) :
    twoCoord i₁ i₂ r k (k - j) = twoCoord i₁ i₂ r k j ∘ Equiv.swap i₁ i₂ := by
  ext i
  simp only [Function.comp_apply]
  by_cases hi1 : i = i₁
  · subst hi1; simp [twoCoord, hij.symm, Equiv.swap_apply_left]
  · by_cases hi2 : i = i₂
    · subst hi2; simp [twoCoord, hi1, Equiv.swap_apply_right, Nat.sub_sub_self hj]
    · simp [twoCoord, hi1, hi2, Equiv.swap_apply_of_ne_of_ne hi1 hi2]

private lemma majorizedBy_twoCoord_of_le {q : ℕ} {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂)
    (r : Fin q → ℕ) {k i j : ℕ} (hi : i ≤ j) (hj : 2 * j ≤ k) :
    TauCeti.MajorizedBy
      (fun l ↦ (twoCoord i₁ i₂ r k j l : ℝ))
      (fun l ↦ (twoCoord i₁ i₂ r k i l : ℝ)) := by
  by_cases hki : 2 * i = k
  · have hij_eq : i = j := by omega
    subst hij_eq
    exact TauCeti.MajorizedBy.refl _
  · have hlt : 2 * i < k := by omega
    let t : ℝ := ((k - i - j : ℕ) : ℝ) / ((k - 2 * i : ℕ) : ℝ)
    have hden_pos : (0 : ℝ) < ((k - 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 2 * i)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one hden_pos]
      exact_mod_cast (by omega : k - i - j ≤ k - 2 * i)
    have hsub1 : ((k - i - j : ℕ) : ℝ) = (k : ℝ) - i - j := by
      rw [Nat.cast_sub (by omega : j ≤ k - i), Nat.cast_sub (by omega : i ≤ k)]
    have hsub2 : ((k - 2 * i : ℕ) : ℝ) = (k : ℝ) - 2 * i := by
      rw [Nat.cast_sub (by omega : 2 * i ≤ k)]; push_cast; rfl
    have hsub3 : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub hi
    have hsub_kj : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub (by omega)
    have hsub_ki : ((k - i : ℕ) : ℝ) = (k : ℝ) - i := Nat.cast_sub (by omega)
    have h1t : 1 - t = ((j - i : ℕ) : ℝ) / ((k - 2 * i : ℕ) : ℝ) := by
      dsimp only [t]
      have hden_ne : ((k - 2 * i : ℕ) : ℝ) ≠ 0 := hden_pos.ne'
      rw [one_sub_div hden_ne, hsub1, hsub2, hsub3]; ring
    have hcomb : (fun l ↦ (twoCoord i₁ i₂ r k j l : ℝ)) =
        t • (fun l ↦ (twoCoord i₁ i₂ r k i l : ℝ)) +
          (1 - t) • ((fun l ↦ (twoCoord i₁ i₂ r k i l : ℝ)) ∘ Equiv.swap i₁ i₂) := by
      ext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      have hden_ne : (k : ℝ) - 2 * i ≠ 0 := by rw [← hsub2]; exact hden_pos.ne'
      by_cases hl1 : l = i₁
      · subst hl1
        simp only [twoCoord, ite_true, Equiv.swap_apply_left, ite_eq_right hij.symm]
        rw [h1t]; dsimp only [t]; rw [hsub1, hsub2, hsub3, hsub_ki]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]; ring
      · by_cases hl2 : l = i₂
        · subst hl2
          simp only [twoCoord, ite_eq_right hl1, ite_true, Equiv.swap_apply_right]
          rw [h1t]; dsimp only [t]; rw [hsub1, hsub2, hsub3, hsub_kj, hsub_ki]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden_ne]; ring
        · simp only [twoCoord, ite_eq_right hl1, ite_eq_right hl2,
            Equiv.swap_apply_of_ne_of_ne hl1 hl2]
          rw [← add_mul, add_sub_cancel, one_mul]
    rw [hcomb]
    exact majorizedBy_convex_swap_app _ (Equiv.swap i₁ i₂) ht0 ht1

end MajorizationBridge

section TwoPointSymmetrization

private noncomputable def multSum (d q : ℕ) (F : (Fin q → ℕ) → ℝ) (w : Fin q → ℝ) : ℝ :=
  ∑ n ∈ multiplicityVectors d q,
    (Nat.multinomial Finset.univ n : ℝ) * (∏ i : Fin q, w i ^ n i) * F n

private lemma integral_multinomialMeasure_eq_multSum {d q : ℕ} (F : (Fin q → ℕ) → ℝ)
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) :
    ∫ n, F n ∂multinomialMeasure d θ = multSum d q F (fun i ↦ (θ.weights i : ℝ)) := by
  rw [integral_multinomialMeasure, multSum, multiplicityVectors_def]
  refine Finset.sum_congr (by ext n; simp [Finset.mem_piAntidiag]) fun n _ ↦ ?_
  rw [smul_eq_mul, multinomialWeightReal_def]

private def dropTwo {q : ℕ} (i₁ i₂ : Fin q) (n : Fin q → ℕ) : Fin q → ℕ :=
  fun i ↦ if i = i₁ ∨ i = i₂ then 0 else n i

private lemma dropTwo_apply_left {q : ℕ} (i₁ i₂ : Fin q) (n : Fin q → ℕ) :
    dropTwo i₁ i₂ n i₁ = 0 := by simp [dropTwo]

private lemma dropTwo_apply_right {q : ℕ} (i₁ i₂ : Fin q) (n : Fin q → ℕ) :
    dropTwo i₁ i₂ n i₂ = 0 := by simp [dropTwo]

private lemma sum_dropTwo_le {d q : ℕ} (i₁ i₂ : Fin q) {n : Fin q → ℕ}
    (hn : n ∈ multiplicityVectors d q) : ∑ i : Fin q, dropTwo i₁ i₂ n i ≤ d := by
  rw [mem_multiplicityVectors_iff] at hn
  calc ∑ i : Fin q, dropTwo i₁ i₂ n i
      ≤ ∑ i : Fin q, n i := Finset.sum_le_sum fun i _ ↦ by
        dsimp only [dropTwo]; split_ifs <;> omega
    _ = d := hn

private lemma twoCoord_multinomial_mul_pow {d q : ℕ} {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂)
    {r : Fin q → ℕ} (hr1 : r i₁ = 0) (hr2 : r i₂ = 0) {k j : ℕ} (hj : j ≤ k)
    (hk : k + ∑ i : Fin q, r i = d) (w : Fin q → ℝ) :
    (Nat.multinomial Finset.univ (twoCoord i₁ i₂ r k j) : ℝ) *
        (∏ i : Fin q, w i ^ twoCoord i₁ i₂ r k j i) =
      ((d ! : ℝ) / ((k ! : ℝ) * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((r i)! : ℝ)) *
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i ^ r i) *
        ((Nat.choose k j : ℝ) * w i₁ ^ j * w i₂ ^ (k - j)) := by
  let E := (Finset.univ.erase i₁).erase i₂
  have hsum : ∑ i : Fin q, twoCoord i₁ i₂ r k j i = d :=
    (twoCoord_sum hij hr1 hr2 hj).trans hk
  have hprod_fac : ∏ i : Fin q, ((twoCoord i₁ i₂ r k j i)! : ℝ) =
      (j ! : ℝ) * ((k - j)! : ℝ) * ∏ i ∈ E, ((r i)! : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩),
      mul_assoc]
    have h1 : twoCoord i₁ i₂ r k j i₁ = j := by simp [twoCoord]
    have h2 : twoCoord i₁ i₂ r k j i₂ = k - j := by simp [twoCoord, hij.symm]
    rw [h1, h2]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    simp [twoCoord, hi1, hi2]
  have hprod_pow : ∏ i : Fin q, w i ^ twoCoord i₁ i₂ r k j i =
      w i₁ ^ j * w i₂ ^ (k - j) * ∏ i ∈ E, w i ^ r i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩),
      mul_assoc]
    have h1 : twoCoord i₁ i₂ r k j i₁ = j := by simp [twoCoord]
    have h2 : twoCoord i₁ i₂ r k j i₂ = k - j := by simp [twoCoord, hij.symm]
    rw [h1, h2]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    simp [twoCoord, hi1, hi2]
  have hmult_spec := Nat.multinomial_spec Finset.univ (twoCoord i₁ i₂ r k j)
  have hmult_eq : (Nat.multinomial Finset.univ (twoCoord i₁ i₂ r k j) : ℝ) =
      (d ! : ℝ) / ((j ! : ℝ) * ((k - j)! : ℝ) * ∏ i ∈ E, ((r i)! : ℝ)) := by
    have hne : (j ! : ℝ) * ((k - j)! : ℝ) * ∏ i ∈ E, ((r i)! : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hne, ← hprod_fac]
    have hspecR : (Nat.multinomial Finset.univ (twoCoord i₁ i₂ r k j) : ℝ) *
        ∏ i : Fin q, ((twoCoord i₁ i₂ r k j i)! : ℝ) = (d ! : ℝ) := by
      have : (Nat.multinomial Finset.univ (twoCoord i₁ i₂ r k j)) *
          ∏ i : Fin q, (twoCoord i₁ i₂ r k j i)! = d ! := by
        rw [mul_comm, ← hsum]; exact hmult_spec
      exact_mod_cast this
    exact hspecR
  have hchoose : (Nat.choose k j : ℝ) * ((j ! : ℝ) * ((k - j)! : ℝ)) = (k ! : ℝ) := by
    have : Nat.choose k j * (j ! * (k - j)!) = k ! := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hj
    exact_mod_cast this
  rw [hmult_eq, hprod_pow]
  have hk_ne : (k ! : ℝ) ≠ 0 := by positivity
  have hE_ne : (∏ i ∈ E, ((r i)! : ℝ)) ≠ 0 := by positivity
  have hj_ne : (j ! : ℝ) ≠ 0 := by positivity
  have hkj_ne : ((k - j)! : ℝ) ≠ 0 := by positivity
  calc (d ! : ℝ) / ((j ! : ℝ) * ((k - j)! : ℝ) * ∏ i ∈ E, ((r i)! : ℝ)) *
        (w i₁ ^ j * w i₂ ^ (k - j) * ∏ i ∈ E, w i ^ r i)
      = ((d ! : ℝ) / (∏ i ∈ E, ((r i)! : ℝ)) * (∏ i ∈ E, w i ^ r i)) *
          (((1 : ℝ) / ((j ! : ℝ) * ((k - j)! : ℝ))) * (w i₁ ^ j * w i₂ ^ (k - j))) := by
        ring
    _ = ((d ! : ℝ) / (∏ i ∈ E, ((r i)! : ℝ)) * (∏ i ∈ E, w i ^ r i)) *
          (((Nat.choose k j : ℝ) / (k ! : ℝ)) * (w i₁ ^ j * w i₂ ^ (k - j))) := by
        congr 2
        rw [eq_div_iff hk_ne, mul_comm, one_div,
          mul_inv_eq_iff_eq_mul₀ (mul_ne_zero hj_ne hkj_ne), hchoose]
    _ = ((d ! : ℝ) / ((k ! : ℝ) * ∏ i ∈ E, ((r i)! : ℝ)) *
          ∏ i ∈ E, w i ^ r i) * ((Nat.choose k j : ℝ) * w i₁ ^ j * w i₂ ^ (k - j)) := by
        field_simp

private lemma two_point_inner_identity (k : ℕ) (f w : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (w j) * f j -
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) *
          ((2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * w i) * f j =
      (2 : ℝ)⁻¹ ^ (k + 1) *
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * (f j - f i) * (w j - w i) := by
  have hsum_choose : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hsub : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w j * f j -
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) *
        ((2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * w i) * f j =
      (2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * (w j - w i) := by
    have h1 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w j * f j =
        (2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * w j := by
      have hfactor : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * w j =
          (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ)) *
            ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * w j * f j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor, hsum_choose, ← mul_assoc, inv_pow, inv_mul_cancel₀ h2_ne, one_mul]
    have h2 : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) *
          ((2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * w i) * f j =
        (2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * w i := by
      calc ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) *
            ((2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * w i) * f j
          = ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
              (2 : ℝ)⁻¹ ^ k * ((Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * w i) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * w i := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  have hsym_sum : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * (w j - w i) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f i * (w i - w j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdouble : 2 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * (w j - w i) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * (f j - f i) * (w j - w i) := by
    calc 2 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * (w j - w i)
        = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f j * (w j - w i) +
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * f i * (w i - w j) := by
          conv_lhs => rw [two_mul]; arg 2; rw [hsym_sum]
      _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) * (f j - f i) * (w j - w i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [pow_succ, ← hdouble]
  ring

private lemma two_point_weight_sum_eq (k : ℕ) (a b : ℝ) :
    ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (a ^ i * b ^ (k - i) + a ^ (k - i) * b ^ i) =
      2 * (a + b) ^ k := by
  have h1 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (a ^ i * b ^ (k - i)) =
      (a + b) ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (a ^ (k - i) * b ^ i) =
      (a + b) ^ k := by
    rw [add_comm a b, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
        (a ^ i * b ^ (k - i) + a ^ (k - i) * b ^ i)
      = ∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℝ) * (a ^ i * b ^ (k - i)) +
          (Nat.choose k i : ℝ) * (a ^ (k - i) * b ^ i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (a ^ i * b ^ (k - i)) +
          ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * (a ^ (k - i) * b ^ i) :=
        Finset.sum_add_distrib
    _ = 2 * (a + b) ^ k := by rw [h1, h2]; ring

private lemma two_point_weight_antitone (k : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    AntitoneOn (fun j : ℕ ↦ a ^ j * b ^ (k - j) + a ^ (k - j) * b ^ j) (Set.Icc 0 (k / 2)) := by
  intro i hi j hj hij
  dsimp only
  have hi2 : 2 * i ≤ k := by have := hi.2; omega
  have hj2 : 2 * j ≤ k := by have := hj.2; omega
  have hfact : (a ^ i * b ^ (k - i) + a ^ (k - i) * b ^ i) -
      (a ^ j * b ^ (k - j) + a ^ (k - j) * b ^ j) =
      (a * b) ^ i * (a ^ (j - i) - b ^ (j - i)) * (a ^ (k - i - j) - b ^ (k - i - j)) := by
    have hki : k - i = (j - i) + (k - j) := by omega
    have hkj : k - j = (k - i - j) + i := by omega
    have hj_eq : j = i + (j - i) := by omega
    have hki2 : k - i = i + (j - i) + (k - i - j) := by omega
    calc (a ^ i * b ^ (k - i) + a ^ (k - i) * b ^ i) -
          (a ^ j * b ^ (k - j) + a ^ (k - j) * b ^ j)
        = a ^ i * (b ^ (j - i) * b ^ (k - j)) + (a ^ (j - i) * a ^ (k - j)) * b ^ i -
            ((a ^ i * a ^ (j - i)) * b ^ (k - j) + a ^ (k - j) * (b ^ i * b ^ (j - i))) := by
          conv_lhs =>
            arg 1; arg 1; arg 2; rw [hki, pow_add]
          conv_lhs =>
            arg 1; arg 2; arg 1; rw [hki, pow_add]
          conv_lhs =>
            arg 2; arg 1; arg 1; rw [hj_eq, pow_add]
          conv_lhs =>
            arg 2; arg 2; arg 2; rw [hj_eq, pow_add]
      _ = (a * b) ^ i * (a ^ (j - i) - b ^ (j - i)) *
            (a ^ (k - j - i) - b ^ (k - j - i)) := by
          have h1 : a ^ (k - j) = a ^ i * a ^ (k - j - i) := by
            rw [← pow_add]; congr 1; omega
          have h2 : b ^ (k - j) = b ^ i * b ^ (k - j - i) := by
            rw [← pow_add]; congr 1; omega
          rw [h1, h2, mul_pow]
          ring
      _ = (a * b) ^ i * (a ^ (j - i) - b ^ (j - i)) *
            (a ^ (k - i - j) - b ^ (k - i - j)) := by
          have hsub : k - j - i = k - i - j := by omega
          rw [hsub]
  rw [← sub_nonneg, hfact]
  have ha : 0 ≤ a := hb.trans hab
  refine mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ha hb) _) ?_) ?_
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hb hab _)
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hb hab _)

private lemma multSum_twoPoint_step {d q : ℕ} {F : (Fin q → ℕ) → ℝ}
    (hF_perm : ∀ (n : Fin q → ℕ) (σ : Equiv.Perm (Fin q)), F (n ∘ σ) = F n)
    (hF_two : ∀ {i₁ i₂ : Fin q}, i₁ ≠ i₂ → ∀ (r : Fin q → ℕ) (k : ℕ),
      r i₁ = 0 → r i₂ = 0 → k + ∑ i : Fin q, r i = d →
      AntitoneOn (fun j ↦ F (twoCoord i₁ i₂ r k j)) (Set.Icc 0 (k / 2)))
    {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂) {w : Fin q → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_le : w i₂ ≤ w i₁) :
    let wbar : Fin q → ℝ :=
      Function.update (Function.update w i₁ ((w i₁ + w i₂) / 2)) i₂ ((w i₁ + w i₂) / 2)
    multSum d q F wbar ≤ multSum d q F w ∧
      ((2 ≤ d → w i₂ < w i₁ →
        F (twoCoord i₁ i₂ 0 d 1) < F (twoCoord i₁ i₂ 0 d 0) →
        multSum d q F wbar < multSum d q F w)) := by
  intro wbar
  let R : Finset (Fin q → ℕ) := (multiplicityVectors d q).image (dropTwo i₁ i₂)
  have hmaps : Set.MapsTo (dropTwo i₁ i₂) (multiplicityVectors d q : Set (Fin q → ℕ)) R :=
    fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)
  have hdecomp : ∀ (v : Fin q → ℝ),
      multSum d q F v = ∑ r ∈ R,
        let k := d - ∑ i : Fin q, r i
        let C := (d ! : ℝ) / ((k ! : ℝ) *
            ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((r i)! : ℝ)) *
            ∏ i ∈ (Finset.univ.erase i₁).erase i₂, v i ^ r i
        (C / 2) * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (v i₁ ^ j * v i₂ ^ (k - j) + v i₁ ^ (k - j) * v i₂ ^ j) *
            F (twoCoord i₁ i₂ r k j) := by
    intro v
    rw [multSum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hr
    set r₀ := dropTwo i₁ i₂ n₀
    have hr1 : r₀ i₁ = 0 := dropTwo_apply_left i₁ i₂ n₀
    have hr2 : r₀ i₂ = 0 := dropTwo_apply_right i₁ i₂ n₀
    have hrsum_le : ∑ i : Fin q, r₀ i ≤ d := sum_dropTwo_le i₁ i₂ hn₀
    set k := d - ∑ i : Fin q, r₀ i
    have hk_eq : k + ∑ i : Fin q, r₀ i = d := Nat.sub_add_cancel hrsum_le
    have hfilt : (multiplicityVectors d q).filter (fun n ↦ dropTwo i₁ i₂ n = r₀) =
        (Finset.range (k + 1)).image (twoCoord i₁ i₂ r₀ k) := by
      ext n
      simp only [Finset.mem_filter, mem_multiplicityVectors_iff, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨hnsum, hndrop⟩
        have hni1_le : n i₁ ≤ k := by
          have hsub : ∑ i : Fin q, r₀ i + n i₁ ≤ ∑ i : Fin q, n i := by
            rw [← hndrop]
            have hle_sum : ∑ i ∈ Finset.univ.erase i₁, dropTwo i₁ i₂ n i ≤
                ∑ i ∈ Finset.univ.erase i₁, n i := Finset.sum_le_sum fun i _ ↦ by
              dsimp only [dropTwo]; split_ifs <;> omega
            rw [← Finset.add_sum_erase Finset.univ (dropTwo i₁ i₂ n) (Finset.mem_univ i₁),
              ← Finset.add_sum_erase Finset.univ n (Finset.mem_univ i₁),
              dropTwo_apply_left, zero_add]
            omega
          omega
        refine ⟨n i₁, Nat.lt_succ_of_le hni1_le, ?_⟩
        ext i
        by_cases hi1 : i = i₁
        · subst hi1; simp [twoCoord]
        · by_cases hi2 : i = i₂
          · have hn_eq : ∑ l : Fin q, n l = n i₁ + n i₂ + ∑ l : Fin q, r₀ l := by
              rw [← Finset.add_sum_erase Finset.univ n (Finset.mem_univ i₁),
                ← Finset.add_sum_erase _ n (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩),
                ← Finset.add_sum_erase Finset.univ r₀ (Finset.mem_univ i₁),
                ← Finset.add_sum_erase _ r₀ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩),
                hr1, hr2]
              have hrest : ∑ l ∈ (Finset.univ.erase i₁).erase i₂, n l =
                  ∑ l ∈ (Finset.univ.erase i₁).erase i₂, r₀ l := by
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hl1 : l ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                have hl2 : l ≠ i₂ := (Finset.mem_erase.mp hl).1
                rw [← hndrop]
                simp [dropTwo, hl1, hl2]
              omega
            rw [hi2]
            simp only [twoCoord, ite_eq_right hij.symm, ite_true]
            omega
          · have hdrop_i := congrFun hndrop i
            simp only [dropTwo, hi1, hi2, or_self, ite_false] at hdrop_i
            simp [twoCoord, hi1, hi2, hdrop_i]
      · rintro ⟨j, hj, rfl⟩
        have hj' : j ≤ k := Nat.lt_succ_iff.mp hj
        refine ⟨(twoCoord_sum hij hr1 hr2 hj').trans hk_eq, ?_⟩
        ext i
        by_cases hi1 : i = i₁
        · subst hi1; simp [dropTwo, hr1]
        · by_cases hi2 : i = i₂
          · subst hi2; simp [dropTwo, hr2]
          · simp [dropTwo, twoCoord, hi1, hi2]
    have hinj : Set.InjOn (twoCoord i₁ i₂ r₀ k) (Finset.range (k + 1) : Set ℕ) := by
      intro a _ b _ hab
      have := congrFun hab i₁
      simpa [twoCoord] using this
    rw [hfilt, Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    set C := (d ! : ℝ) / ((k ! : ℝ) * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((r₀ i)! : ℝ)) *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, v i ^ r₀ i
    have hsum1 : ∑ j ∈ Finset.range (k + 1),
        (Nat.multinomial Finset.univ (twoCoord i₁ i₂ r₀ k j) : ℝ) *
          (∏ i : Fin q, v i ^ twoCoord i₁ i₂ r₀ k j i) * F (twoCoord i₁ i₂ r₀ k j) =
        C * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (v i₁ ^ j * v i₂ ^ (k - j)) * F (twoCoord i₁ i₂ r₀ k j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [twoCoord_multinomial_mul_pow hij hr1 hr2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        hk_eq v]
      ring
    have hsum2 : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (v i₁ ^ j * v i₂ ^ (k - j)) * F (twoCoord i₁ i₂ r₀ k j) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (v i₁ ^ (k - j) * v i₂ ^ j) * F (twoCoord i₁ i₂ r₀ k j) := by
      rw [← Finset.sum_range_reflect (fun j ↦ (Nat.choose k j : ℝ) * (v i₁ ^ (k - j) * v i₂ ^ j) *
        F (twoCoord i₁ i₂ r₀ k j)) (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsucc : k + 1 - 1 - j = k - j := by omega
      rw [hsucc, Nat.choose_symm hj', Nat.sub_sub_self hj', twoCoord_reflect hij hr1 hr2 hj',
        hF_perm]
    rw [hsum1]
    have havg : C * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (v i₁ ^ j * v i₂ ^ (k - j)) * F (twoCoord i₁ i₂ r₀ k j) =
        (C / 2) * (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (v i₁ ^ j * v i₂ ^ (k - j)) * F (twoCoord i₁ i₂ r₀ k j) +
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * (v i₁ ^ (k - j) * v i₂ ^ j) * F (twoCoord i₁ i₂ r₀ k j)) := by
      rw [← hsum2]; ring
    rw [havg, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hwbar1 : wbar i₁ = (w i₁ + w i₂) / 2 := by
    dsimp only [wbar]; rw [Function.update_of_ne hij, Function.update_self]
  have hwbar2 : wbar i₂ = (w i₁ + w i₂) / 2 := by
    dsimp only [wbar]; rw [Function.update_self]
  have hwbar_rest : ∀ i ∈ (Finset.univ.erase i₁).erase i₂, wbar i = w i := fun i hi ↦ by
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    dsimp only [wbar]
    rw [Function.update_of_ne hi2, Function.update_of_ne hi1]
  have hdiff : multSum d q F w - multSum d q F wbar =
      ∑ r ∈ R,
        let k := d - ∑ i : Fin q, r i
        let C := (d ! : ℝ) / ((k ! : ℝ) *
            ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((r i)! : ℝ)) *
            ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i ^ r i
        (C / 2) * ((2 : ℝ)⁻¹ ^ (k + 1) *
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) *
              (F (twoCoord i₁ i₂ r k j) - F (twoCoord i₁ i₂ r k i)) *
              ((w i₁ ^ j * w i₂ ^ (k - j) + w i₁ ^ (k - j) * w i₂ ^ j) -
                (w i₁ ^ i * w i₂ ^ (k - i) + w i₁ ^ (k - i) * w i₂ ^ i))) := by
    rw [hdecomp w, hdecomp wbar, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hr
    set r₀ := dropTwo i₁ i₂ n₀
    set k := d - ∑ i : Fin q, r₀ i
    have hprod_eq : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, wbar i ^ r₀ i =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i ^ r₀ i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hwbar_rest i hi]
    rw [hprod_eq]
    have hwbar_term : ∀ j : ℕ, j ≤ k →
        wbar i₁ ^ j * wbar i₂ ^ (k - j) + wbar i₁ ^ (k - j) * wbar i₂ ^ j =
          (2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
            (w i₁ ^ i * w i₂ ^ (k - i) + w i₁ ^ (k - i) * w i₂ ^ i) := fun j hj ↦ by
      rw [hwbar1, hwbar2, ← pow_add, Nat.add_sub_cancel' hj, ← pow_add, Nat.sub_add_cancel hj,
        two_point_weight_sum_eq k (w i₁) (w i₂)]
      have hdiv : ((w i₁ + w i₂) / 2) ^ k = (2 : ℝ)⁻¹ ^ k * (w i₁ + w i₂) ^ k := by
        rw [div_eq_mul_inv, mul_comm, mul_pow]
      rw [hdiv]; ring
    have hsum_bar : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (wbar i₁ ^ j * wbar i₂ ^ (k - j) +
          wbar i₁ ^ (k - j) * wbar i₂ ^ j) * F (twoCoord i₁ i₂ r₀ k j) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) *
          ((2 : ℝ)⁻¹ ^ k * ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
            (w i₁ ^ i * w i₂ ^ (k - i) + w i₁ ^ (k - i) * w i₂ ^ i)) *
          F (twoCoord i₁ i₂ r₀ k j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hwbar_term j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    dsimp only
    rw [hsum_bar, ← mul_sub]
    congr 1
    exact two_point_inner_identity k
      (fun j ↦ F (twoCoord i₁ i₂ r₀ k j))
      (fun j ↦ w i₁ ^ j * w i₂ ^ (k - j) + w i₁ ^ (k - j) * w i₂ ^ j)
  have hterm_nonneg : ∀ r ∈ R, 0 ≤
      let k := d - ∑ i : Fin q, r i
      let C := (d ! : ℝ) / ((k ! : ℝ) *
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((r i)! : ℝ)) *
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i ^ r i
      (C / 2) * ((2 : ℝ)⁻¹ ^ (k + 1) *
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Nat.choose k j : ℝ) *
            (F (twoCoord i₁ i₂ r k j) - F (twoCoord i₁ i₂ r k i)) *
            ((w i₁ ^ j * w i₂ ^ (k - j) + w i₁ ^ (k - j) * w i₂ ^ j) -
              (w i₁ ^ i * w i₂ ^ (k - i) + w i₁ ^ (k - i) * w i₂ ^ i))) := by
    intro r hr
    obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hr
    set r₀ := dropTwo i₁ i₂ n₀
    set k := d - ∑ i : Fin q, r₀ i
    have hr1 : r₀ i₁ = 0 := dropTwo_apply_left i₁ i₂ n₀
    have hr2 : r₀ i₂ = 0 := dropTwo_apply_right i₁ i₂ n₀
    have hk_eq : k + ∑ i : Fin q, r₀ i = d := Nat.sub_add_cancel (sum_dropTwo_le i₁ i₂ hn₀)
    have hC_nonneg : 0 ≤ (d ! : ℝ) / ((k ! : ℝ) *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, ((r₀ i)! : ℝ)) *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w i ^ r₀ i :=
      mul_nonneg (div_nonneg (by positivity) (by positivity))
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw_nonneg i) _)
    refine mul_nonneg (by linarith) (mul_nonneg (by positivity) ?_)
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let i' := min i (k - i)
    let j' := min j (k - j)
    have hi'_mem : i' ∈ Set.Icc 0 (k / 2) := ⟨Nat.zero_le _, by omega⟩
    have hj'_mem : j' ∈ Set.Icc 0 (k / 2) := ⟨Nat.zero_le _, by omega⟩
    have hFi : F (twoCoord i₁ i₂ r₀ k i) = F (twoCoord i₁ i₂ r₀ k i') := by
      rcases le_total i (k - i) with h | h
      · simp [i', min_eq_left h]
      · simp only [i', min_eq_right h]
        rw [twoCoord_reflect hij hr1 hr2 hi_le, hF_perm]
    have hFj : F (twoCoord i₁ i₂ r₀ k j) = F (twoCoord i₁ i₂ r₀ k j') := by
      rcases le_total j (k - j) with h | h
      · simp [j', min_eq_left h]
      · simp only [j', min_eq_right h]
        rw [twoCoord_reflect hij hr1 hr2 hj_le, hF_perm]
    have hwi : w i₁ ^ i * w i₂ ^ (k - i) + w i₁ ^ (k - i) * w i₂ ^ i =
        w i₁ ^ i' * w i₂ ^ (k - i') + w i₁ ^ (k - i') * w i₂ ^ i' := by
      rcases le_total i (k - i) with h | h
      · simp [i', min_eq_left h]
      · simp [i', min_eq_right h, Nat.sub_sub_self hi_le, add_comm]
    have hwj : w i₁ ^ j * w i₂ ^ (k - j) + w i₁ ^ (k - j) * w i₂ ^ j =
        w i₁ ^ j' * w i₂ ^ (k - j') + w i₁ ^ (k - j') * w i₂ ^ j' := by
      rcases le_total j (k - j) with h | h
      · simp [j', min_eq_left h]
      · simp [j', min_eq_right h, Nat.sub_sub_self hj_le, add_comm]
    rw [hFi, hFj, hwi, hwj]
    have hF_anti := hF_two hij r₀ k hr1 hr2 hk_eq
    have hw_anti := two_point_weight_antitone k (hw_nonneg i₂) hw_le
    have hprod_nonneg : 0 ≤ (F (twoCoord i₁ i₂ r₀ k j') - F (twoCoord i₁ i₂ r₀ k i')) *
        ((w i₁ ^ j' * w i₂ ^ (k - j') + w i₁ ^ (k - j') * w i₂ ^ j') -
          (w i₁ ^ i' * w i₂ ^ (k - i') + w i₁ ^ (k - i') * w i₂ ^ i')) := by
      rcases le_total i' j' with hij' | hji'
      · have h1 := sub_nonpos.mpr (hF_anti hi'_mem hj'_mem hij')
        have h2 := sub_nonpos.mpr (hw_anti hi'_mem hj'_mem hij')
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 := sub_nonneg.mpr (hF_anti hj'_mem hi'_mem hji')
        have h2 := sub_nonneg.mpr (hw_anti hj'_mem hi'_mem hji')
        exact mul_nonneg h1 h2
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hprod_nonneg
  refine ⟨sub_nonneg.mp (hdiff ▸ Finset.sum_nonneg hterm_nonneg), fun hd hw_lt hF_lt ↦ ?_⟩
  rw [← sub_pos, hdiff]
  have h0_mem : (0 : Fin q → ℕ) ∈ R := by
    refine Finset.mem_image.mpr ⟨twoCoord i₁ i₂ 0 d 0, ?_, ?_⟩
    · rw [mem_multiplicityVectors_iff, twoCoord_sum hij rfl rfl (Nat.zero_le d)]; simp
    · ext i; by_cases hi1 : i = i₁ <;> by_cases hi2 : i = i₂ <;> simp [dropTwo, twoCoord, hi1, hi2]
  refine Finset.sum_pos' hterm_nonneg ⟨0, h0_mem, ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.sub_zero, Nat.factorial_zero,
    Nat.cast_one, Finset.prod_const_one, mul_one, pow_zero]
  refine mul_pos ?_ (mul_pos (by positivity) ?_)
  · positivity
  · have hpair_nonneg : ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (d + 1),
        0 ≤ (Nat.choose d i : ℝ) * (Nat.choose d j : ℝ) *
          (F (twoCoord i₁ i₂ 0 d j) - F (twoCoord i₁ i₂ 0 d i)) *
          ((w i₁ ^ j * w i₂ ^ (d - j) + w i₁ ^ (d - j) * w i₂ ^ j) -
            (w i₁ ^ i * w i₂ ^ (d - i) + w i₁ ^ (d - i) * w i₂ ^ i)) := by
      intro i hi j hj
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let i' := min i (d - i)
      let j' := min j (d - j)
      have hi'_mem : i' ∈ Set.Icc 0 (d / 2) := ⟨Nat.zero_le _, by omega⟩
      have hj'_mem : j' ∈ Set.Icc 0 (d / 2) := ⟨Nat.zero_le _, by omega⟩
      have hFi : F (twoCoord i₁ i₂ 0 d i) = F (twoCoord i₁ i₂ 0 d i') := by
        rcases le_total i (d - i) with h | h
        · simp [i', min_eq_left h]
        · simp only [i', min_eq_right h]; rw [twoCoord_reflect hij rfl rfl hi_le, hF_perm]
      have hFj : F (twoCoord i₁ i₂ 0 d j) = F (twoCoord i₁ i₂ 0 d j') := by
        rcases le_total j (d - j) with h | h
        · simp [j', min_eq_left h]
        · simp only [j', min_eq_right h]; rw [twoCoord_reflect hij rfl rfl hj_le, hF_perm]
      have hwi : w i₁ ^ i * w i₂ ^ (d - i) + w i₁ ^ (d - i) * w i₂ ^ i =
          w i₁ ^ i' * w i₂ ^ (d - i') + w i₁ ^ (d - i') * w i₂ ^ i' := by
        rcases le_total i (d - i) with h | h
        · simp [i', min_eq_left h]
        · simp [i', min_eq_right h, Nat.sub_sub_self hi_le, add_comm]
      have hwj : w i₁ ^ j * w i₂ ^ (d - j) + w i₁ ^ (d - j) * w i₂ ^ j =
          w i₁ ^ j' * w i₂ ^ (d - j') + w i₁ ^ (d - j') * w i₂ ^ j' := by
        rcases le_total j (d - j) with h | h
        · simp [j', min_eq_left h]
        · simp [j', min_eq_right h, Nat.sub_sub_self hj_le, add_comm]
      rw [hFi, hFj, hwi, hwj]
      have hF_anti := hF_two hij 0 d rfl rfl (by simp)
      have hw_anti := two_point_weight_antitone d (hw_nonneg i₂) hw_le
      rw [mul_assoc]
      refine mul_nonneg (by positivity) ?_
      rcases le_total i' j' with hij' | hji'
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hF_anti hi'_mem hj'_mem hij'))
          (sub_nonpos.mpr (hw_anti hi'_mem hj'_mem hij'))
      · exact mul_nonneg (sub_nonneg.mpr (hF_anti hj'_mem hi'_mem hji'))
          (sub_nonneg.mpr (hw_anti hj'_mem hi'_mem hji'))
    refine Finset.sum_pos' (fun i hi ↦ Finset.sum_nonneg (hpair_nonneg i hi))
      ⟨0, Finset.mem_range.mpr (by omega),
        Finset.sum_pos' (hpair_nonneg 0 (Finset.mem_range.mpr (by omega)))
          ⟨1, Finset.mem_range.mpr (by omega), ?_⟩⟩
    have hw01 : (w i₁ ^ 1 * w i₂ ^ (d - 1) + w i₁ ^ (d - 1) * w i₂ ^ 1) <
        (w i₁ ^ 0 * w i₂ ^ (d - 0) + w i₁ ^ (d - 0) * w i₂ ^ 0) := by
      have hfact : (w i₁ ^ 0 * w i₂ ^ d + w i₁ ^ d * w i₂ ^ 0) -
          (w i₁ ^ 1 * w i₂ ^ (d - 1) + w i₁ ^ (d - 1) * w i₂ ^ 1) =
          (w i₁ - w i₂) * (w i₁ ^ (d - 1) - w i₂ ^ (d - 1)) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => arg 1; arg 1; arg 2; rw [hd1, pow_succ]
        conv_lhs => arg 1; arg 2; arg 1; rw [hd1, pow_succ]
        ring
      rw [Nat.sub_zero, ← sub_pos, hfact]
      exact mul_pos (sub_pos.mpr hw_lt)
        (sub_pos.mpr (pow_lt_pow_left₀ hw_lt (hw_nonneg i₂) (by omega)))
    have hch1 : (0 : ℝ) < Nat.choose d 1 := by
      exact_mod_cast Nat.choose_pos (by omega : 1 ≤ d)
    have hch0 : (0 : ℝ) < Nat.choose d 0 := by simp
    have hc_pos : (0 : ℝ) < (Nat.choose d 0 : ℝ) * (Nat.choose d 1 : ℝ) := by positivity
    rw [mul_assoc]
    exact mul_pos hc_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hF_lt) (sub_neg.mpr hw01))

private lemma multSum_continuous (d q : ℕ) (F : (Fin q → ℕ) → ℝ) :
    Continuous (multSum d q F) := by
  unfold multSum
  fun_prop

private lemma multSum_uniform_le {d q : ℕ} [NeZero q] {F : (Fin q → ℕ) → ℝ}
    (hF_perm : ∀ (n : Fin q → ℕ) (σ : Equiv.Perm (Fin q)), F (n ∘ σ) = F n)
    (hF_two : ∀ {i₁ i₂ : Fin q}, i₁ ≠ i₂ → ∀ (r : Fin q → ℕ) (k : ℕ),
      r i₁ = 0 → r i₂ = 0 → k + ∑ i : Fin q, r i = d →
      AntitoneOn (fun j ↦ F (twoCoord i₁ i₂ r k j)) (Set.Icc 0 (k / 2)))
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) :
    multSum d q F (fun i ↦ ((uniformSimplex q).weights i : ℝ)) ≤
      multSum d q F (fun i ↦ (θ.weights i : ℝ)) := by
  let Δ : Set (Fin q → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin q → ℝ | ∀ i, 0 ≤ w i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin q → ℝ | ∑ i : Fin q, w i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : Fin q ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin q, w j :=
      Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
    linarith [hw.2]
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let wθ : Fin q → ℝ := fun i ↦ (θ.weights i : ℝ)
  have hwθ_mem : wθ ∈ Δ :=
    ⟨fun i ↦ (θ.weights i).coe_nonneg, by
      simpa [wθ] using (by exact_mod_cast θ.total_of_fintype : ∑ i : Fin q, (θ.weights i : ℝ) = 1)⟩
  let K : Set (Fin q → ℝ) := Δ ∩ {w | multSum d q F w ≤ multSum d q F wθ}
  have hK_closed : IsClosed K :=
    hΔ_closed.inter (isClosed_le (multSum_continuous d q F) continuous_const)
  have hK_compact : IsCompact K := hΔ_compact.of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_ne : K.Nonempty := ⟨wθ, hwθ_mem, show multSum d q F wθ ≤ multSum d q F wθ from le_rfl⟩
  let Φ : (Fin q → ℝ) → ℝ := fun w ↦ ∑ i : Fin q, (w i) ^ 2
  have hΦ_cont : Continuous Φ := by fun_prop
  obtain ⟨wstar, hwstar_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont.continuousOn
  have hwstar_const : ∀ i₁ i₂ : Fin q, wstar i₁ = wstar i₂ := by
    have hcontra : ∀ {a b : Fin q}, a ≠ b → wstar b < wstar a → False := by
      intro a b hab hlt
      let wbar :=
        Function.update (Function.update wstar a ((wstar a + wstar b) / 2)) b
          ((wstar a + wstar b) / 2)
      have hstep := (multSum_twoPoint_step hF_perm hF_two hab hwstar_K.1.1 hlt.le).1
      have hwbar_Δ : wbar ∈ Δ := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only [wbar]
          by_cases hib : i = b
          · subst hib; rw [Function.update_self]; linarith [hwstar_K.1.1 a, hwstar_K.1.1 i]
          · rw [Function.update_of_ne hib]
            by_cases hia : i = a
            · subst hia; rw [Function.update_self]; linarith [hwstar_K.1.1 i, hwstar_K.1.1 b]
            · rw [Function.update_of_ne hia]; exact hwstar_K.1.1 i
        · have hsum_eq : ∑ i : Fin q, wbar i = ∑ i : Fin q, wstar i := by
            rw [← Finset.add_sum_erase Finset.univ wbar (Finset.mem_univ a),
              ← Finset.add_sum_erase _ wbar (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
              ← Finset.add_sum_erase Finset.univ wstar (Finset.mem_univ a),
              ← Finset.add_sum_erase _ wstar (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
            have h1 : wbar a = (wstar a + wstar b) / 2 := by
              dsimp only [wbar]; rw [Function.update_of_ne hab, Function.update_self]
            have h2 : wbar b = (wstar a + wstar b) / 2 := by
              dsimp only [wbar]; rw [Function.update_self]
            have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, wbar i =
                ∑ i ∈ (Finset.univ.erase a).erase b, wstar i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hib : i ≠ b := (Finset.mem_erase.mp hi).1
              dsimp only [wbar]; rw [Function.update_of_ne hib, Function.update_of_ne hia]
            rw [h1, h2, hrest]; ring
          exact hsum_eq.trans hwstar_K.1.2
      have hwbar_K : wbar ∈ K := ⟨hwbar_Δ, hstep.trans hwstar_K.2⟩
      have hΦ_lt : Φ wbar < Φ wstar := by
        have hdiff_Φ : Φ wstar - Φ wbar = (wstar a - wstar b) ^ 2 / 2 := by
          dsimp only [Φ]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ wstar i ^ 2) (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun i ↦ wstar i ^ 2)
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ wbar i ^ 2) (Finset.mem_univ a),
            ← Finset.add_sum_erase _ (fun i ↦ wbar i ^ 2)
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have h1 : wbar a = (wstar a + wstar b) / 2 := by
            dsimp only [wbar]; rw [Function.update_of_ne hab, Function.update_self]
          have h2 : wbar b = (wstar a + wstar b) / 2 := by
            dsimp only [wbar]; rw [Function.update_self]
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, wbar i ^ 2 =
              ∑ i ∈ (Finset.univ.erase a).erase b, wstar i ^ 2 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            dsimp only [wbar]; rw [Function.update_of_ne hib, Function.update_of_ne hia]
          rw [h1, h2, hrest]; ring
        have hsq : 0 < (wstar a - wstar b) ^ 2 / 2 := by
          have : wstar a - wstar b ≠ 0 := sub_ne_zero.mpr hlt.ne'
          positivity
        linarith
      exact (not_lt.mpr (hmin hwbar_K)) hΦ_lt
    intro i₁ i₂
    by_contra hne
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg wstar h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra hi_ne.symm hlt
    · exact hcontra hi_ne hgt
  have hwstar_eq : wstar = fun i ↦ ((uniformSimplex q).weights i : ℝ) := by
    ext i
    have hsum1 : ∑ j : Fin q, wstar j = (q : ℝ) * wstar i := by
      calc ∑ j : Fin q, wstar j
          = ∑ _j : Fin q, wstar i := Finset.sum_congr rfl fun j _ ↦ hwstar_const j i
        _ = (q : ℝ) * wstar i := by simp
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h1 : (q : ℝ) * wstar i = 1 := hsum1.symm.trans hwstar_K.1.2
    have hwi : wstar i = (q : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using h1)
    simp [hwi]
  exact hwstar_eq ▸ hwstar_K.2

end TwoPointSymmetrization

section CorollaryFamily

private lemma avgMatchStat_twoCoord_antitone {d q : ℕ} {I : Set ℝ} {phi g : ℝ → ℝ}
    (hphi_mem : ∀ n ∈ multiplicityVectors d q, avgMatchStat phi n ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_anti : AntitoneOn g I)
    {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂) (r : Fin q → ℕ) (k : ℕ)
    (hr1 : r i₁ = 0) (hr2 : r i₂ = 0) (hk : k + ∑ i : Fin q, r i = d) :
    AntitoneOn (fun j ↦ g (avgMatchStat phi (twoCoord i₁ i₂ r k j))) (Set.Icc 0 (k / 2)) := by
  intro i hi j hj hij_le
  have hi_le : i ≤ k := by have := hi.2; omega
  have hj_le : j ≤ k := by have := hj.2; omega
  have hni_sum : ∑ l : Fin q, twoCoord i₁ i₂ r k i l = d :=
    (twoCoord_sum hij hr1 hr2 hi_le).trans hk
  have hnj_sum : ∑ l : Fin q, twoCoord i₁ i₂ r k j l = d :=
    (twoCoord_sum hij hr1 hr2 hj_le).trans hk
  have hni_mem := hphi_mem _ (mem_multiplicityVectors_iff.mpr hni_sum)
  have hnj_mem := hphi_mem _ (mem_multiplicityVectors_iff.mpr hnj_sum)
  have hj2 : 2 * j ≤ k := by have := hj.2; omega
  have hmaj := majorizedBy_twoCoord_of_le hij r hij_le hj2
  exact hg_anti hni_mem hnj_mem (avgMatchStat_le_of_majorizedBy hnj_sum hni_sum hmaj hphi_anti)

private lemma avgMatchStat_expectation_le_of_mem {d q : ℕ} [NeZero q]
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) {I : Set ℝ} {phi g : ℝ → ℝ}
    (hphi_mem : ∀ n ∈ multiplicityVectors d q, avgMatchStat phi n ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_anti : AntitoneOn g I) :
    ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d (uniformSimplex q) ≤
      ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d θ := by
  let F : (Fin q → ℕ) → ℝ := fun n ↦ g (avgMatchStat phi n)
  have hF_perm : ∀ (n : Fin q → ℕ) (σ : Equiv.Perm (Fin q)), F (n ∘ σ) = F n := fun n σ ↦ by
    simp [F, avgMatchStat_comp_perm]
  have hF_two : ∀ {i₁ i₂ : Fin q} (hij : i₁ ≠ i₂) (r : Fin q → ℕ) (k : ℕ),
      r i₁ = 0 → r i₂ = 0 → k + ∑ i : Fin q, r i = d →
      AntitoneOn (fun j ↦ F (twoCoord i₁ i₂ r k j)) (Set.Icc 0 (k / 2)) :=
    fun hij r k hr1 hr2 hk ↦
      avgMatchStat_twoCoord_antitone hphi_mem hphi_anti hg_anti hij r k hr1 hr2 hk
  rw [integral_multinomialMeasure_eq_multSum F (uniformSimplex q),
    integral_multinomialMeasure_eq_multSum F θ]
  exact multSum_uniform_le hF_perm hF_two θ

private lemma avgMatchStat_expectation_eq_uniform_iff_of_mem {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) {I : Set ℝ} {phi g : ℝ → ℝ}
    (hphi_mem : ∀ n ∈ multiplicityVectors d q, avgMatchStat phi n ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_strict : StrictAntiOn g I)
    (hphi_strict : phi 1 < phi (1 - 2 / (d : ℝ))) :
    ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d (uniformSimplex q) =
        ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d θ ↔
      θ = uniformSimplex q := by
  constructor
  · intro heq
    by_contra hne
    have hne_w : ∃ i₁ i₂ : Fin q, θ.weights i₂ < θ.weights i₁ := by
      by_contra hall
      push Not at hall
      have hconst : ∀ i j : Fin q, θ.weights i = θ.weights j :=
        fun i j ↦ le_antisymm (hall i j) (hall j i)
      apply hne
      ext i
      have hsum : ∑ j : Fin q, θ.weights j = (q : ℝ≥0) * θ.weights i := by
        calc ∑ j : Fin q, θ.weights j
            = ∑ _j : Fin q, θ.weights i := Finset.sum_congr rfl fun j _ ↦ hconst j i
          _ = (q : ℝ≥0) * θ.weights i := by simp
      have h1 : (q : ℝ≥0) * θ.weights i = 1 := hsum.symm.trans θ.total_of_fintype
      have hq0 : (q : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne q
      have hwi : θ.weights i = (q : ℝ≥0)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using h1)
      simp [hwi]
    obtain ⟨i₁, i₂, hw_lt⟩ := hne_w
    have hij : i₁ ≠ i₂ := fun h ↦ by subst h; exact lt_irrefl _ hw_lt
    let F : (Fin q → ℕ) → ℝ := fun n ↦ g (avgMatchStat phi n)
    have hF_perm : ∀ (n : Fin q → ℕ) (σ : Equiv.Perm (Fin q)), F (n ∘ σ) = F n := fun n σ ↦ by
      simp [F, avgMatchStat_comp_perm]
    have hF_two : ∀ {j₁ j₂ : Fin q} (hjj : j₁ ≠ j₂) (r : Fin q → ℕ) (k : ℕ),
        r j₁ = 0 → r j₂ = 0 → k + ∑ i : Fin q, r i = d →
        AntitoneOn (fun j ↦ F (twoCoord j₁ j₂ r k j)) (Set.Icc 0 (k / 2)) :=
      fun hjj r k hr1 hr2 hk ↦
        avgMatchStat_twoCoord_antitone hphi_mem hphi_anti hg_strict.antitoneOn hjj r k hr1 hr2 hk
    have hF_strict : F (twoCoord i₁ i₂ 0 d 1) < F (twoCoord i₁ i₂ 0 d 0) := by
      dsimp only [F]
      have h0_eq : twoCoord i₁ i₂ 0 d 0 = fun i ↦ if i = i₂ then d else 0 := by
        ext i; by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;>
          simp [twoCoord, h1, h2, hij, hij.symm]
      have h1_eq : twoCoord i₁ i₂ 0 d 1 =
          fun i ↦ if i = i₁ then 1 else if i = i₂ then d - 1 else 0 := by
        ext i; by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;>
          simp [twoCoord, h1, h2, hij.symm]
      have h0_mem : avgMatchStat phi (twoCoord i₁ i₂ 0 d 0) ∈ I := by
        refine hphi_mem _ (mem_multiplicityVectors_iff.mpr ?_)
        exact (twoCoord_sum hij rfl rfl (Nat.zero_le d)).trans (by simp)
      have h1_mem : avgMatchStat phi (twoCoord i₁ i₂ 0 d 1) ∈ I := by
        refine hphi_mem _ (mem_multiplicityVectors_iff.mpr ?_)
        exact (twoCoord_sum hij rfl rfl (by omega : 1 ≤ d)).trans (by simp)
      refine hg_strict h0_mem h1_mem ?_
      rw [h0_eq, h1_eq]
      exact avgMatchStat_twoPoint_strict hd hij hphi_strict
    have hw_nonneg : ∀ i : Fin q, 0 ≤ (θ.weights i : ℝ) := fun i ↦ (θ.weights i).coe_nonneg
    have hstep_lt :=
      (multSum_twoPoint_step hF_perm hF_two hij hw_nonneg hw_lt.le).2 hd hw_lt hF_strict
    let wbar : Fin q → ℝ :=
      Function.update (Function.update (fun i ↦ (θ.weights i : ℝ)) i₁
        (((θ.weights i₁ : ℝ) + (θ.weights i₂ : ℝ)) / 2)) i₂
        (((θ.weights i₁ : ℝ) + (θ.weights i₂ : ℝ)) / 2)
    let θbar : Convexity.StdSimplex ℝ≥0 (Fin q) :=
      { weights := Finsupp.equivFunOnFinite.symm fun i ↦
          if i = i₂ then (θ.weights i₁ + θ.weights i₂) / 2
          else if i = i₁ then (θ.weights i₁ + θ.weights i₂) / 2
          else θ.weights i
        nonneg := fun _ ↦ bot_le
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.coe_equivFunOnFinite_symm]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
              (if i = i₂ then (θ.weights i₁ + θ.weights i₂) / 2
               else if i = i₁ then (θ.weights i₁ + θ.weights i₂) / 2
               else θ.weights i) =
              ∑ i ∈ (Finset.univ.erase i₁).erase i₂, θ.weights i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
            simp [hi1, hi2]
          simp only [ite_eq_right hij, ite_true, hrest]
          have htot := θ.total_of_fintype
          rw [← Finset.add_sum_erase Finset.univ θ.weights (Finset.mem_univ i₁),
            ← Finset.add_sum_erase _ θ.weights
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₂⟩)] at htot
          have h2 : (θ.weights i₁ + θ.weights i₂) / 2 + (θ.weights i₁ + θ.weights i₂) / 2 =
              θ.weights i₁ + θ.weights i₂ := by
            apply NNReal.coe_injective; push_cast; ring
          rw [← add_assoc, h2, add_assoc]
          exact htot }
    have hwbar_eq : (fun i ↦ (θbar.weights i : ℝ)) = wbar := by
      ext i
      dsimp only [θbar, wbar]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      by_cases hi2 : i = i₂
      · subst hi2; rw [Function.update_self, ite_eq_left rfl]; push_cast; rfl
      · rw [Function.update_of_ne hi2, ite_eq_right hi2]
        by_cases hi1 : i = i₁
        · subst hi1; rw [Function.update_self, ite_eq_left rfl]; push_cast; rfl
        · rw [Function.update_of_ne hi1, ite_eq_right hi1]
    have hle_bar := multSum_uniform_le hF_perm hF_two θbar
    rw [hwbar_eq] at hle_bar
    rw [integral_multinomialMeasure_eq_multSum F (uniformSimplex q),
      integral_multinomialMeasure_eq_multSum F θ] at heq
    exact absurd (hle_bar.trans_lt hstep_lt) (fun hlt ↦ hlt.ne heq)
  · rintro rfl; rfl

/-- **Corollary `cor:family` (Gonçalves), multinomial-law form**:
For `φ : [0, 1] → I` and `g : I → ℝ` nonincreasing on an interval `I ⊂ ℝ`, the uniform
distribution minimizes `𝔼_θ[g(A_φ(n(T)))]`. -/
theorem expectation_avgMatchStat_le_uniform {d q : ℕ} [NeZero q]
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) {I : Set ℝ} (hI : Convex ℝ I) {phi g : ℝ → ℝ}
    (hphi_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_anti : AntitoneOn g I) :
    ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d (uniformSimplex q) ≤
      ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d θ :=
  avgMatchStat_expectation_le_of_mem θ (fun n _ ↦ avgMatchStat_mem_convex hI hphi_mem n)
    hphi_anti hg_anti

/-- **Corollary `cor:family` (Gonçalves), equality case (multinomial-law form)**:
When `d ≥ 2`, `g` is strictly decreasing on `I`, and `φ(1 - 2 / d) > φ(1)`, equality holds iff
`θ = uniformSimplex q`. -/
theorem expectation_avgMatchStat_eq_uniform_iff {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) {I : Set ℝ} (hI : Convex ℝ I) {phi g : ℝ → ℝ}
    (hphi_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_strict : StrictAntiOn g I)
    (hphi_strict : phi 1 < phi (1 - 2 / (d : ℝ))) :
    ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d (uniformSimplex q) =
        ∫ n, g (avgMatchStat phi n) ∂multinomialMeasure d θ ↔
      θ = uniformSimplex q :=
  avgMatchStat_expectation_eq_uniform_iff_of_mem hd θ
    (fun n _ ↦ avgMatchStat_mem_convex hI hphi_mem n) hphi_anti hg_strict hphi_strict

private lemma pi_categoricalMeasure_integral_eq {d q : ℕ}
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) (F : (Fin q → ℕ) → ℝ) :
    ∫ T : Fin d → Fin q, F (sampleMultiplicity T) ∂(Measure.pi fun _ : Fin d ↦
        categoricalMeasure θ) =
      ∫ n, F n ∂multinomialMeasure d θ := by
  have hlaw : HasLaw (fun T : Fin d → Fin q ↦ sampleMultiplicity T) (multinomialMeasure d θ)
      (Measure.pi fun _ : Fin d ↦ categoricalMeasure θ) :=
    ⟨(measurable_of_countable _).aemeasurable, by
      change Measure.map (fun T : Fin d → Fin q ↦ fun i ↦ #{j : Fin d | T j = i}) _ = _
      simpa only [Fintype.card_fin] using map_card_filter_pi_categoricalMeasure (J := Fin d) θ⟩
  exact hlaw.integral_comp (measurable_of_countable F).aestronglyMeasurable

private lemma iIndepFun_integral_sampleMultiplicity_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d q : ℕ} {θ : Convexity.StdSimplex ℝ≥0 (Fin q)} {T : Fin d → Ω → Fin q}
    (hind : iIndepFun T P) (hT : ∀ j, HasLaw (T j) (categoricalMeasure θ) P)
    (F : (Fin q → ℕ) → ℝ) :
    ∫ ω, F (sampleMultiplicity fun j ↦ T j ω) ∂P = ∫ n, F n ∂multinomialMeasure d θ := by
  have hlaw : HasLaw (fun ω ↦ sampleMultiplicity fun j ↦ T j ω) (multinomialMeasure d θ) P := by
    change HasLaw (fun ω i ↦ #{j : Fin d | T j ω = i}) (multinomialMeasure d θ) P
    simpa only [Finset.card_univ, Fintype.card_fin] using
      hind.hasLaw_card_filter_multinomialMeasure hT Finset.univ
  exact hlaw.integral_comp (measurable_of_countable F).aestronglyMeasurable

/-- **Corollary `cor:family` (Gonçalves), canonical product-law form**:
For an independent sample under `Measure.pi (fun _ : Fin d ↦ categoricalMeasure θ)`,
`𝔼_{θ₀}[g(A_φ(n(T)))] ≤ 𝔼_θ[g(A_φ(n(T)))]`. -/
theorem pi_categoricalMeasure_integral_avgMatchStat_le {d q : ℕ} [NeZero q]
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) {I : Set ℝ} (hI : Convex ℝ I) {phi g : ℝ → ℝ}
    (hphi_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_anti : AntitoneOn g I) :
    ∫ T : Fin d → Fin q, g (avgMatchStat phi (sampleMultiplicity T))
        ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure (uniformSimplex q)) ≤
      ∫ T : Fin d → Fin q, g (avgMatchStat phi (sampleMultiplicity T))
        ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure θ) := by
  rw [pi_categoricalMeasure_integral_eq (uniformSimplex q) (fun n ↦ g (avgMatchStat phi n)),
    pi_categoricalMeasure_integral_eq θ (fun n ↦ g (avgMatchStat phi n))]
  exact expectation_avgMatchStat_le_uniform θ hI hphi_mem hphi_anti hg_anti

/-- **Corollary `cor:family` (Gonçalves), equality case on canonical product law**. -/
theorem pi_categoricalMeasure_integral_avgMatchStat_eq_iff {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) {I : Set ℝ} (hI : Convex ℝ I) {phi g : ℝ → ℝ}
    (hphi_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_strict : StrictAntiOn g I)
    (hphi_strict : phi 1 < phi (1 - 2 / (d : ℝ))) :
    ∫ T : Fin d → Fin q, g (avgMatchStat phi (sampleMultiplicity T))
          ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure (uniformSimplex q)) =
        ∫ T : Fin d → Fin q, g (avgMatchStat phi (sampleMultiplicity T))
          ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure θ) ↔
      θ = uniformSimplex q := by
  rw [pi_categoricalMeasure_integral_eq (uniformSimplex q) (fun n ↦ g (avgMatchStat phi n)),
    pi_categoricalMeasure_integral_eq θ (fun n ↦ g (avgMatchStat phi n))]
  exact expectation_avgMatchStat_eq_uniform_iff hd θ hI hphi_mem hphi_anti hg_strict hphi_strict

/-- **Corollary `cor:family` (Gonçalves), general i.i.d. sample form**. -/
theorem iIndepFun_integral_avgMatchStat_le {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {d q : ℕ} [NeZero q]
    {θ : Convexity.StdSimplex ℝ≥0 (Fin q)} {T : Fin d → Ω → Fin q} {T₀ : Fin d → Ω₀ → Fin q}
    (hind : iIndepFun T P) (hT : ∀ j, HasLaw (T j) (categoricalMeasure θ) P)
    (hind₀ : iIndepFun T₀ P₀)
    (hT₀ : ∀ j, HasLaw (T₀ j) (categoricalMeasure (uniformSimplex q)) P₀)
    {I : Set ℝ} (hI : Convex ℝ I) {phi g : ℝ → ℝ}
    (hphi_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_anti : AntitoneOn g I) :
    ∫ ω, g (avgMatchStat phi (sampleMultiplicity fun j ↦ T₀ j ω)) ∂P₀ ≤
      ∫ ω, g (avgMatchStat phi (sampleMultiplicity fun j ↦ T j ω)) ∂P := by
  rw [iIndepFun_integral_sampleMultiplicity_eq hind₀ hT₀ (fun n ↦ g (avgMatchStat phi n)),
    iIndepFun_integral_sampleMultiplicity_eq hind hT (fun n ↦ g (avgMatchStat phi n))]
  exact expectation_avgMatchStat_le_uniform θ hI hphi_mem hphi_anti hg_anti

/-- **Corollary `cor:family` (Gonçalves), equality case for general i.i.d. samples**. -/
theorem iIndepFun_integral_avgMatchStat_eq_iff {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    {θ : Convexity.StdSimplex ℝ≥0 (Fin q)} {T : Fin d → Ω → Fin q} {T₀ : Fin d → Ω₀ → Fin q}
    (hind : iIndepFun T P) (hT : ∀ j, HasLaw (T j) (categoricalMeasure θ) P)
    (hind₀ : iIndepFun T₀ P₀)
    (hT₀ : ∀ j, HasLaw (T₀ j) (categoricalMeasure (uniformSimplex q)) P₀)
    {I : Set ℝ} (hI : Convex ℝ I) {phi g : ℝ → ℝ}
    (hphi_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, phi x ∈ I)
    (hphi_anti : AntitoneOn phi (Set.Icc (0 : ℝ) 1)) (hg_strict : StrictAntiOn g I)
    (hphi_strict : phi 1 < phi (1 - 2 / (d : ℝ))) :
    ∫ ω, g (avgMatchStat phi (sampleMultiplicity fun j ↦ T₀ j ω)) ∂P₀ =
        ∫ ω, g (avgMatchStat phi (sampleMultiplicity fun j ↦ T j ω)) ∂P ↔
      θ = uniformSimplex q := by
  rw [iIndepFun_integral_sampleMultiplicity_eq hind₀ hT₀ (fun n ↦ g (avgMatchStat phi n)),
    iIndepFun_integral_sampleMultiplicity_eq hind hT (fun n ↦ g (avgMatchStat phi n))]
  exact expectation_avgMatchStat_eq_uniform_iff hd θ hI hphi_mem hphi_anti hg_strict hphi_strict

end CorollaryFamily

section CorollaryBCF

private noncomputable def bcfPhi (d : ℕ) (x : ℝ) : ℝ :=
  min 1 ((d : ℝ) / 2 * (1 - x))

private noncomputable def bcfG (x : ℝ) : ℝ :=
  1 / (x - 1)

private lemma bcfPhi_antitoneOn (d : ℕ) : AntitoneOn (bcfPhi d) (Set.Icc (0 : ℝ) 1) := by
  intro x _ y _ hxy
  dsimp only [bcfPhi]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) (by positivity))

private lemma bcfG_strictAntiOn : StrictAntiOn bcfG (Set.Iio (1 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only [bcfG]
  have hx' : 0 < 1 - x := sub_pos.mpr hx
  have hy' : 0 < 1 - y := sub_pos.mpr hy
  have hlt : 1 - y < 1 - x := sub_lt_sub_left hxy 1
  have hdiv : 1 / (1 - x) < 1 / (1 - y) := one_div_lt_one_div_of_lt hy' hlt
  have hgx : 1 / (x - 1) = -(1 / (1 - x)) := by rw [← neg_sub 1 x, div_neg]
  have hgy : 1 / (y - 1) = -(1 / (1 - y)) := by rw [← neg_sub 1 y, div_neg]
  linarith

private lemma matchCountOn_ne_sub_one {d q : ℕ} {n : Fin q → ℕ} (hn : ∑ i : Fin q, n i = d)
    (hd : 1 ≤ d) (π : Equiv.Perm (Fin d)) : matchCountOn hn π ≠ d - 1 := by
  intro heq
  let w := canonicalWordOn hn
  let bad := Finset.univ.filter fun i : Fin d ↦ w i ≠ w (π i)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (fun i ↦ w i = w (π i))
  have hbad_eq : bad = Finset.univ.filter fun i : Fin d ↦ ¬ w i = w (π i) := rfl
  rw [← matchCountOn_def hn π, heq, ← hbad_eq, Finset.card_univ, Fintype.card_fin] at hpart
  have hbad_card : bad.card = 1 := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hbad_card
  have hsum_eq : ∑ i : Fin d, (if w i = w i₀ then (1 : ℕ) else 0) =
      ∑ i : Fin d, (if w (π i) = w i₀ then 1 else 0) :=
    (Equiv.sum_comp π (fun i ↦ if w i = w i₀ then (1 : ℕ) else 0)).symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ if w (π i) = w i₀ then 1 else 0)
      (Finset.mem_univ i₀)] at hsum_eq
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (if w i = w i₀ then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.univ.erase i₀, (if w (π i) = w i₀ then 1 else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hine : i ∉ bad := by rw [hi₀, Finset.mem_singleton]; exact (Finset.mem_erase.mp hi).1
    have hweq : w i = w (π i) := by
      by_contra hne
      exact hine (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [hweq]
  have hi₀_mem : i₀ ∈ bad := by rw [hi₀]; exact Finset.mem_singleton_self i₀
  have hi₀_ne : w i₀ ≠ w (π i₀) := (Finset.mem_filter.mp hi₀_mem).2
  rw [hrest, ite_eq_left rfl, ite_eq_right hi₀_ne.symm] at hsum_eq
  omega

private lemma card_filter_matchCountOn_eq_self {d q : ℕ} {n : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) :
    #{π : Equiv.Perm (Fin d) | matchCountOn hn π = d} = ∏ j : Fin q, (n j)! := by
  classical
  let w := canonicalWordOn hn
  have hiff : ∀ π : Equiv.Perm (Fin d), matchCountOn hn π = d ↔ ∀ i : Fin d, w i = w (π i) := by
    intro π
    rw [matchCountOn_def]
    constructor
    · intro hcard i
      have hall : (Finset.univ.filter fun j : Fin d ↦ w j = w (π j)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
      exact (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp hall i)).2
    · intro hall
      have heq : (Finset.univ.filter fun j : Fin d ↦ w j = w (π j)) = Finset.univ := by
        ext j; simp [hall j]
      rw [heq, Finset.card_univ, Fintype.card_fin]
  have heq_card : #{π : Equiv.Perm (Fin d) | matchCountOn hn π = d} =
      Fintype.card ((j : Fin q) → Equiv.Perm {i : Fin d // w i = j}) := by
    let e : {π : Equiv.Perm (Fin d) // matchCountOn hn π = d} ≃
        ((j : Fin q) → Equiv.Perm {i : Fin d // w i = j}) :=
      { toFun := fun ⟨π, hπ⟩ j ↦
          { toFun := fun ⟨i, hi⟩ ↦ ⟨π i, ((hiff π).mp hπ i).symm.trans hi⟩
            invFun := fun ⟨k, hk⟩ ↦
              ⟨π.symm k, ((hiff π).mp hπ (π.symm k)).trans (by simpa using hk)⟩
            left_inv := fun ⟨i, _⟩ ↦ by apply Subtype.ext; simp
            right_inv := fun ⟨k, _⟩ ↦ by apply Subtype.ext; simp }
        invFun := fun f ↦
          let eL : Fin d ≃ Σ j : Fin q, {i : Fin d // w i = j} :=
            { toFun := fun i ↦ ⟨w i, ⟨i, rfl⟩⟩
              invFun := fun p ↦ p.2.1
              left_inv := fun _ ↦ rfl
              right_inv := fun ⟨_, ⟨i, hi⟩⟩ ↦ by subst hi; rfl }
          let eR : (Σ j : Fin q, {i : Fin d // w i = j}) ≃ Fin d := eL.symm
          let π : Equiv.Perm (Fin d) := eL.trans ((Equiv.sigmaCongrRight f).trans eR)
          ⟨π, (hiff π).mpr fun i ↦ (f (w i) ⟨i, rfl⟩).2.symm⟩
        left_inv := fun ⟨π, _⟩ ↦ by
          apply Subtype.ext; ext i
          simp [Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
        right_inv := fun f ↦ by
          ext j ⟨i, hi⟩
          subst hi
          simp [Equiv.trans_apply, Equiv.sigmaCongrRight_apply] }
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [heq_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_subtype]
  exact congrArg Nat.factorial (card_filter_canonicalWordOn_eq hn j)

private lemma avgMatchStat_bcfPhi_eq {d q : ℕ} (hd : 2 ≤ d) {n : Fin q → ℕ}
    (hn : ∑ i : Fin q, n i = d) :
    avgMatchStat (bcfPhi d) n = 1 - (∏ j : Fin q, ((n j)! : ℝ)) / (d ! : ℝ) := by
  rw [avgMatchStat_eq_of_sum_eq (bcfPhi d) hn]
  have hterm : ∀ π : Equiv.Perm (Fin d),
      bcfPhi d ((matchCountOn hn π : ℝ) / (d : ℝ)) =
        if matchCountOn hn π = d then (0 : ℝ) else 1 := fun π ↦ by
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hle : matchCountOn hn π ≤ d := matchCountOn_le hn π
    have hne : matchCountOn hn π ≠ d - 1 := matchCountOn_ne_sub_one hn (by omega) π
    by_cases hfull : matchCountOn hn π = d
    · rw [ite_eq_left hfull, hfull, div_self hd0]
      simp [bcfPhi]
    · rw [ite_eq_right hfull]
      have hle2 : matchCountOn hn π ≤ d - 2 := by omega
      dsimp only [bcfPhi]
      rw [min_eq_left]
      have hsub_ge : (2 : ℝ) ≤ (d : ℝ) - (matchCountOn hn π : ℝ) := by
        have : (matchCountOn hn π : ℝ) ≤ (d : ℝ) - 2 := by
          have : ((matchCountOn hn π : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hle2
          rwa [Nat.cast_sub hd] at this
        linarith
      calc (1 : ℝ) ≤ (d : ℝ) / 2 * (2 / (d : ℝ)) := by field_simp; exact le_rfl
        _ = (2 : ℝ) / 2 := by field_simp
        _ ≤ ((d : ℝ) - (matchCountOn hn π : ℝ)) / 2 := by linarith
        _ = (d : ℝ) / 2 * (1 - (matchCountOn hn π : ℝ) / (d : ℝ)) := by field_simp
  simp_rw [hterm]
  have hpart :=
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (fun π ↦ matchCountOn hn π = d) (fun π ↦ if matchCountOn hn π = d then (0 : ℝ) else 1)
  have hsum_yes : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ matchCountOn hn π = d),
      (if matchCountOn hn π = d then (0 : ℝ) else 1) = 0 :=
    Finset.sum_eq_zero fun π hπ ↦ ite_eq_left (Finset.mem_filter.mp hπ).2
  have hsum_no : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ ¬ matchCountOn hn π = d),
      (if matchCountOn hn π = d then (0 : ℝ) else 1) =
      (#{π : Equiv.Perm (Fin d) | ¬ matchCountOn hn π = d} : ℝ) := by
    have heq : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ ¬ matchCountOn hn π = d),
        (if matchCountOn hn π = d then (0 : ℝ) else (1 : ℝ)) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ ¬ matchCountOn hn π = d),
          (1 : ℝ) :=
      Finset.sum_congr rfl fun π hπ ↦ ite_eq_right (Finset.mem_filter.mp hπ).2
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_part := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm (Fin d)))) (fun π ↦ matchCountOn hn π = d)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_filter_matchCountOn_eq_self hn] at hcard_part
  have hsum_all : ∑ π : Equiv.Perm (Fin d), (if matchCountOn hn π = d then (0 : ℝ) else 1) =
      (d ! : ℝ) - ∏ j : Fin q, ((n j)! : ℝ) := by
    rw [← hpart, hsum_yes, zero_add, hsum_no]
    have hcast : (#{π : Equiv.Perm (Fin d) | ¬ matchCountOn hn π = d} : ℝ) +
        (∏ j : Fin q, ((n j)! : ℝ)) = (d ! : ℝ) := by
      have : (∏ j : Fin q, (n j)!) + #{π : Equiv.Perm (Fin d) | ¬ matchCountOn hn π = d} = d ! :=
        hcard_part
      exact_mod_cast (by omega : #{π : Equiv.Perm (Fin d) | ¬ matchCountOn hn π = d} +
        ∏ j : Fin q, (n j)! = d !)
    linarith
  rw [hsum_all]
  have hd_fac_ne : (d ! : ℝ) ≠ 0 := by positivity
  have hprod_cast :
      (∏ j : Fin q, ((n j)! : ℝ)) = ((∏ j : Fin q, (n j)! : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hprod_cast]
  field_simp

private lemma bcfG_avgMatchStat_eq_neg_rearrangement {d q : ℕ} (hd : 2 ≤ d)
    (T : Fin d → Fin q) :
    bcfG (avgMatchStat (bcfPhi d) (sampleMultiplicity T)) = -(rearrangementCount T : ℝ) := by
  rw [avgMatchStat_bcfPhi_eq hd (sum_sampleMultiplicity T)]
  dsimp only [bcfG]
  have hmul : (rearrangementCount T : ℝ) * ∏ j : Fin q, ((sampleMultiplicity T j)! : ℝ) =
      (d ! : ℝ) := by
    exact_mod_cast rearrangementCount_mul_prod_factorial_eq T
  have hprod_ne : (∏ j : Fin q, ((sampleMultiplicity T j)! : ℝ)) ≠ 0 := by positivity
  have hfac_ne : (d ! : ℝ) ≠ 0 := by positivity
  rw [sub_sub_cancel_left, div_neg, one_div_div, ← hmul]
  field_simp

private lemma avgMatchStat_bcfPhi_mem_Iio {d q : ℕ} (hd : 2 ≤ d) {n : Fin q → ℕ}
    (hn : n ∈ multiplicityVectors d q) :
    avgMatchStat (bcfPhi d) n ∈ Set.Iio (1 : ℝ) := by
  rw [mem_multiplicityVectors_iff] at hn
  rw [avgMatchStat_bcfPhi_eq hd hn, Set.mem_Iio]
  have hpos : (0 : ℝ) < (∏ j : Fin q, ((n j)! : ℝ)) / (d ! : ℝ) := by positivity
  linarith

private lemma bcfPhi_strict_at_one {d : ℕ} (hd : 2 ≤ d) :
    bcfPhi d 1 < bcfPhi d (1 - 2 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : bcfPhi d 1 = 0 := by simp [bcfPhi]
  have h2 : bcfPhi d (1 - 2 / (d : ℝ)) = 1 := by
    dsimp only [bcfPhi]
    have heq : (d : ℝ) / 2 * (1 - (1 - 2 / (d : ℝ))) = 1 := by field_simp; ring
    rw [heq, min_self]
  rw [h1, h2]; norm_num

/-- **Corollary `cor:BCF` (Gonçalves / Biswas–Carneiro–Flock–Madrid–Oliveira e Silva–Stovall–
Tautges, Theorem 3), canonical product-law form**:
For `d ≥ 2` and `q ≥ 1`, `𝔼_θ[M(T)] ≤ 𝔼_{θ₀}[M(T)]`. -/
theorem pi_categoricalMeasure_integral_rearrangementCount_le {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) :
    ∫ T : Fin d → Fin q, (rearrangementCount T : ℝ)
        ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure θ) ≤
      ∫ T : Fin d → Fin q, (rearrangementCount T : ℝ)
        ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure (uniformSimplex q)) := by
  have hneg : ∀ (μ : Measure (Fin d → Fin q)),
      ∫ T : Fin d → Fin q, bcfG (avgMatchStat (bcfPhi d) (sampleMultiplicity T)) ∂μ =
        -(∫ T : Fin d → Fin q, (rearrangementCount T : ℝ) ∂μ) := fun μ ↦ by
    simp_rw [bcfG_avgMatchStat_eq_neg_rearrangement hd, integral_neg]
  have hle := avgMatchStat_expectation_le_of_mem θ
    (fun n hn ↦ avgMatchStat_bcfPhi_mem_Iio hd hn)
    (bcfPhi_antitoneOn d) bcfG_strictAntiOn.antitoneOn
  rw [← pi_categoricalMeasure_integral_eq (uniformSimplex q),
    ← pi_categoricalMeasure_integral_eq θ, hneg, hneg] at hle
  linarith

/-- **Corollary `cor:BCF`, equality case on canonical product law**. -/
theorem pi_categoricalMeasure_integral_rearrangementCount_eq_iff {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    (θ : Convexity.StdSimplex ℝ≥0 (Fin q)) :
    ∫ T : Fin d → Fin q, (rearrangementCount T : ℝ)
          ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure θ) =
        ∫ T : Fin d → Fin q, (rearrangementCount T : ℝ)
          ∂(Measure.pi fun _ : Fin d ↦ categoricalMeasure (uniformSimplex q)) ↔
      θ = uniformSimplex q := by
  have hneg : ∀ (μ : Measure (Fin d → Fin q)),
      ∫ T : Fin d → Fin q, bcfG (avgMatchStat (bcfPhi d) (sampleMultiplicity T)) ∂μ =
        -(∫ T : Fin d → Fin q, (rearrangementCount T : ℝ) ∂μ) := fun μ ↦ by
    simp_rw [bcfG_avgMatchStat_eq_neg_rearrangement hd, integral_neg]
  have hiff := avgMatchStat_expectation_eq_uniform_iff_of_mem hd θ
    (fun n hn ↦ avgMatchStat_bcfPhi_mem_Iio hd hn)
    (bcfPhi_antitoneOn d) bcfG_strictAntiOn (bcfPhi_strict_at_one hd)
  rw [← pi_categoricalMeasure_integral_eq (uniformSimplex q),
    ← pi_categoricalMeasure_integral_eq θ, hneg, hneg] at hiff
  simpa only [neg_inj, eq_comm] using hiff

private lemma integral_rearrangementCount_eq_neg_bcfG {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d q : ℕ} (hd : 2 ≤ d) (U : Fin d → Ω → Fin q) :
    ∫ ω, (rearrangementCount fun j ↦ U j ω : ℝ) ∂P =
      -(∫ ω, bcfG (avgMatchStat (bcfPhi d) (sampleMultiplicity fun j ↦ U j ω)) ∂P) := by
  simp_rw [bcfG_avgMatchStat_eq_neg_rearrangement hd, integral_neg, neg_neg]

/-- **Corollary `cor:BCF`, general i.i.d. sample form**:
For i.i.d. samples `T` with law `θ` and `T₀` with uniform law `θ₀`, `𝔼[M(T)] ≤ 𝔼[M(T₀)]`. -/
theorem iIndepFun_integral_rearrangementCount_le {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    {θ : Convexity.StdSimplex ℝ≥0 (Fin q)} {T : Fin d → Ω → Fin q} {T₀ : Fin d → Ω₀ → Fin q}
    (hind : iIndepFun T P) (hT : ∀ j, HasLaw (T j) (categoricalMeasure θ) P)
    (hind₀ : iIndepFun T₀ P₀)
    (hT₀ : ∀ j, HasLaw (T₀ j) (categoricalMeasure (uniformSimplex q)) P₀) :
    ∫ ω, (rearrangementCount fun j ↦ T j ω : ℝ) ∂P ≤
      ∫ ω, (rearrangementCount fun j ↦ T₀ j ω : ℝ) ∂P₀ := by
  rw [integral_rearrangementCount_eq_neg_bcfG hd T,
    integral_rearrangementCount_eq_neg_bcfG hd T₀,
    iIndepFun_integral_sampleMultiplicity_eq hind hT (fun n ↦ bcfG (avgMatchStat (bcfPhi d) n)),
    iIndepFun_integral_sampleMultiplicity_eq hind₀ hT₀
      (fun n ↦ bcfG (avgMatchStat (bcfPhi d) n))]
  have hle := avgMatchStat_expectation_le_of_mem θ
    (fun n hn ↦ avgMatchStat_bcfPhi_mem_Iio hd hn)
    (bcfPhi_antitoneOn d) bcfG_strictAntiOn.antitoneOn
  linarith

/-- **Corollary `cor:BCF`, equality case for general i.i.d. samples**. -/
theorem iIndepFun_integral_rearrangementCount_eq_iff {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {d q : ℕ} [NeZero q] (hd : 2 ≤ d)
    {θ : Convexity.StdSimplex ℝ≥0 (Fin q)} {T : Fin d → Ω → Fin q} {T₀ : Fin d → Ω₀ → Fin q}
    (hind : iIndepFun T P) (hT : ∀ j, HasLaw (T j) (categoricalMeasure θ) P)
    (hind₀ : iIndepFun T₀ P₀)
    (hT₀ : ∀ j, HasLaw (T₀ j) (categoricalMeasure (uniformSimplex q)) P₀) :
    ∫ ω, (rearrangementCount fun j ↦ T j ω : ℝ) ∂P =
        ∫ ω, (rearrangementCount fun j ↦ T₀ j ω : ℝ) ∂P₀ ↔
      θ = uniformSimplex q := by
  rw [integral_rearrangementCount_eq_neg_bcfG hd T,
    integral_rearrangementCount_eq_neg_bcfG hd T₀,
    iIndepFun_integral_sampleMultiplicity_eq hind hT (fun n ↦ bcfG (avgMatchStat (bcfPhi d) n)),
    iIndepFun_integral_sampleMultiplicity_eq hind₀ hT₀
      (fun n ↦ bcfG (avgMatchStat (bcfPhi d) n))]
  have hiff := avgMatchStat_expectation_eq_uniform_iff_of_mem hd θ
    (fun n hn ↦ avgMatchStat_bcfPhi_mem_Iio hd hn)
    (bcfPhi_antitoneOn d) bcfG_strictAntiOn (bcfPhi_strict_at_one hd)
  simpa only [neg_inj, eq_comm] using hiff

end CorollaryBCF

section NonVacuityWitnesses

/-- Non-vacuity witness for `thm:main`, `cor:family`, and `cor:BCF` on `d = 3, q = 2` with
nonuniform simplex `θ = (2/3, 1/3)` and `n = ![2, 1] ≺_{maj} ![3, 0] = m`. -/
theorem nonvacuity_witness_d3_q2 :
    let n : Fin 2 → ℕ := ![2, 1]
    let m : Fin 2 → ℕ := ![3, 0]
    let θ : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm ![2 / 3, 1 / 3]
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    ∃ (e : Equiv.Perm (Fin 3) ≃ Fin (3!)),
      TauCeti.decSort (matchVector (d := 3) (n := n) (by decide) e) ≤
        TauCeti.decSort (matchVector (d := 3) (n := m) (by decide) e) ∧
      ∫ T : Fin 3 → Fin 2, (rearrangementCount T : ℝ)
          ∂(Measure.pi fun _ : Fin 3 ↦ categoricalMeasure θ) <
        ∫ T : Fin 3 → Fin 2, (rearrangementCount T : ℝ)
          ∂(Measure.pi fun _ : Fin 3 ↦ categoricalMeasure (uniformSimplex 2)) := by
  intro n m θ
  let e : Equiv.Perm (Fin 3) ≃ Fin (3 !) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_perm])
  have hmaj : TauCeti.MajorizedBy (fun i ↦ (n i : ℝ)) (fun i ↦ (m i : ℝ)) := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
    refine ⟨fun k ↦ ?_, by simp [n, m]; norm_num⟩
    have hn_anti : Antitone (fun i ↦ (n i : ℝ)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [n]
    have hm_anti : Antitone (fun i ↦ (m i : ℝ)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [m]
    rw [TauCeti.decSort_eq_self_of_antitone hn_anti, TauCeti.decSort_eq_self_of_antitone hm_anti,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    rcases k with _ | _ | k
    · simp
    · simp_rw [Finset.sum_filter, Fin.sum_univ_two]; simp [n, m]; norm_num
    · simp_rw [Finset.sum_filter, Fin.sum_univ_two]; simp [n, m]; norm_num
  have hmain := decSort_matchVector_le_of_majorizedBy (d := 3) (by decide : ∑ i, n i = 3)
    (by decide : ∑ i, m i = 3) hmaj e
  have hle := pi_categoricalMeasure_integral_rearrangementCount_le (d := 3) (q := 2) (by decide) θ
  have hne : θ ≠ uniformSimplex 2 := fun h ↦ by
    have h0 := congrArg (fun p : Convexity.StdSimplex ℝ≥0 (Fin 2) ↦ (p.weights 0 : ℝ)) h
    simp [θ] at h0; norm_num at h0
  have hne_int :
      ∫ T : Fin 3 → Fin 2, (rearrangementCount T : ℝ)
          ∂(Measure.pi fun _ : Fin 3 ↦ categoricalMeasure θ) ≠
        ∫ T : Fin 3 → Fin 2, (rearrangementCount T : ℝ)
          ∂(Measure.pi fun _ : Fin 3 ↦ categoricalMeasure (uniformSimplex 2)) :=
    fun heq ↦ hne ((pi_categoricalMeasure_integral_rearrangementCount_eq_iff (d := 3) (q := 2)
      (by decide) θ).mp heq)
  exact ⟨e, hmain, lt_of_le_of_ne hle hne_int⟩

end NonVacuityWitnesses

end Papers.arxiv_2609_31979
