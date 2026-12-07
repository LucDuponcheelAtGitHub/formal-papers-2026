module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11539.LargeDegreeSymmetry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Large-Degree Random Boundary Perturbation Stability

Formalizes the random Bernoulli boundary perturbation theorem (`thm:stability2`) of Section 4.2 of
Angel, Ray, and Spinka (`arXiv:2605.11539v1`) under standard Lean axioms, together with the
quantitative stability threshold `stabilityEps` and perturbed defect cluster bounds.

## Main declarations

* `EvenTreeVertex`, `bernoulliBoolMeasure`, `stabilityEps`: Bernoulli primitives and threshold.
* `perturbed_ratio_lt_one`, `inv_300_sq_le_stabilityEps`: quantitative threshold bounds.
* `ae_comp_of_map_eq`: pushforward transfer of almost-everywhere properties.
* `thm_stability2_of_le`, `thm_stability2`: random Bernoulli boundary stabilization.

## Source correspondence

* Section 4.2 (`thm:stability2`, `minmax_tree.tex`, lines 625–720).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11539

/-! ### 1. Bernoulli Boundary Measures and Quantitative Stability Threshold -/

/-- Even-height vertices of the $d$-ary rooted tree $\mathbb{T}_d$. -/
abbrev EvenTreeVertex (d : ℕ) : Type := {v : TreeVertex d // IsEvenVertex v}

/-- Bernoulli probability measure on `Bool` with mass `q` at `true` and `1 - q` at `false`. -/
noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

theorem bernoulliBoolMeasure_def (q : ℝ) :
    bernoulliBoolMeasure q =
      ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false := by
  rfl

@[simp, grind =]
theorem bernoulliBoolMeasure_singleton_true (q : ℝ) :
    bernoulliBoolMeasure q {true} = ENNReal.ofReal q := by simp [bernoulliBoolMeasure]

@[simp, grind =]
theorem bernoulliBoolMeasure_singleton_false (q : ℝ) :
    bernoulliBoolMeasure q {false} = ENNReal.ofReal (1 - q) := by simp [bernoulliBoolMeasure]

theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := ⟨by
  simp only [bernoulliBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Explicit Bernoulli perturbation threshold $\varepsilon(d)$ for large-degree stability. -/
noncomputable def stabilityEps (d : ℕ) : ℝ :=
  min (1 / (d : ℝ))
    ((1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) /
      (48 * Real.exp 1 * (d : ℝ) ^ (2 : ℕ)))

theorem stabilityEps_def (d : ℕ) :
    stabilityEps d = min (1 / (d : ℝ))
      ((1 - (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) /
        (48 * Real.exp 1 * (d : ℝ) ^ (2 : ℕ))) := by rfl

/-- For $d \ge 15$, `stabilityEps d` is strictly positive. -/
theorem stabilityEps_pos {d : ℕ} (hd : 15 ≤ d) : 0 < stabilityEps d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact lt_min (div_pos one_pos hd_pos)
    (div_pos (sub_pos.mpr (defectCluster_ratio_lt_one hd)) (by positivity))

/-- For every $d$, `stabilityEps d ≤ 1 / d`. -/
theorem stabilityEps_le_inv (d : ℕ) : stabilityEps d ≤ 1 / (d : ℝ) := min_le_left _ _

/-- For $d \ge 15$, `stabilityEps d ≤ 1`. -/
theorem stabilityEps_le_one {d : ℕ} (hd : 15 ≤ d) : stabilityEps d ≤ 1 :=
  (stabilityEps_le_inv d).trans
    (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity))

/-- For $d \ge 15$ and $q \le \mathrm{stabilityEps}(d)$, $(3 e d)(2^{-(d-1)/2} + 8 q d) < 1$. -/
theorem perturbed_ratio_lt_one {d : ℕ} (hd : 15 ≤ d) {q : ℝ} (hq : q ≤ stabilityEps d) :
    (3 * Real.exp 1 * (d : ℝ)) * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) < 1 := by
  set r0 : ℝ := (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2)
  have hr0 : r0 < 1 := defectCluster_ratio_lt_one hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmul := (le_div_iff₀ (by positivity : 0 < 48 * Real.exp 1 * (d : ℝ) ^ (2 : ℕ))).mp
    (hq.trans (min_le_right _ _))
  have : (3 * Real.exp 1 * (d : ℝ)) * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) =
      r0 + (q * (48 * Real.exp 1 * (d : ℝ) ^ (2 : ℕ))) / 2 := by dsimp [r0]; ring
  linarith

/-- For $d \ge 20$, `stabilityEps d` satisfies $\frac{1}{300 d^2} \le \mathrm{stabilityEps}(d)$. -/
theorem inv_300_sq_le_stabilityEps {d : ℕ} (hd : 20 ≤ d) :
    1 / (300 * (d : ℝ) ^ (2 : ℕ)) ≤ stabilityEps d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd20 : (20 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he28 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : ∀ m : ℕ, 20 ≤ m → (3 * Real.exp 1 * (m : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (m - 3) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      have h1 : (3 * Real.exp 1 * (20 : ℝ)) ^ (2 : ℕ) < (3 * 2.8 * 20 : ℝ) ^ (2 : ℕ) := by gcongr
      norm_num at h1 ⊢; linarith
    | succ m hm ih =>
      have : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsq : ((m + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 2 * (m : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith
      rw [show (m + 1) - 3 = (m - 3) + 1 by omega, pow_succ' (2 : ℝ) (m - 3)]
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (3 * Real.exp 1) ^ (2 : ℕ))
      nlinarith
  have hr0_half : (3 * Real.exp 1 * (d : ℝ)) * (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) < 1 / 2 := by
    have hsq := hpow d hd; have h2pos : 0 < (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by positivity
    have h2pow : (2 : ℝ) ^ (d - 3) * 4 = ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) ^ (d - 3) * 4 = (2 : ℝ) ^ (d - 1) by
          rw [show d - 1 = (d - 3) + 2 by omega, pow_add]; norm_num,
        ← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)),
        ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast [show 1 ≤ d by omega]; ring
    have hlt : 3 * Real.exp 1 * (d : ℝ) < (2 : ℝ) ^ (((d : ℝ) - 1) / 2) / 2 := by
      nlinarith [sq_nonneg ((3 * Real.exp 1 * (d : ℝ)) - (2 : ℝ) ^ (((d : ℝ) - 1) / 2) / 2)]
    rw [show (-((d : ℝ) - 1) / 2) = -(((d : ℝ) - 1) / 2) by ring, Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv, div_lt_iff₀ h2pos]; linarith
  refine le_min (one_div_le_one_div_of_le hd_pos (by nlinarith)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hd_pos]

private lemma one_add_pow_sub_one_sub_pow_le {d : ℕ} {x : ℝ}
    (hx_nn : 0 ≤ x) (hx_le : x ≤ 1 / (d : ℝ)) : (1 + x) ^ d - (1 - x) ^ d ≤ 4 * (d : ℝ) * x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdx_le1 : (d : ℝ) * x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx_le hd_pos.le
      rwa [mul_one_div_cancel hd_pos.ne'] at this
    have hdx_nn : 0 ≤ (d : ℝ) * x := mul_nonneg hd_pos.le hx_nn
    have hx_le1 : x ≤ 1 := hx_le.trans (div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le)
    have hbern : 1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -x) (by linarith) d
    have hb := (abs_le.mp (Real.exp_bound (by rwa [abs_of_nonneg hdx_nn] : |(d : ℝ) * x| ≤ 1)
      (by decide : (0 : ℕ) < 2))).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_of_nonneg hdx_nn] at hb
    have hpow_le : (1 + x) ^ d ≤ Real.exp ((d : ℝ) * x) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) d
    nlinarith

/-! ### 2. Perturbed Defect Clusters and Random Bernoulli Boundary Stability -/

private def AllowedBoundary {d : ℕ} (y : EvenTreeVertex d → Bool) (τ : TreeVertex d → ℤ) : Prop :=
  (∀ v, IsEvenVertex v → Even (τ v)) ∧ ∀ v, ∀ hv : IsEvenVertex v, y ⟨v, hv⟩ = false → τ v = 0

private def IsPerturbedSite {d : ℕ} (N₀ : ℕ) (y : EvenTreeVertex d → Bool) (v : TreeVertex d) :
    Prop := ∃ hv : IsEvenVertex v, 2 * N₀ ≤ v.length ∧ y ⟨v, hv⟩ = true

private def PertPos {d : ℕ} (n : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool)
    (v : TreeVertex d) : Prop :=
  v.length ≤ 2 * n ∧ ∃ τ, AllowedBoundary y τ ∧ 0 < boundaryGameValueAt τ n ω v

private def PertNeg {d : ℕ} (n : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool)
    (v : TreeVertex d) : Prop :=
  v.length ≤ 2 * n ∧ ∃ τ, AllowedBoundary y τ ∧ boundaryGameValueAt τ n ω v < -1

private def PertPosUnion {d : ℕ} (N₀ N : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool)
    (v : TreeVertex d) : Prop := ∃ n, N₀ ≤ n ∧ n ≤ N ∧ PertPos n ω y v

private def PertNegUnion {d : ℕ} (N₀ N : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool)
    (v : TreeVertex d) : Prop := ∃ n, N₀ ≤ n ∧ n ≤ N ∧ PertNeg n ω y v

private def PertDefect {d : ℕ} (N₀ N : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool)
    (v : TreeVertex d) : Prop := PertPosUnion N₀ N ω y v ∨ PertNegUnion N₀ N ω y v

private noncomputable def pertRootComp {d : ℕ} (N₀ N : ℕ) (ω : CookieSpace d)
    (y : EvenTreeVertex d → Bool) : Finset (TreeVertex d) := by
  classical exact (treeBall d (2 * N)).filter fun v ↦
    ∀ u, u <+: v → PertDefect N₀ N ω y u ∧ ¬IsPerturbedSite N₀ y u

private def pertInfDefectSet {d : ℕ} (N₀ : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool) :
    Set (TreeVertex d) := {v | ∃ n, N₀ ≤ n ∧ (PertPos n ω y v ∨ PertNeg n ω y v)}

private def pertInfRootComp {d : ℕ} (N₀ : ℕ) (ω : CookieSpace d) (y : EvenTreeVertex d → Bool) :
    Set (TreeVertex d) :=
  rootConnectedComp {v | v ∈ pertInfDefectSet N₀ ω y ∧ ¬IsPerturbedSite N₀ y v}

private lemma boundaryGameValueAt_rules {d : ℕ} (hd : 1 ≤ d) {n : ℕ} {ω : CookieSpace d}
    (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w)) {τ : TreeVertex d → ℤ}
    (hτ : ∀ w : TreeVertex d, IsEvenVertex w → Even (τ w)) :
    (∀ {v}, v.length < 2 * n → IsEvenVertex v → 0 < boundaryGameValueAt τ n ω v →
      ∃ u ∈ treeChildren v, u.length ≤ 2 * n ∧ 0 < boundaryGameValueAt τ n ω u) ∧
    (∀ {v}, v.length ≤ 2 * n → IsOddVertex v → boundaryGameValueAt τ n ω v < -1 →
      ∃ u ∈ treeChildren v, u.length ≤ 2 * n ∧ boundaryGameValueAt τ n ω u < -1) ∧
    (∀ {v u}, v.length ≤ 2 * n → IsOddVertex v → 0 < boundaryGameValueAt τ n ω v →
      u ∈ treeChildren v → boundaryGameValueAt τ n ω u ≤ 0 → edgeCookie ω u = 1) ∧
    (∀ {v u}, v.length < 2 * n → IsEvenVertex v → boundaryGameValueAt τ n ω v < -1 →
      u ∈ treeChildren v → -1 ≤ boundaryGameValueAt τ n ω u → edgeCookie ω u = -1) := by
  have hpar : ∀ (w : TreeVertex d), w.length ≤ 2 * n →
      (Even (boundaryGameValueAt τ n ω w) ↔ Even w.length) := fun _ hw ↦ by
    rw [boundaryGameValueAt_def]
    exact even_horizonGameValue_iff hd τ hω (fun z hz ↦ iff_of_true
      (hτ z (isEvenVertex_iff.mpr (by rw [vertexHeight_def, hz]; exact even_two_mul n)))
      (hz ▸ even_two_mul n)) hw
  have hodd_lt : ∀ {v : TreeVertex d}, v.length ≤ 2 * n → IsOddVertex v → v.length < 2 * n :=
    fun hlen hodd ↦ hlen.lt_of_ne fun heq ↦ absurd (heq ▸ even_two_mul n)
      (by simpa [isEvenVertex_iff, vertexHeight_def] using not_isEvenVertex_iff.mpr hodd)
  have hev_par : ∀ (w : TreeVertex d), w.length ≤ 2 * n → IsEvenVertex w →
      Even (boundaryGameValueAt τ n ω w) := fun w hw h ↦
    (hpar w hw).mpr (by simpa [isEvenVertex_iff, vertexHeight_def] using h)
  have hodd_par : ∀ (w : TreeVertex d), w.length ≤ 2 * n → IsOddVertex w →
      Odd (boundaryGameValueAt τ n ω w) := fun w hw h ↦ Int.not_even_iff_odd.mp
    (mt (hpar w hw).mp
      (by simpa [isEvenVertex_iff, vertexHeight_def] using not_isEvenVertex_iff.mpr h))
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨fun {v} hvlt hev hpos ↦ ?_, fun {v} hlen hodd hlt ↦ ?_,
    fun {v u} hlen hodd hpos hu hu_le0 ↦ ?_, fun {v u} hvlt hev hlt hu hu_ge ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hev_par v (by omega) hev
    rw [boundaryGameValueAt_def, horizonGameValue_even_eq_sup hd τ ω hvlt hev] at hr hpos
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne
      (fun j ↦ childCookie ω v j + horizonGameValue τ (2 * n) ω (treeChild v j))
    have hc := (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hc
    refine ⟨treeChild v i, mem_treeChildren_iff.mpr ⟨i, rfl⟩, by simp [treeChild_def]; omega, ?_⟩
    rw [boundaryGameValueAt_def]; rcases hc with h | h <;> omega
  · have hvlt := hodd_lt hlen hodd; obtain ⟨r, hr⟩ := hodd_par v hlen hodd
    rw [boundaryGameValueAt_def, horizonGameValue_odd_eq_inf hd τ ω hvlt hodd] at hr hlt
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
      (fun j ↦ childCookie ω v j + horizonGameValue τ (2 * n) ω (treeChild v j))
    have hc := (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hc
    refine ⟨treeChild v i, mem_treeChildren_iff.mpr ⟨i, rfl⟩, by simp [treeChild_def]; omega, ?_⟩
    rw [boundaryGameValueAt_def]; rcases hc with h | h <;> omega
  · obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu
    have hvlt := hodd_lt hlen hodd; obtain ⟨r, hr⟩ := hodd_par v hlen hodd
    rw [boundaryGameValueAt_def, horizonGameValue_odd_eq_inf hd τ ω hvlt hodd] at hr hpos
    have hle := Finset.inf'_le (f := fun j : Fin d ↦
      childCookie ω v j + horizonGameValue τ (2 * n) ω (treeChild v j)) (Finset.mem_univ i)
    obtain ⟨s, hs⟩ := hev_par (treeChild v i) (by simp [treeChild_def]; omega)
      (isEvenVertex_treeChild_iff.mpr hodd)
    rw [boundaryGameValueAt_def] at hs hu_le0
    have hc := (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hc ⊢; rcases hc with h | h <;> omega
  · obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu; obtain ⟨r, hr⟩ := hev_par v (by omega) hev
    rw [boundaryGameValueAt_def, horizonGameValue_even_eq_sup hd τ ω hvlt hev] at hr hlt
    have hle := Finset.le_sup' (f := fun j : Fin d ↦
      childCookie ω v j + horizonGameValue τ (2 * n) ω (treeChild v j)) (Finset.mem_univ i)
    obtain ⟨s, hs⟩ := hodd_par (treeChild v i) (by simp [treeChild_def]; omega)
      (isOddVertex_treeChild_iff.mpr hev)
    rw [boundaryGameValueAt_def] at hs hu_ge
    have hc := (isCookieVal_def _).mp (hω (treeChild v i))
    rw [edgeCookie_treeChild_eq_childCookie] at hc ⊢; rcases hc with h | h <;> omega

private lemma mem_pertRootComp_iff {d N₀ N : ℕ} {ω : CookieSpace d}
    {y : EvenTreeVertex d → Bool} {v : TreeVertex d} :
    v ∈ pertRootComp N₀ N ω y ↔
      ∀ u, u <+: v → PertDefect N₀ N ω y u ∧ ¬IsPerturbedSite N₀ y u := by
  classical
  simp only [pertRootComp, Finset.mem_filter, mem_treeBall_iff, vertexHeight_def,
    and_iff_right_iff_imp]
  intro hp; rcases (hp v List.prefix_rfl).1 with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega

private lemma prefix_treeChild_or {d : ℕ} {u v : TreeVertex d} {i : Fin d}
    (h : u <+: treeChild v i) : u <+: v ∨ u = treeChild v i := by
  rw [treeChild_def] at h ⊢; rcases h with ⟨t, ht⟩; cases t with
  | nil => exact Or.inr (by simpa using ht)
  | cons _ _ =>
    have hlen : u.length ≤ v.length := by have := congrArg List.length ht; simp at this; omega
    have htake := congrArg (List.take u.length) ht
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    exact Or.inl (htake ▸ List.take_prefix u.length v)

private lemma treeChild_mem_pertRootComp {d N₀ N : ℕ} {ω : CookieSpace d}
    {y : EvenTreeVertex d → Bool} {v : TreeVertex d} (hv : v ∈ pertRootComp N₀ N ω y)
    {i : Fin d} (hcs : PertDefect N₀ N ω y (treeChild v i))
    (hnotT : ¬IsPerturbedSite N₀ y (treeChild v i)) :
    treeChild v i ∈ pertRootComp N₀ N ω y :=
  mem_pertRootComp_iff.mpr fun _ hu ↦
    (prefix_treeChild_or hu).elim (mem_pertRootComp_iff.mp hv _) fun h ↦ h ▸ ⟨hcs, hnotT⟩

private lemma pertRootComp_mono {d N₀ M N : ℕ} (hMN : M ≤ N) (ω : CookieSpace d)
    (y : EvenTreeVertex d → Bool) : pertRootComp N₀ M ω y ⊆ pertRootComp N₀ N ω y := fun _ hv ↦
  mem_pertRootComp_iff.mpr fun u hu ↦
    let ⟨huS, huT⟩ := mem_pertRootComp_iff.mp hv u hu
    ⟨huS.imp (fun ⟨n, h1, h2, h3⟩ ↦ ⟨n, h1, h2.trans hMN, h3⟩)
      (fun ⟨n, h1, h2, h3⟩ ↦ ⟨n, h1, h2.trans hMN, h3⟩), huT⟩

private lemma not_isPerturbedSite_of_odd {d N₀ : ℕ} {y : EvenTreeVertex d → Bool}
    {v : TreeVertex d} (hodd : IsOddVertex v) : ¬IsPerturbedSite N₀ y v :=
  fun ⟨hev, _, _⟩ ↦ not_isOddVertex_iff.mpr hev hodd

private lemma length_lt_of_pert_not_T {d N₀ n : ℕ} {ω : CookieSpace d}
    {y : EvenTreeVertex d → Bool} {v : TreeVertex d} (hn : N₀ ≤ n)
    (hv : PertPos n ω y v ∨ PertNeg n ω y v) (hnotT : ¬IsPerturbedSite N₀ y v) :
    v.length < 2 * n := by
  have hmain : ∀ {hlen : v.length ≤ 2 * n} {τ : TreeVertex d → ℤ},
      AllowedBoundary y τ → boundaryGameValueAt τ n ω v ≠ 0 → v.length < 2 * n :=
    fun {hlen τ} hτ hne ↦ hlen.lt_of_ne fun heq ↦ by
      have hev : IsEvenVertex v :=
        isEvenVertex_iff.mpr (by rw [vertexHeight_def, heq]; exact even_two_mul n)
      have hval : boundaryGameValueAt τ n ω v = τ v := by
        rw [boundaryGameValueAt_def, horizonGameValue_of_le _ _ (by omega)]
      cases h : y ⟨v, hev⟩
      · exact hne (hval.trans (hτ.2 v hev h))
      · exact hnotT ⟨hev, by omega, h⟩
  rcases hv with ⟨hlen, τ, hτ, _⟩ | ⟨hlen, τ, hτ, _⟩ <;> exact hmain (hlen := hlen) hτ (by omega)

private lemma boundaryGameValueAt_stabilizes_of_pertInfRootComp_subset {d : ℕ} (hd : 1 ≤ d)
    {ω : CookieSpace d} (hω : ∀ w : TreeVertex d, IsCookieVal (edgeCookie ω w))
    {y : EvenTreeVertex d → Bool} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hK : pertInfRootComp N₀ ω y ⊆ (treeBall d (2 * N₀ - 2) : Set (TreeVertex d))) :
    ∀ n : ℕ, N₀ ≤ n → ∀ τ : TreeVertex d → ℤ, AllowedBoundary y τ →
      boundaryGameValueAt τ n ω (treeRoot d) = gameValue N₀ ω := by
  have hzero : AllowedBoundary y (fun _ ↦ 0) := ⟨fun _ _ ↦ Even.zero, fun _ _ _ ↦ rfl⟩
  have hdefault : ∀ {v : TreeVertex d}, v ∉ pertInfDefectSet N₀ ω y → v.length ≤ 2 * N₀ - 1 →
      ∀ {n : ℕ}, N₀ ≤ n → ∀ {τ : TreeVertex d → ℤ}, AllowedBoundary y τ →
        boundaryGameValueAt τ n ω v = if Even v.length then 0 else -1 :=
    fun {v} hv_not hvlen {n} hn {τ} hτ ↦ by
      have hle0 : boundaryGameValueAt τ n ω v ≤ 0 :=
        le_of_not_gt fun h ↦ hv_not ⟨n, hn, Or.inl ⟨by omega, τ, hτ, h⟩⟩
      have hge_m1 : -1 ≤ boundaryGameValueAt τ n ω v :=
        le_of_not_gt fun h ↦ hv_not ⟨n, hn, Or.inr ⟨by omega, τ, hτ, h⟩⟩
      have hpar : Even (boundaryGameValueAt τ n ω v) ↔ Even v.length := by
        rw [boundaryGameValueAt_def]
        exact even_horizonGameValue_iff hd τ hω (fun z hz ↦ iff_of_true
          (hτ.1 z (isEvenVertex_iff.mpr (by rw [vertexHeight_def, hz]; exact even_two_mul n)))
          (hz ▸ even_two_mul n)) (by omega)
      split_ifs with hev
      · rcases hpar.mpr hev with ⟨r, hr⟩; omega
      · rcases Int.not_even_iff_odd.mp (mt hpar.mp hev) with ⟨r, hr⟩; omega
  intro n hn τ hτ
  have hrec : ∀ k w, (2 * N₀ - 1) - w.length = k →
      (w ∈ pertInfRootComp N₀ ω y ∨ (w ≠ treeRoot d ∧ treeParent w ∈ pertInfRootComp N₀ ω y)) →
      boundaryGameValueAt τ n ω w = gameValueAt N₀ ω w := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hk hw; by_cases hwK : w ∈ pertInfRootComp N₀ ω y
      · have hw_len : w.length ≤ 2 * N₀ - 2 := by
          simpa [mem_treeBall_iff, vertexHeight_def] using hK hwK
        have hch : ∀ i : Fin d,
            childCookie ω w i + boundaryGameValueAt τ n ω (treeChild w i) =
              childCookie ω w i + gameValueAt N₀ ω (treeChild w i) := fun i ↦ by
          rw [ih ((2 * N₀ - 1) - (treeChild w i).length) (by simp [treeChild_def]; omega)
            (treeChild w i) rfl (Or.inr ⟨treeChild_ne_treeRoot w i, by simpa using hwK⟩)]
        rcases isEvenVertex_or_isOddVertex w with hev | hodd
        · rw [boundaryGameValueAt_def, gameValueAt_def,
            horizonGameValue_even_eq_sup hd τ ω (by omega) hev,
            horizonGameValue_even_eq_sup hd (fun _ ↦ 0) ω (by omega) hev]
          congr 1; ext i; simpa only [boundaryGameValueAt_def, gameValueAt_def] using hch i
        · rw [boundaryGameValueAt_def, gameValueAt_def,
            horizonGameValue_odd_eq_inf hd τ ω (by omega) hodd,
            horizonGameValue_odd_eq_inf hd (fun _ ↦ 0) ω (by omega) hodd]
          congr 1; ext i; simpa only [boundaryGameValueAt_def, gameValueAt_def] using hch i
      · rcases hw with hwK' | ⟨hne, hpK⟩
        · exact (hwK hwK').elim
        · have hpb : (treeParent w).length ≤ 2 * N₀ - 2 := by
            simpa [mem_treeBall_iff, vertexHeight_def] using hK hpK
          have hw_len : w.length ≤ 2 * N₀ - 1 := by
            have := vertexHeight_treeParent hne; rw [vertexHeight_def, vertexHeight_def] at this
            omega
          have hw_notS : w ∉ pertInfDefectSet N₀ ω y := fun hwS ↦ by
            dsimp only [pertInfRootComp] at hwK hpK
            rw [rootConnectedComp_def] at hwK hpK
            exact hwK fun u hu ↦ by
              obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
              exact (prefix_treeChild_or (hi ▸ hu)).elim (hpK u) fun heq ↦
                (heq.trans hi.symm) ▸ ⟨hwS, fun ⟨_, hge, _⟩ ↦ by omega⟩
          rw [hdefault hw_notS hw_len hn hτ,
            show gameValueAt N₀ ω w = boundaryGameValueAt (fun _ ↦ 0) N₀ ω w by
              rw [gameValueAt_def, boundaryGameValueAt_def],
            hdefault hw_notS hw_len le_rfl hzero]
  by_cases hroot : treeRoot d ∈ pertInfRootComp N₀ ω y
  · simpa [gameValue_def] using hrec _ (treeRoot d) rfl (Or.inl hroot)
  · have hnotS : treeRoot d ∉ pertInfDefectSet N₀ ω y := fun hS ↦ by
      dsimp only [pertInfRootComp] at hroot
      rw [rootConnectedComp_def] at hroot
      exact hroot fun u hu ↦
        (by simpa [treeRoot_def] using List.prefix_nil.mp (by simpa [treeRoot_def] using hu) :
          u = treeRoot d) ▸ ⟨hS, fun ⟨_, hge, _⟩ ↦ by simp [treeRoot_def] at hge; omega⟩
    rw [gameValue_def, gameValueAt_def, ← boundaryGameValueAt_def,
      hdefault hnotS (by simp [treeRoot_def]) hn hτ,
      hdefault hnotS (by simp [treeRoot_def]) le_rfl hzero]

private noncomputable def vertWeight (d : ℕ) (τ : Fin d → Bool) : ℝ :=
  if (Finset.univ.filter fun i : Fin d ↦ τ i = true).card = 0 then (1 : ℝ)
  else (2 : ℝ) ^ (((d : ℝ) + 1) / 2) *
    (2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ τ i = true).card

private lemma bernoulli_single_vertex_sum {d : ℕ} {q : ℝ} :
    ∑ τ : Fin d → Bool, vertWeight d τ * (∏ i : Fin d, if τ i = true then q else 1 - q) =
      (1 - q) ^ d + (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((1 + q) ^ d - (1 - q) ^ d) := by
  classical
  let c : (Fin d → Bool) → ℕ := fun τ ↦ (Finset.univ.filter fun i : Fin d ↦ τ i = true).card
  let p : (Fin d → Bool) → ℝ := fun τ ↦ ∏ i : Fin d, if τ i = true then q else 1 - q
  let f0 : Fin d → Bool := fun _ ↦ false; let C : ℝ := (2 : ℝ) ^ (((d : ℝ) + 1) / 2)
  have hsum_all : ∑ τ : Fin d → Bool, (2 : ℝ) ^ c τ * p τ = (1 + q) ^ d := by
    have hterm : ∀ τ, (2 : ℝ) ^ c τ * p τ = ∏ i : Fin d, if τ i = true then 2 * q else 1 - q :=
      fun τ ↦ by
        rw [show (2 : ℝ) ^ c τ = ∏ i : Fin d, if τ i = true then (2 : ℝ) else 1 by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one],
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by cases τ i <;> simp
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Bool) ↦ if b = true then 2 * q else 1 - q)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; congr 1; ring
  have hdecomp : ∀ τ : Fin d → Bool,
      vertWeight d τ * p τ = C * ((2 : ℝ) ^ c τ * p τ) + if τ = f0 then (1 - C) * p τ else 0 := by
    intro τ; by_cases h0 : τ = f0
    · subst h0; have hc0 : (Finset.univ.filter fun i : Fin d ↦ f0 i = true).card = 0 := by
        simp [f0]
      simp only [vertWeight, C, c, hc0, ↓reduceIte, pow_zero, one_mul]; ring
    · have hne : (Finset.univ.filter fun i : Fin d ↦ τ i = true).card ≠ 0 := fun hc0 ↦
        h0 <| funext fun i ↦ by
          cases hb : τ i with
          | false => rfl
          | true => exact (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hc0)
              (Finset.mem_univ i) hb).elim
      simp only [vertWeight, C, c, hne, ↓reduceIte, h0, add_zero]; ring
  change ∑ τ : Fin d → Bool, vertWeight d τ * p τ = _
  simp only [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hsum_all, show p f0 = (1 - q) ^ d by simp [p, f0]]; ring

private lemma prod_bernoulli_cylinder_prob {d : ℕ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {ι : Type*} [Fintype ι] (e : ι → EvenTreeVertex d) (he : Function.Injective e) (σ : ι → Bool) :
    (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q).real
      {y | ∀ i : ι, y (e i) = σ i} = ∏ i : ι, if σ i = true then q else 1 - q := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure hq
  have hind' := (iIndepFun_infinitePi (P := fun _ ↦ bernoulliBoolMeasure q) (X := fun _ b ↦ b)
    (fun _ ↦ measurable_id)).precomp he
  rw [show {y : EvenTreeVertex d → Bool | ∀ i : ι, y (e i) = σ i} =
      ⋂ i ∈ (Finset.univ : Finset ι), (fun y : EvenTreeVertex d → Bool ↦ y (e i)) ⁻¹' {σ i} by
      ext y; simp,
    measureReal_def, hind'.measure_inter_preimage_eq_mul Finset.univ (sets := fun i ↦ {σ i})
      (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply (e i)) MeasurableSet.of_discrete,
    Measure.infinitePi_map_eval]
  cases σ i <;> simp [ENNReal.toReal_ofReal hq.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]

private lemma prob_pertRootComp_inter_eq_le {d N₀ N : ℕ} (hd : 1 ≤ d) {q : ℝ}
    (hq_nn : 0 ≤ q) (hq_le : q ≤ 1 / (d : ℝ)) (Apos Aneg : Finset (TreeVertex d)) :
    ((cookieMeasure d).prod
      (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q)).real
      {p : CookieSpace d × (EvenTreeVertex d → Bool) |
        (∀ v, v ∈ Apos ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertPosUnion N₀ N p.1 p.2 v) ∧
        (∀ v, v ∈ Aneg ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertNegUnion N₀ N p.1 p.2 v)} ≤
      ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) ^ (Apos ∪ Aneg).card := by
  classical
  have hq : q ∈ Icc (0 : ℝ) 1 :=
    ⟨hq_nn, hq_le.trans (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity))⟩
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure hq
  let μY : Measure (EvenTreeVertex d → Bool) := Measure.infinitePi fun _ ↦ bernoulliBoolMeasure q
  let μP := (cookieMeasure d).prod μY
  have hcook_ae : ∀ᵐ p ∂μP, ∀ w : TreeVertex d, IsCookieVal (edgeCookie p.1 w) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_forall_isCookieVal_edgeCookie d)
  let A : Finset (TreeVertex d) := Apos ∪ Aneg
  let Aact : Finset (TreeVertex d) := A.filter fun v ↦ IsOddVertex v ∧ 2 * N₀ ≤ v.length + 1
  let evenChild : Aact × Fin d → EvenTreeVertex d := fun p ↦
    ⟨treeChild p.1.1 p.2, isEvenVertex_treeChild_iff.mpr (Finset.mem_filter.mp p.1.2).2.1⟩
  have hevenChild_inj : Function.Injective evenChild := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
    obtain ⟨rfl, rfl⟩ := treeChild_inj.mp (congrArg Subtype.val h); rfl
  let Cyl : (Aact → Fin d → Bool) → Set (EvenTreeVertex d → Bool) := fun σ ↦
    {y | ∀ (v : Aact) (i : Fin d), y (evenChild (v, i)) = σ v i}
  let Eevt : Set (CookieSpace d × (EvenTreeVertex d → Bool)) :=
    {p | (∀ v, v ∈ Apos ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertPosUnion N₀ N p.1 p.2 v) ∧
      (∀ v, v ∈ Aneg ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertNegUnion N₀ N p.1 p.2 v)}
  let E₂ : Finset (TreeVertex d) := (childBoundary Aneg).filter IsOddVertex
  have hcb_nr : ∀ (S : Finset (TreeVertex d)) u, u ∈ childBoundary S → u ≠ treeRoot d :=
    fun _ _ hu ↦ by
      obtain ⟨_, v, _, huc⟩ := mem_childBoundary_iff.mp hu
      obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc; exact treeChild_ne_treeRoot v i
  have hslice_le : ∀ σ : Aact → Fin d → Bool,
      μP.real (Eevt ∩ (Set.univ ×ˢ Cyl σ)) ≤
        ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card * (∏ v : Aact, vertWeight d (σ v)) *
          μY.real (Cyl σ) := fun σ ↦ by
    by_cases hne : ((Eevt ∩ (Set.univ ×ˢ Cyl σ)) ∩
        ({ω : CookieSpace d | ∀ w, IsCookieVal (edgeCookie ω w)} ×ˢ Set.univ)).Nonempty
    · obtain ⟨⟨ω₀, y₀⟩, ⟨h₀_evt, _, h₀_cyl⟩, h₀_cook, _⟩ := hne
      have hT_child_iff : ∀ {y}, y ∈ Cyl σ → ∀ {v}, v ∈ A → ∀ {u}, u ∈ treeChildren v →
          (IsPerturbedSite N₀ y u ↔
            ∃ (hv : v ∈ Aact) (i : Fin d), u = treeChild v i ∧ σ ⟨v, hv⟩ i = true) := by
        intro y hy v hvA u hu; obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu
        refine ⟨fun ⟨hev_u, hlen_u, hy_u⟩ ↦ ?_, fun ⟨hvact, j, heq, hσ⟩ ↦ ?_⟩
        · have hvact : v ∈ Aact := Finset.mem_filter.mpr
            ⟨hvA, isEvenVertex_treeChild_iff.mp hev_u, by simpa [treeChild_def] using hlen_u⟩
          exact ⟨hvact, i, rfl, (hy ⟨v, hvact⟩ i).symm.trans hy_u⟩
        · obtain rfl : i = j := by simpa [treeChild_def] using heq
          exact ⟨isEvenVertex_treeChild_iff.mpr (Finset.mem_filter.mp hvact).2.1,
            by simpa [treeChild_def] using (Finset.mem_filter.mp hvact).2.2,
            (hy ⟨v, hvact⟩ i).trans hσ⟩
      let F₀ : Finset (TreeVertex d) := (Apos.biUnion treeChildren).filter (IsPerturbedSite N₀ y₀)
      let D₀ : Finset (TreeVertex d) :=
        Aneg.filter fun v ↦ ∃ u ∈ treeChildren v, IsPerturbedSite N₀ y₀ u
      have hpos_ev : ∀ v ∈ Apos, IsEvenVertex v → (treeChildren v ∩ Apos).Nonempty :=
        fun v hv hev ↦ by
        obtain ⟨hv_K, n, hn0, hnN, hvn⟩ := (h₀_evt.1 v).mp hv
        have hvlt := length_lt_of_pert_not_T hn0 (Or.inl hvn)
          (mem_pertRootComp_iff.mp hv_K v List.prefix_rfl).2
        obtain ⟨_, τ, hτ, hpos⟩ := hvn
        obtain ⟨u, huc, hulen, hupos⟩ := (boundaryGameValueAt_rules hd h₀_cook hτ.1).1 hvlt hev hpos
        obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc
        have hu_U : PertPosUnion N₀ N ω₀ y₀ (treeChild v i) := ⟨n, hn0, hnN, hulen, τ, hτ, hupos⟩
        exact ⟨_, Finset.mem_inter.mpr ⟨huc, (h₀_evt.1 _).mpr ⟨treeChild_mem_pertRootComp hv_K
          (Or.inl hu_U) (not_isPerturbedSite_of_odd (isOddVertex_treeChild_iff.mpr hev)), hu_U⟩⟩⟩
      have hneg_odd : ∀ v ∈ Aneg \ D₀, IsOddVertex v → (treeChildren v ∩ (Aneg \ D₀)).Nonempty :=
        fun v hv hodd ↦ by
          obtain ⟨hv_neg, hv_notD⟩ := Finset.mem_sdiff.mp hv
          obtain ⟨hv_K, n, hn0, hnN, hlen, τ, hτ, hltv⟩ := (h₀_evt.2 v).mp hv_neg
          obtain ⟨u, huc, hulen, hult⟩ :=
            (boundaryGameValueAt_rules hd h₀_cook hτ.1).2.1 hlen hodd hltv
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp huc
          have hu_U : PertNegUnion N₀ N ω₀ y₀ (treeChild v i) := ⟨n, hn0, hnN, hulen, τ, hτ, hult⟩
          have hu_K := treeChild_mem_pertRootComp hv_K (Or.inr hu_U)
            (fun huT ↦ hv_notD (Finset.mem_filter.mpr ⟨hv_neg, _, huc, huT⟩))
          refine ⟨_, Finset.mem_inter.mpr ⟨huc, Finset.mem_sdiff.mpr
            ⟨(h₀_evt.2 _).mpr ⟨hu_K, hu_U⟩, fun huD ↦ ?_⟩⟩⟩
          obtain ⟨_, w, hwc, hwT⟩ := Finset.mem_filter.mp huD
          obtain ⟨j, rfl⟩ := mem_treeChildren_iff.mp hwc
          exact not_isPerturbedSite_of_odd
            (isOddVertex_treeChild_iff.mpr (isEvenVertex_treeChild_iff.mpr hodd)) hwT
      let E₁ : Finset (TreeVertex d) := ((childBoundary Apos).filter IsEvenVertex) \ F₀
      have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦
        not_isOddVertex_iff.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
          (Finset.mem_filter.mp h2).2
      have hsub_ae : ∀ᵐ p ∂μP, p ∈ Eevt ∩ (Set.univ ×ˢ Cyl σ) →
          p ∈ {ω : CookieSpace d | (∀ u ∈ E₁, edgeCookie ω u = 1) ∧
            (∀ u ∈ E₂, edgeCookie ω u = -1)} ×ˢ Cyl σ := by
        filter_upwards [hcook_ae] with ⟨ω, y⟩ hω ⟨h_evt, _, hy_cyl⟩
        refine ⟨⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩, hy_cyl⟩
        · obtain ⟨hu_b, hu_notF⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨hu_cb, hev_u⟩ := Finset.mem_filter.mp hu_b
          obtain ⟨hu_not_pos, v, hv_pos, hu_child⟩ := mem_childBoundary_iff.mp hu_cb
          have hu_notT : ¬IsPerturbedSite N₀ y u := fun huT ↦
            hu_notF (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv_pos, hu_child⟩,
              (hT_child_iff h₀_cyl (Finset.mem_union_left _ hv_pos) hu_child).mpr
                ((hT_child_iff hy_cyl (Finset.mem_union_left _ hv_pos) hu_child).mp huT)⟩)
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
          have hodd_v : IsOddVertex v := isEvenVertex_treeChild_iff.mp hev_u
          obtain ⟨hv_K, n, hn0, hnN, hlen, τ, hτ, hpos⟩ := (h_evt.1 v).mp hv_pos
          refine (boundaryGameValueAt_rules hd hω hτ.1).2.2.1 hlen hodd_v hpos hu_child
            (le_of_not_gt fun hgt ↦ hu_not_pos ?_)
          have hvlt : v.length < 2 * n := hlen.lt_of_ne fun heq ↦ absurd (heq ▸ even_two_mul n)
            (by simpa [isEvenVertex_iff, vertexHeight_def] using not_isEvenVertex_iff.mpr hodd_v)
          have hu_U : PertPosUnion N₀ N ω y (treeChild v i) :=
            ⟨n, hn0, hnN, by simp [treeChild_def]; omega, τ, hτ, hgt⟩
          exact (h_evt.1 _).mpr ⟨treeChild_mem_pertRootComp hv_K (Or.inl hu_U) hu_notT, hu_U⟩
        · obtain ⟨hu_cb, hodd_u⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu_not_neg, v, hv_neg, hu_child⟩ := mem_childBoundary_iff.mp hu_cb
          obtain ⟨i, rfl⟩ := mem_treeChildren_iff.mp hu_child
          have hev_v : IsEvenVertex v := isOddVertex_treeChild_iff.mp hodd_u
          obtain ⟨hv_K, n, hn0, hnN, hvn⟩ := (h_evt.2 v).mp hv_neg
          have hvlt := length_lt_of_pert_not_T hn0 (Or.inr hvn)
            (mem_pertRootComp_iff.mp hv_K v List.prefix_rfl).2
          obtain ⟨_, τ, hτ, hltv⟩ := hvn
          refine (boundaryGameValueAt_rules hd hω hτ.1).2.2.2 hvlt hev_v hltv hu_child
            (le_of_not_gt fun hlt' ↦ hu_not_neg ?_)
          have hu_U : PertNegUnion N₀ N ω y (treeChild v i) :=
            ⟨n, hn0, hnN, by simp [treeChild_def]; omega, τ, hτ, hlt'⟩
          exact (h_evt.2 _).mpr ⟨treeChild_mem_pertRootComp hv_K (Or.inr hu_U)
            (not_isPerturbedSite_of_odd hodd_u), hu_U⟩
      have hprob_rect : μP.real (Eevt ∩ (Set.univ ×ˢ Cyl σ)) ≤
          ((1 / 2 : ℝ)) ^ (E₁.card + E₂.card) * μY.real (Cyl σ) := by
        have hm := ENNReal.toReal_mono (measure_ne_top μP _) (measure_mono_ae hsub_ae)
        rw [← measureReal_def, ← measureReal_def, measureReal_def μP (_ ×ˢ _), Measure.prod_prod,
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          cookie_event_prob_eq E₁ E₂ (fun u hu ↦ hcb_nr _ u (Finset.mem_filter.mp
            (Finset.mem_sdiff.mp hu).1).1) (fun u hu ↦ hcb_nr _ u (Finset.mem_filter.mp hu).1)
            hdisj] at hm
        exact hm
      have hiso1 : ((d : ℝ) - 1) / 2 * (Apos.card : ℝ) - (F₀.card : ℝ) ≤ (E₁.card : ℝ) := by
        have hpos := (card_childBoundary_even_ge hpos_ev).2.trans
          (card_childBoundary_even_ge hpos_ev).1
        have hcr : (((childBoundary Apos).filter IsEvenVertex).card : ℝ) ≤
            (E₁.card : ℝ) + (F₀.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card fun u hu ↦ if huF : u ∈ F₀ then
            Finset.mem_union_right _ huF else
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huF⟩)).trans
            (Finset.card_union_le E₁ F₀)
        linarith
      have hiso2 : ((d : ℝ) - 1) / 2 * (Aneg.card : ℝ) - ((d : ℝ) + 1) / 2 * (D₀.card : ℝ) ≤
          (E₂.card : ℝ) := by
        have hneg := (card_childBoundary_odd_ge hd hneg_odd).2.trans
          (card_childBoundary_odd_ge hd hneg_odd).1
        have hcr : (((childBoundary (Aneg \ D₀)).filter IsOddVertex).card : ℝ) ≤
            (E₂.card : ℝ) + (D₀.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card fun u hu ↦ by
            obtain ⟨hcb, hodd_u⟩ := Finset.mem_filter.mp hu
            obtain ⟨hu_not, v, hv, huc⟩ := mem_childBoundary_iff.mp hcb
            by_cases huA : u ∈ Aneg
            · exact Finset.mem_union_right _ (by
                by_contra huD; exact hu_not (Finset.mem_sdiff.mpr ⟨huA, huD⟩))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨mem_childBoundary_iff.mpr ⟨huA, v, (Finset.mem_sdiff.mp hv).1, huc⟩,
                  hodd_u⟩)).trans
            (Finset.card_union_le E₂ D₀)
        have hD_sub : D₀ ⊆ Aneg := Finset.filter_subset _ _
        rw [show ((Aneg \ D₀).card : ℝ) = (Aneg.card : ℝ) - (D₀.card : ℝ) by
          rw [Finset.card_sdiff_of_subset hD_sub,
            Nat.cast_sub (Finset.card_le_card hD_sub)]] at hneg
        linarith
      let c_σ : Aact → ℕ := fun v ↦ (Finset.univ.filter fun i : Fin d ↦ σ v i = true).card
      have hF_le : F₀.card ≤ ∑ v : Aact, c_σ v := by
        have hsub : F₀ ⊆ (Finset.univ : Finset Aact).biUnion fun v ↦
            (Finset.univ.filter fun i : Fin d ↦ σ v i = true).image (treeChild v.1) := fun u hu ↦ by
          obtain ⟨huc, huT⟩ := Finset.mem_filter.mp hu
          obtain ⟨v, hv, hvc⟩ := Finset.mem_biUnion.mp huc
          obtain ⟨hvact, i, rfl, hσi⟩ :=
            (hT_child_iff h₀_cyl (Finset.mem_union_left _ hv) hvc).mp huT
          exact Finset.mem_biUnion.mpr ⟨⟨v, hvact⟩, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσi⟩, rfl⟩⟩
        exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      have hD_le : D₀.card ≤ ∑ v : Aact, if c_σ v = 0 then 0 else 1 := by
        have hsub : D₀ ⊆ ((Finset.univ : Finset Aact).filter fun v ↦ c_σ v ≠ 0).image
            (Subtype.val : Aact → TreeVertex d) := fun v hv ↦ by
          obtain ⟨hv_neg, u, huc, huT⟩ := Finset.mem_filter.mp hv
          obtain ⟨hvact, i, _, hσi⟩ :=
            (hT_child_iff h₀_cyl (Finset.mem_union_right _ hv_neg) huc).mp huT
          exact Finset.mem_image.mpr ⟨⟨v, hvact⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσi⟩⟩).ne'⟩, rfl⟩
        refine ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq ?_
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : c_σ v = 0 <;> simp [h]
      have hpow_le : ((1 / 2 : ℝ)) ^ (E₁.card + E₂.card) ≤
          ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card * ∏ v : Aact, vertWeight d (σ v) := by
        have hA_card : (A.card : ℝ) ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
          exact_mod_cast Finset.card_union_le Apos Aneg
        have hF_r : (F₀.card : ℝ) ≤ ∑ v : Aact, (c_σ v : ℝ) := by exact_mod_cast hF_le
        have hD_r : (D₀.card : ℝ) ≤ ∑ v : Aact, (if c_σ v = 0 then (0 : ℝ) else 1) := by
          rw [show (∑ v : Aact, if c_σ v = 0 then (0 : ℝ) else 1) =
            ((∑ v : Aact, if c_σ v = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) by
              push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
          exact_mod_cast hD_le
        have hexp_bound : ((d : ℝ) - 1) / 2 * (A.card : ℝ) -
            (∑ v : Aact, ((c_σ v : ℝ) + ((d : ℝ) + 1) / 2 * (if c_σ v = 0 then (0 : ℝ) else 1))) ≤
            ((E₁.card + E₂.card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        have hprod_eq : ∏ v : Aact, vertWeight d (σ v) =
            (2 : ℝ) ^ (∑ v : Aact, ((c_σ v : ℝ) +
              ((d : ℝ) + 1) / 2 * (if c_σ v = 0 then (0 : ℝ) else 1))) := by
          rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine Finset.prod_congr rfl fun v _ ↦ ?_; dsimp only [vertWeight, c_σ]
          by_cases hc : (Finset.univ.filter fun i : Fin d ↦ σ v i = true).card = 0
          · simp [hc]
          · simp only [hc, ↓reduceIte, mul_one]
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
        rw [hprod_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), one_div, inv_eq_one_div,
          ← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact hprob_rect.trans (mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hnull : μP (Eevt ∩ (Set.univ ×ˢ Cyl σ)) = 0 :=
        measure_mono_null (t := {p | ¬∀ w : TreeVertex d, IsCookieVal (edgeCookie p.1 w)})
          (fun p hp hcook ↦ by
            have : p ∈ (Eevt ∩ (Set.univ ×ˢ Cyl σ)) ∩
                ({ω : CookieSpace d | ∀ w, IsCookieVal (edgeCookie ω w)} ×ˢ Set.univ) :=
              ⟨hp, hcook, trivial⟩
            rwa [hne] at this) (ae_iff.mp hcook_ae)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun v _ ↦ by dsimp [vertWeight]; split_ifs <;> positivity))
        measureReal_nonneg
  have hCyl_prob : ∀ σ : Aact → Fin d → Bool,
      μY.real (Cyl σ) = ∏ v : Aact, ∏ i : Fin d, if σ v i = true then q else 1 - q := fun σ ↦ by
    rw [show Cyl σ = {y | ∀ p : Aact × Fin d, y (evenChild p) = σ p.1 p.2} by
        ext y; simp [Cyl, Prod.forall],
      prod_bernoulli_cylinder_prob hq evenChild hevenChild_inj (fun p ↦ σ p.1 p.2),
      Fintype.prod_prod_type]
  have hcov : Eevt ⊆ ⋃ σ ∈ (Finset.univ : Finset (Aact → Fin d → Bool)),
      Eevt ∩ (Set.univ ×ˢ Cyl σ) := fun p hp ↦ Set.mem_biUnion
    (Finset.mem_univ (fun v i ↦ p.2 (evenChild (v, i)))) ⟨hp, trivial, fun _ _ ↦ rfl⟩
  have hsum_le : μP.real Eevt ≤ ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card *
      ((1 - q) ^ d + (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((1 + q) ^ d - (1 - q) ^ d)) ^ Aact.card :=
    calc μP.real Eevt
      _ ≤ ∑ σ : Aact → Fin d → Bool, μP.real (Eevt ∩ (Set.univ ×ˢ Cyl σ)) :=
          (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ σ : Aact → Fin d → Bool, ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card *
            (∏ v : Aact, vertWeight d (σ v)) * μY.real (Cyl σ) :=
          Finset.sum_le_sum fun σ _ ↦ hslice_le σ
      _ = ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2)) ^ A.card * ∑ σ : Aact → Fin d → Bool,
            ∏ v : Aact, (vertWeight d (σ v) * ∏ i : Fin d, if σ v i = true then q else 1 - q) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hCyl_prob σ, mul_assoc, ← Finset.prod_mul_distrib]
      _ = _ := by
          rw [← Fintype.prod_sum (fun (_ : Aact) (τ : Fin d → Bool) ↦
            vertWeight d τ * ∏ i : Fin d, if τ i = true then q else 1 - q),
            Finset.prod_const, Finset.card_univ, Fintype.card_coe, bernoulli_single_vertex_sum]
  have h2pos : 0 ≤ (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by positivity
  have h1q_le1 : (1 - q) ^ d ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
  have h1q_nn : 0 ≤ (1 - q) ^ d := pow_nonneg (by linarith [hq.2]) d
  have h1q_le_p : (1 - q) ^ d ≤ (1 + q) ^ d :=
    pow_le_pow_left₀ (by linarith [hq.2]) (by linarith [hq.1]) d
  have hprod_le := (pow_le_pow_left₀ (by nlinarith)
    (by nlinarith [one_add_pow_sub_one_sub_pow_le hq_nn hq_le] :
      (1 - q) ^ d + (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * ((1 + q) ^ d - (1 - q) ^ d) ≤
        1 + 4 * q * (d : ℝ) * (2 : ℝ) ^ (((d : ℝ) + 1) / 2)) Aact.card).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
      (Finset.card_le_card (Finset.filter_subset _ _)))
  have hmul2 : (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * (2 : ℝ) ^ (((d : ℝ) + 1) / 2) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -((d : ℝ) - 1) / 2 + ((d : ℝ) + 1) / 2 = 1 by ring, Real.rpow_one]
  refine (hsum_le.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))).trans_eq ?_
  rw [← mul_pow]; congr 1
  calc _ = (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 4 * q * (d : ℝ) *
        ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * (2 : ℝ) ^ (((d : ℝ) + 1) / 2)) := by ring
    _ = _ := by rw [hmul2]; ring

private lemma card_union_pairs_le' {α : Type*} [DecidableEq α] (A : Finset α) :
    ((A.powerset ×ˢ A.powerset).filter
      fun p : Finset α × Finset α ↦ p.1 ∪ p.2 = A).card ≤ 3 ^ A.card := by
  let enc : Finset α × Finset α → (A → Fin 3) := fun p v ↦
    if v.1 ∈ p.1 then if v.1 ∈ p.2 then 2 else 0 else 1
  refine (Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _)
    fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).trans (by simp)
  have h1 := Finset.mem_filter.mp hp₁; have h2 := Finset.mem_filter.mp hp₂
  have hs1 := Finset.mem_product.mp h1.1; have hs2 := Finset.mem_product.mp h2.1
  refine Prod.ext (Finset.ext fun v ↦ ?_) (Finset.ext fun v ↦ ?_) <;> by_cases hvA : v ∈ A
  · have hv := congrFun heq ⟨v, hvA⟩; dsimp only [enc] at hv
    by_cases a : v ∈ p₁.1 <;> by_cases b : v ∈ p₁.2 <;>
      by_cases c : v ∈ p₂.1 <;> by_cases d : v ∈ p₂.2 <;> simp [a, b, c, d] at hv ⊢
  · exact ⟨fun h ↦ (hvA (Finset.mem_powerset.mp hs1.1 h)).elim,
      fun h ↦ (hvA (Finset.mem_powerset.mp hs2.1 h)).elim⟩
  · have hv := congrFun heq ⟨v, hvA⟩; dsimp only [enc] at hv
    have hu1 : v ∈ p₁.1 ∪ p₁.2 := h1.2.symm ▸ hvA
    have hu2 : v ∈ p₂.1 ∪ p₂.2 := h2.2.symm ▸ hvA
    by_cases a : v ∈ p₁.1 <;> by_cases b : v ∈ p₁.2 <;>
      by_cases c : v ∈ p₂.1 <;> by_cases d : v ∈ p₂.2 <;> simp [a, b, c, d] at hv hu1 hu2 ⊢
  · exact ⟨fun h ↦ (hvA (Finset.mem_powerset.mp hs1.2 h)).elim,
      fun h ↦ (hvA (Finset.mem_powerset.mp hs2.2 h)).elim⟩

private lemma connected_induce_of_prefix_closed' {d : ℕ} {A : Finset (TreeVertex d)}
    (hroot : treeRoot d ∈ A) (hpref : ∀ v ∈ A, ∀ u : TreeVertex d, u <+: v → u ∈ A) :
    ((dAryTreeGraph d).induce (A : Set (TreeVertex d))).Connected := by
  let G := (dAryTreeGraph d).induce (A : Set (TreeVertex d))
  have hreach : ∀ k (v : TreeVertex d) (hv : v ∈ A),
      v.length = k → G.Reachable ⟨treeRoot d, hroot⟩ ⟨v, hv⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro v hv hl; obtain rfl : v = treeRoot d := by
        rw [treeRoot_def]; exact List.eq_nil_of_length_eq_zero hl
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro v hv hl
      have hne : v ≠ treeRoot d := fun h ↦ by rw [h, treeRoot_def] at hl; simp at hl
      obtain ⟨i, hi⟩ := exists_treeChild_treeParent hne
      have hp : treeParent v ∈ A := hpref v hv _ ⟨[i], by simpa [treeChild_def] using hi.symm⟩
      have hpl : (treeParent v).length = k := by
        have := vertexHeight_treeParent hne; rw [vertexHeight_def, vertexHeight_def] at this; omega
      have hstep : G.Adj ⟨treeParent v, hp⟩ ⟨v, hv⟩ := dAryTreeGraph_adj_treeParent hne
      exact (ih _ hp hpl).trans hstep.reachable
  have : Nonempty (A : Set (TreeVertex d)) := ⟨⟨treeRoot d, hroot⟩⟩
  exact ⟨fun u v ↦ (hreach u.1.length u.1 u.2 rfl).symm.trans (hreach v.1.length v.1 v.2 rfl)⟩

private lemma prob_pertRootComp_card_eq_le {d N₀ N : ℕ} (hd : 1 ≤ d) {q : ℝ}
    (hq_nn : 0 ≤ q) (hq_le : q ≤ 1 / (d : ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    ((cookieMeasure d).prod
      (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q)).real
      {p : CookieSpace d × (EvenTreeVertex d → Bool) | (pertRootComp N₀ N p.1 p.2).card = k} ≤
      ((3 * Real.exp 1 * (d : ℝ)) * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ))) ^ k := by
  classical
  have hq : q ∈ Icc (0 : ℝ) 1 :=
    ⟨hq_nn, hq_le.trans (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity))⟩
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure hq
  let μP := (cookieMeasure d).prod
    (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q)
  have hA_bound : ∀ A : Finset (TreeVertex d),
      μP.real {p | pertRootComp N₀ N p.1 p.2 = A} ≤
        (3 : ℝ) ^ A.card * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) ^ A.card := fun A ↦ by
    let pairs := (A.powerset ×ˢ A.powerset).filter
      fun p : Finset (TreeVertex d) × Finset (TreeVertex d) ↦ p.1 ∪ p.2 = A
    have hsub : {p : CookieSpace d × (EvenTreeVertex d → Bool) | pertRootComp N₀ N p.1 p.2 = A} ⊆
        ⋃ pr ∈ pairs, {p |
          (∀ v, v ∈ pr.1 ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertPosUnion N₀ N p.1 p.2 v) ∧
          (∀ v, v ∈ pr.2 ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertNegUnion N₀ N p.1 p.2 v)} := by
      intro p hp; change pertRootComp N₀ N p.1 p.2 = A at hp
      let pr := ((pertRootComp N₀ N p.1 p.2).filter (PertPosUnion N₀ N p.1 p.2),
        (pertRootComp N₀ N p.1 p.2).filter (PertNegUnion N₀ N p.1 p.2))
      have hpr_mem : pr ∈ pairs := by
        simp only [pairs, pr, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        refine ⟨⟨hp ▸ Finset.filter_subset _ _, hp ▸ Finset.filter_subset _ _⟩,
          Finset.ext fun v ↦ ?_⟩
        simp only [Finset.mem_union, Finset.mem_filter, hp]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
          (mem_pertRootComp_iff.mp (hp.symm ▸ hv) v List.prefix_rfl).1.imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
      exact Set.mem_biUnion hpr_mem ⟨fun v ↦ by simp [pr], fun v ↦ by simp [pr]⟩
    calc μP.real {p | pertRootComp N₀ N p.1 p.2 = A}
      _ ≤ ∑ pr ∈ pairs, μP.real {p |
            (∀ v, v ∈ pr.1 ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertPosUnion N₀ N p.1 p.2 v) ∧
            (∀ v, v ∈ pr.2 ↔ v ∈ pertRootComp N₀ N p.1 p.2 ∧ PertNegUnion N₀ N p.1 p.2 v)} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _pr ∈ pairs, ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) ^ A.card :=
          Finset.sum_le_sum fun pr hpr ↦ by
            simpa [(Finset.mem_filter.mp hpr).2] using
              prob_pertRootComp_inter_eq_le (N₀ := N₀) (N := N) hd hq_nn hq_le pr.1 pr.2
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_union_pairs_le' A) (by positivity)
  have hsub : {p : CookieSpace d × (EvenTreeVertex d → Bool) |
      (pertRootComp N₀ N p.1 p.2).card = k} ⊆
      ⋃ A ∈ rootedConnectedFinsets d k, {p | pertRootComp N₀ N p.1 p.2 = A} := fun p hp ↦ by
    change (pertRootComp N₀ N p.1 p.2).card = k at hp
    have hroot : treeRoot d ∈ pertRootComp N₀ N p.1 p.2 := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (pertRootComp N₀ N p.1 p.2).card)
      rw [mem_pertRootComp_iff] at hv ⊢; intro u hu
      obtain rfl : u = treeRoot d := by
        simpa [treeRoot_def] using List.prefix_nil.mp (by simpa [treeRoot_def] using hu)
      exact hv (treeRoot d) (by simp [treeRoot_def])
    exact Set.mem_biUnion (mem_rootedConnectedFinsets_iff.mpr ⟨hroot, hp,
      connected_induce_of_prefix_closed' hroot fun v hv u huv ↦ by
        rw [mem_pertRootComp_iff] at hv ⊢; exact fun w hwu ↦ hv w (hwu.trans huv)⟩) rfl
  calc μP.real {p | (pertRootComp N₀ N p.1 p.2).card = k}
    _ ≤ ∑ A ∈ rootedConnectedFinsets d k, μP.real {p | pertRootComp N₀ N p.1 p.2 = A} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _A ∈ rootedConnectedFinsets d k,
          (3 : ℝ) ^ k * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) ^ k :=
        Finset.sum_le_sum fun A hA ↦ by
          simpa [(mem_rootedConnectedFinsets_iff.mp hA).2.1] using hA_bound A
    _ ≤ (Real.exp 1 * (d : ℝ)) ^ k *
          ((3 : ℝ) ^ k * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ)) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_rootedConnectedFinsets_le hd k) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

private lemma ae_stability2_canonical {d : ℕ} (hd : 15 ≤ d) {q : ℝ}
    (hq_nn : 0 ≤ q) (hq_le : q ≤ stabilityEps d) :
    ∀ᵐ p ∂((cookieMeasure d).prod
      (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q)),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ τ : TreeVertex d → ℤ,
        AllowedBoundary p.2 τ → boundaryGameValueAt τ n p.1 (treeRoot d) = gameValue N p.1 := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure ⟨hq_nn, hq_le.trans (stabilityEps_le_one hd)⟩
  let μP := (cookieMeasure d).prod
    (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q)
  let r : ℝ := (3 * Real.exp 1 * (d : ℝ)) * ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2) + 8 * q * (d : ℝ))
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := perturbed_ratio_lt_one hd hq_le
  have hgt_bound : ∀ N₀ N k : ℕ,
      μP.real {p | k < (pertRootComp N₀ N p.1 p.2).card} ≤ r ^ (k + 1) / (1 - r) := fun N₀ N k ↦ by
    let M : ℕ := (treeBall d (2 * N)).card
    have hsub : {p : CookieSpace d × (EvenTreeVertex d → Bool) |
        k < (pertRootComp N₀ N p.1 p.2).card} ⊆
        ⋃ j ∈ Finset.Ico (k + 1) (M + 1), {p | (pertRootComp N₀ N p.1 p.2).card = j} :=
      fun p hp ↦ Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hp, Nat.lt_succ_of_le <|
        Finset.card_le_card fun v hv ↦ by
          rcases (mem_pertRootComp_iff.mp hv v List.prefix_rfl).1 with
            ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
            exact mem_treeBall_iff.mpr (by rw [vertexHeight_def]; omega)⟩) rfl
    calc μP.real {p | k < (pertRootComp N₀ N p.1 p.2).card}
      _ ≤ ∑ j ∈ Finset.Ico (k + 1) (M + 1), r ^ j :=
          ((measureReal_mono hsub (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le _ _)).trans
            (Finset.sum_le_sum fun j hj ↦ prob_pertRootComp_card_eq_le (by omega) hq_nn
              (hq_le.trans (stabilityEps_le_inv d)) (by have := (Finset.mem_Ico.mp hj).1; omega))
      _ ≤ r ^ (k + 1) / (1 - r) := by
          by_cases hkm : k + 1 ≤ M + 1
          · rw [Finset.sum_Ico_eq_sum_range,
              show ∑ j ∈ Finset.range (M + 1 - (k + 1)), r ^ (k + 1 + j) =
                r ^ (k + 1) * ∑ j ∈ Finset.range (M + 1 - (k + 1)), r ^ j by
                simp_rw [pow_add, Finset.mul_sum],
              geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
            exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (by linarith [pow_nonneg hr_nn (M + 1 - (k + 1))] : 1 - r ^ (M + 1 - (k + 1)) ≤ 1)
              (by linarith)) (pow_nonneg hr_nn _)).trans_eq (by ring)
          · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
            exact div_nonneg (pow_nonneg hr_nn _) (by linarith)
  let Good : Set (CookieSpace d × (EvenTreeVertex d → Bool)) :=
    {p | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ τ : TreeVertex d → ℤ,
      AllowedBoundary p.2 τ → boundaryGameValueAt τ n p.1 (treeRoot d) = gameValue N p.1}
  have hbad_le : ∀ N₀ : ℕ, 1 ≤ N₀ → μP.real Goodᶜ ≤ r ^ (2 * N₀) / (1 - r) := fun N₀ hN₀ ↦ by
    let BadK : Set (CookieSpace d × (EvenTreeVertex d → Bool)) :=
      {p | ¬(pertInfRootComp N₀ p.1 p.2 ⊆ (treeBall d (2 * N₀ - 2) : Set (TreeVertex d)))}
    have hsub_ae : ∀ᵐ p ∂μP, p ∈ Goodᶜ → p ∈ BadK := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_forall_isCookieVal_edgeCookie d)] with p hc hp hK
      exact hp ⟨N₀, boundaryGameValueAt_stabilizes_of_pertInfRootComp_subset (by omega) hc hN₀ hK⟩
    have hBadK_sub : BadK ⊆
        ⋃ N : ℕ, {p | 2 * N₀ - 1 < (pertRootComp N₀ N p.1 p.2).card} := fun p hp ↦ by
      have ⟨v, hvK, hv_out⟩ : ∃ v ∈ pertInfRootComp N₀ p.1 p.2, v ∉ treeBall d (2 * N₀ - 2) := by
        by_contra hall; push Not at hall; exact hp hall
      have hvlen : 2 * N₀ - 1 ≤ v.length := by
        rw [mem_treeBall_iff, vertexHeight_def, not_le] at hv_out; omega
      dsimp only [pertInfRootComp] at hvK
      rw [rootConnectedComp_def] at hvK
      choose fn hfn0 hfn using fun m : Fin (v.length + 1) ↦
        (hvK (v.take m.1) (List.take_prefix m.1 v)).1
      let N : ℕ := (Finset.univ : Finset (Fin (v.length + 1))).sup fn
      have hv_in : v ∈ pertRootComp N₀ N p.1 p.2 := by
        rw [mem_pertRootComp_iff]; intro u hu
        have hm : u.length < v.length + 1 := Nat.lt_succ_of_le hu.length_le
        have hfu := hfn ⟨u.length, hm⟩
        rw [show v.take u.length = u by rcases hu with ⟨t, rfl⟩; exact List.take_left] at hfu
        exact ⟨hfu.imp (⟨_, hfn0 ⟨u.length, hm⟩, Finset.le_sup (Finset.mem_univ _), ·⟩)
          (⟨_, hfn0 ⟨u.length, hm⟩, Finset.le_sup (Finset.mem_univ _), ·⟩), (hvK u hu).2⟩
      have hcard_ge : v.length + 1 ≤ (pertRootComp N₀ N p.1 p.2).card := by
        have hinj : Set.InjOn (fun m : ℕ ↦ v.take m) (Finset.range (v.length + 1)) :=
          fun a ha b hb heq ↦ by
            simpa [List.length_take, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),
              Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)] using congrArg List.length heq
        rw [← Finset.card_range (v.length + 1), ← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card fun u hu ↦ by
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu
          rw [mem_pertRootComp_iff] at hv_in ⊢
          exact fun w hw ↦ hv_in w (hw.trans (List.take_prefix m v))
      exact Set.mem_iUnion.mpr ⟨N, show 2 * N₀ - 1 < (pertRootComp N₀ N p.1 p.2).card by omega⟩
    have hlim : Tendsto
        (fun N : ℕ ↦ μP.real {p | 2 * N₀ - 1 < (pertRootComp N₀ N p.1 p.2).card})
        atTop (𝓝 (μP.real (⋃ N : ℕ, {p | 2 * N₀ - 1 < (pertRootComp N₀ N p.1 p.2).card}))) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal (measure_ne_top μP _)).comp
          (tendsto_measure_iUnion_atTop (s := fun N : ℕ ↦
            {p : CookieSpace d × (EvenTreeVertex d → Bool) |
              2 * N₀ - 1 < (pertRootComp N₀ N p.1 p.2).card})
            fun _ _ hMN _ hp ↦ lt_of_lt_of_le hp (Finset.card_le_card (pertRootComp_mono hMN _ _)))
    exact (ENNReal.toReal_mono (measure_ne_top μP _) (measure_mono_ae hsub_ae)).trans
      ((measureReal_mono hBadK_sub (measure_ne_top _ _)).trans
        (le_of_tendsto hlim (Eventually.of_forall fun N ↦ by
          simpa [show (2 * N₀ - 1) + 1 = 2 * N₀ by omega] using hgt_bound N₀ N (2 * N₀ - 1))))
  have hlim0 : Tendsto (fun N₀ : ℕ ↦ r ^ (2 * N₀) / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)).div_const (1 - r)
  have hreal0 : μP.real Goodᶜ = 0 :=
    le_antisymm (ge_of_tendsto hlim0 (eventually_atTop.mpr ⟨1, hbad_le⟩)) measureReal_nonneg
  rw [measureReal_def] at hreal0
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _))

/-- Pull back an almost-everywhere property along an a.e.-measurable map with known pushforward. -/
theorem ae_comp_of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {ν : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : AEMeasurable f P)
    (hmap : P.map f = ν) {Q : Ω₂ → Prop} (hQ : ∀ᵐ y ∂ν, Q y) : ∀ᵐ x ∂P, Q (f x) := by
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  rw [ae_iff]
  refine measure_mono_null (t := f ⁻¹' s) (fun x hx ↦ hs_sub hx) ?_
  rw [← Measure.map_apply_of_aemeasurable hf hs_meas, hmap, hs_null]

/-- **Quantitative Bernoulli perturbation stability (`thm:stability2`)**: for $d \ge 15$ and any
$q \in [0, \mathrm{stabilityEps}(d)]$, if $(X, (Y_v))$ consists of i.i.d. edge cookies $X$ and
an independent i.i.d. $\mathrm{Bernoulli}(q)$ field $(Y_v)$ on even vertices of $\mathbb{T}_d$,
then a.s. there exists $N$ with $V_n^\tau(\rho) = V_N(\rho)$ for all $n \ge N$ and all even-valued
$\tau$ vanishing wherever $Y_v = \mathrm{false}$. -/
theorem thm_stability2_of_le {d : ℕ} (hd : 15 ≤ d) {q : ℝ}
    (hq_nn : 0 ≤ q) (hq_le : q ≤ stabilityEps d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → CookieSpace d} {Y : EvenTreeVertex d → Ω → Bool}
    (hX : HasLaw X (cookieMeasure d) P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ v : EvenTreeVertex d, HasLaw (Y v) (bernoulliBoolMeasure q) P)
    (hXY : IndepFun X (fun ω v ↦ Y v ω) P) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ τ : TreeVertex d → ℤ,
      (∀ v : TreeVertex d, IsEvenVertex v → Even (τ v)) →
      (∀ v : TreeVertex d, ∀ hv : IsEvenVertex v, Y ⟨v, hv⟩ ω = false → τ v = 0) →
      boundaryGameValueAt τ n (X ω) (treeRoot d) = gameValue N (X ω) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure q) :=
    isProbabilityMeasure_bernoulliBoolMeasure ⟨hq_nn, hq_le.trans (stabilityEps_le_one hd)⟩
  have hY_aem : AEMeasurable (fun ω v ↦ Y v ω) P :=
    aemeasurable_pi_iff.mpr fun v ↦ (hY_law v).aemeasurable
  have hmap : P.map (fun ω ↦ (X ω, fun v ↦ Y v ω)) =
      (cookieMeasure d).prod
        (Measure.infinitePi fun (_ : EvenTreeVertex d) ↦ bernoulliBoolMeasure q) := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY_aem, hX.map_eq,
      (hY_indep.hasLaw_infinitePi hY_law hY_aem).map_eq]
  filter_upwards [ae_comp_of_map_eq (hX.aemeasurable.prodMk hY_aem) hmap
    (ae_stability2_canonical hd hq_nn hq_le)] with ω ⟨N, hN⟩
  exact ⟨N, fun n hn τ hτ1 hτ2 ↦ hN n hn τ ⟨hτ1, hτ2⟩⟩

/-- **Random Bernoulli boundary stability (`thm:stability2`)**: for $d \ge 15$, there exists
$\varepsilon \in (0, 1]$ such that for any i.i.d. $\mathrm{Bernoulli}(\varepsilon)$ field $(Y_v)$
on even vertices independent of $X$, a.s. there exists $N$ with $V_n^\tau(\rho) = V_N(\rho)$ for
all $n \ge N$ and all even-valued $\tau$ vanishing where $Y_v = \mathrm{false}$. -/
theorem thm_stability2.{u} {d : ℕ} (hd : 15 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : Ω → CookieSpace d} {Y : EvenTreeVertex d → Ω → Bool},
        HasLaw X (cookieMeasure d) P → iIndepFun Y P →
        (∀ v : EvenTreeVertex d, HasLaw (Y v) (bernoulliBoolMeasure ε) P) →
        IndepFun X (fun ω v ↦ Y v ω) P →
        ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ τ : TreeVertex d → ℤ,
          (∀ v : TreeVertex d, IsEvenVertex v → Even (τ v)) →
          (∀ v : TreeVertex d, ∀ hv : IsEvenVertex v, Y ⟨v, hv⟩ ω = false → τ v = 0) →
          boundaryGameValueAt τ n (X ω) (treeRoot d) = gameValue N (X ω) :=
  ⟨stabilityEps d, stabilityEps_pos hd, stabilityEps_le_one hd, fun hX hYi hYl hXY ↦
    thm_stability2_of_le hd (stabilityEps_pos hd).le le_rfl hX hYi hYl hXY⟩


end Papers.arxiv_2605_11539
