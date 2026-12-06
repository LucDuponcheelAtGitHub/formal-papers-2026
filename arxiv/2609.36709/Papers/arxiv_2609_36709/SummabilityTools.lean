module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Multi-Index Splitting and Multinomial Summability Tools (`arXiv:2609.36709`)

Shared multi-index splitting, exponential-polynomial growth bounds, multinomial tail
summability, zero-coordinate collapse, and tail cutoff lemmas used by both
`AbstractSummability.lean` (`lem:abstract-summability-1`) and `AbstractAnchoredSummability.lean`
(`lem:abstract-summability-2`).

## Source correspondence

Corresponds to the shared setup in `arXiv_supplement_renamed.tex`
(`§A.2`, Lemmas `lem:abstract-summability-1` and `lem:abstract-summability-2`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

/-! ### 1. Multi-Index Splitting, Product Summability, and Multinomial Tail Estimates -/

section MultiIndexTools

/-- Restriction of a finitely supported multi-index `n : ℕ →₀ ℕ` to the first `d` coordinates
`{0, ..., d - 1}`. -/
noncomputable def splitHead (d : ℕ) (n : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range d) (fun i ↦ if i < d then n i else 0) fun i hi ↦ by
    by_contra h
    simp only [Finset.mem_range, not_lt] at h
    exact hi (ite_eq_right (not_lt.mpr h))

/-- Restriction of a finitely supported multi-index `n : ℕ →₀ ℕ` to tail coordinates
`{i | d ≤ i}`. -/
noncomputable def splitTail (d : ℕ) (n : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  n.filter (d ≤ ·)

lemma splitHead_apply (d : ℕ) (n : ℕ →₀ ℕ) (i : ℕ) :
    splitHead d n i = if i < d then n i else 0 := rfl

lemma splitTail_apply (d : ℕ) (n : ℕ →₀ ℕ) (i : ℕ) :
    splitTail d n i = if d ≤ i then n i else 0 := by
  simp only [splitTail, Finsupp.filter_apply]

lemma splitHead_support_subset (d : ℕ) (n : ℕ →₀ ℕ) :
    (splitHead d n).support ⊆ Finset.range d :=
  Finsupp.support_onFinset_subset

lemma splitTail_support_subset (d : ℕ) (n : ℕ →₀ ℕ) :
    ∀ j ∈ (splitTail d n).support, d ≤ j := fun j hj ↦ by
  rw [Finsupp.mem_support_iff, splitTail_apply] at hj
  by_contra hlt
  exact hj (ite_eq_right hlt)

lemma splitHead_add_splitTail (d : ℕ) (n : ℕ →₀ ℕ) :
    splitHead d n + splitTail d n = n := by
  ext i
  rw [Finsupp.add_apply, splitHead_apply, splitTail_apply]
  split_ifs with h1 h2 h2 <;> omega

lemma splitHead_add_single_of_lt {d i : ℕ} (hi : i < d) (n : ℕ →₀ ℕ) :
    splitHead d (n + Finsupp.single i 1) = splitHead d n + Finsupp.single i 1 := by
  ext j
  rw [Finsupp.add_apply, splitHead_apply, splitHead_apply, Finsupp.add_apply,
    Finsupp.single_apply]
  split_ifs with hjd hji <;> simp_all

lemma splitTail_add_single_of_lt {d i : ℕ} (hi : i < d) (n : ℕ →₀ ℕ) :
    splitTail d (n + Finsupp.single i 1) = splitTail d n := by
  ext j
  rw [splitTail_apply, splitTail_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with hdj hji <;> omega

lemma splitHead_add_single_of_ge {d i : ℕ} (hi : d ≤ i) (n : ℕ →₀ ℕ) :
    splitHead d (n + Finsupp.single i 1) = splitHead d n := by
  ext j
  rw [splitHead_apply, splitHead_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with hjd hji <;> omega

lemma splitTail_add_single_of_ge {d i : ℕ} (hi : d ≤ i) (n : ℕ →₀ ℕ) :
    splitTail d (n + Finsupp.single i 1) = splitTail d n + Finsupp.single i 1 := by
  ext j
  rw [Finsupp.add_apply, splitTail_apply, splitTail_apply, Finsupp.add_apply,
    Finsupp.single_apply]
  split_ifs with hdj hji <;> simp_all

lemma splitHead_support_eq_filter (d : ℕ) (n : ℕ →₀ ℕ) :
    (splitHead d n).support = n.support.filter (· < d) := by
  ext i
  simp only [Finsupp.mem_support_iff, splitHead_apply, Finset.mem_filter]
  constructor
  · intro h
    by_cases hi : i < d
    · exact ⟨by simpa [hi] using h, hi⟩
    · simp [hi] at h
  · intro ⟨h1, h2⟩
    simpa [h2] using h1

lemma splitTail_support_eq_filter (d : ℕ) (n : ℕ →₀ ℕ) :
    (splitTail d n).support = n.support.filter (d ≤ ·) := by
  ext i
  simp only [Finsupp.mem_support_iff, splitTail_apply, Finset.mem_filter]
  constructor
  · intro h
    by_cases hi : d ≤ i
    · exact ⟨by simpa [hi] using h, hi⟩
    · simp [hi] at h
  · intro ⟨h1, h2⟩
    simpa [h2] using h1

lemma prod_support_eq_splitHead_mul_splitTail {β : Type*} [CommMonoid β]
    (d : ℕ) (n : ℕ →₀ ℕ) (g : ℕ → ℕ → β) :
    (∏ j ∈ n.support, g j (n j)) =
      (∏ j ∈ (splitHead d n).support, g j (splitHead d n j)) *
        (∏ j ∈ (splitTail d n).support, g j (splitTail d n j)) := by
  rw [splitHead_support_eq_filter, splitTail_support_eq_filter]
  have h1 : ∏ j ∈ n.support.filter (· < d), g j (splitHead d n j) =
      ∏ j ∈ n.support.filter (· < d), g j (n j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [splitHead_apply, ite_eq_left (Finset.mem_filter.mp hj).2]
  have h2 : ∏ j ∈ n.support.filter (d ≤ ·), g j (splitTail d n j) =
      ∏ j ∈ n.support.filter (d ≤ ·), g j (n j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [splitTail_apply, ite_eq_left (Finset.mem_filter.mp hj).2]
  rw [h1, h2]
  have hnot : (n.support.filter (fun j ↦ ¬ j < d)) = n.support.filter (d ≤ ·) := by
    ext j; simp only [Finset.mem_filter, not_lt]
  rw [← hnot]
  exact (Finset.prod_filter_mul_prod_filter_not n.support (· < d) (fun j ↦ g j (n j))).symm

/-- Equivalence splitting `ℕ →₀ ℕ` into head multi-indices supported in `Finset.range d` and tail
multi-indices supported in `{j | d ≤ j}`. -/
noncomputable def splitEquiv (d : ℕ) :
    (ℕ →₀ ℕ) ≃
      {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} ×
        {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} where
  toFun n :=
    (⟨splitHead d n, splitHead_support_subset d n⟩,
      ⟨splitTail d n, splitTail_support_subset d n⟩)
  invFun p := p.1.1 + p.2.1
  left_inv n := splitHead_add_splitTail d n
  right_inv p := by
    ext i
    · rw [splitHead_apply, Finsupp.add_apply]
      split_ifs with hid
      · have hp2 : p.2.1 i = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ by linarith [p.2.2 i h]
        rw [hp2, add_zero]
      · exact (Finsupp.notMem_support_iff.mp fun h ↦
          hid (Finset.mem_range.mp (p.1.2 h))).symm
    · rw [splitTail_apply, Finsupp.add_apply]
      split_ifs with hdi
      · have hp1 : p.1.1 i = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ by
            have := Finset.mem_range.mp (p.1.2 h)
            omega
        rw [hp1, zero_add]
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hdi (p.2.2 i h)).symm

private lemma summable_prod_mul_nonneg {α β : Type*} {g₁ : α → ℝ} {g₂ : β → ℝ}
    (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg₂_nn : ∀ y, 0 ≤ g₂ y)
    (hg₁ : Summable g₁) (hg₂ : Summable g₂) :
    Summable (fun p : α × β ↦ g₁ p.1 * g₂ p.2) := by
  classical
  refine summable_of_sum_le (c := (∑' x, g₁ x) * (∑' y, g₂ y))
    (fun p ↦ mul_nonneg (hg₁_nn p.1) (hg₂_nn p.2)) fun F ↦ ?_
  have hsub : F ⊆ (F.image Prod.fst) ×ˢ (F.image Prod.snd) := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ F, g₁ p.1 * g₂ p.2
    _ ≤ ∑ p ∈ (F.image Prod.fst) ×ˢ (F.image Prod.snd), g₁ p.1 * g₂ p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          mul_nonneg (hg₁_nn _) (hg₂_nn _)
    _ = (∑ x ∈ F.image Prod.fst, g₁ x) * (∑ y ∈ F.image Prod.snd, g₂ y) := by
        rw [Finset.sum_product' (f := fun x y ↦ g₁ x * g₂ y), ← Finset.sum_mul_sum]
    _ ≤ (∑' x, g₁ x) * (∑' y, g₂ y) :=
        mul_le_mul (hg₁.sum_le_tsum _ fun _ _ ↦ hg₁_nn _)
          (hg₂.sum_le_tsum _ fun _ _ ↦ hg₂_nn _)
          (Finset.sum_nonneg fun _ _ ↦ hg₂_nn _)
          (tsum_nonneg hg₁_nn)

lemma summable_split_mul {d : ℕ}
    {g₁ : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} → ℝ}
    {g₂ : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} → ℝ}
    (hg₁_nn : ∀ n, 0 ≤ g₁ n) (hg₂_nn : ∀ n, 0 ≤ g₂ n)
    (hg₁ : Summable g₁) (hg₂ : Summable g₂) :
    Summable (fun n : ℕ →₀ ℕ ↦
      g₁ ⟨splitHead d n, splitHead_support_subset d n⟩ *
        g₂ ⟨splitTail d n, splitTail_support_subset d n⟩) ∧
      (∑' n : ℕ →₀ ℕ,
        g₁ ⟨splitHead d n, splitHead_support_subset d n⟩ *
          g₂ ⟨splitTail d n, splitTail_support_subset d n⟩) =
        (∑' n₁, g₁ n₁) * (∑' n₂, g₂ n₂) := by
  let α := {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d}
  let β := {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j}
  have hprod_sum : Summable (fun p : α × β ↦ g₁ p.1 * g₂ p.2) :=
    summable_prod_mul_nonneg hg₁_nn hg₂_nn hg₁ hg₂
  have hcomp : (fun n : ℕ →₀ ℕ ↦
      g₁ ⟨splitHead d n, splitHead_support_subset d n⟩ *
        g₂ ⟨splitTail d n, splitTail_support_subset d n⟩) =
      (fun p : α × β ↦ g₁ p.1 * g₂ p.2) ∘ splitEquiv d := rfl
  rw [hcomp]
  refine ⟨(splitEquiv d).summable_iff.mpr hprod_sum, ?_⟩
  rw [Function.comp_def, (splitEquiv d).tsum_eq (fun p : α × β ↦ g₁ p.1 * g₂ p.2)]
  exact (hg₁.tsum_mul_tsum hg₂ hprod_sum).symm

private noncomputable def headEquiv (d : ℕ) :
    {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} ≃ (Fin d → ℕ) where
  toFun n i := n.1 i.1
  invFun v := ⟨Finsupp.onFinset (Finset.range d)
      (fun i ↦ if hi : i < d then v ⟨i, hi⟩ else 0)
      (fun i hi ↦ by
        by_contra h
        simp only [Finset.mem_range, not_lt] at h
        exact hi (dite_eq_right (not_lt.mpr h))),
    Finsupp.support_onFinset_subset⟩
  left_inv n := by
    ext i
    dsimp only [Finsupp.onFinset_apply]
    split_ifs with hi
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hi (Finset.mem_range.mp (n.2 h))).symm
  right_inv v := by
    ext i
    simp [i.2]

private def finSuccEquivPi (d : ℕ) : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by ext <;> simp
  right_inv w := Fin.cons_self_tail w

private lemma summable_and_tsum_pi_prod :
    ∀ {d : ℕ} {f : Fin d → ℕ → ℝ}, (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
      Summable (fun v : Fin d → ℕ ↦ ∏ i : Fin d, f i (v i)) ∧
        (∑' v : Fin d → ℕ, ∏ i : Fin d, f i (v i)) = ∏ i : Fin d, ∑' m : ℕ, f i m
  | 0, f, _, _ => by
      refine ⟨summable_of_ne_finset_zero (s := {Fin.elim0}) fun v hv ↦
        False.elim (hv (Finset.mem_singleton.mpr (funext fun i ↦ Fin.elim0 i))), ?_⟩
      rw [tsum_eq_single Fin.elim0 fun v hv ↦ False.elim (hv (funext fun i ↦ Fin.elim0 i))]
      simp
  | d + 1, f, hnn, hf => by
      have ih := summable_and_tsum_pi_prod (d := d) (f := fun i ↦ f i.succ)
        (fun i m ↦ hnn i.succ m) (fun i ↦ hf i.succ)
      let g₁ : ℕ → ℝ := f 0
      let g₂ : (Fin d → ℕ) → ℝ := fun u ↦ ∏ i : Fin d, f i.succ (u i)
      have hg₂_nn : ∀ u, 0 ≤ g₂ u := fun u ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (u i)
      have hprod_sum : Summable (fun p : ℕ × (Fin d → ℕ) ↦ g₁ p.1 * g₂ p.2) :=
        summable_prod_mul_nonneg (hnn 0) hg₂_nn (hf 0) ih.1
      have hcomp : (fun p : ℕ × (Fin d → ℕ) ↦ g₁ p.1 * g₂ p.2) =
          (fun v : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (v i)) ∘ finSuccEquivPi d := by
        ext ⟨m, u⟩
        dsimp only [Function.comp_def, finSuccEquivPi, g₁, g₂]
        rw [Fin.prod_univ_succ]
        simp
      have hsum_univ : Summable (fun v : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (v i)) := by
        rw [← (finSuccEquivPi d).summable_iff]
        simpa only [← hcomp] using hprod_sum
      refine ⟨hsum_univ, ?_⟩
      calc (∑' v : Fin (d + 1) → ℕ, ∏ i : Fin (d + 1), f i (v i))
        _ = ∑' p : ℕ × (Fin d → ℕ), g₁ p.1 * g₂ p.2 := by
            rw [← (finSuccEquivPi d).tsum_eq
              (fun v : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), f i (v i))]
            congr 1; exact hcomp.symm
        _ = (∑' m : ℕ, g₁ m) * (∑' u : Fin d → ℕ, g₂ u) :=
            ((hf 0).tsum_mul_tsum ih.1 hprod_sum).symm
        _ = (∑' m : ℕ, f 0 m) * ∏ i : Fin d, ∑' m : ℕ, f i.succ m := by rw [ih.2]
        _ = ∏ i : Fin (d + 1), ∑' m : ℕ, f i m :=
            (Fin.prod_univ_succ (fun i : Fin (d + 1) ↦ ∑' m : ℕ, f i m)).symm

lemma tsum_headSubtype_prod_eq {d : ℕ} {f : ℕ → ℕ → ℝ}
    (hnn : ∀ j m, 0 ≤ f j m) (hf : ∀ j < d, Summable (f j)) :
    Summable (fun n : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} ↦
        ∏ j ∈ Finset.range d, f j (n.1 j)) ∧
      (∑' n : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d},
          ∏ j ∈ Finset.range d, f j (n.1 j)) =
        ∏ j ∈ Finset.range d, ∑' m : ℕ, f j m := by
  let g : Fin d → ℕ → ℝ := fun i m ↦ f i.1 m
  have hpi := summable_and_tsum_pi_prod (d := d) (f := g)
    (fun i m ↦ hnn i.1 m) (fun i ↦ hf i.1 i.2)
  have hcomp : (fun n : {n : ℕ →₀ ℕ // n.support ⊆ Finset.range d} ↦
      ∏ j ∈ Finset.range d, f j (n.1 j)) =
      (fun v : Fin d → ℕ ↦ ∏ i : Fin d, g i (v i)) ∘ headEquiv d := by
    ext n
    dsimp only [Function.comp_def, g, headEquiv]
    exact (Fin.prod_univ_eq_prod_range (fun j ↦ f j (n.1 j)) d).symm
  rw [hcomp]
  refine ⟨(headEquiv d).summable_iff.mpr hpi.1, ?_⟩
  rw [Function.comp_def, (headEquiv d).tsum_eq (fun v : Fin d → ℕ ↦ ∏ i : Fin d, g i (v i)),
    hpi.2]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ ∑' m : ℕ, f j m) d

lemma pow_le_factorial_pow (m : ℕ) : Nat.factorial m ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ]
      calc (k + 1) * Nat.factorial k
        _ ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left (k + 1) ih
        _ ≤ (k + 1) * (k + 1) ^ k :=
            Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ k) k)
        _ = (k + 1) ^ (k + 1) := by ring

lemma prod_factorial_le_prod_pow (n : ℕ →₀ ℕ) :
    (∏ j ∈ n.support, Nat.factorial (n j)) ≤ ∏ j ∈ n.support, n j ^ n j :=
  Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun j _ ↦ pow_le_factorial_pow (n j)

private lemma pow_div_factorial_le_exp_real (k : ℕ) :
    ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp (k : ℝ) :=
  Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k

lemma exists_poly_le_two_pow (c γ : ℝ) (hc : 0 ≤ c) (hγ : 0 ≤ γ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m : ℕ, 1 ≤ m → (c * (m : ℝ) + 1) ^ γ ≤ (2 * A) ^ m := by
  let K : ℕ := Nat.ceil γ
  have hγK : γ ≤ (K : ℝ) := Nat.le_ceil γ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₀ : ℝ := (Nat.factorial K : ℝ) / (Real.log 2) ^ K
  let A : ℝ := max 1 ((c + 1) ^ γ * B₀)
  refine ⟨A, le_max_left _ _, fun m hm ↦ ?_⟩
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbase : c * (m : ℝ) + 1 ≤ (c + 1) * (m : ℝ) := by nlinarith
  have hm_pow_le : (m : ℝ) ^ γ ≤ (m : ℝ) ^ K := by
    rw [← Real.rpow_natCast (m : ℝ) K]
    exact Real.rpow_le_rpow_of_exponent_le hm_real hγK
  have hexp : (m : ℝ) ^ K ≤ B₀ * (2 : ℝ) ^ m := by
    have h1 := Real.pow_div_factorial_le_exp (Real.log 2 * (m : ℝ))
      (mul_nonneg hlog2.le (Nat.cast_nonneg m)) K
    have h2 : Real.exp (Real.log 2 * (m : ℝ)) = (2 : ℝ) ^ m := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, div_le_iff₀ (by positivity)] at h1
    rw [mul_pow] at h1
    have hlogK : 0 < (Real.log 2) ^ K := pow_pos hlog2 K
    calc (m : ℝ) ^ K
      _ = ((Real.log 2) ^ K * (m : ℝ) ^ K) / (Real.log 2) ^ K := by field_simp [hlogK.ne']
      _ ≤ ((2 : ℝ) ^ m * (Nat.factorial K : ℝ)) / (Real.log 2) ^ K :=
          div_le_div_of_nonneg_right h1 hlogK.le
      _ = B₀ * (2 : ℝ) ^ m := by dsimp only [B₀]; ring
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAm : A ≤ A ^ m := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ m := pow_le_pow_right₀ hA1 hm
  calc (c * (m : ℝ) + 1) ^ γ
    _ ≤ ((c + 1) * (m : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity) hbase hγ
    _ = (c + 1) ^ γ * (m : ℝ) ^ γ := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (c + 1) ^ γ * (B₀ * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (hm_pow_le.trans hexp) (by positivity)
    _ = ((c + 1) ^ γ * B₀) * (2 : ℝ) ^ m := by ring
    _ ≤ A * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ A ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hAm (by positivity)
    _ = (2 * A) ^ m := by rw [← mul_pow]; ring

lemma exists_geom_poly_bound {c γ κ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hκ : 1 < κ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m : ℕ, (c * (m : ℝ) + 1) ^ γ ≤ D * ((1 + κ) / 2) ^ m := by
  let q : ℝ := (1 + κ) / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let K : ℕ := Nat.ceil γ
  have hγK : γ ≤ (K : ℝ) := Nat.le_ceil γ
  let B₀ : ℝ := (Nat.factorial K : ℝ) / (Real.log q) ^ K
  let D : ℝ := max 1 ((c + 1) ^ γ * B₀)
  refine ⟨D, le_max_left _ _, fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow, pow_zero, mul_one]
    exact le_max_left _ _
  · have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hbase : c * (m : ℝ) + 1 ≤ (c + 1) * (m : ℝ) := by nlinarith
    have hm_pow_le : (m : ℝ) ^ γ ≤ (m : ℝ) ^ K := by
      rw [← Real.rpow_natCast (m : ℝ) K]
      exact Real.rpow_le_rpow_of_exponent_le hm_real hγK
    have hexp : (m : ℝ) ^ K ≤ B₀ * q ^ m := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log q * (m : ℝ))
        (mul_nonneg hlogq.le (Nat.cast_nonneg m)) K
      have h2 : Real.exp (Real.log q * (m : ℝ)) = q ^ m := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hq1)]
      rw [h2, div_le_iff₀ (by positivity)] at h1
      rw [mul_pow] at h1
      have hlogK : 0 < (Real.log q) ^ K := pow_pos hlogq K
      calc (m : ℝ) ^ K
        _ = ((Real.log q) ^ K * (m : ℝ) ^ K) / (Real.log q) ^ K := by field_simp [hlogK.ne']
        _ ≤ (q ^ m * (Nat.factorial K : ℝ)) / (Real.log q) ^ K :=
            div_le_div_of_nonneg_right h1 hlogK.le
        _ = B₀ * q ^ m := by dsimp only [B₀]; ring
    calc (c * (m : ℝ) + 1) ^ γ
      _ ≤ ((c + 1) * (m : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity) hbase hγ
      _ = (c + 1) ^ γ * (m : ℝ) ^ γ := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (c + 1) ^ γ * (B₀ * q ^ m) :=
          mul_le_mul_of_nonneg_left (hm_pow_le.trans hexp) (by positivity)
      _ = ((c + 1) ^ γ * B₀) * q ^ m := by ring
      _ ≤ D * q ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma summable_pow_mul_poly {ρ c γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 ≤ c) (hγ : 0 ≤ γ) :
    Summable (fun m : ℕ ↦ ρ ^ m * (c * (m : ℝ) + 1) ^ γ) := by
  by_cases hρ_pos : ρ = 0
  · subst hρ_pos
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    simp [hm]
  · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_pos)
    let κ : ℝ := (1 + ρ⁻¹) / 2
    have hinv1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρp).mpr hρ1
    have hκ1 : 1 < κ := by dsimp only [κ]; linarith
    obtain ⟨D, _, hD⟩ := exists_geom_poly_bound hc hγ hκ1
    let r0 : ℝ := ρ * ((1 + κ) / 2)
    have hr0_nn : 0 ≤ r0 := mul_nonneg hρ0 (by linarith)
    have hr0_lt : r0 < 1 := by
      have hmid : (1 + κ) / 2 < ρ⁻¹ := by dsimp only [κ]; linarith
      calc r0 = ρ * ((1 + κ) / 2) := rfl
        _ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hmid hρp
        _ = 1 := mul_inv_cancel₀ hρp.ne'
    have hgeom : Summable (fun m : ℕ ↦ D * r0 ^ m) :=
      (summable_geometric_of_lt_one hr0_nn hr0_lt).mul_left D
    refine hgeom.of_nonneg_of_le
      (fun m ↦ mul_nonneg (pow_nonneg hρ0 m) (by positivity)) fun m ↦ ?_
    calc ρ ^ m * (c * (m : ℝ) + 1) ^ γ
      _ ≤ ρ ^ m * (D * ((1 + κ) / 2) ^ m) :=
          mul_le_mul_of_nonneg_left (hD m) (pow_nonneg hρ0 m)
      _ = D * (ρ * ((1 + κ) / 2)) ^ m := by rw [mul_pow]; ring

lemma summable_multinomial_tail {z : ℕ → ℝ} (hz_nn : ∀ j, 0 ≤ z j)
    (hz_sum : Summable z) {d : ℕ} (hz_half : (∑' j : ℕ, if d ≤ j then z j else 0) ≤ 1 / 2) :
    Summable (fun n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} ↦
      (n.1.multinomial : ℝ) * ∏ j ∈ n.1.support, z j ^ n.1 j) ∧
      (∑' n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j},
        (n.1.multinomial : ℝ) * ∏ j ∈ n.1.support, z j ^ n.1 j) ≤ 2 := by
  classical
  have hz_tail_sum : Summable (fun j : ℕ ↦ if d ≤ j then z j else 0) :=
    hz_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hz_nn j; exact le_rfl])
      fun j ↦ by split_ifs <;> [exact le_rfl; exact hz_nn j]
  have hF_nn : ∀ n : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j},
      0 ≤ (n.1.multinomial : ℝ) * ∏ j ∈ n.1.support, z j ^ n.1 j := fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hz_nn j) _)
  have hF_le : ∀ F : Finset {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j},
      ∑ n ∈ F, (n.1.multinomial : ℝ) * ∏ j ∈ n.1.support, z j ^ n.1 j ≤ 2 := fun F ↦ by
    let N : ℕ := d + 1 + F.sup (fun n ↦ n.1.support.sup (· + 1))
    let K : ℕ := F.sup (fun n ↦ ∑ j ∈ n.1.support, n.1 j)
    let s : Finset ℕ := Finset.Ico d N
    have hn_mem_s : ∀ n ∈ F, n.1.support ⊆ s := fun n hn j hj ↦ by
      rw [Finset.mem_Ico]
      refine ⟨n.2 j hj, ?_⟩
      have h1 : j + 1 ≤ n.1.support.sup (· + 1) := Finset.le_sup (f := fun i ↦ i + 1) hj
      have h2 : n.1.support.sup (· + 1) ≤ F.sup (fun m ↦ m.1.support.sup (· + 1)) :=
        Finset.le_sup (f := fun m : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} ↦
          m.1.support.sup (· + 1)) hn
      omega
    have hsum_le_K : ∀ n ∈ F, (∑ j ∈ n.1.support, n.1 j) ≤ K := fun n hn ↦
      Finset.le_sup (f := fun m : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} ↦
        ∑ j ∈ m.1.support, m.1 j) hn
    let emb : {n : ℕ →₀ ℕ // ∀ j ∈ n.support, d ≤ j} → Σ k : ℕ, ℕ → ℕ :=
      fun n ↦ ⟨∑ j ∈ n.1.support, n.1 j, fun i ↦ n.1 i⟩
    have hemb_inj : Function.Injective emb := fun n₁ n₂ heq ↦ by
      ext i
      have hfn : (fun j ↦ n₁.1 j) = (fun j ↦ n₂.1 j) := by
        simpa [emb] using eq_of_heq (Sigma.ext_iff.mp heq).2
      exact congrFun hfn i
    have hmap : ∀ n ∈ F,
        emb n ∈ (Finset.range (K + 1)).sigma (fun k ↦ Finset.piAntidiag s k) := by
      intro n hn
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
      refine ⟨Nat.lt_succ_of_le (hsum_le_K n hn), ?_, ?_⟩
      · change ∑ i ∈ s, n.1 i = ∑ j ∈ n.1.support, n.1 j
        exact (Finset.sum_subset (hn_mem_s n hn) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi).symm
      · intro i hi
        exact hn_mem_s n hn (Finsupp.mem_support_iff.mpr hi)
    have hterm_eq : ∀ n ∈ F,
        (n.1.multinomial : ℝ) * ∏ j ∈ n.1.support, z j ^ n.1 j =
          (Nat.multinomial s (emb n).2 : ℝ) * ∏ j ∈ s, z j ^ ((emb n).2 j) := fun n hn ↦ by
      rw [Finsupp.multinomial_eq]
      have hmult : Nat.multinomial n.1.support n.1 = Nat.multinomial s (fun i ↦ n.1 i) :=
        Nat.multinomial_congr_of_sdiff (hn_mem_s n hn)
          (fun i hi ↦ Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2)
          (fun _ _ ↦ rfl)
      have hprod : ∏ j ∈ n.1.support, z j ^ n.1 j = ∏ j ∈ s, z j ^ n.1 j :=
        Finset.prod_subset (hn_mem_s n hn) fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hmult, hprod]
    have hsum_s : ∑ j ∈ s, z j ≤ 1 / 2 := by
      have hsub : ∑ j ∈ s, z j = ∑ j ∈ s, (if d ≤ j then z j else 0) :=
        Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (Finset.mem_Ico.mp hj).1).symm
      rw [hsub]
      exact (hz_tail_sum.sum_le_tsum s fun j _ ↦
        by split_ifs <;> [exact hz_nn j; exact le_rfl]).trans hz_half
    have hgeom : (∑ k ∈ Finset.range (K + 1), (∑ j ∈ s, z j) ^ k) ≤ 2 := by
      calc ∑ k ∈ Finset.range (K + 1), (∑ j ∈ s, z j) ^ k
        _ ≤ ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ ↦
              pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hz_nn j) hsum_s k
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
            (summable_geometric_two).sum_le_tsum _ fun k _ ↦ by positivity
        _ = 2 := tsum_geometric_two
    calc ∑ n ∈ F, (n.1.multinomial : ℝ) * ∏ j ∈ n.1.support, z j ^ n.1 j
      _ = ∑ n ∈ F, (Nat.multinomial s (emb n).2 : ℝ) * ∏ j ∈ s, z j ^ ((emb n).2 j) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ p ∈ F.image emb, (Nat.multinomial s p.2 : ℝ) * ∏ j ∈ s, z j ^ (p.2 j) :=
          (Finset.sum_image (f := fun p : Σ k : ℕ, ℕ → ℕ ↦
            (Nat.multinomial s p.2 : ℝ) * ∏ j ∈ s, z j ^ (p.2 j))
            fun a _ b _ h ↦ hemb_inj h).symm
      _ ≤ ∑ p ∈ (Finset.range (K + 1)).sigma (fun k ↦ Finset.piAntidiag s k),
            (Nat.multinomial s p.2 : ℝ) * ∏ j ∈ s, z j ^ (p.2 j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hz_nn j) _))
          intro x hx
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
          exact hmap n hn
      _ = ∑ k ∈ Finset.range (K + 1), (∑ j ∈ s, z j) ^ k := by
          rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_pow_eq_sum_piAntidiag s z k).symm
      _ ≤ 2 := hgeom
  exact ⟨summable_of_sum_le hF_nn hF_le, Real.tsum_le_of_sum_le hF_nn hF_le⟩

end MultiIndexTools

/-! ### 2. Shared Setup, Zero-Coordinate Collapse, and Tail Cutoffs -/

section SharedSummabilitySetup

lemma summable_of_inLpSeq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℕ → ℝ}
    (hu_nn : ∀ j, 0 ≤ u j) (hu : InLpSeq p u) : Summable u := by
  have hu_sum : Summable (fun j ↦ |u j| ^ p) := inLpSeq_iff.mp hu
  set S : ℝ := ∑' j : ℕ, |u j| ^ p
  have hS_nn : 0 ≤ S := tsum_nonneg fun j ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hu_le : ∀ j, u j ≤ S ^ (1 / p) := fun j ↦ by
    have hpow : (u j) ^ p ≤ S := by
      simpa only [abs_of_nonneg (hu_nn j)] using
        hu_sum.le_tsum j fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hu_nn j) p) hpow (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (hu_nn j), mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
  let M : ℝ := max 1 (S ^ (1 / p))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (hu_sum.mul_left M).of_nonneg_of_le hu_nn fun j ↦ ?_
  have hdiv_le1 : u j / M ≤ 1 := (div_le_one hM_pos).mpr ((hu_le j).trans (le_max_right _ _))
  have hpow1 : u j / M ≤ (u j / M) ^ p := by
    by_cases h0 : u j = 0
    · rw [h0, zero_div, Real.zero_rpow hp0.ne']
    · have hpos : 0 < u j / M := div_pos (lt_of_le_of_ne (hu_nn j) (Ne.symm h0)) hM_pos
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hdiv_le1 hp1.le
  have hM1 : 1 ≤ M ^ p := Real.one_le_rpow (le_max_left _ _) hp0.le
  calc u j = M * (u j / M) := by field_simp [hM_pos.ne']
    _ ≤ M * (u j / M) ^ p := mul_le_mul_of_nonneg_left hpow1 hM_pos.le
    _ = M * ((u j) ^ p / M ^ p) := by rw [Real.div_rpow (hu_nn j) hM_pos.le]
    _ ≤ M * (u j) ^ p := mul_le_mul_of_nonneg_left
        (div_le_self (Real.rpow_nonneg (hu_nn j) p) hM1) hM_pos.le
    _ = M * |u j| ^ p := by rw [abs_of_nonneg (hu_nn j)]

lemma exists_bound_on_Ici_of_continuousOn {ξ : ℝ → ℝ}
    (hξ_cont : ContinuousOn ξ (Set.Ioi 1))
    (hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M) {κ : ℝ} (hκ : 1 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ κ, ξ t ≤ C := by
  obtain ⟨R, M, hR1, hRM⟩ := hξ_bdd
  let R' : ℝ := max κ R
  have hIcc_sub : Set.Icc κ R' ⊆ Set.Ioi 1 := fun t ht ↦ hκ.trans_le ht.1
  have hne : (Set.Icc κ R').Nonempty := ⟨κ, le_rfl, le_max_left _ _⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne (hξ_cont.mono hIcc_sub)
  refine ⟨max 0 (max M (ξ t₀)), le_max_left _ _, fun t ht ↦ ?_⟩
  by_cases htR' : t ≤ R'
  · exact (ht₀ ⟨ht, htR'⟩).trans ((le_max_right M (ξ t₀)).trans (le_max_right 0 _))
  · have htR : R ≤ t := (le_max_right κ R).trans (not_le.mp htR').le
    exact (hRM t htR).trans ((le_max_left M (ξ t₀)).trans (le_max_right 0 _))

lemma exists_tail_tsum_le {z : ℕ → ℝ} (hz_nn : ∀ j, 0 ≤ z j) (hz_sum : Summable z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, 1 ≤ d ∧ (∑' j : ℕ, if d ≤ j then z j else 0) ≤ δ := by
  have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, z j) atTop (𝓝 (∑' j : ℕ, z j)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hz_sum.norm).mp hz_sum.hasSum
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend δ hδ
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  set d : ℕ := max 1 N
  have hdist : dist (∑ j ∈ Finset.range d, z j) (∑' j : ℕ, z j) < δ := hN d (le_max_right _ _)
  have hz_head : Summable (fun j : ℕ ↦ if j < d then z j else 0) :=
    hz_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hz_nn j; exact le_rfl])
      fun j ↦ by split_ifs <;> [exact le_rfl; exact hz_nn j]
  have hz_tail : Summable (fun j : ℕ ↦ if d ≤ j then z j else 0) :=
    hz_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact hz_nn j; exact le_rfl])
      fun j ↦ by split_ifs <;> [exact le_rfl; exact hz_nn j]
  have hsplit_eq : (∑' j : ℕ, if j < d then z j else 0) +
      (∑' j : ℕ, if d ≤ j then z j else 0) = ∑' j : ℕ, z j := by
    rw [← hz_head.tsum_add hz_tail]
    refine tsum_congr fun j ↦ ?_
    split_ifs with h1 h2 h2 <;> first | omega | ring
  have hhead_eq : (∑' j : ℕ, if j < d then z j else 0) = ∑ j ∈ Finset.range d, z j := by
    rw [tsum_eq_sum (s := Finset.range d)]
    · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    · intro j hj
      exact ite_eq_right (by simpa [Finset.mem_range] using hj)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  linarith

lemma eq_zero_of_exists_b_eq_zero
    {ε c γ : ℝ} (hε : 0 < ε) (hc : 0 < c) (_hγ : 0 < γ)
    {ξ : ℝ → ℝ} (hξ_nn : ∀ t, 1 < t → 0 ≤ ξ t)
    (hξ_cont : ContinuousOn ξ (Set.Ioi 1))
    (hξ_bdd : ∃ R M : ℝ, 1 < R ∧ ∀ t ≥ R, ξ t ≤ M)
    {r b : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j) (hb : ∀ j, 0 ≤ b j)
    {d : (ℕ →₀ ℕ) → ℝ}
    (hd_bd : ∀ (n : ℕ →₀ ℕ) (ρ : ℕ → ℝ), n ≠ 0 → IsAdmissibleRho b ε ρ →
      (∀ k ∈ n.support, 1 < ρ k) →
      |d n| ≤ ∏ k ∈ n.support,
        ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ)
    {n : ℕ →₀ ℕ} (hn : n ≠ 0) {k₀ : ℕ} (hk₀_supp : k₀ ∈ n.support) (hb₀ : b k₀ = 0) :
    d n = 0 := by
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_bound_on_Ici_of_continuousOn hξ_cont hξ_bdd
    (by norm_num : (1 : ℝ) < 2)
  let m : ℕ := n.support.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨k₀, hk₀_supp⟩
  let rhoFix : ℕ → ℝ := fun k ↦
    if k ∈ n.support ∧ k ≠ k₀ then
      if b k = 0 then 2 else zeta (1 + ε / ((m : ℝ) * b k))
    else 1
  have hrhoFix_gt : ∀ k ∈ n.support, k ≠ k₀ → 1 < rhoFix k := fun k hk hne ↦ by
    dsimp only [rhoFix]
    rw [ite_eq_left ⟨hk, hne⟩]
    split_ifs with hbk
    · norm_num
    · have hbk_pos : 0 < b k := lt_of_le_of_ne (hb k) (Ne.symm hbk)
      have hpos : 0 < ε / ((m : ℝ) * b k) := by positivity
      exact one_lt_zeta (by linarith)
  let restProd : ℝ := ∏ k ∈ n.support.erase k₀,
    ξ (rhoFix k) * (rhoFix k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ
  have hrest_nn : 0 ≤ restProd := by
    refine Finset.prod_nonneg fun k hk ↦ ?_
    have hgt := hrhoFix_gt k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hξ_nn _ hgt)
      (zpow_nonneg (zero_le_one.trans hgt.le) _))
      (pow_nonneg (zero_le_one.trans (hr k)) _)) (by positivity)
  let fac₀ : ℝ := C₂ * (r k₀) ^ (n k₀) * (c * (n k₀ : ℝ) + 1) ^ γ
  have hbd_M : ∀ M : ℝ, 2 ≤ M → |d n| ≤ (restProd * fac₀) * M⁻¹ := fun M hM ↦ by
    have hM1 : 1 < M := by linarith
    let ρ : ℕ → ℝ := fun k ↦ if k = k₀ then M else rhoFix k
    have hρ_ge1 : ∀ k, 1 ≤ ρ k := fun k ↦ by
      dsimp only [ρ]
      split_ifs with hk
      · exact hM1.le
      · by_cases hks : k ∈ n.support
        · exact (hrhoFix_gt k hks hk).le
        · dsimp only [rhoFix]; simp [hks]
    have hρ_gt : ∀ k ∈ n.support, 1 < ρ k := fun k hk ↦ by
      dsimp only [ρ]
      split_ifs with hkk₀
      · exact hM1
      · exact hrhoFix_gt k hk hkk₀
    have hρ_term_eq : ∀ k : ℕ, ((ρ k + (ρ k)⁻¹) / 2 - 1) * b k =
        if k ∈ n.support ∧ k ≠ k₀ then
          if b k = 0 then 0 else ε / (m : ℝ)
        else 0 := fun k ↦ by
      dsimp only [ρ, rhoFix]
      by_cases hkk₀ : k = k₀
      · subst hkk₀; simp [hb₀]
      · simp only [hkk₀, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        by_cases hks : k ∈ n.support
        · simp only [hks, ↓reduceIte]
          by_cases hbk : b k = 0
          · simp [hbk]
          · simp only [hbk, ↓reduceIte]
            have hbk_pos : 0 < b k := lt_of_le_of_ne (hb k) (Ne.symm hbk)
            have harg1 : 1 ≤ 1 + ε / ((m : ℝ) * b k) := by
              have : 0 ≤ ε / ((m : ℝ) * b k) := by positivity
              linarith
            rw [joukowskyReal_zeta harg1]
            have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            field_simp [hm_real, hbk_pos.ne']
            ring
        · simp [hks]
    have hρ_adm : IsAdmissibleRho b ε ρ := by
      rw [isAdmissibleRho_iff]
      refine ⟨hρ_ge1, ?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := n.support) fun k hk ↦ ?_
        rw [hρ_term_eq]; simp [hk]
      · rw [tsum_eq_sum (s := n.support) fun k hk ↦ by rw [hρ_term_eq]; simp [hk]]
        calc ∑ k ∈ n.support, ((ρ k + (ρ k)⁻¹) / 2 - 1) * b k
          _ = ∑ k ∈ n.support, (if k ∈ n.support ∧ k ≠ k₀ then
                if b k = 0 then 0 else ε / (m : ℝ) else 0) :=
              Finset.sum_congr rfl fun k _ ↦ hρ_term_eq k
          _ ≤ ∑ _k ∈ n.support, (ε / (m : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ by split_ifs <;> first | exact le_rfl | positivity
          _ = (m : ℝ) * (ε / (m : ℝ)) := by simp [m]
          _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hm_pos.ne')
    have hd_M := hd_bd n ρ hn hρ_adm hρ_gt
    rw [← Finset.mul_prod_erase n.support _ hk₀_supp] at hd_M
    have hk₀_fac :
        ξ (ρ k₀) * (ρ k₀) ^ (-(n k₀ : ℤ)) * (r k₀) ^ (n k₀) * (c * (n k₀ : ℝ) + 1) ^ γ ≤
          fac₀ * M⁻¹ := by
      have hρk₀ : ρ k₀ = M := by simp [ρ]
      rw [hρk₀]
      have hnk₀ : 1 ≤ n k₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk₀_supp)
      have hzpow : M ^ (-(n k₀ : ℤ)) ≤ M⁻¹ := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        calc (M⁻¹) ^ (n k₀) ≤ (M⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity)
              (inv_le_one_of_one_le₀ hM1.le) hnk₀
          _ = M⁻¹ := pow_one _
      have h1 : ξ M * M ^ (-(n k₀ : ℤ)) ≤ C₂ * M⁻¹ :=
        mul_le_mul (hC₂ M hM) hzpow (zpow_nonneg (zero_le_one.trans hM1.le) _) hC₂_nn
      calc ξ M * M ^ (-(n k₀ : ℤ)) * (r k₀) ^ (n k₀) * (c * (n k₀ : ℝ) + 1) ^ γ
        _ ≤ C₂ * M⁻¹ * (r k₀) ^ (n k₀) * (c * (n k₀ : ℝ) + 1) ^ γ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans (hr k₀)) _))
              (by positivity)
        _ = fac₀ * M⁻¹ := by dsimp only [fac₀]; ring
    have hrest_eq : (∏ k ∈ n.support.erase k₀,
        ξ (ρ k) * (ρ k) ^ (-(n k : ℤ)) * (r k) ^ (n k) * (c * (n k : ℝ) + 1) ^ γ) = restProd :=
      Finset.prod_congr rfl fun k hk ↦ by simp [ρ, Finset.ne_of_mem_erase hk]
    rw [hrest_eq] at hd_M
    calc |d n|
      _ ≤ (fac₀ * M⁻¹) * restProd := hd_M.trans (mul_le_mul_of_nonneg_right hk₀_fac hrest_nn)
      _ = (restProd * fac₀) * M⁻¹ := by ring
  by_contra hdn
  have hdn_pos : 0 < |d n| := abs_pos.mpr hdn
  let M : ℝ := max 2 (2 * (restProd * fac₀) / |d n|)
  have hM_pos : 0 < M := by linarith [le_max_left 2 (2 * (restProd * fac₀) / |d n|)]
  have h1 := hbd_M M (le_max_left _ _)
  have h2 : (restProd * fac₀) * M⁻¹ ≤ |d n| / 2 := by
    have hle : 2 * (restProd * fac₀) / |d n| ≤ M := le_max_right _ _
    rw [div_le_iff₀ hdn_pos] at hle
    rw [mul_inv_le_iff₀ hM_pos]
    linarith
  linarith

lemma multinomial_tail_rpow_le {p ε s A Cξ c γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs1 : s < 1) (hε : 0 < ε) (_hA : 1 ≤ A) (_hCξ : 0 ≤ Cξ) (hc : 0 < c) (_hγ : 0 < γ)
    {t : ℕ → ℝ} (ht_nn : ∀ j, 0 ≤ t j)
    (hpoly : ∀ m : ℕ, 1 ≤ m → (max Cξ c * (m : ℝ) + 1) ^ (γ + 1) ≤ (2 * A) ^ m)
    (nF : ℕ →₀ ℕ) :
    (∏ j ∈ nF.support,
        (max Cξ c * (nF j : ℝ) + 1) ^ (γ + 1) *
          (t j * (∑ i ∈ nF.support, (nF i : ℝ)) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j)) ^ p ≤
      (nF.multinomial : ℝ) *
        ∏ j ∈ nF.support,
          (((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ p) ^ (nF j) := by
  let c_tilde : ℝ := max Cξ c
  let γ_tilde : ℝ := γ + 1
  have hc_tilde_pos : 0 < c_tilde := lt_of_lt_of_le hc (le_max_right _ _)
  let K : ℕ := ∑ i ∈ nF.support, nF i
  have hs_pos : 0 < 1 - s := sub_pos.mpr hs1
  rcases eq_or_ne nF 0 with rfl | hnF0
  · simp [Real.one_rpow, Finsupp.multinomial_eq]
  · have hK_pos : 0 < K := by
      rw [Finset.sum_pos_iff_of_nonneg (fun j _ ↦ Nat.zero_le _)]
      obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hnF0
      exact ⟨j₀, hj₀, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)⟩
    have hK_real : (∑ i ∈ nF.support, (nF i : ℝ)) = (K : ℝ) := by
      dsimp only [K]; norm_cast
    have hprod_eq :
        (∏ j ∈ nF.support,
          (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde *
            (t j * (∑ i ∈ nF.support, (nF i : ℝ)) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j)) =
          ((K : ℝ) ^ K / ∏ j ∈ nF.support, (nF j : ℝ) ^ (nF j)) *
            ∏ j ∈ nF.support,
              (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde * (t j / ((1 - s) * ε)) ^ (nF j) := by
      rw [hK_real]
      have hsplit1 : (∏ j ∈ nF.support,
            (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde *
              (t j * (K : ℝ) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j)) =
          (∏ j ∈ nF.support,
              (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde * (t j / ((1 - s) * ε)) ^ (nF j)) *
            ∏ j ∈ nF.support, ((K : ℝ) / (nF j : ℝ)) ^ (nF j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hnj : (nF j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        have hfrac : t j * (K : ℝ) / ((1 - s) * ε * (nF j : ℝ)) =
            (t j / ((1 - s) * ε)) * ((K : ℝ) / (nF j : ℝ)) := by
          field_simp [hs_pos.ne', hε.ne', hnj]
        rw [hfrac, mul_pow]
        ring
      have hsplit2 : (∏ j ∈ nF.support, ((K : ℝ) / (nF j : ℝ)) ^ (nF j)) =
          (K : ℝ) ^ K / ∏ j ∈ nF.support, (nF j : ℝ) ^ (nF j) := by
        simp only [div_pow, Finset.prod_div_distrib]
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hsplit1, hsplit2, mul_comm]
    have hratio_le :
        (K : ℝ) ^ K / ∏ j ∈ nF.support, (nF j : ℝ) ^ (nF j) ≤
          (nF.multinomial : ℝ) * ∏ j ∈ nF.support, (Real.exp 1) ^ (nF j) := by
      have h1 : (K : ℝ) ^ K ≤ (Nat.factorial K : ℝ) * Real.exp (K : ℝ) := by
        have hp_le := pow_div_factorial_le_exp_real K
        rwa [div_le_iff₀ (by positivity), mul_comm] at hp_le
      have h2 : (∏ j ∈ nF.support, (Nat.factorial (nF j) : ℝ)) ≤
          ∏ j ∈ nF.support, (nF j : ℝ) ^ (nF j) := by
        exact_mod_cast prod_factorial_le_prod_pow nF
      have h2_pos : 0 < ∏ j ∈ nF.support, (Nat.factorial (nF j) : ℝ) :=
        Finset.prod_pos fun j _ ↦ by positivity
      have hspec : (∏ j ∈ nF.support, (Nat.factorial (nF j) : ℝ)) * (nF.multinomial : ℝ) =
          (Nat.factorial K : ℝ) := by
        rw [Finsupp.multinomial_eq]
        exact_mod_cast Nat.multinomial_spec nF.support nF
      have hexpK : Real.exp (K : ℝ) = ∏ j ∈ nF.support, (Real.exp 1) ^ (nF j) := by
        calc Real.exp (K : ℝ) = Real.exp ((K : ℝ) * 1) := by rw [mul_one]
          _ = (Real.exp 1) ^ K := Real.exp_nat_mul 1 K
          _ = ∏ j ∈ nF.support, (Real.exp 1) ^ (nF j) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      calc (K : ℝ) ^ K / ∏ j ∈ nF.support, (nF j : ℝ) ^ (nF j)
        _ ≤ ((Nat.factorial K : ℝ) * Real.exp (K : ℝ)) /
              ∏ j ∈ nF.support, (Nat.factorial (nF j) : ℝ) :=
            div_le_div₀ (by positivity) h1 h2_pos h2
        _ = ((Nat.factorial K : ℝ) / ∏ j ∈ nF.support, (Nat.factorial (nF j) : ℝ)) *
              Real.exp (K : ℝ) := by ring
        _ = (nF.multinomial : ℝ) * ∏ j ∈ nF.support, (Real.exp 1) ^ (nF j) := by
            rw [← hspec, mul_div_cancel_left₀ _ h2_pos.ne', hexpK]
    have hpoly_prod :
        (∏ j ∈ nF.support,
          (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde * (t j / ((1 - s) * ε)) ^ (nF j)) ≤
          ∏ j ∈ nF.support, ((2 * A * t j) / ((1 - s) * ε)) ^ (nF j) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (div_nonneg (ht_nn j) (by positivity)) _)) fun j hj ↦ ?_
      have hnj1 : 1 ≤ nF j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      calc (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde * (t j / ((1 - s) * ε)) ^ (nF j)
        _ ≤ (2 * A) ^ (nF j) * (t j / ((1 - s) * ε)) ^ (nF j) :=
            mul_le_mul_of_nonneg_right (hpoly (nF j) hnj1)
              (pow_nonneg (div_nonneg (ht_nn j) (by positivity)) _)
        _ = ((2 * A * t j) / ((1 - s) * ε)) ^ (nF j) := by rw [← mul_pow]; congr 1; ring
    have hfull_le :
        (∏ j ∈ nF.support,
          (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde *
            (t j * (∑ i ∈ nF.support, (nF i : ℝ)) / ((1 - s) * ε * (nF j : ℝ))) ^ (nF j)) ≤
          (nF.multinomial : ℝ) *
            ∏ j ∈ nF.support, ((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ (nF j) := by
      rw [hprod_eq]
      calc ((K : ℝ) ^ K / ∏ j ∈ nF.support, (nF j : ℝ) ^ (nF j)) *
            ∏ j ∈ nF.support,
              (c_tilde * (nF j : ℝ) + 1) ^ γ_tilde * (t j / ((1 - s) * ε)) ^ (nF j)
        _ ≤ ((nF.multinomial : ℝ) * ∏ j ∈ nF.support, (Real.exp 1) ^ (nF j)) *
              ∏ j ∈ nF.support, ((2 * A * t j) / ((1 - s) * ε)) ^ (nF j) :=
            mul_le_mul hratio_le hpoly_prod
              (Finset.prod_nonneg fun j _ ↦
                mul_nonneg (by positivity) (pow_nonneg (div_nonneg (ht_nn j) (by positivity)) _))
              (by positivity)
        _ = (nF.multinomial : ℝ) *
              ∏ j ∈ nF.support, ((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ (nF j) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← mul_pow]; congr 1; ring
    have hrpow := Real.rpow_le_rpow
      (Finset.prod_nonneg fun j _ ↦
        mul_nonneg (by positivity) (pow_nonneg (div_nonneg
          (mul_nonneg (ht_nn j) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
          (by positivity)) _))
      hfull_le hp0.le
    have hprod_nn : 0 ≤ ∏ j ∈ nF.support,
        ((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ (nF j) :=
      Finset.prod_nonneg fun j _ ↦
        pow_nonneg (div_nonneg (mul_nonneg (by positivity) (ht_nn j)) (by positivity)) _
    rw [Real.mul_rpow (Nat.cast_nonneg _) hprod_nn] at hrpow
    have hmult_ge1 : (1 : ℝ) ≤ (nF.multinomial : ℝ) := by
      rw [Finsupp.multinomial_eq]
      exact_mod_cast Nat.multinomial_pos nF.support nF
    have hmult_p : (nF.multinomial : ℝ) ^ p ≤ (nF.multinomial : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hmult_ge1 hp1.le
    have hprod_p : (∏ j ∈ nF.support,
          ((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ (nF j)) ^ p =
        ∏ j ∈ nF.support, (((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ p) ^ (nF j) := by
      rw [← Real.finsetProd_rpow _ _ fun j _ ↦
        pow_nonneg (div_nonneg (mul_nonneg (by positivity) (ht_nn j)) (by positivity)) _]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hbase_nn : 0 ≤ (2 * A * Real.exp 1 * t j) / ((1 - s) * ε) :=
        div_nonneg (mul_nonneg (by positivity) (ht_nn j)) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_comm ((nF j : ℝ)) p,
        Real.rpow_mul hbase_nn, Real.rpow_natCast]
    calc _ ≤ (nF.multinomial : ℝ) ^ p *
            (∏ j ∈ nF.support,
              ((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ (nF j)) ^ p := hrpow
      _ = (nF.multinomial : ℝ) ^ p *
            ∏ j ∈ nF.support, (((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ p) ^ (nF j) := by
          rw [hprod_p]
      _ ≤ (nF.multinomial : ℝ) *
            ∏ j ∈ nF.support, (((2 * A * Real.exp 1 * t j) / ((1 - s) * ε)) ^ p) ^ (nF j) :=
          mul_le_mul_of_nonneg_right hmult_p (Finset.prod_nonneg fun j _ ↦
            pow_nonneg (Real.rpow_nonneg
              (div_nonneg (mul_nonneg (by positivity) (ht_nn j)) (by positivity)) _) _)

end SharedSummabilitySetup

end Papers.arxiv_2609_36709
