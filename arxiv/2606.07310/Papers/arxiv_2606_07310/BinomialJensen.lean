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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2606_07310.Defs

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Falling-Factorial Convexity, Binomial Asymptotics, and Hypergeometric Double Counting

Analytic and combinatorial tools underlying the finitistic intersectivity arguments of Sections
4.1–4.2:

1. **Continuous convex falling-factorial extension (`fallingBinomPsi`)**: extends `n ↦ n.choose u`
   from `ℕ` to a nonnegative, monotone, continuous, globally convex function `Ψ_u : ℝ → ℝ` by
   setting `Ψ_0(x) = 1`, `Ψ_u(x) = 0` for `u ≠ 0` and `x < u - 1`, and
   `Ψ_u(x) = (∏_{j < u} (x - j)) / u!` for `x ≥ u - 1` (equivalently
   `(∏_{j < u} max 0 (x - j)) / u!`), together with its finite-average Jensen inequality.
2. **Binomial ratio lower bounds and Stirling asymptotics**: elementary Bernoulli lower bound
   `((x / M) ^ u) * (1 - u ^ 2 / x) ≤ Ψ_u(x) / M.choose u`, exact falling-factorial asymptotic
   `n.choose u ~ n ^ u / u!` when `n = ω(u ^ 2)`, Stirling's binomial formula when `u → ∞`, and the
   binomial ratio asymptotic `n₁.choose u / n₂.choose u ~ (n₁ / n₂) ^ u` for arbitrary `u : ℕ → ℕ`
   satisfying `n₁, n₂ = ω(u ^ 2)`.
3. **Hypergeometric double counting**: subset-containment sums and fiberwise cardinality sums over
   `(Finset.Icc 1 M).powersetCard u` and `subsetsOfCeilCard M α`, plus the combined
   double-counting and Jensen lower bound.

## Main declarations

* `Papers.arxiv_2606_07310.fallingBinomPsi`, `Papers.arxiv_2606_07310.fallingBinomPsi_def`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_zero`, `Papers.arxiv_2606_07310.fallingBinomPsi_of_lt`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_of_ge`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_eq_prod_max_div`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_natCast`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_nonneg`,
  `Papers.arxiv_2606_07310.monotone_fallingBinomPsi`,
  `Papers.arxiv_2606_07310.continuous_fallingBinomPsi`,
  `Papers.arxiv_2606_07310.convexOn_fallingBinomPsi`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_avg_le_avg`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_avg_le_avg_choose`.
* `Papers.arxiv_2606_07310.fallingBinomPsi_le_pow_div_factorial`,
  `Papers.arxiv_2606_07310.pow_div_factorial_mul_one_sub_le_fallingBinomPsi`,
  `Papers.arxiv_2606_07310.div_choose_ge_pow_mul_one_sub`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_isEquivalent_pow_div_factorial`,
  `Papers.arxiv_2606_07310.choose_isEquivalent_pow_div_factorial`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_div_choose_isEquivalent`,
  `Papers.arxiv_2606_07310.choose_isEquivalent_stirling`,
  `Papers.arxiv_2606_07310.choose_ratio_isEquivalent`.
* `Papers.arxiv_2606_07310.sum_ite_subset_powersetCard`,
  `Papers.arxiv_2606_07310.sum_ite_subset_subsetsOfCeilCard`,
  `Papers.arxiv_2606_07310.sum_card_filter_powersetCard_eq`,
  `Papers.arxiv_2606_07310.sum_card_filter_subsetsOfCeilCard_eq`,
  `Papers.arxiv_2606_07310.fallingBinomPsi_le_sum_card_filter_powersetCard`.

## Source correspondence

Corresponds to `main.tex`: Eq. (7) (`main.tex:592-597`) and the convexity/Jensen
and hypergeometric counting steps in the proofs of Theorem B / Theorem 4.1 (`main.tex:552-586`)
and Theorem 4.2 (`main.tex:599-692`).
-/

public section

namespace Papers.arxiv_2606_07310

open Filter Set
open scoped Asymptotics Topology

/-! ### Part 1: Continuous convex falling-factorial function `fallingBinomPsi` -/

section FallingBinomPsi

/-- Continuous convex falling-factorial extension `Ψ_u : ℝ → ℝ` of `n ↦ (Nat.choose n u : ℝ)`:
equal to `1` for `u = 0`, `0` for `u ≠ 0` and `x < u - 1`, and `(∏_{j < u} (x - j)) / u!` for
`u ≠ 0` and `u - 1 ≤ x`. -/
noncomputable def fallingBinomPsi (u : ℕ) (x : ℝ) : ℝ :=
  if u = 0 then 1
  else if x < (u : ℝ) - 1 then 0
  else (∏ j ∈ Finset.range u, (x - (j : ℝ))) / (Nat.factorial u : ℝ)

lemma fallingBinomPsi_def (u : ℕ) (x : ℝ) :
    fallingBinomPsi u x =
      if u = 0 then 1
      else if x < (u : ℝ) - 1 then 0
      else (∏ j ∈ Finset.range u, (x - (j : ℝ))) / (Nat.factorial u : ℝ) := by rfl

@[simp, grind =]
lemma fallingBinomPsi_zero (x : ℝ) : fallingBinomPsi 0 x = 1 := by
  simp [fallingBinomPsi_def]

/-- Below the threshold `u - 1` (for `u ≠ 0`), `fallingBinomPsi u x` vanishes. -/
theorem fallingBinomPsi_of_lt {u : ℕ} {x : ℝ} (hu : u ≠ 0) (hx : x < (u : ℝ) - 1) :
    fallingBinomPsi u x = 0 := by
  simp [fallingBinomPsi_def, hu, hx]

/-- On `[u - 1, ∞)`, `fallingBinomPsi u x` agrees with the normalized falling factorial
`(∏_{j < u} (x - j)) / u!`. -/
theorem fallingBinomPsi_of_ge {u : ℕ} {x : ℝ} (hx : (u : ℝ) - 1 ≤ x) :
    fallingBinomPsi u x = (∏ j ∈ Finset.range u, (x - (j : ℝ))) / (Nat.factorial u : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · simp [fallingBinomPsi_def, hu, not_lt_of_ge hx]

/-- Global representation of `fallingBinomPsi u x` as `(∏_{j < u} max 0 (x - j)) / u!`. -/
theorem fallingBinomPsi_eq_prod_max_div (u : ℕ) (x : ℝ) :
    fallingBinomPsi u x =
      (∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) / (Nat.factorial u : ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases lt_or_ge x ((u : ℝ) - 1) with hx | hx
  · rw [fallingBinomPsi_of_lt hu hx]
    have hu_pos : 0 < u := Nat.pos_of_ne_zero hu
    have hmem : u - 1 ∈ Finset.range u := Finset.mem_range.mpr (Nat.sub_lt hu_pos zero_lt_one)
    have hzero : max 0 (x - ((u - 1 : ℕ) : ℝ)) = 0 := by
      rw [Nat.cast_pred hu_pos]
      exact max_eq_left (by linarith)
    rw [Finset.prod_eq_zero hmem hzero, zero_div]
  · rw [fallingBinomPsi_of_ge hx]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < u := Finset.mem_range.mp hj
    have hj_le : (j : ℝ) ≤ (u : ℝ) - 1 := by
      have h1 : (j : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
      linarith
    exact (max_eq_right (by linarith)).symm

/-- At every natural number `n`, `fallingBinomPsi u (n : ℝ)` equals `(Nat.choose n u : ℝ)`. -/
@[simp, grind =]
theorem fallingBinomPsi_natCast (u n : ℕ) :
    fallingBinomPsi u (n : ℝ) = (Nat.choose n u : ℝ) := by
  rw [fallingBinomPsi_eq_prod_max_div]
  have hprod : (∏ j ∈ Finset.range u, max 0 ((n : ℝ) - (j : ℝ))) =
      (Nat.descFactorial n u : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases le_or_gt j n with hjn | hnj
    · rw [Nat.cast_sub hjn, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hjn))]
    · rw [Nat.sub_eq_zero_of_le hnj.le, Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hnj.le))]
  have hfact : (Nat.factorial u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hfact]

/-- `fallingBinomPsi u` is nonnegative everywhere on `ℝ`. -/
theorem fallingBinomPsi_nonneg (u : ℕ) (x : ℝ) : 0 ≤ fallingBinomPsi u x := by
  rw [fallingBinomPsi_eq_prod_max_div]
  exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _) (Nat.cast_nonneg _)

private lemma prod_max_nonneg_monotone_convexOn (u : ℕ) :
    (∀ x : ℝ, 0 ≤ ∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) ∧
      Monotone (fun x : ℝ ↦ ∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) ∧
      ConvexOn ℝ Set.univ (fun x : ℝ ↦ ∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) := by
  induction u with
  | zero =>
    refine ⟨fun _ ↦ by simp, ?_, ?_⟩
    · intro _ _ _; simp
    · simpa only [Finset.prod_range_zero] using convexOn_const (1 : ℝ) convex_univ
  | succ u ih =>
    rcases ih with ⟨hf_nn, hf_mono, hf_conv⟩
    let g : ℝ → ℝ := fun x ↦ max 0 (x - (u : ℝ))
    have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun _ ↦ le_max_left 0 _
    have hg_mono : Monotone g := fun x y hxy ↦ max_le_max_left 0 (sub_le_sub_right hxy _)
    have hg_conv : ConvexOn ℝ Set.univ g :=
      (convexOn_const (0 : ℝ) convex_univ).sup
        ((convexOn_id convex_univ).sub (concaveOn_const (u : ℝ) convex_univ))
    have hmv : MonovaryOn (fun x : ℝ ↦ ∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) g Set.univ :=
      fun x _ y _ hlt ↦ hf_mono (le_of_not_ge fun hyx ↦ hlt.not_ge (hg_mono hyx))
    have hprod_eq : (fun x : ℝ ↦ ∏ j ∈ Finset.range (u + 1), max 0 (x - (j : ℝ))) =
        (fun x : ℝ ↦ ∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) * g := by
      ext x; simp [g, Finset.prod_range_succ]
    refine ⟨fun x ↦ Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _, fun x y hxy ↦ ?_, ?_⟩
    · simp only [Finset.prod_range_succ]
      exact mul_le_mul (hf_mono hxy) (hg_mono hxy) (hg_nn x) (hf_nn y)
    · rw [hprod_eq]
      exact hf_conv.mul hg_conv (fun x _ ↦ hf_nn x) (fun x _ ↦ hg_nn x) hmv

/-- `fallingBinomPsi u` is monotone on `ℝ`. -/
theorem monotone_fallingBinomPsi (u : ℕ) : Monotone (fallingBinomPsi u) := by
  intro x y hxy
  rw [fallingBinomPsi_eq_prod_max_div, fallingBinomPsi_eq_prod_max_div]
  exact div_le_div_of_nonneg_right ((prod_max_nonneg_monotone_convexOn u).2.1 hxy)
    (Nat.cast_nonneg _)

/-- `fallingBinomPsi u` is continuous on `ℝ`. -/
theorem continuous_fallingBinomPsi (u : ℕ) : Continuous (fallingBinomPsi u) := by
  have hprod : Continuous (fun x : ℝ ↦ ∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) := by
    induction u with
    | zero => simpa only [Finset.prod_range_zero] using continuous_const
    | succ u ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (continuous_const.max (continuous_id.sub continuous_const))
  have heq : fallingBinomPsi u =
      fun x ↦ (∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) / (Nat.factorial u : ℝ) := by
    ext x; exact fallingBinomPsi_eq_prod_max_div u x
  rw [heq]
  exact hprod.div_const _

/-- `fallingBinomPsi u` is convex on `Set.univ : Set ℝ`. -/
theorem convexOn_fallingBinomPsi (u : ℕ) : ConvexOn ℝ Set.univ (fallingBinomPsi u) := by
  have heq : fallingBinomPsi u =
      fun x ↦ (Nat.factorial u : ℝ)⁻¹ • (∏ j ∈ Finset.range u, max 0 (x - (j : ℝ))) := by
    ext x; rw [fallingBinomPsi_eq_prod_max_div, smul_eq_mul, inv_mul_eq_div]
  rw [heq]
  exact (prod_max_nonneg_monotone_convexOn u).2.2.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Finite-average Jensen inequality for `fallingBinomPsi u` on any nonempty `Finset`. -/
theorem fallingBinomPsi_avg_le_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (u : ℕ) :
    fallingBinomPsi u ((∑ i ∈ s, f i) / (s.card : ℝ)) ≤
      (∑ i ∈ s, fallingBinomPsi u (f i)) / (s.card : ℝ) := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hsum_w : ∑ _i ∈ s, ((s.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hjensen := (convexOn_fallingBinomPsi u).map_sum_le
    (t := s) (w := fun _ ↦ ((s.card : ℝ))⁻¹) (p := f)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_w (fun _ _ ↦ Set.mem_univ _)
  simpa only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] using hjensen

/-- Finite-average Jensen inequality comparing `fallingBinomPsi u` at the empirical mean of a
natural-valued family `f : ι → ℕ` against the empirical mean of `Nat.choose (f i) u`. -/
theorem fallingBinomPsi_avg_le_avg_choose {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℕ) (u : ℕ) :
    fallingBinomPsi u ((∑ i ∈ s, (f i : ℝ)) / (s.card : ℝ)) ≤
      (∑ i ∈ s, (Nat.choose (f i) u : ℝ)) / (s.card : ℝ) := by
  simpa only [fallingBinomPsi_natCast] using
    fallingBinomPsi_avg_le_avg s hs (fun i ↦ (f i : ℝ)) u

end FallingBinomPsi

/-! ### Part 2: Elementary binomial ratio lower bound and Stirling asymptotics -/

section BinomialAsymptotics

/-- Upper bound `fallingBinomPsi u x ≤ x ^ u / u!` for all `0 ≤ x`. -/
theorem fallingBinomPsi_le_pow_div_factorial {u : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    fallingBinomPsi u x ≤ x ^ u / (Nat.factorial u : ℝ) := by
  rw [fallingBinomPsi_eq_prod_max_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    (∏ j ∈ Finset.range u, max 0 (x - (j : ℝ)))
        ≤ ∏ _j ∈ Finset.range u, x := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ le_max_left 0 _) fun j _ ↦ ?_
          exact max_le hx (sub_le_self x (Nat.cast_nonneg j))
    _ = x ^ u := by rw [Finset.prod_const, Finset.card_range]

private lemma one_sub_sq_div_le_pow {u : ℕ} {x : ℝ} (hux : (u : ℝ) ≤ x) (hx : 0 < x) :
    1 - (u : ℝ) ^ 2 / x ≤ (1 - (u : ℝ) / x) ^ u := by
  have hdiv_le : (u : ℝ) / x ≤ 1 := (div_le_one hx).mpr hux
  have h := one_add_mul_le_pow (a := -((u : ℝ) / x)) (by linarith) u
  convert h using 1; ring

/-- Elementary Bernoulli lower bound `(x ^ u / u!) * (1 - u ^ 2 / x) ≤ fallingBinomPsi u x` for
`u ≤ x` and `0 < x`. -/
theorem pow_div_factorial_mul_one_sub_le_fallingBinomPsi {u : ℕ} {x : ℝ}
    (hux : (u : ℝ) ≤ x) (hx : 0 < x) :
    (x ^ u / (Nat.factorial u : ℝ)) * (1 - (u : ℝ) ^ 2 / x) ≤ fallingBinomPsi u x := by
  rw [fallingBinomPsi_of_ge (by linarith)]
  have hbernoulli := one_sub_sq_div_le_pow hux hx
  have hprod_ge : (x - (u : ℝ)) ^ u ≤ ∏ j ∈ Finset.range u, (x - (j : ℝ)) := by
    rw [show (x - (u : ℝ)) ^ u = ∏ _j ∈ Finset.range u, (x - (u : ℝ)) by
      rw [Finset.prod_const, Finset.card_range]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hux) fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
    linarith
  have hpow_eq : x ^ u * (1 - (u : ℝ) / x) ^ u = (x - (u : ℝ)) ^ u := by
    rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne']
  calc
    (x ^ u / (Nat.factorial u : ℝ)) * (1 - (u : ℝ) ^ 2 / x)
        = (x ^ u * (1 - (u : ℝ) ^ 2 / x)) / (Nat.factorial u : ℝ) := div_mul_eq_mul_div _ _ _
    _ ≤ (x ^ u * (1 - (u : ℝ) / x) ^ u) / (Nat.factorial u : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hbernoulli (pow_nonneg hx.le u)
    _ = (x - (u : ℝ)) ^ u / (Nat.factorial u : ℝ) := by rw [hpow_eq]
    _ ≤ (∏ j ∈ Finset.range u, (x - (j : ℝ))) / (Nat.factorial u : ℝ) :=
        div_le_div_of_nonneg_right hprod_ge (Nat.cast_nonneg _)

/-- Elementary binomial ratio lower bound: for `(u : ℝ) ≤ x`, `x ≤ M`, and `0 < x`,
`((x / M) ^ u) * (1 - u ^ 2 / x) ≤ fallingBinomPsi u x / M.choose u`. -/
theorem div_choose_ge_pow_mul_one_sub {u M : ℕ} {x : ℝ}
    (hux : (u : ℝ) ≤ x) (hxM : x ≤ (M : ℝ)) (hx : 0 < x) :
    ((x / (M : ℝ)) ^ u) * (1 - (u : ℝ) ^ 2 / x) ≤
      fallingBinomPsi u x / (Nat.choose M u : ℝ) := by
  have huM : u ≤ M := Nat.cast_le.mp (hux.trans hxM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := hx.trans_le hxM
  have hfact_ne : (Nat.factorial u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  rw [fallingBinomPsi_of_ge (by linarith), ← fallingBinomPsi_natCast u M,
    fallingBinomPsi_of_ge (by linarith), div_div_div_cancel_right₀ hfact_ne,
    ← Finset.prod_div_distrib]
  have hbernoulli := one_sub_sq_div_le_pow hux hx
  have hpow_eq : (x / (M : ℝ)) ^ u * (1 - (u : ℝ) / x) ^ u = ((x - (u : ℝ)) / (M : ℝ)) ^ u := by
    rw [← mul_pow]
    congr 1
    field_simp [hx.ne', hM_pos.ne']
  have hprod_ge : ((x - (u : ℝ)) / (M : ℝ)) ^ u ≤
      ∏ j ∈ Finset.range u, ((x - (j : ℝ)) / ((M : ℝ) - (j : ℝ))) := by
    rw [show ((x - (u : ℝ)) / (M : ℝ)) ^ u =
        ∏ _j ∈ Finset.range u, ((x - (u : ℝ)) / (M : ℝ)) by
      rw [Finset.prod_const, Finset.card_range]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (sub_nonneg.mpr hux) hM_pos.le) fun j hj ↦ ?_
    have hj_lt : j < u := Finset.mem_range.mp hj
    have hj_u : (j : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hj_lt.le
    have hMj_pos : 0 < (M : ℝ) - (j : ℝ) := by
      have hjM : (j : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le hj_lt huM)
      linarith
    calc
      (x - (u : ℝ)) / (M : ℝ) ≤ (x - (j : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hM_pos.le
      _ ≤ (x - (j : ℝ)) / ((M : ℝ) - (j : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) hMj_pos (sub_le_self _ (Nat.cast_nonneg j))
  calc
    ((x / (M : ℝ)) ^ u) * (1 - (u : ℝ) ^ 2 / x)
        ≤ ((x / (M : ℝ)) ^ u) * (1 - (u : ℝ) / x) ^ u :=
          mul_le_mul_of_nonneg_left hbernoulli (pow_nonneg (div_nonneg hx.le hM_pos.le) u)
    _ = ((x - (u : ℝ)) / (M : ℝ)) ^ u := hpow_eq
    _ ≤ ∏ j ∈ Finset.range u, ((x - (j : ℝ)) / ((M : ℝ) - (j : ℝ))) := hprod_ge

private lemma natCast_le_sq (m : ℕ) : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    nlinarith

/-- When `x = ω(u ^ 2)`, `fallingBinomPsi (u k) (x k)` is asymptotically equivalent to
`x k ^ (u k) / (u k)!` along `Filter.atTop`. -/
theorem fallingBinomPsi_isEquivalent_pow_div_factorial {x : ℕ → ℝ} {u : ℕ → ℕ}
    (hx : IsLittleOmega x (fun k ↦ (u k : ℝ) ^ 2)) :
    (fun k ↦ fallingBinomPsi (u k) (x k)) ~[Filter.atTop]
      fun k ↦ x k ^ (u k) / (Nat.factorial (u k) : ℝ) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hdiv_zero : Filter.Tendsto (fun k ↦ (u k : ℝ) ^ 2 / x k) Filter.atTop (𝓝 0) :=
    hx.isLittleO.tendsto_div_nhds_zero
  have hlow_lim : Filter.Tendsto (fun k ↦ 1 - (u k : ℝ) ^ 2 / x k) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hx.eventually_pos_left, hx.eventually_mul_le 1] with k hxk hle
    have hux : (u k : ℝ) ≤ x k := (natCast_le_sq (u k)).trans (by linarith)
    have hden_pos : 0 < x k ^ (u k) / (Nat.factorial (u k) : ℝ) :=
      div_pos (pow_pos hxk (u k)) (Nat.cast_pos.mpr (Nat.factorial_pos (u k)))
    exact (le_div_iff₀' hden_pos).mpr (pow_div_factorial_mul_one_sub_le_fallingBinomPsi hux hxk)
  · filter_upwards [hx.eventually_pos_left] with k hxk
    have hden_pos : 0 < x k ^ (u k) / (Nat.factorial (u k) : ℝ) :=
      div_pos (pow_pos hxk (u k)) (Nat.cast_pos.mpr (Nat.factorial_pos (u k)))
    exact (div_le_one hden_pos).mpr (fallingBinomPsi_le_pow_div_factorial hxk.le)

/-- When `n = ω(u ^ 2)`, `(n k).choose (u k)` is asymptotically equivalent to
`(n k) ^ (u k) / (u k)!` along `Filter.atTop`. -/
theorem choose_isEquivalent_pow_div_factorial {n u : ℕ → ℕ}
    (hn : IsLittleOmega (fun k ↦ (n k : ℝ)) (fun k ↦ (u k : ℝ) ^ 2)) :
    (fun k ↦ (Nat.choose (n k) (u k) : ℝ)) ~[Filter.atTop]
      fun k ↦ (n k : ℝ) ^ (u k) / (Nat.factorial (u k) : ℝ) := by
  simpa only [fallingBinomPsi_natCast] using fallingBinomPsi_isEquivalent_pow_div_factorial hn

/-- Real-argument generalization of Eq. (7) (`main.tex:595-597`): if `x = ω(u ^ 2)` and
`M = ω(u ^ 2)`, then `fallingBinomPsi (u k) (x k) / (M k).choose (u k)` is asymptotically
equivalent to `(x k / M k) ^ (u k)`. -/
theorem fallingBinomPsi_div_choose_isEquivalent {x : ℕ → ℝ} {M u : ℕ → ℕ}
    (hx : IsLittleOmega x (fun k ↦ (u k : ℝ) ^ 2))
    (hM : IsLittleOmega (fun k ↦ (M k : ℝ)) (fun k ↦ (u k : ℝ) ^ 2)) :
    (fun k ↦ fallingBinomPsi (u k) (x k) / (Nat.choose (M k) (u k) : ℝ)) ~[Filter.atTop]
      fun k ↦ (x k / (M k : ℝ)) ^ (u k) := by
  refine ((fallingBinomPsi_isEquivalent_pow_div_factorial hx).div
    (choose_isEquivalent_pow_div_factorial hM)).trans_eventuallyEq ?_
  refine Filter.Eventually.of_forall fun k ↦ ?_
  dsimp only [Pi.div_apply]
  have hfact : (Nat.factorial (u k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (u k))
  rw [div_div_div_cancel_right₀ hfact, div_pow]

/-- Stirling asymptotic for binomial coefficients (`main.tex:592-593`): if
`n = ω(u ^ 2)` and `u → ∞`, then
`n.choose u ~ (n * exp 1 / u) ^ u * (2 * π * u) ^ (-(1 / 2 : ℝ))`. -/
theorem choose_isEquivalent_stirling {n u : ℕ → ℕ}
    (hn : IsLittleOmega (fun k ↦ (n k : ℝ)) (fun k ↦ (u k : ℝ) ^ 2))
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    (fun k ↦ (Nat.choose (n k) (u k) : ℝ)) ~[Filter.atTop]
      fun k ↦ ((n k : ℝ) * Real.exp 1 / (u k : ℝ)) ^ (u k) *
        (2 * Real.pi * (u k : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have hstirling : (fun k ↦ (Nat.factorial (u k) : ℝ)) ~[Filter.atTop]
      fun k ↦ Real.sqrt (2 * (u k : ℝ) * Real.pi) * ((u k : ℝ) / Real.exp 1) ^ (u k) :=
    Stirling.factorial_isEquivalent_stirling.comp_tendsto hu
  have hdiv : (fun k ↦ (n k : ℝ) ^ (u k) / (Nat.factorial (u k) : ℝ)) ~[Filter.atTop]
      fun k ↦ (n k : ℝ) ^ (u k) /
        (Real.sqrt (2 * (u k : ℝ) * Real.pi) * ((u k : ℝ) / Real.exp 1) ^ (u k)) :=
    Asymptotics.IsEquivalent.refl.div hstirling
  refine ((choose_isEquivalent_pow_div_factorial hn).trans hdiv).trans_eventuallyEq ?_
  filter_upwards [hu.eventually_ge_atTop 1] with k hk
  have hu_pos : (0 : ℝ) < (u k : ℝ) := Nat.cast_pos.mpr hk
  have h2pi_nonneg : 0 ≤ 2 * Real.pi * (u k : ℝ) := by positivity
  have hrpow : (2 * Real.pi * (u k : ℝ)) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (2 * (u k : ℝ) * Real.pi))⁻¹ := by
    rw [Real.rpow_neg h2pi_nonneg, ← Real.sqrt_eq_rpow,
      show 2 * Real.pi * (u k : ℝ) = 2 * (u k : ℝ) * Real.pi by ring]
  have hpow : ((n k : ℝ) * Real.exp 1 / (u k : ℝ)) ^ (u k) =
      (n k : ℝ) ^ (u k) / ((u k : ℝ) / Real.exp 1) ^ (u k) := by
    rw [← div_pow, div_div_eq_mul_div]
  rw [hrpow, hpow]
  ring

/-- Asymptotic ratio of binomial coefficients (Eq. (7), `main.tex:595-597`): if
`n₁ = ω(u ^ 2)` and `n₂ = ω(u ^ 2)`, then
`n₁.choose u / n₂.choose u ~ (n₁ / n₂) ^ u` along `Filter.atTop`. -/
theorem choose_ratio_isEquivalent {n₁ n₂ u : ℕ → ℕ}
    (hn₁ : IsLittleOmega (fun k ↦ (n₁ k : ℝ)) (fun k ↦ (u k : ℝ) ^ 2))
    (hn₂ : IsLittleOmega (fun k ↦ (n₂ k : ℝ)) (fun k ↦ (u k : ℝ) ^ 2)) :
    (fun k ↦ (Nat.choose (n₁ k) (u k) : ℝ) / (Nat.choose (n₂ k) (u k) : ℝ)) ~[Filter.atTop]
      fun k ↦ ((n₁ k : ℝ) / (n₂ k : ℝ)) ^ (u k) := by
  simpa only [fallingBinomPsi_natCast] using fallingBinomPsi_div_choose_isEquivalent hn₁ hn₂

end BinomialAsymptotics

/-! ### Part 3: Hypergeometric double counting for `powersetCard` and `subsetsOfCeilCard` -/

section DoubleCounting

/-- Counting `u`-element subsets of `{1, ..., M}` contained in `L ⊆ {1, ..., M}` yields
`L.card.choose u`. -/
theorem sum_ite_subset_powersetCard {M : ℕ} {L : Finset ℕ} (hL : L ⊆ Finset.Icc 1 M) (u : ℕ) :
    (∑ B ∈ (Finset.Icc 1 M).powersetCard u, if B ⊆ L then (1 : ℝ) else 0) =
      (Nat.choose L.card u : ℝ) := by
  have hfilter : ((Finset.Icc 1 M).powersetCard u).filter (fun B ↦ B ⊆ L) = L.powersetCard u := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hcard⟩, hBL⟩ ↦ ⟨hBL, hcard⟩, fun ⟨hBL, hcard⟩ ↦ ⟨⟨hBL.trans hL, hcard⟩, hBL⟩⟩
  rw [Finset.sum_boole, hfilter, Finset.card_powersetCard]

/-- Specialization of `Papers.arxiv_2606_07310.sum_ite_subset_powersetCard` to
`Papers.arxiv_2606_07310.subsetsOfCeilCard M α`. -/
theorem sum_ite_subset_subsetsOfCeilCard {M : ℕ} {L : Finset ℕ} (hL : L ⊆ Finset.Icc 1 M)
    (α : ℝ) :
    (∑ B ∈ subsetsOfCeilCard M α, if B ⊆ L then (1 : ℝ) else 0) =
      (Nat.choose L.card (Nat.ceil α) : ℝ) := by
  rw [subsetsOfCeilCard_def]
  exact sum_ite_subset_powersetCard hL (Nat.ceil α)

/-- Double-counting identity exchanging a sum of intersection cardinalities over `u`-element
subsets `B ∈ (Finset.Icc 1 M).powersetCard u` with a fiberwise binomial sum over `x ∈ S`. -/
theorem sum_card_filter_powersetCard_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (F : ℕ → Finset α) (M u : ℕ) :
    ∑ B ∈ (Finset.Icc 1 M).powersetCard u,
        ((S.filter (fun x ↦ ∀ m ∈ B, x ∈ F m)).card : ℝ) =
      ∑ x ∈ S, (Nat.choose ((Finset.Icc 1 M).filter (fun m ↦ x ∈ F m)).card u : ℝ) := by
  calc
    ∑ B ∈ (Finset.Icc 1 M).powersetCard u, ((S.filter (fun x ↦ ∀ m ∈ B, x ∈ F m)).card : ℝ)
        = ∑ B ∈ (Finset.Icc 1 M).powersetCard u,
            ∑ x ∈ S, (if ∀ m ∈ B, x ∈ F m then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ x ∈ S, ∑ B ∈ (Finset.Icc 1 M).powersetCard u,
          (if ∀ m ∈ B, x ∈ F m then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ x ∈ S, ∑ B ∈ (Finset.Icc 1 M).powersetCard u,
          (if B ⊆ (Finset.Icc 1 M).filter (fun m ↦ x ∈ F m) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun B hB ↦ ?_
          have hBsub : B ⊆ Finset.Icc 1 M := (Finset.mem_powersetCard.mp hB).1
          have hiff : (∀ m ∈ B, x ∈ F m) ↔ B ⊆ (Finset.Icc 1 M).filter (fun m ↦ x ∈ F m) :=
            ⟨fun h m hm ↦ Finset.mem_filter.mpr ⟨hBsub hm, h m hm⟩,
              fun h m hm ↦ (Finset.mem_filter.mp (h hm)).2⟩
          simp [hiff]
    _ = ∑ x ∈ S, (Nat.choose ((Finset.Icc 1 M).filter (fun m ↦ x ∈ F m)).card u : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact sum_ite_subset_powersetCard (Finset.filter_subset _ _) u

/-- Specialization of `Papers.arxiv_2606_07310.sum_card_filter_powersetCard_eq` to
`Papers.arxiv_2606_07310.subsetsOfCeilCard M β`. -/
theorem sum_card_filter_subsetsOfCeilCard_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (F : ℕ → Finset α) (M : ℕ) (β : ℝ) :
    ∑ B ∈ subsetsOfCeilCard M β,
        ((S.filter (fun x ↦ ∀ m ∈ B, x ∈ F m)).card : ℝ) =
      ∑ x ∈ S,
        (Nat.choose ((Finset.Icc 1 M).filter (fun m ↦ x ∈ F m)).card (Nat.ceil β) : ℝ) := by
  rw [subsetsOfCeilCard_def]
  exact sum_card_filter_powersetCard_eq S F M (Nat.ceil β)

/-- Combined hypergeometric double-counting and Jensen lower bound over
`(Finset.Icc 1 M).powersetCard u`. -/
theorem fallingBinomPsi_le_sum_card_filter_powersetCard {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (F : ℕ → Finset α) (M u : ℕ) :
    (S.card : ℝ) *
        fallingBinomPsi u
          ((∑ x ∈ S, (((Finset.Icc 1 M).filter (fun m ↦ x ∈ F m)).card : ℝ)) / (S.card : ℝ)) ≤
      ∑ B ∈ (Finset.Icc 1 M).powersetCard u,
        ((S.filter (fun x ↦ ∀ m ∈ B, x ∈ F m)).card : ℝ) := by
  rw [sum_card_filter_powersetCard_eq]
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  exact (le_div_iff₀' hScard_pos).mp
    (fallingBinomPsi_avg_le_avg_choose S hS
      (fun x ↦ ((Finset.Icc 1 M).filter (fun m ↦ x ∈ F m)).card) u)

end DoubleCounting

end Papers.arxiv_2606_07310
