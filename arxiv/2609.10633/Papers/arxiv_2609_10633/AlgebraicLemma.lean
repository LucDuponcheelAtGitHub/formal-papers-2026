module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tserendorj Batbold, "A Proof of Liu's
   Conjecture on the Fundamental Triangle Inequality", arXiv:2609.10633 (v2),
   https://arxiv.org/abs/2609.10633v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Algebraic Power-Sum Inequality with Prescribed Sum and Product

This module formalizes Lemma 2.1 of Tserendorj Batbold,
*A Proof of Liu's Conjecture on the Fundamental Triangle Inequality* (`arXiv:2609.10633v2`):
for $0 < q \le 1$ and positive reals $x, y, z > 0$ satisfying $x + y + z = 2 + q$ and
$xyz = q$, we have $x^k + y^k + z^k \ge 2 + q^k$ when $k > 1$ and
$x^k + y^k + z^k \le 2 + q^k$ when $k < 1$, with equality for $k \ne 0, 1$ if and only if
$(x, y, z)$ is a permutation of $(q, 1, 1)$, and equality for every admissible triple when
$k = 0$ or $k = 1$.

## Main declarations

* `Papers.arxiv_2609_10633.constraintSet`: the constraint set
  $\mathcal{S}_q = \{(x, y, z) \in (0, \infty)^3 : x + y + z = 2 + q,\; xyz = q\}$.
* `Papers.arxiv_2609_10633.powerSumObj`: the objective $F(x, y, z) = x^k + y^k + z^k$.
* `Papers.arxiv_2609_10633.power_sum_ge_of_one_lt`: for $k > 1$, $x^k + y^k + z^k \ge 2 + q^k$.
* `Papers.arxiv_2609_10633.power_sum_le_of_lt_one`: for $k < 1$, $x^k + y^k + z^k \le 2 + q^k$.
* `Papers.arxiv_2609_10633.power_sum_eq_iff_of_ne_zero_ne_one`: for $k \ne 0, 1$, equality holds
  if and only if $(x, y, z)$ is a permutation of $(q, 1, 1)$.
* `Papers.arxiv_2609_10633.power_sum_eq_of_eq_zero_or_eq_one`: for $k = 0$ or $k = 1$, equality
  holds for every admissible triple $(x, y, z)$.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem:power}`, `\eqref{eq:constraints}`, `\eqref{eq:power}`,
  `\eqref{eq:factor}`, `\eqref{eq:F1}`): `power_sum_ge_of_one_lt`, `power_sum_le_of_lt_one`,
  `power_sum_eq_iff_of_ne_zero_ne_one`, `power_sum_eq_of_eq_zero_or_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_10633

open Set Filter
open scoped Topology

/-- The constraint set $\mathcal{S}_q = \{(x, y, z) \in (0, \infty)^3 :
x + y + z = 2 + q,\; xyz = q\}$ in $\mathbb{R}^3$. -/
def constraintSet (q : ℝ) : Set (Fin 3 → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ p 0 + p 1 + p 2 = 2 + q ∧ p 0 * p 1 * p 2 = q}

/-- Definitional unfolding of `constraintSet`. -/
theorem constraintSet_def (q : ℝ) :
    constraintSet q = {p | (∀ i, 0 < p i) ∧ p 0 + p 1 + p 2 = 2 + q ∧ p 0 * p 1 * p 2 = q} :=
  rfl

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
theorem mem_constraintSet_iff {q : ℝ} {p : Fin 3 → ℝ} :
    p ∈ constraintSet q ↔
      (∀ i, 0 < p i) ∧ p 0 + p 1 + p 2 = 2 + q ∧ p 0 * p 1 * p 2 = q :=
  Iff.rfl

/-- The objective function $F(x, y, z) = x^k + y^k + z^k$ on $\mathbb{R}^3$. -/
noncomputable def powerSumObj (k : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (p 0) ^ k + (p 1) ^ k + (p 2) ^ k

/-- Definitional unfolding of `powerSumObj`. -/
theorem powerSumObj_def (k : ℝ) (p : Fin 3 → ℝ) :
    powerSumObj k p = (p 0) ^ k + (p 1) ^ k + (p 2) ^ k :=
  rfl

/-! ### Elementary and boundary cases ($k = 0, 1$ and $q = 1$) -/

/-- For $k = 0$ or $k = 1$, equality $x^k + y^k + z^k = 2 + q^k$ holds whenever
$x + y + z = 2 + q$. -/
theorem power_sum_eq_of_eq_zero_or_eq_one {q x y z k : ℝ}
    (hsum : x + y + z = 2 + q) (hk : k = 0 ∨ k = 1) :
    x ^ k + y ^ k + z ^ k = 2 + q ^ k := by
  rcases hk with rfl | rfl
  · simp only [Real.rpow_zero]
    norm_num
  · simpa only [Real.rpow_one] using hsum

private lemma eq_one_of_sum_eq_three_of_prod_eq_one {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = 3) (hprod : x * y * z = 1) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  have hsingle : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      a + b + c = 3 → a * b * c = 1 → c = 1 := by
    intro a b c ha hb hc hs hp
    have hab_amgm : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hab_eq : a + b = 3 - c := by linarith
    have h4 : 4 ≤ c * (3 - c) ^ 2 := by
      calc
        4 = 4 * 1 := by ring
        _ = 4 * (a * b * c) := by rw [hp]
        _ = c * (4 * (a * b)) := by ring
        _ ≤ c * (a + b) ^ 2 := mul_le_mul_of_nonneg_left hab_amgm hc.le
        _ = c * (3 - c) ^ 2 := by rw [hab_eq]
    have hfac : (c - 4) * (c - 1) ^ 2 = c * (3 - c) ^ 2 - 4 := by ring
    have hc4 : c - 4 < 0 := by linarith
    have hsq0 : (c - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (c - 1)]
    have hc1 : c - 1 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  refine ⟨hsingle y z x hy hz hx (by linarith) (by linarith [mul_comm (x * y) z, mul_assoc y z x]),
    hsingle z x y hz hx hy (by linarith) (by linarith [mul_assoc z x y, mul_comm z (x * y)]),
    hsingle x y z hx hy hz hsum hprod⟩

/-! ### Strict convexity/concavity of $u \mapsto u^k$ and two-equal-variable comparison -/

private lemma strictConvexOn_rpow_of_neg {k : ℝ} (hk : k < 0) :
    StrictConvexOn ℝ (Ioi 0) fun u : ℝ ↦ u ^ k := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu)) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), deriv (fun t : ℝ ↦ t ^ k) u = k * u ^ (k - 1) := fun u hu ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
  rw [hderiv x hx, hderiv y hy]
  exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) hk

private lemma secant_lt_of_one_lt {t k : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hk : 1 < k) :
    ((1 + t) / 2) ^ k < (1 + t ^ k) / 2 := by
  have hconv := (strictConvexOn_rpow hk).2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
    (show t ∈ Ici (0 : ℝ) from ht0.le) ht1.ne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconv
  convert hconv using 1 <;> ring_nf

private lemma secant_gt_of_pos_lt_one {t k : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hk0 : 0 < k) (hk1 : k < 1) :
    (1 + t ^ k) / 2 < ((1 + t) / 2) ^ k := by
  have hconc := (Real.strictConcaveOn_rpow hk0 hk1).2 (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
    (show t ∈ Ici (0 : ℝ) from ht0.le) ht1.ne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  convert hconc using 1 <;> ring_nf

private lemma secant_lt_of_neg {t k : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hk : k < 0) :
    ((1 + t) / 2) ^ k < (1 + t ^ k) / 2 := by
  have hconv := (strictConvexOn_rpow_of_neg hk).2 (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (show t ∈ Ioi (0 : ℝ) from ht0) ht1.ne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconv
  convert hconv using 1 <;> ring_nf

private lemma f2_sub_f1_eq {t k : ℝ} (ht0 : 0 < t) :
    (2 / (1 + t)) ^ k + 2 * t ^ k - (2 + (2 * t ^ 2 / (1 + t)) ^ k) =
      (1 - t ^ k) * ((2 / (1 + t)) ^ k * (1 + t ^ k) - 2) := by
  have h1t : 0 < 1 + t := by linarith
  have hsplit : (2 * t ^ 2 / (1 + t)) ^ k = (2 / (1 + t)) ^ k * (t ^ k * t ^ k) := by
    have heq : 2 * t ^ 2 / (1 + t) = (2 / (1 + t)) * (t * t) := by ring
    rw [heq, Real.mul_rpow (by positivity) (mul_nonneg ht0.le ht0.le),
      Real.mul_rpow ht0.le ht0.le]
  rw [hsplit]
  ring

private lemma two_equal_branch_gt_of_one_lt {q x t k : ℝ} (hq1 : q < 1)
    (ht : 0 < t) (hsum : x + 2 * t = 2 + q) (hprod : x * t ^ 2 = q)
    (ht_ne : t ≠ 1) (hk : 1 < k) :
    2 + q ^ k < x ^ k + 2 * t ^ k := by
  have hpoly : (t - 1) * (2 * t ^ 2 - q * t - q) = 0 := by
    have h1 : x = 2 + q - 2 * t := by linarith
    rw [h1] at hprod
    linear_combination -hprod
  have hquad : 2 * t ^ 2 - q * t - q = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr ht_ne)
  have h1t : 0 < 1 + t := by linarith
  have hq_eq : q = 2 * t ^ 2 / (1 + t) := by
    rw [eq_div_iff h1t.ne']
    linarith
  have hx_eq : x = 2 / (1 + t) := by
    apply mul_right_cancel₀ (sq_pos_of_pos ht).ne'
    rw [hprod, hq_eq]
    field_simp [h1t.ne', ht.ne']
  have ht1 : t < 1 := by
    have hlt : 2 * t ^ 2 < 1 + t := by nlinarith
    nlinarith
  have hsec := secant_lt_of_one_lt ht ht1 hk
  have hpos_factor : 0 < (2 / (1 + t)) ^ k * (1 + t ^ k) - 2 := by
    have hinv : (2 / (1 + t)) ^ k * ((1 + t) / 2) ^ k = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have h1 : (2 / (1 + t)) * ((1 + t) / 2) = 1 := by field_simp [h1t.ne']
      rw [h1, Real.one_rpow]
    have hbase : 0 < (2 / (1 + t)) ^ k := Real.rpow_pos_of_pos (by positivity) k
    nlinarith
  have h1tk : 0 < 1 - t ^ k := sub_pos.mpr (Real.rpow_lt_one ht.le ht1 (by linarith))
  have hdiff := f2_sub_f1_eq (k := k) ht
  rw [hx_eq, hq_eq]
  nlinarith

private lemma two_equal_branch_lt_of_lt_one {q x t k : ℝ} (hq1 : q < 1)
    (ht : 0 < t) (hsum : x + 2 * t = 2 + q) (hprod : x * t ^ 2 = q)
    (ht_ne : t ≠ 1) (hk1 : k < 1) (hk0 : k ≠ 0) :
    x ^ k + 2 * t ^ k < 2 + q ^ k := by
  have hpoly : (t - 1) * (2 * t ^ 2 - q * t - q) = 0 := by
    have h1 : x = 2 + q - 2 * t := by linarith
    rw [h1] at hprod
    linear_combination -hprod
  have hquad : 2 * t ^ 2 - q * t - q = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr ht_ne)
  have h1t : 0 < 1 + t := by linarith
  have hq_eq : q = 2 * t ^ 2 / (1 + t) := by
    rw [eq_div_iff h1t.ne']
    linarith
  have hx_eq : x = 2 / (1 + t) := by
    apply mul_right_cancel₀ (sq_pos_of_pos ht).ne'
    rw [hprod, hq_eq]
    field_simp [h1t.ne', ht.ne']
  have ht1 : t < 1 := by
    have hlt : 2 * t ^ 2 < 1 + t := by nlinarith
    nlinarith
  have hinv : (2 / (1 + t)) ^ k * ((1 + t) / 2) ^ k = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (2 / (1 + t)) * ((1 + t) / 2) = 1 := by field_simp [h1t.ne']
    rw [h1, Real.one_rpow]
  have hbase : 0 < (2 / (1 + t)) ^ k := Real.rpow_pos_of_pos (by positivity) k
  have hdiff := f2_sub_f1_eq (k := k) ht
  rw [hx_eq, hq_eq]
  rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
  · have hsec := secant_lt_of_neg ht ht1 hk_neg
    have hpos_factor : 0 < (2 / (1 + t)) ^ k * (1 + t ^ k) - 2 := by nlinarith
    have h1tk : 1 - t ^ k < 0 :=
      sub_neg.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht ht1 hk_neg)
    nlinarith
  · have hsec := secant_gt_of_pos_lt_one ht ht1 hk_pos hk1
    have hneg_factor : (2 / (1 + t)) ^ k * (1 + t ^ k) - 2 < 0 := by nlinarith
    have h1tk : 0 < 1 - t ^ k := sub_pos.mpr (Real.rpow_lt_one ht.le ht1 hk_pos)
    nlinarith

/-! ### Compactness of $\mathcal{S}_q$ and Lagrange-multiplier / Rolle reduction -/

private lemma lower_bound_of_mem_constraintSet {q : ℝ} {p : Fin 3 → ℝ}
    (hp : p ∈ constraintSet q) (i : Fin 3) :
    4 * q / (2 + q) ^ 2 ≤ p i := by
  rcases hp with ⟨hpos, hsum, hprod⟩
  have hq0 : 0 < q := by
    rw [← hprod]
    exact mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
  have h2q : 0 < (2 + q) ^ 2 := by positivity
  rw [div_le_iff₀ h2q]
  have hbound : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 2 + q → a * b * c = q →
      4 * q ≤ a * (2 + q) ^ 2 := by
    intro a b c ha hb hc habc habc_prod
    have hbc_amgm : 4 * (b * c) ≤ (b + c) ^ 2 := by nlinarith [sq_nonneg (b - c)]
    have hbc_le : b + c ≤ 2 + q := by linarith
    have hbc_pos : 0 ≤ b + c := by linarith
    have hbc_sq : (b + c) ^ 2 ≤ (2 + q) ^ 2 := by nlinarith
    calc
      4 * q = 4 * (a * (b * c)) := by rw [← habc_prod]; ring
      _ = a * (4 * (b * c)) := by ring
      _ ≤ a * (2 + q) ^ 2 := mul_le_mul_of_nonneg_left (hbc_amgm.trans hbc_sq) ha.le
  fin_cases i
  · exact hbound (p 0) (p 1) (p 2) (hpos 0) (hpos 1) (hpos 2) hsum hprod
  · exact hbound (p 1) (p 2) (p 0) (hpos 1) (hpos 2) (hpos 0) (by linarith)
      (by linarith [mul_comm (p 0 * p 1) (p 2), mul_assoc (p 1) (p 2) (p 0)])
  · exact hbound (p 2) (p 0) (p 1) (hpos 2) (hpos 0) (hpos 1) (by linarith)
      (by linarith [mul_assoc (p 2) (p 0) (p 1), mul_comm (p 2) (p 0 * p 1)])

private lemma isCompact_constraintSet {q : ℝ} (hq0 : 0 < q) :
    IsCompact (constraintSet q) := by
  let lo : ℝ := 4 * q / (2 + q) ^ 2
  let hi : ℝ := 2 + q
  have hlo_pos : 0 < lo := by positivity
  let box : Set (Fin 3 → ℝ) := Set.pi univ (fun _ ↦ Icc lo hi)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : constraintSet q ⊆ box := by
    intro p hp i _
    refine ⟨lower_bound_of_mem_constraintSet hp i, ?_⟩
    rcases hp with ⟨hpos, hsum, _⟩
    fin_cases i <;> dsimp [hi] <;> linarith [hpos 0, hpos 1, hpos 2]
  have hclosed : IsClosed (constraintSet q) := by
    have heq : constraintSet q =
        {p : Fin 3 → ℝ | ∀ i, lo ≤ p i} ∩
          ({p : Fin 3 → ℝ | p 0 + p 1 + p 2 = 2 + q} ∩
            {p : Fin 3 → ℝ | p 0 * p 1 * p 2 = q}) := by
      ext p
      simp only [mem_constraintSet_iff, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hpos, hs, hp⟩ ↦
        ⟨fun i ↦ lower_bound_of_mem_constraintSet ⟨hpos, hs, hp⟩ i, hs, hp⟩, ?_⟩
      rintro ⟨hlo, hs, hp⟩
      exact ⟨fun i ↦ hlo_pos.trans_le (hlo i), hs, hp⟩
    rw [heq]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · rw [show {p : Fin 3 → ℝ | ∀ i, lo ≤ p i} = ⋂ i : Fin 3, {p | lo ≤ p i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq
        (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
        continuous_const
    · exact isClosed_eq
        (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2))
        continuous_const
  exact hbox_compact.of_isClosed_subset hclosed hsub

private lemma witness_mem_constraintSet {q : ℝ} (hq0 : 0 < q) :
    (![q, 1, 1] : Fin 3 → ℝ) ∈ constraintSet q := by
  refine ⟨fun i ↦ ?_, by simp; ring, by simp⟩
  fin_cases i <;> simp [hq0]

private lemma continuousOn_powerSumObj {q k : ℝ} :
    ContinuousOn (powerSumObj k) (constraintSet q) := by
  intro p hp
  have hpos := hp.1
  unfold powerSumObj
  have hc : ∀ i : Fin 3, ContinuousAt (fun x : Fin 3 → ℝ ↦ (x i) ^ k) p := fun i ↦
    ContinuousAt.rpow_const (continuous_apply i).continuousAt (Or.inl (hpos i).ne')
  exact ((hc 0).add (hc 1)).add (hc 2) |>.continuousWithinAt

private lemma exists_hasStrictFDerivAt_sum3 (p : Fin 3 → ℝ) :
    ∃ f' : StrongDual ℝ (Fin 3 → ℝ),
      HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 + x 1 + x 2) f' p ∧
      ∀ j : Fin 3, f' (Pi.single j 1) = 1 := by
  refine ⟨_, ((hasStrictFDerivAt_apply (0 : Fin 3) p).add
    (hasStrictFDerivAt_apply (1 : Fin 3) p)).add (hasStrictFDerivAt_apply (2 : Fin 3) p), ?_⟩
  intro j
  simp only [add_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
  fin_cases j <;> norm_num

private lemma exists_hasStrictFDerivAt_prod3 (p : Fin 3 → ℝ) :
    ∃ f' : StrongDual ℝ (Fin 3 → ℝ),
      HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ x 0 * x 1 * x 2) f' p ∧
      f' (Pi.single 0 1) = p 1 * p 2 ∧
      f' (Pi.single 1 1) = p 2 * p 0 ∧
      f' (Pi.single 2 1) = p 0 * p 1 := by
  refine ⟨_, ((hasStrictFDerivAt_apply (0 : Fin 3) p).mul
    (hasStrictFDerivAt_apply (1 : Fin 3) p)).mul (hasStrictFDerivAt_apply (2 : Fin 3) p), ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  refine ⟨by norm_num [mul_comm], by norm_num [mul_comm], by norm_num⟩

private lemma exists_hasStrictFDerivAt_powerSumObj {k : ℝ} {p : Fin 3 → ℝ}
    (hpos : ∀ i, 0 < p i) :
    ∃ f' : StrongDual ℝ (Fin 3 → ℝ),
      HasStrictFDerivAt (powerSumObj k) f' p ∧
      ∀ j : Fin 3, f' (Pi.single j 1) = k * (p j) ^ (k - 1) := by
  have hc : ∀ i : Fin 3, HasStrictFDerivAt (fun x : Fin 3 → ℝ ↦ (x i) ^ k) _ p := fun i ↦
    (hasStrictFDerivAt_apply i p).rpow_const (Or.inl (hpos i).ne')
  have hfn : ((fun x : Fin 3 → ℝ ↦ (x 0) ^ k) + (fun x ↦ (x 1) ^ k)) + (fun x ↦ (x 2) ^ k) =
      powerSumObj k := by
    ext x
    rfl
  refine ⟨_, hfn ▸ ((hc 0).add (hc 1)).add (hc 2), ?_⟩
  intro j
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  fin_cases j <;> norm_num

private lemma rolle_two_equal_of_rpow_eq {k lam mu q a b c : ℝ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfa : k * a ^ k - lam * a - mu * q = 0)
    (hfb : k * b ^ k - lam * b - mu * q = 0)
    (hfc : k * c ^ k - lam * c - mu * q = 0) :
    a = b ∨ b = c ∨ c = a := by
  by_contra! hne
  rcases hne with ⟨hab, hbc, hca⟩
  let φ : ℝ → ℝ := fun t ↦ k * t ^ k - lam * t - mu * q
  let φ' : ℝ → ℝ := fun t ↦ k ^ 2 * t ^ (k - 1) - lam
  have hderiv : ∀ t > 0, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hr := (Real.hasDerivAt_rpow_const (p := k) (Or.inl ht.ne')).const_mul k
    have hl := (hasDerivAt_id t).const_mul lam
    have hsub : HasDerivAt φ (k * (k * t ^ (k - 1)) - lam * 1) t :=
      (hr.sub hl).sub_const (mu * q)
    convert hsub using 1
    dsimp [φ']
    ring
  have hcont : ContinuousOn φ (Ioi 0) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hφ'_inj : InjOn φ' (Ioi 0) := by
    rcases lt_or_gt_of_ne hk1 with hk_lt | hk_gt
    · refine StrictAntiOn.injOn fun u hu v hv huv ↦ ?_
      dsimp [φ']
      have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
      have hrpow : v ^ (k - 1) < u ^ (k - 1) :=
        Real.rpow_lt_rpow_of_neg hu huv (by linarith)
      nlinarith
    · refine StrictMonoOn.injOn fun u hu v hv huv ↦ ?_
      dsimp [φ']
      have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
      have hrpow : u ^ (k - 1) < v ^ (k - 1) :=
        Real.rpow_lt_rpow hu.le huv (by linarith)
      nlinarith
  have htriple : ∀ t₁ t₂ t₃ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t₃ →
      φ t₁ = 0 → φ t₂ = 0 → φ t₃ = 0 → False := by
    intro t₁ t₂ t₃ ht₁ ht₁₂ ht₂₃ h1 h2 h3
    obtain ⟨c₁, ⟨hc₁_lo, _⟩, hc₁_eq⟩ := exists_deriv_eq_zero ht₁₂
      (hcont.mono fun x hx ↦ ht₁.trans_le hx.1) (h1.trans h2.symm)
    obtain ⟨c₂, ⟨hc₂_lo, _⟩, hc₂_eq⟩ := exists_deriv_eq_zero ht₂₃
      (hcont.mono fun x hx ↦ (ht₁.trans ht₁₂).trans_le hx.1) (h2.trans h3.symm)
    rw [(hderiv c₁ (ht₁.trans hc₁_lo)).deriv] at hc₁_eq
    rw [(hderiv c₂ ((ht₁.trans ht₁₂).trans hc₂_lo)).deriv] at hc₂_eq
    have heq := hφ'_inj (ht₁.trans hc₁_lo) ((ht₁.trans ht₁₂).trans hc₂_lo)
      (hc₁_eq.trans hc₂_eq.symm)
    linarith
  rcases lt_or_gt_of_ne hab with hab' | hab' <;>
    rcases lt_or_gt_of_ne hbc with hbc' | hbc' <;>
    rcases lt_or_gt_of_ne hca with hca' | hca'
  · linarith
  · exact htriple a b c ha hab' hbc' hfa hfb hfc
  · exact htriple c a b hc hca' hab' hfc hfa hfb
  · exact htriple a c b ha hca' hbc' hfa hfc hfb
  · exact htriple b c a hb hbc' hca' hfb hfc hfa
  · exact htriple b a c hb hab' hca' hfb hfa hfc
  · exact htriple c b a hc hbc' hab' hfc hfb hfa
  · linarith

private lemma two_equal_at_localExtrOn {q k : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) {p₀ : Fin 3 → ℝ}
    (hp₀ : p₀ ∈ constraintSet q) (hextr : IsLocalExtrOn (powerSumObj k) (constraintSet q) p₀) :
    p₀ 0 = p₀ 1 ∨ p₀ 1 = p₀ 2 ∨ p₀ 2 = p₀ 0 := by
  obtain ⟨g₀', hg₀', hg₀'_eval⟩ := exists_hasStrictFDerivAt_sum3 p₀
  obtain ⟨g₁', hg₁', hg₁'_0, hg₁'_1, hg₁'_2⟩ := exists_hasStrictFDerivAt_prod3 p₀
  obtain ⟨φ', hφ', hφ'_eval⟩ := exists_hasStrictFDerivAt_powerSumObj hp₀.1
  let g : Fin 2 → (Fin 3 → ℝ) → ℝ :=
    ![fun x ↦ x 0 + x 1 + x 2, fun x ↦ x 0 * x 1 * x 2]
  let g' : Fin 2 → StrongDual ℝ (Fin 3 → ℝ) := ![g₀', g₁']
  have hg' : ∀ i : Fin 2, HasStrictFDerivAt (g i) (g' i) p₀ := by
    intro i
    fin_cases i
    · exact hg₀'
    · exact hg₁'
  have hopen : IsOpen {p : Fin 3 → ℝ | ∀ i, 0 < p i} := by
    have heq : {p : Fin 3 → ℝ | ∀ i, 0 < p i} =
        {p : Fin 3 → ℝ | 0 < p 0} ∩ ({p | 0 < p 1} ∩ {p | 0 < p 2}) := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
      fin_cases i <;> assumption
    rw [heq]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt continuous_const (continuous_apply 2)))
  have hev : constraintSet q =ᶠ[𝓝 p₀] {x | ∀ i : Fin 2, g i x = g i p₀} := by
    rw [Filter.eventuallyEqSet_iff, Filter.eventually_iff_exists_mem]
    refine ⟨{p : Fin 3 → ℝ | ∀ i, 0 < p i}, hopen.mem_nhds hp₀.1, fun x hx ↦ ?_⟩
    simp only [mem_constraintSet_iff, mem_ofPred_eq, Fin.forall_fin_two, g,
      Matrix.cons_val_zero, Matrix.cons_val_one, hp₀.2.1, hp₀.2.2]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hx, h1, h2⟩⟩
  have hextr_eq : IsLocalExtrOn (powerSumObj k) {x | ∀ i : Fin 2, g i x = g i p₀} p₀ := by
    simpa only [IsLocalExtrOn, IsLocalExtr, nhdsWithin_eq_iff_eventuallyEqSet.mpr hev] using hextr
  obtain ⟨Λ, Λ₀, hΛ_ne, hmult⟩ :=
    hextr_eq.exists_multipliers_of_hasStrictFDerivAt hg' hφ'
  have heq_coord : ∀ j : Fin 3,
      Λ 0 * g₀' (Pi.single j 1) + Λ 1 * g₁' (Pi.single j 1) +
        Λ₀ * (k * (p₀ j) ^ (k - 1)) = 0 := by
    intro j
    have h := congrArg (fun f : StrongDual ℝ (Fin 3 → ℝ) ↦ f (Pi.single j 1)) hmult
    simp only [Fin.sum_univ_two, add_apply, smul_apply, zero_apply, smul_eq_mul,
      hφ'_eval] at h
    simpa [g', add_assoc] using h
  have h0 : Λ 0 + Λ 1 * (p₀ 1 * p₀ 2) + Λ₀ * (k * (p₀ 0) ^ (k - 1)) = 0 := by
    have := heq_coord 0
    rw [hg₀'_eval 0, hg₁'_0, mul_one] at this
    exact this
  have h1 : Λ 0 + Λ 1 * (p₀ 2 * p₀ 0) + Λ₀ * (k * (p₀ 1) ^ (k - 1)) = 0 := by
    have := heq_coord 1
    rw [hg₀'_eval 1, hg₁'_1, mul_one] at this
    exact this
  have h2 : Λ 0 + Λ 1 * (p₀ 0 * p₀ 1) + Λ₀ * (k * (p₀ 2) ^ (k - 1)) = 0 := by
    have := heq_coord 2
    rw [hg₀'_eval 2, hg₁'_2, mul_one] at this
    exact this
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro hΛ₀
    rw [hΛ₀, zero_mul, add_zero] at h0 h1 h2
    have hΛ₁_ne : Λ 1 ≠ 0 := by
      intro hΛ₁
      rw [hΛ₁, zero_mul, add_zero] at h0
      apply hΛ_ne
      refine Prod.ext ?_ hΛ₀
      ext idx
      fin_cases idx <;> simp [h0, hΛ₁]
    have hp01 : p₀ 0 = p₀ 1 := by
      have hdiff : Λ 1 * (p₀ 2 * (p₀ 1 - p₀ 0)) = 0 := by linear_combination h0 - h1
      have hfac := (mul_eq_zero.mp hdiff).resolve_left hΛ₁_ne
      have hsub := (mul_eq_zero.mp hfac).resolve_left (hp₀.1 2).ne'
      linarith
    have hp12 : p₀ 1 = p₀ 2 := by
      have hdiff : Λ 1 * (p₀ 0 * (p₀ 2 - p₀ 1)) = 0 := by linear_combination h1 - h2
      have hfac := (mul_eq_zero.mp hdiff).resolve_left hΛ₁_ne
      have hsub := (mul_eq_zero.mp hfac).resolve_left (hp₀.1 0).ne'
      linarith
    have hsum3 : 3 * p₀ 0 = 2 + q := by linarith [hp₀.2.1]
    have hprod3 : (p₀ 0) ^ 3 = q := by
      calc
        (p₀ 0) ^ 3 = p₀ 0 * p₀ 0 * p₀ 0 := by ring
        _ = p₀ 0 * p₀ 1 * p₀ 2 := by rw [hp01, hp12]
        _ = q := hp₀.2.2
    have hpoly : (q - 1) ^ 2 * (q + 8) = 0 := by
      calc
        (q - 1) ^ 2 * (q + 8) = (2 + q) ^ 3 - 27 * q := by ring
        _ = (3 * p₀ 0) ^ 3 - 27 * (p₀ 0) ^ 3 := by rw [hsum3, hprod3]
        _ = 0 := by ring
    have hq_ne1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
    have hq8 : 0 < q + 8 := by linarith
    have hne0 : (q - 1) ^ 2 * (q + 8) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq_ne1) hq8.ne'
    exact hne0 hpoly
  let lam : ℝ := -Λ 0 / Λ₀
  let mu : ℝ := -Λ 1 / Λ₀
  have hroot : ∀ j : Fin 3, k * (p₀ j) ^ k - lam * p₀ j - mu * q = 0 := by
    have hpow_mul : ∀ x : ℝ, 0 < x → x * x ^ (k - 1) = x ^ k := by
      intro x hx
      calc
        x * x ^ (k - 1) = x ^ (1 : ℝ) * x ^ (k - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (k - 1)) := (Real.rpow_add hx 1 (k - 1)).symm
        _ = x ^ k := by ring_nf
    intro j
    fin_cases j
    · have hmul := congrArg (fun t ↦ p₀ 0 / Λ₀ * t) h0
      rw [mul_zero] at hmul
      have hstep : k * (p₀ 0 * (p₀ 0) ^ (k - 1)) - lam * p₀ 0 -
          mu * (p₀ 0 * p₀ 1 * p₀ 2) = 0 := by
        dsimp [lam, mu]
        field_simp [hΛ₀_ne] at hmul ⊢
        linarith
      rwa [hpow_mul (p₀ 0) (hp₀.1 0), hp₀.2.2] at hstep
    · have hmul := congrArg (fun t ↦ p₀ 1 / Λ₀ * t) h1
      rw [mul_zero] at hmul
      have hstep : k * (p₀ 1 * (p₀ 1) ^ (k - 1)) - lam * p₀ 1 -
          mu * (p₀ 0 * p₀ 1 * p₀ 2) = 0 := by
        dsimp [lam, mu]
        field_simp [hΛ₀_ne] at hmul ⊢
        linarith
      rwa [hpow_mul (p₀ 1) (hp₀.1 1), hp₀.2.2] at hstep
    · have hmul := congrArg (fun t ↦ p₀ 2 / Λ₀ * t) h2
      rw [mul_zero] at hmul
      have hstep : k * (p₀ 2 * (p₀ 2) ^ (k - 1)) - lam * p₀ 2 -
          mu * (p₀ 0 * p₀ 1 * p₀ 2) = 0 := by
        dsimp [lam, mu]
        field_simp [hΛ₀_ne] at hmul ⊢
        linarith
      rwa [hpow_mul (p₀ 2) (hp₀.1 2), hp₀.2.2] at hstep
  exact rolle_two_equal_of_rpow_eq hk0 hk1 (hp₀.1 0) (hp₀.1 1) (hp₀.1 2)
    (hroot 0) (hroot 1) (hroot 2)

private lemma perm_of_two_equal_and_eq_f1_of_one_lt {q k : ℝ} (hq1 : q < 1)
    (hk : 1 < k) {p : Fin 3 → ℝ} (hp : p ∈ constraintSet q)
    (heq_coord : p 0 = p 1 ∨ p 1 = p 2 ∨ p 2 = p 0) (hle : powerSumObj k p ≤ 2 + q ^ k) :
    (p 0 = q ∧ p 1 = 1 ∧ p 2 = 1) ∨
      (p 0 = 1 ∧ p 1 = q ∧ p 2 = 1) ∨
      (p 0 = 1 ∧ p 1 = 1 ∧ p 2 = q) := by
  rcases hp with ⟨hpos, hsum, hprod⟩
  rcases heq_coord with h01 | h12 | h20
  · by_cases ht1 : p 0 = 1
    · have hp1 : p 1 = 1 := h01.symm.trans ht1
      have hp2 : p 2 = q := by linarith
      exact Or.inr (Or.inr ⟨ht1, hp1, hp2⟩)
    · exfalso
      have hlt := two_equal_branch_gt_of_one_lt (x := p 2) (t := p 0) hq1 (hpos 0)
        (by linarith) (by calc p 2 * p 0 ^ 2 = p 0 * p 1 * p 2 := by rw [← h01]; ring
          _ = q := hprod) ht1 hk
      dsimp [powerSumObj] at hle
      rw [← h01] at hle
      linarith
  · by_cases ht1 : p 1 = 1
    · have hp2 : p 2 = 1 := h12.symm.trans ht1
      have hp0 : p 0 = q := by linarith
      exact Or.inl ⟨hp0, ht1, hp2⟩
    · exfalso
      have hlt := two_equal_branch_gt_of_one_lt (x := p 0) (t := p 1) hq1 (hpos 1)
        (by linarith) (by calc p 0 * p 1 ^ 2 = p 0 * p 1 * p 2 := by rw [← h12]; ring
          _ = q := hprod) ht1 hk
      dsimp [powerSumObj] at hle
      rw [← h12] at hle
      linarith
  · by_cases ht1 : p 2 = 1
    · have hp0 : p 0 = 1 := h20.symm.trans ht1
      have hp1 : p 1 = q := by linarith
      exact Or.inr (Or.inl ⟨hp0, hp1, ht1⟩)
    · exfalso
      have hlt := two_equal_branch_gt_of_one_lt (x := p 1) (t := p 2) hq1 (hpos 2)
        (by linarith) (by calc p 1 * p 2 ^ 2 = p 0 * p 1 * p 2 := by rw [← h20]; ring
          _ = q := hprod) ht1 hk
      dsimp [powerSumObj] at hle
      rw [← h20] at hle
      linarith

private lemma perm_of_two_equal_and_eq_f1_of_lt_one {q k : ℝ} (hq1 : q < 1)
    (hk1 : k < 1) (hk0 : k ≠ 0) {p : Fin 3 → ℝ} (hp : p ∈ constraintSet q)
    (heq_coord : p 0 = p 1 ∨ p 1 = p 2 ∨ p 2 = p 0) (hge : 2 + q ^ k ≤ powerSumObj k p) :
    (p 0 = q ∧ p 1 = 1 ∧ p 2 = 1) ∨
      (p 0 = 1 ∧ p 1 = q ∧ p 2 = 1) ∨
      (p 0 = 1 ∧ p 1 = 1 ∧ p 2 = q) := by
  rcases hp with ⟨hpos, hsum, hprod⟩
  rcases heq_coord with h01 | h12 | h20
  · by_cases ht1 : p 0 = 1
    · have hp1 : p 1 = 1 := h01.symm.trans ht1
      have hp2 : p 2 = q := by linarith
      exact Or.inr (Or.inr ⟨ht1, hp1, hp2⟩)
    · exfalso
      have hlt := two_equal_branch_lt_of_lt_one (x := p 2) (t := p 0) hq1 (hpos 0)
        (by linarith) (by calc p 2 * p 0 ^ 2 = p 0 * p 1 * p 2 := by rw [← h01]; ring
          _ = q := hprod) ht1 hk1 hk0
      dsimp [powerSumObj] at hge
      rw [← h01] at hge
      linarith
  · by_cases ht1 : p 1 = 1
    · have hp2 : p 2 = 1 := h12.symm.trans ht1
      have hp0 : p 0 = q := by linarith
      exact Or.inl ⟨hp0, ht1, hp2⟩
    · exfalso
      have hlt := two_equal_branch_lt_of_lt_one (x := p 0) (t := p 1) hq1 (hpos 1)
        (by linarith) (by calc p 0 * p 1 ^ 2 = p 0 * p 1 * p 2 := by rw [← h12]; ring
          _ = q := hprod) ht1 hk1 hk0
      dsimp [powerSumObj] at hge
      rw [← h12] at hge
      linarith
  · by_cases ht1 : p 2 = 1
    · have hp0 : p 0 = 1 := h20.symm.trans ht1
      have hp1 : p 1 = q := by linarith
      exact Or.inr (Or.inl ⟨hp0, hp1, ht1⟩)
    · exfalso
      have hlt := two_equal_branch_lt_of_lt_one (x := p 1) (t := p 2) hq1 (hpos 2)
        (by linarith) (by calc p 1 * p 2 ^ 2 = p 0 * p 1 * p 2 := by rw [← h20]; ring
          _ = q := hprod) ht1 hk1 hk0
      dsimp [powerSumObj] at hge
      rw [← h20] at hge
      linarith

/-! ### Main Lemma 2.1 -/

/-- **Lemma 2.1**: for $0 < q \le 1$, positive reals $x, y, z > 0$ with
$x + y + z = 2 + q$ and $xyz = q$, and $k > 1$, we have $x^k + y^k + z^k \ge 2 + q^k$. -/
theorem power_sum_ge_of_one_lt {q x y z k : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = 2 + q) (hprod : x * y * z = q) (hk : 1 < k) :
    2 + q ^ k ≤ x ^ k + y ^ k + z ^ k := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · obtain ⟨rfl, rfl, rfl⟩ := eq_one_of_sum_eq_three_of_prod_eq_one hx hy hz
      (by linarith) hprod
    simp only [Real.one_rpow]
    norm_num
  · obtain ⟨pmin, hpmin_mem, hpmin_isMin⟩ := (isCompact_constraintSet hq0).exists_isMinOn
      ⟨![q, 1, 1], witness_mem_constraintSet hq0⟩ continuousOn_powerSumObj
    have heq_coord := two_equal_at_localExtrOn hq0 hq_lt (by linarith) hk.ne' hpmin_mem
      (Or.inl hpmin_isMin.isLocalMinOn)
    have hmin_le : powerSumObj k pmin ≤ 2 + q ^ k := by
      have hw : powerSumObj k pmin ≤ powerSumObj k ![q, 1, 1] :=
        hpmin_isMin (witness_mem_constraintSet hq0)
      have hw_val : powerSumObj k ![q, 1, 1] = q ^ k + 1 ^ k + 1 ^ k := rfl
      rw [hw_val, Real.one_rpow] at hw
      dsimp [powerSumObj] at hw ⊢
      linarith
    have hperm := perm_of_two_equal_and_eq_f1_of_one_lt hq_lt hk hpmin_mem heq_coord hmin_le
    have hpmin_val : powerSumObj k pmin = 2 + q ^ k := by
      rcases hperm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        simp only [powerSumObj, h0, h1, h2, Real.one_rpow] <;> ring
    have hp_mem : (![x, y, z] : Fin 3 → ℝ) ∈ constraintSet q := by
      refine ⟨fun i ↦ ?_, by simpa using hsum, by simpa using hprod⟩
      fin_cases i <;> simp [hx, hy, hz]
    have hle : powerSumObj k pmin ≤ powerSumObj k ![x, y, z] := hpmin_isMin hp_mem
    have hxyz_val : powerSumObj k ![x, y, z] = x ^ k + y ^ k + z ^ k := rfl
    rw [hpmin_val, hxyz_val] at hle
    exact hle

/-- **Lemma 2.1**: for $0 < q \le 1$, positive reals $x, y, z > 0$ with
$x + y + z = 2 + q$ and $xyz = q$, and $k < 1$, we have $x^k + y^k + z^k \le 2 + q^k$. -/
theorem power_sum_le_of_lt_one {q x y z k : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = 2 + q) (hprod : x * y * z = q) (hk : k < 1) :
    x ^ k + y ^ k + z ^ k ≤ 2 + q ^ k := by
  by_cases hk0 : k = 0
  · exact (power_sum_eq_of_eq_zero_or_eq_one hsum (Or.inl hk0)).le
  · rcases eq_or_lt_of_le hq1 with rfl | hq_lt
    · obtain ⟨rfl, rfl, rfl⟩ := eq_one_of_sum_eq_three_of_prod_eq_one hx hy hz
        (by linarith) hprod
      simp only [Real.one_rpow]
      norm_num
    · obtain ⟨pmax, hpmax_mem, hpmax_isMax⟩ := (isCompact_constraintSet hq0).exists_isMaxOn
        ⟨![q, 1, 1], witness_mem_constraintSet hq0⟩ continuousOn_powerSumObj
      have heq_coord := two_equal_at_localExtrOn hq0 hq_lt hk0 hk.ne hpmax_mem
        (Or.inr hpmax_isMax.isLocalMaxOn)
      have hmax_ge : 2 + q ^ k ≤ powerSumObj k pmax := by
        have hw : powerSumObj k ![q, 1, 1] ≤ powerSumObj k pmax :=
          hpmax_isMax (witness_mem_constraintSet hq0)
        have hw_val : powerSumObj k ![q, 1, 1] = q ^ k + 1 ^ k + 1 ^ k := rfl
        rw [hw_val, Real.one_rpow] at hw
        dsimp [powerSumObj] at hw ⊢
        linarith
      have hperm := perm_of_two_equal_and_eq_f1_of_lt_one hq_lt hk hk0 hpmax_mem
        heq_coord hmax_ge
      have hpmax_val : powerSumObj k pmax = 2 + q ^ k := by
        rcases hperm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          simp only [powerSumObj, h0, h1, h2, Real.one_rpow] <;> ring
      have hp_mem : (![x, y, z] : Fin 3 → ℝ) ∈ constraintSet q := by
        refine ⟨fun i ↦ ?_, by simpa using hsum, by simpa using hprod⟩
        fin_cases i <;> simp [hx, hy, hz]
      have hge : powerSumObj k ![x, y, z] ≤ powerSumObj k pmax := hpmax_isMax hp_mem
      have hxyz_val : powerSumObj k ![x, y, z] = x ^ k + y ^ k + z ^ k := rfl
      rw [hpmax_val, hxyz_val] at hge
      exact hge

/-- **Lemma 2.1 (`\label{lem:power}`, equality case)**: for $0 < q \le 1$, positive reals
$x, y, z > 0$ with $x + y + z = 2 + q$ and $xyz = q$, and $k \ne 0, 1$, equality
$x^k + y^k + z^k = 2 + q^k$ holds if and only if $(x, y, z)$ is a permutation of $(q, 1, 1)$. -/
theorem power_sum_eq_iff_of_ne_zero_ne_one {q x y z k : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hsum : x + y + z = 2 + q) (hprod : x * y * z = q) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    x ^ k + y ^ k + z ^ k = 2 + q ^ k ↔
      (x = q ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = q ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = q) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hq1 with rfl | hq_lt
    · obtain ⟨rfl, rfl, rfl⟩ := eq_one_of_sum_eq_three_of_prod_eq_one hx hy hz
        (by linarith) hprod
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · let p : Fin 3 → ℝ := ![x, y, z]
      have hp_mem : p ∈ constraintSet q := by
        refine ⟨fun i ↦ ?_, by simpa [p] using hsum, by simpa [p] using hprod⟩
        fin_cases i <;> simp [p, hx, hy, hz]
      rcases lt_or_gt_of_ne hk1 with hk_lt | hk_gt
      · have hisMax : IsMaxOn (powerSumObj k) (constraintSet q) p := by
          intro w hw
          have hw_le := power_sum_le_of_lt_one hq0 hq1 (hw.1 0) (hw.1 1) (hw.1 2)
            hw.2.1 hw.2.2 hk_lt
          dsimp [powerSumObj, p] at heq hw_le ⊢
          linarith
        have heq_coord := two_equal_at_localExtrOn hq0 hq_lt hk0 hk1 hp_mem
          (Or.inr hisMax.isLocalMaxOn)
        have hperm := perm_of_two_equal_and_eq_f1_of_lt_one hq_lt hk_lt hk0 hp_mem
          heq_coord (by simp [powerSumObj, p, heq])
        simpa [p] using hperm
      · have hisMin : IsMinOn (powerSumObj k) (constraintSet q) p := by
          intro w hw
          have hw_ge := power_sum_ge_of_one_lt hq0 hq1 (hw.1 0) (hw.1 1) (hw.1 2)
            hw.2.1 hw.2.2 hk_gt
          dsimp [powerSumObj, p] at heq hw_ge ⊢
          linarith
        have heq_coord := two_equal_at_localExtrOn hq0 hq_lt hk0 hk1 hp_mem
          (Or.inl hisMin.isLocalMinOn)
        have hperm := perm_of_two_equal_and_eq_f1_of_one_lt hq_lt hk_gt hp_mem
          heq_coord (by simp [powerSumObj, p, heq])
        simpa [p] using hperm
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp only [Real.one_rpow] <;> ring

end Papers.arxiv_2609_10633
