module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.BarycentricSpanner
public import Papers.arxiv_2602_02087.SpectralVariance
public import Papers.arxiv_2602_02087.MultiScaleRegret
public import Papers.arxiv_2602_02087.CombinatorialSettings

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `Lazy-ComBCP` Core Algorithm, Generalized KL Projection, and OMD Analysis

This module formalizes the Carathéodory decomposition and generalized-KL Bregman projection
specifications on `scaledActionPolytope`, the generalized-KL Pythagorean theorem, the Online Mirror
Descent (OMD) external-regret bound on the scaled action polytope $\mathcal{P}$, and Algorithm 2
(`Lazy-ComBCP` / `Swap-ComBCP`) of Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient
Swap Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2602_02087.genKLDivergence_nonneg`,
  `Papers.arxiv_2602_02087.genKLDivergence_pythagorean`,
  `Papers.arxiv_2602_02087.IsPolytopeKLProj.pythagorean`,
  `Papers.arxiv_2602_02087.omd_regret_le`: generalized-KL Bregman Pythagorean inequality for
  arbitrary convex sets in $\mathbb{R}^d_{\ge 0}$ and deterministic OMD regret bound.
- `Papers.arxiv_2602_02087.lazyComBCPState`, `Papers.arxiv_2602_02087.lazyComBCPPolicy`,
  `Papers.arxiv_2602_02087.swapComBCPLearner`, `Papers.arxiv_2602_02087.swapComBCP`:
  Algorithm 2 (`alg:lazy_combcp`) and its Master Multi-Scale instantiation `Swap-ComBCP`.

## Source correspondence

- `5-combcp.tex:4–27`: `lazyComBCPState`, `lazyComBCPPolicy`,
  `swapComBCPLearner`, `swapComBCP`.
- `5-combcp.tex:129–136` & `appendix.tex:532–558`:
  `genKLDivergence_pythagorean`, `omd_regret_le`, `genKLDivergence_scaled_unif_eq`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-! ### 1. Generalized KL Pythagorean Inequality and OMD Regret -/

/-- Nonnegativity of `genKLDivergence p q` whenever `∀ i, 0 ≤ p i` and `∀ i, 0 < q i`. -/
theorem genKLDivergence_nonneg {d : ℕ} {p q : Fin d → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    0 ≤ genKLDivergence p q := by
  rw [genKLDivergence_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hp i) with hz | hpos
  · simp [← hz, (hq i).le]
  · have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hq i) hpos)) hpos.le
    rw [← inv_div, Real.log_inv, inv_div] at hlog
    have hmul : p i * (q i / p i - 1) = q i - p i := by field_simp [hpos.ne']
    linarith

/-- Self-divergence `genKLDivergence p p` vanishes for every nonnegative vector `p`. -/
theorem genKLDivergence_self {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i) :
    genKLDivergence p p = 0 := by
  rw [genKLDivergence_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hp i) with hz | hpos
  · simp [← hz]
  · simp [div_self hpos.ne']

private theorem genKL_term_convex_segment {y p q t : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p)
    (hq : 0 < q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let z := (1 - t) * y + t * p
    (z * Real.log (z / q) - z + q) - (y * Real.log (y / q) - y + q) ≤
      t * ((p * Real.log (p / q) - p + q) - (y * Real.log (y / q) - y + q)) := by
  have hz : 0 ≤ (1 - t) * y + t * p := add_nonneg (mul_nonneg (by linarith) hy) (mul_nonneg ht0 hp)
  have hconv := Real.convexOn_mul_log.2 hy hp (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at hconv
  have hlog_eq : ∀ u : ℝ, 0 ≤ u → u * Real.log (u / q) = u * Real.log u - u * Real.log q := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hupos
    · simp
    · rw [Real.log_div hupos.ne' hq.ne']; ring
  dsimp only
  rw [hlog_eq _ hz, hlog_eq y hy, hlog_eq p hp]
  nlinarith

/-- Support inclusion for generalized-KL minimization over any convex nonnegative set `P`:
if `y ∈ P` minimizes `genKLDivergence · qt` over `P` (`∀ i, 0 < qt i`), then for every
`p ∈ P`, every coordinate with `p i > 0` must satisfy `y i > 0`. -/
theorem pos_of_isMinOn_genKLDivergence {d : ℕ} {P : Set (Fin d → ℝ)} (hP : Convex ℝ P)
    (hPnonneg : ∀ z ∈ P, ∀ i, 0 ≤ z i) {qt y : Fin d → ℝ} (hqt : ∀ i, 0 < qt i)
    (hy : y ∈ P) (hmin : ∀ p ∈ P, genKLDivergence y qt ≤ genKLDivergence p qt)
    {p : Fin d → ℝ} (hp : p ∈ P) {i : Fin d} (hpi : 0 < p i) :
    0 < y i := by
  by_contra hy_le
  have hy0 : y i = 0 := le_antisymm (not_lt.mp hy_le) (hPnonneg y hy i)
  let term : (Fin d → ℝ) → Fin d → ℝ := fun z j ↦ z j * Real.log (z j / qt j) - z j + qt j
  let C₀ : ℝ := ∑ j ∈ Finset.univ.erase i, (term p j - term y j)
  let C₁ : ℝ := p i * (Real.log (p i / qt i) - 1) + C₀
  let t : ℝ := min ((1 : ℝ) / 2) (Real.exp (-(C₁ + 1) / p i))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_exp : t ≤ Real.exp (-(C₁ + 1) / p i) := min_le_right _ _
  let zt : Fin d → ℝ := (1 - t) • y + t • p
  have hzt_mem : zt ∈ P := hP hy hp (by linarith) ht_pos.le (by ring)
  have hdiff_nonneg : 0 ≤ genKLDivergence zt qt - genKLDivergence y qt :=
    sub_nonneg.mpr (hmin zt hzt_mem)
  rw [genKLDivergence_def, genKLDivergence_def, ← Finset.sum_sub_distrib] at hdiff_nonneg
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ term zt j - term y j) (Finset.mem_univ i)
  have hi_term :
      term zt i - term y i = t * (p i * Real.log t + p i * (Real.log (p i / qt i) - 1)) := by
    have hzi : zt i = t * p i := by simp [zt, hy0]
    have hlog_mul : Real.log (t * p i / qt i) = Real.log t + Real.log (p i / qt i) := by
      rw [mul_div_assoc, Real.log_mul ht_pos.ne' (div_pos hpi (hqt i)).ne']
    simp only [term, hzi, hy0, zero_mul, zero_div, Real.log_zero, sub_zero, zero_add]
    rw [hlog_mul]; ring
  have hother_term : ∑ j ∈ Finset.univ.erase i, (term zt j - term y j) ≤ t * C₀ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      genKL_term_convex_segment (hPnonneg y hy j) (hPnonneg p hp j) (hqt j) ht_pos.le ht_le1
  have hcomb : 0 ≤ t * (p i * Real.log t + C₁) := by
    have hsum_eq : ∑ j : Fin d, (term zt j - term y j) =
        (term zt i - term y i) + ∑ j ∈ Finset.univ.erase i, (term zt j - term y j) := hsplit.symm
    change 0 ≤ ∑ j : Fin d, (term zt j - term y j) at hdiff_nonneg
    rw [hsum_eq, hi_term] at hdiff_nonneg
    dsimp only [C₁]; linarith
  have hlog_t : Real.log t ≤ -(C₁ + 1) / p i := (Real.log_le_iff_le_exp ht_pos).mpr ht_exp
  have hmul_log : p i * Real.log t ≤ -(C₁ + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_t hpi.le
    rwa [mul_div_cancel₀ _ hpi.ne'] at h1
  have hprod_neg : t * (p i * Real.log t + C₁) < 0 :=
    mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

/-- **Generalized KL Projection Pythagorean Inequality** on any convex nonnegative set
`P ⊆ ℝ^d_{≥ 0}`: if `y ∈ P` minimizes `genKLDivergence · qt` over `P` (`∀ i, 0 < qt i`), then
for every `p ∈ P`, `genKLDivergence p y + genKLDivergence y qt ≤ genKLDivergence p qt`. -/
theorem genKLDivergence_pythagorean {d : ℕ} {P : Set (Fin d → ℝ)} (hP : Convex ℝ P)
    (hPnonneg : ∀ z ∈ P, ∀ i, 0 ≤ z i) {qt y : Fin d → ℝ} (hqt : ∀ i, 0 < qt i)
    (hy : y ∈ P) (hmin : ∀ p ∈ P, genKLDivergence y qt ≤ genKLDivergence p qt)
    {p : Fin d → ℝ} (hp : p ∈ P) :
    genKLDivergence p y + genKLDivergence y qt ≤ genKLDivergence p qt := by
  have hsupp : ∀ i : Fin d, p i = 0 ∨ 0 < y i := fun i ↦ by
    rcases eq_or_lt_of_le (hPnonneg p hp i) with hz | hpi
    · exact Or.inl hz.symm
    · exact Or.inr (pos_of_isMinOn_genKLDivergence hP hPnonneg hqt hy hmin hp hpi)
  have hgrad_id :
      genKLDivergence p qt - genKLDivergence p y - genKLDivergence y qt =
        ∑ i : Fin d, (p i - y i) * Real.log (y i / qt i) := by
    rw [genKLDivergence_def, genKLDivergence_def, genKLDivergence_def,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hPnonneg y hy i) with hy0 | hypos
    · have hp0 : p i = 0 := (hsupp i).resolve_right (by linarith)
      simp [← hy0, hp0]
    · rcases eq_or_lt_of_le (hPnonneg p hp i) with hp0 | hppos
      · simp [← hp0]; ring
      · have hlog_sub : Real.log (p i / qt i) - Real.log (p i / y i) = Real.log (y i / qt i) := by
          rw [Real.log_div hppos.ne' (hqt i).ne', Real.log_div hppos.ne' hypos.ne',
            Real.log_div hypos.ne' (hqt i).ne']
          ring
        calc (p i * Real.log (p i / qt i) - p i + qt i) -
              (p i * Real.log (p i / y i) - p i + y i) -
              (y i * Real.log (y i / qt i) - y i + qt i)
            = p i * (Real.log (p i / qt i) - Real.log (p i / y i)) -
                y i * Real.log (y i / qt i) := by ring
          _ = (p i - y i) * Real.log (y i / qt i) := by rw [hlog_sub]; ring
  let S : ℝ := ∑ i : Fin d, (p i - y i) * Real.log (y i / qt i)
  let K : ℝ := ∑ i : Fin d, if y i = 0 then 0 else (p i - y i) ^ 2 / y i
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hPnonneg y hy i)
  have hS_nonneg : 0 ≤ S := by
    by_contra hS_neg
    push Not at hS_neg
    let t : ℝ := min ((1 : ℝ) / 2) ((-S) / (2 * (K + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_bound : t * K < -S := by
      have ht_le : t ≤ (-S) / (2 * (K + 1)) := min_le_right _ _
      have h1 : t * K ≤ ((-S) / (2 * (K + 1))) * K := mul_le_mul_of_nonneg_right ht_le hK_nonneg
      have h2 : ((-S) / (2 * (K + 1))) * K < -S := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (K + 1))]; nlinarith
      exact h1.trans_lt h2
    let zt : Fin d → ℝ := (1 - t) • y + t • p
    have hzt_mem : zt ∈ P := hP hy hp (by linarith) ht_pos.le (by ring)
    have hterm_le : ∀ i : Fin d,
        (zt i * Real.log (zt i / qt i) - zt i + qt i) -
          (y i * Real.log (y i / qt i) - y i + qt i) ≤
        t * ((p i - y i) * Real.log (y i / qt i)) +
          t ^ 2 * (if y i = 0 then 0 else (p i - y i) ^ 2 / y i) := by
      intro i
      have hzi_eq : zt i = y i + t * (p i - y i) := by simp [zt]; ring
      rcases eq_or_lt_of_le (hPnonneg y hy i) with hy0 | hypos
      · have hp0 : p i = 0 := (hsupp i).resolve_right (by linarith)
        simp [hzi_eq, ← hy0, hp0]
      · have hzi_pos : 0 < zt i := by
          have : zt i = (1 - t) * y i + t * p i := by simp [zt]
          linarith [mul_pos (by linarith : 0 < 1 - t) hypos,
            mul_nonneg ht_pos.le (hPnonneg p hp i)]
        have hmul_log : zt i * Real.log (zt i / y i) ≤ zt i * (zt i / y i - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos hzi_pos hypos)) hzi_pos.le
        have hquad : zt i * (zt i / y i - 1) - t * (p i - y i) =
            t ^ 2 * ((p i - y i) ^ 2 / y i) := by
          rw [hzi_eq]; field_simp [hypos.ne']; ring
        have hlog_split : Real.log (zt i / qt i) =
            Real.log (zt i / y i) + Real.log (y i / qt i) := by
          rw [Real.log_div hzi_pos.ne' (hqt i).ne', Real.log_div hzi_pos.ne' hypos.ne',
            Real.log_div hypos.ne' (hqt i).ne']
          ring
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hypos.ne', hlog_split]
        have hrew : (zt i * (Real.log (zt i / y i) + Real.log (y i / qt i)) - zt i + qt i) -
            (y i * Real.log (y i / qt i) - y i + qt i) =
            (zt i * Real.log (zt i / y i) - t * (p i - y i)) +
              t * ((p i - y i) * Real.log (y i / qt i)) := by rw [hzi_eq]; ring
        rw [hrew]; linarith
    have hsum_le : genKLDivergence zt qt - genKLDivergence y qt ≤ t * S + t ^ 2 * K := by
      rw [genKLDivergence_def, genKLDivergence_def, ← Finset.sum_sub_distrib]
      calc ∑ i : Fin d, ((zt i * Real.log (zt i / qt i) - zt i + qt i) -
              (y i * Real.log (y i / qt i) - y i + qt i))
          ≤ ∑ i : Fin d, (t * ((p i - y i) * Real.log (y i / qt i)) +
              t ^ 2 * (if y i = 0 then 0 else (p i - y i) ^ 2 / y i)) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = t * S + t ^ 2 * K := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hnonneg : 0 ≤ t * (S + t * K) := by
      have h0 := le_trans (sub_nonneg.mpr (hmin zt hzt_mem)) hsum_le
      linarith
    have hpos_div : 0 ≤ S + t * K := nonneg_of_mul_nonneg_right hnonneg ht_pos
    linarith
  linarith

/-- Specialization of the generalized KL Pythagorean inequality to `IsPolytopeKLProj`. -/
theorem IsPolytopeKLProj.pythagorean {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {proj : (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : IsPolytopeKLProj m A proj) {qt : Fin d → ℝ} (hqt : ∀ i, 0 < qt i)
    {p : Fin d → ℝ} (hp : p ∈ scaledActionPolytope m A) :
    genKLDivergence p (proj qt) + genKLDivergence (proj qt) qt ≤ genKLDivergence p qt := by
  have hPnonneg : ∀ z ∈ scaledActionPolytope m A, ∀ i, 0 ≤ z i := fun z hz i ↦ by
    rcases mem_scaledActionPolytope_iff.mp hz with ⟨x, hx, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (nonneg_of_mem_actionConvexHull hA hx i)
  obtain ⟨hy_mem, hy_min⟩ := (isPolytopeKLProj_iff.mp hproj) qt hqt
  exact genKLDivergence_pythagorean (convex_scaledActionPolytope A) hPnonneg hqt hy_mem hy_min hp

/-- Exponential quadratic upper bound $\exp(u) \le 1 + u + u^2$ for all $u \le 1$. -/
theorem exp_le_one_add_sq {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  by_cases hle : u ≤ -1
  · have hexp : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  · have habs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, hu⟩
    have hb := Real.exp_bound habs (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hsub := (abs_le.mp hb).2
    rw [sq_abs u] at hsub
    nlinarith [sq_nonneg u]

/-- One-step OMD inequality for generalized KL updates on `scaledActionPolytope m A`. -/
theorem omd_step_le {d m : ℕ} {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    {q qstar x : Fin d → ℝ} (hq_pos : ∀ i, 0 < q i) (hqstar : qstar ∈ scaledActionPolytope m A)
    {η : ℝ} (hx : ∀ i, η * x i ≤ 1) :
    let qtilde : Fin d → ℝ := fun i ↦ q i * Real.exp (η * x i)
    genKLDivergence qstar (proj qtilde) - genKLDivergence qstar q ≤
      -η * dotProduct qstar x + η * dotProduct q x + η ^ 2 * dotProduct q (fun i ↦ (x i) ^ 2) := by
  intro qtilde
  have hqt_pos : ∀ i, 0 < qtilde i := fun i ↦ mul_pos (hq_pos i) (Real.exp_pos _)
  have hpyth := hproj.pythagorean hA hqt_pos hqstar
  have hPnonneg : ∀ z ∈ scaledActionPolytope m A, ∀ i, 0 ≤ z i := fun z hz i ↦ by
    rcases mem_scaledActionPolytope_iff.mp hz with ⟨y, hy, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (nonneg_of_mem_actionConvexHull hA hy i)
  have hkl_nonneg : 0 ≤ genKLDivergence (proj qtilde) qtilde :=
    genKLDivergence_nonneg
      (hPnonneg _ ((isPolytopeKLProj_iff.mp hproj) qtilde hqt_pos).1) hqt_pos
  have hqstar_nn : ∀ i, 0 ≤ qstar i := hPnonneg qstar hqstar
  have hdiff_eq :
      genKLDivergence qstar qtilde - genKLDivergence qstar q =
        -η * dotProduct qstar x + ∑ i : Fin d, q i * (Real.exp (η * x i) - 1) := by
    rw [genKLDivergence_def, genKLDivergence_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin d,
        (qstar i * Real.log (qstar i / qtilde i) - qstar i + qtilde i) -
          (qstar i * Real.log (qstar i / q i) - qstar i + q i) =
        -(η * (qstar i * x i)) + q i * (Real.exp (η * x i) - 1) := fun i ↦ by
      dsimp only [qtilde]
      rcases eq_or_lt_of_le (hqstar_nn i) with h0 | hpos
      · simp [← h0]; ring
      · have hlog : Real.log (qstar i / (q i * Real.exp (η * x i))) =
            Real.log (qstar i / q i) - η * x i := by
          rw [Real.log_div hpos.ne' (mul_pos (hq_pos i) (Real.exp_pos _)).ne',
            Real.log_div hpos.ne' (hq_pos i).ne', Real.log_mul (hq_pos i).ne' (Real.exp_pos _).ne',
            Real.log_exp]
          ring
        rw [hlog]; ring
    calc ∑ i : Fin d, ((qstar i * Real.log (qstar i / qtilde i) - qstar i + qtilde i) -
            (qstar i * Real.log (qstar i / q i) - qstar i + q i))
        = ∑ i : Fin d, (-(η * (qstar i * x i)) + q i * (Real.exp (η * x i) - 1)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = -η * dotProduct qstar x + ∑ i : Fin d, q i * (Real.exp (η * x i) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
          simp [dotProduct]
  have hexp_sum :
      ∑ i : Fin d, q i * (Real.exp (η * x i) - 1) ≤
        η * dotProduct q x + η ^ 2 * dotProduct q (fun i ↦ (x i) ^ 2) := by
    calc ∑ i : Fin d, q i * (Real.exp (η * x i) - 1)
        ≤ ∑ i : Fin d, q i * (η * x i + (η * x i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by linarith [exp_le_one_add_sq (hx i)]) (hq_pos i).le
      _ = η * dotProduct q x + η ^ 2 * dotProduct q (fun i ↦ (x i) ^ 2) := by
          simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Sequence of OMD iterates driven by a stream `X : ℕ → Fin d → ℝ` of meta-day reward
estimates. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBCPSeq {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (X : ℕ → Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => q₀
  | h + 1 =>
      let qPrev := lazyComBCPSeq q₀ η proj X h
      proj (fun i ↦ qPrev i * Real.exp (η * X h i))

/-- Base-case evaluation of `lazyComBCPSeq` at step `0`. -/
@[simp]
theorem lazyComBCPSeq_zero {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (X : ℕ → Fin d → ℝ) :
    lazyComBCPSeq q₀ η proj X 0 = q₀ := by
  rfl

/-- Recursive step evaluation of `lazyComBCPSeq` at step `h + 1`. -/
theorem lazyComBCPSeq_succ {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (X : ℕ → Fin d → ℝ) (h : ℕ) :
    lazyComBCPSeq q₀ η proj X (h + 1) =
      proj (fun i ↦ lazyComBCPSeq q₀ η proj X h i * Real.exp (η * X h i)) := by
  rfl

/-- Every iterate of `lazyComBCPSeq` belongs to `scaledActionPolytope m A` and has strictly
positive coordinates whenever `q₀ ∈ scaledActionPolytope m A` with `∀ i, 0 < q₀ i` and `proj`
satisfies `IsPolytopeKLProj m A proj`. -/
theorem lazyComBCPSeq_mem_and_pos {d m : ℕ} {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    (η : ℝ) {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    (X : ℕ → Fin d → ℝ) (h : ℕ) :
    lazyComBCPSeq q₀ η proj X h ∈ scaledActionPolytope m A ∧
      ∀ i, 0 < lazyComBCPSeq q₀ η proj X h i := by
  have hPnonneg : ∀ z ∈ scaledActionPolytope m A, ∀ i, 0 ≤ z i := fun z hz i ↦ by
    rcases mem_scaledActionPolytope_iff.mp hz with ⟨x, hx, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (nonneg_of_mem_actionConvexHull hA hx i)
  induction h with
  | zero => exact ⟨hq₀_mem, hq₀_pos⟩
  | succ h ih =>
    rw [lazyComBCPSeq_succ]
    let qtilde : Fin d → ℝ := fun i ↦ lazyComBCPSeq q₀ η proj X h i * Real.exp (η * X h i)
    have hqt_pos : ∀ i, 0 < qtilde i := fun i ↦ mul_pos (ih.2 i) (Real.exp_pos _)
    obtain ⟨hy_mem, hy_min⟩ := (isPolytopeKLProj_iff.mp hproj) qtilde hqt_pos
    exact ⟨hy_mem, fun i ↦ pos_of_isMinOn_genKLDivergence (convex_scaledActionPolytope A) hPnonneg
      hqt_pos hy_mem hy_min hq₀_mem (hq₀_pos i)⟩

/-- Deterministic $H$-step OMD external-regret bound on `scaledActionPolytope m A`
(`lem: omd_combcp_`). -/
theorem omd_regret_le {d m H : ℕ} {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {η : ℝ} (hη : 0 < η) {proj : (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : IsPolytopeKLProj m A proj)
    (X : ℕ → Fin d → ℝ) (hX : ∀ h : Fin H, ∀ i : Fin d, η * X h.1 i ≤ 1)
    {qstar : Fin d → ℝ} (hqstar : qstar ∈ scaledActionPolytope m A) :
    ∑ h : Fin H, dotProduct (qstar - lazyComBCPSeq q₀ η proj X h.1) (X h.1) ≤
      η * ∑ h : Fin H, dotProduct (lazyComBCPSeq q₀ η proj X h.1) (fun i ↦ (X h.1 i) ^ 2) +
        genKLDivergence qstar q₀ / η := by
  let q : ℕ → Fin d → ℝ := lazyComBCPSeq q₀ η proj X
  have hstep : ∀ h : Fin H,
      η * dotProduct (qstar - q h.1) (X h.1) ≤
        η ^ 2 * dotProduct (q h.1) (fun i ↦ (X h.1 i) ^ 2) +
          (genKLDivergence qstar (q h.1) - genKLDivergence qstar (q (h.1 + 1))) := by
    intro h
    have hq_pos : ∀ i, 0 < q h.1 i := (lazyComBCPSeq_mem_and_pos hA hq₀_mem hq₀_pos η hproj X h.1).2
    have ho := omd_step_le hA hproj hq_pos hqstar (hX h)
    dsimp only [q] at ho ⊢
    rw [← lazyComBCPSeq_succ q₀ η proj X h.1] at ho
    rw [sub_dotProduct]
    linarith
  have htele :
      ∑ h : Fin H, (genKLDivergence qstar (q h.1) - genKLDivergence qstar (q (h.1 + 1))) =
        genKLDivergence qstar q₀ - genKLDivergence qstar (q H) := by
    rw [Fin.sum_univ_eq_sum_range
        (fun n ↦ genKLDivergence qstar (q n) - genKLDivergence qstar (q (n + 1))),
      Finset.sum_range_sub']
    simp [q]
  have hqstar_nn : ∀ i, 0 ≤ qstar i := fun i ↦ by
    rcases mem_scaledActionPolytope_iff.mp hqstar with ⟨y, hy, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (nonneg_of_mem_actionConvexHull hA hy i)
  have hkl_H : 0 ≤ genKLDivergence qstar (q H) :=
    genKLDivergence_nonneg hqstar_nn (lazyComBCPSeq_mem_and_pos hA hq₀_mem hq₀_pos η hproj X H).2
  have hsum :
      η * ∑ h : Fin H, dotProduct (qstar - q h.1) (X h.1) ≤
        η ^ 2 * ∑ h : Fin H, dotProduct (q h.1) (fun i ↦ (X h.1 i) ^ 2) +
          genKLDivergence qstar q₀ := by
    calc η * ∑ h : Fin H, dotProduct (qstar - q h.1) (X h.1)
        = ∑ h : Fin H, η * dotProduct (qstar - q h.1) (X h.1) := Finset.mul_sum _ _ _
      _ ≤ ∑ h : Fin H, (η ^ 2 * dotProduct (q h.1) (fun i ↦ (X h.1 i) ^ 2) +
            (genKLDivergence qstar (q h.1) - genKLDivergence qstar (q (h.1 + 1)))) :=
          Finset.sum_le_sum fun h _ ↦ hstep h
      _ = η ^ 2 * ∑ h : Fin H, dotProduct (q h.1) (fun i ↦ (X h.1 i) ^ 2) +
            (genKLDivergence qstar q₀ - genKLDivergence qstar (q H)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele]
      _ ≤ η ^ 2 * ∑ h : Fin H, dotProduct (q h.1) (fun i ↦ (X h.1 i) ^ 2) +
            genKLDivergence qstar q₀ := by linarith
  have hdiv := div_le_div_of_nonneg_right hsum hη.le
  rwa [mul_div_cancel_left₀ _ hη.ne', add_div, sq, mul_assoc, mul_div_cancel_left₀ _ hη.ne'] at hdiv

/-- Exact initial KL divergence `genKLDivergence ((m : ℝ)⁻¹ • Mstar) (fun _ ↦ (d : ℝ)⁻¹) =
Real.log d - Real.log m` when `IsUniformCombActionSet m A` and `Mstar ∈ A`. -/
theorem genKLDivergence_scaled_unif_eq {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {Mstar : Fin d → ℝ} (hMstar : Mstar ∈ A) :
    genKLDivergence ((m : ℝ)⁻¹ • Mstar) (fun _ : Fin d ↦ (d : ℝ)⁻¹) =
      Real.log (d : ℝ) - Real.log (m : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (hA.one_le.trans hA.le_dim)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hA.one_le
  rw [genKLDivergence_def]
  have hterm : ∀ i : Fin d,
      (((m : ℝ)⁻¹ • Mstar) i * Real.log (((m : ℝ)⁻¹ • Mstar) i / (d : ℝ)⁻¹) -
        ((m : ℝ)⁻¹ • Mstar) i + (d : ℝ)⁻¹) =
      (m : ℝ)⁻¹ * Mstar i * (Real.log (d : ℝ) - Real.log (m : ℝ)) - (m : ℝ)⁻¹ * Mstar i +
        (d : ℝ)⁻¹ := fun i ↦ by
    rcases isBinaryVector_iff.mp (hA.isBinary hMstar) i with h0 | h1
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one, div_inv_eq_mul]
      rw [Real.log_mul (inv_ne_zero hm_pos.ne') hd_pos.ne', Real.log_inv]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hA.sum_eq hMstar]
  simp [hd_pos.ne', hm_pos.ne']

/-- Upper bound `genKLDivergence ((m : ℝ)⁻¹ • Mstar) (fun _ ↦ (d : ℝ)⁻¹) ≤ Real.log d`. -/
theorem genKLDivergence_scaled_unif_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {Mstar : Fin d → ℝ} (hMstar : Mstar ∈ A) :
    genKLDivergence ((m : ℝ)⁻¹ • Mstar) (fun _ : Fin d ↦ (d : ℝ)⁻¹) ≤ Real.log (d : ℝ) := by
  rw [genKLDivergence_scaled_unif_eq hA hMstar]
  linarith [Real.log_nonneg (by exact_mod_cast hA.one_le : (1 : ℝ) ≤ (m : ℝ))]

/-- General initial KL divergence bound when every coordinate of `q₀` is at least `c > 0`
and `∑ i, q₀ i = 1`. -/
theorem genKLDivergence_le_log_inv_of_ge {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {Mstar q₀ : Fin d → ℝ} (hMstar : Mstar ∈ A)
    {c : ℝ} (hc : 0 < c) (hq₀_ge : ∀ i, c ≤ q₀ i) (hq₀_sum : ∑ i : Fin d, q₀ i = 1) :
    genKLDivergence ((m : ℝ)⁻¹ • Mstar) q₀ ≤ Real.log c⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hA.one_le
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA.one_le
  rw [genKLDivergence_def]
  calc ∑ i : Fin d, (((m : ℝ)⁻¹ • Mstar) i * Real.log (((m : ℝ)⁻¹ • Mstar) i / q₀ i) -
          ((m : ℝ)⁻¹ • Mstar) i + q₀ i)
      ≤ ∑ i : Fin d, (((m : ℝ)⁻¹ * Mstar i) * Real.log ((m : ℝ)⁻¹ / c) -
          (m : ℝ)⁻¹ * Mstar i + q₀ i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases isBinaryVector_iff.mp (hA.isBinary hMstar) i with h0 | h1
        · simp [h0]
        · simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one]
          have hdiv_le : (m : ℝ)⁻¹ / q₀ i ≤ (m : ℝ)⁻¹ / c :=
            div_le_div_of_nonneg_left (inv_nonneg.mpr hm_pos.le) hc (hq₀_ge i)
          have hlog_le : Real.log ((m : ℝ)⁻¹ / q₀ i) ≤ Real.log ((m : ℝ)⁻¹ / c) :=
            Real.log_le_log (div_pos (inv_pos.mpr hm_pos) (hc.trans_le (hq₀_ge i))) hdiv_le
          linarith [mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hm_pos.le)]
    _ = (m : ℝ)⁻¹ * (∑ i : Fin d, Mstar i) * Real.log ((m : ℝ)⁻¹ / c) -
          (m : ℝ)⁻¹ * (∑ i : Fin d, Mstar i) + ∑ i : Fin d, q₀ i := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, mul_assoc]
    _ = Real.log ((m : ℝ)⁻¹ / c) := by
        rw [hA.sum_eq hMstar, inv_mul_cancel₀ hm_pos.ne', one_mul, hq₀_sum]; ring
    _ ≤ Real.log c⁻¹ := by
        refine Real.log_le_log (div_pos (inv_pos.mpr hm_pos) hc) ?_
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hc.le) (inv_le_one_of_one_le₀ hm_ge1)

/-! ### 2. `Lazy-ComBCP` Policy and `Swap-ComBCP` Master Instantiation -/

/-- Recursive primal iterate $q_{k,l,h} \in \mathcal{P}$ of `Lazy-ComBCP` (`alg:lazy_combcp`) at
meta-day `h` given past aggregated reward estimates `estSeq : Fin h → Fin d → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBCPState {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    (h : ℕ) → (Fin h → Fin d → ℝ) → (Fin d → ℝ)
  | 0, _ => q₀
  | h + 1, estSeq =>
      let qPrev := lazyComBCPState q₀ η proj h (fun s ↦ estSeq s.castSucc)
      proj (fun i ↦ qPrev i * Real.exp (η * estSeq (Fin.last h) i))

/-- Base-case evaluation of `lazyComBCPState` at meta-day `0`. -/
@[simp]
theorem lazyComBCPState_zero {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (estSeq : Fin 0 → Fin d → ℝ) :
    lazyComBCPState q₀ η proj 0 estSeq = q₀ := by
  rfl

/-- Recursive step evaluation of `lazyComBCPState` at meta-day `h + 1`. -/
theorem lazyComBCPState_succ {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (h : ℕ) (estSeq : Fin (h + 1) → Fin d → ℝ) :
    lazyComBCPState q₀ η proj (h + 1) estSeq =
      proj (fun i ↦
        lazyComBCPState q₀ η proj h (fun s ↦ estSeq s.castSucc) i *
          Real.exp (η * estSeq (Fin.last h) i)) := by
  rfl

/-- Relating `lazyComBCPState` on a prefix `estSeq : Fin h → Fin d → ℝ` to `lazyComBCPSeq` on a
global sequence `X : ℕ → Fin d → ℝ` whenever they agree on `Fin h`. -/
theorem lazyComBCPState_eq_seq {d : ℕ} (q₀ : Fin d → ℝ) (η : ℝ)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (X : ℕ → Fin d → ℝ) :
    ∀ (h : ℕ) (estSeq : Fin h → Fin d → ℝ),
      (∀ s : Fin h, estSeq s = X s.1) →
        lazyComBCPState q₀ η proj h estSeq = lazyComBCPSeq q₀ η proj X h
  | 0, _, _ => rfl
  | h + 1, estSeq, hagree => by
    rw [lazyComBCPState_succ, lazyComBCPSeq_succ,
      lazyComBCPState_eq_seq q₀ η proj X h (fun s ↦ estSeq s.castSucc)
        (fun s ↦ hagree s.castSucc),
      hagree (Fin.last h)]
    simp only [Fin.val_last]

/-- Every state produced by `lazyComBCPState` lies in `scaledActionPolytope m A` and is
coordinatewise strictly positive whenever `q₀ ∈ scaledActionPolytope m A` with `∀ i, 0 < q₀ i`. -/
theorem lazyComBCPState_mem_and_pos {d m : ℕ} {A : Finset (Fin d → ℝ)} (hA : IsCombActionSet m A)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    (η : ℝ) {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    (h : ℕ) (estSeq : Fin h → Fin d → ℝ) :
    lazyComBCPState q₀ η proj h estSeq ∈ scaledActionPolytope m A ∧
      ∀ i, 0 < lazyComBCPState q₀ η proj h estSeq i := by
  let X : ℕ → Fin d → ℝ := fun s ↦ if hs : s < h then estSeq ⟨s, hs⟩ else 0
  rw [lazyComBCPState_eq_seq q₀ η proj X h estSeq (fun s ↦ by simp [X, s.2])]
  exact lazyComBCPSeq_mem_and_pos hA hq₀_mem hq₀_pos η hproj X h

/-- The `Lazy-ComBCP` interval policy (`alg:lazy_combcp`) mixing the Carathéodory decomposition of
the primal iterate `lazyComBCPState` with exploration distribution `μ` at rate `γ`. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBCPPolicy {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    LazyIntervalPolicy A H :=
  fun h estSeq ↦ mixPMF hγ0 hγ1 (decomp (lazyComBCPState q₀ η proj h.1 estSeq)) μ

/-- Unfolding formula for `lazyComBCPPolicy`. -/
theorem lazyComBCPPolicy_def {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    lazyComBCPPolicy (H := H) q₀ μ hγ0 hγ1 η decomp proj =
      fun h estSeq ↦ mixPMF hγ0 hγ1 (decomp (lazyComBCPState q₀ η proj h.1 estSeq)) μ := by
  rfl

/-- Evaluation of `lazyComBCPPolicy` at meta-day `h : Fin H` and past estimates `estSeq`. -/
@[simp]
theorem lazyComBCPPolicy_apply {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (h : Fin H) (estSeq : Fin h.1 → Fin d → ℝ) :
    lazyComBCPPolicy q₀ μ hγ0 hγ1 η decomp proj h estSeq =
      mixPMF hγ0 hγ1 (decomp (lazyComBCPState q₀ η proj h.1 estSeq)) μ := by
  rfl

/-- Every action probability under `lazyComBCPPolicy` dominates `γ * (μ M).toReal`. -/
theorem lazyComBCPPolicy_ge_mul_exploration {d H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (h : Fin H) (estSeq : Fin h.1 → Fin d → ℝ) (M : A) :
    γ * (μ M).toReal ≤ (lazyComBCPPolicy q₀ μ hγ0 hγ1 η decomp proj h estSeq M).toReal :=
  mul_le_toReal_mixPMF_apply hγ0 hγ1 _ μ M

/-- General `Swap-ComBCP` master learner parameterized by initial state `q₀`, exploration
distribution `μ`, mixing rate `γ`, and per-scale step sizes `η : Fin K → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBCPLearner {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    BanditLearner A T :=
  multiScaleMasterLearner T K H hK hH
    (fun k _ ↦ lazyComBCPPolicy q₀ μ hγ0 hγ1 (η k) decomp proj)

/-- Unfolding formula for `swapComBCPLearner`. -/
theorem swapComBCPLearner_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    swapComBCPLearner T K H hK hH q₀ μ hγ0 hγ1 η decomp proj =
      multiScaleMasterLearner T K H hK hH
        (fun k _ ↦ lazyComBCPPolicy q₀ μ hγ0 hγ1 (η k) decomp proj) := by
  rfl

/-- Canonical `Swap-ComBCP` learner instantiating Algorithm 1 + Algorithm 2 (`alg:lazy_combcp`)
with `μ = spannerUniformPMF hd hb hspan`, uniform initial vector `q₀ = [1/d, ..., 1/d]`, mixing
parameter `γ = H^{-1/3}`, and scale step sizes `η_k = (d^3 √m H^{k - 1/3})^{-1}`. -/
@[nolint defsWithUnderscore]
noncomputable def swapComBCP {d m : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    BanditLearner A T :=
  swapComBCPLearner T K H hK hH
    (fun _ ↦ (d : ℝ)⁻¹)
    (spannerUniformPMF hd hb hspan)
    (Real.rpow_nonneg (Nat.cast_nonneg H) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hH)
      (by norm_num : (-(1 : ℝ) / 3) ≤ 0))
    (fun k ↦ ((d : ℝ) ^ 3 * Real.sqrt m * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹)
    decomp proj

/-- Unfolding formula for `swapComBCP`. -/
theorem swapComBCP_def {d m : ℕ} {A : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H) {C : ℝ} {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner C (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    swapComBCP (m := m) hd T K H hK hH hb hspan decomp proj =
      swapComBCPLearner T K H hK hH
        (fun _ ↦ (d : ℝ)⁻¹)
        (spannerUniformPMF hd hb hspan)
        (Real.rpow_nonneg (Nat.cast_nonneg H) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hH)
          (by norm_num : (-(1 : ℝ) / 3) ≤ 0))
        (fun k ↦ ((d : ℝ) ^ 3 * Real.sqrt m * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹)
        decomp proj := by
  rfl

end Papers.arxiv_2602_02087
