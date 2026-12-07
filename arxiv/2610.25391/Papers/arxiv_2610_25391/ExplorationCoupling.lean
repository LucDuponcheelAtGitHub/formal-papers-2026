module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.RandomGraphDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Binomial–Poisson Domination and Adaptive BFS Exploration Coupling

Establishes Binomial-to-Poisson stochastic domination (`binomial_stochDom_poissonMeasure`,
`binomial_erEdgeProb_stochDom_poissonMeasure`), finite-graph edge-patching factorization on
`G(Fin n, p)`, and adaptive layered BFS forest exploration domination (`lintegral_exploreForest_le`,
`lintegral_exploreForest_restrict_le`) for `arXiv:2610.25391v2`, Section 3.3.4
(`lem:message-estimation`), using standard Lean axioms.

## Source correspondence

`section/coupling-independence.tex` (lines 735–830,
`lem:message-estimation`), `arXiv:2610.25391v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal NNReal Nat ProbabilityTheory BigOperators

/-! ### 1. Binomial–Poisson Stochastic Domination -/

section BinomialPoissonDomination

private lemma lintegral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (w : ι → ℝ≥0∞) (a : ι → α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, w i • Measure.dirac (a i)) = ∑ i ∈ s, w i * f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Evaluating a powerset binomial sum as a `binomial U.card p` Lebesgue integral. -/
theorem sum_powerset_binomial_eq_lintegral {α : Type*} (U : Finset α)
    (p : unitInterval) (g : ℕ → ℝ≥0∞) :
    ∑ A ∈ U.powerset,
      ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U.card - A.card)) * g A.card =
    ∫⁻ k, g k ∂binomial U.card p := by
  classical
  rw [binomial_eq_sum_dirac, lintegral_finset_sum_dirac,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic U.card)
      (fun A hA ↦ Finset.mem_Iic.mpr (Finset.card_le_card (Finset.mem_powerset.mp hA)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show U.powerset.filter (fun A ↦ A.card = k) = U.powersetCard k by
      ext A; simp [Finset.mem_powersetCard],
    Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- Stochastic monotonicity of Poisson laws in the rate parameter `r`. -/
theorem poissonMeasure_stochDom_of_le {r₁ r₂ : ℝ≥0} (h : r₁ ≤ r₂) :
    IsStochasticallyDominated (poissonMeasure r₁) (poissonMeasure r₂) := by
  rw [← add_tsub_cancel_of_le h, ← poissonMeasure_conv_poissonMeasure,
    isStochasticallyDominated_iff_forall_lintegral_le]
  refine ⟨by simp, fun f hf_mono hf_meas ↦ ?_⟩
  rw [Measure.conv, lintegral_map hf_meas measurable_add,
    lintegral_prod (fun a : ℕ × ℕ ↦ f (a.1 + a.2)) (hf_meas.comp measurable_add).aemeasurable]
  calc ∫⁻ x, f x ∂poissonMeasure r₁
      = ∫⁻ x, (∫⁻ _y, f x ∂poissonMeasure (r₂ - r₁)) ∂poissonMeasure r₁ := by simp
    _ ≤ ∫⁻ x, (∫⁻ y, f (x + y) ∂poissonMeasure (r₂ - r₁)) ∂poissonMeasure r₁ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hf_mono (Nat.le_add_right x y)

/-- Single-trial domination `Binomial(1, p) ⪯ Poisson(r)` when `-log(1 - p) ≤ r`. -/
theorem binomial_one_stochDom_poissonMeasure {p : unitInterval} (hp : (p : ℝ) < 1)
    {r : ℝ≥0} (hr : -Real.log (1 - (p : ℝ)) ≤ (r : ℝ)) :
    IsStochasticallyDominated (binomial 1 p) (poissonMeasure r) := by
  rw [isStochasticallyDominated_iff]
  refine ⟨by simp, fun U _ hU ↦ ?_⟩
  by_cases h0 : (0 : ℕ) ∈ U
  · simp [Set.eq_univ_iff_forall.mpr fun k ↦ hU (Nat.zero_le k) h0]
  · by_cases h1 : (1 : ℕ) ∈ U
    · rw [show U = ({0} : Set ℕ)ᶜ by
          ext k; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact ⟨fun hk hk0 ↦ h0 (hk0 ▸ hk), fun hk0 ↦ hU (Nat.one_le_iff_ne_zero.mpr hk0) h1⟩,
        prob_compl_eq_one_sub (measurableSet_singleton 0),
        prob_compl_eq_one_sub (measurableSet_singleton 0),
        show binomial 1 p {0} = ENNReal.ofReal (1 - (p : ℝ)) by rw [binomial_singleton]; simp,
        show poissonMeasure r {0} = ENNReal.ofReal (Real.exp (-(r : ℝ))) by
          rw [poissonMeasure_singleton]; simp]
      exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (by
        rw [← Real.exp_log (sub_pos.mpr hp)]; exact Real.exp_le_exp.mpr (by linarith))) 1
    · rw [← lintegral_indicator_one MeasurableSpace.measurableSet_top,
        binomial_eq_sum_dirac, lintegral_finset_sum_dirac]
      rw [Finset.sum_eq_zero fun k hk ↦ by
        have hkn : k ∉ U := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Finset.mem_Iic.mp hk) with rfl | rfl <;>
            assumption
        simp [Set.indicator_of_notMem hkn]]
      exact bot_le

private lemma lintegral_binomial_succ (N : ℕ) (p : unitInterval) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂binomial (N + 1) p = ∫⁻ k, (∫⁻ b, g (k + b) ∂binomial 1 p) ∂binomial N p := by
  have h1 (k : ℕ) : ∫⁻ b, g (k + b) ∂binomial 1 p =
      ENNReal.ofReal (1 - (p : ℝ)) * g k + ENNReal.ofReal (p : ℝ) * g (k + 1) := by
    rw [binomial_eq_sum_dirac, lintegral_finset_sum_dirac,
      show (Finset.Iic 1 : Finset ℕ) = {0, 1} by decide, Finset.sum_pair (by omega)]; simp
  simp_rw [h1]
  let U₀ : Finset (Fin (N + 1)) := Finset.univ.erase (Fin.last N)
  have hcard1 : (Finset.univ : Finset (Fin (N + 1))).card = N + 1 := Fintype.card_fin (N + 1)
  have hcard0 : U₀.card = N := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard1]; omega
  have hxU : Fin.last N ∉ U₀ := Finset.notMem_erase _ _
  have hp : 0 ≤ (p : ℝ) := p.2.1; have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  conv_lhs => rw [← hcard1, ← sum_powerset_binomial_eq_lintegral]
  conv_rhs => rw [← hcard0, ← sum_powerset_binomial_eq_lintegral U₀ p]
  rw [← Finset.insert_erase (Finset.mem_univ (Fin.last N)), Finset.powerset_insert,
    Finset.sum_union (Finset.disjoint_left.mpr fun A hA hI ↦ by
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hI
      exact hxU (Finset.mem_powerset.mp hA (Finset.mem_insert_self _ _))),
    Finset.sum_image (fun A hA B hB hEq ↦ by
      have h := congrArg (fun S ↦ S.erase (Fin.last N)) hEq
      rwa [Finset.erase_insert (fun m ↦ hxU (Finset.mem_powerset.mp hA m)),
        Finset.erase_insert (fun m ↦ hxU (Finset.mem_powerset.mp hB m))] at h),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hxA : Fin.last N ∉ A := fun m ↦ hxU (Finset.mem_powerset.mp hA m)
  have hAle : A.card ≤ U₀.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
  rw [Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem hxA, mul_add,
    show U₀.card + 1 - A.card = (U₀.card - A.card) + 1 by omega,
    show U₀.card + 1 - (A.card + 1) = U₀.card - A.card by omega,
    pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ),
    show ENNReal.ofReal ((p : ℝ) ^ A.card * ((1 - (p : ℝ)) ^ (U₀.card - A.card) * (1 - (p : ℝ)))) =
        ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U₀.card - A.card)) *
          ENNReal.ofReal (1 - (p : ℝ)) by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
    show ENNReal.ofReal ((p : ℝ) ^ A.card * (p : ℝ) * (1 - (p : ℝ)) ^ (U₀.card - A.card)) =
        ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U₀.card - A.card)) *
          ENNReal.ofReal (p : ℝ) by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
    mul_assoc, mul_assoc]

/-- Binomial–Poisson domination: `Binomial(N, p) ⪯ Poisson(r)` when `p < 1` and
`-N * log (1 - p) ≤ r`. -/
theorem binomial_stochDom_poissonMeasure (N : ℕ) {p : unitInterval} (hp : (p : ℝ) < 1)
    {r : ℝ≥0} (hr : -(N : ℝ) * Real.log (1 - (p : ℝ)) ≤ (r : ℝ)) :
    IsStochasticallyDominated (binomial N p) (poissonMeasure r) := by
  let r₀ : ℝ≥0 := Real.toNNReal (-Real.log (1 - (p : ℝ)))
  have hr₀_coe : (r₀ : ℝ) = -Real.log (1 - (p : ℝ)) := Real.coe_toNNReal _ (by
    have := Real.log_nonpos (sub_pos.mpr hp).le (by linarith [p.2.1]); linarith)
  have h1 := binomial_one_stochDom_poissonMeasure hp hr₀_coe.ge
  have hstep : ∀ k : ℕ, IsStochasticallyDominated (binomial k p) (poissonMeasure (k * r₀)) := by
    intro k; induction k with
    | zero =>
      simp only [binomial_zero, Nat.cast_zero, zero_mul, TauCeti.Probability.poissonMeasure_zero]
      exact IsStochasticallyDominated.refl _
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← poissonMeasure_conv_poissonMeasure,
        isStochasticallyDominated_iff_forall_lintegral_le]
      refine ⟨by simp, fun f hf_mono hf_meas ↦ ?_⟩
      rw [lintegral_binomial_succ, Measure.conv, lintegral_map hf_meas measurable_add,
        lintegral_prod (fun a : ℕ × ℕ ↦ f (a.1 + a.2)) (hf_meas.comp measurable_add).aemeasurable]
      exact (lintegral_mono fun x ↦ h1.lintegral_le_of_monotone
        (fun _ _ h ↦ hf_mono (Nat.add_le_add_left h x))
        (hf_meas.comp (measurable_const_add x))).trans
        (ih.lintegral_le_of_monotone
          (fun _ _ h ↦ lintegral_mono fun y ↦ hf_mono (Nat.add_le_add_right h y))
          (measurable_of_countable _))
  exact (hstep N).trans (poissonMeasure_stochDom_of_le (by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, hr₀_coe]; linarith))

/-- Deterministic rate bound `-N * log (1 - d / n) ≤ d + 1` for `0 ≤ d`, `d * (d + 1) ≤ n`,
`d < n`, and `N ≤ n`. -/
theorem neg_mul_log_sub_erEdgeProb_le {d : ℝ} {n N : ℕ} (hd : 0 ≤ d) (hdn : d < (n : ℝ))
    (hd2 : d * (d + 1) ≤ (n : ℝ)) (hN : N ≤ n) :
    -(N : ℝ) * Real.log (1 - (erEdgeProb d n : ℝ)) ≤ d + 1 := by
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt hd hdn
  rw [erEdgeProb_coe_eq_div hd hdn.le]
  have h1sub : 0 < 1 - d / n := by rw [sub_pos, div_lt_one hn_pos]; exact hdn
  have hlog : -Real.log (1 - d / n) ≤ (d / n) / (1 - d / n) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1sub); rw [Real.log_inv] at h
    have : (1 - d / n)⁻¹ - 1 = (d / n) / (1 - d / n) := by field_simp [h1sub.ne']; ring
    linarith
  have hlog_nn : 0 ≤ -Real.log (1 - d / n) := by
    have := Real.log_nonpos h1sub.le (by have := div_nonneg hd hn_pos.le; linarith); linarith
  have hnd_pos : 0 < (n : ℝ) - d := sub_pos.mpr hdn
  calc -(N : ℝ) * Real.log (1 - d / n) = (N : ℝ) * (-Real.log (1 - d / n)) := by ring
    _ ≤ (n : ℝ) * (-Real.log (1 - d / n)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hlog_nn
    _ ≤ (n : ℝ) * ((d / n) / (1 - d / n)) := mul_le_mul_of_nonneg_left hlog hn_pos.le
    _ = d + d ^ 2 / ((n : ℝ) - d) := by field_simp [hn_pos.ne', hnd_pos.ne']; ring
    _ ≤ d + 1 := by have := (div_le_one hnd_pos).mpr (by nlinarith : d ^ 2 ≤ (n : ℝ) - d); linarith

/-- Stochastic domination `Binomial(N, erEdgeProb d n) ⪯ Poisson(d + 1)` for all `N ≤ n` when
`d * (d + 1) ≤ n` and `d < n`. -/
theorem binomial_erEdgeProb_stochDom_poissonMeasure {d : ℝ} {n N : ℕ} (hd : 0 ≤ d)
    (hdn : d < (n : ℝ)) (hd2 : d * (d + 1) ≤ (n : ℝ)) (hN : N ≤ n) :
    IsStochasticallyDominated (binomial N (erEdgeProb d n))
      (poissonMeasure (Real.toNNReal (d + 1))) := by
  refine binomial_stochDom_poissonMeasure N (by
    rw [erEdgeProb_coe_eq_div hd hdn.le, div_lt_one (lt_of_le_of_lt hd hdn)]; exact hdn) ?_
  rw [Real.coe_toNNReal _ (by linarith)]; exact neg_mul_log_sub_erEdgeProb_le hd hdn hd2 hN

end BinomialPoissonDomination

/-! ### 2. Finite Graph Edge Patching and Factorization on `G(Fin n, p)` -/

section EdgePatching

private def nonDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) := Finset.univ.filter fun e ↦ ¬ e.IsDiag

private lemma mem_nonDiagPairs {n : ℕ} {e : Sym2 (Fin n)} : e ∈ nonDiagPairs n ↔ ¬ e.IsDiag := by
  simp [nonDiagPairs]

private lemma card_nonDiagPairs (n : ℕ) : (nonDiagPairs n).card = n.choose 2 := by
  rw [← Fintype.card_of_subtype (nonDiagPairs n) (p := fun e ↦ ¬ e.IsDiag)
    (fun _ ↦ mem_nonDiagPairs), Sym2.card_subtype_not_diag, Fintype.card_fin]

private def patchGraph {n : ℕ} (Q : Finset (Sym2 (Fin n))) (G₀ G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ if s(u, v) ∈ Q then G₀.Adj u v else G.Adj u v
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [Sym2.eq_swap]; split_ifs at h ⊢ <;> exact h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma patchGraph_adj {n : ℕ} (Q : Finset (Sym2 (Fin n))) (G₀ G : SimpleGraph (Fin n))
    {u v : Fin n} :
    (patchGraph Q G₀ G).Adj u v ↔ u ≠ v ∧ if s(u, v) ∈ Q then G₀.Adj u v else G.Adj u v := Iff.rfl

private lemma patchGraph_empty {n : ℕ} (G₀ G : SimpleGraph (Fin n)) : patchGraph ∅ G₀ G = G := by
  ext u v; simp only [patchGraph_adj, Finset.notMem_empty, ↓reduceIte]
  exact ⟨(·.2), fun h ↦ ⟨h.ne, h⟩⟩

private lemma patchGraph_edgeFinset_self {n : ℕ} (H G : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    patchGraph H.edgeFinset H G = G ⊔ H := by
  ext u v; simp only [patchGraph_adj, sup_adj, mem_edgeFinset, mem_edgeSet]
  by_cases hH : H.Adj u v
  · simp [hH, hH.ne]
  · simp only [hH, ↓reduceIte, or_false]; exact ⟨(·.2), fun h ↦ ⟨h.ne, h⟩⟩

private def starEdges {n : ℕ} (x : Fin n) (U : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  U.image fun y ↦ s(x, y)

private def starGraph {n : ℕ} (x : Fin n) (A : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u = x ∧ v ∈ A) ∨ (v = x ∧ u ∈ A))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma mem_starEdges {n : ℕ} {x : Fin n} {U : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ starEdges x U ↔ ∃ y ∈ U, s(x, y) = e := Finset.mem_image

private lemma card_starEdges {n : ℕ} {x : Fin n} {U : Finset (Fin n)} (hx : x ∉ U) :
    (starEdges x U).card = U.card :=
  Finset.card_image_of_injOn fun _ _ _ hy₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, _⟩; exacts [h, absurd hy₂ hx]

private lemma starGraph_adj_self {n : ℕ} {x y : Fin n} {A : Finset (Fin n)} (hxy : x ≠ y) :
    (starGraph x A).Adj x y ↔ y ∈ A := by simp [starGraph, hxy, hxy.symm]

private noncomputable def edgeWeight (p : unitInterval) (m k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k))

private lemma edgeWeight_mul {p : unitInterval} {m₁ m₂ k₁ k₂ : ℕ} (h₁ : k₁ ≤ m₁) (h₂ : k₂ ≤ m₂) :
    edgeWeight p m₁ k₁ * edgeWeight p m₂ k₂ = edgeWeight p (m₁ + m₂) (k₁ + k₂) := by
  have hp : 0 ≤ (p : ℝ) := p.2.1; have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [edgeWeight, edgeWeight, edgeWeight, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [show m₁ + m₂ - (k₁ + k₂) = (m₁ - k₁) + (m₂ - k₂) by omega, pow_add, pow_add]; ring

private lemma sum_powerset_edgeWeight (p : unitInterval) {α : Type*} (E : Finset α) :
    ∑ A ∈ E.powerset, edgeWeight p E.card A.card = 1 := by
  simpa [edgeWeight] using sum_powerset_binomial_eq_lintegral E p (fun _ ↦ 1)

private lemma binomialRandom_singleton_eq {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G(Fin n, p) {G} = edgeWeight p (nonDiagPairs n).card G.edgeFinset.card := by
  have hreal := SimpleGraph.binomialRandom_real_singleton (V := Fin n) p G
  rw [Measure.real] at hreal
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [G.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal, hcard, card_nonDiagPairs,
    Fintype.card_fin, edgeWeight]

private lemma lintegral_binomialRandom_split {n : ℕ} (p : unitInterval)
    {Q : Finset (Sym2 (Fin n))} (hQN : Q ⊆ nonDiagPairs n) (f : SimpleGraph (Fin n) → ℝ≥0∞) :
    ∫⁻ G, f G ∂G(Fin n, p) =
      ∑ A ∈ Q.powerset, ∑ B ∈ (nonDiagPairs n \ Q).powerset,
        edgeWeight p Q.card A.card * edgeWeight p (nonDiagPairs n \ Q).card B.card *
          f (SimpleGraph.fromEdgeSet ((A ∪ B : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))) := by
  classical
  let N := nonDiagPairs n; let R := N \ Q
  have hNR : Q.card + R.card = N.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hQN
  have hdisj : Disjoint Q R := disjoint_sdiff_self_right
  have hunion : Q ∪ R = N := Finset.union_sdiff_of_subset hQN
  have hEq (G : SimpleGraph (Fin n)) : G.edgeFinset = (G.edgeFinset ∩ Q) ∪ (G.edgeFinset ∩ R) := by
    rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr fun e he ↦
      mem_nonDiagPairs.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))]
  rw [lintegral_fintype, Finset.sum_sigma']
  refine Finset.sum_bij (fun (G : SimpleGraph (Fin n)) _ ↦ ⟨G.edgeFinset ∩ Q, G.edgeFinset ∩ R⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun G₁ _ G₂ _ heq ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have hG : G₁.edgeFinset = G₂.edgeFinset := by rw [hEq G₁, heq.1, heq.2, ← hEq G₂]
      ext u v; simpa [mem_edgeFinset] using Finset.ext_iff.mp hG s(u, v))
    (fun ⟨A, B⟩ hAB ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hAB
      let G := SimpleGraph.fromEdgeSet ((A ∪ B : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
      refine ⟨G, Finset.mem_univ _, Sigma.ext ?_ (heq_of_eq ?_)⟩ <;>
        (ext e; simp only [Finset.mem_inter, mem_edgeFinset, G, edgeSet_fromEdgeSet, Set.mem_sdiff,
          Finset.mem_coe, Sym2.mem_diagSet, Finset.mem_union])
      · exact ⟨fun ⟨⟨h, _⟩, heQ⟩ ↦ h.elim id fun h2 ↦
            False.elim (Finset.disjoint_left.mp hdisj heQ (hAB.2 h2)),
          fun hA ↦ ⟨⟨Or.inl hA, mem_nonDiagPairs.mp (hQN (hAB.1 hA))⟩, hAB.1 hA⟩⟩
      · exact ⟨fun ⟨⟨h, _⟩, heR⟩ ↦ h.elim
            (fun h1 ↦ False.elim (Finset.disjoint_left.mp hdisj (hAB.1 h1) heR)) id,
          fun hB ↦ ⟨⟨Or.inr hB, mem_nonDiagPairs.mp (Finset.sdiff_subset (hAB.2 hB))⟩, hAB.2 hB⟩⟩)
    (fun G _ ↦ by
      have hcard : G.edgeFinset.card = (G.edgeFinset ∩ Q).card + (G.edgeFinset ∩ R).card := by
        conv_lhs => rw [hEq G]
        exact Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
      rw [mul_comm, binomialRandom_singleton_eq, hcard, ← hNR,
        edgeWeight_mul (Finset.card_le_card Finset.inter_subset_right)
          (Finset.card_le_card Finset.inter_subset_right)]
      congr 2; ext u v; rw [← hEq G]; simp)

/-- Finite-sum conditioning identity on `{G | H ≤ G}` under `G(Fin n, p)`. -/
theorem lintegral_binomialRandom_restrict_le {n : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (f : SimpleGraph (Fin n) → ℝ≥0∞) :
    ∫⁻ G in {G : SimpleGraph (Fin n) | H ≤ G}, f G ∂G(Fin n, p) =
      ENNReal.ofReal ((p : ℝ) ^ H.edgeFinset.card) * ∫⁻ G, f (G ⊔ H) ∂G(Fin n, p) := by
  classical
  let Q := H.edgeFinset; let R := nonDiagPairs n \ Q
  have hQN : Q ⊆ nonDiagPairs n := fun e he ↦
    mem_nonDiagPairs.mpr (H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
  have hdisj : Disjoint Q R := disjoint_sdiff_self_right
  rw [← lintegral_indicator MeasurableSet.of_discrete,
    lintegral_binomialRandom_split p hQN, lintegral_binomialRandom_split p hQN]
  have hlhs :
      ∑ A ∈ Q.powerset, ∑ B ∈ R.powerset, edgeWeight p Q.card A.card * edgeWeight p R.card B.card *
          Set.indicator {G | H ≤ G} f (SimpleGraph.fromEdgeSet ((A ∪ B : Finset _) : Set _)) =
      ENNReal.ofReal ((p : ℝ) ^ Q.card) * ∑ B ∈ R.powerset, edgeWeight p R.card B.card *
          f (SimpleGraph.fromEdgeSet ((Q ∪ B : Finset _) : Set _)) := by
    rw [Finset.sum_eq_single Q]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Set.indicator_of_mem (fun u v huv ↦ by simp [Q, huv, huv.ne]), edgeWeight, Nat.sub_self,
        pow_zero, mul_one, mul_assoc]
    · intro A hA hne; refine Finset.sum_eq_zero fun B hB ↦ ?_
      have hnot : ¬ H ≤ SimpleGraph.fromEdgeSet ((A ∪ B : Finset _) : Set _) := fun hle ↦ hne <|
        Finset.Subset.antisymm (Finset.mem_powerset.mp hA) fun e he ↦ by
          have hm := SimpleGraph.edgeSet_mono hle (mem_edgeFinset.mp he)
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
          exact (Finset.mem_union.mp hm.1).resolve_right fun h2 ↦
            Finset.disjoint_left.mp hdisj he (Finset.mem_powerset.mp hB h2)
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
  have hrhs :
      ∑ A ∈ Q.powerset, ∑ B ∈ R.powerset, edgeWeight p Q.card A.card * edgeWeight p R.card B.card *
          f (SimpleGraph.fromEdgeSet ((A ∪ B : Finset _) : Set _) ⊔ H) =
      ∑ B ∈ R.powerset, edgeWeight p R.card B.card *
        f (SimpleGraph.fromEdgeSet ((Q ∪ B : Finset _) : Set _)) := by
    have hrew : ∀ A ∈ Q.powerset,
        ∑ B ∈ R.powerset, edgeWeight p Q.card A.card * edgeWeight p R.card B.card *
          f (SimpleGraph.fromEdgeSet ((A ∪ B : Finset _) : Set _) ⊔ H) =
        edgeWeight p Q.card A.card * ∑ B ∈ R.powerset, edgeWeight p R.card B.card *
          f (SimpleGraph.fromEdgeSet ((Q ∪ B : Finset _) : Set _)) := fun A hA ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [mul_assoc]
      refine congrArg (fun z ↦ edgeWeight p Q.card A.card * (edgeWeight p R.card B.card * z))
        (congrArg f ?_)
      ext u v; simp only [sup_adj, fromEdgeSet_adj, Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact ⟨by rintro (⟨h1 | h2, hne⟩ | hH)
                · exact ⟨Or.inl (Finset.mem_powerset.mp hA h1), hne⟩
                · exact ⟨Or.inr h2, hne⟩
                · exact ⟨Or.inl (mem_edgeFinset.mpr hH), hH.ne⟩,
             by rintro ⟨h1 | h2, hne⟩
                · exact Or.inr (mem_edgeFinset.mp h1)
                · exact Or.inl ⟨Or.inr h2, hne⟩⟩
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, sum_powerset_edgeWeight, one_mul]
  rw [hlhs, hrhs]

private theorem lintegral_binomialRandom_patchGraph_step {n : ℕ} (p : unitInterval)
    (Q : Finset (Sym2 (Fin n))) (G₀ : SimpleGraph (Fin n)) (x : Fin n) (U : Finset (Fin n))
    (hx : x ∉ U) (hdisj : Disjoint Q (starEdges x U)) (f : SimpleGraph (Fin n) → ℝ≥0∞) :
    ∫⁻ G, f (patchGraph Q G₀ G) ∂G(Fin n, p) =
      ∑ A ∈ U.powerset,
        ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U.card - A.card)) *
          ∫⁻ G, f (patchGraph (Q ∪ starEdges x U)
            (patchGraph (starEdges x U) (starGraph x A) G₀) G) ∂G(Fin n, p) := by
  classical
  let E_s := starEdges x U; let R := nonDiagPairs n \ E_s
  have hEN : E_s ⊆ nonDiagPairs n := fun e he ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_starEdges.mp he
    exact mem_nonDiagPairs.mpr (by simp [show x ≠ y from fun h ↦ hx (h ▸ hy)])
  have hER : Disjoint E_s R := disjoint_sdiff_self_right
  have hstar_mem {A : Finset (Fin n)} (hA : A ⊆ U) {y : Fin n} :
      s(x, y) ∈ starEdges x A ↔ y ∈ A := by
    rw [mem_starEdges]; refine ⟨fun ⟨z, hzA, hsz⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    rcases Sym2.eq_iff.mp hsz with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h ▸ hzA
    · exact absurd (h2 ▸ hA hzA) hx
  have hA_eq (A : Finset (Fin n)) (hA : A ∈ U.powerset) :
      ∫⁻ G, f (patchGraph (Q ∪ E_s) (patchGraph E_s (starGraph x A) G₀) G) ∂G(Fin n, p) =
        ∑ B ∈ R.powerset, edgeWeight p R.card B.card *
          f (patchGraph Q G₀
            (SimpleGraph.fromEdgeSet ((starEdges x A ∪ B : Finset _) : Set _))) := by
    rw [lintegral_binomialRandom_split p hEN]
    have hinner : ∀ S ∈ E_s.powerset,
        ∑ B ∈ R.powerset, edgeWeight p E_s.card S.card * edgeWeight p R.card B.card *
          f (patchGraph (Q ∪ E_s) (patchGraph E_s (starGraph x A) G₀)
            (SimpleGraph.fromEdgeSet ((S ∪ B : Finset _) : Set _))) =
        edgeWeight p E_s.card S.card * ∑ B ∈ R.powerset, edgeWeight p R.card B.card *
          f (patchGraph Q G₀
            (SimpleGraph.fromEdgeSet ((starEdges x A ∪ B : Finset _) : Set _))) := by
      intro S hS; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [mul_assoc]
      refine congrArg (fun z ↦ edgeWeight p E_s.card S.card * (edgeWeight p R.card B.card * z))
        (congrArg f ?_)
      ext u v; simp only [patchGraph_adj, Finset.mem_union]
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ne_eq, not_false_eq_true, true_and]
        by_cases hQ : s(u, v) ∈ Q
        · have hnotE : s(u, v) ∉ E_s := Finset.disjoint_left.mp hdisj hQ; simp [hQ, hnotE]
        · by_cases hEs : s(u, v) ∈ E_s
          · have hnotB : s(u, v) ∉ B := fun h ↦
              Finset.disjoint_left.mp hER hEs (Finset.mem_powerset.mp hB h)
            simp only [hQ, hEs, or_true, ↓reduceIte, fromEdgeSet_adj, Finset.coe_union,
              Set.mem_union, Finset.mem_coe, huv, ne_eq, not_false_eq_true, and_true, hnotB,
              or_false]
            obtain ⟨y, _, hsy⟩ := mem_starEdges.mp hEs
            rcases Sym2.eq_iff.mp hsy.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [starGraph_adj_self huv, hstar_mem (Finset.mem_powerset.mp hA)]
            · rw [adj_comm, starGraph_adj_self (Ne.symm huv), Sym2.eq_swap,
                hstar_mem (Finset.mem_powerset.mp hA)]
          · have hnotS : s(u, v) ∉ S := fun h ↦ hEs (Finset.mem_powerset.mp hS h)
            have hnotSA : s(u, v) ∉ starEdges x A := fun h ↦
              hEs (Finset.image_subset_image (Finset.mem_powerset.mp hA) h)
            simp [hQ, hEs, fromEdgeSet_adj, huv, hnotS, hnotSA]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_powerset_edgeWeight, one_mul]
  rw [lintegral_binomialRandom_split p hEN]
  refine Eq.symm (Finset.sum_bij (fun A _ ↦ starEdges x A)
    (fun A hA ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hA)))
    (fun A₁ hA₁ A₂ hA₂ heq ↦ by
      ext y; have := Finset.ext_iff.mp heq s(x, y)
      rwa [hstar_mem (Finset.mem_powerset.mp hA₁), hstar_mem (Finset.mem_powerset.mp hA₂)] at this)
    (fun S hS ↦ ⟨U.filter fun y ↦ s(x, y) ∈ S,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), by
        ext e; simp only [mem_starEdges, Finset.mem_filter]
        refine ⟨fun ⟨y, ⟨_, hyS⟩, h⟩ ↦ h ▸ hyS, fun he ↦ ?_⟩
        obtain ⟨y, hyU, rfl⟩ := mem_starEdges.mp (Finset.mem_powerset.mp hS he)
        exact ⟨y, ⟨hyU, he⟩, rfl⟩⟩)
    (fun A hA ↦ by
      have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
      rw [hA_eq A hA, Finset.mul_sum, card_starEdges hx, card_starEdges hxA]
      exact Finset.sum_congr rfl fun B _ ↦ by dsimp only [R]; simp only [edgeWeight, mul_assoc]))

end EdgePatching

/-! ### 3. Coordinate-Update Invariance of Product Galton–Watson Measures -/

section ForestMeasure

/-- Product law of `k` independent Galton–Watson trees with offspring law `μ`. -/
noncomputable def forestMeasure (k : ℕ) (μ : Measure ℕ) : Measure (Fin k → List ℕ → ℕ) :=
  Measure.pi fun _ : Fin k ↦ gwTreeMeasure μ

lemma forestMeasure_def (k : ℕ) (μ : Measure ℕ) :
    forestMeasure k μ = Measure.pi fun _ : Fin k ↦ gwTreeMeasure μ := by rfl

instance instIsProbabilityMeasureForestMeasure (k : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (forestMeasure k μ) := by rw [forestMeasure_def]; infer_instance

private def updateSlot {k : ℕ} (ω : Fin k → List ℕ → ℕ) (idx : Fin k) (u : List ℕ) (c : ℕ) :
    Fin k → List ℕ → ℕ :=
  Function.update ω idx (Function.update (ω idx) u c)

private lemma updateSlot_apply {k : ℕ} (ω : Fin k → List ℕ → ℕ) (idx : Fin k) (u : List ℕ) (c : ℕ)
    (j : Fin k) (w : List ℕ) :
    updateSlot ω idx u c j w = if j = idx ∧ w = u then c else ω j w := by
  by_cases hj : j = idx
  · subst hj; by_cases hw : w = u <;> simp [updateSlot, hw]
  · simp [updateSlot, hj]

private lemma measurable_update_single (u : List ℕ) :
    Measurable (fun p : ℕ × (List ℕ → ℕ) ↦ Function.update p.2 u p.1) :=
  measurable_pi_iff.mpr fun w ↦ by
    by_cases hw : w = u
    · subst hw; simpa using measurable_fst
    · convert (measurable_pi_apply w).comp measurable_snd using 1; ext p; simp [hw]

private lemma measurable_updateSlot {k : ℕ} (idx : Fin k) (u : List ℕ) :
    Measurable (fun p : ℕ × (Fin k → List ℕ → ℕ) ↦ updateSlot p.2 idx u p.1) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun w ↦ by
    simp_rw [updateSlot_apply]
    by_cases h : j = idx ∧ w = u
    · simp only [h]; exact measurable_fst
    · simp only [h, ↓reduceIte]
      exact (measurable_pi_apply w).comp ((measurable_pi_apply j).comp measurable_snd)

/-- Replacing one Ulam–Harris coordinate with an independent draw preserves `gwTreeMeasure μ`. -/
theorem gwTreeMeasure_map_update (μ : Measure ℕ) [IsProbabilityMeasure μ] (u : List ℕ) :
    (μ.prod (gwTreeMeasure μ)).map (fun p : ℕ × (List ℕ → ℕ) ↦ Function.update p.2 u p.1) =
      gwTreeMeasure μ := by
  rw [gwTreeMeasure_def]
  refine Measure.eq_infinitePi (fun _ : List ℕ ↦ μ) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_update_single u)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  by_cases hu : u ∈ s
  · have hpre : (fun p : ℕ × (List ℕ → ℕ) ↦ Function.update p.2 u p.1) ⁻¹' Set.pi s t =
        t u ×ˢ Set.pi (s.erase u) t := by
      ext ⟨c, ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      refine ⟨fun h ↦ ⟨by simpa using h u hu, fun w ⟨hne, hws⟩ ↦ by simpa [hne] using h w hws⟩,
        fun ⟨hc, hrest⟩ w hw ↦ ?_⟩
      by_cases hwu : w = u
      · subst hwu; simpa using hc
      · simpa [hwu] using hrest w ⟨hwu, hw⟩
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ : List ℕ ↦ μ) (fun i _ ↦ ht i),
      Finset.mul_prod_erase s (fun i ↦ μ (t i)) hu]
  · have hpre : (fun p : ℕ × (List ℕ → ℕ) ↦ Function.update p.2 u p.1) ⁻¹' Set.pi s t =
        Set.univ ×ˢ Set.pi s t := by
      ext ⟨c, ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      exact forall₂_congr fun w hw ↦ by simp [show w ≠ u from fun h ↦ hu (h ▸ hw)]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi (fun _ : List ℕ ↦ μ) (fun i _ ↦ ht i)]

private theorem forestMeasure_map_updateSlot (k : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (idx : Fin k) (u : List ℕ) :
    (μ.prod (forestMeasure k μ)).map (fun p : ℕ × (Fin k → List ℕ → ℕ) ↦
        updateSlot p.2 idx u p.1) = forestMeasure k μ := by
  have hmeas := measurable_updateSlot idx u
  rw [forestMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let A : Set (ℕ × (List ℕ → ℕ)) :=
    (fun q : ℕ × (List ℕ → ℕ) ↦ Function.update q.2 u q.1) ⁻¹' s idx
  have hA_meas : MeasurableSet A := measurable_update_single u (hs idx)
  let S : Set (ℕ × (Fin k → List ℕ → ℕ)) :=
    {p | (p.1, p.2 idx) ∈ A ∧ ∀ j : Fin k, j ≠ idx → p.2 j ∈ s j}
  have hpre :
      (fun p : ℕ × (Fin k → List ℕ → ℕ) ↦ updateSlot p.2 idx u p.1) ⁻¹' Set.univ.pi s = S := by
    ext ⟨c, ω⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, A, S]
    refine ⟨fun h ↦ ⟨by simpa [updateSlot] using h idx,
        fun j hj ↦ by simpa [updateSlot, hj] using h j⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
    by_cases hj : j = idx
    · subst hj; simpa [updateSlot] using h1
    · simpa [updateSlot, hj] using h2 j hj
  rw [hpre, Measure.prod_apply (hpre ▸ hmeas (MeasurableSet.univ_pi hs))]
  have hslice (c : ℕ) :
      (Measure.pi fun _ : Fin k ↦ gwTreeMeasure μ) (Prod.mk c ⁻¹' S) =
        gwTreeMeasure μ (Prod.mk c ⁻¹' A) * ∏ j ∈ Finset.univ.erase idx, gwTreeMeasure μ (s j) := by
    let t : Fin k → Set (List ℕ → ℕ) := fun j ↦ if j = idx then Prod.mk c ⁻¹' A else s j
    have hset : Prod.mk c ⁻¹' S = Set.univ.pi t := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, S, t]
      refine ⟨fun ⟨h1, h2⟩ j ↦ by split_ifs with hj; exacts [hj ▸ h1, h2 j hj],
        fun h ↦ ⟨by simpa using h idx, fun j hj ↦ by simpa [hj] using h j⟩⟩
    rw [hset, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ gwTreeMeasure μ (t j)) (Finset.mem_univ idx)]
    simp only [t, ↓reduceIte]
    exact congrArg (gwTreeMeasure μ (Prod.mk c ⁻¹' A) * ·)
      (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])
  simp_rw [hslice]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hA_meas), ← Measure.prod_apply hA_meas]
  have hmap := congrArg (fun ν : Measure (List ℕ → ℕ) ↦ ν (s idx)) (gwTreeMeasure_map_update μ u)
  rw [Measure.map_apply (measurable_update_single u) (hs idx)] at hmap
  rw [hmap, Finset.mul_prod_erase Finset.univ (fun j ↦ gwTreeMeasure μ (s j)) (Finset.mem_univ idx)]

private noncomputable def gwExpect {k : ℕ} (μ : Measure ℕ) (usedSlots : Finset (Fin k × List ℕ))
    (base : Fin k → List ℕ → ℕ) (Φ : (Fin k → List ℕ → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, Φ (fun j w ↦ if (j, w) ∈ usedSlots then base j w else ω j w) ∂forestMeasure k μ

private lemma gwExpect_empty {k : ℕ} (μ : Measure ℕ) (base : Fin k → List ℕ → ℕ)
    (Φ : (Fin k → List ℕ → ℕ) → ℝ≥0∞) :
    gwExpect μ ∅ base Φ = ∫⁻ ω, Φ ω ∂forestMeasure k μ := by simp [gwExpect]

private theorem lintegral_gwExpect_updateSlot {k : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (usedSlots : Finset (Fin k × List ℕ)) (base : Fin k → List ℕ → ℕ)
    {idx : Fin k} {u : List ℕ} (hnot : (idx, u) ∉ usedSlots)
    {Φ : (Fin k → List ℕ → ℕ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ c, gwExpect μ (insert (idx, u) usedSlots) (updateSlot base idx u c) Φ ∂μ =
      gwExpect μ usedSlots base Φ := by
  let F : (Fin k → List ℕ → ℕ) → ℝ≥0∞ :=
    fun ω ↦ Φ (fun j w ↦ if (j, w) ∈ usedSlots then base j w else ω j w)
  have hF_meas : Measurable F := hΦ.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun w ↦ by
      by_cases h : (j, w) ∈ usedSlots
      · simp only [h, ↓reduceIte]; exact measurable_const
      · simp only [h, ↓reduceIte]; exact (measurable_pi_apply w).comp (measurable_pi_apply j))
  have hpoint (c : ℕ) (ω : Fin k → List ℕ → ℕ) :
      (fun j w ↦ if (j, w) ∈ insert (idx, u) usedSlots then updateSlot base idx u c j w
        else ω j w) =
        (fun j w ↦ if (j, w) ∈ usedSlots then base j w else updateSlot ω idx u c j w) := by
    funext j w; simp only [Finset.mem_insert, Prod.mk.injEq, updateSlot_apply]
    by_cases h1 : j = idx ∧ w = u
    · rcases h1 with ⟨rfl, rfl⟩; simp [hnot]
    · simp [h1]
  simp_rw [gwExpect, hpoint]
  rw [← lintegral_prod (fun p : ℕ × (Fin k → List ℕ → ℕ) ↦ F (updateSlot p.2 idx u p.1))
    (hF_meas.comp (measurable_updateSlot idx u)).aemeasurable,
    ← lintegral_map hF_meas (measurable_updateSlot idx u), forestMeasure_map_updateSlot]

end ForestMeasure

/-! ### 4. Layered BFS Exploration and Stochastic Domination Theorem -/

section LayeredExploration

/-- State of the layered BFS exploration on `SimpleGraph (Fin n)` generating `k` trees. -/
structure ExploreState (n k : ℕ) where
  /-- Vertices discovered so far. -/ visited : Finset (Fin n)
  /-- Vertices whose neighborhoods have been queried. -/ expanded : Finset (Fin n)
  /-- Frontier queue `(v, d, idx, u)`. -/ queue : List (Fin n × ℕ × Fin k × List ℕ)
  /-- Ulam–Harris slots already expanded. -/ usedSlots : Finset (Fin k × List ℕ)
  /-- Offspring counts assigned per slot. -/ forest : Fin k → List ℕ → ℕ
  /-- Mapping from `(idx, u)` to vertex. -/ vertOf : Fin k → List ℕ → Option (Fin n)

private def popMinDepth {n k : ℕ} :
    List (Fin n × ℕ × Fin k × List ℕ) →
      Option ((Fin n × ℕ × Fin k × List ℕ) × List (Fin n × ℕ × Fin k × List ℕ))
  | [] => none
  | a :: l =>
    match popMinDepth l with
    | none => some (a, [])
    | some (b, rest) => if a.2.1 ≤ b.2.1 then some (a, l) else some (b, a :: rest)

private lemma popMinDepth_eq_none_iff {n k : ℕ} (q : List (Fin n × ℕ × Fin k × List ℕ)) :
    popMinDepth q = none ↔ q = [] := by
  cases q with
  | nil => simp [popMinDepth]
  | cons a l =>
    simp only [popMinDepth]; cases popMinDepth l <;> [simp; (dsimp only; split_ifs <;> simp)]

private lemma popMinDepth_mem {n k : ℕ} {q : List (Fin n × ℕ × Fin k × List ℕ)}
    {a : Fin n × ℕ × Fin k × List ℕ} {rest : List (Fin n × ℕ × Fin k × List ℕ)}
    (h : popMinDepth q = some (a, rest)) :
    a ∈ q ∧ (∀ b ∈ rest, b ∈ q) ∧ (∀ b ∈ q, a.2.1 ≤ b.2.1) ∧ q.Perm (a :: rest) := by
  induction q generalizing a rest with
  | nil => simp [popMinDepth] at h
  | cons x l ih =>
    simp only [popMinDepth] at h
    cases hrec : popMinDepth l with
    | none =>
      rw [hrec] at h; cases h; obtain rfl := (popMinDepth_eq_none_iff l).mp hrec
      exact ⟨List.mem_cons_self, (fun _ hb ↦ by cases hb),
        (fun b hb ↦ by rcases List.mem_cons.mp hb with rfl | hb'; exacts [le_rfl, nomatch hb']),
        List.Perm.refl _⟩
    | some p =>
      rcases p with ⟨b, r⟩; rw [hrec] at h; dsimp only at h
      obtain ⟨hb_mem, hr_mem, hb_min, hperm⟩ := ih hrec
      split_ifs at h with hle <;> cases h
      · exact ⟨List.mem_cons_self, fun y hy ↦ List.mem_cons_of_mem _ hy,
          fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ le_rfl) fun hyl ↦
            hle.trans (hb_min y hyl), List.Perm.refl _⟩
      · exact ⟨List.mem_cons_of_mem _ hb_mem,
          fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ List.mem_cons_self)
            fun hyr ↦ List.mem_cons_of_mem _ (hr_mem y hyr),
          fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ by subst e; omega) (hb_min y),
          (hperm.cons x).trans (List.Perm.swap a x r)⟩

private def updateVertOf {n k : ℕ} (vertOf : Fin k → List ℕ → Option (Fin n)) (idx : Fin k)
    (u : List ℕ) (nbrs : List (Fin n)) : Fin k → List ℕ → Option (Fin n) :=
  fun j w ↦
    if j = idx then
      match List.finIdxOf? w (nbrs.mapIdx fun i _ ↦ u ++ [i]) with
      | some i => some (nbrs[i.1]'(by simpa using i.2))
      | none => vertOf j w
    else vertOf j w

private def advanceState {n k : ℕ} (st : ExploreState n k) (x : Fin n) (d : ℕ) (idx : Fin k)
    (u : List ℕ) (rest : List (Fin n × ℕ × Fin k × List ℕ)) (A : Finset (Fin n)) :
    ExploreState n k :=
  let nbrs := A.sort (· ≤ ·)
  { visited := st.visited ∪ A
    expanded := insert x st.expanded
    queue := rest ++ nbrs.mapIdx fun i y ↦ (y, d + 1, idx, u ++ [i])
    usedSlots := insert (idx, u) st.usedSlots
    forest := updateSlot st.forest idx u nbrs.length
    vertOf := updateVertOf st.vertOf idx u nbrs }

private noncomputable def exploreStep {n k : ℕ} (L₀ : ℕ) (G : SimpleGraph (Fin n))
    (st : ExploreState n k) : ExploreState n k := by
  classical
  exact match popMinDepth st.queue with
  | none => st
  | some ((x, d, idx, u), rest) =>
    if L₀ ≤ d then st
    else advanceState st x d idx u rest ((Finset.univ \ st.visited).filter fun y ↦ G.Adj x y)

private lemma exploreStep_eq {n k : ℕ} (L₀ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (st : ExploreState n k) :
    exploreStep L₀ G st =
      match popMinDepth st.queue with
      | none => st
      | some ((x, d, idx, u), rest) =>
        if L₀ ≤ d then st
        else advanceState st x d idx u rest
          ((Finset.univ \ st.visited).filter fun y ↦ G.Adj x y) := by
  dsimp only [exploreStep]; cases popMinDepth st.queue with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨x, d, idx, u⟩, rest⟩; dsimp only; split_ifs <;> [rfl; (congr 1; ext y; simp)]

private def initExploreState {n k : ℕ} (seeds : Fin k → Fin n) (initLabel : Fin k → ℕ) :
    ExploreState n k where
  visited := Finset.univ.image seeds
  expanded := ∅
  queue := (List.finRange k).map fun j ↦ (seeds j, initLabel j, j, [])
  usedSlots := ∅
  forest := fun _ _ ↦ 0
  vertOf := fun j w ↦ if w = [] then some (seeds j) else none

/-- Full layered BFS exploration state after `n` iterations. -/
noncomputable def exploreRun {n k : ℕ} (L₀ : ℕ) (seeds : Fin k → Fin n) (initLabel : Fin k → ℕ)
    (G : SimpleGraph (Fin n)) : ExploreState n k :=
  (exploreStep L₀ G)^[n] (initExploreState seeds initLabel)

/-- Output `k`-tree offspring forest of the layered BFS exploration. -/
noncomputable def exploreForest {n k : ℕ} (L₀ : ℕ) (seeds : Fin k → Fin n) (initLabel : Fin k → ℕ)
    (G : SimpleGraph (Fin n)) : Fin k → List ℕ → ℕ :=
  (exploreRun L₀ seeds initLabel G).forest

lemma exploreForest_def {n k : ℕ} (L₀ : ℕ) (seeds : Fin k → Fin n) (initLabel : Fin k → ℕ)
    (G : SimpleGraph (Fin n)) :
    exploreForest L₀ seeds initLabel G = (exploreRun L₀ seeds initLabel G).forest := by rfl

private lemma iterate_eq_of_fix {α : Type*} {f : α → α} {x : α} (h : f x = x) :
    ∀ m, f^[m] x = x
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_eq_of_fix h m, h]

private def ExploreInv {n k : ℕ} (st : ExploreState n k) : Prop :=
  st.expanded ⊆ st.visited ∧
  (∀ e ∈ st.queue, e.1 ∈ st.visited ∧ e.1 ∉ st.expanded ∧
    ∀ w : List ℕ, (e.2.2.1, e.2.2.2 ++ w) ∉ st.usedSlots) ∧
  (st.queue.map Prod.fst).Nodup ∧
  st.queue.Pairwise (fun a b ↦ a.2.2.1 ≠ b.2.2.1 ∨
    (¬ a.2.2.2 <+: b.2.2.2 ∧ ¬ b.2.2.2 <+: a.2.2.2)) ∧
  (∀ j w, (j, w) ∉ st.usedSlots → st.forest j w = 0)

private def ValidQueried {n : ℕ} (expanded visited : Finset (Fin n))
    (Q : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ Q, ¬ e.IsDiag ∧ ((∃ z ∈ expanded, z ∈ e) ∨ (∀ z ∈ e, z ∈ visited))

private lemma initExploreState_inv {n k : ℕ} {seeds : Fin k → Fin n}
    (hinj : Function.Injective seeds) (initLabel : Fin k → ℕ) :
    ExploreInv (initExploreState seeds initLabel) := by
  refine ⟨Finset.empty_subset _, fun e he ↦ ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), Finset.notMem_empty _,
      fun _ ↦ Finset.notMem_empty _⟩
  · rw [initExploreState, List.map_map]; exact (List.nodup_finRange k).map hinj
  · rw [initExploreState, List.pairwise_map]; exact (List.nodup_finRange k).imp fun h ↦ Or.inl h

private lemma validQueried_disjoint_starEdges {n : ℕ} {expanded visited : Finset (Fin n)}
    {Q : Finset (Sym2 (Fin n))} (hsub : expanded ⊆ visited)
    (hQ : ValidQueried expanded visited Q) {x : Fin n} (hx : x ∉ expanded) :
    Disjoint Q (starEdges x (Finset.univ \ visited)) := by
  refine Finset.disjoint_left.mpr fun e heQ heS ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_starEdges.mp heS
  have hy_not : y ∉ visited := (Finset.mem_sdiff.mp hy).2
  rcases (hQ s(x, y) heQ).2 with ⟨z, hz, hze⟩ | hall
  · rcases Sym2.mem_iff.mp hze with rfl | rfl; exacts [hx hz, hy_not (hsub hz)]
  · exact hy_not (hall y (Sym2.mem_mk_right x y))

private lemma validQueried_union_starEdges {n : ℕ} {expanded visited A : Finset (Fin n)}
    {Q : Finset (Sym2 (Fin n))} (hQ : ValidQueried expanded visited Q)
    {x : Fin n} (hx : x ∈ visited) :
    ValidQueried (insert x expanded) (visited ∪ A)
      (Q ∪ starEdges x (Finset.univ \ visited)) := by
  intro e he
  rcases Finset.mem_union.mp he with heQ | heS
  · exact ⟨(hQ e heQ).1, (hQ e heQ).2.imp (fun ⟨z, hz, hze⟩ ↦ ⟨z, Finset.mem_insert_of_mem hz, hze⟩)
      (fun hall z hz ↦ Finset.mem_union_left A (hall z hz))⟩
  · obtain ⟨y, hy, rfl⟩ := mem_starEdges.mp heS
    exact ⟨by simp [show x ≠ y from fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hx)],
      Or.inl ⟨x, Finset.mem_insert_self _ _, Sym2.mem_mk_left x y⟩⟩

private lemma advanceState_inv {n k : ℕ} {st : ExploreState n k} (hst : ExploreInv st)
    {x : Fin n} {d : ℕ} {idx : Fin k} {u : List ℕ}
    {rest : List (Fin n × ℕ × Fin k × List ℕ)}
    (hpop : popMinDepth st.queue = some ((x, d, idx, u), rest))
    {A : Finset (Fin n)} (hA : A ⊆ Finset.univ \ st.visited) :
    ExploreInv (advanceState st x d idx u rest A) := by
  rcases hst with ⟨hexp_sub, hq_mem, hq_nodup, hq_pair, hforest0⟩
  obtain ⟨hx_q, hrest_q, _, hperm⟩ := popMinDepth_mem hpop
  obtain ⟨hx_vis, _, hx_slots⟩ := hq_mem _ hx_q
  let nbrs := A.sort (· ≤ ·)
  have hA_disj : ∀ y ∈ A, y ∉ st.visited := fun y hy ↦ (Finset.mem_sdiff.mp (hA hy)).2
  have hnbrs_mem : ∀ y ∈ nbrs, y ∈ A := fun y hy ↦ (Finset.mem_sort (· ≤ ·)).mp hy
  have ⟨hx_not_rest, hrest_nodup⟩ := List.nodup_cons.mp ((hperm.map Prod.fst).nodup_iff.mp hq_nodup)
  have ⟨hx_incomp, hrest_pair⟩ := List.pairwise_cons.mp
    ((hperm.pairwise_iff (fun {_ _} h ↦ h.imp Ne.symm And.symm)).mp hq_pair)
  dsimp only [ExploreInv, advanceState]
  refine ⟨Finset.insert_subset (Finset.mem_union_left A hx_vis)
      (hexp_sub.trans Finset.subset_union_left), fun e he ↦ ?_, ?_, ?_, fun j w hw ↦ ?_⟩
  · rcases List.mem_append.mp he with he_r | he_n
    · obtain ⟨he_vis, he_nexp, he_slots⟩ := hq_mem e (hrest_q e he_r)
      refine ⟨Finset.mem_union_left A he_vis, fun h ↦ (Finset.mem_insert.mp h).elim
          (fun h1 ↦ hx_not_rest (List.mem_map.mpr ⟨e, he_r, h1⟩)) he_nexp,
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun heq ↦ ?_) (he_slots w)⟩
      rcases Prod.mk.inj heq with ⟨hidx, huw⟩
      rcases hx_incomp e he_r with hne | ⟨_, hnot⟩; exacts [hne hidx.symm, hnot ⟨w, huw⟩]
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he_n
      have hyA : nbrs[i] ∈ A := hnbrs_mem _ (List.getElem_mem hi)
      have hynot : nbrs[i] ∉ st.visited := hA_disj _ hyA
      refine ⟨Finset.mem_union_right _ hyA, fun h ↦ (Finset.mem_insert.mp h).elim
        (fun h1 ↦ hynot (by rw [show nbrs[i] = x from h1]; exact hx_vis))
        (fun h2 ↦ hynot (hexp_sub h2)),
        fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun heq ↦ ?_)
          (fun hold ↦ hx_slots ([i] ++ w) (by rwa [← List.append_assoc]))⟩
      have hlen := congrArg List.length (Prod.mk.inj heq).2; simp at hlen
  · rw [List.map_append, List.nodup_append,
      show (nbrs.mapIdx fun i y ↦ (y, d + 1, idx, u ++ [i])).map Prod.fst = nbrs from
        List.ext_getElem (by simp) fun i _ _ ↦ by simp]
    refine ⟨hrest_nodup, A.sort_nodup (· ≤ ·), fun y hy z hz hEq ↦ ?_⟩
    subst hEq; obtain ⟨e, he_r, rfl⟩ := List.mem_map.mp hy
    exact hA_disj _ (hnbrs_mem _ hz) (hq_mem e (hrest_q e he_r)).1
  · rw [List.pairwise_append]
    refine ⟨hrest_pair, ?_, fun a ha b hb ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]; intro i j _ _ hij
      simp only [List.getElem_mapIdx]
      refine Or.inr ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩ <;>
        (simp [List.append_assoc] at hw; omega)
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hb
      rcases hx_incomp a ha with hne | ⟨hn1, hn2⟩
      · exact Or.inl hne.symm
      · refine Or.inr ⟨fun ⟨w, hw⟩ ↦ ?_,
          fun ⟨w, hw⟩ ↦ hn1 ⟨[i] ++ w, by simpa [List.append_assoc] using hw⟩⟩
        dsimp only at hw
        rcases le_or_gt a.2.2.2.length u.length with hle | hlt
        · refine hn2 ⟨u.drop a.2.2.2.length, ?_⟩
          have htake := congrArg (List.take a.2.2.2.length)
            (show (a.2.2.2 ++ w).take u.length = u by rw [hw, List.take_left])
          rw [List.take_take, min_eq_left hle, List.take_left] at htake
          dsimp only; rw [htake, List.length_take, min_eq_left hle, List.take_append_drop]
        · refine hn1 ⟨a.2.2.2.drop u.length, ?_⟩
          have htake := congrArg (List.take u.length)
            (show (u ++ [i]).take a.2.2.2.length = a.2.2.2 by rw [← hw, List.take_left])
          rw [List.take_take, min_eq_left hlt.le, List.take_left] at htake
          dsimp only; rw [htake, List.length_take, min_eq_left hlt.le, List.take_append_drop]
  · have hne : ¬ (j = idx ∧ w = u) := fun ⟨h1, h2⟩ ↦ hw (h1 ▸ h2 ▸ Finset.mem_insert_self _ _)
    rw [updateSlot_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact hforest0 j w fun hm ↦ hw (Finset.mem_insert_of_mem hm)

private theorem lintegral_exploreFrom_le {n k : ℕ} {p : unitInterval} {lam : ℝ≥0}
    (hdom : ∀ m ≤ n, IsStochasticallyDominated (binomial m p) (poissonMeasure lam))
    (L₀ : ℕ) {Φ : (Fin k → List ℕ → ℕ) → ℝ≥0∞}
    (hΦ_mono : Monotone Φ) (hΦ_meas : Measurable Φ) :
    ∀ (steps : ℕ) (st : ExploreState n k), ExploreInv st →
      ∀ (Q : Finset (Sym2 (Fin n))), ValidQueried st.expanded st.visited Q →
      ∀ (G₀ : SimpleGraph (Fin n)),
        ∫⁻ G, Φ (((exploreStep L₀ (patchGraph Q G₀ G))^[steps] st).forest) ∂G(Fin n, p) ≤
          gwExpect (poissonMeasure lam) st.usedSlots st.forest Φ
  | 0, st, hst, _, _, _ => by
    simp only [Function.iterate_zero_apply, lintegral_const, measure_univ, mul_one, gwExpect]
    calc Φ st.forest
        = ∫⁻ _ω, Φ st.forest ∂forestMeasure k (poissonMeasure lam) := by simp
      _ ≤ ∫⁻ ω, Φ (fun j w ↦ if (j, w) ∈ st.usedSlots then st.forest j w else ω j w)
            ∂forestMeasure k (poissonMeasure lam) :=
          lintegral_mono fun ω ↦ hΦ_mono fun j w ↦ by
            split_ifs with h; exacts [le_rfl, (hst.2.2.2.2 j w h) ▸ Nat.zero_le _]
  | steps + 1, st, hst, Q, hQ, G₀ => by
    classical
    cases hpop : popMinDepth st.queue with
    | none =>
      simp_rw [iterate_eq_of_fix (show exploreStep L₀ (patchGraph Q G₀ _) st = st by
        simp [exploreStep, hpop])]
      simpa using lintegral_exploreFrom_le hdom L₀ hΦ_mono hΦ_meas 0 st hst Q hQ G₀
    | some popRes =>
      rcases popRes with ⟨⟨x, d, idx, u⟩, rest⟩
      by_cases hd : L₀ ≤ d
      · simp_rw [iterate_eq_of_fix (show exploreStep L₀ (patchGraph Q G₀ _) st = st by
          simp [exploreStep, hpop, hd])]
        simpa using lintegral_exploreFrom_le hdom L₀ hΦ_mono hΦ_meas 0 st hst Q hQ G₀
      · obtain ⟨hx_q, _, _, _⟩ := popMinDepth_mem hpop
        obtain ⟨hx_vis, hx_nexp, hx_slots⟩ := hst.2.1 _ hx_q
        let U := Finset.univ \ st.visited
        have hxU : x ∉ U := fun h ↦ (Finset.mem_sdiff.mp h).2 hx_vis
        rw [lintegral_binomialRandom_patchGraph_step p Q G₀ x U hxU
          (validQueried_disjoint_starEdges hst.1 hQ hx_nexp)
          (fun G ↦ Φ (((exploreStep L₀ G)^[steps + 1] st).forest))]
        let g : ℕ → ℝ≥0∞ := fun c ↦
          gwExpect (poissonMeasure lam) (insert (idx, u) st.usedSlots)
            (updateSlot st.forest idx u c) Φ
        have hstep_le :
            ∑ A ∈ U.powerset,
              ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U.card - A.card)) *
                ∫⁻ G, Φ (((exploreStep L₀
                  (patchGraph (Q ∪ starEdges x U)
                    (patchGraph (starEdges x U) (starGraph x A) G₀) G))^[steps + 1] st).forest)
                  ∂G(Fin n, p) ≤
            ∑ A ∈ U.powerset,
              ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U.card - A.card)) * g A.card := by
          refine Finset.sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left ?_ bot_le
          let G₁ := patchGraph (starEdges x U) (starGraph x A) G₀
          let Q₁ := Q ∪ starEdges x U
          have hfilt (G : SimpleGraph (Fin n)) :
              U.filter (fun y ↦ (patchGraph Q₁ G₁ G).Adj x y) = A := by
            ext y; simp only [Finset.mem_filter]
            refine ⟨fun ⟨hyU, hadj⟩ ↦ ?_, fun hyA ↦ ?_⟩
            · have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
              have hsE : s(x, y) ∈ starEdges x U := mem_starEdges.mpr ⟨y, hyU, rfl⟩
              have hsQ₁ : s(x, y) ∈ Q₁ := Finset.mem_union_right _ hsE
              rw [patchGraph_adj, ite_eq_left_iff.mpr fun h ↦ absurd hsQ₁ h,
                patchGraph_adj, ite_eq_left_iff.mpr fun h ↦ absurd hsE h,
                starGraph_adj_self hxy] at hadj; exact hadj.2.2
            · have hyU : y ∈ U := Finset.mem_powerset.mp hA hyA
              have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
              have hsE : s(x, y) ∈ starEdges x U := mem_starEdges.mpr ⟨y, hyU, rfl⟩
              have hsQ₁ : s(x, y) ∈ Q₁ := Finset.mem_union_right _ hsE
              refine ⟨hyU, ?_⟩
              rw [patchGraph_adj, ite_eq_left_iff.mpr fun h ↦ absurd hsQ₁ h,
                patchGraph_adj, ite_eq_left_iff.mpr fun h ↦ absurd hsE h,
                starGraph_adj_self hxy]; exact ⟨hxy, hxy, hyA⟩
          let st' := advanceState st x d idx u rest A
          have hst'_eq (G : SimpleGraph (Fin n)) :
              exploreStep L₀ (patchGraph (Q ∪ starEdges x U)
                (patchGraph (starEdges x U) (starGraph x A) G₀) G) st = st' := by
            dsimp only [exploreStep]; rw [hpop]; simp only [hd, ↓reduceIte]
            exact congrArg _ (hfilt G)
          simp_rw [Function.iterate_succ_apply, hst'_eq]
          simpa [st', advanceState, g] using lintegral_exploreFrom_le hdom L₀ hΦ_mono hΦ_meas
            steps st' (advanceState_inv hst hpop (Finset.mem_powerset.mp hA))
            Q₁ (validQueried_union_starEdges hQ hx_vis) G₁
        have hg_mono : Monotone g := fun _ _ hc ↦ lintegral_mono fun ω ↦ hΦ_mono fun j w ↦ by
          simp only [Finset.mem_insert, updateSlot_apply]
          split_ifs <;> [exact hc; exact le_rfl; exact le_rfl]
        have hnot : (idx, u) ∉ st.usedSlots := by simpa using hx_slots []
        calc _ ≤ ∑ A ∈ U.powerset,
                ENNReal.ofReal ((p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (U.card - A.card)) * g A.card :=
              hstep_le
          _ = ∫⁻ c, g c ∂binomial U.card p := sum_powerset_binomial_eq_lintegral U p g
          _ ≤ ∫⁻ c, g c ∂poissonMeasure lam :=
              (hdom U.card (by simpa using Finset.card_le_univ U)).lintegral_le_of_monotone
                hg_mono (measurable_of_countable g)
          _ = gwExpect (poissonMeasure lam) st.usedSlots st.forest Φ :=
              lintegral_gwExpect_updateSlot (poissonMeasure lam) st.usedSlots st.forest hnot hΦ_meas

/-- Unconditional exploration domination bound on `G(Fin n, p)`. -/
theorem lintegral_exploreForest_le {n k : ℕ} {p : unitInterval} {lam : ℝ≥0}
    (hdom : ∀ m ≤ n, IsStochasticallyDominated (binomial m p) (poissonMeasure lam))
    (L₀ : ℕ) {seeds : Fin k → Fin n} (hinj : Function.Injective seeds)
    (initLabel : Fin k → ℕ) {Φ : (Fin k → List ℕ → ℕ) → ℝ≥0∞}
    (hΦ_mono : Monotone Φ) (hΦ_meas : Measurable Φ) :
    ∫⁻ G, Φ (exploreForest L₀ seeds initLabel G) ∂G(Fin n, p) ≤
      ∫⁻ ω, Φ ω ∂forestMeasure k (poissonMeasure lam) := by
  have h := lintegral_exploreFrom_le hdom L₀ hΦ_mono hΦ_meas n
    (initExploreState seeds initLabel) (initExploreState_inv hinj initLabel)
    ∅ (fun _ hm ↦ False.elim (Finset.notMem_empty _ hm)) ⊥
  simpa [exploreForest, exploreRun, patchGraph_empty, initExploreState, gwExpect_empty] using h

/-- Conditioned exploration domination bound on `{G | H ≤ G}` under `G(Fin n, p)`, when every
edge of `H` has both endpoints in `Finset.univ.image seeds`. -/
theorem lintegral_exploreForest_restrict_le {n k : ℕ} {p : unitInterval} {lam : ℝ≥0}
    (hdom : ∀ m ≤ n, IsStochasticallyDominated (binomial m p) (poissonMeasure lam))
    (L₀ : ℕ) {seeds : Fin k → Fin n} (hinj : Function.Injective seeds)
    (initLabel : Fin k → ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hH_verts : ∀ u v : Fin n, H.Adj u v →
      u ∈ Finset.univ.image seeds ∧ v ∈ Finset.univ.image seeds)
    {Φ : (Fin k → List ℕ → ℕ) → ℝ≥0∞} (hΦ_mono : Monotone Φ) (hΦ_meas : Measurable Φ) :
    ∫⁻ G in {G : SimpleGraph (Fin n) | H ≤ G},
        Φ (exploreForest L₀ seeds initLabel G) ∂G(Fin n, p) ≤
      ENNReal.ofReal ((p : ℝ) ^ H.edgeFinset.card) *
        ∫⁻ ω, Φ ω ∂forestMeasure k (poissonMeasure lam) := by
  rw [lintegral_binomialRandom_restrict_le p H]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have hQ : ValidQueried (initExploreState seeds initLabel).expanded
      (initExploreState seeds initLabel).visited H.edgeFinset := by
    intro e he
    refine ⟨H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he), Or.inr fun z hz ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hz with hza | hzb
      · exact hza ▸ (hH_verts a b (mem_edgeFinset.mp he)).1
      · exact hzb ▸ (hH_verts a b (mem_edgeFinset.mp he)).2
  have h := lintegral_exploreFrom_le hdom L₀ hΦ_mono hΦ_meas n
    (initExploreState seeds initLabel) (initExploreState_inv hinj initLabel)
    H.edgeFinset hQ H
  simpa [exploreForest, exploreRun, patchGraph_edgeFinset_self, initExploreState,
    gwExpect_empty] using h

end LayeredExploration

/-! ### 5. Deterministic Layered BFS Reproduction -/

section DeterministicBFS

/-- Conditions ensuring layered BFS from `seeds` reproduces the exact shortest-path forest on
`closedBall G v L₀ \ Finset.univ.image seeds`. -/
structure BFSGood {n k : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L₀ : ℕ)
    (seeds : Fin k → Fin n) (initLabel : Fin k → ℕ) : Prop where
  inj : Function.Injective seeds
  mem_root : v ∈ Finset.univ.image seeds
  seeds_sub : Finset.univ.image seeds ⊆ closedBall G v L₀
  label_eq : ∀ j : Fin k, initLabel j = G.dist v (seeds j)
  parent_uniq : ∀ x ∈ closedBall G v L₀ \ Finset.univ.image seeds,
    ∀ y₁ ∈ closedBall G v L₀, ∀ y₂ ∈ closedBall G v L₀,
      G.Adj x y₁ → G.dist v y₁ ≤ G.dist v x →
      G.Adj x y₂ → G.dist v y₂ ≤ G.dist v x → y₁ = y₂
  no_seed_ge : ∀ x ∈ closedBall G v L₀ \ Finset.univ.image seeds,
    ∀ y ∈ Finset.univ.image seeds, G.Adj x y → G.dist v y < G.dist v x

private lemma dist_le_add_one_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {v x y : Fin n}
    (hr : G.Reachable v x) (hadj : G.Adj x y) : G.dist v y ≤ G.dist v x + 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact (SimpleGraph.dist_le (p.concat hadj)).trans (by simp [hp])

private lemma dist_getVert_le {n : ℕ} {G : SimpleGraph (Fin n)} {v y : Fin n}
    (p : G.Walk v y) : ∀ t ≤ p.length, G.Reachable v (p.getVert t) ∧ G.dist v (p.getVert t) ≤ t
  | 0, _ => by rw [Walk.getVert_zero]; exact ⟨Reachable.refl v, by simp⟩
  | t + 1, ht => by
    obtain ⟨hr, hd⟩ := dist_getVert_le p t (by omega)
    have hadj := p.adj_getVert_succ (by omega : t < p.length)
    exact ⟨hr.trans hadj.reachable, (dist_le_add_one_of_adj hr hadj).trans (by omega)⟩

private lemma exists_dist_pred {n : ℕ} {G : SimpleGraph (Fin n)} {v x : Fin n} {L₀ : ℕ}
    (hx : x ∈ closedBall G v L₀) (hxv : x ≠ v) :
    ∃ y ∈ closedBall G v L₀, G.Adj x y ∧ G.dist v y + 1 = G.dist v x := by
  obtain ⟨hreach, hdist⟩ := mem_closedBall.mp hx
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hpos : 0 < p.length := by
    rw [hp]; exact Nat.pos_of_ne_zero fun h0 ↦ hxv (hreach.dist_eq_zero_iff.mp h0).symm
  have hadj : G.Adj (p.getVert (p.length - 1)) x := by
    have h1 := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at h1
  obtain ⟨hy_r, hy_d⟩ := dist_getVert_le p (p.length - 1) (by omega)
  have htri := dist_le_add_one_of_adj hy_r hadj
  exact ⟨p.getVert (p.length - 1), mem_closedBall.mpr ⟨hy_r, by omega⟩, hadj.symm, by omega⟩

private structure BFSInv {n k : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (L₀ : ℕ)
    (seeds : Fin k → Fin n) (initLabel : Fin k → ℕ) (st : ExploreState n k) : Prop where
  einv : ExploreInv st
  vis_sub : st.visited ⊆ closedBall G v L₀
  seeds_vis : Finset.univ.image seeds ⊆ st.visited
  exp_nbrs : ∀ x ∈ st.expanded, ∀ y ∈ closedBall G v L₀, G.Adj x y → y ∈ st.visited
  exp_le_q : ∀ x ∈ st.expanded, ∀ e ∈ st.queue, G.dist v x ≤ e.2.1
  q_props : ∀ e ∈ st.queue, e.2.1 = G.dist v e.1 ∧ st.vertOf e.2.2.1 e.2.2.2 = some e.1
  vis_sdiff_q : ∀ y ∈ st.visited \ st.expanded, ∃ d j u, (y, d, j, u) ∈ st.queue
  vert_props : ∀ j u y, st.vertOf j u = some y →
    y ∈ st.visited ∧ G.dist v y = initLabel j + u.length ∧
      ulamHarrisAlive (st.forest j) u = true
  vert_inj : ∀ j₁ u₁ j₂ u₂ y, st.vertOf j₁ u₁ = some y → st.vertOf j₂ u₂ = some y →
    j₁ = j₂ ∧ u₁ = u₂
  vis_surj : ∀ y ∈ st.visited, ∃ j u, st.vertOf j u = some y
  exp_children : ∀ j u x, st.vertOf j u = some x → x ∈ st.expanded →
    (∀ i < st.forest j u, ∃ y ∈ closedBall G v L₀ \ Finset.univ.image seeds,
      st.vertOf j (u ++ [i]) = some y ∧ G.Adj x y ∧ G.dist v y = G.dist v x + 1) ∧
    (∀ y ∈ closedBall G v L₀ \ Finset.univ.image seeds, G.Adj x y →
      G.dist v y = G.dist v x + 1 → ∃ i < st.forest j u, st.vertOf j (u ++ [i]) = some y)
  vis_parent : ∀ y ∈ st.visited \ Finset.univ.image seeds,
    ∃ x ∈ st.expanded, G.Adj x y ∧ G.dist v y = G.dist v x + 1

private lemma dist_gt_of_not_visited {n k : ℕ} {G : SimpleGraph (Fin n)} {v y : Fin n} {L₀ d : ℕ}
    {seeds : Fin k → Fin n} {initLabel : Fin k → ℕ} {st : ExploreState n k}
    (hB : BFSGood G v L₀ seeds initLabel) (hst : BFSInv G v L₀ seeds initLabel st)
    (hq : ∀ e ∈ st.queue, d ≤ e.2.1) (hyB : y ∈ closedBall G v L₀) (hynot : y ∉ st.visited) :
    d < G.dist v y := by
  by_contra hle; push Not at hle
  obtain ⟨hry, hdy⟩ := mem_closedBall.mp hyB
  obtain ⟨p, hp⟩ := hry.exists_walk_length_eq_dist
  have hex : ∃ t < p.length, p.getVert t ∈ st.visited ∧ p.getVert (t + 1) ∉ st.visited := by
    by_contra hall; push Not at hall
    have hall' : ∀ t ≤ p.length, p.getVert t ∈ st.visited := fun t ↦ by
      induction t with
      | zero => intro _; rw [Walk.getVert_zero]; exact hst.seeds_vis hB.mem_root
      | succ m ih => intro hm; exact hall m (by omega) (ih (by omega))
    exact hynot (Walk.getVert_length p ▸ hall' p.length le_rfl)
  obtain ⟨t, ht, ht_vis, ht1_nvis⟩ := hex
  obtain ⟨hr1, hd1⟩ := dist_getVert_le p (t + 1) (by omega)
  have ht_nexp : p.getVert t ∉ st.expanded := fun hexp ↦
    ht1_nvis (hst.exp_nbrs _ hexp _ (mem_closedBall.mpr ⟨hr1, by omega⟩) (p.adj_getVert_succ ht))
  obtain ⟨dt, jt, ut, hqt⟩ := hst.vis_sdiff_q _ (Finset.mem_sdiff.mpr ⟨ht_vis, ht_nexp⟩)
  have h1 : dt = G.dist v (p.getVert t) := (hst.q_props _ hqt).1
  have h2 : d ≤ dt := hq _ hqt; have h3 := (dist_getVert_le p t (by omega)).2; omega

private lemma ulamHarrisAlive_updateSlot_of_zero {k : ℕ} {f : Fin k → List ℕ → ℕ}
    {idx : Fin k} {u : List ℕ} {c : ℕ} (h0 : f idx u = 0) :
    ∀ (j : Fin k) (w : List ℕ), ulamHarrisAlive (f j) w = true →
      ulamHarrisAlive (updateSlot f idx u c j) w = true := by
  have hmono : ∀ (ω₁ ω₂ : List ℕ → ℕ), (∀ z, ω₁ z ≤ ω₂ z) →
      ∀ z, ulamHarrisAlive ω₁ z = true → ulamHarrisAlive ω₂ z = true := fun ω₁ ω₂ hle z ↦ by
    induction z generalizing ω₁ ω₂ with
    | nil => intro _; exact ulamHarrisAlive_nil _
    | cons b t iht =>
      intro h; rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨lt_of_lt_of_le h.1 (hle []), iht _ _ (fun s ↦ hle (b :: s)) h.2⟩
  intro j w hw
  refine hmono (f j) (updateSlot f idx u c j) (fun z ↦ ?_) w hw
  rw [updateSlot_apply]; split_ifs with h
  · rw [h.1, h.2, h0]; exact Nat.zero_le _
  · exact le_rfl

private lemma ulamHarrisAlive_append_singleton {ω : List ℕ → ℕ} {u : List ℕ} {i : ℕ}
    (hu : ulamHarrisAlive ω u = true) (hi : i < ω u) : ulamHarrisAlive ω (u ++ [i]) = true := by
  induction u generalizing ω with
  | nil => simpa [ulamHarrisAlive_cons, ulamHarrisAlive_nil] using hi
  | cons a l ih =>
    rw [List.cons_append, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq]
    rw [ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ⟨hu.1, ih hu.2 hi⟩

private lemma lt_of_ulamHarrisAlive_append {ω : List ℕ → ℕ} :
    ∀ (u : List ℕ) (i : ℕ), ulamHarrisAlive ω (u ++ [i]) = true → i < ω u
  | [], i, h => by simpa [ulamHarrisAlive_cons, ulamHarrisAlive_nil] using h
  | _ :: l, i, h => lt_of_ulamHarrisAlive_append l i (by
      rw [List.cons_append, ulamHarrisAlive_cons, Bool.and_eq_true] at h; exact h.2)

private lemma updateVertOf_eq_of_mem {n k : ℕ} (vertOf : Fin k → List ℕ → Option (Fin n))
    (idx : Fin k) (u : List ℕ) (nbrs : List (Fin n)) {i : ℕ} (hi : i < nbrs.length) :
    updateVertOf vertOf idx u nbrs idx (u ++ [i]) = some nbrs[i] := by
  dsimp only [updateVertOf]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hidx : List.finIdxOf? (u ++ [i]) (nbrs.mapIdx fun m _ ↦ u ++ [m]) =
      some ⟨i, by simpa using hi⟩ := by
    rw [List.finIdxOf?_eq_some_iff]
    refine ⟨by simp, fun j hj ↦ by
      simp only [Fin.getElem_fin, List.getElem_mapIdx, List.append_cancel_left_eq,
        List.cons.injEq, and_true]; exact Nat.ne_of_lt hj⟩
  rw [hidx]

private lemma updateVertOf_eq_old {n k : ℕ} (vertOf : Fin k → List ℕ → Option (Fin n))
    (idx : Fin k) (u : List ℕ) (nbrs : List (Fin n)) (j : Fin k) (w : List ℕ)
    (h : ¬ (j = idx ∧ ∃ i < nbrs.length, w = u ++ [i])) :
    updateVertOf vertOf idx u nbrs j w = vertOf j w := by
  dsimp only [updateVertOf]; split_ifs with hj
  · rw [List.finIdxOf?_eq_none_iff.mpr fun hm ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hm; exact h ⟨hj, i, hi, rfl⟩]
  · rfl

private lemma initExploreState_bfsInv {n k : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {L₀ : ℕ}
    {seeds : Fin k → Fin n} {initLabel : Fin k → ℕ} (hB : BFSGood G v L₀ seeds initLabel) :
    BFSInv G v L₀ seeds initLabel (initExploreState seeds initLabel) := by
  classical
  refine ⟨initExploreState_inv hB.inj initLabel, hB.seeds_sub, Finset.Subset.refl _,
    (fun _ hx ↦ by simp [initExploreState] at hx), (fun _ hx ↦ by simp [initExploreState] at hx),
    ?_, ?_, ?_, ?_, ?_, (fun _ _ _ _ hx ↦ by simp [initExploreState] at hx),
    (fun _ hy ↦ by simp [initExploreState] at hy)⟩
  · intro e he; simp only [initExploreState, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨j, rfl⟩ := he; exact ⟨hB.label_eq j, by simp [initExploreState]⟩
  · intro y hy; simp only [initExploreState, Finset.sdiff_empty, Finset.mem_image, Finset.mem_univ,
      true_and] at hy
    obtain ⟨j, rfl⟩ := hy; exact ⟨initLabel j, j, [], by simp [initExploreState]⟩
  · intro j u y hy; simp only [initExploreState] at hy; split_ifs at hy with hu; subst hu; cases hy
    exact ⟨Finset.mem_image_of_mem seeds (Finset.mem_univ j), by simp [hB.label_eq j],
      ulamHarrisAlive_nil _⟩
  · intro j₁ u₁ j₂ u₂ y h1 h2; simp only [initExploreState] at h1 h2
    split_ifs at h1 with hu1; subst hu1; split_ifs at h2 with hu2; subst hu2
    exact ⟨hB.inj (Option.some.inj (h1.trans h2.symm)), rfl⟩
  · intro y hy; simp only [initExploreState, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨j, rfl⟩ := hy; exact ⟨j, [], by simp [initExploreState]⟩

private lemma exploreStep_bfsInv {n k : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {L₀ : ℕ}
    {seeds : Fin k → Fin n} {initLabel : Fin k → ℕ}
    (hB : BFSGood G v L₀ seeds initLabel) {st : ExploreState n k}
    (hst : BFSInv G v L₀ seeds initLabel st) :
    BFSInv G v L₀ seeds initLabel (exploreStep L₀ G st) := by
  classical
  rw [exploreStep_eq]
  cases hpop : popMinDepth st.queue with
  | none => exact hst
  | some popRes =>
    rcases popRes with ⟨⟨x, d, idx, u⟩, rest⟩
    by_cases hd : L₀ ≤ d
    · simp only [hd, ↓reduceIte]; exact hst
    · simp only [hd, ↓reduceIte]
      obtain ⟨hx_q, hrest_q, hmin_q, hperm⟩ := popMinDepth_mem hpop
      obtain ⟨hx_vis, hx_nexp, hx_slots⟩ := hst.einv.2.1 _ hx_q
      obtain ⟨hd_eq, hx_vert⟩ := hst.q_props _ hx_q
      dsimp only at hx_vis hx_nexp hx_slots hd_eq hx_vert
      have hx_props := hst.vert_props idx u x hx_vert
      have hx_inB : x ∈ closedBall G v L₀ := hst.vis_sub hx_vis
      have hA_eq : (Finset.univ \ st.visited).filter (fun y ↦ G.Adj x y) =
          (closedBall G v L₀ \ Finset.univ.image seeds).filter
            (fun y ↦ G.Adj x y ∧ G.dist v y = d + 1) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hynot, hadj⟩
          obtain ⟨hxr, _⟩ := mem_closedBall.mp hx_inB
          have htri := dist_le_add_one_of_adj hxr hadj
          have hy_inB : y ∈ closedBall G v L₀ :=
            mem_closedBall.mpr ⟨hxr.trans hadj.reachable, by omega⟩
          have hy_gt : d < G.dist v y := dist_gt_of_not_visited hB hst hmin_q hy_inB hynot
          exact ⟨⟨hy_inB, fun h ↦ hynot (hst.seeds_vis h)⟩, hadj, by omega⟩
        · rintro ⟨⟨hy_inB, hy_notS⟩, hadj, hdy⟩
          refine ⟨fun hy_vis ↦ ?_, hadj⟩
          obtain ⟨x', hx'_exp, hx'_adj, hdx'⟩ :=
            hst.vis_parent y (Finset.mem_sdiff.mpr ⟨hy_vis, hy_notS⟩)
          have hx'_le : G.dist v x' ≤ d := hst.exp_le_q x' hx'_exp _ hx_q
          have hxe := hB.parent_uniq y (Finset.mem_sdiff.mpr ⟨hy_inB, hy_notS⟩) x'
            (hst.vis_sub (hst.einv.1 hx'_exp)) x hx_inB hx'_adj.symm (by omega) hadj.symm (by omega)
          exact hx_nexp (hxe ▸ hx'_exp)
      let A := (Finset.univ \ st.visited).filter (fun y ↦ G.Adj x y)
      let nbrs := A.sort (· ≤ ·)
      have hA_sub : A ⊆ Finset.univ \ st.visited := Finset.filter_subset _ _
      have hA_inB : ∀ y ∈ A, y ∈ closedBall G v L₀ \ Finset.univ.image seeds ∧
          G.Adj x y ∧ G.dist v y = d + 1 := fun y hy ↦ by
        dsimp only [A] at hy; rw [hA_eq, Finset.mem_filter] at hy; exact hy
      have hnbrs_mem : ∀ y, y ∈ nbrs ↔ y ∈ A := fun _ ↦ Finset.mem_sort (· ≤ ·)
      have hforest0 : st.forest idx u = 0 := hst.einv.2.2.2.2 idx u (by simpa using hx_slots [])
      have hnew_nvert : ∀ i < nbrs.length, st.vertOf idx (u ++ [i]) = none := fun i _ ↦ by
        cases h : st.vertOf idx (u ++ [i]) with
        | none => rfl
        | some y =>
          have := lt_of_ulamHarrisAlive_append u i (hst.vert_props idx (u ++ [i]) y h).2.2; omega
      refine ⟨advanceState_inv hst.einv hpop hA_sub,
        Finset.union_subset hst.vis_sub fun y hy ↦ (Finset.mem_sdiff.mp (hA_inB y hy).1).1,
        hst.seeds_vis.trans Finset.subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz y hyB hadj
        rcases Finset.mem_insert.mp hz with rfl | hz_old
        · by_cases hy_vis : y ∈ st.visited
          · exact Finset.mem_union_left _ hy_vis
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_vis⟩, hadj⟩)
        · exact Finset.mem_union_left _ (hst.exp_nbrs z hz_old y hyB hadj)
      · intro z hz e he
        rcases Finset.mem_insert.mp hz with rfl | hz_old <;>
        rcases List.mem_append.mp he with he_r | he_n
        · exact hd_eq ▸ hmin_q e (hrest_q e he_r)
        · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp he_n; dsimp only; omega
        · exact hst.exp_le_q z hz_old e (hrest_q e he_r)
        · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp he_n
          exact (hst.exp_le_q z hz_old _ hx_q).trans (Nat.le_succ d)
      · intro e he; dsimp only [advanceState]
        rcases List.mem_append.mp he with he_r | he_n
        · obtain ⟨he_d, he_v⟩ := hst.q_props e (hrest_q e he_r)
          refine ⟨he_d, ?_⟩
          rw [updateVertOf_eq_old _ _ _ _ _ _ fun ⟨h1, i, hi, h2⟩ ↦ by
            have := hnew_nvert i hi; rw [h1, h2] at he_v; rw [this] at he_v; cases he_v]
          exact he_v
        · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he_n
          exact ⟨(hA_inB _ ((hnbrs_mem _).mp (List.getElem_mem hi))).2.2.symm,
            updateVertOf_eq_of_mem _ _ _ _ hi⟩
      · intro y hy; dsimp only [advanceState] at hy ⊢; rw [Finset.mem_sdiff] at hy
        rcases Finset.mem_union.mp hy.1 with hy_old | hy_A
        · obtain ⟨dy, jy, uy, hqy⟩ := hst.vis_sdiff_q y
            (Finset.mem_sdiff.mpr ⟨hy_old, fun h ↦ hy.2 (Finset.mem_insert_of_mem h)⟩)
          rcases List.mem_cons.mp (hperm.subset hqy) with heq | hr
          · have hyeq : y = x := congrArg Prod.fst heq
            exact absurd (hyeq ▸ Finset.mem_insert_self x st.expanded) hy.2
          · exact ⟨dy, jy, uy, List.mem_append_left _ hr⟩
        · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hnbrs_mem y).mpr hy_A)
          exact ⟨d + 1, idx, u ++ [i],
            List.mem_append_right _ (List.mem_mapIdx.mpr ⟨i, hi, by rw [hget]⟩)⟩
      · intro j w y hy; dsimp only [advanceState] at hy ⊢
        by_cases hnew : j = idx ∧ ∃ i < nbrs.length, w = u ++ [i]
        · rcases hnew with ⟨rfl, i, hi, rfl⟩
          rw [updateVertOf_eq_of_mem _ _ _ _ hi] at hy; cases hy
          have hmemA : nbrs[i] ∈ A := (hnbrs_mem _).mp (List.getElem_mem hi)
          have hlt_f : i < updateSlot st.forest j u nbrs.length j u := by
            rw [updateSlot_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]; exact hi
          have hdy := (hA_inB _ hmemA).2.2
          exact ⟨Finset.mem_union_right _ hmemA, by simp; omega,
            ulamHarrisAlive_append_singleton (ulamHarrisAlive_updateSlot_of_zero hforest0 j u
              hx_props.2.2) hlt_f⟩
        · rw [updateVertOf_eq_old _ _ _ _ _ _ hnew] at hy
          obtain ⟨hy_vis, hy_dist, hy_alive⟩ := hst.vert_props j w y hy
          exact ⟨Finset.mem_union_left _ hy_vis, hy_dist,
            ulamHarrisAlive_updateSlot_of_zero hforest0 j w hy_alive⟩
      · intro j₁ u₁ j₂ u₂ y h1 h2; dsimp only [advanceState] at h1 h2
        by_cases hn1 : j₁ = idx ∧ ∃ i < nbrs.length, u₁ = u ++ [i] <;>
        by_cases hn2 : j₂ = idx ∧ ∃ i < nbrs.length, u₂ = u ++ [i]
        · rcases hn1 with ⟨rfl, i₁, hi₁, rfl⟩; rcases hn2 with ⟨rfl, i₂, hi₂, rfl⟩
          rw [updateVertOf_eq_of_mem _ _ _ _ hi₁] at h1
          rw [updateVertOf_eq_of_mem _ _ _ _ hi₂] at h2
          have hfin : (⟨i₁, hi₁⟩ : Fin nbrs.length) = ⟨i₂, hi₂⟩ :=
            (List.nodup_iff_injective_getElem.mp (A.sort_nodup (· ≤ ·)))
              (Option.some.inj (h1.trans h2.symm))
          exact ⟨rfl, by rw [Fin.mk.inj hfin]⟩
        · rcases hn1 with ⟨rfl, i₁, hi₁, rfl⟩
          rw [updateVertOf_eq_of_mem _ _ _ _ hi₁] at h1; cases h1
          rw [updateVertOf_eq_old _ _ _ _ _ _ hn2] at h2
          exact absurd (hst.vert_props j₂ u₂ _ h2).1
            (Finset.mem_sdiff.mp (hA_sub ((hnbrs_mem _).mp (List.getElem_mem hi₁)))).2
        · rcases hn2 with ⟨rfl, i₂, hi₂, rfl⟩
          rw [updateVertOf_eq_of_mem _ _ _ _ hi₂] at h2; cases h2
          rw [updateVertOf_eq_old _ _ _ _ _ _ hn1] at h1
          exact absurd (hst.vert_props j₁ u₁ _ h1).1
            (Finset.mem_sdiff.mp (hA_sub ((hnbrs_mem _).mp (List.getElem_mem hi₂)))).2
        · rw [updateVertOf_eq_old _ _ _ _ _ _ hn1] at h1
          rw [updateVertOf_eq_old _ _ _ _ _ _ hn2] at h2
          exact hst.vert_inj j₁ u₁ j₂ u₂ y h1 h2
      · intro y hy; dsimp only [advanceState] at hy ⊢
        rcases Finset.mem_union.mp hy with hy_old | hy_A
        · obtain ⟨j, w, hjw⟩ := hst.vis_surj y hy_old
          exact ⟨j, w, by
            rw [updateVertOf_eq_old _ _ _ _ _ _ fun ⟨h1, i, hi, h2⟩ ↦ by
              subst h1; subst h2; rw [hnew_nvert i hi] at hjw; cases hjw]; exact hjw⟩
        · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hnbrs_mem y).mpr hy_A)
          exact ⟨idx, u ++ [i], by rw [updateVertOf_eq_of_mem _ _ _ _ hi, hget]⟩
      · intro j w z hz hze; dsimp only [advanceState] at hz hze ⊢
        have hnot_new : ¬ (j = idx ∧ ∃ i < nbrs.length, w = u ++ [i]) := by
          rintro ⟨rfl, i, hi, rfl⟩
          rw [updateVertOf_eq_of_mem _ _ _ _ hi] at hz; cases hz
          have hnv := (Finset.mem_sdiff.mp (hA_sub ((hnbrs_mem _).mp (List.getElem_mem hi)))).2
          exact (Finset.mem_insert.mp hze).elim (fun h ↦ hnv (h ▸ hx_vis))
            (fun h ↦ hnv (hst.einv.1 h))
        rw [updateVertOf_eq_old _ _ _ _ _ _ hnot_new] at hz
        rcases Finset.mem_insert.mp hze with rfl | hz_old
        · obtain ⟨rfl, rfl⟩ := hst.vert_inj j w idx u z hz hx_vert
          rw [updateSlot_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
          refine ⟨fun i hi ↦ ?_, fun y hy hadj hdy ↦ ?_⟩
          · obtain ⟨hyBS, hadj, hdy⟩ := hA_inB _ ((hnbrs_mem _).mp (List.getElem_mem hi))
            exact ⟨nbrs[i], hyBS, updateVertOf_eq_of_mem _ _ _ _ hi, hadj, by rw [hdy, hd_eq]⟩
          · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hnbrs_mem y).mpr (by
              dsimp only [A]; rw [hA_eq, Finset.mem_filter]; exact ⟨hy, hadj, by rw [hdy, hd_eq]⟩))
            exact ⟨i, hi, by rw [updateVertOf_eq_of_mem _ _ _ _ hi, hget]⟩
        · have hne_slot : ¬ (j = idx ∧ w = u) := fun ⟨h1, h2⟩ ↦ by
            subst h1; subst h2; rw [hx_vert] at hz; cases hz; exact hx_nexp hz_old
          rw [updateSlot_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne_slot]
          obtain ⟨hch1, hch2⟩ := hst.exp_children j w z hz hz_old
          have hnot_ch (i : ℕ) : ¬ (j = idx ∧ ∃ m < nbrs.length, w ++ [i] = u ++ [m]) := by
            rintro ⟨rfl, m, _, heq⟩; exact hne_slot ⟨rfl, List.append_inj_left' heq rfl⟩
          exact ⟨fun i hi ↦ by
              obtain ⟨y, hyBS, hy_v, hadj, hdy⟩ := hch1 i hi
              exact ⟨y, hyBS, by rwa [updateVertOf_eq_old _ _ _ _ _ _ (hnot_ch i)], hadj, hdy⟩,
            fun y hy hadj hdy ↦ by
              obtain ⟨i, hi, hy_v⟩ := hch2 y hy hadj hdy
              exact ⟨i, hi, by rwa [updateVertOf_eq_old _ _ _ _ _ _ (hnot_ch i)]⟩⟩
      · intro y hy; dsimp only [advanceState] at hy ⊢; rw [Finset.mem_sdiff] at hy
        rcases Finset.mem_union.mp hy.1 with hy_old | hy_A
        · obtain ⟨z, hz, hadj, hdy⟩ := hst.vis_parent y (Finset.mem_sdiff.mpr ⟨hy_old, hy.2⟩)
          exact ⟨z, Finset.mem_insert_of_mem hz, hadj, hdy⟩
        · exact ⟨x, Finset.mem_insert_self _ _, (hA_inB y hy_A).2.1,
            by rw [(hA_inB y hy_A).2.2, hd_eq]⟩

private lemma exploreStep_card_expanded {n k : ℕ} (L₀ : ℕ) (G : SimpleGraph (Fin n))
    (st : ExploreState n k) (hst : ExploreInv st) :
    (exploreStep L₀ G st = st) ∨ st.expanded.card + 1 = (exploreStep L₀ G st).expanded.card := by
  classical
  rw [exploreStep_eq]
  cases hpop : popMinDepth st.queue with
  | none => exact Or.inl rfl
  | some popRes =>
    rcases popRes with ⟨⟨x, d, idx, u⟩, rest⟩
    by_cases hd : L₀ ≤ d
    · exact Or.inl (by simp only [hd, ↓reduceIte])
    · right; simp only [hd, ↓reduceIte, advanceState]
      rw [Finset.card_insert_of_notMem (hst.2.1 _ (popMinDepth_mem hpop).1).2.1]

/-- After `n` steps, `exploreRun L₀ seeds initLabel G` stalls and reproduces the entire ball
`closedBall G v L₀` with exact Ulam–Harris codes and child counts. -/
theorem exploreRun_reproduces_ball {n k : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} {L₀ : ℕ}
    {seeds : Fin k → Fin n} {initLabel : Fin k → ℕ} (hB : BFSGood G v L₀ seeds initLabel) :
    let st := exploreRun L₀ seeds initLabel G
    st.visited = closedBall G v L₀ ∧
    (∀ y ∈ closedBall G v L₀, ∃! p : Fin k × List ℕ, st.vertOf p.1 p.2 = some y) ∧
    (∀ j u y, st.vertOf j u = some y →
      y ∈ closedBall G v L₀ ∧ G.dist v y = initLabel j + u.length ∧
      ulamHarrisAlive (st.forest j) u = true) ∧
    (∀ j u x, st.vertOf j u = some x → G.dist v x < L₀ →
      (∀ i < st.forest j u, ∃ y ∈ closedBall G v L₀ \ Finset.univ.image seeds,
        st.vertOf j (u ++ [i]) = some y ∧ G.Adj x y ∧ G.dist v y = G.dist v x + 1) ∧
      (∀ y ∈ closedBall G v L₀ \ Finset.univ.image seeds, G.Adj x y →
        G.dist v y = G.dist v x + 1 → ∃ i < st.forest j u, st.vertOf j (u ++ [i]) = some y)) := by
  classical
  have hinv_m : ∀ m : ℕ, BFSInv G v L₀ seeds initLabel
      ((exploreStep L₀ G)^[m] (initExploreState seeds initLabel)) := fun m ↦ by
    induction m with
    | zero => exact initExploreState_bfsInv hB
    | succ m ih => rw [Function.iterate_succ_apply']; exact exploreStep_bfsInv hB ih
  let st := exploreRun L₀ seeds initLabel G
  have hst_eq : st = (exploreStep L₀ G)^[n] (initExploreState seeds initLabel) := rfl
  have hinv : BFSInv G v L₀ seeds initLabel st := hst_eq ▸ hinv_m n
  have hstall : exploreStep L₀ G st = st := by
    by_contra hne
    have hstrict : ∀ m ≤ n,
        ((exploreStep L₀ G)^[m] (initExploreState seeds initLabel)).expanded.card = m := by
      intro m hm; induction m with
      | zero => simp [initExploreState]
      | succ m ih =>
        have hstep_ne : exploreStep L₀ G
            ((exploreStep L₀ G)^[m] (initExploreState seeds initLabel)) ≠
            (exploreStep L₀ G)^[m] (initExploreState seeds initLabel) := fun hfix ↦ by
          have h1 := iterate_eq_of_fix hfix (n - m)
          have h2 := iterate_eq_of_fix hfix (n - m + 1)
          rw [← Function.iterate_add_apply, show n - m + m = n by omega] at h1
          rw [← Function.iterate_add_apply, show n - m + 1 + m = n + 1 by omega,
            Function.iterate_succ_apply'] at h2
          exact hne (h2.trans h1.symm)
        rcases exploreStep_card_expanded L₀ G _ (hinv_m m).einv with hfix | hinc
        · exact absurd hfix hstep_ne
        · rw [Function.iterate_succ_apply', ← hinc, ih (by omega)]
    rcases exploreStep_card_expanded L₀ G st hinv.einv with hfix | hinc
    · exact hne hfix
    · have hcard_n : st.expanded.card = n := hst_eq ▸ hstrict n le_rfl
      have hle : (exploreStep L₀ G st).expanded.card ≤ n := by
        simpa using Finset.card_le_univ (exploreStep L₀ G st).expanded
      omega
  have hq_ge : ∀ e ∈ st.queue, L₀ ≤ e.2.1 := fun e he ↦ by
    cases hpop : popMinDepth st.queue with
    | none => rw [(popMinDepth_eq_none_iff _).mp hpop] at he; cases he
    | some popRes =>
      rcases popRes with ⟨⟨x, d, idx, u⟩, rest⟩
      have hmin : d ≤ e.2.1 := (popMinDepth_mem hpop).2.2.1 e he
      by_contra hlt; push Not at hlt; have hd_lt : ¬ L₀ ≤ d := by omega
      have hx_in : x ∈ (exploreStep L₀ G st).expanded := by
        rw [exploreStep_eq, hpop]; simp only [hd_lt, ↓reduceIte, advanceState]
        exact Finset.mem_insert_self _ _
      rw [hstall] at hx_in; exact (hinv.einv.2.1 _ (popMinDepth_mem hpop).1).2.1 hx_in
  have hvis_eq : st.visited = closedBall G v L₀ :=
    Finset.Subset.antisymm hinv.vis_sub fun y hy ↦ by
      by_contra hynot
      have := dist_gt_of_not_visited hB hinv hq_ge hy hynot; have := (mem_closedBall.mp hy).2; omega
  have hexp_of_lt : ∀ x ∈ closedBall G v L₀, G.dist v x < L₀ → x ∈ st.expanded := fun x hx hdx ↦ by
    by_contra hnx
    obtain ⟨dx, jx, ux, hqx⟩ := hinv.vis_sdiff_q x (Finset.mem_sdiff.mpr ⟨hvis_eq ▸ hx, hnx⟩)
    have h1 : dx = G.dist v x := (hinv.q_props _ hqx).1; have h2 : L₀ ≤ dx := hq_ge _ hqx; omega
  refine ⟨hvis_eq, fun y hy ↦ ?_, fun j u y hy ↦ ?_, fun j u x hx hdx ↦ ?_⟩
  · obtain ⟨j, u, hju⟩ := hinv.vis_surj y (hvis_eq ▸ hy)
    exact ⟨(j, u), hju, fun p hp ↦ Prod.ext (hinv.vert_inj p.1 p.2 j u y hp hju).1
      (hinv.vert_inj p.1 p.2 j u y hp hju).2⟩
  · obtain ⟨hyv, hyd, hya⟩ := hinv.vert_props j u y hy; exact ⟨hvis_eq ▸ hyv, hyd, hya⟩
  · exact hinv.exp_children j u x hx (hexp_of_lt x (hvis_eq ▸ (hinv.vert_props j u x hx).1) hdx)

/-- Degree identity for every non-seed vertex `x ∈ closedBall G v L₀ \ S` with `G.dist v x < L₀`. -/
theorem degree_eq_forest_add_one_of_bfsGood {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v : Fin n} {L₀ : ℕ} {seeds : Fin k → Fin n} {initLabel : Fin k → ℕ}
    (hB : BFSGood G v L₀ seeds initLabel) {j : Fin k} {u : List ℕ} {x : Fin n}
    (hx : (exploreRun L₀ seeds initLabel G).vertOf j u = some x)
    (hxS : x ∉ Finset.univ.image seeds) (hdx : G.dist v x < L₀) :
    G.degree x = exploreForest L₀ seeds initLabel G j u + 1 := by
  classical
  obtain ⟨_, huniq, hvprops, hch⟩ := exploreRun_reproduces_ball hB
  have hxB : x ∈ closedBall G v L₀ := (hvprops j u x hx).1
  obtain ⟨p, hpB, hxp_adj, hdp⟩ := exists_dist_pred hxB (fun h ↦ hxS (h ▸ hB.mem_root))
  obtain ⟨hch1, hch2⟩ := hch j u x hx hdx
  let st := exploreRun L₀ seeds initLabel G
  let childOf : {m // m ∈ Finset.range (st.forest j u)} → Fin n :=
    fun i ↦ (hch1 i.1 (Finset.mem_range.mp i.2)).choose
  have hC_spec (i : {m // m ∈ Finset.range (st.forest j u)}) :
      childOf i ∈ closedBall G v L₀ \ Finset.univ.image seeds ∧
        st.vertOf j (u ++ [i.1]) = some (childOf i) ∧ G.Adj x (childOf i) ∧
        G.dist v (childOf i) = G.dist v x + 1 :=
    (hch1 i.1 (Finset.mem_range.mp i.2)).choose_spec
  let C : Finset (Fin n) := (Finset.range (st.forest j u)).attach.image childOf
  have hnbrs : G.neighborFinset x = insert p C := by
    ext y; simp only [mem_neighborFinset, Finset.mem_insert, C, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hadj
      have hxr := (mem_closedBall.mp hxB).1; have htri := dist_le_add_one_of_adj hxr hadj
      have hyB : y ∈ closedBall G v L₀ := mem_closedBall.mpr ⟨hxr.trans hadj.reachable, by omega⟩
      by_cases hle : G.dist v y ≤ G.dist v x
      · exact Or.inl (hB.parent_uniq x (Finset.mem_sdiff.mpr ⟨hxB, hxS⟩) y hyB p hpB
          hadj hle hxp_adj (by omega))
      · have hyS : y ∉ Finset.univ.image seeds := fun hyS ↦ by
          have := hB.no_seed_ge x (Finset.mem_sdiff.mpr ⟨hxB, hxS⟩) y hyS hadj; omega
        obtain ⟨i, hi, hiv⟩ := hch2 y (Finset.mem_sdiff.mpr ⟨hyB, hyS⟩) hadj (by omega)
        exact Or.inr ⟨i, hi, Option.some.inj
          ((hC_spec ⟨i, Finset.mem_range.mpr hi⟩).2.1.symm.trans hiv)⟩
    · rintro (rfl | ⟨i, hi, rfl⟩); exacts [hxp_adj, (hC_spec ⟨i, Finset.mem_range.mpr hi⟩).2.2.1]
  have hp_notC : p ∉ C := by
    simp only [C, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
      not_exists]
    intro i hi hpeq; have := (hC_spec ⟨i, Finset.mem_range.mpr hi⟩).2.2.2; rw [hpeq] at this; omega
  have hC_card : C.card = st.forest j u := by
    have hinj : Function.Injective childOf := fun a b hab ↦ by
      have ha : (exploreRun L₀ seeds initLabel G).vertOf j (u ++ [a.1]) = some (childOf b) :=
        hab ▸ (hC_spec a).2.1
      have hu := (huniq _ (Finset.mem_sdiff.mp (hC_spec b).1).1).unique
        (y₁ := (j, u ++ [a.1])) (y₂ := (j, u ++ [b.1])) ha (hC_spec b).2.1
      exact Subtype.ext (by simpa using congrArg Prod.snd hu)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
  rw [← card_neighborFinset_eq_degree, hnbrs, Finset.card_insert_of_notMem hp_notC, hC_card,
    exploreForest_def]
end DeterministicBFS
end Papers.arxiv_2610_25391
