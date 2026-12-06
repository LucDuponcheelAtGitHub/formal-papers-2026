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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_02087.MultiScaleProtocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Scale Swap Regret Decomposition, Anytime Doubling Trick, and Tightness Lower Bound

This module formalizes the laziness reduction from swap regret to external regret, the multi-scale
bandit swap-regret decomposition of the Master Multi-Scale Algorithm, the horizon-free Doubling
Trick anytime guarantee, and the extensive-form combinatorial bandit swap-regret lower bound of
Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in
Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.dotProduct_le_sup'_of_mem_actionConvexHull`,
  `Papers.arxiv_2602_02087.sum_pmf_swap_mem_actionConvexHull`,
  `Papers.arxiv_2602_02087.sum_pmf_dotProduct_swap_le_sup'`,
  `Papers.arxiv_2602_02087.timeInvariant_swap_le_external`: extreme-point maximization on
  `actionConvexHull` and upper bound of swap reward by external comparator reward for
  time-invariant policies.
- `Papers.arxiv_2602_02087.multiScale_swapRegretFor_le`,
  `Papers.arxiv_2602_02087.multiScale_combSwapRegret_le`,
  `Papers.arxiv_2602_02087.multiScale_combSwapRegret_le_of_interval_bound`: decomposition of
  master swap regret into lazy interval external regrets plus $T / K$, and geometric aggregation of
  $O(H^{k-1} H^{2/3})$ interval external-regret bounds.
- `Papers.arxiv_2602_02087.doublingTrickStep`, `Papers.arxiv_2602_02087.doublingTrickLearner`,
  `Papers.arxiv_2602_02087.epochPaddedReward`,
  `Papers.arxiv_2602_02087.combSwapRegretFor_doublingTrickLearner_eq_sum`,
  `Papers.arxiv_2602_02087.combSwapRegret_doublingTrickLearner_le_sum`,
  `Papers.arxiv_2602_02087.doublingTrickRegretConst`,
  `Papers.arxiv_2602_02087.combSwapRegret_doublingTrickLearner_le_explicit`,
  `Papers.arxiv_2602_02087.doublingTrick_combSwapRegret_bound`: causal horizon-free Doubling
  Trick learner, epoch swap-regret subadditivity, and $O(T \log(d \log T) / \log T)$ anytime bound.
- `Papers.arxiv_2602_02087.combSwapRegret_lower_bound_prior`,
  `Papers.arxiv_2602_02087.combSwapRegret_lower_bound`: $\Omega(T / \log^6 T)$ combinatorial
  bandit swap-regret lower bounds for $T \le \exp(c d^{1/14})$ conditional on
  `ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis`.

## Source correspondence

- `3-multi-scale-algorithm.tex:19–24` & `appendix.tex:50–63`:
  `dotProduct_le_sup'_of_mem_actionConvexHull`, `sum_pmf_swap_mem_actionConvexHull`,
  `sum_pmf_dotProduct_swap_le_sup'`, `timeInvariant_swap_le_external`.
- `3-multi-scale-algorithm.tex:95–100` & `appendix.tex:74–158, 641–648, 956–963`:
  `multiScale_swapRegretFor_le`, `multiScale_combSwapRegret_le`,
  `multiScale_combSwapRegret_le_of_interval_bound`.
- `main_result.tex:17–21` & `appendix.tex:168–231`:
  `doublingTrickStep`, `doublingTrickLearner`, `epochPaddedReward`,
  `combSwapRegretFor_doublingTrickLearner_eq_sum`, `combSwapRegret_doublingTrickLearner_le_sum`,
  `doublingTrickRegretConst`, `combSwapRegret_doublingTrickLearner_le_explicit`,
  `doublingTrick_combSwapRegret_bound`.
- `main_result.tex:25–27` & `appendix.tex:30–45`:
  `combSwapRegret_lower_bound_prior`, `combSwapRegret_lower_bound`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_02087

/-! ### 1. Laziness Reduction for Time-Invariant Policies -/

/-- Any linear functional $V \mapsto X \cdot V$ on `actionConvexHull A` is maximized at one of the
generating actions in $A$. -/
theorem dotProduct_le_sup'_of_mem_actionConvexHull {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (X : Fin d → ℝ) {V : Fin d → ℝ} (hV : V ∈ actionConvexHull A) :
    dotProduct X V ≤ A.sup' hA (fun Mstar ↦ dotProduct X Mstar) := by
  let B := A.sup' hA (fun Mstar ↦ dotProduct X Mstar)
  have hconv : Convex ℝ {y : Fin d → ℝ | dotProduct X y ≤ B} := by
    intro u hu v hv a b ha hb hab
    change dotProduct X (a • u + b • v) ≤ B
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * dotProduct X u + b * dotProduct X v ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = B := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun M hM ↦ Finset.le_sup' (fun Mstar ↦ dotProduct X Mstar) hM)
    hconv (mem_actionConvexHull_iff.mp hV)

/-- For any distribution $p$ on $A$ and swap map $\varphi : A \to A$, the expected swapped vector
$\sum_{M \in A} p(M) \varphi(M)$ belongs to `actionConvexHull A`. -/
theorem sum_pmf_swap_mem_actionConvexHull {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) (φ : A → A) :
    ∑ M : A, (p M).toReal • (φ M).1 ∈ actionConvexHull A :=
  (convex_actionConvexHull A).sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg) p.sum_toReal_eq_one
    (fun M _ ↦ mem_actionConvexHull_of_mem (φ M).2)

/-- Single-vector laziness inequality: against a single reward vector $X$, the expected swapped
payoff under a fixed distribution $p$ never exceeds $\max_{M^* \in A} X \cdot M^*$. -/
theorem sum_pmf_dotProduct_swap_le_sup' {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (p : PMF A) (X : Fin d → ℝ) (φ : A → A) :
    ∑ M : A, (p M).toReal * dotProduct X (φ M).1 ≤
      A.sup' hA (fun Mstar ↦ dotProduct X Mstar) := by
  have hsum : ∑ M : A, (p M).toReal * dotProduct X (φ M).1 =
      dotProduct X (∑ M : A, (p M).toReal • (φ M).1) := by
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  rw [hsum]
  exact dotProduct_le_sup'_of_mem_actionConvexHull hA X (sum_pmf_swap_mem_actionConvexHull p φ)

/-- For a time-invariant policy $p \in \Delta(A)$ across horizon $T$, any reward sequence $R$, and
any swap transformation $\varphi : A \to A$, cumulative expected swapped reward is bounded above by
the cumulative reward of the best fixed action in $A$. -/
theorem timeInvariant_swap_le_external {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (p : PMF A) (R : Fin T → Fin d → ℝ) (φ : A → A) :
    ∑ t : Fin T, ∑ M : A, (p M).toReal * dotProduct (R t) (φ M).1 ≤
      A.sup' hA (fun Mstar ↦ ∑ t : Fin T, dotProduct (R t) Mstar) := by
  calc
    ∑ t : Fin T, ∑ M : A, (p M).toReal * dotProduct (R t) (φ M).1
      = ∑ t : Fin T, dotProduct (R t) (∑ M : A, (p M).toReal • (φ M).1) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl fun M _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    _ = dotProduct (∑ t : Fin T, R t) (∑ M : A, (p M).toReal • (φ M).1) := by rw [sum_dotProduct]
    _ ≤ A.sup' hA (fun Mstar ↦ dotProduct (∑ t : Fin T, R t) Mstar) :=
        dotProduct_le_sup'_of_mem_actionConvexHull hA (∑ t : Fin T, R t)
          (sum_pmf_swap_mem_actionConvexHull p φ)
    _ = A.sup' hA (fun Mstar ↦ ∑ t : Fin T, dotProduct (R t) Mstar) := by
        congr 1; ext Mstar; exact sum_dotProduct Finset.univ R Mstar

/-! ### 2. Multi-Scale Swap Regret Decomposition -/

private theorem sum_range_mul_fin {N H : ℕ} {β : Type*} [AddCommMonoid β]
    (hH : 1 ≤ H) (f : ℕ → β) :
    ∑ l ∈ Finset.range N, ∑ h : Fin H, f (l * H + h.1) =
      ∑ m ∈ Finset.range (N * H), f m := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun (p : ℕ × Fin H) _ ↦ p.1 * H + p.2.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨l, h⟩ hp
    rw [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_range]
    calc l * H + h.1 < l * H + H := Nat.add_lt_add_left h.2 (l * H)
      _ = (l + 1) * H := by ring
      _ ≤ N * H := Nat.mul_le_mul_right H hp.1
  · rintro ⟨l₁, h₁⟩ _ ⟨l₂, h₂⟩ _ heq
    dsimp only at heq
    have hdiv := congr_arg (· / H) heq
    rw [mul_comm l₁ H, Nat.mul_add_div hH, Nat.div_eq_of_lt h₁.2, add_zero,
      mul_comm l₂ H, Nat.mul_add_div hH, Nat.div_eq_of_lt h₂.2, add_zero] at hdiv
    subst hdiv
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel heq))
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨(m / H, ⟨m % H, Nat.mod_lt m hH⟩), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr hm), Finset.mem_univ _⟩
    · dsimp only; rw [mul_comm (m / H) H, Nat.div_add_mod]

private theorem compSum_scale_one_le {d T H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hH : 1 ≤ H) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    ∑ l ∈ Finset.range (numIntervals T H 1), ∑ h : Fin H,
        A.sup' hA (fun Mstar ↦ dotProduct (aggTrueReward T H 1 l h.1 R) Mstar) ≤ (T : ℝ) := by
  calc
    ∑ l ∈ Finset.range (numIntervals T H 1), ∑ h : Fin H,
        A.sup' hA (fun Mstar ↦ dotProduct (aggTrueReward T H 1 l h.1 R) Mstar)
      ≤ ∑ l ∈ Finset.range (numIntervals T H 1), ∑ h : Fin H,
          ∑ _t ∈ metaDayRounds T H 1 l h.1, (1 : ℝ) := by
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
        refine Finset.sup'_le hA _ fun Mstar hM ↦ ?_
        rw [dotProduct_aggTrueReward]
        exact Finset.sum_le_sum fun t _ ↦ hR.le_one t hM
    _ = ∑ _t : Fin T, (1 : ℝ) :=
        (sum_univ_eq_sum_metaDayRounds hH le_rfl (fun _ : Fin T ↦ (1 : ℝ))).symm
    _ = (T : ℝ) := by simp

private theorem compSum_succ_scale_eq {d T H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hH : 1 ≤ H) (j : ℕ) (R : Fin T → Fin d → ℝ) :
    ∑ l ∈ Finset.range (numIntervals T H (j + 2)), ∑ h : Fin H,
        A.sup' hA (fun Mstar ↦ dotProduct (aggTrueReward T H (j + 2) l h.1 R) Mstar) =
      ∑ m ∈ Finset.range (numIntervals T H (j + 1)),
        A.sup' hA (fun Mstar ↦
          ∑ h' : Fin H, dotProduct (aggTrueReward T H (j + 1) m h'.1 R) Mstar) := by
  have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
  let g : ℕ → ℝ := fun m ↦
    A.sup' hA (fun Mstar ↦ ∑ h' : Fin H, dotProduct (aggTrueReward T H (j + 1) m h'.1 R) Mstar)
  have hrew : ∀ (l : ℕ) (h : Fin H),
      A.sup' hA (fun Mstar ↦ dotProduct (aggTrueReward T H (j + 2) l h.1 R) Mstar) =
        g (l * H + h.1) := by
    intro l h; dsimp only [g]; congr 1; ext Mstar
    rw [aggTrueReward_succ_scale hH hj1 l h.1 R, sum_dotProduct]
  simp_rw [hrew]
  rw [sum_range_mul_fin hH g]
  symm
  refine Finset.sum_subset (Finset.range_mono (numIntervals_le_succ_mul hH)) ?_
  intro m _ hm_not
  rw [Finset.mem_range, not_lt] at hm_not
  have hzero : ∀ h' : Fin H, aggTrueReward T H (j + 1) m h'.1 R = 0 := fun h' ↦
    aggTrueReward_eq_zero_of_numIntervals_le hH hj1 h'.2 hm_not R
  simp [hzero, Finset.sup'_const]

private theorem sum_filter_lt_pred_eq_sum_fin {K : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Fin K → β) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K), f k =
      ∑ j : Fin (K - 1), f ⟨j.1, by have := j.2; omega⟩ := by
  symm
  refine Finset.sum_bij (fun (j : Fin (K - 1)) _ ↦ (⟨j.1, by have := j.2; omega⟩ : Fin K))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
  · intro j₁ _ j₂ _ heq; injection heq with hval; exact Fin.ext hval
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Swap-regret decomposition for the Master Multi-Scale Algorithm against any fixed swap map
$\varphi : A \to A$: expected swap regret is bounded by $\frac{1}{K}$ times the sum of external
regrets of all lazy interval learners at scales $1, \dots, K - 1$, plus $\frac{T}{K}$. -/
theorem multiScale_swapRegretFor_le {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (φ : A → A) :
    combSwapRegretFor (multiScaleMasterLearner T K H hK hH scaleAlg) R φ ≤
      (K : ℝ)⁻¹ *
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
          ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
            lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) +
      (T : ℝ) / (K : ℝ) := by
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  let μ := banditTrajectoryPMF master R
  let compSum : ℕ → ℝ := fun s ↦
    ∑ l ∈ Finset.range (numIntervals T H s), ∑ h : Fin H,
      A.sup' hA (fun Mstar ↦ dotProduct (aggTrueReward T H s l h.1 R) Mstar)
  let learnSum : Fin K → ℝ := fun k ↦
    ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
      ∑ ω : Fin T → A, (μ ω).toReal *
        ∑ h : Fin H, ∑ M : A,
          (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1
  let scaleTerm : Fin K → ℝ := fun k ↦
    ∑ ω : Fin T → A, (μ ω).toReal *
      ∑ t : Fin T, ∑ M : A,
        (scaleMetaDayPolicy K H hK hH scaleAlg R k
          (t.1 / H ^ (k.1 + 1))
          ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
            mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) t.1⟩
          ω M).toReal *
        (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1)
  have hstep1 : combSwapRegretFor master R φ = (K : ℝ)⁻¹ * ∑ k : Fin K, scaleTerm k := by
    rw [combSwapRegretFor_def]
    calc
      ∑ ω : Fin T → A, (μ ω).toReal *
          ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1)
        = ∑ t : Fin T, ∑ ω : Fin T → A, (μ ω).toReal *
            (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ t : Fin T, ∑ ω : Fin T → A, (μ ω).toReal *
            ∑ M : A, (banditStepKernel master R t (takePrefix t ω) M).toReal *
              (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1) :=
          Finset.sum_congr rfl fun t _ ↦ expect_bandit_cond_step master R t
            (fun _ M ↦ dotProduct (R t) (φ M).1 - dotProduct (R t) M.1)
      _ = ∑ ω : Fin T → A, ∑ t : Fin T, (μ ω).toReal *
            ∑ M : A, ((K : ℝ)⁻¹ * ∑ k : Fin K,
              (scaleMetaDayPolicy K H hK hH scaleAlg R k (t.1 / H ^ (k.1 + 1))
                ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
                  mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) t.1⟩ ω M).toReal) *
              (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun M _ ↦ ?_
          dsimp only [master]
          rw [banditStepKernel_multiScaleMasterLearner_eq K H hK hH scaleAlg R,
            toReal_uniformMixturePMF_apply]
      _ = (K : ℝ)⁻¹ * ∑ k : Fin K, scaleTerm k := by
          dsimp only [scaleTerm]
          conv_rhs =>
            rw [Finset.mul_sum]
            arg 2; ext k
            rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have hswap :
              ∑ t : Fin T, (μ ω).toReal *
                ∑ M : A, ((K : ℝ)⁻¹ * ∑ k : Fin K,
                  (scaleMetaDayPolicy K H hK hH scaleAlg R k (t.1 / H ^ (k.1 + 1))
                    ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
                      mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) t.1⟩ ω M).toReal) *
                  (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1) =
              ∑ t : Fin T, ∑ k : Fin K,
                (K : ℝ)⁻¹ * ((μ ω).toReal * ∑ M : A,
                  (scaleMetaDayPolicy K H hK hH scaleAlg R k (t.1 / H ^ (k.1 + 1))
                    ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
                      mod_div_lt_base hH (Nat.succ_le_succ (Nat.zero_le k.1)) t.1⟩ ω M).toReal *
                  (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
            ring
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum]
  have hstep23 : ∀ k : Fin K, scaleTerm k ≤ compSum (k.1 + 1) - learnSum k := by
    intro k
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_le_succ (Nat.zero_le k.1)
    have hpart : ∀ ω : Fin T → A,
        ∑ t : Fin T, ∑ M : A,
          (scaleMetaDayPolicy K H hK hH scaleAlg R k (t.1 / H ^ (k.1 + 1))
            ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1, mod_div_lt_base hH hk1 t.1⟩ ω M).toReal *
          (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1) =
        ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)), ∑ h : Fin H,
          ∑ M : A, (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
            (dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) (φ M).1 -
              dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) := by
      intro ω
      rw [sum_univ_eq_sum_metaDayRounds hH hk1]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      have ht_eq : ∀ t ∈ metaDayRounds T H (k.1 + 1) l h.1,
          ∑ M : A,
            (scaleMetaDayPolicy K H hK hH scaleAlg R k (t.1 / H ^ (k.1 + 1))
              ⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1, mod_div_lt_base hH hk1 t.1⟩ ω M).toReal *
            (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1) =
          ∑ M : A, (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
            (dotProduct (R t) (φ M).1 - dotProduct (R t) M.1) := by
        intro t ht
        have hmem := (mem_metaDayRounds_iff_eq hH hk1 h.2).mp ht
        rw [hmem.1.symm, show (⟨(t.1 % H ^ (k.1 + 1)) / H ^ k.1,
          mod_div_lt_base hH hk1 t.1⟩ : Fin H) = h from Fin.ext hmem.2.symm]
      rw [Finset.sum_congr rfl ht_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← dotProduct_aggTrueReward,
        ← dotProduct_aggTrueReward]
    dsimp only [scaleTerm]
    simp_rw [hpart]
    calc
      ∑ ω : Fin T → A, (μ ω).toReal *
          ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)), ∑ h : Fin H,
            ∑ M : A, (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
              (dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) (φ M).1 -
                dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1)
        ≤ ∑ ω : Fin T → A, (μ ω).toReal *
            ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)), ∑ h : Fin H,
              (A.sup' hA (fun Mstar ↦
                  dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) -
                ∑ M : A, (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
                  dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) := by
          refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          gcongr
          exact sum_pmf_dotProduct_swap_le_sup' hA
            (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω)
            (aggTrueReward T H (k.1 + 1) l h.1 R) φ
      _ = compSum (k.1 + 1) - learnSum k := by
          simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
          · simp only [learnSum, Finset.mul_sum]; exact Finset.sum_comm
  have hlearn_nonneg : ∀ k : Fin K, 0 ≤ learnSum k := fun k ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun M _ ↦
        mul_nonneg ENNReal.toReal_nonneg (dotProduct_aggTrueReward_bounds hR M.2).1
  have hcomp_split :
      ∑ k : Fin K, compSum (k.1 + 1) =
        (∑ j : Fin (K - 1), compSum (j.1 + 2)) + compSum 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ compSum (i + 1)),
      Fin.sum_univ_eq_sum_range (fun i ↦ compSum (i + 2))]
    conv_lhs => rw [(Nat.sub_add_cancel hK).symm]
    exact Finset.sum_range_succ' (fun i ↦ compSum (i + 1)) (K - 1)
  have hlearn_drop :
      ∑ j : Fin (K - 1), learnSum ⟨j.1, by have := j.2; omega⟩ ≤ ∑ k : Fin K, learnSum k := by
    rw [← sum_filter_lt_pred_eq_sum_fin learnSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ ↦ hlearn_nonneg k
  have hreg_eq :
      (∑ j : Fin (K - 1), compSum (j.1 + 2)) -
          (∑ j : Fin (K - 1), learnSum ⟨j.1, by have := j.2; omega⟩) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
          ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
            lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R := by
    rw [← Finset.sum_sub_distrib, sum_filter_lt_pred_eq_sum_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [compSum, learnSum]
    rw [compSum_succ_scale_eq hA hH j.1 R, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [lazyIntervalExternalRegret_def]
  have hsum_bound :
      ∑ k : Fin K, scaleTerm k ≤
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
          ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
            lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) + (T : ℝ) := by
    calc
      ∑ k : Fin K, scaleTerm k
        ≤ ∑ k : Fin K, (compSum (k.1 + 1) - learnSum k) := Finset.sum_le_sum fun k _ ↦ hstep23 k
      _ = (∑ k : Fin K, compSum (k.1 + 1)) - ∑ k : Fin K, learnSum k :=
          Finset.sum_sub_distrib _ _
      _ ≤ ((∑ j : Fin (K - 1), compSum (j.1 + 2)) + compSum 1) -
            ∑ j : Fin (K - 1), learnSum ⟨j.1, by have := j.2; omega⟩ := by
          rw [hcomp_split]; linarith [hlearn_drop]
      _ = ((∑ j : Fin (K - 1), compSum (j.1 + 2)) -
            ∑ j : Fin (K - 1), learnSum ⟨j.1, by have := j.2; omega⟩) + compSum 1 := by ring
      _ ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
            ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
              lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) + (T : ℝ) := by
          rw [hreg_eq]; gcongr; exact compSum_scale_one_le hA hH hR
  rw [hstep1]
  calc
    (K : ℝ)⁻¹ * ∑ k : Fin K, scaleTerm k
      ≤ (K : ℝ)⁻¹ *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
            ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
              lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) + (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr (Nat.cast_nonneg K))
    _ = (K : ℝ)⁻¹ *
          (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
            ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
              lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) +
        (T : ℝ) / (K : ℝ) := by ring

/-- Worst-case swap-regret decomposition for the Master Multi-Scale Algorithm across all swap
functions $\varphi : A \to A$. -/
theorem multiScale_combSwapRegret_le {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    combSwapRegret hA (multiScaleMasterLearner T K H hK hH scaleAlg) R ≤
      (K : ℝ)⁻¹ *
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
          ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
            lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) +
      (T : ℝ) / (K : ℝ) :=
  (combSwapRegret_le_iff hA _ R).mpr (multiScale_swapRegretFor_le hA hK hH scaleAlg hR)

private theorem mul_geom_sum_le_two_mul_pow {H : ℕ} (hH2 : 2 ≤ H) (m : ℕ) :
    (H : ℝ) * ∑ j ∈ Finset.range m, (H : ℝ) ^ j ≤ 2 * (H : ℝ) ^ m := by
  have hHcast : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hpow_nonneg : (0 : ℝ) ≤ (H : ℝ) ^ m := by positivity
    nlinarith

private theorem sum_two_pow_range_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ n := by
  have h := mul_geom_sum_le_two_mul_pow (by decide : 2 ≤ 2) n
  norm_num at h
  linarith

/-- Geometric aggregation of uniform per-interval external-regret bounds
$g H^{k-1} H^{2/3}$ across scales $1, \dots, K - 1$ for $H \ge 2$. -/
theorem multiScale_combSwapRegret_le_of_interval_bound {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H) (hH2 : 2 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) {g : ℝ} (hg : 0 ≤ g)
    (hInt : ∀ (k : Fin K), k.1 + 1 < K → ∀ l < numIntervals T H (k.1 + 1),
      lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R ≤
        g * ((H : ℝ) ^ k.1) * ((H : ℝ) ^ ((2 : ℝ) / 3))) :
    combSwapRegret hA (multiScaleMasterLearner T K H hK hH scaleAlg) R ≤
      (T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
        2 * g * ((H : ℝ) ^ (K - 1)) / ((K : ℝ) * ((H : ℝ) ^ ((1 : ℝ) / 3))) +
        (T : ℝ) / (K : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hH13_pos : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hHpos _
  have hH23_eq : (H : ℝ) ^ ((2 : ℝ) / 3) = (H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [eq_div_iff hH13_pos.ne', ← Real.rpow_add hHpos]; norm_num
  have hper_k : ∀ j : Fin (K - 1),
      ∑ l ∈ Finset.range (numIntervals T H (j.1 + 1)),
        lazyIntervalExternalRegret hA T K H hK hH scaleAlg
          ⟨j.1, by have := j.2; omega⟩ l R ≤
      (T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
        g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro j
    have hjlt : j.1 + 1 < K := by have := j.2; omega
    have hnonneg : 0 ≤ g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3)) := by positivity
    calc
      ∑ l ∈ Finset.range (numIntervals T H (j.1 + 1)),
          lazyIntervalExternalRegret hA T K H hK hH scaleAlg ⟨j.1, by omega⟩ l R
        ≤ ∑ _l ∈ Finset.range (numIntervals T H (j.1 + 1)),
            (g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3))) :=
          Finset.sum_le_sum fun l hl ↦ hInt ⟨j.1, by omega⟩ hjlt l (Finset.mem_range.mp hl)
      _ = (numIntervals T H (j.1 + 1) : ℝ) *
            (g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3))) := by simp
      _ ≤ ((T : ℝ) / ((H : ℝ) ^ (j.1 + 1)) + 1) *
            (g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_right (cast_numIntervals_le hH) hnonneg
      _ = (T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
            g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3)) := by
          have hHj_ne : ((H : ℝ) ^ j.1) ≠ 0 := pow_ne_zero j.1 hHpos.ne'
          rw [hH23_eq, pow_succ]
          field_simp [hHpos.ne', hH13_pos.ne', hHj_ne]
  have hsum_k :
      (K : ℝ)⁻¹ *
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 + 1 < K),
          ∑ l ∈ Finset.range (numIntervals T H (k.1 + 1)),
            lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R) ≤
      (T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
        2 * g * ((H : ℝ) ^ (K - 1)) / ((K : ℝ) * ((H : ℝ) ^ ((1 : ℝ) / 3))) := by
    rw [sum_filter_lt_pred_eq_sum_fin]
    calc
      (K : ℝ)⁻¹ *
          ∑ j : Fin (K - 1),
            ∑ l ∈ Finset.range (numIntervals T H (j.1 + 1)),
              lazyIntervalExternalRegret hA T K H hK hH scaleAlg
                ⟨j.1, by have := j.2; omega⟩ l R
        ≤ (K : ℝ)⁻¹ *
            ∑ j : Fin (K - 1),
              ((T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
                g * ((H : ℝ) ^ j.1) * ((H : ℝ) ^ ((2 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hper_k j)
            (inv_nonneg.mpr hKpos.le)
      _ = ((K - 1 : ℕ) : ℝ) / (K : ℝ) * ((T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3))) +
            g * ((H : ℝ) * ∑ j ∈ Finset.range (K - 1), (H : ℝ) ^ j) /
              ((K : ℝ) * ((H : ℝ) ^ ((1 : ℝ) / 3))) := by
          rw [Fin.sum_univ_eq_sum_range
            (fun x ↦ (T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
              g * ((H : ℝ) ^ x) * ((H : ℝ) ^ ((2 : ℝ) / 3))),
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_add, hH23_eq]
          congr 1
          · ring
          · simp_rw [mul_assoc, ← Finset.mul_sum]
            have hinner :
                ∑ x ∈ Finset.range (K - 1),
                  (H : ℝ) ^ x * ((H : ℝ) / (H : ℝ) ^ ((1 : ℝ) / 3)) =
                  ((H : ℝ) * ∑ x ∈ Finset.range (K - 1), (H : ℝ) ^ x) /
                    (H : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [Finset.mul_sum, Finset.sum_div]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
            rw [hinner]
            field_simp [hKpos.ne', hH13_pos.ne']
      _ ≤ 1 * ((T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3))) +
            g * (2 * (H : ℝ) ^ (K - 1)) / ((K : ℝ) * ((H : ℝ) ^ ((1 : ℝ) / 3))) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hKpos]; exact_mod_cast Nat.sub_le K 1
          · refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_geom_sum_le_two_mul_pow hH2 (K - 1)) hg
      _ = (T : ℝ) * g / ((H : ℝ) ^ ((1 : ℝ) / 3)) +
            2 * g * ((H : ℝ) ^ (K - 1)) / ((K : ℝ) * ((H : ℝ) ^ ((1 : ℝ) / 3))) := by ring
  exact (multiScale_combSwapRegret_le hA hK hH scaleAlg hR).trans (by linarith)

/-! ### 3. Horizon-Free Doubling Trick and Anytime Swap Regret Bound -/

/-- Horizon-free causal step of the Doubling Trick: round `t` (0-indexed) belongs to dyadic epoch
$i = \lfloor \log_2(t + 1) \rfloor$ covering rounds $[2^i - 1, 2^{i+1} - 1)$ of length $2^i$, and
evaluates `algFam (2 ^ i)` solely on the intra-epoch history since round $2^i - 1$. -/
@[nolint defsWithUnderscore]
def doublingTrickStep {d : ℕ} {A : Finset (Fin d → ℝ)}
    (algFam : (N : ℕ) → BanditLearner A N)
    (t : ℕ) (histA : Fin t → A) (histR : Fin t → ℝ) : PMF A :=
  algFam (2 ^ Nat.log 2 (t + 1))
    ⟨(t + 1) - 2 ^ Nat.log 2 (t + 1), by
      have hhi : t + 1 < 2 ^ Nat.log 2 (t + 1) * 2 := by
        rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t + 1)
      omega⟩
    (fun s ↦ histA ⟨(2 ^ Nat.log 2 (t + 1) - 1) + s.1, by
      have hlo : 2 ^ Nat.log 2 (t + 1) ≤ t + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
      have hpos : 1 ≤ 2 ^ Nat.log 2 (t + 1) := Nat.one_le_pow _ 2 (by decide)
      have hs : s.1 < (t + 1) - 2 ^ Nat.log 2 (t + 1) := s.2
      omega⟩)
    (fun s ↦ histR ⟨(2 ^ Nat.log 2 (t + 1) - 1) + s.1, by
      have hlo : 2 ^ Nat.log 2 (t + 1) ≤ t + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
      have hpos : 1 ≤ 2 ^ Nat.log 2 (t + 1) := Nat.one_le_pow _ 2 (by decide)
      have hs : s.1 < (t + 1) - 2 ^ Nat.log 2 (t + 1) := s.2
      omega⟩)

theorem doublingTrickStep_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (algFam : (N : ℕ) → BanditLearner A N)
    (t : ℕ) (histA : Fin t → A) (histR : Fin t → ℝ) :
    doublingTrickStep algFam t histA histR =
      algFam (2 ^ Nat.log 2 (t + 1))
        ⟨(t + 1) - 2 ^ Nat.log 2 (t + 1), by
          have hhi : t + 1 < 2 ^ Nat.log 2 (t + 1) * 2 := by
            rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t + 1)
          omega⟩
        (fun s ↦ histA ⟨(2 ^ Nat.log 2 (t + 1) - 1) + s.1, by
          have hlo : 2 ^ Nat.log 2 (t + 1) ≤ t + 1 :=
            Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
          have hpos : 1 ≤ 2 ^ Nat.log 2 (t + 1) := Nat.one_le_pow _ 2 (by decide)
          have hs : s.1 < (t + 1) - 2 ^ Nat.log 2 (t + 1) := s.2
          omega⟩)
        (fun s ↦ histR ⟨(2 ^ Nat.log 2 (t + 1) - 1) + s.1, by
          have hlo : 2 ^ Nat.log 2 (t + 1) ≤ t + 1 :=
            Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
          have hpos : 1 ≤ 2 ^ Nat.log 2 (t + 1) := Nat.one_le_pow _ 2 (by decide)
          have hs : s.1 < (t + 1) - 2 ^ Nat.log 2 (t + 1) := s.2
          omega⟩) := by rfl

/-- Horizon-$T$ restriction of the horizon-free `doublingTrickStep` anytime bandit learner. -/
@[nolint defsWithUnderscore]
def doublingTrickLearner {d : ℕ} {A : Finset (Fin d → ℝ)}
    (algFam : (N : ℕ) → BanditLearner A N) (T : ℕ) : BanditLearner A T :=
  fun t histA histR ↦ doublingTrickStep algFam t.1 histA histR

theorem doublingTrickLearner_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (algFam : (N : ℕ) → BanditLearner A N) (T : ℕ) :
    doublingTrickLearner algFam T =
      fun t histA histR ↦ doublingTrickStep algFam t.1 histA histR := by rfl

@[simp]
theorem doublingTrickLearner_apply {d : ℕ} {A : Finset (Fin d → ℝ)}
    (algFam : (N : ℕ) → BanditLearner A N) (T : ℕ)
    (t : Fin T) (histA : Fin t → A) (histR : Fin t → ℝ) :
    doublingTrickLearner algFam T t histA histR =
      doublingTrickStep algFam t.1 histA histR := by rfl

/-- Reward sequence for dyadic epoch $i$ of length $2^i$, equal to $R_{(2^i - 1) + s}$ before
horizon $T$ and padded with $0$ after $T$. -/
@[nolint defsWithUnderscore]
def epochPaddedReward {d T : ℕ} (R : Fin T → Fin d → ℝ) (i : ℕ) : Fin (2 ^ i) → Fin d → ℝ :=
  fun s ↦ if h : (2 ^ i - 1) + s.1 < T then R ⟨(2 ^ i - 1) + s.1, h⟩ else 0

theorem epochPaddedReward_def {d T : ℕ} (R : Fin T → Fin d → ℝ) (i : ℕ) :
    epochPaddedReward R i =
      fun s ↦ if h : (2 ^ i - 1) + s.1 < T then R ⟨(2 ^ i - 1) + s.1, h⟩ else 0 := by rfl

@[simp]
theorem epochPaddedReward_apply {d T : ℕ} (R : Fin T → Fin d → ℝ) (i : ℕ) (s : Fin (2 ^ i)) :
    epochPaddedReward R i s =
      if h : (2 ^ i - 1) + s.1 < T then R ⟨(2 ^ i - 1) + s.1, h⟩ else 0 := by rfl

/-- Zero-padding in `epochPaddedReward` preserves `IsValidRewardSeq A`. -/
theorem isValidRewardSeq_epochPaddedReward {d T : ℕ} {A : Finset (Fin d → ℝ)}
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (i : ℕ) :
    IsValidRewardSeq A (epochPaddedReward R i) := by
  rw [isValidRewardSeq_iff] at hR ⊢
  intro s M hM
  rw [epochPaddedReward_apply]
  split_ifs with h
  · exact hR ⟨(2 ^ i - 1) + s.1, h⟩ M hM
  · simp

private def finConsEquiv' (N : ℕ) (α : Type*) : (α × (Fin N → α)) ≃ (Fin (N + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by ext <;> simp
  right_inv ω := Fin.cons_self_tail ω

private theorem sum_fin_succ_traj' {N : ℕ} {α : Type*} [Fintype α] (F : (Fin (N + 1) → α) → ℝ) :
    ∑ ω : Fin (N + 1) → α, F ω =
      ∑ a₀ : α, ∑ ω' : Fin N → α, F (Fin.cons (α := fun _ ↦ α) a₀ ω') := by
  rw [← Equiv.sum_comp (finConsEquiv' N α), Fintype.sum_prod_type]; rfl

private theorem sum_causalTrajectoryPMF_prefix {M : ℕ} {α : Type*} [Fintype α] :
    ∀ {N : ℕ} (hMN : M ≤ N)
      (kernel₁ : (t : Fin N) → (Fin t → α) → PMF α)
      (kernel₂ : (t : Fin M) → (Fin t → α) → PMF α),
      (∀ (t : Fin M) (hist : Fin t → α),
        kernel₁ ⟨t.1, lt_of_lt_of_le t.2 hMN⟩ hist = kernel₂ t hist) →
      ∀ (F : (Fin M → α) → ℝ),
        ∑ ω : Fin N → α,
          (ProbabilityTheory.causalTrajectoryPMF kernel₁ ω).toReal *
            F (fun s : Fin M ↦ ω ⟨s.1, lt_of_lt_of_le s.2 hMN⟩) =
        ∑ η : Fin M → α, (ProbabilityTheory.causalTrajectoryPMF kernel₂ η).toReal * F η := by
  induction M with
  | zero =>
    intro N _ kernel₁ kernel₂ _ F
    have hconst₁ : ∀ ω : Fin N → α,
        (fun s : Fin 0 ↦ ω ⟨s.1, lt_of_lt_of_le s.2 (Nat.zero_le N)⟩) = Fin.elim0 := by
      intro ω; ext s; exact Fin.elim0 s
    have hconst₂ : ∀ η : Fin 0 → α,
        (ProbabilityTheory.causalTrajectoryPMF kernel₂ η).toReal * F η =
          (ProbabilityTheory.causalTrajectoryPMF kernel₂ η).toReal * F Fin.elim0 := by
      intro η; congr 2; ext s; exact Fin.elim0 s
    simp_rw [hconst₁, hconst₂, ← Finset.sum_mul, PMF.sum_toReal_eq_one]
  | succ M ih =>
    intro N hMN kernel₁ kernel₂ hagree F
    cases N with
    | zero => omega
    | succ N' =>
      have hMN' : M ≤ N' := Nat.le_of_succ_le_succ hMN
      rw [sum_fin_succ_traj', sum_fin_succ_traj']
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      simp_rw [causalTrajectoryPMF_toReal_cons, mul_assoc, ← Finset.mul_sum]
      rw [show kernel₁ 0 Fin.elim0 = kernel₂ 0 Fin.elim0 by simpa [Fin.elim0] using hagree 0 _]
      congr 1
      have hslice : ∀ ω' : Fin N' → α,
          (fun s : Fin (M + 1) ↦
            (Fin.cons (α := fun _ ↦ α) a₀ ω') ⟨s.1, lt_of_lt_of_le s.2 hMN⟩) =
          Fin.cons (α := fun _ ↦ α) a₀
            (fun u : Fin M ↦ ω' ⟨u.1, lt_of_lt_of_le u.2 hMN'⟩) := by
        intro ω'; ext s; exact Fin.cases rfl (fun _ ↦ rfl) s
      simp_rw [hslice]
      exact ih hMN' (fun t hist ↦ kernel₁ t.succ (Fin.cons a₀ hist))
        (fun t hist ↦ kernel₂ t.succ (Fin.cons a₀ hist))
        (fun t hist ↦ hagree t.succ (Fin.cons a₀ hist)) (fun η' ↦ F (Fin.cons a₀ η'))

private theorem sum_causalTrajectoryPMF_slice {B M : ℕ} {α : Type*} [Fintype α] :
    ∀ {N : ℕ} (hBMN : B + M ≤ N)
      (kernel₁ : (t : Fin N) → (Fin t → α) → PMF α)
      (kernel₂ : (s : Fin M) → (Fin s → α) → PMF α),
      (∀ (t : Fin N) (s : Fin M) (ht : t.1 = B + s.1) (hist : Fin t.1 → α),
        kernel₁ t hist =
          kernel₂ s (fun u : Fin s.1 ↦ hist ⟨B + u.1, by have := u.2; omega⟩)) →
      ∀ (F : (Fin M → α) → ℝ),
        ∑ ω : Fin N → α,
          (ProbabilityTheory.causalTrajectoryPMF kernel₁ ω).toReal *
            F (fun s : Fin M ↦ ω ⟨B + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 B) hBMN⟩) =
        ∑ η : Fin M → α, (ProbabilityTheory.causalTrajectoryPMF kernel₂ η).toReal * F η := by
  induction B with
  | zero =>
    intro N hBMN kernel₁ kernel₂ hagree F
    have hMN : M ≤ N := by omega
    simpa [Nat.zero_add] using sum_causalTrajectoryPMF_prefix hMN kernel₁ kernel₂
      (fun s hist ↦ by
        simpa [Nat.zero_add] using hagree ⟨s.1, lt_of_lt_of_le s.2 hMN⟩ s (by simp) hist) F
  | succ B ih =>
    intro N hBMN kernel₁ kernel₂ hagree F
    cases N with
    | zero => omega
    | succ N' =>
      have hBMN' : B + M ≤ N' := by omega
      rw [sum_fin_succ_traj']
      simp_rw [causalTrajectoryPMF_toReal_cons, mul_assoc, ← Finset.mul_sum]
      have hinner : ∀ a₀ : α,
          ∑ ω' : Fin N' → α,
            (ProbabilityTheory.causalTrajectoryPMF
              (fun t hist ↦ kernel₁ t.succ (Fin.cons a₀ hist)) ω').toReal *
              F (fun s : Fin M ↦
                (Fin.cons (α := fun _ ↦ α) a₀ ω')
                  ⟨(B + 1) + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 (B + 1)) hBMN⟩) =
          ∑ η : Fin M → α, (ProbabilityTheory.causalTrajectoryPMF kernel₂ η).toReal * F η := by
        intro a₀
        have hshift : ∀ ω' : Fin N' → α,
            (fun s : Fin M ↦
              (Fin.cons (α := fun _ ↦ α) a₀ ω')
                ⟨(B + 1) + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 (B + 1)) hBMN⟩) =
            (fun s : Fin M ↦
              ω' ⟨B + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 B) hBMN'⟩) := by
          intro ω'; ext s
          have hidx : (⟨(B + 1) + s.1,
              lt_of_lt_of_le (Nat.add_lt_add_left s.2 (B + 1)) hBMN⟩ : Fin (N' + 1)) =
            (⟨B + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 B) hBMN'⟩ : Fin N').succ := by
            ext; dsimp; omega
          rw [hidx, Fin.cons_succ]
        simp_rw [hshift]
        refine ih hBMN' (fun t hist ↦ kernel₁ t.succ (Fin.cons a₀ hist)) kernel₂
          (fun t s ht hist ↦ ?_) F
        rw [hagree t.succ s (by dsimp; omega) (Fin.cons a₀ hist)]
        congr 1; ext u
        have huv : (⟨(B + 1) + u.1, by have := u.2; omega⟩ : Fin (t.1 + 1)) =
            (⟨B + u.1, by have := u.2; omega⟩ : Fin t.1).succ := by ext; dsimp; omega
        rw [huv, Fin.cons_succ]
      simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private theorem nat_log_two_add_eq (i s : ℕ) (hs : s < 2 ^ i) :
    Nat.log 2 (2 ^ i + s) = i := by
  have hpos : 0 < 2 ^ i + s := by have := Nat.one_le_pow i 2 (by decide); omega
  apply le_antisymm
  · refine Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ?_)
    rw [pow_succ]; omega
  · exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (Nat.le_add_right _ _)

private theorem doublingTrickStep_eq_of_epoch {d : ℕ} {A : Finset (Fin d → ℝ)}
    (algFam : (N : ℕ) → BanditLearner A N) {t i : ℕ} (s : Fin (2 ^ i))
    (ht : t = (2 ^ i - 1) + s.1) (histA : Fin t → A) (histR : Fin t → ℝ) :
    doublingTrickStep algFam t histA histR =
      algFam (2 ^ i) s
        (fun u : Fin s.1 ↦ histA ⟨(2 ^ i - 1) + u.1, by have := u.2; omega⟩)
        (fun u : Fin s.1 ↦ histR ⟨(2 ^ i - 1) + u.1, by have := u.2; omega⟩) := by
  have hpow_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have ht1 : t + 1 = 2 ^ i + s.1 := by omega
  have hlog : Nat.log 2 (t + 1) = i := ht1 ▸ nat_log_two_add_eq i s.1 s.2
  have hoff : (t + 1) - 2 ^ i = s.1 := by omega
  rw [doublingTrickStep_def]
  generalize_proofs hp1 hp2 hp3
  revert hp1 hp2 hp3
  rw [hlog]
  intro hp1 hp2 hp3
  have hs_fin : (⟨(t + 1) - 2 ^ i, hp1⟩ : Fin (2 ^ i)) = s := Fin.ext hoff
  revert hp2 hp3
  rw [hs_fin]
  intro _ _; rfl

/-- Exact epoch-by-epoch decomposition of `combSwapRegretFor` under `doublingTrickLearner`. -/
theorem combSwapRegretFor_doublingTrickLearner_eq_sum {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (hT : 1 ≤ T) (algFam : (N : ℕ) → BanditLearner A N)
    (R : Fin T → Fin d → ℝ) (φ : A → A) :
    combSwapRegretFor (doublingTrickLearner algFam T) R φ =
      ∑ i ∈ Finset.range (Nat.log 2 T + 1),
        combSwapRegretFor (algFam (2 ^ i)) (epochPaddedReward R i) φ := by
  let epochLen : ℕ → ℕ := fun i ↦ min (2 ^ i) (T - (2 ^ i - 1))
  have hepoch_lt : ∀ (i : Fin (Nat.log 2 T + 1)) (s : Fin (epochLen i.1)),
      (2 ^ i.1 - 1) + s.1 < T := by
    intro i s
    have hpow_le : 2 ^ i.1 ≤ T :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (Nat.le_of_lt_succ i.2)
    have hpos : 1 ≤ 2 ^ i.1 := Nat.one_le_pow i.1 2 (by decide)
    have hs : s.1 < T - (2 ^ i.1 - 1) := lt_of_lt_of_le s.2 (min_le_right _ _)
    omega
  have hpart : ∀ (f : Fin T → ℝ),
      ∑ t : Fin T, f t =
        ∑ i : Fin (Nat.log 2 T + 1),
          ∑ s : Fin (epochLen i.1), f ⟨(2 ^ i.1 - 1) + s.1, hepoch_lt i s⟩ := by
    intro f
    symm
    have hsig :
        (∑ i : Fin (Nat.log 2 T + 1),
          ∑ s : Fin (epochLen i.1), f ⟨(2 ^ i.1 - 1) + s.1, hepoch_lt i s⟩) =
        ∑ p : (i : Fin (Nat.log 2 T + 1)) × Fin (epochLen i.1),
          f ⟨(2 ^ p.1.1 - 1) + p.2.1, hepoch_lt p.1 p.2⟩ :=
      (Fintype.sum_sigma (f := fun (p : (i : Fin (Nat.log 2 T + 1)) × Fin (epochLen i.1)) ↦
        f ⟨(2 ^ p.1.1 - 1) + p.2.1, hepoch_lt p.1 p.2⟩)).symm
    rw [hsig]
    change ∑ p ∈ (Finset.univ : Finset ((i : Fin (Nat.log 2 T + 1)) × Fin (epochLen i.1))),
        f ⟨(2 ^ p.1.1 - 1) + p.2.1, hepoch_lt p.1 p.2⟩ =
      ∑ t ∈ (Finset.univ : Finset (Fin T)), f t
    refine Finset.sum_bij
      (fun p _ ↦ (⟨(2 ^ p.1.1 - 1) + p.2.1, hepoch_lt p.1 p.2⟩ : Fin T))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i₁, s₁⟩ _ ⟨i₂, s₂⟩ _ heq
      have hval : (2 ^ i₁.1 - 1) + s₁.1 = (2 ^ i₂.1 - 1) + s₂.1 := Fin.mk.inj heq
      have hs₁ : s₁.1 < 2 ^ i₁.1 := lt_of_lt_of_le s₁.2 (min_le_left _ _)
      have hs₂ : s₂.1 < 2 ^ i₂.1 := lt_of_lt_of_le s₂.2 (min_le_left _ _)
      have hpos₁ : 1 ≤ 2 ^ i₁.1 := Nat.one_le_pow i₁.1 2 (by decide)
      have hpos₂ : 1 ≤ 2 ^ i₂.1 := Nat.one_le_pow i₂.1 2 (by decide)
      have hadd : 2 ^ i₁.1 + s₁.1 = 2 ^ i₂.1 + s₂.1 := by omega
      have hi_val : i₁.1 = i₂.1 := by
        have hlog := congr_arg (Nat.log 2) hadd
        rwa [nat_log_two_add_eq i₁.1 s₁.1 hs₁, nat_log_two_add_eq i₂.1 s₂.1 hs₂] at hlog
      have hi_eq : i₁ = i₂ := Fin.ext hi_val
      subst hi_eq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hadd)))
    · intro t _
      let i_val := Nat.log 2 (t.1 + 1)
      have hi_lt : i_val < Nat.log 2 T + 1 := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
      have hlo : 2 ^ i_val ≤ t.1 + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero t.1)
      have hhi : t.1 + 1 < 2 ^ i_val * 2 := by
        rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t.1 + 1)
      have hpos : 1 ≤ 2 ^ i_val := Nat.one_le_pow i_val 2 (by decide)
      have hs_lt : (t.1 + 1) - 2 ^ i_val < epochLen i_val := by
        dsimp [epochLen]; rw [lt_min_iff]; omega
      refine ⟨⟨⟨i_val, hi_lt⟩, ⟨(t.1 + 1) - 2 ^ i_val, hs_lt⟩⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
  rw [combSwapRegretFor_def, ← Fin.sum_univ_eq_sum_range]
  have hsplit_ω : ∀ ω : Fin T → A,
      ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1) =
        ∑ i : Fin (Nat.log 2 T + 1),
          ∑ s : Fin (epochLen i.1),
            (dotProduct (R ⟨(2 ^ i.1 - 1) + s.1, hepoch_lt i s⟩)
                (φ (ω ⟨(2 ^ i.1 - 1) + s.1, hepoch_lt i s⟩)).1 -
              dotProduct (R ⟨(2 ^ i.1 - 1) + s.1, hepoch_lt i s⟩)
                (ω ⟨(2 ^ i.1 - 1) + s.1, hepoch_lt i s⟩).1) :=
    fun ω ↦ hpart (fun t ↦ dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1)
  simp_rw [hsplit_ω, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow_le : 2 ^ i.1 ≤ T :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (Nat.le_of_lt_succ i.2)
  have hpos : 1 ≤ 2 ^ i.1 := Nat.one_le_pow i.1 2 (by decide)
  let B := 2 ^ i.1 - 1
  let M := epochLen i.1
  have hBM_le_T : B + M ≤ T := by have : M ≤ T - B := min_le_right _ _; omega
  have hM_le_pow : M ≤ 2 ^ i.1 := min_le_left _ _
  let kEpoch : (s : Fin M) → (Fin s.1 → A) → PMF A := fun s hist ↦
    banditStepKernel (algFam (2 ^ i.1)) (epochPaddedReward R i.1)
      ⟨s.1, lt_of_lt_of_le s.2 hM_le_pow⟩ hist
  let F : (Fin M → A) → ℝ := fun η ↦
    ∑ s : Fin M,
      (dotProduct (R ⟨B + s.1, hepoch_lt i s⟩) (φ (η s)).1 -
        dotProduct (R ⟨B + s.1, hepoch_lt i s⟩) (η s).1)
  have hlhs :
      ∑ ω : Fin T → A,
        (banditTrajectoryPMF (doublingTrickLearner algFam T) R ω).toReal *
          F (fun s : Fin M ↦ ω ⟨B + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 B) hBM_le_T⟩) =
      ∑ η : Fin M → A, (ProbabilityTheory.causalTrajectoryPMF kEpoch η).toReal * F η := by
    rw [banditTrajectoryPMF_def]
    refine sum_causalTrajectoryPMF_slice hBM_le_T
      (banditStepKernel (doublingTrickLearner algFam T) R) kEpoch ?_ F
    intro t s ht hist
    rw [banditStepKernel_apply, doublingTrickLearner_apply]
    have hs_pow : s.1 < 2 ^ i.1 := lt_of_lt_of_le s.2 hM_le_pow
    rw [doublingTrickStep_eq_of_epoch algFam ⟨s.1, hs_pow⟩ ht]
    dsimp only [kEpoch]
    rw [banditStepKernel_apply]
    congr 1; ext u
    rw [epochPaddedReward_apply]
    have hu_lt : B + u.1 < T := by have := u.2; have := s.2; omega
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond hu_lt)
  have hrhs :
      combSwapRegretFor (algFam (2 ^ i.1)) (epochPaddedReward R i.1) φ =
        ∑ η : Fin M → A, (ProbabilityTheory.causalTrajectoryPMF kEpoch η).toReal * F η := by
    rw [combSwapRegretFor_def, banditTrajectoryPMF_def]
    have hpad_sum : ∀ ζ : Fin (2 ^ i.1) → A,
        ∑ s : Fin (2 ^ i.1),
          (dotProduct (epochPaddedReward R i.1 s) (φ (ζ s)).1 -
            dotProduct (epochPaddedReward R i.1 s) (ζ s).1) =
        F (fun s : Fin M ↦ ζ ⟨s.1, lt_of_lt_of_le s.2 hM_le_pow⟩) := by
      intro ζ
      let gNat : ℕ → ℝ := fun n ↦
        if hn : n < 2 ^ i.1 then
          dotProduct (epochPaddedReward R i.1 ⟨n, hn⟩) (φ (ζ ⟨n, hn⟩)).1 -
            dotProduct (epochPaddedReward R i.1 ⟨n, hn⟩) (ζ ⟨n, hn⟩).1
        else 0
      have h1 : ∑ s : Fin (2 ^ i.1),
          (dotProduct (epochPaddedReward R i.1 s) (φ (ζ s)).1 -
            dotProduct (epochPaddedReward R i.1 s) (ζ s).1) =
          ∑ n ∈ Finset.range (2 ^ i.1), gNat n := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [gNat, s.2, ↓reduceDIte]
      have h2 : F (fun s : Fin M ↦ ζ ⟨s.1, lt_of_lt_of_le s.2 hM_le_pow⟩) =
          ∑ n ∈ Finset.range M, gNat n := by
        dsimp only [F]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs_pow : s.1 < 2 ^ i.1 := lt_of_lt_of_le s.2 hM_le_pow
        have hs_T : B + s.1 < T := hepoch_lt i s
        simp only [gNat, hs_pow, ↓reduceDIte, epochPaddedReward_apply]
        split_ifs with hBT
        · rfl
        · exact False.elim (hBT hs_T)
      rw [h1, h2]
      symm
      refine Finset.sum_subset (Finset.range_mono hM_le_pow) ?_
      intro n hn_pow hn_not_M
      rw [Finset.mem_range] at hn_pow
      rw [Finset.mem_range, not_lt] at hn_not_M
      simp only [gNat, hn_pow, ↓reduceDIte, epochPaddedReward_apply]
      have hnot_T : ¬ (B + n < T) := by dsimp [M, epochLen, B] at hn_not_M ⊢; omega
      split_ifs with hBT
      · exact False.elim (hnot_T hBT)
      · simp
    simp_rw [hpad_sum]
    exact sum_causalTrajectoryPMF_prefix hM_le_pow
      (banditStepKernel (algFam (2 ^ i.1)) (epochPaddedReward R i.1)) kEpoch (fun _ _ ↦ rfl) F
  rw [hrhs, ← hlhs]
  simp_rw [← Finset.mul_sum]
  rfl

/-- Swap-regret subadditivity across dyadic epochs of `doublingTrickLearner`. -/
theorem combSwapRegret_doublingTrickLearner_le_sum {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hT : 1 ≤ T) (algFam : (N : ℕ) → BanditLearner A N)
    (R : Fin T → Fin d → ℝ) :
    combSwapRegret hA (doublingTrickLearner algFam T) R ≤
      ∑ i ∈ Finset.range (Nat.log 2 T + 1),
        combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) := by
  rw [combSwapRegret_le_iff hA]
  intro φ
  rw [combSwapRegretFor_doublingTrickLearner_eq_sum hT algFam R φ]
  exact Finset.sum_le_sum fun i _ ↦ le_combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) φ

private theorem log_three_gt_one : 1 < Real.log 3 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])

private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp_pos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    calc Real.exp ((1 : ℝ) / 2) ^ 2
        = Real.exp ((1 : ℝ) / 2 + (1 : ℝ) / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp 1 := by norm_num
      _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
      _ = (2 : ℝ) ^ 2 := by norm_num
  nlinarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem harmonic_le_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (1 / (i : ℝ)) ≤ Real.log (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hprev := ih hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : 1 / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hbound := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hbound
        have hdiff : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = - (1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        linarith
      linarith

private theorem sqrt_mul_log_add_one_le {T m : ℕ} (hT : 3 ≤ T) (hm1 : 1 ≤ m) (hmT : m ≤ T) :
    Real.sqrt (T : ℝ) * (Real.log (m : ℝ) + 1) ≤ 32 * (T : ℝ) / Real.log (T : ℝ) := by
  have hx3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hx0 : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogx1 : 1 < Real.log (T : ℝ) :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hx3)
  have hlogx_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogx1
  let u : ℝ := Real.sqrt (Real.sqrt (T : ℝ))
  have hu0 : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0)
  have hu2 : u ^ 2 = Real.sqrt (T : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg (T : ℝ))
  have hu4 : u ^ 4 = (T : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (T : ℝ)) ^ 2 := by rw [hu2]
      _ = (T : ℝ) := Real.sq_sqrt hx0.le
  have hlogx_le : Real.log (T : ℝ) ≤ 4 * u := by
    calc Real.log (T : ℝ) = Real.log (u ^ 4) := by rw [hu4]
      _ = 4 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (u - 1) := by linarith [Real.log_le_sub_one_of_pos hu0]
      _ ≤ 4 * u := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hmT)
  have hlogx_sq : (Real.log (T : ℝ)) ^ 2 ≤ 16 * Real.sqrt (T : ℝ) := by
    rw [← hu2]; nlinarith
  rw [le_div_iff₀ hlogx_pos]
  calc
    Real.sqrt (T : ℝ) * (Real.log (m : ℝ) + 1) * Real.log (T : ℝ)
      = Real.sqrt (T : ℝ) * ((Real.log (m : ℝ) + 1) * Real.log (T : ℝ)) := by ring
    _ ≤ Real.sqrt (T : ℝ) * (2 * (Real.log (T : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (T : ℝ) * (2 * (16 * Real.sqrt (T : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ = 32 * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by ring
    _ = 32 * (T : ℝ) := by rw [Real.mul_self_sqrt hx0.le]

private theorem dyadic_harmonic_sum_le {T : ℕ} (hT : 3 ≤ T) :
    ∑ i ∈ Finset.Icc 1 (Nat.log 2 T), ((2 : ℝ) ^ i / (i : ℝ)) ≤
      36 * (T : ℝ) / Real.log (T : ℝ) := by
  let L := Nat.log 2 T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT1 : 1 < Real.log (T : ℝ) :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hT))
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogT1
  have hpowL_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hT_lt_pow : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
  have hunion : Finset.Icc 1 L = Finset.Icc 1 (L / 2) ∪ Finset.Icc (L / 2 + 1) L := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (L / 2)) (Finset.Icc (L / 2 + 1) L) :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega
  rw [hunion, Finset.sum_union hdisj]
  have hpart1 : ∑ i ∈ Finset.Icc 1 (L / 2), ((2 : ℝ) ^ i / (i : ℝ)) ≤
      32 * (T : ℝ) / Real.log (T : ℝ) := by
    by_cases hm0 : L / 2 = 0
    · rw [hm0, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]; positivity
    · have hm1 : 1 ≤ L / 2 := Nat.pos_of_ne_zero hm0
      have hpow_m_sq : (2 ^ (L / 2)) ^ 2 ≤ T :=
        (pow_mul 2 (L / 2) 2).symm ▸
          (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self L 2)).trans hpowL_le
      have hpow_m_sqrt : (2 : ℝ) ^ (L / 2) ≤ Real.sqrt (T : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast hpow_m_sq)
      have hm_le_T : L / 2 ≤ T :=
        (Nat.div_le_self L 2).trans (Nat.lt_two_pow_self.le.trans hpowL_le)
      calc
        ∑ i ∈ Finset.Icc 1 (L / 2), ((2 : ℝ) ^ i / (i : ℝ))
          ≤ ∑ i ∈ Finset.Icc 1 (L / 2), (Real.sqrt (T : ℝ) * (1 / (i : ℝ))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi.1
            have h2i : (2 : ℝ) ^ i ≤ Real.sqrt (T : ℝ) :=
              (pow_le_pow_right₀ (by norm_num) hi.2).trans hpow_m_sqrt
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_right h2i (by positivity)
        _ = Real.sqrt (T : ℝ) * ∑ i ∈ Finset.Icc 1 (L / 2), (1 / (i : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.sqrt (T : ℝ) * (Real.log ((L / 2 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_le_log_add_one hm1) (Real.sqrt_nonneg _)
        _ ≤ 32 * (T : ℝ) / Real.log (T : ℝ) := sqrt_mul_log_add_one_le hT hm1 hm_le_T
  have hpart2 : ∑ i ∈ Finset.Icc (L / 2 + 1) L, ((2 : ℝ) ^ i / (i : ℝ)) ≤
      4 * (T : ℝ) / Real.log (T : ℝ) := by
    have hlogT_le_L1 : Real.log (T : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
      calc Real.log (T : ℝ) ≤ Real.log ((2 ^ (L + 1) : ℕ) : ℝ) :=
            Real.log_le_log hT_pos (by exact_mod_cast hT_lt_pow.le)
        _ = ((L + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
        _ ≤ ((L + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) := mul_one _
    have hgeom_sum : ∑ i ∈ Finset.Icc (L / 2 + 1) L, (2 : ℝ) ^ i ≤ 2 * (T : ℝ) := by
      calc
        ∑ i ∈ Finset.Icc (L / 2 + 1) L, (2 : ℝ) ^ i
          ≤ ∑ i ∈ Finset.range (L + 1), (2 : ℝ) ^ i := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
        _ ≤ (2 : ℝ) ^ (L + 1) := sum_two_pow_range_le (L + 1)
        _ = 2 * (2 : ℝ) ^ L := by rw [pow_succ]; ring
        _ ≤ 2 * (T : ℝ) := by
            have : (2 : ℝ) ^ L ≤ (T : ℝ) := by exact_mod_cast hpowL_le
            linarith
    calc
      ∑ i ∈ Finset.Icc (L / 2 + 1) L, ((2 : ℝ) ^ i / (i : ℝ))
        ≤ ∑ i ∈ Finset.Icc (L / 2 + 1) L, ((2 / Real.log (T : ℝ)) * (2 : ℝ) ^ i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2i_ge : Real.log (T : ℝ) ≤ 2 * (i : ℝ) := by
            have hreal : ((L + 1 : ℕ) : ℝ) ≤ 2 * (i : ℝ) := by
              exact_mod_cast (by omega : L + 1 ≤ 2 * i)
            linarith
          have hinv : 1 / (i : ℝ) ≤ 2 / Real.log (T : ℝ) :=
            (div_le_div_iff₀ hi_pos hlogT_pos).mpr (by linarith)
          calc (2 : ℝ) ^ i / (i : ℝ) = (1 / (i : ℝ)) * (2 : ℝ) ^ i := by ring
            _ ≤ (2 / Real.log (T : ℝ)) * (2 : ℝ) ^ i :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (2 / Real.log (T : ℝ)) * ∑ i ∈ Finset.Icc (L / 2 + 1) L, (2 : ℝ) ^ i := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / Real.log (T : ℝ)) * (2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = 4 * (T : ℝ) / Real.log (T : ℝ) := by ring
  calc
    ∑ x ∈ Finset.Icc 1 (L / 2), (2 : ℝ) ^ x / (x : ℝ) +
        ∑ x ∈ Finset.Icc (L / 2 + 1) L, (2 : ℝ) ^ x / (x : ℝ)
      ≤ 32 * (T : ℝ) / Real.log (T : ℝ) + 4 * (T : ℝ) / Real.log (T : ℝ) :=
        add_le_add hpart1 hpart2
    _ = 36 * (T : ℝ) / Real.log (T : ℝ) := by ring

/-- Explicit universal constant $72 C + 4 \max(N_0, 4)$ for the Doubling Trick anytime swap-regret
upper bound. -/
@[nolint defsWithUnderscore]
def doublingTrickRegretConst (C : ℝ) (N₀ : ℕ) : ℝ :=
  72 * C + 4 * ((max N₀ 4 : ℕ) : ℝ)

theorem doublingTrickRegretConst_def (C : ℝ) (N₀ : ℕ) :
    doublingTrickRegretConst C N₀ = 72 * C + 4 * ((max N₀ 4 : ℕ) : ℝ) := by rfl

/-- `doublingTrickRegretConst C N₀` is strictly positive whenever $C \ge 0$. -/
theorem doublingTrickRegretConst_pos {C : ℝ} (hC : 0 ≤ C) (N₀ : ℕ) :
    0 < doublingTrickRegretConst C N₀ := by
  rw [doublingTrickRegretConst_def]
  have h4 : (4 : ℝ) ≤ ((max N₀ 4 : ℕ) : ℝ) := by exact_mod_cast le_max_right N₀ 4
  linarith

/-- Explicit-constant anytime swap-regret guarantee for `doublingTrickLearner`. -/
theorem combSwapRegret_doublingTrickLearner_le_explicit {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) (N₀ : ℕ)
    (algFam : (N : ℕ) → BanditLearner A N)
    (halg : ∀ N ≥ N₀, ∀ {R' : Fin N → Fin d → ℝ}, IsValidRewardSeq A R' →
      combSwapRegret hA (algFam N) R' ≤
        C * (N : ℝ) * Real.log ((d : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ))
    {T : ℕ} (hT : 3 ≤ T) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    combSwapRegret hA (doublingTrickLearner algFam T) R ≤
      doublingTrickRegretConst C N₀ * (T : ℝ) *
        Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
  let L := Nat.log 2 T
  let M₀ := max N₀ 4
  have hM₀4 : 4 ≤ M₀ := le_max_right N₀ 4
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlogT1 : 1 < Real.log (T : ℝ) :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hT))
  have hlogT_pos : 0 < Real.log (T : ℝ) := lt_trans zero_lt_one hlogT1
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdlogT_ge2 : (2 : ℝ) ≤ (d : ℝ) * Real.log (T : ℝ) := by nlinarith
  have hlog_dlogT : (1 : ℝ) / 2 ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hdlogT_ge2)
  have hlog_dlogT_nonneg : 0 ≤ Real.log ((d : ℝ) * Real.log (T : ℝ)) := by linarith
  have hT_div_logT : 1 ≤ (T : ℝ) / Real.log (T : ℝ) :=
    (one_le_div hlogT_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hT_pos])
  have htarget_ge_half :
      (1 : ℝ) / 2 ≤ (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
    calc (1 : ℝ) / 2 = 1 * ((1 : ℝ) / 2) := by ring
      _ ≤ ((T : ℝ) / Real.log (T : ℝ)) * Real.log ((d : ℝ) * Real.log (T : ℝ)) :=
          mul_le_mul hT_div_logT hlog_dlogT (by norm_num) (by positivity)
      _ = (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by ring
  have hsmall :
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ 2 ^ i < M₀),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) ≤
        4 * (M₀ : ℝ) *
          ((T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ)) := by
    have hsum_pow :
        ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ 2 ^ i < M₀),
            combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) ≤ 2 * (M₀ : ℝ) := by
      calc
        ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ 2 ^ i < M₀),
            combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i)
          ≤ ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ 2 ^ i < M₀), (2 : ℝ) ^ i :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa using combSwapRegret_le_horizon hA (algFam (2 ^ i))
                (isValidRewardSeq_epochPaddedReward hR i)
        _ ≤ ∑ i ∈ Finset.range (Nat.log 2 M₀ + 1), (2 : ℝ) ^ i := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro i hi
            rw [Finset.mem_filter] at hi; rw [Finset.mem_range]
            by_contra! hge
            have hgt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M₀
            have hle_pow := Nat.pow_le_pow_right (by decide : 0 < 2) hge
            omega
        _ ≤ (2 : ℝ) ^ (Nat.log 2 M₀ + 1) := sum_two_pow_range_le (Nat.log 2 M₀ + 1)
        _ = 2 * (2 : ℝ) ^ (Nat.log 2 M₀) := by rw [pow_succ]; ring
        _ ≤ 2 * (M₀ : ℝ) := by
            have hle_real : (2 : ℝ) ^ Nat.log 2 M₀ ≤ (M₀ : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by omega)
            linarith
    have hM₀_nonneg : (0 : ℝ) ≤ (M₀ : ℝ) := by positivity
    nlinarith
  have hlarge :
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ ¬ 2 ^ i < M₀),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) ≤
        72 * C *
          ((T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ)) := by
    have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
    have hi1_of_ge : ∀ {i : ℕ}, M₀ ≤ 2 ^ i → 1 ≤ i := by
      intro i hiM
      rcases i with _ | i
      · norm_num at hiM; omega
      · exact Nat.succ_pos i
    have hper_large :
        ∀ i ∈ (Finset.range (L + 1)).filter (fun i ↦ ¬ 2 ^ i < M₀),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) ≤
            (C / Real.log 2 * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
              ((2 : ℝ) ^ i / (i : ℝ)) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range, not_lt] at hi
      have hi1 : 1 ≤ i := hi1_of_ge hi.2
      have hN₀_le : N₀ ≤ 2 ^ i := (le_max_left N₀ 4).trans hi.2
      have hpow_le_T : 2 ^ i ≤ T :=
        (Nat.pow_le_pow_right (by decide) (by omega : i ≤ L)).trans
          (Nat.pow_log_le_self 2 (by omega))
      have hlog_pow : Real.log ((2 ^ i : ℕ) : ℝ) = (i : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
      have hlog_pow_pos : 0 < Real.log ((2 ^ i : ℕ) : ℝ) := by rw [hlog_pow]; positivity
      have hlog_pow_le : Real.log ((2 ^ i : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow_le_T)
      have hlog_dlog_le :
          Real.log ((d : ℝ) * Real.log ((2 ^ i : ℕ) : ℝ)) ≤
            Real.log ((d : ℝ) * Real.log (T : ℝ)) :=
        Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hlog_pow_le (by positivity))
      calc
        combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i)
          ≤ C * ((2 ^ i : ℕ) : ℝ) * Real.log ((d : ℝ) * Real.log ((2 ^ i : ℕ) : ℝ)) /
              Real.log ((2 ^ i : ℕ) : ℝ) :=
            halg (2 ^ i) hN₀_le (isValidRewardSeq_epochPaddedReward hR i)
        _ ≤ C * ((2 ^ i : ℕ) : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) /
              Real.log ((2 ^ i : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_dlog_le (by positivity)) hlog_pow_pos.le
        _ = (C / Real.log 2 * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
              ((2 : ℝ) ^ i / (i : ℝ)) := by
            rw [hlog_pow, Nat.cast_pow, Nat.cast_ofNat]
            field_simp [hlog2_pos.ne', hi_pos.ne']
    have hcoeff_le :
        C / Real.log 2 * Real.log ((d : ℝ) * Real.log (T : ℝ)) ≤
          2 * C * Real.log ((d : ℝ) * Real.log (T : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ hlog_dlogT_nonneg
      rw [div_le_iff₀ hlog2_pos]; nlinarith [half_le_log_two]
    calc
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ ¬ 2 ^ i < M₀),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i)
        ≤ ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ ¬ 2 ^ i < M₀),
            (C / Real.log 2 * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
              ((2 : ℝ) ^ i / (i : ℝ)) := Finset.sum_le_sum hper_large
      _ ≤ ∑ i ∈ Finset.Icc 1 L,
            (C / Real.log 2 * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
              ((2 : ℝ) ^ i / (i : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range, not_lt] at hi
          exact Finset.mem_Icc.mpr ⟨hi1_of_ge hi.2, by omega⟩
      _ = (C / Real.log 2 * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
            ∑ i ∈ Finset.Icc 1 L, ((2 : ℝ) ^ i / (i : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (2 * C * Real.log ((d : ℝ) * Real.log (T : ℝ))) *
            (36 * (T : ℝ) / Real.log (T : ℝ)) :=
          mul_le_mul hcoeff_le (dyadic_harmonic_sum_le hT)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 72 * C *
            ((T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ)) := by ring
  calc
    combSwapRegret hA (doublingTrickLearner algFam T) R
      ≤ ∑ i ∈ Finset.range (L + 1),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) :=
        combSwapRegret_doublingTrickLearner_le_sum hA (by omega) algFam R
    _ = (∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ 2 ^ i < M₀),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i)) +
        ∑ i ∈ (Finset.range (L + 1)).filter (fun i ↦ ¬ 2 ^ i < M₀),
          combSwapRegret hA (algFam (2 ^ i)) (epochPaddedReward R i) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1))
          (fun i ↦ 2 ^ i < M₀) _).symm
    _ ≤ 4 * (M₀ : ℝ) *
          ((T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ)) +
        72 * C *
          ((T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ)) :=
        add_le_add hsmall hlarge
    _ = doublingTrickRegretConst C N₀ * (T : ℝ) *
          Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) := by
        rw [doublingTrickRegretConst_def]; dsimp only [M₀]; ring

/-- Anytime swap-regret guarantee via the Doubling Trick: if a family of fixed-horizon learners
achieves $O(N \log(d \log N) / \log N)$ swap regret for $N \ge N_0$, then `doublingTrickLearner`
achieves $O(T \log(d \log T) / \log T)$ swap regret uniformly for all $T \ge 3$ and $d \ge 2$ with
a constant depending solely on $C$ and $N_0$. -/
theorem doublingTrick_combSwapRegret_bound {C : ℝ} (hC : 0 ≤ C) (N₀ : ℕ) :
    ∃ C' > (0 : ℝ), ∀ {d : ℕ}, 2 ≤ d → ∀ {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
      (algFam : (N : ℕ) → BanditLearner A N),
      (∀ N ≥ N₀, ∀ {R' : Fin N → Fin d → ℝ}, IsValidRewardSeq A R' →
        combSwapRegret hA (algFam N) R' ≤
          C * (N : ℝ) * Real.log ((d : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ)) →
      ∀ {T : ℕ}, 3 ≤ T → ∀ {R : Fin T → Fin d → ℝ}, IsValidRewardSeq A R →
        combSwapRegret hA (doublingTrickLearner algFam T) R ≤
          C' * (T : ℝ) * Real.log ((d : ℝ) * Real.log (T : ℝ)) / Real.log (T : ℝ) :=
  ⟨doublingTrickRegretConst C N₀, doublingTrickRegretConst_pos hC N₀,
    fun hd _ hA algFam halg _ hT _ hR ↦
      combSwapRegret_doublingTrickLearner_le_explicit hA hd hC N₀ algFam halg hT hR⟩

/-! ### 4. Tightness Lower Bound in Combinatorial Bandits -/

/-- Randomized-oblivious-adversary $\Omega(T / \log^6 T)$ swap-regret lower bound for combinatorial
bandits in the sub-exponential horizon regime $T \le \exp(c d^{1/14})$, conditional on
`ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis`. -/
theorem combSwapRegret_lower_bound_prior
    (hHyp : ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d₀ T₀ : ℕ,
      ∀ d ≥ d₀, ∃ (A : Finset (Fin d → ℝ)) (hA : IsCombActionSet d A),
        ∀ T ≥ T₀, (T : ℝ) ≤ Real.exp (c * (d : ℝ) ^ ((1 : ℝ) / 14)) →
          ∃ (S : Finset (Fin T → Fin d → ℝ)) (D : PMF S),
            (∀ R ∈ S, IsValidRewardSeq A R) ∧
            ∀ alg : BanditLearner A T,
              c' * (T : ℝ) / (Real.log (T : ℝ)) ^ 6 ≤
                ∑ R : S, (D R).toReal * combSwapRegret hA.nonempty alg R.1 := by
  rw [ProbabilityTheory.daskalakisExtensiveFormSwapLowerBoundHypothesis_iff] at hHyp
  obtain ⟨c, hc, ε₀, hε₀, d₀, hd₀⟩ := hHyp
  let r : ℝ := ε₀ ^ ((1 : ℝ) / 6)
  have hr : 0 < r := Real.rpow_pos_of_pos hε₀ _
  let T₀ : ℕ := Nat.floor (Real.exp (max 1 (c / r))) + 1
  refine ⟨c, hc, c ^ 6, pow_pos hc 6, d₀, T₀, fun d hd ↦ ?_⟩
  obtain ⟨A, hAne, hA01, hAT⟩ := hd₀ d hd
  have hAcomb : IsCombActionSet d A := by
    rw [isCombActionSet_iff]
    refine ⟨hAne, le_rfl, fun M hM ↦ ⟨isBinaryVector_iff.mpr (hA01 M hM), ?_⟩⟩
    calc ∑ i : Fin d, M i ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ IsBinaryVector.le_one (isBinaryVector_iff.mpr (hA01 M hM)) i
      _ = (d : ℝ) := by simp
  refine ⟨A, hAcomb, fun T hT hTexp ↦ ?_⟩
  have hT_gt_exp : Real.exp (max 1 (c / r)) < (T : ℝ) := by
    have hfl : Real.exp (max 1 (c / r)) < (T₀ : ℝ) := by
      dsimp [T₀]; exact_mod_cast Nat.lt_floor_add_one (Real.exp (max 1 (c / r)))
    exact hfl.trans_le (by exact_mod_cast hT)
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := lt_trans (Real.exp_pos _) hT_gt_exp
  have hT1 : 1 ≤ T := by
    have hgt1 : (1 : ℝ) < (T : ℝ) := by
      calc (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (max 1 (c / r)) := Real.exp_le_exp.mpr (le_max_left _ _)
        _ < (T : ℝ) := hT_gt_exp
    exact_mod_cast hgt1.le
  have hlog_gt_max : max 1 (c / r) < Real.log (T : ℝ) :=
    (Real.lt_log_iff_exp_lt hT_pos_real).mpr hT_gt_exp
  have hlog_pos : 0 < Real.log (T : ℝ) :=
    lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hlog_gt_max)
  have hcr_lt : c / Real.log (T : ℝ) < r := by
    have hlt : c / r < Real.log (T : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog_gt_max
    exact (div_lt_iff₀ hlog_pos).mpr ((div_lt_iff₀ hr).mp hlt |> fun h ↦ by linarith)
  let a : ℝ := c / Real.log (T : ℝ)
  have ha_pos : 0 < a := div_pos hc hlog_pos
  let ε : ℝ := a ^ 6
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) ε₀ := by
    refine ⟨pow_pos ha_pos 6, ?_⟩
    have hr6 : r ^ 6 = ε₀ := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]; norm_num
    exact (pow_lt_pow_left₀ hcr_lt ha_pos.le (by decide)).trans_eq hr6
  have hε_pow : c * (ε ^ (-(1 : ℝ) / 6)) = Real.log (T : ℝ) := by
    have hpow : ε ^ (-(1 : ℝ) / 6) = a⁻¹ := by
      dsimp [ε]; rw [← Real.rpow_natCast a 6, ← Real.rpow_mul ha_pos.le]
      norm_num; exact Real.rpow_neg_one a
    rw [hpow]; dsimp [a]; field_simp [hc.ne', hlog_pos.ne']
  have hT_min : (T : ℝ) ≤ Real.exp (c * min ((d : ℝ) ^ ((1 : ℝ) / 14)) (ε ^ (-(1 : ℝ) / 6))) := by
    rw [← Real.log_le_iff_le_exp hT_pos_real, mul_min_of_nonneg _ _ hc.le]
    exact le_min ((Real.log_le_iff_le_exp hT_pos_real).mpr hTexp) hε_pow.ge
  obtain ⟨S, D, hSvalid, halg⟩ := hAT ε hε_mem T hT1 hT_min
  have hSvalid' : ∀ R ∈ S, IsValidRewardSeq A R := fun R hRmem ↦
    isValidRewardSeq_iff.mpr (hSvalid R hRmem)
  refine ⟨S, D, hSvalid', fun alg ↦ ?_⟩
  have hfull := halg (banditToFullInfoLearner alg)
  simp_rw [fullInfoSwapRegret_banditToFullInfoLearner hAne] at hfull
  have hεT : c ^ 6 * (T : ℝ) / (Real.log (T : ℝ)) ^ 6 = ε * (T : ℝ) := by
    dsimp [ε, a]; rw [div_pow]; ring
  rw [hεT]; exact hfull

/-- Per-learner worst-case $\Omega(T / \log^6 T)$ swap-regret lower bound for combinatorial bandits
in the regime $T \le \exp(c d^{1/14})$, conditional on
`ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis`. -/
theorem combSwapRegret_lower_bound
    (hHyp : ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d₀ T₀ : ℕ,
      ∀ d ≥ d₀, ∃ (A : Finset (Fin d → ℝ)) (hA : IsCombActionSet d A),
        ∀ T ≥ T₀, (T : ℝ) ≤ Real.exp (c * (d : ℝ) ^ ((1 : ℝ) / 14)) →
          ∃ S : Finset (Fin T → Fin d → ℝ),
            S.Nonempty ∧
            (∀ R ∈ S, IsValidRewardSeq A R) ∧
            ∀ alg : BanditLearner A T,
              ∃ R ∈ S, IsValidRewardSeq A R ∧
                c' * (T : ℝ) / (Real.log (T : ℝ)) ^ 6 ≤
                  combSwapRegret hA.nonempty alg R := by
  obtain ⟨c, hc, c', hc', d₀, T₀, hd₀⟩ := combSwapRegret_lower_bound_prior hHyp
  refine ⟨c, hc, c', hc', d₀, T₀, fun d hd ↦ ?_⟩
  obtain ⟨A, hA, hAT⟩ := hd₀ d hd
  refine ⟨A, hA, fun T hT hTexp ↦ ?_⟩
  obtain ⟨S, D, hSvalid, halg⟩ := hAT T hT hTexp
  obtain ⟨R₀, _⟩ := D.support_nonempty
  have hSnonempty : S.Nonempty := ⟨R₀.1, R₀.2⟩
  refine ⟨S, hSnonempty, hSvalid, fun alg ↦ ?_⟩
  have : Nonempty S := hSnonempty.to_subtype
  obtain ⟨Rmax, _, hRmax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun R : S ↦ combSwapRegret hA.nonempty alg R.1)
  refine ⟨Rmax.1, Rmax.2, hSvalid Rmax.1 Rmax.2, (halg alg).trans ?_⟩
  calc
    ∑ R : S, (D R).toReal * combSwapRegret hA.nonempty alg R.1
      ≤ ∑ R : S, (D R).toReal * combSwapRegret hA.nonempty alg Rmax.1 :=
        Finset.sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left
          (hRmax ▸ Finset.le_sup' (fun R' : S ↦ combSwapRegret hA.nonempty alg R'.1)
            (Finset.mem_univ R))
          ENNReal.toReal_nonneg
    _ = combSwapRegret hA.nonempty alg Rmax.1 := by
        rw [← Finset.sum_mul, D.sum_toReal_eq_one, one_mul]

end Papers.arxiv_2602_02087
