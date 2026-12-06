module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Scalar Gaussian Subsequence Extremes, Exponential Tail Bounds, and Dyadic Partitions

This module develops the scalar Gaussian extreme-value and natural-density machinery underlying
Youri Davydov, *A counter-example linked to Gaussian convex hulls* (`arXiv:2604.09092v1`,
https://arxiv.org/abs/2604.09092):

1. The Gaussian convex hull normalization scale $b(t) = \sqrt{2 \ln t}$
   (`ProbabilityTheory.gaussianHullScale`), its positivity, square identity, monotonicity on
   $[1, \infty)$ and $(1, \infty)$, divergence at $+\infty$, and multiplicative scale-invariance
   ratio $b(t p) / b(t) \to 1$ for every $p > 0$.
2. Asymptotic natural density `Nat.HasAsymptoticDensity` on subsets of $\mathbb{N}$ together with
   the explicit $2$-adic valuation partition `Nat.dyadicBlock` of $\mathbb{N}$ having densities
   `Nat.dyadicDensity` $p_k = 2^{-(k + 1)}$ summing to $1$.
3. Quadratic-exponential moment integrability
   `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_zero_one` for $\gamma < 1 / 2$, the
   polynomial Chernoff–Markov tail bound
   `ProbabilityTheory.measureReal_abs_gt_gaussianHullScale_le`, tail series summability
   `ProbabilityTheory.summable_measureReal_abs_gt_gaussianHullScale` and
   `ProbabilityTheory.tsum_measure_abs_gt_gaussianHullScale_ne_top`, and the almost-sure upper
   envelope `ProbabilityTheory.ae_eventually_abs_le_one_add_mul_gaussianHullScale`.
4. Subsequence maxima `ProbabilityTheory.subseqMax` and almost-sure extreme limits
   $\max_{k < n,\, k \in T} \xi_k / \sqrt{2 \ln n} \to 1$ along arbitrary positive-density subsets
   $T \subseteq \mathbb{N}$ (`ProbabilityTheory.tendsto_subseqMax_div_gaussianHullScale_ae`),
   together with negated, full-prefix, and absolute-value corollaries and the infinite
   separated-peaks extraction `ProbabilityTheory.ae_exists_injective_gt_half_gaussianHullScale`.
5. The canonical Kolmogorov product measure `ProbabilityTheory.stdGaussianSeqMeasure` on
   $\mathbb{N} \to \mathbb{R}$ realizing an independent sequence of standard Gaussian coordinates.

## Main declarations

* `ProbabilityTheory.gaussianHullScale`, `ProbabilityTheory.gaussianHullScale_def`,
  `ProbabilityTheory.gaussianHullScale_nonneg`, `ProbabilityTheory.gaussianHullScale_pos`,
  `ProbabilityTheory.gaussianHullScale_nat_pos`, `ProbabilityTheory.gaussianHullScale_sq`,
  `ProbabilityTheory.strictMonoOn_gaussianHullScale`,
  `ProbabilityTheory.monotoneOn_gaussianHullScale`,
  `ProbabilityTheory.monotoneOn_gaussianHullScale_nat`,
  `ProbabilityTheory.tendsto_gaussianHullScale_atTop`,
  `ProbabilityTheory.tendsto_gaussianHullScale_nat_atTop`,
  `ProbabilityTheory.tendsto_gaussianHullScale_mul_div`,
  `ProbabilityTheory.tendsto_gaussianHullScale_nat_mul_div`.
* `Nat.HasAsymptoticDensity`, `Nat.hasAsymptoticDensity_def`, `Nat.hasAsymptoticDensity_iff`,
  `Nat.hasAsymptoticDensity_univ`, `Nat.HasAsymptoticDensity.eventually_mul_le_card`,
  `Nat.HasAsymptoticDensity.eventually_filter_range_nonempty`,
  `Nat.HasAsymptoticDensity.eventually_exists_lt_mem`,
  `Nat.dyadicBlockIdx`, `Nat.dyadicBlockIdx_def`, `Nat.dyadicBlock`, `Nat.dyadicBlock_def`,
  `Nat.mem_dyadicBlock_iff`, `Nat.pairwise_disjoint_dyadicBlock`, `Nat.iUnion_dyadicBlock`,
  `Nat.le_of_mem_dyadicBlock`, `Nat.dyadicDensity`, `Nat.dyadicDensity_def`,
  `Nat.dyadicDensity_pos`, `Nat.hasSum_dyadicDensity`, `Nat.tsum_dyadicDensity`,
  `Nat.hasAsymptoticDensity_dyadicBlock`.
* `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_zero_one`,
  `ProbabilityTheory.measureReal_abs_gt_gaussianHullScale_le`,
  `ProbabilityTheory.summable_measureReal_abs_gt_gaussianHullScale`,
  `ProbabilityTheory.tsum_measure_abs_gt_gaussianHullScale_ne_top`,
  `ProbabilityTheory.ae_eventually_abs_le_one_add_mul_gaussianHullScale`.
* `ProbabilityTheory.subseqMax`, `ProbabilityTheory.subseqMax_def`,
  `ProbabilityTheory.subseqMax_eq_max'`, `ProbabilityTheory.subseqMax_eq_sup'`,
  `ProbabilityTheory.le_subseqMax`, `ProbabilityTheory.subseqMax_le_iff`,
  `ProbabilityTheory.subseqMax_univ_eq_max'`, `ProbabilityTheory.subseqMax_univ_eq_sup'`,
  `ProbabilityTheory.subseqMax_abs_eq_max`,
  `ProbabilityTheory.tendsto_subseqMax_div_gaussianHullScale_ae`,
  `ProbabilityTheory.tendsto_subseqMax_neg_div_gaussianHullScale_ae`,
  `ProbabilityTheory.tendsto_max_div_gaussianHullScale_ae`,
  `ProbabilityTheory.tendsto_max_abs_div_gaussianHullScale_ae`,
  `ProbabilityTheory.ae_exists_injective_gt_half_gaussianHullScale`.
* `ProbabilityTheory.stdGaussianSeqMeasure`, `ProbabilityTheory.stdGaussianSeqMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureStdGaussianSeqMeasure`,
  `ProbabilityTheory.iIndepFun_eval_stdGaussianSeqMeasure`,
  `ProbabilityTheory.map_eval_stdGaussianSeqMeasure`.

## Source correspondence

`Contrexample-engl.tex` (`arXiv:2604.09092v1`):
* Eq. (1) and Section 2 scale ratio (lines 198, 315): `ProbabilityTheory.gaussianHullScale`,
  `ProbabilityTheory.tendsto_gaussianHullScale_mul_div`,
  `ProbabilityTheory.tendsto_gaussianHullScale_nat_mul_div`.
* Section 2 positive-density partition of $\mathbb{N}$ (line 242): `Nat.HasAsymptoticDensity`,
  `Nat.dyadicBlock`, `Nat.dyadicDensity`, `Nat.hasSum_dyadicDensity`,
  `Nat.hasAsymptoticDensity_dyadicBlock`.
* Eq. (6) and Gaussian quadratic-exponential tail summability (lines 265, 276–283):
  `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_zero_one`,
  `ProbabilityTheory.measureReal_abs_gt_gaussianHullScale_le`,
  `ProbabilityTheory.summable_measureReal_abs_gt_gaussianHullScale`,
  `ProbabilityTheory.tsum_measure_abs_gt_gaussianHullScale_ne_top`,
  `ProbabilityTheory.ae_eventually_abs_le_one_add_mul_gaussianHullScale`.
* Eq. (2) and Eqs. (8)–(9) scalar subsequence maxima (lines 205, 315–337):
  `ProbabilityTheory.subseqMax`, `ProbabilityTheory.tendsto_subseqMax_div_gaussianHullScale_ae`,
  `ProbabilityTheory.tendsto_subseqMax_neg_div_gaussianHullScale_ae`,
  `ProbabilityTheory.tendsto_max_div_gaussianHullScale_ae`,
  `ProbabilityTheory.tendsto_max_abs_div_gaussianHullScale_ae`,
  `ProbabilityTheory.ae_exists_injective_gt_half_gaussianHullScale`.
-/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Real Topology

namespace Papers.«arxiv_2604_09092»

open _root_.ProbabilityTheory

/-! ### Part 1: Gaussian convex hull scale $b(t) = \sqrt{2 \ln t}$ -/

namespace ProbabilityTheory

/-- The Gaussian convex hull normalization scale $b(t) = \sqrt{2 \ln t}$ on $\mathbb{R}$
(taking value $0$ for $t \le 1$ by totalization of `Real.log` and `Real.sqrt`). -/
noncomputable def gaussianHullScale (t : ℝ) : ℝ := √(2 * Real.log t)

/-- Defining formula for `ProbabilityTheory.gaussianHullScale`. -/
theorem gaussianHullScale_def (t : ℝ) : gaussianHullScale t = √(2 * Real.log t) := by
  rfl

/-- `ProbabilityTheory.gaussianHullScale` is everywhere nonnegative on $\mathbb{R}$. -/
theorem gaussianHullScale_nonneg (t : ℝ) : 0 ≤ gaussianHullScale t := by
  rw [gaussianHullScale_def]
  exact Real.sqrt_nonneg _

/-- For $t > 1$, `ProbabilityTheory.gaussianHullScale t` is strictly positive. -/
theorem gaussianHullScale_pos {t : ℝ} (ht : 1 < t) : 0 < gaussianHullScale t := by
  rw [gaussianHullScale_def]
  exact Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos ht))

/-- For every natural number $n \ge 2$, `ProbabilityTheory.gaussianHullScale n` is strictly
positive. -/
theorem gaussianHullScale_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < gaussianHullScale n :=
  gaussianHullScale_pos (by exact_mod_cast hn)

/-- For $t \ge 1$, the square of `ProbabilityTheory.gaussianHullScale t` equals $2 \ln t$. -/
theorem gaussianHullScale_sq {t : ℝ} (ht : 1 ≤ t) :
    gaussianHullScale t ^ 2 = 2 * Real.log t := by
  rw [gaussianHullScale_def]
  exact Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg ht))

/-- `ProbabilityTheory.gaussianHullScale` is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_gaussianHullScale : StrictMonoOn gaussianHullScale (Set.Ioi 1) := by
  intro x hx y _ hxy
  rw [gaussianHullScale_def, gaussianHullScale_def]
  exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (le_of_lt hx)))
    (mul_lt_mul_of_pos_left (Real.log_lt_log (zero_lt_one.trans hx) hxy) two_pos)

/-- `ProbabilityTheory.gaussianHullScale` is monotone nondecreasing on $[1, \infty)$. -/
theorem monotoneOn_gaussianHullScale : MonotoneOn gaussianHullScale (Set.Ici 1) := by
  intro x hx y _ hxy
  rw [gaussianHullScale_def, gaussianHullScale_def]
  exact Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hx) hxy) zero_le_two)

/-- The sequence `n ↦ gaussianHullScale n` is monotone nondecreasing on $\{n \in \mathbb{N} \mid
1 \le n\}$. -/
theorem monotoneOn_gaussianHullScale_nat :
    MonotoneOn (fun n : ℕ ↦ gaussianHullScale n) (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (Set.mem_Ici.mp hm)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Set.mem_Ici.mp hn)
  exact monotoneOn_gaussianHullScale hm' hn' (by exact_mod_cast hmn)

/-- `ProbabilityTheory.gaussianHullScale t` tends to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_gaussianHullScale_atTop : Tendsto gaussianHullScale atTop atTop := by
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun _ hx ↦ Real.le_sqrt_of_sq_le hx⟩
  exact (hsqrt.comp (Real.tendsto_log_atTop.const_mul_atTop two_pos)).congr fun _ ↦ rfl

/-- `ProbabilityTheory.gaussianHullScale n` tends to $+\infty$ along $n \in \mathbb{N}$. -/
theorem tendsto_gaussianHullScale_nat_atTop :
    Tendsto (fun n : ℕ ↦ gaussianHullScale n) atTop atTop :=
  tendsto_gaussianHullScale_atTop.comp tendsto_natCast_atTop_atTop

/-- Multiplicative scale invariance of `ProbabilityTheory.gaussianHullScale`: for every $p > 0$,
$b(t p) / b(t) \to 1$ as $t \to +\infty$. -/
theorem tendsto_gaussianHullScale_mul_div {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ gaussianHullScale (t * p) / gaussianHullScale t) atTop (𝓝 1) := by
  have hratio : Tendsto (fun t : ℝ ↦ 1 + Real.log p / Real.log t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := Real.log p)).div_atTop Real.tendsto_log_atTop)
  have hsqrt : Tendsto (fun t : ℝ ↦ √(1 + Real.log p / Real.log t)) atTop (𝓝 √1) :=
    (Real.continuous_sqrt.tendsto 1).comp hratio
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 p⁻¹)] with t ht
  have ht1 : 1 < t := (le_max_left 1 p⁻¹).trans_lt ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have htp1 : 1 < t * p := (inv_lt_iff_one_lt_mul₀ hp).mp ((le_max_right 1 p⁻¹).trans_lt ht)
  have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  rw [gaussianHullScale_def, gaussianHullScale_def, ← Real.sqrt_div
    (mul_nonneg zero_le_two (Real.log_nonneg htp1.le)), Real.log_mul ht0.ne' hp.ne']
  congr 1
  field_simp [hlog_pos.ne']

/-- Natural-number form of multiplicative scale invariance: for every $p > 0$,
$b(n p) / b(n) \to 1$ as $n \to \infty$ in $\mathbb{N}$. -/
theorem tendsto_gaussianHullScale_nat_mul_div {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ gaussianHullScale (n * p) / gaussianHullScale n) atTop (𝓝 1) :=
  (tendsto_gaussianHullScale_mul_div hp).comp tendsto_natCast_atTop_atTop

end ProbabilityTheory

/-! ### Part 2: Asymptotic natural density and explicit dyadic partition of $\mathbb{N}$ -/

namespace Nat

/-- A subset $T \subseteq \mathbb{N}$ has asymptotic natural density $p \in \mathbb{R}$ if
$\lvert T \cap \{0, \dots, n - 1\} \rvert / n \to p$ as $n \to \infty$. -/
def HasAsymptoticDensity (T : Set ℕ) (p : ℝ) : Prop := by
  classical
  exact Tendsto (fun n : ℕ ↦ (((Finset.range n).filter (· ∈ T)).card : ℝ) / (n : ℝ))
    atTop (𝓝 p)

/-- Defining formula for `Nat.HasAsymptoticDensity`. -/
theorem hasAsymptoticDensity_def (T : Set ℕ) [inst : DecidablePred (· ∈ T)] (p : ℝ) :
    HasAsymptoticDensity T p =
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter (· ∈ T)).card : ℝ) / (n : ℝ))
        atTop (𝓝 p) := by
  classical
  obtain rfl : inst = Classical.decPred (· ∈ T) := Subsingleton.elim _ _
  rfl

@[simp, grind =]
theorem hasAsymptoticDensity_iff {T : Set ℕ} [DecidablePred (· ∈ T)] {p : ℝ} :
    HasAsymptoticDensity T p ↔
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter (· ∈ T)).card : ℝ) / (n : ℝ))
        atTop (𝓝 p) := by
  rw [hasAsymptoticDensity_def]

/-- The full set `Set.univ : Set ℕ` has asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_univ : HasAsymptoticDensity Set.univ 1 := by
  classical
  rw [hasAsymptoticDensity_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hfilt : (Finset.range n).filter (· ∈ (Set.univ : Set ℕ)) = Finset.range n := by
    ext k; simp
  rw [hfilt, Finset.card_range, div_self (Nat.cast_ne_zero.mpr hn)]

/-- If $T \subseteq \mathbb{N}$ has asymptotic density $p > 0$, then eventually at least
$(p / 2)\,n$ elements of $\{0, \dots, n - 1\}$ belong to $T$. -/
theorem HasAsymptoticDensity.eventually_mul_le_card {T : Set ℕ} [DecidablePred (· ∈ T)] {p : ℝ}
    (hT : HasAsymptoticDensity T p) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, p / 2 * (n : ℝ) ≤ (((Finset.range n).filter (· ∈ T)).card : ℝ) := by
  have hev := (hasAsymptoticDensity_iff.mp hT).eventually (Ici_mem_nhds (half_lt_self hp))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  exact (le_div_iff₀ hn_pos).mp hn

/-- If $T \subseteq \mathbb{N}$ has positive asymptotic density $p > 0$, then the prefix slice
`((Finset.range n).filter (· ∈ T))` is eventually nonempty. -/
theorem HasAsymptoticDensity.eventually_filter_range_nonempty {T : Set ℕ} [DecidablePred (· ∈ T)]
    {p : ℝ} (hT : HasAsymptoticDensity T p) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ((Finset.range n).filter (· ∈ T)).Nonempty := by
  filter_upwards [hT.eventually_mul_le_card hp, eventually_ge_atTop 1] with n hcard hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < (((Finset.range n).filter (· ∈ T)).card : ℝ) :=
    (mul_pos (half_pos hp) hn_pos).trans_le hcard
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

/-- Decidability-free nonemptiness consequence of positive asymptotic density: if $T$ has
asymptotic density $p > 0$, then eventually $T \cap \{0, \dots, n - 1\}$ is nonempty. -/
theorem HasAsymptoticDensity.eventually_exists_lt_mem {T : Set ℕ} {p : ℝ}
    (hT : HasAsymptoticDensity T p) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ k < n, k ∈ T := by
  classical
  filter_upwards [hT.eventually_filter_range_nonempty hp] with n ⟨k, hk⟩
  exact ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩

/-- Dyadic block index $v_2(n + 1)$ of $n \in \mathbb{N}$, equal to `padicValNat 2 (n + 1)`. -/
def dyadicBlockIdx (n : ℕ) : ℕ := padicValNat 2 (n + 1)

/-- Defining formula for `Nat.dyadicBlockIdx`. -/
theorem dyadicBlockIdx_def (n : ℕ) : dyadicBlockIdx n = padicValNat 2 (n + 1) := by
  rfl

/-- The $k$-th dyadic block $\{n \in \mathbb{N} \mid v_2(n + 1) = k\}$. -/
def dyadicBlock (k : ℕ) : Set ℕ := {n : ℕ | dyadicBlockIdx n = k}

/-- Defining formula for `Nat.dyadicBlock`. -/
theorem dyadicBlock_def (k : ℕ) : dyadicBlock k = {n : ℕ | dyadicBlockIdx n = k} := by
  rfl

@[simp, grind =]
theorem mem_dyadicBlock_iff {k n : ℕ} : n ∈ dyadicBlock k ↔ dyadicBlockIdx n = k := by
  rfl

/-- Distinct dyadic blocks `Nat.dyadicBlock k` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicBlock : Pairwise (Disjoint on dyadicBlock) :=
  fun _ _ hjk ↦ Set.disjoint_left.mpr fun _ hnj hnk ↦
    hjk ((mem_dyadicBlock_iff.mp hnj).symm.trans (mem_dyadicBlock_iff.mp hnk))

/-- The dyadic blocks `Nat.dyadicBlock k` cover all of $\mathbb{N}$. -/
theorem iUnion_dyadicBlock : ⋃ k : ℕ, dyadicBlock k = Set.univ := by
  ext n; simp

/-- Every element $n \in \mathrm{dyadicBlock}\; k$ satisfies $2^k - 1 \le n$. -/
theorem le_of_mem_dyadicBlock {k n : ℕ} (h : n ∈ dyadicBlock k) : 2 ^ k - 1 ≤ n := by
  rw [mem_dyadicBlock_iff, dyadicBlockIdx_def, Nat.padicValNat_def] at h
  have hdvd : 2 ^ k ∣ n + 1 := h ▸ pow_multiplicity_dvd 2 (n + 1)
  have hle : 2 ^ k ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
  omega

/-- Asymptotic natural density $p_k = (1 / 2)^{k + 1}$ of the $k$-th dyadic block. -/
noncomputable def dyadicDensity (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

/-- Defining formula for `Nat.dyadicDensity`. -/
theorem dyadicDensity_def (k : ℕ) : dyadicDensity k = (1 / 2 : ℝ) ^ (k + 1) := by
  rfl

/-- Every dyadic density $p_k = (1 / 2)^{k + 1}$ is strictly positive. -/
theorem dyadicDensity_pos (k : ℕ) : 0 < dyadicDensity k := by
  rw [dyadicDensity_def]; positivity

/-- The dyadic densities $p_k = (1 / 2)^{k + 1}$ sum to $1$. -/
theorem hasSum_dyadicDensity : HasSum dyadicDensity 1 := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) * 2) :=
    hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  norm_num at hgeom
  exact hgeom.congr_fun fun k ↦ by rw [dyadicDensity_def, pow_succ, mul_comm]

/-- Infinite-sum evaluation $\sum_{k = 0}^\infty p_k = 1$ for `Nat.dyadicDensity`. -/
theorem tsum_dyadicDensity : ∑' k : ℕ, dyadicDensity k = 1 :=
  hasSum_dyadicDensity.tsum_eq

private lemma card_filter_dyadicBlock_eq (k : ℕ) [DecidablePred (· ∈ dyadicBlock k)] (N : ℕ) :
    ((Finset.range N).filter (· ∈ dyadicBlock k)).card = (N / 2 ^ k + 1) / 2 := by
  symm
  rw [← Finset.card_range ((N / 2 ^ k + 1) / 2)]
  refine Finset.card_bij (fun m _ ↦ 2 ^ k * (2 * m + 1) - 1) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    have hpow : 0 < 2 ^ k := pow_pos two_pos k
    have hmul_pos : 1 ≤ 2 ^ k * (2 * m + 1) := Nat.mul_pos hpow (by omega)
    have h2m : 2 * m + 1 ≤ N / 2 ^ k := by omega
    have hleN : 2 ^ k * (2 * m + 1) ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hpow).mp h2m
    rw [Finset.mem_filter, Finset.mem_range, mem_dyadicBlock_iff, dyadicBlockIdx_def]
    refine ⟨by omega, ?_⟩
    have hsucc : 2 ^ k * (2 * m + 1) - 1 + 1 = 2 ^ k * (2 * m + 1) := by omega
    rw [hsucc, padicValNat,
      (Nat.maxPowDvdDiv_of_pow_mul_eq (by omega) rfl (by omega : ¬ 2 ∣ 2 * m + 1))]
  · intro m₁ _ m₂ _ heq
    have hpow : 0 < 2 ^ k := pow_pos two_pos k
    have h1 : 1 ≤ 2 ^ k * (2 * m₁ + 1) := Nat.mul_pos hpow (by omega)
    have h2 : 1 ≤ 2 ^ k * (2 * m₂ + 1) := Nat.mul_pos hpow (by omega)
    have hmul : 2 ^ k * (2 * m₁ + 1) = 2 ^ k * (2 * m₂ + 1) := by omega
    have hodd : 2 * m₁ + 1 = 2 * m₂ + 1 := Nat.eq_of_mul_eq_mul_left hpow hmul
    omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range, mem_dyadicBlock_iff, dyadicBlockIdx_def] at hn
    rcases hn with ⟨hnN, hk⟩
    set q := (n + 1).divMaxPow 2
    have hq_mul : q * 2 ^ k = n + 1 := by
      simpa [q, hk] using Nat.divMaxPow_mul_pow_padicValNat 2 (n + 1)
    have hq_ndvd : ¬ 2 ∣ q :=
      Nat.not_dvd_divMaxPow (by norm_num : 1 < 2) (Nat.succ_ne_zero n)
    have hq_odd : q = 2 * (q / 2) + 1 := by omega
    refine ⟨q / 2, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hpow : 0 < 2 ^ k := pow_pos two_pos k
      have hleN : q * 2 ^ k ≤ N := by omega
      have hq_le : q ≤ N / 2 ^ k := (Nat.le_div_iff_mul_le hpow).mpr hleN
      omega
    · have hcomm : 2 ^ k * (2 * (q / 2) + 1) = n + 1 := by
        rw [← hq_odd, Nat.mul_comm, hq_mul]
      omega

/-- Each dyadic block `Nat.dyadicBlock k` has asymptotic natural density
`Nat.dyadicDensity k = (1 / 2) ^ (k + 1)`. -/
theorem hasAsymptoticDensity_dyadicBlock (k : ℕ) :
    HasAsymptoticDensity (dyadicBlock k) (dyadicDensity k) := by
  classical
  rw [hasAsymptoticDensity_iff]
  have hmaj : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with N hN1
  rw [card_filter_dyadicBlock_eq]
  set M : ℕ := (N / 2 ^ k + 1) / 2
  set q : ℕ := N / 2 ^ k
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hq_le : 2 ^ k * q ≤ N := Nat.mul_div_le N (2 ^ k)
  have hN_lt : N < 2 ^ k * (q + 1) := Nat.lt_mul_div_succ N (pow_pos two_pos k)
  have hM_upper : 2 * M ≤ q + 1 := Nat.mul_div_le (q + 1) 2
  have hM_lower : q ≤ 2 * M := by dsimp only [M, q]; omega
  have hnat_hi : 2 ^ (k + 1) * M ≤ N + 2 ^ k := by
    calc 2 ^ (k + 1) * M = 2 ^ k * (2 * M) := by ring
      _ ≤ 2 ^ k * (q + 1) := Nat.mul_le_mul_left _ hM_upper
      _ = 2 ^ k * q + 2 ^ k := by ring
      _ ≤ N + 2 ^ k := Nat.add_le_add_right hq_le _
  have hnat_lo : N ≤ 2 ^ (k + 1) * M + 2 ^ k := by
    calc N ≤ 2 ^ k * (q + 1) := hN_lt.le
      _ = 2 ^ k * q + 2 ^ k := by ring
      _ ≤ 2 ^ k * (2 * M) + 2 ^ k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hM_lower) _
      _ = 2 ^ (k + 1) * M + 2 ^ k := by ring
  have hreal_hi : (2 : ℝ) ^ (k + 1) * (M : ℝ) ≤ (N : ℝ) + (2 : ℝ) ^ k := by exact_mod_cast hnat_hi
  have hreal_lo : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (M : ℝ) + (2 : ℝ) ^ k := by exact_mod_cast hnat_lo
  have hdens : dyadicDensity k = 1 / (2 : ℝ) ^ (k + 1) := by
    rw [dyadicDensity_def, one_div_pow]
  rw [norm_norm, Real.norm_eq_abs, hdens, abs_le]
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) k]
  constructor
  · rw [neg_le_sub_iff_le_add, ← add_div, div_le_div_iff₀ hpow_pos hN_pos]
    nlinarith
  · rw [sub_le_iff_le_add', div_add_div _ _ hpow_pos.ne' hN_pos.ne',
      div_le_div_iff₀ hN_pos (mul_pos hpow_pos hN_pos)]
    nlinarith

end Nat

/-! ### Part 3: Standard Gaussian exponential moment and polynomial tail summability -/

namespace ProbabilityTheory

/-- For every $\gamma < 1 / 2$, the quadratic-exponential function $x \mapsto \exp(\gamma x^2)$
is integrable under the standard Gaussian measure `gaussianReal 0 1`. -/
theorem integrable_exp_mul_sq_gaussianReal_zero_one {γ : ℝ} (hγ : γ < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (γ * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hfun : (fun x : ℝ ↦ Real.exp (γ * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - γ) * x ^ 2) := by
    ext x
    rw [toReal_gaussianPDF, TauCeti.Probability.gaussianPDFReal_zero_one,
      mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr hγ)).const_mul _

/-- Polynomial Chernoff–Markov tail bound for `gaussianReal 0 1` at threshold
$(1 + \varepsilon)\,b(n)$: for $0 < \gamma < 1 / 2$, $\varepsilon \ge 0$, and $n \ge 2$,
$(\mathrm{gaussianReal}\;0\;1)\{\lvert x \rvert > (1 + \varepsilon)\,b(n)\} \le
\mathbb{E}[\exp(\gamma \xi^2)] / n^{2 \gamma (1 + \varepsilon)^2}$. -/
theorem measureReal_abs_gt_gaussianHullScale_le {γ ε : ℝ} (hγ₀ : 0 < γ) (hγ : γ < 1 / 2)
    (hε : 0 ≤ ε) {n : ℕ} (hn : 2 ≤ n) :
    (gaussianReal 0 1).real {x : ℝ | (1 + ε) * gaussianHullScale n < |x|} ≤
      (∫ x, Real.exp (γ * x ^ 2) ∂gaussianReal 0 1) / (n : ℝ) ^ (2 * γ * (1 + ε) ^ 2) := by
  set t : ℝ := (1 + ε) * gaussianHullScale n
  have ht_nonneg : 0 ≤ t := mul_nonneg (by linarith) (gaussianHullScale_nonneg n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hexp_eq : Real.exp (γ * t ^ 2) = (n : ℝ) ^ (2 * γ * (1 + ε) ^ 2) := by
    dsimp only [t]
    rw [mul_pow, gaussianHullScale_sq hn1, Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  have hsub : {x : ℝ | t < |x|} ⊆
      {x : ℝ | Real.exp (γ * t ^ 2) ≤ Real.exp (γ * x ^ 2)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hγ₀.le)
    have hsq : t ^ 2 < |x| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg ht_nonneg, abs_abs])
    rw [sq_abs] at hsq
    exact hsq.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (f := fun x : ℝ ↦ Real.exp (γ * x ^ 2))
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_sq_gaussianReal_zero_one hγ) (Real.exp (γ * t ^ 2))
  have hle : Real.exp (γ * t ^ 2) * (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤
      ∫ x, Real.exp (γ * x ^ 2) ∂gaussianReal 0 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
  rw [← hexp_eq, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hle

private lemma measure_abs_gt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX_meas : AEMeasurable X P) (hX_law : P.map X = gaussianReal 0 1) (t : ℝ) :
    P {ω | t < |X ω|} = (gaussianReal 0 1) {x : ℝ | t < |x|} := by
  have hs : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_Ioi.preimage continuous_abs.measurable
  have hmap := Measure.map_apply_of_aemeasurable hX_meas hs
  rw [hX_law] at hmap
  exact hmap.symm

/-- For any sequence $\xi_n$ of standard Gaussian random variables (requiring no independence) and
any $\varepsilon > 0$, the real tail probabilities
$P.\mathrm{real}\{\lvert \xi_n \rvert > (1 + \varepsilon)\,b(n)\}$ are summable over
$n \in \mathbb{N}$. -/
theorem summable_measureReal_abs_gt_gaussianHullScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n, AEMeasurable (ξ n) P) (hξ_law : ∀ n, P.map (ξ n) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ ↦ P.real {ω | (1 + ε) * gaussianHullScale n < |ξ n ω|}) := by
  have h1e : 1 < (1 + ε) ^ 2 := by nlinarith
  have hlo_lt_half : 1 / (2 * (1 + ε) ^ 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  set γ : ℝ := (1 / (2 * (1 + ε) ^ 2) + 1 / 2) / 2
  have hγ_gt : 1 / (2 * (1 + ε) ^ 2) < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < 1 / 2 := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := (by positivity : (0 : ℝ) < 1 / (2 * (1 + ε) ^ 2)).trans hγ_gt
  have hp_gt : 1 < 2 * γ * (1 + ε) ^ 2 := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε) ^ 2)).mp hγ_gt
    linarith
  set C : ℝ := ∫ x, Real.exp (γ * x ^ 2) ∂gaussianReal 0 1
  have hsum : Summable (fun n : ℕ ↦ C / (n : ℝ) ^ (2 * γ * (1 + ε) ^ 2)) := by
    simpa only [mul_one_div] using (Real.summable_one_div_nat_rpow.mpr hp_gt).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def,
    measure_abs_gt_eq (hξ_meas n) (hξ_law n), ← measureReal_def]
  exact measureReal_abs_gt_gaussianHullScale_le hγ_pos hγ_lt hε.le hn

/-- Extended-nonnegative-real form of Gaussian tail summability: for any sequence $\xi_n$ of
standard Gaussian random variables and any $\varepsilon > 0$,
$\sum_{n = 0}^\infty P\{\lvert \xi_n \rvert > (1 + \varepsilon)\,b(n)\} \ne \top$. -/
theorem tsum_measure_abs_gt_gaussianHullScale_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n, AEMeasurable (ξ n) P) (hξ_law : ∀ n, P.map (ξ n) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, P {ω | (1 + ε) * gaussianHullScale n < |ξ n ω|}) ≠ ⊤ := by
  have hsum := summable_measureReal_abs_gt_gaussianHullScale hξ_meas hξ_law hε
  have heq : (fun n : ℕ ↦ P {ω | (1 + ε) * gaussianHullScale n < |ξ n ω|}) =
      fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | (1 + ε) * gaussianHullScale n < |ξ n ω|}) := by
    ext n
    rw [measureReal_def, measure_abs_gt_eq (hξ_meas n) (hξ_law n),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top

/-- First Borel–Cantelli upper envelope for standard Gaussian sequences: for any sequence $\xi_n$
of standard Gaussian random variables (requiring no independence) and any $\varepsilon > 0$, almost
surely $\lvert \xi_n(\omega) \rvert \le (1 + \varepsilon)\,b(n)$ for all sufficiently large $n$. -/
theorem ae_eventually_abs_le_one_add_mul_gaussianHullScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ n, AEMeasurable (ξ n) P) (hξ_law : ∀ n, P.map (ξ n) = gaussianReal 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |ξ n ω| ≤ (1 + ε) * gaussianHullScale n := by
  filter_upwards [MeasureTheory.ae_eventually_notMem
    (tsum_measure_abs_gt_gaussianHullScale_ne_top hξ_meas hξ_law hε)] with ω hω
  filter_upwards [hω] with n hn
  exact not_lt.mp hn

/-! ### Part 4: Subsequence maxima and almost-sure extreme limits along positive-density sets -/

/-- Maximum of $\xi_k$ over indices $k < n$ belonging to $T \subseteq \mathbb{N}$, defaulting to
$0$ when $T \cap \{0, \dots, n - 1\}$ is empty. -/
noncomputable def subseqMax (ξ : ℕ → ℝ) (T : Set ℕ) (n : ℕ) : ℝ := by
  classical exact
    if h : ((Finset.range n).filter (· ∈ T)).Nonempty then
      (((Finset.range n).filter (· ∈ T)).image ξ).max' (h.image ξ)
    else 0

/-- Defining formula for `ProbabilityTheory.subseqMax`. -/
theorem subseqMax_def (ξ : ℕ → ℝ) [instR : DecidableEq ℝ] (T : Set ℕ)
    [instT : DecidablePred (· ∈ T)] (n : ℕ) :
    subseqMax ξ T n =
      if h : ((Finset.range n).filter (· ∈ T)).Nonempty then
        (((Finset.range n).filter (· ∈ T)).image ξ).max' (h.image ξ)
      else 0 := by
  classical
  obtain rfl : instR = Classical.decEq ℝ := Subsingleton.elim _ _
  obtain rfl : instT = Classical.decPred (· ∈ T) := Subsingleton.elim _ _
  rfl

/-- When $T \cap \{0, \dots, n - 1\}$ is nonempty, `subseqMax ξ T n` equals the `Finset.max'` of
the image of `(Finset.range n).filter (· ∈ T)` under $\xi$. -/
theorem subseqMax_eq_max' (ξ : ℕ → ℝ) [DecidableEq ℝ] {T : Set ℕ} [DecidablePred (· ∈ T)] {n : ℕ}
    (h : ((Finset.range n).filter (· ∈ T)).Nonempty) :
    subseqMax ξ T n = (((Finset.range n).filter (· ∈ T)).image ξ).max' (h.image ξ) := by
  rw [subseqMax_def]
  simp only [h, ↓reduceDIte]

/-- `Finset.sup'` representation of `ProbabilityTheory.subseqMax` when the prefix slice is
nonempty (requiring no `[DecidableEq ℝ]` instance). -/
theorem subseqMax_eq_sup' (ξ : ℕ → ℝ) {T : Set ℕ} [DecidablePred (· ∈ T)] {n : ℕ}
    (h : ((Finset.range n).filter (· ∈ T)).Nonempty) :
    subseqMax ξ T n = ((Finset.range n).filter (· ∈ T)).sup' h ξ := by
  classical
  rw [subseqMax_eq_max' ξ h]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact Finset.le_sup' ξ hk
  · rw [Finset.sup'_le_iff]
    intro k hk
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem ξ hk)

/-- Pointwise upper bound $\xi_k \le \mathrm{subseqMax}\;\xi\;T\;n$ for every $k < n$ with
$k \in T$. -/
theorem le_subseqMax (ξ : ℕ → ℝ) {T : Set ℕ} {n k : ℕ} (hk : k < n) (hkT : k ∈ T) :
    ξ k ≤ subseqMax ξ T n := by
  classical
  have hmem : k ∈ (Finset.range n).filter (· ∈ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkT⟩
  rw [subseqMax_eq_max' ξ ⟨k, hmem⟩]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem ξ hmem)

/-- Order characterization of `ProbabilityTheory.subseqMax` when the prefix slice is nonempty:
$\mathrm{subseqMax}\;\xi\;T\;n \le c$ if and only if $\xi_k \le c$ for every $k < n$ in $T$. -/
theorem subseqMax_le_iff {ξ : ℕ → ℝ} {T : Set ℕ} [DecidablePred (· ∈ T)] {n : ℕ} {c : ℝ}
    (h : ((Finset.range n).filter (· ∈ T)).Nonempty) :
    subseqMax ξ T n ≤ c ↔ ∀ k < n, k ∈ T → ξ k ≤ c := by
  classical
  rw [subseqMax_eq_max' ξ h, Finset.max'_le_iff]
  constructor
  · intro hle k hk hkT
    exact hle (ξ k)
      (Finset.mem_image_of_mem ξ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hkT⟩))
  · intro hle y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkr, hkT⟩
    exact hle k (Finset.mem_range.mp hkr) hkT

/-- On `Set.univ` with $n > 0$, `subseqMax ξ Set.univ n` is the prefix maximum
`((Finset.range n).image ξ).max'`. -/
theorem subseqMax_univ_eq_max' (ξ : ℕ → ℝ) [DecidableEq ℝ] {n : ℕ} (hn : 0 < n) :
    subseqMax ξ Set.univ n =
      ((Finset.range n).image ξ).max' ((Finset.nonempty_range_iff.mpr hn.ne').image ξ) := by
  classical
  have hfilt : (Finset.range n).filter (· ∈ (Set.univ : Set ℕ)) = Finset.range n := by
    ext k; simp
  have hne : ((Finset.range n).filter (· ∈ (Set.univ : Set ℕ))).Nonempty := by
    rw [hfilt]; exact Finset.nonempty_range_iff.mpr hn.ne'
  rw [subseqMax_eq_max' ξ hne]
  congr 1
  exact congrArg (fun s ↦ s.image ξ) hfilt

/-- `Finset.sup'` form of `ProbabilityTheory.subseqMax_univ_eq_max'` for $n > 0$ (requiring no
`[DecidableEq ℝ]` instance). -/
theorem subseqMax_univ_eq_sup' (ξ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    subseqMax ξ Set.univ n = (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne') ξ := by
  classical
  have hfilt : (Finset.range n).filter (· ∈ (Set.univ : Set ℕ)) = Finset.range n := by
    ext k; simp
  have hne : ((Finset.range n).filter (· ∈ (Set.univ : Set ℕ))).Nonempty := by
    rw [hfilt]; exact Finset.nonempty_range_iff.mpr hn.ne'
  rw [subseqMax_eq_sup' ξ hne]
  simp only [hfilt]

/-- Subsequence maximum of $\lvert \xi_k \rvert$ decomposes as the maximum of the positive and
negated subsequence maxima for every $T \subseteq \mathbb{N}$ and $n \in \mathbb{N}$. -/
theorem subseqMax_abs_eq_max (ξ : ℕ → ℝ) (T : Set ℕ) (n : ℕ) :
    subseqMax (fun k ↦ |ξ k|) T n = max (subseqMax ξ T n) (subseqMax (fun k ↦ -ξ k) T n) := by
  classical
  by_cases h : ((Finset.range n).filter (· ∈ T)).Nonempty
  · apply le_antisymm
    · rw [subseqMax_le_iff h]
      intro k hk hkT
      rcases abs_choice (ξ k) with habs | habs <;> rw [habs]
      · exact (le_subseqMax ξ hk hkT).trans (le_max_left _ _)
      · exact (le_subseqMax (fun j ↦ -ξ j) hk hkT).trans (le_max_right _ _)
    · refine max_le ?_ ?_
      · rw [subseqMax_le_iff h]
        exact fun k hk hkT ↦ (le_abs_self (ξ k)).trans (le_subseqMax (fun j ↦ |ξ j|) hk hkT)
      · rw [subseqMax_le_iff h]
        exact fun k hk hkT ↦ (neg_le_abs (ξ k)).trans (le_subseqMax (fun j ↦ |ξ j|) hk hkT)
  · simp only [subseqMax_def, h, ↓reduceDIte, max_self]

private lemma ae_eventually_subseqMax_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k, AEMeasurable (ξ k) P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) (T : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, subseqMax (fun k ↦ ξ k ω) T n / gaussianHullScale n ≤ 1 + ε := by
  classical
  filter_upwards [ae_eventually_abs_le_one_add_mul_gaussianHullScale hξ_meas hξ_law hε] with ω hω
  rcases eventually_atTop.mp hω with ⟨N, hN⟩
  set B : ℝ := ∑ k ∈ Finset.range N, |ξ k ω|
  have hBound_ev : ∀ᶠ n : ℕ in atTop, B ≤ (1 + ε) * gaussianHullScale n := by
    have htend : Tendsto (fun n : ℕ ↦ (1 + ε) * gaussianHullScale n) atTop atTop :=
      tendsto_gaussianHullScale_nat_atTop.const_mul_atTop (by linarith)
    exact htend.eventually (eventually_ge_atTop B)
  filter_upwards [hBound_ev, eventually_ge_atTop (max 2 N)] with n hnB hnN
  have hn2 : 2 ≤ n := (le_max_left 2 N).trans hnN
  have hb_pos : 0 < gaussianHullScale n := gaussianHullScale_nat_pos hn2
  rw [div_le_iff₀ hb_pos, mul_comm _ (gaussianHullScale n), mul_comm (gaussianHullScale n)]
  by_cases hne : ((Finset.range n).filter (· ∈ T)).Nonempty
  · rw [subseqMax_le_iff hne]
    intro k hk hkT
    by_cases hkN : k < N
    · have hk_le_B : |ξ k ω| ≤ B :=
        Finset.single_le_sum (f := fun j ↦ |ξ j ω|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr hkN)
      exact ((le_abs_self _).trans hk_le_B).trans hnB
    · push Not at hkN
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : |ξ 0 ω| ≤ (1 + ε) * gaussianHullScale ((0 : ℕ) : ℝ) := hN 0 hkN
        have hb0 : gaussianHullScale ((0 : ℕ) : ℝ) = 0 := by simp [gaussianHullScale_def]
        rw [hb0, mul_zero] at h0
        exact ((le_abs_self _).trans h0).trans (mul_nonneg (by linarith) hb_pos.le)
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hbk : gaussianHullScale k ≤ gaussianHullScale n :=
          monotoneOn_gaussianHullScale_nat (Set.mem_Ici.mpr hk1)
            (Set.mem_Ici.mpr (by omega)) hk.le
        exact ((le_abs_self _).trans (hN k hkN)).trans
          (mul_le_mul_of_nonneg_left hbk (by linarith))
  · rw [subseqMax_def, dite_eq_right hne]
    exact mul_nonneg (by linarith) hb_pos.le

private lemma ae_eventually_lt_subseqMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) {T : Set ℕ} {p : ℝ}
    (hT : Nat.HasAsymptoticDensity T p) (hp : 0 < p) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 1 - ε < subseqMax (fun k ↦ ξ k ω) T n / gaussianHullScale n := by
  classical
  set θ : ℝ := 1 - ε / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  set α : ℝ := 1 - θ ^ 2
  have hα_pos : 0 < α := by dsimp only [α]; nlinarith
  set c : ℝ := p / (2 * √(2 * Real.pi))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set E : ℕ → Set Ω := fun n ↦ {ω | subseqMax (fun k ↦ ξ k ω) T n ≤ (1 - ε) * gaussianHullScale n}
  have hlog_o : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ α) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hα_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop, 2 * Real.log (n : ℝ) / (n : ℝ) ^ α ≤ c := by
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ) ^ α)) atTop (𝓝 0) := by
      simpa using hlog_o.const_mul 2
    filter_upwards [h2.eventually (Iic_mem_nhds hc_pos)] with n hn
    rwa [← mul_div_assoc] at hn
  have hev_b : ∀ᶠ n : ℕ in atTop, 1 ≤ (ε / 2) * gaussianHullScale n :=
    (tendsto_gaussianHullScale_nat_atTop.const_mul_atTop (half_pos hε₀)).eventually
      (eventually_ge_atTop 1)
  have hsum_dom : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr one_lt_two
  have hsum_real : Summable (fun n : ℕ ↦ P.real (E n)) := by
    refine Summable.of_norm_bounded_eventually_nat hsum_dom ?_
    filter_upwards [eventually_ge_atTop 2, hT.eventually_mul_le_card hp,
      hT.eventually_filter_range_nonempty hp, hev_b, hev_log] with n hn2 hcard hne hb_ge hlog_le
    rw [Real.norm_of_nonneg measureReal_nonneg]
    set S : Finset ℕ := (Finset.range n).filter (· ∈ T)
    have : Nonempty S := hne.to_subtype
    set x : ℝ := (1 - ε) * gaussianHullScale n
    have hx_nonneg : 0 ≤ x := mul_nonneg (by linarith) (gaussianHullScale_nonneg n)
    have hE_eq : E n = {ω | (Finset.univ.sup' Finset.univ_nonempty fun i : S ↦ ξ i.1 ω) ≤ x} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, subseqMax_le_iff hne, Finset.sup'_le_iff, Finset.mem_univ,
        Subtype.forall, S, Finset.mem_filter, Finset.mem_range, true_implies, and_imp, x]
    have hindS : iIndepFun (fun i : S ↦ ξ i.1) P := hξ_indep.precomp Subtype.val_injective
    have hlawS : ∀ i : S, HasLaw (ξ i.1) (gaussianReal 0 1) P :=
      fun i ↦ ⟨hξ_meas i.1, hξ_law i.1⟩
    have hprob_eq : P.real (E n) = cdf (gaussianReal 0 1) x ^ S.card := by
      rw [hE_eq, TauCeti.Probability.measureReal_setOf_max_le_iid hindS hlawS x, Fintype.card_coe]
    set q : ℝ := (gaussianReal 0 1).real (Set.Ioi x)
    have hcdf_eq : cdf (gaussianReal 0 1) x = 1 - q := by
      rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    have hx1_le : x + 1 ≤ θ * gaussianHullScale n := by
      dsimp only [x, θ]; linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    have hsq_le : (x + 1) ^ 2 / 2 ≤ θ ^ 2 * Real.log (n : ℝ) := by
      have h1 : (x + 1) ^ 2 ≤ (θ * gaussianHullScale n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx1_le 2
      rw [mul_pow, gaussianHullScale_sq hn1] at h1
      linarith
    have hq_lb : (√(2 * Real.pi))⁻¹ * (n : ℝ) ^ (-θ ^ 2) ≤ q := by
      have htail := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
        (m := 0) 1 hx_nonneg (t := 1)
      rw [one_mul, TauCeti.Probability.gaussianPDFReal_zero_one] at htail
      refine le_trans ?_ htail
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
      linarith
    have hmq_lb : c * (n : ℝ) ^ α ≤ (S.card : ℝ) * q := by
      have hprod : (p / 2 * (n : ℝ)) * ((√(2 * Real.pi))⁻¹ * (n : ℝ) ^ (-θ ^ 2)) ≤
          (S.card : ℝ) * q :=
        mul_le_mul hcard hq_lb (by positivity) (Nat.cast_nonneg _)
      have hrpow : (n : ℝ) * (n : ℝ) ^ (-θ ^ 2) = (n : ℝ) ^ α := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
      calc c * (n : ℝ) ^ α = (p / 2 * (√(2 * Real.pi))⁻¹) * ((n : ℝ) * (n : ℝ) ^ (-θ ^ 2)) := by
            rw [hrpow]; dsimp only [c]; ring
        _ = (p / 2 * (n : ℝ)) * ((√(2 * Real.pi))⁻¹ * (n : ℝ) ^ (-θ ^ 2)) := by ring
        _ ≤ (S.card : ℝ) * q := hprod
    have hlog_bound : 2 * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ α :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos α)).mp hlog_le
    calc P.real (E n) = cdf (gaussianReal 0 1) x ^ S.card := hprob_eq
      _ ≤ Real.exp (-q) ^ S.card :=
          pow_le_pow_left₀ (cdf_nonneg _ x) (hcdf_eq ▸ Real.one_sub_le_exp_neg q) _
      _ = Real.exp (-((S.card : ℝ) * q)) := by rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) ^ (2 : ℝ) := by
          rw [one_div, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]
          congr 1; ring
  have htsum_ne_top : (∑' n : ℕ, P (E n)) ≠ ⊤ := by
    have heq : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) := by
      ext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne_top] with ω hω
  filter_upwards [hω, eventually_ge_atTop 2] with n hnE hn2
  have hb_pos : 0 < gaussianHullScale n := gaussianHullScale_nat_pos hn2
  rw [lt_div_iff₀ hb_pos]
  exact not_le.mp hnE

/-- **Almost-sure extreme limit along positive-density subsets**: if $(\xi_k)_{k \in \mathbb{N}}$
are independent standard Gaussian random variables and $T \subseteq \mathbb{N}$ has asymptotic
natural density $p > 0$, then almost surely
$\max_{k < n,\, k \in T} \xi_k(\omega) / \sqrt{2 \ln n} \to 1$ as $n \to \infty$. -/
theorem tendsto_subseqMax_div_gaussianHullScale_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) {T : Set ℕ} {p : ℝ}
    (hT : Nat.HasAsymptoticDensity T p) (hp : 0 < p) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ subseqMax (fun k ↦ ξ k ω) T n / gaussianHullScale n)
      atTop (𝓝 1) := by
  have hseq : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      1 - 1 / ((m : ℝ) + 2) < subseqMax (fun k ↦ ξ k ω) T n / gaussianHullScale n ∧
        subseqMax (fun k ↦ ξ k ω) T n / gaussianHullScale n ≤ 1 + 1 / ((m : ℝ) + 2) := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have hm_lt : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    filter_upwards [ae_eventually_lt_subseqMax hξ_meas hξ_indep hξ_law hT hp hm_pos hm_lt,
      ae_eventually_subseqMax_le hξ_meas hξ_law T hm_pos] with ω hlo hhi
    exact hlo.and hhi
  rw [← ae_all_iff] at hseq
  filter_upwards [hseq] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_lt : 1 / ((m : ℝ) + 2) < δ := by
    have hm_pos : 0 < (m : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hm_pos]
    have h1 : 1 < δ * (m : ℝ) := (div_lt_iff₀' hδ).mp hm
    nlinarith
  rcases eventually_atTop.mp (hω m) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hlo, hhi⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Symmetry corollary: under the same independent standard Gaussian hypotheses and positive
asymptotic density $p > 0$, almost surely
$\max_{k < n,\, k \in T} (-\xi_k(\omega)) / \sqrt{2 \ln n} \to 1$ as $n \to \infty$. -/
theorem tendsto_subseqMax_neg_div_gaussianHullScale_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) {T : Set ℕ} {p : ℝ}
    (hT : Nat.HasAsymptoticDensity T p) (hp : 0 < p) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ subseqMax (fun k ↦ -ξ k ω) T n / gaussianHullScale n)
      atTop (𝓝 1) := by
  have hneg_meas : ∀ k, AEMeasurable (fun ω ↦ -ξ k ω) P := fun k ↦ (hξ_meas k).neg
  have hneg_indep : iIndepFun (fun k ω ↦ -ξ k ω) P :=
    hξ_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hneg_law : ∀ k, P.map (fun ω ↦ -ξ k ω) = gaussianReal 0 1 := by
    intro k
    have hlaw : HasLaw (-ξ k) (gaussianReal (-0) 1) P :=
      gaussianReal_neg ⟨hξ_meas k, hξ_law k⟩
    change P.map (-ξ k) = gaussianReal 0 1
    rw [hlaw.map_eq, neg_zero]
  exact tendsto_subseqMax_div_gaussianHullScale_ae hneg_meas hneg_indep hneg_law hT hp

/-- Full-prefix extreme limit: for independent standard Gaussian random variables
$(\xi_k)_{k \in \mathbb{N}}$, almost surely $\max_{k < n} \xi_k(\omega) / \sqrt{2 \ln n} \to 1$
as $n \to \infty$. -/
theorem tendsto_max_div_gaussianHullScale_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ subseqMax (fun k ↦ ξ k ω) Set.univ n / gaussianHullScale n)
      atTop (𝓝 1) :=
  tendsto_subseqMax_div_gaussianHullScale_ae hξ_meas hξ_indep hξ_law
    Nat.hasAsymptoticDensity_univ zero_lt_one

/-- Full-prefix absolute-value extreme limit: for independent standard Gaussian random variables
$(\xi_k)_{k \in \mathbb{N}}$, almost surely
$\max_{k < n} \lvert \xi_k(\omega) \rvert / \sqrt{2 \ln n} \to 1$ as $n \to \infty$. -/
theorem tendsto_max_abs_div_gaussianHullScale_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ subseqMax (fun k ↦ |ξ k ω|) Set.univ n / gaussianHullScale n)
      atTop (𝓝 1) := by
  filter_upwards [tendsto_max_div_gaussianHullScale_ae hξ_meas hξ_indep hξ_law,
    tendsto_subseqMax_neg_div_gaussianHullScale_ae hξ_meas hξ_indep hξ_law
      Nat.hasAsymptoticDensity_univ zero_lt_one] with ω hpos hneg
  have hmax : Tendsto (fun n : ℕ ↦
      max (subseqMax (fun k ↦ ξ k ω) Set.univ n / gaussianHullScale n)
        (subseqMax (fun k ↦ -ξ k ω) Set.univ n / gaussianHullScale n)) atTop (𝓝 1) := by
    simpa using hpos.max hneg
  refine hmax.congr fun n ↦ ?_
  rw [subseqMax_abs_eq_max, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (gaussianHullScale_nonneg n))]

/-- Almost-sure existence of an infinite injective sequence of indices at which standard Gaussian
variables exceed half the Gaussian hull scale: for independent standard Gaussian random variables
$(\xi_k)_{k \in \mathbb{N}}$, almost surely there exists an injective map $\varphi : \mathbb{N} \to
\mathbb{N}$ such that $2 \le \varphi(m)$ and
$b(\varphi(m)) / 2 < \lvert \xi_{\varphi(m)}(\omega) \rvert$ for every $m \in \mathbb{N}$. -/
theorem ae_exists_injective_gt_half_gaussianHullScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, AEMeasurable (ξ k) P) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 1) :
    ∀ᵐ ω ∂P, ∃ φ : ℕ → ℕ, Function.Injective φ ∧
      ∀ m : ℕ, 2 ≤ φ m ∧ gaussianHullScale (φ m) / 2 < |ξ (φ m) ω| := by
  classical
  have hblocks : ∀ m : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ subseqMax (fun k ↦ ξ k ω) (Nat.dyadicBlock (m + 2)) n /
        gaussianHullScale n) atTop (𝓝 1) :=
    fun m ↦ tendsto_subseqMax_div_gaussianHullScale_ae hξ_meas hξ_indep hξ_law
      (Nat.hasAsymptoticDensity_dyadicBlock (m + 2)) (Nat.dyadicDensity_pos (m + 2))
  rw [← ae_all_iff] at hblocks
  filter_upwards [hblocks] with ω hω
  have hex : ∀ m : ℕ, ∃ k : ℕ, k ∈ Nat.dyadicBlock (m + 2) ∧
      2 ≤ k ∧ gaussianHullScale k / 2 < |ξ k ω| := by
    intro m
    have hev_gt := (hω m).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hev_ne := (Nat.hasAsymptoticDensity_dyadicBlock (m + 2)).eventually_filter_range_nonempty
      (Nat.dyadicDensity_pos (m + 2))
    obtain ⟨n, ⟨hgt, hne⟩, hn2⟩ :=
      (hev_gt.and hev_ne).and (eventually_ge_atTop 2) |>.exists
    have hb_pos : 0 < gaussianHullScale n := gaussianHullScale_nat_pos hn2
    have hmax_gt : gaussianHullScale n / 2 <
        subseqMax (fun k ↦ ξ k ω) (Nat.dyadicBlock (m + 2)) n := by
      have h := (lt_div_iff₀ hb_pos).mp hgt
      linarith
    rw [subseqMax_eq_max' _ hne] at hmax_gt
    have hmem := Finset.max'_mem
      (((Finset.range n).filter (· ∈ Nat.dyadicBlock (m + 2))).image (fun k ↦ ξ k ω))
      (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨k, hk_filt, hk_eq⟩
    rcases Finset.mem_filter.mp hk_filt with ⟨hk_range, hk_block⟩
    have hk_lt : k < n := Finset.mem_range.mp hk_range
    have hk_ge : 3 ≤ k := by
      have hpow : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 2 m)
      have hblk := Nat.le_of_mem_dyadicBlock hk_block
      omega
    have hbk_le : gaussianHullScale k ≤ gaussianHullScale n :=
      monotoneOn_gaussianHullScale_nat (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) hk_lt.le
    refine ⟨k, hk_block, by omega, ?_⟩
    calc gaussianHullScale k / 2 ≤ gaussianHullScale n / 2 := by linarith
      _ < ξ k ω := hk_eq ▸ hmax_gt
      _ ≤ |ξ k ω| := le_abs_self _
  let φ : ℕ → ℕ := fun m ↦ Classical.choose (hex m)
  refine ⟨φ, ?_, fun m ↦ (Classical.choose_spec (hex m)).2⟩
  intro m₁ m₂ (heq : φ m₁ = φ m₂)
  have h1 : φ m₁ ∈ Nat.dyadicBlock (m₁ + 2) := (Classical.choose_spec (hex m₁)).1
  have h2 : φ m₂ ∈ Nat.dyadicBlock (m₂ + 2) := (Classical.choose_spec (hex m₂)).1
  rw [Nat.mem_dyadicBlock_iff] at h1 h2
  rw [heq] at h1
  omega

/-! ### Part 5: Canonical Kolmogorov standard Gaussian sequence space -/

/-- Canonical Kolmogorov product measure $\bigotimes_{k \in \mathbb{N}} \mathcal{N}(0, 1)$ on
$\mathbb{N} \to \mathbb{R}$. -/
noncomputable def stdGaussianSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Defining formula for `ProbabilityTheory.stdGaussianSeqMeasure`. -/
theorem stdGaussianSeqMeasure_def :
    stdGaussianSeqMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  rfl

/-- `ProbabilityTheory.stdGaussianSeqMeasure` is a probability measure on $\mathbb{N} \to
\mathbb{R}$. -/
instance instIsProbabilityMeasureStdGaussianSeqMeasure :
    IsProbabilityMeasure stdGaussianSeqMeasure := by
  rw [stdGaussianSeqMeasure_def]
  infer_instance

/-- Coordinate projections $\omega \mapsto \omega_k$ are mutually independent under
`ProbabilityTheory.stdGaussianSeqMeasure`. -/
theorem iIndepFun_eval_stdGaussianSeqMeasure :
    iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) stdGaussianSeqMeasure := by
  rw [stdGaussianSeqMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Every coordinate projection $\omega \mapsto \omega_k$ has standard Gaussian distribution
`gaussianReal 0 1` under `ProbabilityTheory.stdGaussianSeqMeasure`. -/
theorem map_eval_stdGaussianSeqMeasure (k : ℕ) :
    stdGaussianSeqMeasure.map (fun ω ↦ ω k) = gaussianReal 0 1 := by
  rw [stdGaussianSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) k

end ProbabilityTheory

end Papers.«arxiv_2604_09092»
