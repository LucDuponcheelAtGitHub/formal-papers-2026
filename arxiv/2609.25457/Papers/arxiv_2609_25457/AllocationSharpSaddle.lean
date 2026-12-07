module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Allocation
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import PaperLib.Probability.GeneratingFunction.Darroch
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergence
import Papers.arxiv_2609_25457.AllocationPrimeSums
import Papers.arxiv_2609_25457.PrimeEstimates
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Saddle-Point Equation and Probabilistic Reduction for Sharp Allocation

Formalizes the tilted log-partition function $F_L(T)$, the mean function $\mu_L(T)$, existence and
uniqueness of the saddle-point parameter $T_{K,L} > 0$ solving $\mu_L(T_{K,L}) = K$, Darroch's
mode-and-Chebyshev lower bound $\mathbb{P}(Y = K) \ge \frac{3}{20\sqrt{K}}$ for finite
integer-mean Poisson–binomial sums, the mean-preserving finite approximation $X_n$, and the
probabilistic reduction
$$-\log Z_{s,K}(L) = s K \log T_{K,L} - F_L(T_{K,L}) - \log(K!) + O(\log K)$$
with explicit absolute error in $[0, \tfrac{1}{2}\log K + \log(20/3)]$, from Section 4.2 of
Francesco Cellarosi, *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Tilted generating functions**: `allocLogPartition`, `allocLogPartition_def`, `allocMean`,
  `allocMean_def`, `summable_allocLogPartition`, `summable_allocMean`.
- **Saddle point $T_{K,L}$**: `allocMean_strictMonoOn`, `continuousOn_allocMean`,
  `tendsto_allocMean_zero`, `tendsto_allocMean_atTop`, `existsUnique_allocMean_eq`, `allocSaddle`,
  `allocSaddle_pos`, `allocMean_allocSaddle`, `allocSaddle_eq_of_allocMean_eq`.
- **Probabilistic point-mass bound & reduction**: `poissonBinomial_mode_real_singleton_ge`,
  `allocProbMass_mem_Icc`, `neg_log_totalAllocWeight_saddle_bounds`.

## Source correspondence

`power_free_lattice_holes_v56.tex`, Section 4.2 (lines 1698–1847):
- `\label{eq:allocation-F-definition}`, `\label{eq:allocation-mu-definition}`: `allocLogPartition`,
  `allocMean`, `summable_allocLogPartition`, `summable_allocMean`.
- `\label{eq:allocation-mean-condition}`: `existsUnique_allocMean_eq`, `allocSaddle`,
  `allocSaddle_pos`, `allocMean_allocSaddle`.
- `\label{eq:allocation-finite-concentration}`, `\label{eq:allocation-finite-point-mass}`:
  `poissonBinomial_mode_real_singleton_ge`.
- `\label{eq:allocation-point-mass}`, `\label{eq:allocation-probabilistic-reduction}`:
  `allocProbMass_mem_Icc`, `neg_log_totalAllocWeight_saddle_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### Tilted log-partition function $F_L(T)$ and mean $\mu_L(T)$ -/

section TiltedFunctions

/-- The tilted log-partition sum $F_L(T) = \sum_{p > L} \log(1 + (T / p)^s)$. -/
noncomputable def allocLogPartition (s L T : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if L < ((p : ℕ) : ℝ) then Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s) else 0

/-- Unfolding lemma for `allocLogPartition`. -/
theorem allocLogPartition_def (s L T : ℝ) :
    allocLogPartition s L T =
      ∑' p : Nat.Primes,
        if L < ((p : ℕ) : ℝ) then Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s) else 0 := by rfl

/-- The tilted Bernoulli mean $\mu_L(T) = \sum_{p > L} \frac{T^s}{p^s + T^s}$. -/
noncomputable def allocMean (s L T : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if L < ((p : ℕ) : ℝ) then T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s) else 0

/-- Unfolding lemma for `allocMean`. -/
theorem allocMean_def (s L T : ℝ) :
    allocMean s L T =
      ∑' p : Nat.Primes,
        if L < ((p : ℕ) : ℝ) then T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s) else 0 := by rfl

/-- Summability of the truncated log-partition series $F_L(T)$ for $s > 1$ and $T > 0$. -/
theorem summable_allocLogPartition {s : ℝ} (hs : 1 < s) (L : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable (fun p : Nat.Primes ↦
      if L < ((p : ℕ) : ℝ) then Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s) else 0) := by
  refine (summable_allocKernelG_prime hs hT).of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs
    · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      exact Real.log_nonneg (by linarith [Real.rpow_pos_of_pos (div_pos hT hp) s])
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      exact Real.log_nonneg (by linarith [Real.rpow_pos_of_pos (div_pos hT hp) s])

/-- Summability of the truncated mean series $\mu_L(T)$ for $s > 1$ and $T > 0$. -/
theorem summable_allocMean {s : ℝ} (hs : 1 < s) (L : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable (fun p : Nat.Primes ↦
      if L < ((p : ℕ) : ℝ) then T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s) else 0) := by
  refine (summable_allocKernelH_prime hs hT).of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs
    · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s]
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s]

private lemma nthPrimeAbove_injective (L : ℝ) : Function.Injective (nthPrimeAbove L) := by
  intro i j hij
  exact (nthPrimeAbove_strictMono L).injective (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) hij)

private lemma nthPrimeAbove_surjective (L : ℝ) {p : Nat.Primes} (hp : L < ((p : ℕ) : ℝ)) :
    ∃ i : ℕ, nthPrimeAbove L i = p := by
  have hmem : (p : ℕ) ∈ Set.ofPred (fun q : ℕ ↦ q.Prime ∧ L < (q : ℝ)) := ⟨p.2, hp⟩
  refine ⟨Nat.count (fun q : ℕ ↦ q.Prime ∧ L < (q : ℝ)) (p : ℕ), ?_⟩
  apply Nat.Primes.coe_nat_injective
  rw [coe_nthPrimeAbove]
  exact Nat.nth_count hmem

private noncomputable def nthPrimeAboveEquiv (L : ℝ) :
    ℕ ≃ {p : Nat.Primes // L < ((p : ℕ) : ℝ)} :=
  Equiv.ofBijective (fun i ↦ ⟨nthPrimeAbove L i, lt_nthPrimeAbove L i⟩)
    ⟨fun _ _ h ↦ nthPrimeAbove_injective L (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, hi⟩ := nthPrimeAbove_surjective L hp
        exact ⟨i, Subtype.ext hi⟩⟩

private lemma allocMean_eq_tsum_nthPrimeAbove (s L T : ℝ) :
    allocMean s L T =
      ∑' i : ℕ, T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s) := by
  rw [allocMean_def]
  have hind : (fun p : Nat.Primes ↦
      if L < ((p : ℕ) : ℝ) then T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s) else 0) =
      Set.indicator {p : Nat.Primes | L < ((p : ℕ) : ℝ)}
        (fun p : Nat.Primes ↦ T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s)) := by
    funext p; simp [Set.indicator_apply]
  rw [hind, ← _root_.tsum_subtype]
  exact ((nthPrimeAboveEquiv L).tsum_eq
    (fun p : {p : Nat.Primes // L < ((p : ℕ) : ℝ)} ↦
      T ^ s / (((p.1 : ℕ) : ℝ) ^ s + T ^ s))).symm

private lemma allocLogPartition_eq_tsum_nthPrimeAbove (s L T : ℝ) :
    allocLogPartition s L T =
      ∑' i : ℕ, Real.log (1 + (T / ((nthPrimeAbove L i : ℕ) : ℝ)) ^ s) := by
  rw [allocLogPartition_def]
  have hind : (fun p : Nat.Primes ↦
      if L < ((p : ℕ) : ℝ) then Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s) else 0) =
      Set.indicator {p : Nat.Primes | L < ((p : ℕ) : ℝ)}
        (fun p : Nat.Primes ↦ Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)) := by
    funext p; simp [Set.indicator_apply]
  rw [hind, ← _root_.tsum_subtype]
  exact ((nthPrimeAboveEquiv L).tsum_eq
    (fun p : {p : Nat.Primes // L < ((p : ℕ) : ℝ)} ↦
      Real.log (1 + (T / ((p.1 : ℕ) : ℝ)) ^ s))).symm

private lemma summable_allocMean_nthPrimeAbove {s : ℝ} (hs : 1 < s) (L : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable (fun i : ℕ ↦ T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s)) :=
  (summable_allocKernelH_prime hs hT).comp_injective (nthPrimeAbove_injective L)

private lemma summable_allocLogPartition_nthPrimeAbove {s : ℝ} (hs : 1 < s) (L : ℝ)
    {T : ℝ} (hT : 0 < T) :
    Summable (fun i : ℕ ↦ Real.log (1 + (T / ((nthPrimeAbove L i : ℕ) : ℝ)) ^ s)) :=
  (summable_allocKernelG_prime hs hT).comp_injective (nthPrimeAbove_injective L)

private lemma theta_strictMono {s p T₁ T₂ : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    T₁ ^ s / (p ^ s + T₁ ^ s) < T₂ ^ s / (p ^ s + T₂ ^ s) := by
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have hpow : T₁ ^ s < T₂ ^ s := Real.rpow_lt_rpow hT₁.le hT hs
  have hp_pow : 0 < p ^ s := Real.rpow_pos_of_pos hp s
  have h1 : 0 < p ^ s + T₁ ^ s := add_pos hp_pow (Real.rpow_pos_of_pos hT₁ s)
  have h2 : 0 < p ^ s + T₂ ^ s := add_pos hp_pow (Real.rpow_pos_of_pos hT₂ s)
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Strict monotonicity of $T \mapsto \mu_L(T)$ on $(0, \infty)$ for $s > 1$. -/
theorem allocMean_strictMonoOn {s : ℝ} (hs : 1 < s) (L : ℝ) :
    StrictMonoOn (allocMean s L) (Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [allocMean_eq_tsum_nthPrimeAbove, allocMean_eq_tsum_nthPrimeAbove]
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsum1 := summable_allocMean_nthPrimeAbove hs L hT₁
  have hsum2 := summable_allocMean_nthPrimeAbove hs L hT₂
  refine Summable.tsum_lt_tsum (i := 0) (fun i ↦ ?_) ?_ hsum1 hsum2
  · exact (theta_strictMono hs0 (by exact_mod_cast (nthPrimeAbove L i).2.pos) hT₁ hlt).le
  · exact theta_strictMono hs0 (by exact_mod_cast (nthPrimeAbove L 0).2.pos) hT₁ hlt

/-- Continuity of $T \mapsto \mu_L(T)$ on $(0, \infty)$ for $s > 1$. -/
theorem continuousOn_allocMean {s : ℝ} (hs : 1 < s) (L : ℝ) :
    ContinuousOn (allocMean s L) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨T, hT⟩ ↦ ?_
  have hT_pos : 0 < T := hT
  have hs0 : 0 < s := zero_lt_one.trans hs
  let M : ℝ := T + 1
  have hM : 0 < M := by linarith
  have hcont_on : ContinuousOn (allocMean s L) (Ioo 0 M) := by
    have hfun : ∀ x ∈ Ioo 0 M, allocMean s L x =
        ∑' i : ℕ, x ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s) :=
      fun x _ ↦ allocMean_eq_tsum_nthPrimeAbove s L x
    refine ContinuousOn.congr ?_ hfun
    let u : ℕ → ℝ := fun i ↦ M ^ s * (((nthPrimeAbove L i : ℕ) : ℝ) ^ s)⁻¹
    have hu : Summable u := by
      have hbase : Summable (fun p : Nat.Primes ↦ M ^ s * (((p : ℕ) : ℝ) ^ s)⁻¹) :=
        ((summable_prime_gt_rpow_inv 0 hs).mul_left (M ^ s)).congr fun p ↦ by
          have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
          simp [hp]
      exact hbase.comp_injective (nthPrimeAbove_injective L)
    have hcont_i : ∀ i : ℕ,
        ContinuousOn (fun x : ℝ ↦ x ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s))
          (Ioo 0 M) := fun i x hx ↦ by
      have hp : (0 : ℝ) < ((nthPrimeAbove L i : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L i).2.pos
      have hx_pos : 0 < x := hx.1
      have hden : ((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s ≠ 0 :=
        (add_pos (Real.rpow_pos_of_pos hp s) (Real.rpow_pos_of_pos hx_pos s)).ne'
      have hpow : ContinuousAt (fun t : ℝ ↦ t ^ s) x :=
        Real.continuousAt_rpow_const x s (Or.inl hx_pos.ne')
      exact (hpow.div (continuousAt_const.add hpow) hden).continuousWithinAt
    have hbound : ∀ i : ℕ, ∀ x ∈ Ioo 0 M,
        ‖x ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s)‖ ≤ u i := fun i x hx ↦ by
      have hp : (0 : ℝ) < ((nthPrimeAbove L i : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L i).2.pos
      have hx_pos : 0 < x := hx.1
      have hnonneg : 0 ≤ x ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s) := by
        positivity [Real.rpow_pos_of_pos hx_pos s, Real.rpow_pos_of_pos hp s]
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_eq_mul_inv]
      have h1 : x ^ s ≤ M ^ s := Real.rpow_le_rpow hx_pos.le hx.2.le hs0.le
      have h2 : (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s)⁻¹ ≤
          (((nthPrimeAbove L i : ℕ) : ℝ) ^ s)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hp s) (by linarith [Real.rpow_pos_of_pos hx_pos s])
      have hden_nn : 0 ≤ (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + x ^ s)⁻¹ := by
        positivity [Real.rpow_pos_of_pos hp s, Real.rpow_pos_of_pos hx_pos s]
      exact mul_le_mul h1 h2 hden_nn (Real.rpow_pos_of_pos hM s).le
    have hlim : Continuous (fun x : Ioo 0 M ↦
        ∑' i : ℕ, (x : ℝ) ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + (x : ℝ) ^ s)) :=
      continuous_tsum (fun i ↦ (continuousOn_iff_continuous_domRestrict.mp (hcont_i i))) hu
        (fun i x ↦ hbound i x x.2)
    exact continuousOn_iff_continuous_domRestrict.mpr hlim
  have hca : ContinuousAt (allocMean s L) T :=
    hcont_on.continuousAt (Ioo_mem_nhds hT_pos (by linarith : T < M))
  exact hca.comp continuous_subtype_val.continuousAt

/-- Right limit $\lim_{T \downarrow 0} \mu_L(T) = 0$ for $s > 1$. -/
theorem tendsto_allocMean_zero {s : ℝ} (hs : 1 < s) (L : ℝ) :
    Tendsto (allocMean s L) (𝓝[>] 0) (𝓝 0) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  let S : ℝ := ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ s)⁻¹
  have hS_sum : Summable (fun p : Nat.Primes ↦ (((p : ℕ) : ℝ) ^ s)⁻¹) :=
    (summable_prime_gt_rpow_inv 0 hs).congr fun p ↦ by
      have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      simp [hp]
  have hlo : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 ≤ allocMean s L T := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    rw [allocMean_def]
    refine tsum_nonneg fun p ↦ ?_
    split_ifs
    · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s]
    · exact le_rfl
  have hhi : ∀ᶠ T in 𝓝[>] (0 : ℝ), allocMean s L T ≤ T ^ s * S := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    rw [allocMean_def, ← tsum_mul_left]
    refine (summable_allocMean hs L hT).tsum_le_tsum (fun p ↦ ?_) (hS_sum.mul_left (T ^ s))
    have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    split_ifs
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.rpow_pos_of_pos hp s) (by linarith [Real.rpow_pos_of_pos hT s]))
        (Real.rpow_pos_of_pos hT s).le
    · positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s]
  have hpow0 : Tendsto (fun T : ℝ ↦ T ^ s * S) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ T ^ s) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hs0.ne'] using
        (Real.continuousAt_rpow_const 0 s (Or.inr hs0.le)).tendsto
    simpa using (h1.mono_left nhdsWithin_le_nhds).mul_const S
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 hlo hhi

/-- Upper divergence $\lim_{T \to \infty} \mu_L(T) = \infty$ for $s > 1$. -/
theorem tendsto_allocMean_atTop {s : ℝ} (hs : 1 < s) (L : ℝ) :
    Tendsto (allocMean s L) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let N : ℕ := Nat.ceil (max B 0) + 1
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hterm : ∀ i : ℕ,
      Tendsto (fun T : ℝ ↦ T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s))
        atTop (𝓝 1) := fun i ↦ by
    have hp : (0 : ℝ) < ((nthPrimeAbove L i : ℕ) : ℝ) :=
      by exact_mod_cast (nthPrimeAbove L i).2.pos
    have hinv : Tendsto (fun T : ℝ ↦ ((nthPrimeAbove L i : ℕ) : ℝ) ^ s / T ^ s) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ T ^ s) atTop atTop := tendsto_rpow_atTop hs0
      exact tendsto_const_nhds.div_atTop h1
    have hlim : Tendsto (fun T : ℝ ↦ (1 + ((nthPrimeAbove L i : ℕ) : ℝ) ^ s / T ^ s)⁻¹)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add hinv).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hTs : 0 < T ^ s := Real.rpow_pos_of_pos hT s
    have hden : ((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos hp s) hTs).ne'
    field_simp [hTs.ne', hden]; ring
  have hsum_lim : ∀ M : ℕ, Tendsto (fun T : ℝ ↦
      ∑ i ∈ Finset.range M, T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s))
      atTop (𝓝 (M : ℝ)) := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ, Nat.cast_succ]
      exact ih.add (hterm m)
  have hB_lt : B < (N : ℝ) := by
    have h1 : B ≤ (Nat.ceil (max B 0) : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    dsimp only [N]; push_cast; linarith
  have hev : ∀ᶠ T in atTop,
      B ≤ ∑ i ∈ Finset.range N, T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s) :=
    ((hsum_lim N).eventually (Ioi_mem_nhds hB_lt)).mono fun _ h ↦ h.le
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨hB_le, hT_pos⟩ := hT₀ T hT
  rw [allocMean_eq_tsum_nthPrimeAbove]
  exact hB_le.trans ((summable_allocMean_nthPrimeAbove hs L hT_pos).sum_le_tsum (Finset.range N)
    fun i _ ↦ by
      have hp : (0 : ℝ) < ((nthPrimeAbove L i : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L i).2.pos
      positivity [Real.rpow_pos_of_pos hT_pos s, Real.rpow_pos_of_pos hp s])

/-- Existence and uniqueness of the saddle point $T_{K,L} > 0$ solving $\mu_L(T) = K$
(`eq:allocation-mean-condition`) for $s > 1$ and $K \ge 1$. -/
theorem existsUnique_allocMean_eq {s : ℝ} (hs : 1 < s) (L : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∃! T : ℝ, 0 < T ∧ allocMean s L T = (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  obtain ⟨a, ha_pos, ha_lt⟩ : ∃ a : ℝ, 0 < a ∧ allocMean s L a < (K : ℝ) := by
    have hev : {T : ℝ | allocMean s L T < (K : ℝ)} ∈ 𝓝[>] (0 : ℝ) :=
      (tendsto_allocMean_zero hs L).eventually (Iio_mem_nhds hK_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨δ / 2, half_pos hδ_pos, hδ ⟨?_, half_pos hδ_pos⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨b, hb_gt, hb_ge⟩ : ∃ b : ℝ, a < b ∧ (K : ℝ) ≤ allocMean s L b := by
    have hev := ((tendsto_allocMean_atTop hs L).eventually (eventually_ge_atTop (K : ℝ))).and
      (eventually_gt_atTop a)
    obtain ⟨b, hb⟩ := hev.exists
    exact ⟨b, hb.2, hb.1⟩
  have hcont : ContinuousOn (allocMean s L) (Icc a b) :=
    (continuousOn_allocMean hs L).mono fun x hx ↦ ha_pos.trans_le hx.1
  have hmem : (K : ℝ) ∈ Icc (allocMean s L a) (allocMean s L b) := ⟨ha_lt.le, hb_ge⟩
  obtain ⟨T, hT_Icc, hT_eq⟩ := intermediate_value_Icc hb_gt.le hcont hmem
  refine ⟨T, ⟨ha_pos.trans_le hT_Icc.1, hT_eq⟩, ?_⟩
  rintro T' ⟨hT'_pos, hT'_eq⟩
  exact (allocMean_strictMonoOn hs L).injOn hT'_pos (ha_pos.trans_le hT_Icc.1)
    (hT'_eq.trans hT_eq.symm)

/-- The unique saddle-point parameter $T_{K,L} > 0$ satisfying $\mu_L(T_{K,L}) = K$ for $s > 1$
and $K \ge 1$ (defaulting to $1$ outside that domain). -/
noncomputable def allocSaddle (s L : ℝ) (K : ℕ) : ℝ :=
  if h : 1 < s ∧ 1 ≤ K then (existsUnique_allocMean_eq h.1 L h.2).exists.choose else 1

/-- Positivity of the saddle-point parameter $T_{K,L}$ for $s > 1$ and $K \ge 1$. -/
theorem allocSaddle_pos {s : ℝ} (hs : 1 < s) (L : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    0 < allocSaddle s L K := by
  have h : 1 < s ∧ 1 ≤ K := ⟨hs, hK⟩
  simpa [allocSaddle, h] using (existsUnique_allocMean_eq hs L hK).exists.choose_spec.1

/-- Saddle-point equation $\mu_L(T_{K,L}) = K$ for $s > 1$ and $K \ge 1$. -/
theorem allocMean_allocSaddle {s : ℝ} (hs : 1 < s) (L : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    allocMean s L (allocSaddle s L K) = (K : ℝ) := by
  have h : 1 < s ∧ 1 ≤ K := ⟨hs, hK⟩
  simpa [allocSaddle, h] using (existsUnique_allocMean_eq hs L hK).exists.choose_spec.2

/-- Uniqueness characterization of `allocSaddle`: any $T > 0$ solving $\mu_L(T) = K$ equals
`allocSaddle s L K`. -/
theorem allocSaddle_eq_of_allocMean_eq {s : ℝ} (hs : 1 < s) (L : ℝ) {K : ℕ} (hK : 1 ≤ K)
    {T : ℝ} (hT : 0 < T) (hmean : allocMean s L T = (K : ℝ)) :
    T = allocSaddle s L K :=
  (existsUnique_allocMean_eq hs L hK).unique ⟨hT, hmean⟩
    ⟨allocSaddle_pos hs L hK, allocMean_allocSaddle hs L hK⟩

end TiltedFunctions

/-! ### Finite Poisson–binomial mode lower bound via Darroch and Chebyshev -/

section FinitePointMass

private lemma sum_poissonBinomialMeasure_real_singleton {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (TauCeti.Probability.poissonBinomialMeasure p).real {k} = 1 := by
  classical
  simp_rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  have hpart :
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
          (TauCeti.Probability.poissonBinomialWeight p s : ℝ) =
        ∑ s : Finset ι, (TauCeti.Probability.poissonBinomialWeight p s : ℝ) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_univ, iff_true]
      exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s), rfl⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [hpart]
  exact_mod_cast TauCeti.Probability.sum_poissonBinomialWeight p

private lemma sum_sq_sub_mul_poissonBinomialMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {K : ℕ} (hsum : ∑ i : ι, (p i : ℝ) = (K : ℝ)) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((k : ℝ) - (K : ℝ)) ^ 2 * (TauCeti.Probability.poissonBinomialMeasure p).real {k} =
      ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) := by
  classical
  let μ := TauCeti.Probability.poissonBinomialMeasure p
  let ν := μ.map (Nat.cast : ℕ → ℝ)
  have hvar : variance id ν = ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) :=
    TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure p
  have hmean : ∫ x : ℝ, x ∂ν = (K : ℝ) := by
    rw [TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure, hsum]
  have hvar_int : variance id ν = ∫ x : ℝ, (x - (K : ℝ)) ^ 2 ∂ν := by
    rw [variance_eq_integral (measurable_id.aemeasurable)]
    simp [hmean]
  have hint_eq : ∫ x : ℝ, (x - (K : ℝ)) ^ 2 ∂ν =
      ∑ s : Finset ι, (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
        ((s.card : ℝ) - (K : ℝ)) ^ 2 := by
    rw [integral_map Measurable.of_discrete.aemeasurable
        (TauCeti.Probability.integrable_map_cast_poissonBinomialMeasure _ p).aestronglyMeasurable,
      TauCeti.Probability.integral_poissonBinomialMeasure]
    simp only [smul_eq_mul]
  rw [← hvar, hvar_int, hint_eq]
  have hpart :
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ((k : ℝ) - (K : ℝ)) ^ 2 *
          ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
            (TauCeti.Probability.poissonBinomialWeight p s : ℝ) =
        ∑ s : Finset ι, (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
          ((s.card : ℝ) - (K : ℝ)) ^ 2 := by
    have h1 : ∀ k ∈ Finset.range (Fintype.card ι + 1),
        ((k : ℝ) - (K : ℝ)) ^ 2 *
          ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
            (TauCeti.Probability.poissonBinomialWeight p s : ℝ) =
          ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
            (TauCeti.Probability.poissonBinomialWeight p s : ℝ) * ((s.card : ℝ) - (K : ℝ)) ^ 2 := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [(Finset.mem_powersetCard.mp hs).2, mul_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
    · congr 1
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_univ, iff_true]
      exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_univ s), rfl⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  simpa [TauCeti.Probability.poissonBinomialMeasure_real_singleton] using hpart

/-- Finite Poisson–binomial point-mass lower bound (`eq:allocation-finite-point-mass`):
for any finite family of independent Bernoulli trials with integer mean $K \ge 1$, Darroch's mode
theorem and Chebyshev's inequality give $\mathbb{P}(Y = K) \ge \frac{3}{20\sqrt{K}}$. -/
theorem poissonBinomial_mode_real_singleton_ge {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {K : ℕ} (hK : 1 ≤ K) (hsum : ∑ i : ι, (p i : ℝ) = (K : ℝ)) :
    3 / (20 * √(K : ℝ)) ≤ (TauCeti.Probability.poissonBinomialMeasure p).real {K} := by
  let μ := TauCeti.Probability.poissonBinomialMeasure p
  have hmode : IsDiscreteMode μ K := isDiscreteMode_poissonBinomial_of_sum_eq hsum
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsqrtK_ge1 : (1 : ℝ) ≤ √(K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hsqrtK_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
  let R := Finset.range (Fintype.card ι + 1)
  let A := R.filter fun k : ℕ ↦ |(k : ℝ) - (K : ℝ)| < 2 * √(K : ℝ)
  let B := R.filter fun k : ℕ ↦ ¬ (|(k : ℝ) - (K : ℝ)| < 2 * √(K : ℝ))
  have hsum_total : ∑ k ∈ R, μ.real {k} = 1 := sum_poissonBinomialMeasure_real_singleton p
  have hsplit : ∑ k ∈ A, μ.real {k} + ∑ k ∈ B, μ.real {k} = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_total]
  have hvar_le : ∑ k ∈ R, ((k : ℝ) - (K : ℝ)) ^ 2 * μ.real {k} ≤ (K : ℝ) := by
    rw [sum_sq_sub_mul_poissonBinomialMeasure p hsum, ← hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
    have hp1 : 1 - (p i : ℝ) ≤ 1 := by linarith
    nlinarith
  have hB_le : ∑ k ∈ B, μ.real {k} ≤ 1 / 4 := by
    have h4K : 4 * (K : ℝ) * ∑ k ∈ B, μ.real {k} ≤ (K : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ B, 4 * (K : ℝ) * μ.real {k}
          ≤ ∑ k ∈ B, ((k : ℝ) - (K : ℝ)) ^ 2 * μ.real {k} := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ge : 2 * √(K : ℝ) ≤ |(k : ℝ) - (K : ℝ)| := not_lt.mp (Finset.mem_filter.mp hk).2
            have hsq : 4 * (K : ℝ) ≤ ((k : ℝ) - (K : ℝ)) ^ 2 := by
              have h1 : (2 * √(K : ℝ)) ^ 2 ≤ |(k : ℝ) - (K : ℝ)| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hk_ge 2
              rw [mul_pow, Real.sq_sqrt hK_pos.le, sq_abs] at h1
              linarith
            exact mul_le_mul_of_nonneg_right hsq measureReal_nonneg
        _ ≤ ∑ k ∈ R, ((k : ℝ) - (K : ℝ)) ^ 2 * μ.real {k} :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg (sq_nonneg _) measureReal_nonneg
        _ ≤ (K : ℝ) := hvar_le
    nlinarith
  have hA_ge : 3 / 4 ≤ ∑ k ∈ A, μ.real {k} := by linarith
  have hcardA : (A.card : ℝ) ≤ 4 * √(K : ℝ) + 1 := by
    by_cases hne : A.Nonempty
    · let m := A.min' hne
      let M := A.max' hne
      have hmA : m ∈ A := Finset.min'_mem A hne
      have hMA : M ∈ A := Finset.max'_mem A hne
      have hm_lt : |(m : ℝ) - (K : ℝ)| < 2 * √(K : ℝ) := (Finset.mem_filter.mp hmA).2
      have hM_lt : |(M : ℝ) - (K : ℝ)| < 2 * √(K : ℝ) := (Finset.mem_filter.mp hMA).2
      have hmM : m ≤ M := Finset.min'_le A M hMA
      have hsub : A ⊆ Finset.Icc m M := fun k hk ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le A k hk, Finset.le_max' A k hk⟩
      have hcard_le : A.card ≤ M - m + 1 := by
        have h1 : A.card ≤ M + 1 - m := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
        omega
      have hcast : (A.card : ℝ) ≤ (M : ℝ) - (m : ℝ) + 1 := by
        have h1 : (A.card : ℝ) ≤ ((M - m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rw [Nat.cast_add, Nat.cast_sub hmM, Nat.cast_one] at h1
        exact h1
      rw [abs_lt] at hm_lt hM_lt
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hA_le : ∑ k ∈ A, μ.real {k} ≤ (A.card : ℝ) * μ.real {K} := by
    calc ∑ k ∈ A, μ.real {k}
        ≤ ∑ _k ∈ A, μ.real {K} := Finset.sum_le_sum fun k _ ↦ isDiscreteMode_iff.mp hmode k
      _ = (A.card : ℝ) * μ.real {K} := by rw [Finset.sum_const, nsmul_eq_mul]
  have h5_le : 3 / 4 ≤ (5 * √(K : ℝ)) * μ.real {K} := by
    have h41 : 4 * √(K : ℝ) + 1 ≤ 5 * √(K : ℝ) := by linarith
    calc 3 / 4 ≤ (A.card : ℝ) * μ.real {K} := hA_ge.trans hA_le
      _ ≤ (4 * √(K : ℝ) + 1) * μ.real {K} := mul_le_mul_of_nonneg_right hcardA measureReal_nonneg
      _ ≤ (5 * √(K : ℝ)) * μ.real {K} := mul_le_mul_of_nonneg_right h41 measureReal_nonneg
  rw [div_le_iff₀ (by positivity : 0 < 20 * √(K : ℝ))]
  linarith

end FinitePointMass

/-! ### Finite approximation $X_n$ and probabilistic reduction for $-\log Z_{s,K}(L)$ -/

section ProbabilisticReduction

private noncomputable def thetaUnitInterval (s : ℝ) {T : ℝ} (hT : 0 < T) (L : ℝ) (j : ℕ) :
    unitInterval :=
  ⟨T ^ s / (((nthPrimeAbove L j : ℕ) : ℝ) ^ s + T ^ s), by
    have hp : (0 : ℝ) < ((nthPrimeAbove L j : ℕ) : ℝ) :=
      by exact_mod_cast (nthPrimeAbove L j).2.pos
    have hTs : 0 < T ^ s := Real.rpow_pos_of_pos hT s
    have hps : 0 < ((nthPrimeAbove L j : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hp s
    exact ⟨by positivity, (div_le_one (add_pos hps hTs)).mpr (by linarith)⟩⟩

private lemma poissonBinomialMeasure_thetaUnitInterval_singleton {s T : ℝ} (hT : 0 < T)
    (L : ℝ) (n K : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure (fun j : Fin n ↦ thetaUnitInterval s hT L j)).real
        {K} =
      T ^ (s * (K : ℝ)) *
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
          ∏ j ∈ S, ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s)) *
        Real.exp (-∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s)) := by
  let θ : Fin n → unitInterval := fun j ↦ thetaUnitInterval s hT L j
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
      (TauCeti.Probability.poissonBinomialWeight θ S : ℝ) =
        T ^ (s * (K : ℝ)) * (∏ j ∈ S, ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s)) *
          Real.exp (-∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s)) := by
    intro S hS
    have hcard : S.card = K := (Finset.mem_powersetCard.mp hS).2
    rw [TauCeti.Probability.poissonBinomialWeight_def]
    push_cast
    have hcomp : ∀ j : Fin n,
        (1 : ℝ) - (θ j : ℝ) =
          (((nthPrimeAbove L j : ℕ) : ℝ) ^ s) /
            (((nthPrimeAbove L j : ℕ) : ℝ) ^ s + T ^ s) := fun j ↦ by
      have hp : (0 : ℝ) < ((nthPrimeAbove L j : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L j).2.pos
      have hden : ((nthPrimeAbove L j : ℕ) : ℝ) ^ s + T ^ s ≠ 0 :=
        (add_pos (Real.rpow_pos_of_pos hp s) (Real.rpow_pos_of_pos hT s)).ne'
      simp only [θ, thetaUnitInterval]
      field_simp [hden]; ring
    have hcomp_pos : ∀ j : Fin n, 0 < (1 : ℝ) - (θ j : ℝ) := fun j ↦ by
      rw [hcomp j]
      have hp : (0 : ℝ) < ((nthPrimeAbove L j : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L j).2.pos
      positivity [Real.rpow_pos_of_pos hp s, Real.rpow_pos_of_pos hT s]
    have hratio : ∀ j : Fin n, (θ j : ℝ) / ((1 : ℝ) - (θ j : ℝ)) =
        T ^ s * ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s) := fun j ↦ by
      rw [hcomp j]
      have hp : (0 : ℝ) < ((nthPrimeAbove L j : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L j).2.pos
      have hps : 0 < ((nthPrimeAbove L j : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hp s
      have hden : ((nthPrimeAbove L j : ℕ) : ℝ) ^ s + T ^ s ≠ 0 :=
        (add_pos hps (Real.rpow_pos_of_pos hT s)).ne'
      simp only [θ, thetaUnitInterval]
      rw [Real.rpow_neg hp.le]
      field_simp [hps.ne', hden]
    have hprod_compl : (∏ j : Fin n, ((1 : ℝ) - (θ j : ℝ))) =
        Real.exp (-∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hcomp j, Real.exp_neg, Real.exp_log]
      · have hp : (0 : ℝ) < ((nthPrimeAbove L j : ℕ) : ℝ) :=
          by exact_mod_cast (nthPrimeAbove L j).2.pos
        have hps : 0 < ((nthPrimeAbove L j : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hp s
        have hden : ((nthPrimeAbove L j : ℕ) : ℝ) ^ s + T ^ s ≠ 0 :=
          (add_pos hps (Real.rpow_pos_of_pos hT s)).ne'
        rw [Real.div_rpow hT.le hp.le]
        field_simp [hps.ne', hden]
      · have hp : (0 : ℝ) < ((nthPrimeAbove L j : ℕ) : ℝ) :=
          by exact_mod_cast (nthPrimeAbove L j).2.pos
        positivity [Real.rpow_pos_of_pos (div_pos hT hp) s]
    have hsplit_prod : (∏ j ∈ S, (θ j : ℝ)) * (∏ j ∈ Sᶜ, ((1 : ℝ) - (θ j : ℝ))) =
        (∏ j ∈ S, ((θ j : ℝ) / ((1 : ℝ) - (θ j : ℝ)))) *
          (∏ j : Fin n, ((1 : ℝ) - (θ j : ℝ))) := by
      have h1 : (∏ j : Fin n, ((1 : ℝ) - (θ j : ℝ))) =
          (∏ j ∈ S, ((1 : ℝ) - (θ j : ℝ))) * (∏ j ∈ Sᶜ, ((1 : ℝ) - (θ j : ℝ))) :=
        (Finset.prod_mul_prod_compl S _).symm
      rw [h1, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ (div_mul_cancel₀ _ (hcomp_pos j).ne').symm
    have hpowK : ∏ _j ∈ S, T ^ s = T ^ (s * (K : ℝ)) := by
      rw [Finset.prod_const, hcard, ← Real.rpow_natCast (T ^ s) K, ← Real.rpow_mul hT.le]
    calc (∏ j ∈ S, (unitInterval.toNNReal (θ j) : ℝ)) *
            (∏ j ∈ Sᶜ, (unitInterval.toNNReal (σ (θ j)) : ℝ))
        = (∏ j ∈ S, (θ j : ℝ)) * (∏ j ∈ Sᶜ, ((1 : ℝ) - (θ j : ℝ))) := by
          simp [unitInterval.coe_symm_eq]
      _ = (∏ j ∈ S, (T ^ s * ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s))) *
            Real.exp (-∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s)) := by
          rw [hsplit_prod, hprod_compl]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦ hratio j
      _ = T ^ (s * (K : ℝ)) * (∏ j ∈ S, ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s)) *
            Real.exp (-∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s)) := by
          rw [Finset.prod_mul_distrib, hpowK]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma poissonBinomial_option_le_add {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (δ : unitInterval) (K : ℕ) :
    let q : Option ι → unitInterval := fun x ↦ Option.elim x δ p
    (TauCeti.Probability.poissonBinomialMeasure q).real {K} ≤
      (TauCeti.Probability.poissonBinomialMeasure p).real {K} + (δ : ℝ) := by
  classical
  intro q
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton,
    TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  let P := (Finset.univ : Finset (Option ι)).powersetCard K
  let dropNone : Finset (Option ι) → Finset ι := fun S ↦ Finset.univ.filter fun i : ι ↦ some i ∈ S
  have hmem_drop : ∀ (S : Finset (Option ι)) (i : ι), i ∈ dropNone S ↔ some i ∈ S := fun S i ↦ by
    simp [dropNone]
  have hsplit : ∑ S ∈ P, (TauCeti.Probability.poissonBinomialWeight q S : ℝ) =
      (∑ S ∈ P.filter (fun S ↦ none ∉ S), (TauCeti.Probability.poissonBinomialWeight q S : ℝ)) +
      (∑ S ∈ P.filter (fun S ↦ none ∈ S), (TauCeti.Probability.poissonBinomialWeight q S : ℝ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not P (fun S ↦ none ∈ S) _).symm
  rw [hsplit]
  have h1 : ∑ S ∈ P.filter (fun S ↦ none ∉ S),
      (TauCeti.Probability.poissonBinomialWeight q S : ℝ) =
      (1 - (δ : ℝ)) * ∑ T ∈ (Finset.univ : Finset ι).powersetCard K,
        (TauCeti.Probability.poissonBinomialWeight p T : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ ↦ dropNone S)
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    · have hS_mem := Finset.mem_filter.mp hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard : (dropNone S).card = S.card := by
        rw [← Finset.card_image_of_injective (dropNone S) (Option.some_injective ι)]
        congr 1
        ext x
        cases x with
        | none => simp [hS_mem.2]
        | some i => simp [hmem_drop]
      exact hcard.trans (Finset.mem_powersetCard.mp hS_mem.1).2
    · have h1' := (Finset.mem_filter.mp hS₁).2
      have h2' := (Finset.mem_filter.mp hS₂).2
      ext x
      cases x with
      | none => simp [h1', h2']
      | some i =>
        have hi := Finset.ext_iff.mp hEq i
        rwa [hmem_drop, hmem_drop] at hi
    · refine ⟨T.image Option.some, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _,
          (Finset.card_image_of_injective T (Option.some_injective ι)).trans
            (Finset.mem_powersetCard.mp hT).2⟩, by simp⟩
      · ext i; simp [hmem_drop]
    · have hnone : none ∉ S := (Finset.mem_filter.mp hS).2
      set T := dropNone S
      have hS_eq : S = T.image Option.some := by
        ext x
        cases x with
        | none => simp [hnone]
        | some i => simp [T, hmem_drop]
      have hSc_eq : Sᶜ = insert none (Tᶜ.image Option.some) := by
        ext x
        cases x with
        | none => simp [hnone]
        | some i => simp [T, hmem_drop]
      rw [TauCeti.Probability.poissonBinomialWeight_def,
        TauCeti.Probability.poissonBinomialWeight_def]
      push_cast
      rw [hSc_eq, hS_eq, Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h),
        Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simp only [q, Option.elim_some, Option.elim_none]
      change ((∏ x ∈ T, (p x : ℝ)) * ((σ δ : ℝ) * ∏ x ∈ Tᶜ, (σ (p x) : ℝ))) =
        (1 - (δ : ℝ)) * ((∏ x ∈ T, (p x : ℝ)) * ∏ x ∈ Tᶜ, (σ (p x) : ℝ))
      rw [unitInterval.coe_symm_eq]
      ring
  have h2 : ∑ S ∈ P.filter (fun S ↦ none ∈ S),
      (TauCeti.Probability.poissonBinomialWeight q S : ℝ) ≤ (δ : ℝ) := by
    let F := (P.filter (fun S ↦ none ∈ S)).image dropNone
    have h2_eq : ∑ S ∈ P.filter (fun S ↦ none ∈ S),
        (TauCeti.Probability.poissonBinomialWeight q S : ℝ) =
        (δ : ℝ) * ∑ T ∈ F, (TauCeti.Probability.poissonBinomialWeight p T : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ ↦ dropNone S)
        (fun S hS ↦ Finset.mem_image_of_mem _ hS)
        (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
        (fun T hT ↦ by
          rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
          exact ⟨S, hS, rfl⟩)
        (fun S hS ↦ ?_)
      · have h1' := (Finset.mem_filter.mp hS₁).2
        have h2' := (Finset.mem_filter.mp hS₂).2
        ext x
        cases x with
        | none => simp [h1', h2']
        | some i =>
          have hi := Finset.ext_iff.mp hEq i
          rwa [hmem_drop, hmem_drop] at hi
      · have hnone : none ∈ S := (Finset.mem_filter.mp hS).2
        set T := dropNone S
        have hS_eq : S = insert none (T.image Option.some) := by
          ext x
          cases x with
          | none => simp [hnone]
          | some i => simp [T, hmem_drop]
        have hSc_eq : Sᶜ = Tᶜ.image Option.some := by
          ext x
          cases x with
          | none => simp [hnone]
          | some i => simp [T, hmem_drop]
        rw [TauCeti.Probability.poissonBinomialWeight_def,
          TauCeti.Probability.poissonBinomialWeight_def]
        push_cast
        rw [hSc_eq, hS_eq, Finset.prod_insert (by simp),
          Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h),
          Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
        simp only [q, Option.elim_some, Option.elim_none]
        change ((δ : ℝ) * ∏ x ∈ T, (p x : ℝ)) * ∏ x ∈ Tᶜ, (σ (p x) : ℝ) =
          (δ : ℝ) * ((∏ x ∈ T, (p x : ℝ)) * ∏ x ∈ Tᶜ, (σ (p x) : ℝ))
        ring
    have hsum_F_le : ∑ T ∈ F, (TauCeti.Probability.poissonBinomialWeight p T : ℝ) ≤ 1 := by
      calc ∑ T ∈ F, (TauCeti.Probability.poissonBinomialWeight p T : ℝ)
          ≤ ∑ T : Finset ι, (TauCeti.Probability.poissonBinomialWeight p T : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun _ _ _ ↦
              NNReal.coe_nonneg _
        _ = 1 := by exact_mod_cast TauCeti.Probability.sum_poissonBinomialWeight p
    rw [h2_eq]
    exact (mul_le_mul_of_nonneg_left hsum_F_le δ.2.1).trans (by ring_nf; rfl)
  have hP_nn : 0 ≤ ∑ T ∈ (Finset.univ : Finset ι).powersetCard K,
      (TauCeti.Probability.poissonBinomialWeight p T : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have h1_le : (1 - (δ : ℝ)) * ∑ T ∈ (Finset.univ : Finset ι).powersetCard K,
      (TauCeti.Probability.poissonBinomialWeight p T : ℝ) ≤
      ∑ T ∈ (Finset.univ : Finset ι).powersetCard K,
        (TauCeti.Probability.poissonBinomialWeight p T : ℝ) := by
    nlinarith [δ.2.1]
  linarith

private lemma tendsto_partial_symm_sum {s : ℝ} (hs : 1 < s) (L : ℝ) (K : ℕ) :
    Tendsto (fun n : ℕ ↦
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
        ∏ j ∈ S, ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s))
      atTop (𝓝 (totalAllocWeight s K L / (Nat.factorial K : ℝ))) := by
  let Index := {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < ((p : ℕ) : ℝ)}
  let f : Index → ℝ := fun J ↦ ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s)
  have hsum : Summable f := totalAllocWeight_summable hs K L
  have hf_nn : ∀ J : Index, 0 ≤ f J := fun J ↦
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hval : totalAllocWeight s K L / (Nat.factorial K : ℝ) = ∑' J : Index, f J := by
    rw [totalAllocWeight_def,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))]
  rw [hval]
  let mkIdx (n : ℕ) (S : Finset (Fin n)) (hS : S.card = K) : Index :=
    ⟨S.image (fun j : Fin n ↦ nthPrimeAbove L j), by
      refine ⟨(Finset.card_image_of_injective S fun _ _ h ↦
        Fin.ext (nthPrimeAbove_injective L h)).trans hS, fun p hp ↦ ?_⟩
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact lt_nthPrimeAbove L j⟩
  let F : ℕ → Finset Index := fun n ↦
    ((Finset.univ : Finset (Fin n)).powersetCard K).attach.image
      fun S ↦ mkIdx n S.1 (Finset.mem_powersetCard.mp S.2).2
  have hsum_Fn : ∀ n : ℕ,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
        ∏ j ∈ S, ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s) = ∑ J ∈ F n, f J := fun n ↦ by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard K)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [f, mkIdx]
      rw [Finset.prod_image fun _ _ _ _ h ↦ Fin.ext (nthPrimeAbove_injective L h)]
    · intro S₁ _ S₂ _ hEq
      have himg : S₁.1.image (fun j : Fin n ↦ nthPrimeAbove L j) =
          S₂.1.image (fun j : Fin n ↦ nthPrimeAbove L j) := congrArg Subtype.val hEq
      apply Subtype.ext
      ext j
      have hj := Finset.ext_iff.mp himg (nthPrimeAbove L j)
      simp only [Finset.mem_image, (nthPrimeAbove_injective L).eq_iff] at hj
      constructor
      · intro h1
        rcases hj.mp ⟨j, h1, rfl⟩ with ⟨a, ha, haj⟩
        exact Fin.ext haj ▸ ha
      · intro h2
        rcases hj.mpr ⟨j, h2, rfl⟩ with ⟨a, ha, haj⟩
        exact Fin.ext haj ▸ ha
  have hcov : ∀ J : Index, ∃ N : ℕ, ∀ n ≥ N, J ∈ F n := fun J ↦ by
    let idxOf : Nat.Primes → ℕ := fun p ↦
      if h : L < ((p : ℕ) : ℝ) then (nthPrimeAbove_surjective L h).choose else 0
    refine ⟨J.1.sup idxOf + 1, fun n hn ↦ ?_⟩
    let S : Finset (Fin n) := J.1.attach.image fun p ↦
      ⟨idxOf p.1, lt_of_le_of_lt (Finset.le_sup (f := idxOf) p.2) hn⟩
    have hinj : Function.Injective (fun p : {p : Nat.Primes // p ∈ J.1} ↦
        (⟨idxOf p.1, lt_of_le_of_lt (Finset.le_sup (f := idxOf) p.2) hn⟩ : Fin n)) := by
      intro p₁ p₂ h
      have h1 : idxOf p₁.1 = idxOf p₂.1 := congrArg Fin.val h
      have hp₁ : L < ((p₁.1 : ℕ) : ℝ) := J.2.2 p₁.1 p₁.2
      have hp₂ : L < ((p₂.1 : ℕ) : ℝ) := J.2.2 p₂.1 p₂.2
      have heq₁ : nthPrimeAbove L (idxOf p₁.1) = p₁.1 := by
        simpa [idxOf, hp₁] using (nthPrimeAbove_surjective L hp₁).choose_spec
      have heq₂ : nthPrimeAbove L (idxOf p₂.1) = p₂.1 := by
        simpa [idxOf, hp₂] using (nthPrimeAbove_surjective L hp₂).choose_spec
      exact Subtype.ext (heq₁.symm.trans ((congrArg (nthPrimeAbove L) h1).trans heq₂))
    have hScard : S.card = K := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, J.2.1]
    have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard K :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    refine Finset.mem_image.mpr ⟨⟨S, hSmem⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    ext p
    simp only [mkIdx, S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨j, ⟨q, hq, rfl⟩, rfl⟩
      have hqL : L < ((q : ℕ) : ℝ) := J.2.2 q hq
      have heq : nthPrimeAbove L (idxOf q) = q := by
        simpa [idxOf, hqL] using (nthPrimeAbove_surjective L hqL).choose_spec
      simpa [heq] using hq
    · intro hpJ
      have hpL : L < ((p : ℕ) : ℝ) := J.2.2 p hpJ
      have heq : nthPrimeAbove L (idxOf p) = p := by
        simpa [idxOf, hpL] using (nthPrimeAbove_surjective L hpL).choose_spec
      exact ⟨⟨idxOf p, lt_of_le_of_lt (Finset.le_sup (f := idxOf) hpJ) hn⟩,
        ⟨p, hpJ, rfl⟩, heq⟩
  simp_rw [hsum_Fn]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨G, hG⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
  have hG_lt : |∑ J ∈ G, f J - ∑' J : Index, f J| < ε := hG G Finset.Subset.rfl
  let N : ℕ := G.sup fun J ↦ (hcov J).choose
  refine ⟨N, fun n hn ↦ ?_⟩
  have hG_sub : G ⊆ F n := fun J hJ ↦
    (hcov J).choose_spec n ((Finset.le_sup (f := fun J ↦ (hcov J).choose) hJ).trans hn)
  have h1 : ∑ J ∈ G, f J ≤ ∑ J ∈ F n, f J :=
    Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun J _ _ ↦ hf_nn J
  have h2 : ∑ J ∈ F n, f J ≤ ∑' J : Index, f J :=
    hsum.sum_le_tsum (F n) fun J _ ↦ hf_nn J
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)]
  rw [abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum G fun J _ ↦ hf_nn J))] at hG_lt
  linarith

/-- Point-mass bounds (`eq:allocation-point-mass`): at the saddle point $T > 0$ solving
$\mu_L(T) = K$ ($s > 1$, $K \ge 1$), the tilted probability
$\mathbb{P}(X = K) = T^{sK} \frac{Z_{s,K}(L)}{K!} \exp(-F_L(T))$ satisfies
$\frac{3}{20\sqrt{K}} \le \mathbb{P}(X = K) \le 1$. -/
theorem allocProbMass_mem_Icc {s : ℝ} (hs : 1 < s) (L : ℝ) {K : ℕ} (hK : 1 ≤ K)
    {T : ℝ} (hT : 0 < T) (hmean : allocMean s L T = (K : ℝ)) :
    3 / (20 * √(K : ℝ)) ≤
        T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
          Real.exp (-allocLogPartition s L T) ∧
      T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
          Real.exp (-allocLogPartition s L T) ≤ 1 := by
  let P : ℕ → ℝ := fun n ↦
    (TauCeti.Probability.poissonBinomialMeasure
      (fun j : Fin n ↦ thetaUnitInterval s hT L j)).real {K}
  let P_inf : ℝ :=
    T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
      Real.exp (-allocLogPartition s L T)
  have hP_lim : Tendsto P atTop (𝓝 P_inf) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s))
        atTop (𝓝 (allocLogPartition s L T)) := by
      rw [allocLogPartition_eq_tsum_nthPrimeAbove]
      simp_rw [Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ Real.log (1 + (T / ((nthPrimeAbove L i : ℕ) : ℝ)) ^ s))]
      exact (summable_allocLogPartition_nthPrimeAbove hs L hT).tendsto_sum_tsum_nat
    have h2 := tendsto_partial_symm_sum hs L K
    have h3 : Tendsto (fun n : ℕ ↦
        T ^ (s * (K : ℝ)) *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard K,
            ∏ j ∈ S, ((nthPrimeAbove L j : ℕ) : ℝ) ^ (-s)) *
          Real.exp (-∑ j : Fin n, Real.log (1 + (T / ((nthPrimeAbove L j : ℕ) : ℝ)) ^ s)))
        atTop (𝓝 P_inf) :=
      ((tendsto_const_nhds.mul h2).mul (Real.continuous_exp.tendsto _ |>.comp h1.neg))
    refine h3.congr fun n ↦ (poissonBinomialMeasure_thetaUnitInterval_singleton hT L n K).symm
  have hP_le1 : ∀ n : ℕ, P n ≤ 1 := fun n ↦ by
    dsimp only [P]
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hupper : P_inf ≤ 1 := le_of_tendsto hP_lim (Eventually.of_forall hP_le1)
  let δ : ℕ → ℝ := fun n ↦ (K : ℝ) - ∑ j : Fin n, (thetaUnitInterval s hT L j : ℝ)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ j : Fin n, (thetaUnitInterval s hT L j : ℝ))
        atTop (𝓝 (K : ℝ)) := by
      rw [← hmean, allocMean_eq_tsum_nthPrimeAbove]
      simp_rw [thetaUnitInterval, Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s))]
      exact (summable_allocMean_nthPrimeAbove hs L hT).tendsto_sum_tsum_nat
    have hsub := (tendsto_const_nhds (x := (K : ℝ))).sub hsum_lim
    simpa [δ] using hsub
  have hδ_nn : ∀ n : ℕ, 0 ≤ δ n := fun n ↦ by
    dsimp only [δ]
    rw [sub_nonneg, ← hmean, allocMean_eq_tsum_nthPrimeAbove]
    simp_rw [thetaUnitInterval, Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ T ^ s / (((nthPrimeAbove L i : ℕ) : ℝ) ^ s + T ^ s))]
    exact (summable_allocMean_nthPrimeAbove hs L hT).sum_le_tsum (Finset.range n) fun i _ ↦ by
      have hp : (0 : ℝ) < ((nthPrimeAbove L i : ℕ) : ℝ) :=
        by exact_mod_cast (nthPrimeAbove L i).2.pos
      positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s]
  have hev_lo : ∀ᶠ n in atTop, 3 / (20 * √(K : ℝ)) ≤ P n + δ n := by
    filter_upwards [hδ_lim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
    let δu : unitInterval := ⟨δ n, ⟨hδ_nn n, hn.le⟩⟩
    let q : Option (Fin n) → unitInterval :=
      fun x ↦ Option.elim x δu (fun j ↦ thetaUnitInterval s hT L j)
    have hq_sum : ∑ x : Option (Fin n), (q x : ℝ) = (K : ℝ) := by
      rw [Fintype.sum_option]
      simp [q, δu, δ]
    have hdarroch := poissonBinomial_mode_real_singleton_ge q hK hq_sum
    have hopt := poissonBinomial_option_le_add (fun j : Fin n ↦ thetaUnitInterval s hT L j) δu K
    exact hdarroch.trans hopt
  have hlower : 3 / (20 * √(K : ℝ)) ≤ P_inf :=
    ge_of_tendsto (by simpa using hP_lim.add hδ_lim) hev_lo
  exact ⟨hlower, hupper⟩

/-- Probabilistic reduction for $-\log Z_{s,K}(L)$ at the saddle point
(`eq:allocation-probabilistic-reduction`): for $s > 1$, $K \ge 1$, and $T > 0$ solving
$\mu_L(T) = K$, the discrepancy $-\log Z_{s,K}(L) - (s K \log T - F_L(T) - \log(K!))$ lies in
$[0, \tfrac{1}{2}\log K + \log(20/3)]$. -/
theorem neg_log_totalAllocWeight_saddle_bounds {s : ℝ} (hs : 1 < s) (L : ℝ) {K : ℕ} (hK : 1 ≤ K)
    {T : ℝ} (hT : 0 < T) (hmean : allocMean s L T = (K : ℝ)) :
    0 ≤ -Real.log (totalAllocWeight s K L) -
          (s * (K : ℝ) * Real.log T - allocLogPartition s L T - Real.log (Nat.factorial K : ℝ)) ∧
      -Real.log (totalAllocWeight s K L) -
          (s * (K : ℝ) * Real.log T - allocLogPartition s L T - Real.log (Nat.factorial K : ℝ)) ≤
        (1 / 2) * Real.log (K : ℝ) + Real.log (20 / 3) := by
  obtain ⟨hlo, hhi⟩ := allocProbMass_mem_Icc hs L hK hT hmean
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hZ_pos : 0 < totalAllocWeight s K L := totalAllocWeight_pos hs K L
  have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hP_pos : 0 < T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
      Real.exp (-allocLogPartition s L T) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hT _) (div_pos hZ_pos hfac_pos)) (Real.exp_pos _)
  have hlogP : Real.log (T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
        Real.exp (-allocLogPartition s L T)) =
      s * (K : ℝ) * Real.log T + Real.log (totalAllocWeight s K L) -
        Real.log (Nat.factorial K : ℝ) - allocLogPartition s L T := by
    rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos hT _) (div_pos hZ_pos hfac_pos)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hT _).ne' (div_pos hZ_pos hfac_pos).ne',
      Real.log_rpow hT, Real.log_div hZ_pos.ne' hfac_pos.ne', Real.log_exp]
    ring
  have hlog_hi : Real.log (T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
      Real.exp (-allocLogPartition s L T)) ≤ 0 :=
    (Real.log_le_log hP_pos hhi).trans_eq Real.log_one
  have hlog_lo : Real.log (3 / (20 * √(K : ℝ))) ≤
      Real.log (T ^ (s * (K : ℝ)) * (totalAllocWeight s K L / (Nat.factorial K : ℝ)) *
        Real.exp (-allocLogPartition s L T)) :=
    Real.log_le_log (by positivity [Real.sqrt_pos.mpr hK_pos]) hlo
  have hlog_const : -Real.log (3 / (20 * √(K : ℝ))) =
      (1 / 2) * Real.log (K : ℝ) + Real.log (20 / 3) := by
    have hsqrt_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) hsqrt_pos.ne',
      Real.log_sqrt hK_pos.le, Real.log_div (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith

end ProbabilisticReduction

end Papers.arxiv_2609_25457
