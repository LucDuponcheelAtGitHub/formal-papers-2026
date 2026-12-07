module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737v2, https://arxiv.org/abs/2605.21737v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2605_21737.Defs

import Mathlib.Data.Nat.MaxPrimeFac
import Papers.arxiv_2605_21737.PrimeShells
import Papers.arxiv_2605_21737.Remarks
import Papers.arxiv_2605_21737.Theorem1
import Papers.arxiv_2605_21737.Theorem2
import Papers.arxiv_2605_21737.WeightedMartingaleCLT

/-!
# Non-Vacuity Witnesses for Theorems 1–2 and Remark 3(1)–(2)

This module provides non-vacuity and sharpness witnesses for our formalization of Max Wenqiang
Xu's *Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737v2`):

1. `primeSubset` and `theorem_one_prime_witness`: the prime subset $\{p \le N : p\text{ prime}\}$
   (`main.tex:165`) satisfies the four Soundararajan–Xu martingale CLT hypotheses, converges in
   distribution to $\mathcal{CN}(0, 1)$, and has density $0$ by `theorem_main`.
2. `theorem_two_half_density_witness`: constant density $\rho_N = 1/2$ instantiating
   `theorem_two_exists` and `theorem_two_most_sets`.
3. `theorem_two_critical_density_witness`: critical growing density
   $1 - \rho_N = (\max(2, \log\log N))^{-1/4}$ with $\rho_N \to 1$ and
   $(1 - \rho_N)^{-1} = o((\log\log N)^{1/2})$.
4. `remark_one_vanishing_density_witness`: vanishing density $\rho_N = (\max(2, \sqrt{N}))^{-1}$
   with $\rho_N \to 0$ and $\rho_N N \to \infty$ satisfying the standard-normalized CLT.
5. `remark_two_sharpness_witness`: super-dense witness $1 - \rho_N = (\max(2, \log\log N))^{-3/4}$
   with $A_N = \{1, \dots, N\}$ demonstrating $L^1$ blow-up of Theorem 2's normalization and failure
   of the $\sqrt{N}$-normalized $\mathcal{CN}(0, 1)$ CLT.

## Main declarations

- `Papers.arxiv_2605_21737.primeSubset`
- `Papers.arxiv_2605_21737.tendsto_card_primeSubset_atTop`
- `Papers.arxiv_2605_21737.theorem_one_prime_witness`
- `Papers.arxiv_2605_21737.theorem_two_half_density_witness`
- `Papers.arxiv_2605_21737.theorem_two_critical_density_witness`
- `Papers.arxiv_2605_21737.remark_one_vanishing_density_witness`
- `Papers.arxiv_2605_21737.remark_two_sharpness_witness`

## Source correspondence

Corresponds to the prime-subset example (`main.tex:165`) and density-threshold regimes in
Theorem 2 (`main.tex:174-179, 275`), Remark 3(1) (`main.tex:183`), and Remark 3(2) (`main.tex:184`)
of `arXiv:2605.21737v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
  SteinhausMultiplicative
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_21737

/-- The subset of primes in `{1, ..., N}`, cited in `main.tex:165` as the basic example satisfying
the standard-normalized central limit theorem. -/
def primeSubset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

/-- Definitional unfolding of `primeSubset`. -/
theorem primeSubset_def (N : ℕ) :
    primeSubset N = (Finset.Icc 1 N).filter Nat.Prime := by
  rfl

/-- `primeSubset N` is contained in `Finset.Icc 1 N`. -/
theorem primeSubset_subset (N : ℕ) : primeSubset N ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- Membership characterization for `primeSubset N`. -/
theorem mem_primeSubset {N n : ℕ} :
    n ∈ primeSubset N ↔ 1 ≤ n ∧ n ≤ N ∧ n.Prime := by
  simp [primeSubset_def, Finset.mem_Icc, and_assoc]

/-- The prime counting cardinality `|(primeSubset N)|` tends to `∞` as `N → ∞`. -/
theorem tendsto_card_primeSubset_atTop :
    Tendsto (fun N ↦ (primeSubset N).card) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨nthPrime M, fun N hN ↦ ?_⟩
  have hsub : (Finset.range (M + 1)).image nthPrime ⊆ primeSubset N := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hp_prime := prime_nthPrime j
    exact mem_primeSubset.mpr ⟨hp_prime.one_le, (nthPrime_strictMono.monotone hjM).trans hN,
      hp_prime⟩
  have hcard : ((Finset.range (M + 1)).image nthPrime).card = M + 1 := by
    rw [Finset.card_image_of_injective _ nthPrime_strictMono.injective, Finset.card_range]
  calc M ≤ M + 1 := Nat.le_succ M
    _ = ((Finset.range (M + 1)).image nthPrime).card := hcard.symm
    _ ≤ (primeSubset N).card := Finset.card_le_card hsub

/-- **Non-vacuity witness for Theorem 1 (`main.tex:165`)**: for any Steinhaus random
multiplicative function `f`, the prime subset `primeSubset N` satisfies all four Soundararajan–Xu
conditions, obeys the standard-normalized central limit theorem
$\frac{1}{\sqrt{|A_N|}} \sum_{n \in A_N} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)$, and
consequently has asymptotic density $|A_N| / N \to 0$. -/
theorem theorem_one_prime_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    (∀ N, primeSubset N ⊆ Finset.Icc 1 N) ∧
    Tendsto (fun N ↦ (primeSubset N).card) atTop atTop ∧
    TendstoInDistribution
      (fun N ω ↦ (((primeSubset N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ primeSubset N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure ∧
    Tendsto (fun N ↦ ((primeSubset N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  let w : ℕ → ℕ → ℝ := fun N n ↦ if n ∈ primeSubset N then 1 else 0
  have hV_eq : ∀ N, ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2 = ((primeSubset N).card : ℝ) := fun N ↦ by
    have hterm : ∀ n ∈ Finset.Icc 1 N, (w N n) ^ 2 = if n ∈ primeSubset N then (1 : ℝ) else 0 :=
      fun n _ ↦ by
        dsimp only [w]
        split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem (Finset.Icc 1 N) (primeSubset N),
      Finset.inter_eq_right.mpr (primeSubset_subset N)]
    simp
  have hcard_top := tendsto_card_primeSubset_atTop
  have hV_pos : ∀ᶠ N in atTop, 0 < ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2 := by
    filter_upwards [hcard_top.eventually_ge_atTop 1] with N hN
    rw [hV_eq N]
    exact Nat.cast_pos.mpr hN
  have hw1 : Tendsto (fun N ↦ (w N 1) ^ 2 / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hnot : (1 : ℕ) ∉ primeSubset N := fun h ↦
      Nat.not_prime_one (mem_primeSubset.mp h).2.2
    have hw_zero : w N 1 = 0 := by simp only [w, hnot, ↓reduceIte]
    rw [hw_zero]; norm_num
  have h_diag : Tendsto
      (fun N ↦ shellSqDiagSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N ↦ ((primeSubset N).card : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hcard_top)
    refine squeeze_zero'
      (Eventually.of_forall fun N ↦ div_nonneg (by
        rw [shellSqDiagSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
      ?_ hupper
    filter_upwards [hcard_top.eventually_ge_atTop 1] with N hcard
    have hshell_le : ∀ j : ℕ, (∑ n ∈ primeShell N j, (w N n) ^ 2) ^ 2 ≤
        ∑ n ∈ primeShell N j, (w N n) ^ 2 := fun j ↦ by
      by_cases hj : nthPrime j ∈ primeSubset N
      · have heq : (∑ n ∈ primeShell N j, (w N n) ^ 2) = 1 := by
          have hmem : nthPrime j ∈ primeShell N j := by
            have hp_ge := (prime_nthPrime j).two_le
            exact mem_primeShell.mpr ⟨hp_ge, (mem_primeSubset.mp hj).2.1,
              (prime_nthPrime j).maxPrimeFac_eq_self⟩
          rw [Finset.sum_eq_single (nthPrime j)]
          · have hw_one : w N (nthPrime j) = 1 := by simp only [w, hj, ↓reduceIte]
            rw [hw_one]; norm_num
          · intro n hn hne
            dsimp only [w]
            split_ifs with hnp
            · have hn_prime : n.Prime := (mem_primeSubset.mp hnp).2.2
              have hfac := (mem_primeShell.mp hn).2.2
              rw [hn_prime.maxPrimeFac_eq_self] at hfac
              exact absurd hfac hne
            · norm_num
          · intro habs; exact absurd hmem habs
        rw [heq]; norm_num
      · have heq : (∑ n ∈ primeShell N j, (w N n) ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          dsimp only [w]
          split_ifs with hnp
          · have hn_prime : n.Prime := (mem_primeSubset.mp hnp).2.2
            have hfac := (mem_primeShell.mp hn).2.2
            rw [hn_prime.maxPrimeFac_eq_self] at hfac
            exact absurd (hfac ▸ hnp) hj
          · norm_num
        rw [heq]; norm_num
    have h_diag_le : shellSqDiagSum N (w N) ≤ ((primeSubset N).card : ℝ) := by
      calc shellSqDiagSum N (w N)
          = ∑ j ∈ Finset.range (Nat.primeCounting N), (∑ n ∈ primeShell N j, (w N n) ^ 2) ^ 2 :=
            shellSqDiagSum_def N (w N)
        _ ≤ ∑ j ∈ Finset.range (Nat.primeCounting N), ∑ n ∈ primeShell N j, (w N n) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hshell_le j
        _ = ∑ n ∈ Finset.Icc 2 N, (w N n) ^ 2 := by
            rw [← biUnion_primeShell N,
              Finset.sum_biUnion fun i _ j _ hij ↦ primeShell_disjoint hij]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
              simp only [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ ↦ sq_nonneg _)
        _ = ((primeSubset N).card : ℝ) := hV_eq N
    have hcard_pos : (0 : ℝ) < ((primeSubset N).card : ℝ) := Nat.cast_pos.mpr hcard
    rw [hV_eq N]
    calc shellSqDiagSum N (w N) / ((primeSubset N).card : ℝ) ^ 2
        ≤ ((primeSubset N).card : ℝ) / ((primeSubset N).card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h_diag_le (sq_nonneg _)
      _ = ((primeSubset N).card : ℝ)⁻¹ := by field_simp [hcard_pos.ne']
  have h_cross : Tendsto
      (fun N ↦ crossCorrelationSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hzero : crossCorrelationSum N (w N) = 0 := by
      rw [crossCorrelationSum_def]
      refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦
        Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
      split_ifs with hcond
      · by_cases ha₁ : a₁ ∈ primeSubset N
        · by_cases hb₁ : b₁ ∈ primeSubset N
          · have h_eq : b₁ = a₁ := by
              have hfac := hcond.2.2.2.1
              rw [(mem_primeSubset.mp ha₁).2.2.maxPrimeFac_eq_self,
                (mem_primeSubset.mp hb₁).2.2.maxPrimeFac_eq_self] at hfac
              exact hfac
            exact absurd h_eq hcond.2.1
          · have hwb : w N b₁ = 0 := by simp only [w, hb₁, ↓reduceIte]
            rw [hwb]; ring
        · have hwa : w N a₁ = 0 := by simp only [w, ha₁, ↓reduceIte]
          rw [hwa]; ring
      · rfl
    rw [hzero, zero_div]
  have h_lind : Tendsto
      (fun N ↦ sameShellLindSum N (w N) / (∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hzero : sameShellLindSum N (w N) = 0 := by
      rw [sameShellLindSum_def]
      refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun a₂ _ ↦
        Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
      split_ifs with hcond
      · by_cases ha₁ : a₁ ∈ primeSubset N
        · by_cases hb₁ : b₁ ∈ primeSubset N
          · have h_eq : b₁ = a₁ := by
              have hfac := hcond.2.2.2.1
              rw [(mem_primeSubset.mp ha₁).2.2.maxPrimeFac_eq_self,
                (mem_primeSubset.mp hb₁).2.2.maxPrimeFac_eq_self] at hfac
              exact hfac
            exact absurd h_eq hcond.2.1
          · have hwb : w N b₁ = 0 := by simp only [w, hb₁, ↓reduceIte]
            rw [hwb]; ring
        · have hwa : w N a₁ = 0 := by simp only [w, ha₁, ↓reduceIte]
          rw [hwa]; ring
      · rfl
    rw [hzero, zero_div]
  have hclt_w := tendstoInDistribution_of_weighted_conditions hf w hV_pos hw1 h_diag h_cross h_lind
  have hclt : TendstoInDistribution
      (fun N ω ↦ (((primeSubset N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ primeSubset N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
    have h_eq : (fun N ω ↦ ((∑ n ∈ Finset.Icc 1 N, (w N n) ^ 2).sqrt)⁻¹ •
          ∑ n ∈ Finset.Icc 1 N, (w N n : ℂ) * f n ω) =
        fun N ω ↦ (((primeSubset N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ primeSubset N, f n ω := by
      ext N ω
      rw [hV_eq N]
      congr 1
      have hterm : ∀ n ∈ Finset.Icc 1 N, (w N n : ℂ) * f n ω =
          if n ∈ primeSubset N then f n ω else 0 := fun n _ ↦ by
        dsimp only [w]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (primeSubset_subset N)]
    exact h_eq ▸ hclt_w
  exact ⟨primeSubset_subset, hcard_top, hclt, theorem_main hf primeSubset_subset hclt⟩

/-- **Non-vacuity witness for Theorem 2 (constant positive density $\rho = 1/2$)**: there exist
subsets $A_N \subseteq \{1, \dots, N\}$ with $|A_N| / (N/2) \to 1$ such that
$\bigl(\frac{1}{2}|A_N|\bigr)^{-1/2} \sum_{n \in A_N} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)$,
and this holds for most Bernoulli($1/2$) subsets. -/
theorem theorem_two_half_density_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    (∃ A : ℕ → Finset ℕ,
      (∀ N, A N ⊆ Finset.Icc 1 N) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / ((1 / 2 : ℝ) * N)) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun N ω ↦ (((1 - (1 / 2 : ℝ)) * ((A N).card : ℝ)).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure) ∧
    ∀ {U : Set (ProbabilityMeasure ℂ)}
      (_ : U ∈ 𝓝 stdComplexGaussianMeasure.toProbabilityMeasure) {δ : ℝ} (_ : 0 < δ),
      Tendsto (fun N ↦ (bernoulliSubsetMeasure N ⟨1 / 2, by norm_num⟩).real
        {b : Finset.Icc 1 N → Bool |
          (P.map (fun ω ↦ (((1 - (1 / 2 : ℝ)) * ((subsetOfIndicators N b).card : ℝ)).sqrt)⁻¹ •
              ∑ n ∈ subsetOfIndicators N b, f n ω)).toProbabilityMeasure ∈ U ∧
          |((subsetOfIndicators N b).card : ℝ) / ((1 / 2 : ℝ) * N) - 1| < δ})
        atTop (𝓝 1) := by
  let ρ : ℕ → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
  have hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1 := Eventually.of_forall fun _ ↦ by
    dsimp [ρ]; norm_num
  have hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop := by
    simpa [ρ] using tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow_top : Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top
  have hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [hrpow_top.eventually_gt_atTop 0] with N hpos h0
      exact absurd h0 hpos.ne'
    · have ht : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hrpow_top
      refine ht.congr fun N ↦ ?_
      dsimp only [ρ]
      norm_num
  refine ⟨theorem_two_exists hf hρ_lt hρN hρ_gap, fun {U} hU {δ} hδ ↦ ?_⟩
  exact theorem_two_most_sets hf hρ_lt hρN hρ_gap hU hδ

/-- **Non-vacuity witness for Theorem 2 (critical growing density $\rho_N \to 1$)**: taking
$1 - \rho_N = (\max(2, \log\log N))^{-1/4}$ gives $\rho_N \to 1$ while still satisfying
$(1 - \rho_N)^{-1} = o((\log\log N)^{1/2})$ and all hypotheses of `theorem_two_exists`. -/
theorem theorem_two_critical_density_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ ρ : ℕ → I,
      (∀ N, (ρ N : ℝ) < 1) ∧
      Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 1) ∧
      ∃ A : ℕ → Finset ℕ,
        (∀ N, A N ⊆ Finset.Icc 1 N) ∧
        Tendsto (fun N ↦ ((A N).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) ∧
        TendstoInDistribution
          (fun N ω ↦ (((1 - (ρ N : ℝ)) * ((A N).card : ℝ)).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
          atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let denom : ℕ → ℝ := fun N ↦ (max (2 : ℝ) (Real.log (Real.log N))) ^ (1 / 4 : ℝ)
  have hdenom_gt1 : ∀ N, 1 < denom N := fun N ↦ by
    dsimp only [denom]
    exact Real.one_lt_rpow (by linarith [le_max_left (2 : ℝ) (Real.log (Real.log N))])
      (by norm_num)
  let ρ : ℕ → I := fun N ↦ ⟨1 - (denom N)⁻¹, by
    have hlt := hdenom_gt1 N
    constructor
    · linarith [inv_le_one_of_one_le₀ hlt.le]
    · linarith [inv_pos.mpr (zero_lt_one.trans hlt)]⟩
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdenom_top : Tendsto denom atTop atTop := by
    have ht : Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top
    refine ht.congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 2] with N h2
    dsimp only [denom]
    rw [max_eq_right h2]
  have h1p_zero : Tendsto (fun N ↦ (denom N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom_top
  have hρ_one : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 1) := by
    simpa [ρ] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1p_zero
  have hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1 :=
    Eventually.of_forall fun N ↦ by
      change 1 - (denom N)⁻¹ < 1
      linarith [inv_pos.mpr (zero_lt_one.trans (hdenom_gt1 N))]
  have hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop one_pos hρ_one tendsto_natCast_atTop_atTop
  have hρ_gap : (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop]
      fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [hlog_top.eventually_ge_atTop 2] with N h2 h0
      exact absurd h0 (Real.rpow_pos_of_pos (by linarith) _).ne'
    · have ht_inv : Tendsto (fun N : ℕ ↦ ((Real.log (Real.log N)) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top)
      refine ht_inv.congr' ?_
      filter_upwards [hlog_top.eventually_ge_atTop 2] with N h2
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
      have h1 : (1 - (ρ N : ℝ))⁻¹ = (Real.log (Real.log N)) ^ (1 / 4 : ℝ) := by
        dsimp only [ρ, denom]
        rw [sub_sub_cancel, inv_inv, max_eq_right h2]
      rw [h1, ← Real.rpow_neg hll_pos.le, ← Real.rpow_sub hll_pos]
      congr 1; norm_num
  refine ⟨ρ, fun N ↦ by
      change 1 - (denom N)⁻¹ < 1
      linarith [inv_pos.mpr (zero_lt_one.trans (hdenom_gt1 N))],
    hρ_one, theorem_two_exists hf hρ_lt hρN hρ_gap⟩

/-- **Non-vacuity witness for Remark 3(1) (`main.tex:183`, vanishing density
$\rho_N N \to \infty$)**: taking $\rho_N = (\max(2, \sqrt{N}))^{-1}$ gives $\rho_N \to 0$ and
$\rho_N N \to \infty$, producing subsets $A_N \subseteq \{1, \dots, N\}$ with
$|A_N| / \sqrt{N} \to 1$ satisfying the standard-normalized CLT. -/
theorem remark_one_vanishing_density_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ A : ℕ → Finset ℕ,
      (∀ N, A N ⊆ Finset.Icc 1 N) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / √(N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let ρ : ℕ → I := fun N ↦ ⟨(max (2 : ℝ) √(N : ℝ))⁻¹, by
    have h2 : (2 : ℝ) ≤ max 2 √(N : ℝ) := le_max_left _ _
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by linarith)⟩
  have hsqrt_top : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      |>.congr (fun N ↦ (Real.sqrt_eq_rpow (N : ℝ)).symm)
  have hρ_zero : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    refine ht.congr' ?_
    filter_upwards [hsqrt_top.eventually_ge_atTop 2] with N h2
    dsimp only [ρ]
    rw [max_eq_right h2]
  have hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop := by
    refine hsqrt_top.congr' ?_
    filter_upwards [hsqrt_top.eventually_ge_atTop 2, eventually_ge_atTop 1] with N h2 hN1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    dsimp only [ρ]
    rw [max_eq_right h2, inv_mul_eq_div, eq_comm, div_eq_iff hsN, Real.mul_self_sqrt hN_pos.le]
  obtain ⟨A, hA, hcard, hdens, hconv⟩ := remark_one_threshold_exists hf hρ_zero hρN
  have hcard_sqrt : Tendsto (fun N ↦ ((A N).card : ℝ) / √(N : ℝ)) atTop (𝓝 1) := by
    refine hcard.congr' ?_
    filter_upwards [hsqrt_top.eventually_ge_atTop 2, eventually_ge_atTop 1] with N h2 hN1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have h_eq : (ρ N : ℝ) * N = √(N : ℝ) := by
      dsimp only [ρ]
      rw [max_eq_right h2, inv_mul_eq_div, div_eq_iff hsN, Real.mul_self_sqrt hN_pos.le]
    rw [h_eq]
  exact ⟨A, hA, hcard_sqrt, hdens, hconv⟩

/-- **Non-vacuity witness for Remark 3(2) (`main.tex:184`, sharpness above the threshold)**: taking
$1 - \rho_N = (\max(2, \log\log N))^{-3/4}$ and $A_N = \{1, \dots, N\}$ satisfies
$(1 - \rho_N)(\log\log N)^{1/2} \to 0$, causes $L^1(P)$ blow-up of Theorem 2's normalization
$((1 - \rho_N)|A_N|)^{-1/2} \sum_{n=1}^N f(n)$, and fails the $\mathcal{CN}(0, 1)$ CLT at
$\sqrt{N}$ normalization. -/
theorem remark_two_sharpness_witness
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ ρ : ℕ → I,
      (∀ N, (ρ N : ℝ) < 1) ∧
      Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ (1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫ ω, ‖(((1 - (ρ N : ℝ)) * ((Finset.Icc (1 : ℕ) N).card : ℝ)).sqrt)⁻¹ •
          ∑ n ∈ Finset.Icc (1 : ℕ) N, f n ω‖ ∂P) atTop atTop ∧
      ¬ TendstoInDistribution
          (fun (N : ℕ) ω ↦ ((N : ℝ).sqrt)⁻¹ • ∑ n ∈ Finset.Icc (1 : ℕ) N, f n ω)
          atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let denom : ℕ → ℝ := fun N ↦ (max (2 : ℝ) (Real.log (Real.log N))) ^ (3 / 4 : ℝ)
  have hdenom_gt1 : ∀ N, 1 < denom N := fun N ↦ by
    dsimp only [denom]
    exact Real.one_lt_rpow (by linarith [le_max_left (2 : ℝ) (Real.log (Real.log N))])
      (by norm_num)
  let ρ : ℕ → I := fun N ↦ ⟨1 - (denom N)⁻¹, by
    have hlt := hdenom_gt1 N
    constructor
    · linarith [inv_le_one_of_one_le₀ hlt.le]
    · linarith [inv_pos.mpr (zero_lt_one.trans hlt)]⟩
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdenom_top : Tendsto denom atTop atTop := by
    have ht : Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hlog_top
    refine ht.congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 2] with N h2
    dsimp only [denom]
    rw [max_eq_right h2]
  have h_dense : Tendsto (fun N ↦ (1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have ht_inv : Tendsto (fun N : ℕ ↦ ((Real.log (Real.log N)) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top)
    refine ht_inv.congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 2] with N h2
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have h1 : 1 - (ρ N : ℝ) = (Real.log (Real.log N)) ^ (-3 / 4 : ℝ) := by
      dsimp only [ρ, denom]
      rw [sub_sub_cancel, max_eq_right h2, ← Real.rpow_neg hll_pos.le]
      congr 1; norm_num
    rw [h1, ← Real.rpow_add hll_pos, ← Real.rpow_neg hll_pos.le]
    congr 1; norm_num
  have hρ_lt : ∀ N, (ρ N : ℝ) < 1 := fun N ↦ by
    change 1 - (denom N)⁻¹ < 1
    linarith [inv_pos.mpr (zero_lt_one.trans (hdenom_gt1 N))]
  have hρ_one : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 1) := by
    simpa [ρ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hdenom_top)
  have hcard_ge : ∀ᶠ N in atTop, (ρ N : ℝ) * N ≤ ((Finset.Icc (1 : ℕ) N).card : ℝ) :=
    Eventually.of_forall fun N ↦ by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_of_le_one_left (Nat.cast_nonneg N) (ρ N).2.2
  have h_blow := remark_two_l1_blowup hf (fun _ ↦ le_rfl) (Eventually.of_forall hρ_lt)
    hcard_ge h_dense
  have hnot_clt := (remark_two_sqrtN_not_stdComplexGaussian hf (fun _ ↦ le_rfl)
    ⟨1, one_pos, Eventually.of_forall fun N ↦ by
      rw [Nat.card_Icc, Nat.add_sub_cancel, one_mul]⟩).2
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN1
      rw [Nat.card_Icc, Nat.add_sub_cancel, div_self (by positivity)]))
  exact ⟨ρ, hρ_lt, hρ_one, h_dense, h_blow, hnot_clt⟩

end Papers.arxiv_2605_21737

end
