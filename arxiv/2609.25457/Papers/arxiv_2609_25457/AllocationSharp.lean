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

public import Papers.arxiv_2609_25457.AllocationSharpSaddle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Papers.arxiv_2609_25457.AllocationPrimeSums
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Sharp Allocation Asymptotic Expansion in Fixed Dimension

Formalizes Proposition `prop:allocation-sharp` (`eq:allocation-sharp-expansion`) from Section 4.2
of Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

Combining the probabilistic saddle-point reduction from `AllocationSharpSaddle` with the two-term
all-prime sum asymptotics from `AllocationPrimeSums`, prime-cutoff deletion estimates, bracketing
of the saddle point $T_{K,L}$, two-step iterative inversion of the saddle-point equation for
$\log T_{K,L}$, the evaluation of $F_L(T_{K,L})$ at the saddle point, and Stirling's formula, we
prove that for fixed integer $s \ge 2$ and real $C > 0$, uniformly for $2 \le L \le C K^{1/s}$ as
$K \to \infty$,
$$-\log Z_{s,K}(L) = \Phi_s(K) - \beta_s K + \frac{s K}{\log K}
  (\log\log K - \log I_s - 1 - b_s) + O_{s,C}\!\left(\frac{K(\log\log K)^2}{(\log K)^2}\right).$$

## Main declarations

- **Cutoff deletion bounds**: `allocMean_deletion_bounds`, `allocLogPartition_deletion_bounds`,
  `exists_primeCounting_cutoff_bound`.
- **Saddle-point asymptotics**: `exists_allocSaddle_bracketing`,
  `exists_allocLogPartition_at_saddle_asymp`, `exists_log_allocSaddle_sharp_expansion`.
- **Sharp allocation expansion (`prop:allocation-sharp`)**:
  `exists_neg_log_totalAllocWeight_sharp_expansion`, `exists_neg_log_totalAllocWeight_psi`.

## Source correspondence

`power_free_lattice_holes_v56.tex`, Section 4.2 (lines 1672–2367):
- `\label{eq:allocation-mu-deletion}`,
  `\label{eq:allocation-cutoff-prime-count}`: `allocMean_deletion_bounds`,
  `allocLogPartition_deletion_bounds`, `exists_primeCounting_cutoff_bound`.
- `\label{eq:allocation-T-size}`: `exists_allocSaddle_bracketing`.
- `\label{eq:allocation-F-at-saddle}`: `exists_allocLogPartition_at_saddle_asymp`.
- `\label{eq:allocation-sharp-saddle}`: `exists_log_allocSaddle_sharp_expansion`.
- `\label{prop:allocation-sharp}`:
  `exists_neg_log_totalAllocWeight_sharp_expansion`, `exists_neg_log_totalAllocWeight_psi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset Set
open scoped BigOperators Topology

/-! ### Elementary logarithm and Stirling estimates -/

section ElementaryBounds

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h1x : (1 / 2 : ℝ) ≤ 1 + x := by linarith
  have hpos : 0 < 1 + x := by linarith
  have hupper : Real.log (1 + x) - x ≤ 2 * x ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg x]
  have hlower : -(2 * x ^ 2) ≤ Real.log (1 + x) - x := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hge : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by linarith
    have halg : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
      field_simp [hpos.ne']; ring
    have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg x]
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma log_cube_le_six_mul {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 6 * x := by
  have h := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 3
  rw [Real.exp_log (by linarith)] at h
  norm_num [Nat.factorial] at h
  linarith

private lemma abs_log_factorial_sub_le {K : ℕ} (hK : 2 ≤ K) :
    |Real.log (Nat.factorial K : ℝ) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ))| ≤
      (1 / 2) * Real.log (K : ℝ) + 2 := by
  have hKne : K ≠ 0 := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hst := Stirling.log_stirlingSeq_formula K
  have hlog_div : Real.log ((K : ℝ) / Real.exp 1) = Real.log (K : ℝ) - 1 := by
    rw [Real.log_div hK_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_2K : Real.log (2 * (K : ℝ)) = Real.log 2 + Real.log (K : ℝ) :=
    Real.log_mul two_ne_zero hK_pos.ne'
  rw [hlog_div, hlog_2K] at hst
  have hdiff : Real.log (Nat.factorial K : ℝ) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ)) =
      (1 / 2) * Real.log (K : ℝ) + (1 / 2) * Real.log 2 + Real.log (Stirling.stirlingSeq K) := by
    linarith
  have hst_lo : 1 ≤ Stirling.stirlingSeq K := by
    have hpi : (1 : ℝ) ≤ √Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    exact hpi.trans (Stirling.sqrt_pi_le_stirlingSeq hKne)
  have hst_hi : Stirling.stirlingSeq K ≤ Real.exp 1 := by
    have hK1 : Stirling.stirlingSeq K ≤ Stirling.stirlingSeq 1 := by
      have hanti : Stirling.stirlingSeq (K - 1).succ ≤ Stirling.stirlingSeq (0 : ℕ).succ :=
        Stirling.stirlingSeq'_antitone (Nat.zero_le (K - 1))
      have hsucc : (K - 1).succ = K := by omega
      rwa [hsucc] at hanti
    rw [Stirling.stirlingSeq_one] at hK1
    have hsq2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact hK1.trans (div_le_self (Real.exp_pos 1).le hsq2)
  have hlog_st_nn : 0 ≤ Real.log (Stirling.stirlingSeq K) := Real.log_nonneg hst_lo
  have hlog_st_le1 : Real.log (Stirling.stirlingSeq K) ≤ 1 := by
    simpa [Real.log_exp] using Real.log_le_log (by linarith) hst_hi
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log two_pos h2e
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge1
  rw [hdiff, abs_of_nonneg (by linarith)]
  linarith

private lemma tendsto_log_div_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ) ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun K : ℕ ↦ Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_rpow_neg_mul_log_sq_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-r) * (Real.log (K : ℝ)) ^ 2) atTop (𝓝 0) := by
  have h1 := tendsto_log_div_rpow_nat (half_pos hr)
  have h2 : Tendsto (fun K : ℕ ↦ (Real.log (K : ℝ) / (K : ℝ) ^ (r / 2)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.pow 2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  rw [div_pow, ← Real.rpow_natCast ((K : ℝ) ^ (r / 2)) 2, ← Real.rpow_mul hK_pos.le]
  have hmul : r / 2 * (2 : ℕ) = r := by push_cast; ring
  rw [hmul, Real.rpow_neg hK_pos.le, div_eq_inv_mul]

end ElementaryBounds

/-! ### Prime-cutoff deletion bounds and prime-count estimates -/

section CutoffDeletion

private lemma tsum_prime_sub_gt_le {f : Nat.Primes → ℝ} (hf_sum : Summable f)
    (hf_nn : ∀ p : Nat.Primes, 0 ≤ f p) {L B : ℝ} (hL : 0 ≤ L)
    (hf_le : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ≤ L → f p ≤ B) :
    0 ≤ (∑' p : Nat.Primes, f p) - (∑' p : Nat.Primes, if L < ((p : ℕ) : ℝ) then f p else 0) ∧
      (∑' p : Nat.Primes, f p) - (∑' p : Nat.Primes, if L < ((p : ℕ) : ℝ) then f p else 0) ≤
        (⌊L⌋₊.primeCounting : ℝ) * B := by
  have hgt_sum : Summable (fun p : Nat.Primes ↦ if L < ((p : ℕ) : ℝ) then f p else 0) :=
    hf_sum.of_nonneg_of_le (fun p ↦ by split_ifs; exacts [hf_nn p, le_rfl])
      (fun p ↦ by split_ifs; exacts [le_rfl, hf_nn p])
  have hsub : (∑' p : Nat.Primes, f p) -
      (∑' p : Nat.Primes, if L < ((p : ℕ) : ℝ) then f p else 0) =
      ∑' p : Nat.Primes, if ((p : ℕ) : ℝ) ≤ L then f p else 0 := by
    rw [← hf_sum.tsum_sub hgt_sum]
    refine tsum_congr fun p ↦ ?_
    by_cases h : L < ((p : ℕ) : ℝ)
    · have hnot : ¬ ((p : ℕ) : ℝ) ≤ L := not_le.mpr h
      simp [h, hnot]
    · have hle : ((p : ℕ) : ℝ) ≤ L := not_lt.mp h
      simp [h, hle]
  let P_nat : Finset ℕ := (Finset.range (⌊L⌋₊ + 1)).filter Nat.Prime
  let emb : {n : ℕ // n ∈ P_nat} ↪ Nat.Primes :=
    ⟨fun n ↦ ⟨n.1, (Finset.mem_filter.mp n.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩
  let S : Finset Nat.Primes := P_nat.attach.map emb
  have hmem_S : ∀ p : Nat.Primes, p ∈ S ↔ ((p : ℕ) : ℝ) ≤ L := fun p ↦ by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨⟨n, hn⟩, _, rfl⟩
      exact (Nat.le_floor_iff hL).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp hn).1))
    · intro hpL
      have hmemP : (p : ℕ) ∈ P_nat :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hL).mpr hpL)), p.2⟩
      exact ⟨⟨(p : ℕ), hmemP⟩, Finset.mem_attach _ _, rfl⟩
  have hcard_S : S.card = ⌊L⌋₊.primeCounting := by
    dsimp only [S]
    rw [Finset.card_map, Finset.card_attach, Nat.primeCounting,
      Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hfin : (∑' p : Nat.Primes, if ((p : ℕ) : ℝ) ≤ L then f p else 0) = ∑ p ∈ S, f p := by
    rw [tsum_eq_sum (s := S) fun p hp ↦ by
      have hnot : ¬ ((p : ℕ) : ℝ) ≤ L := mt (hmem_S p).mpr hp
      simp [hnot]]
    refine Finset.sum_congr rfl fun p hp ↦ by simp [(hmem_S p).mp hp]
  rw [hsub, hfin]
  refine ⟨Finset.sum_nonneg fun p _ ↦ hf_nn p, ?_⟩
  calc ∑ p ∈ S, f p
      ≤ ∑ _p ∈ S, B := Finset.sum_le_sum fun p hp ↦ hf_le p ((hmem_S p).mp hp)
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (⌊L⌋₊.primeCounting : ℝ) * B := by rw [hcard_S]

/-- Prime-cutoff deletion bound for $\mu_L(T)$ (`eq:allocation-mu-deletion`):
$0 \le \sum_p \frac{T^s}{p^s + T^s} - \mu_L(T) \le \pi(L)$ for $s > 1$, $L \ge 0$, $T > 0$. -/
theorem allocMean_deletion_bounds {s : ℝ} (hs : 1 < s) {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) :
    0 ≤ (∑' p : Nat.Primes, T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s)) - allocMean s L T ∧
      (∑' p : Nat.Primes, T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s)) - allocMean s L T ≤
        (⌊L⌋₊.primeCounting : ℝ) := by
  rw [allocMean_def]
  have h := tsum_prime_sub_gt_le (summable_allocKernelH_prime hs hT)
    (fun p ↦ by
      have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s])
    hL (fun p _ ↦ by
      have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      have hTs : 0 < T ^ s := Real.rpow_pos_of_pos hT s
      have hps : 0 < ((p : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hp s
      exact (div_le_one (add_pos hps hTs)).mpr (by linarith))
  simpa using h

/-- Prime-cutoff deletion bound for $F_L(T)$ (`eq:allocation-F-deletion`):
$0 \le \sum_p \log(1 + (T/p)^s) - F_L(T) \le \pi(L)(\log 2 + s \log T)$ for $s > 1$, $L \ge 0$,
$T \ge 2$. -/
theorem allocLogPartition_deletion_bounds {s : ℝ} (hs : 1 < s) {L T : ℝ} (hL : 0 ≤ L)
    (hT : 2 ≤ T) :
    0 ≤ (∑' p : Nat.Primes, Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)) - allocLogPartition s L T ∧
      (∑' p : Nat.Primes, Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)) - allocLogPartition s L T ≤
        (⌊L⌋₊.primeCounting : ℝ) * (Real.log 2 + s * Real.log T) := by
  have hT_pos : 0 < T := by linarith
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [allocLogPartition_def]
  refine tsum_prime_sub_gt_le (summable_allocKernelG_prime hs hT_pos)
    (fun p ↦ by
      have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      exact Real.log_nonneg (by linarith [Real.rpow_pos_of_pos (div_pos hT_pos hp) s]))
    hL (fun p _ ↦ ?_)
  have hp_ge1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt.le
  have hdiv_le : T / ((p : ℕ) : ℝ) ≤ T := div_le_self hT_pos.le hp_ge1
  have hpow_le : (T / ((p : ℕ) : ℝ)) ^ s ≤ T ^ s :=
    Real.rpow_le_rpow (by positivity) hdiv_le hs0.le
  have h1_le_Ts : (1 : ℝ) ≤ T ^ s := Real.one_le_rpow (by linarith) hs0.le
  have harg : 1 + (T / ((p : ℕ) : ℝ)) ^ s ≤ 2 * T ^ s := by linarith
  calc Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)
      ≤ Real.log (2 * T ^ s) := Real.log_le_log (by positivity) harg
    _ = Real.log 2 + s * Real.log T := by
        rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hT_pos s).ne', Real.log_rpow hT_pos]

/-- Uniform prime-cutoff count bound (`eq:allocation-cutoff-prime-count`): for fixed $s > 1$ and
$C > 0$, uniformly for $2 \le L \le C K^{1/s}$ with sufficiently large $K$,
$\pi(L) \ll_{s,C} K^{1/s} / \log K$. -/
theorem exists_primeCounting_cutoff_bound {s : ℝ} (hs : 1 < s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ B > 0, ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L →
      L ≤ C * (K : ℝ) ^ (1 / s) →
      (⌊L⌋₊.primeCounting : ℝ) ≤ B * (K : ℝ) ^ (1 / s) / Real.log (K : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_primeCounting_le_const_mul_div_log
  have hs0 : 0 < s := zero_lt_one.trans hs
  let K₀ : ℕ := max 3 (Nat.ceil (Real.exp (max 2 (-2 * s * Real.log C))) + 1)
  refine ⟨K₀, le_max_left _ _, 2 * s * c₁ * C, by positivity, fun K hK L hL2 hLC ↦ ?_⟩
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hK_ge_exp : Real.exp (max 2 (-2 * s * Real.log C)) ≤ (K : ℝ) := by
    have h1 : Nat.ceil (Real.exp (max 2 (-2 * s * Real.log C))) ≤ K :=
      Nat.le_of_succ_le ((le_max_right _ _).trans hK)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogK_ge : max 2 (-2 * s * Real.log C) ≤ Real.log (K : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hK_ge_exp
  have hlog_CK_ge : (1 / (2 * s)) * Real.log (K : ℝ) ≤ Real.log (C * (K : ℝ) ^ (1 / s)) := by
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hK_pos _).ne', Real.log_rpow hK_pos]
    have h2 : -2 * s * Real.log C ≤ Real.log (K : ℝ) := (le_max_right _ _).trans hlogK_ge
    have hdiv : -Real.log C ≤ (1 / (2 * s)) * Real.log (K : ℝ) := by
      have h2' : 2 * s * (-Real.log C) ≤ Real.log (K : ℝ) := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * s)]
      linarith
    have h1s : (1 / s) * Real.log (K : ℝ) =
        (1 / (2 * s)) * Real.log (K : ℝ) + (1 / (2 * s)) * Real.log (K : ℝ) := by ring
    linarith
  have hCK_ge2 : 2 ≤ C * (K : ℝ) ^ (1 / s) := hL2.trans hLC
  have hmono : (⌊L⌋₊.primeCounting : ℝ) ≤ (⌊C * (K : ℝ) ^ (1 / s)⌋₊.primeCounting : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hLC)
  have hpi := hc₁ (C * (K : ℝ) ^ (1 / s)) hCK_ge2
  calc (⌊L⌋₊.primeCounting : ℝ)
      ≤ c₁ * (C * (K : ℝ) ^ (1 / s)) / Real.log (C * (K : ℝ) ^ (1 / s)) := hmono.trans hpi
    _ ≤ c₁ * (C * (K : ℝ) ^ (1 / s)) / ((1 / (2 * s)) * Real.log (K : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity [Real.rpow_pos_of_pos hK_pos (1 / s)])
          (by positivity) hlog_CK_ge
    _ = 2 * s * c₁ * C * (K : ℝ) ^ (1 / s) / Real.log (K : ℝ) := by
        field_simp [hs0.ne', hlogK_pos.ne']

end CutoffDeletion

/-! ### Saddle-point bracketing and two-step asymptotic inversion -/

section SaddleAsymptotics

private lemma exists_allocMean_trial_asymp {s c : ℝ} (hs : 1 < s) (hc : 0 < c) {C : ℝ}
    (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L → L ≤ C * (K : ℝ) ^ (1 / s) →
      |allocMean s L (c * (K : ℝ) * Real.log (K : ℝ)) - Iconst s * c * (K : ℝ)| ≤ ε * (K : ℝ) := by
  obtain ⟨T₀, hT₀_ge2, C_H, hCH_pos, hH⟩ := exists_prime_sum_allocKernelH_asymp hs
  obtain ⟨K_pi, hKpi_ge3, B_pi, hBpi_pos, hpi⟩ := exists_primeCounting_cutoff_bound hs hC
  have hI_pos : 0 < Iconst s := Iconst_pos hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  let T : ℕ → ℝ := fun K ↦ c * (K : ℝ) * Real.log (K : ℝ)
  have hT_atTop : Tendsto T atTop atTop := by
    have hlog_atTop : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun K : ℕ ↦ (K : ℝ) * Real.log (K : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_atTop
    simpa [T, mul_assoc] using Tendsto.const_mul_atTop hc hmul
  have hlogT_div_logK : Tendsto (fun K : ℕ ↦ Real.log (T K) / Real.log (K : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun K : ℕ ↦
        1 + Real.log c / Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ))
        atTop (𝓝 (1 + 0 + 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).add
        tendsto_log_log_div_log_nat
    rw [add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    dsimp only [T]
    rw [Real.log_mul (mul_pos hc hK_pos).ne' hlogK_pos.ne', Real.log_mul hc.ne' hK_pos.ne']
    field_simp [hlogK_pos.ne']; ring
  have hratio_lim : Tendsto (fun K : ℕ ↦
      Real.log (K : ℝ) / Real.log (T K) * (1 + bconst s / Real.log (T K)) - 1)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / Real.log (T K)) atTop (𝓝 1) := by
      simpa [inv_div] using hlogT_div_logK.inv₀ one_ne_zero
    have hb : Tendsto (fun K : ℕ ↦ 1 + bconst s / Real.log (T K)) atTop (𝓝 1) := by
      have hlogT_atTop : Tendsto (fun K : ℕ ↦ Real.log (T K)) atTop atTop :=
        Real.tendsto_log_atTop.comp hT_atTop
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogT_atTop)
    simpa using (hinv.mul hb).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have herr_H : Tendsto (fun K : ℕ ↦ C_H * c * Real.log (K : ℝ) / (Real.log (T K)) ^ 3)
      atTop (𝓝 0) := by
    have hlogT_atTop : Tendsto (fun K : ℕ ↦ Real.log (T K)) atTop atTop :=
      Real.tendsto_log_atTop.comp hT_atTop
    have hinv : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / Real.log (T K)) atTop (𝓝 1) := by
      simpa [inv_div] using hlogT_div_logK.inv₀ one_ne_zero
    have hsq : Tendsto (fun K : ℕ ↦ 1 / (Real.log (T K)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hlogT_atTop.atTop_mul_atTop₀ hlogT_atTop |>.congr fun _ ↦
        (sq _).symm)
    have hprod : Tendsto (fun K : ℕ ↦
        (C_H * c) * (Real.log (K : ℝ) / Real.log (T K)) * (1 / (Real.log (T K)) ^ 2))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hinv).mul hsq)
    refine hprod.congr' ?_
    filter_upwards [hT_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with K hTK
    have hlogT_ne : Real.log (T K) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hlogT_ne]
  have herr_pi : Tendsto (fun K : ℕ ↦ B_pi * (K : ℝ) ^ (1 / s - 1) / Real.log (K : ℝ))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 / s - 1)) atTop (𝓝 0) := by
      have hneg : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
      have hcomp : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-(1 - 1 / s))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
      exact hcomp.congr fun K ↦ by congr 1; ring
    have hinv_log : Tendsto (fun K : ℕ ↦ (Real.log (K : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (hpow.const_mul B_pi).mul hinv_log
  have hcomb : Tendsto (fun K : ℕ ↦
      B_pi * (K : ℝ) ^ (1 / s - 1) / Real.log (K : ℝ) +
        C_H * c * Real.log (K : ℝ) / (Real.log (T K)) ^ 3 +
        Iconst s * c *
          |Real.log (K : ℝ) / Real.log (T K) * (1 + bconst s / Real.log (T K)) - 1|)
      atTop (𝓝 0) := by
    simpa using (herr_pi.add herr_H).add (hratio_lim.abs.const_mul (Iconst s * c))
  have hev := (hcomb.eventually (Iio_mem_nhds hε)).and
    ((hT_atTop.eventually (eventually_ge_atTop T₀)).and (eventually_ge_atTop K_pi))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  refine ⟨max 3 K₀, le_max_left _ _, fun K hK L hL2 hLC ↦ ?_⟩
  obtain ⟨hbound, hTK, hKpi⟩ := hK₀ K ((le_max_right _ _).trans hK)
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hT_pos : 0 < T K := by linarith
  have hlogT_pos : 0 < Real.log (T K) := Real.log_pos (by linarith)
  have hdel := allocMean_deletion_bounds hs (by linarith : 0 ≤ L) hT_pos
  have hpi_le := hpi K hKpi L hL2 hLC
  have hH_le := hH hTK
  have hmain_diff :
      |(Iconst s * T K / Real.log (T K)) * (1 + bconst s / Real.log (T K)) -
          Iconst s * c * (K : ℝ)| =
        Iconst s * c *
          |Real.log (K : ℝ) / Real.log (T K) * (1 + bconst s / Real.log (T K)) - 1| * (K : ℝ) := by
    have halg : (Iconst s * T K / Real.log (T K)) * (1 + bconst s / Real.log (T K)) -
        Iconst s * c * (K : ℝ) =
        (Iconst s * c * (K : ℝ)) *
          (Real.log (K : ℝ) / Real.log (T K) * (1 + bconst s / Real.log (T K)) - 1) := by
      dsimp only [T]; field_simp [hlogT_pos.ne']
    rw [halg, abs_mul, abs_of_pos (by positivity)]
    ring
  have hpi_rewrite : B_pi * (K : ℝ) ^ (1 / s) / Real.log (K : ℝ) =
      (B_pi * (K : ℝ) ^ (1 / s - 1) / Real.log (K : ℝ)) * (K : ℝ) := by
    have hpow : (K : ℝ) ^ (1 / s - 1) * (K : ℝ) = (K : ℝ) ^ (1 / s) := by
      rw [sub_eq_add_neg, Real.rpow_add hK_pos, Real.rpow_neg_one, mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', mul_one]
    calc B_pi * (K : ℝ) ^ (1 / s) / Real.log (K : ℝ)
        = B_pi * ((K : ℝ) ^ (1 / s - 1) * (K : ℝ)) / Real.log (K : ℝ) := by rw [hpow]
      _ = (B_pi * (K : ℝ) ^ (1 / s - 1) / Real.log (K : ℝ)) * (K : ℝ) := by ring
  have hCH_rewrite : C_H * T K / (Real.log (T K)) ^ 3 =
      (C_H * c * Real.log (K : ℝ) / (Real.log (T K)) ^ 3) * (K : ℝ) := by
    dsimp only [T]; ring
  set S_all := ∑' p : Nat.Primes, (T K) ^ s / (((p : ℕ) : ℝ) ^ s + (T K) ^ s)
  set M_all := (Iconst s * T K / Real.log (T K)) * (1 + bconst s / Real.log (T K))
  have htri : |allocMean s L (T K) - Iconst s * c * (K : ℝ)| ≤
      |allocMean s L (T K) - S_all| + |S_all - M_all| + |M_all - Iconst s * c * (K : ℝ)| := by
    have h1 := abs_add_le (allocMean s L (T K) - S_all) (S_all - Iconst s * c * (K : ℝ))
    have h2 := abs_add_le (S_all - M_all) (M_all - Iconst s * c * (K : ℝ))
    have heq1 : allocMean s L (T K) - S_all + (S_all - Iconst s * c * (K : ℝ)) =
        allocMean s L (T K) - Iconst s * c * (K : ℝ) := by ring
    have heq2 : S_all - M_all + (M_all - Iconst s * c * (K : ℝ)) =
        S_all - Iconst s * c * (K : ℝ) := by ring
    rw [heq1] at h1; rw [heq2] at h2; linarith
  have hdel_abs : |allocMean s L (T K) - S_all| ≤ (⌊L⌋₊.primeCounting : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg hdel.1]; exact hdel.2
  calc |allocMean s L (T K) - Iconst s * c * (K : ℝ)|
      ≤ (⌊L⌋₊.primeCounting : ℝ) + C_H * T K / (Real.log (T K)) ^ 3 +
          Iconst s * c *
            |Real.log (K : ℝ) / Real.log (T K) * (1 + bconst s / Real.log (T K)) - 1| *
              (K : ℝ) := by
        rw [← hmain_diff]; linarith
    _ ≤ (B_pi * (K : ℝ) ^ (1 / s - 1) / Real.log (K : ℝ) +
            C_H * c * Real.log (K : ℝ) / (Real.log (T K)) ^ 3 +
            Iconst s * c *
              |Real.log (K : ℝ) / Real.log (T K) * (1 + bconst s / Real.log (T K)) - 1|) *
          (K : ℝ) := by
        linarith only [hpi_le, hpi_rewrite, hCH_rewrite]
    _ ≤ ε * (K : ℝ) := mul_le_mul_of_nonneg_right hbound.le hK_pos.le

/-- Saddle-point bracketing (`eq:allocation-T-size`): for fixed $s > 1$ and $C > 0$, uniformly for
$2 \le L \le C K^{1/s}$ with sufficiently large $K$,
$\frac{K \log K}{2 I_s} < T_{K,L} < \frac{2 K \log K}{I_s}$. -/
theorem exists_allocSaddle_bracketing {s : ℝ} (hs : 1 < s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L → L ≤ C * (K : ℝ) ^ (1 / s) →
      (K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s) < allocSaddle s L K ∧
        allocSaddle s L K < 2 * (K : ℝ) * Real.log (K : ℝ) / Iconst s := by
  have hI_pos : 0 < Iconst s := Iconst_pos hs
  obtain ⟨K₁, hK₁, hlo⟩ := exists_allocMean_trial_asymp hs (c := 1 / (2 * Iconst s))
    (by positivity) hC (ε := 1 / 4) (by norm_num)
  obtain ⟨K₂, hK₂, hhi⟩ := exists_allocMean_trial_asymp hs (c := 2 / Iconst s)
    (by positivity) hC (ε := 1 / 2) (by norm_num)
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun K hK L hL2 hLC ↦ ?_⟩
  have hK3 : 3 ≤ K := (hK₁.trans (le_max_left _ _)).trans hK
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hT_pos : 0 < allocSaddle s L K := allocSaddle_pos hs L hK1
  have hT_eq : allocMean s L (allocSaddle s L K) = (K : ℝ) := allocMean_allocSaddle hs L hK1
  have hlo' := hlo K ((le_max_left _ _).trans hK) L hL2 hLC
  have hhi' := hhi K ((le_max_right _ _).trans hK) L hL2 hLC
  have hc1 : Iconst s * (1 / (2 * Iconst s)) * (K : ℝ) = (1 / 2) * (K : ℝ) := by
    field_simp [hI_pos.ne']
  have hc2 : Iconst s * (2 / Iconst s) * (K : ℝ) = 2 * (K : ℝ) := by
    field_simp [hI_pos.ne']
  have harg1 : (1 / (2 * Iconst s)) * (K : ℝ) * Real.log (K : ℝ) =
      (K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s) := by ring
  have harg2 : (2 / Iconst s) * (K : ℝ) * Real.log (K : ℝ) =
      2 * (K : ℝ) * Real.log (K : ℝ) / Iconst s := by ring
  rw [hc1, harg1, abs_le] at hlo'
  rw [hc2, harg2, abs_le] at hhi'
  have hlt1 : allocMean s L ((K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s)) <
      allocMean s L (allocSaddle s L K) := by linarith
  have hlt2 : allocMean s L (allocSaddle s L K) <
      allocMean s L (2 * (K : ℝ) * Real.log (K : ℝ) / Iconst s) := by linarith
  have hmono := allocMean_strictMonoOn hs L
  have hlo_pos : 0 < (K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s) := by positivity
  have hhi_pos : 0 < 2 * (K : ℝ) * Real.log (K : ℝ) / Iconst s := by positivity
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact (not_lt_of_ge (hmono.monotoneOn hT_pos hlo_pos (not_lt.mp hle))) hlt1
  · by_contra hle
    exact (not_lt_of_ge (hmono.monotoneOn hhi_pos hT_pos (not_lt.mp hle))) hlt2

private lemma exists_saddle_cutoff_equations {s : ℝ} (hs : 1 < s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ D > 0, ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L →
      L ≤ C * (K : ℝ) ^ (1 / s) →
      let T := allocSaddle s L K
      2 ≤ T ∧
        (1 / 2) * Real.log (K : ℝ) ≤ Real.log T ∧
        Real.log T ≤ 2 * Real.log (K : ℝ) ∧
        |Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))| ≤
          Real.log 2 + |Real.log (Iconst s)| ∧
        |(K : ℝ) * Real.log T / (Iconst s * T) - (1 + bconst s / Real.log T)| ≤
          D / (Real.log T) ^ 2 ∧
        |allocLogPartition s L T * Real.log T / (s * Iconst s * T) -
            (1 + (1 + bconst s) / Real.log T)| ≤
          D / (Real.log T) ^ 2 := by
  obtain ⟨K_br, hKbr_ge3, hbr⟩ := exists_allocSaddle_bracketing hs hC
  obtain ⟨K_pi, hKpi_ge3, B_pi, hBpi_pos, hpi⟩ := exists_primeCounting_cutoff_bound hs hC
  obtain ⟨T₀_H, hT₀H, C_H, hCH_pos, hH⟩ := exists_prime_sum_allocKernelH_asymp hs
  obtain ⟨T₀_G, hT₀G, C_G, hCG_pos, hG⟩ := exists_prime_sum_allocKernelG_asymp hs
  have hI_pos : 0 < Iconst s := Iconst_pos hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  let M_log : ℝ := Real.log 2 + |Real.log (Iconst s)|
  have hM_log_nn : 0 ≤ M_log := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hTlo_atTop : Tendsto (fun K : ℕ ↦ (K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s))
      atTop atTop := by
    have hmul : Tendsto (fun K : ℕ ↦ (K : ℝ) * Real.log (K : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv, mul_comm] using
      Tendsto.const_mul_atTop (inv_pos.mpr (mul_pos two_pos hI_pos)) hmul
  have hdel_small : Tendsto (fun K : ℕ ↦
      B_pi * (K : ℝ) ^ (1 / s - 1) * (Real.log 2 + 2 * s * Real.log (K : ℝ)) *
        Real.log (K : ℝ)) atTop (𝓝 0) := by
    have hr : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs0).mpr hs)
    have h1 := tendsto_rpow_neg_mul_log_sq_nat hr
    have h2 : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-(1 - 1 / s)) * Real.log (K : ℝ)) atTop (𝓝 0) := by
      have := tendsto_log_div_rpow_nat hr
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      rw [Real.rpow_neg hK_pos.le, div_eq_inv_mul]
    have hcomb : Tendsto (fun K : ℕ ↦
        (B_pi * Real.log 2) * ((K : ℝ) ^ (-(1 - 1 / s)) * Real.log (K : ℝ)) +
          (2 * s * B_pi) * ((K : ℝ) ^ (-(1 - 1 / s)) * (Real.log (K : ℝ)) ^ 2))
        atTop (𝓝 0) := by
      simpa using (h2.const_mul (B_pi * Real.log 2)).add (h1.const_mul (2 * s * B_pi))
    refine hcomb.congr fun K ↦ ?_
    have hexp : -(1 - 1 / s) = 1 / s - 1 := by ring
    rw [hexp]; ring
  have hll_div : Tendsto (fun K : ℕ ↦
      (Real.log (Real.log (K : ℝ)) + M_log) / Real.log (K : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_log_log_div_log_nat
    have h2 : Tendsto (fun K : ℕ ↦ M_log / Real.log (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [add_div] using h1.add h2
  have hev :=
    (hTlo_atTop.eventually (eventually_ge_atTop (max (max T₀_H T₀_G) (Real.exp 2)))).and
      ((hll_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        ((hdel_small.eventually
            (Iio_mem_nhds (inv_pos.mpr (by positivity : 0 < 16 * Iconst s)))).and
          (eventually_ge_atTop (max K_br K_pi))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  let D : ℝ := (C_H + 1) / Iconst s + (C_G + 1) / (s * Iconst s)
  refine ⟨max 3 K₀, le_max_left _ _, D, by positivity, fun K hK L hL2 hLC ↦ ?_⟩
  obtain ⟨hTlo_big, hll_lt, hdel_lt, hK_ge⟩ := hK₀ K ((le_max_right _ _).trans hK)
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  set T := allocSaddle s L K
  obtain ⟨hT_lo, hT_hi⟩ := hbr K ((le_max_left _ _).trans hK_ge) L hL2 hLC
  have hT_ge_max : max (max T₀_H T₀_G) (Real.exp 2) ≤ T := hTlo_big.trans hT_lo.le
  have hT_ge_TH : T₀_H ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_ge_max
  have hT_ge_TG : T₀_G ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT_ge_max
  have hT_ge2 : 2 ≤ T := hT₀H.trans hT_ge_TH
  have hT_pos : 0 < T := by linarith
  have hlogT_ge2 : 2 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2)
      ((le_max_right _ _).trans hT_ge_max)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlog_T_diff : |Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))| ≤ M_log := by
    have hlog_lo := Real.log_lt_log (by positivity) hT_lo
    have hlog_hi := Real.log_lt_log hT_pos hT_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hK_pos.ne' hlogK_pos.ne',
      Real.log_mul two_ne_zero hI_pos.ne'] at hlog_lo
    rw [Real.log_div (by positivity) hI_pos.ne',
      Real.log_mul (by positivity) hlogK_pos.ne', Real.log_mul two_ne_zero hK_pos.ne'] at hlog_hi
    rw [abs_le]
    have hI_abs := neg_abs_le (Real.log (Iconst s))
    have hI_abs' := le_abs_self (Real.log (Iconst s))
    constructor <;> dsimp only [M_log] <;> linarith
  have hlogT_lo : (1 / 2) * Real.log (K : ℝ) ≤ Real.log T := by
    have h1 : Real.log (Real.log (K : ℝ)) + M_log ≤ (1 / 2) * Real.log (K : ℝ) := by
      have := (div_lt_iff₀ hlogK_pos).mp hll_lt
      linarith
    have h2 := (abs_le.mp hlog_T_diff).1
    have hlogK_gt1 : 1 ≤ Real.log (K : ℝ) := by
      have h3e : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h3K : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (h3e.trans h3K)
    have hll_nn : 0 ≤ Real.log (Real.log (K : ℝ)) := Real.log_nonneg hlogK_gt1
    linarith
  have hlogT_hi : Real.log T ≤ 2 * Real.log (K : ℝ) := by
    have h1 : Real.log (Real.log (K : ℝ)) + M_log ≤ (1 / 2) * Real.log (K : ℝ) := by
      have := (div_lt_iff₀ hlogK_pos).mp hll_lt
      linarith
    have h2 := (abs_le.mp hlog_T_diff).2
    linarith
  have hpi_le := hpi K ((le_max_right _ _).trans hK_ge) L hL2 hLC
  have hdel_common : (⌊L⌋₊.primeCounting : ℝ) * (Real.log 2 + s * Real.log T) ≤
      T / (Real.log T) ^ 3 := by
    have hscale : (K : ℝ) / (16 * Iconst s * (Real.log (K : ℝ)) ^ 2) ≤ T / (Real.log T) ^ 3 := by
      have hnum : (K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s) ≤ T := hT_lo.le
      have hden : (Real.log T) ^ 3 ≤ 8 * (Real.log (K : ℝ)) ^ 3 := by
        calc (Real.log T) ^ 3 ≤ (2 * Real.log (K : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogT_pos.le hlogT_hi 3
          _ = 8 * (Real.log (K : ℝ)) ^ 3 := by ring
      calc (K : ℝ) / (16 * Iconst s * (Real.log (K : ℝ)) ^ 2)
          = ((K : ℝ) * Real.log (K : ℝ) / (2 * Iconst s)) / (8 * (Real.log (K : ℝ)) ^ 3) := by
            field_simp [hI_pos.ne', hlogK_pos.ne']; ring
        _ ≤ T / (Real.log T) ^ 3 :=
            div_le_div₀ hT_pos.le hnum (pow_pos hlogT_pos 3) hden
    have hpow_eq : (K : ℝ) ^ (1 / s) = (K : ℝ) ^ (1 / s - 1) * (K : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hK_pos, Real.rpow_neg_one, mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', mul_one]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hprod_le : (⌊L⌋₊.primeCounting : ℝ) * (Real.log 2 + s * Real.log T) ≤
        (B_pi * (K : ℝ) ^ (1 / s - 1) * (Real.log 2 + 2 * s * Real.log (K : ℝ)) *
          Real.log (K : ℝ)) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) := by
      have hfactor : Real.log 2 + s * Real.log T ≤ Real.log 2 + 2 * s * Real.log (K : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hlogT_hi hs0.le]
      calc (⌊L⌋₊.primeCounting : ℝ) * (Real.log 2 + s * Real.log T)
          ≤ (B_pi * (K : ℝ) ^ (1 / s) / Real.log (K : ℝ)) *
              (Real.log 2 + 2 * s * Real.log (K : ℝ)) :=
            mul_le_mul hpi_le hfactor (by positivity)
              (by positivity [Real.rpow_pos_of_pos hK_pos (1 / s)])
        _ = (B_pi * (K : ℝ) ^ (1 / s - 1) * (Real.log 2 + 2 * s * Real.log (K : ℝ)) *
              Real.log (K : ℝ)) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) := by
            rw [hpow_eq]; field_simp [hlogK_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hdel_lt.le
      (div_nonneg hK_pos.le (sq_nonneg (Real.log (K : ℝ))))
    have hrhs : (16 * Iconst s)⁻¹ * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) =
        (K : ℝ) / (16 * Iconst s * (Real.log (K : ℝ)) ^ 2) := by ring
    exact hprod_le.trans (hmul.trans (hrhs.trans_le hscale))
  have hpi_le_T : (⌊L⌋₊.primeCounting : ℝ) ≤ T / (Real.log T) ^ 3 := by
    have h1 : (1 : ℝ) ≤ Real.log 2 + s * Real.log T := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    calc (⌊L⌋₊.primeCounting : ℝ)
        = (⌊L⌋₊.primeCounting : ℝ) * 1 := (mul_one _).symm
      _ ≤ (⌊L⌋₊.primeCounting : ℝ) * (Real.log 2 + s * Real.log T) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ T / (Real.log T) ^ 3 := hdel_common
  have hmu_eq : allocMean s L T = (K : ℝ) := allocMean_allocSaddle hs L hK1
  have hdel_H := allocMean_deletion_bounds hs (by linarith : 0 ≤ L) hT_pos
  have hH_err : |(K : ℝ) - (Iconst s * T / Real.log T) * (1 + bconst s / Real.log T)| ≤
      (C_H + 1) * T / (Real.log T) ^ 3 := by
    have hH' := hH hT_ge_TH
    set S_H := ∑' p : Nat.Primes, T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s)
    set M_H := (Iconst s * T / Real.log T) * (1 + bconst s / Real.log T)
    have htri : |(K : ℝ) - M_H| ≤ |S_H - M_H| + |S_H - (K : ℝ)| := by
      have h := abs_add_le (S_H - M_H) ((K : ℝ) - S_H)
      rw [show S_H - M_H + ((K : ℝ) - S_H) = (K : ℝ) - M_H by ring, abs_sub_comm (K : ℝ) S_H] at h
      exact h
    have hdel_abs : |S_H - (K : ℝ)| ≤ T / (Real.log T) ^ 3 := by
      rw [← hmu_eq, abs_of_nonneg hdel_H.1]; exact hdel_H.2.trans hpi_le_T
    calc |(K : ℝ) - M_H| ≤ C_H * T / (Real.log T) ^ 3 + T / (Real.log T) ^ 3 := by linarith
      _ = (C_H + 1) * T / (Real.log T) ^ 3 := by ring
  have hdel_G := allocLogPartition_deletion_bounds hs (by linarith : 0 ≤ L) hT_ge2
  have hG_err : |allocLogPartition s L T -
      (s * Iconst s * T / Real.log T) * (1 + (1 + bconst s) / Real.log T)| ≤
      (C_G + 1) * T / (Real.log T) ^ 3 := by
    have hG' := hG hT_ge_TG
    set S_G := ∑' p : Nat.Primes, Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)
    set M_G := (s * Iconst s * T / Real.log T) * (1 + (1 + bconst s) / Real.log T)
    have htri : |allocLogPartition s L T - M_G| ≤
        |S_G - M_G| + |S_G - allocLogPartition s L T| := by
      have h := abs_add_le (S_G - M_G) (allocLogPartition s L T - S_G)
      rw [show S_G - M_G + (allocLogPartition s L T - S_G) = allocLogPartition s L T - M_G by ring,
        abs_sub_comm (allocLogPartition s L T) S_G] at h
      exact h
    have hdel_abs : |S_G - allocLogPartition s L T| ≤ T / (Real.log T) ^ 3 := by
      rw [abs_of_nonneg hdel_G.1]; exact hdel_G.2.trans hdel_common
    calc |allocLogPartition s L T - M_G|
        ≤ C_G * T / (Real.log T) ^ 3 + T / (Real.log T) ^ 3 := by linarith
      _ = (C_G + 1) * T / (Real.log T) ^ 3 := by ring
  have hu_bound : |(K : ℝ) * Real.log T / (Iconst s * T) - (1 + bconst s / Real.log T)| ≤
      D / (Real.log T) ^ 2 := by
    have hfac : 0 < Real.log T / (Iconst s * T) := by positivity
    have hrew : (K : ℝ) * Real.log T / (Iconst s * T) - (1 + bconst s / Real.log T) =
        (Real.log T / (Iconst s * T)) *
          ((K : ℝ) - (Iconst s * T / Real.log T) * (1 + bconst s / Real.log T)) := by
      field_simp [hI_pos.ne', hT_pos.ne', hlogT_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hfac]
    calc (Real.log T / (Iconst s * T)) *
            |(K : ℝ) - (Iconst s * T / Real.log T) * (1 + bconst s / Real.log T)|
        ≤ (Real.log T / (Iconst s * T)) * ((C_H + 1) * T / (Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left hH_err hfac.le
      _ = ((C_H + 1) / Iconst s) / (Real.log T) ^ 2 := by
          field_simp [hI_pos.ne', hT_pos.ne', hlogT_pos.ne']
      _ ≤ D / (Real.log T) ^ 2 := by
          gcongr; dsimp only [D]; linarith [show (0 : ℝ) ≤ (C_G + 1) / (s * Iconst s) by positivity]
  have hv_bound : |allocLogPartition s L T * Real.log T / (s * Iconst s * T) -
      (1 + (1 + bconst s) / Real.log T)| ≤ D / (Real.log T) ^ 2 := by
    have hfac : 0 < Real.log T / (s * Iconst s * T) := by positivity
    have hrew : allocLogPartition s L T * Real.log T / (s * Iconst s * T) -
        (1 + (1 + bconst s) / Real.log T) =
        (Real.log T / (s * Iconst s * T)) *
          (allocLogPartition s L T -
            (s * Iconst s * T / Real.log T) * (1 + (1 + bconst s) / Real.log T)) := by
      field_simp [hs0.ne', hI_pos.ne', hT_pos.ne', hlogT_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hfac]
    calc (Real.log T / (s * Iconst s * T)) *
            |allocLogPartition s L T -
              (s * Iconst s * T / Real.log T) * (1 + (1 + bconst s) / Real.log T)|
        ≤ (Real.log T / (s * Iconst s * T)) * ((C_G + 1) * T / (Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left hG_err hfac.le
      _ = ((C_G + 1) / (s * Iconst s)) / (Real.log T) ^ 2 := by
          field_simp [hs0.ne', hI_pos.ne', hT_pos.ne', hlogT_pos.ne']
      _ ≤ D / (Real.log T) ^ 2 := by
          gcongr; dsimp only [D]; linarith [show (0 : ℝ) ≤ (C_H + 1) / Iconst s by positivity]
  exact ⟨hT_ge2, hlogT_lo, hlogT_hi, hlog_T_diff, hu_bound, hv_bound⟩

/-- Asymptotic evaluation of $F_L(T_{K,L})$ at the saddle point (`eq:allocation-F-at-saddle`):
for fixed $s > 1$ and $C > 0$, uniformly for $2 \le L \le C K^{1/s}$ with sufficiently large $K$,
$F_L(T_{K,L}) = s K (1 + (\log T_{K,L})^{-1} + O_{s,C}((\log T_{K,L})^{-2}))$. -/
theorem exists_allocLogPartition_at_saddle_asymp {s : ℝ} (hs : 1 < s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ M > 0, ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L →
      L ≤ C * (K : ℝ) ^ (1 / s) →
      let T := allocSaddle s L K
      |allocLogPartition s L T - s * (K : ℝ) * (1 + 1 / Real.log T)| ≤
        M * (K : ℝ) / (Real.log T) ^ 2 := by
  obtain ⟨K₁, hK₁, D, hD_pos, hcut⟩ := exists_saddle_cutoff_equations hs hC
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hI_pos : 0 < Iconst s := Iconst_pos hs
  let L_thr : ℝ := max 2 (4 * (|bconst s| + D))
  let K₀ : ℕ := max K₁ (Nat.ceil (Real.exp (2 * L_thr)) + 1)
  let M : ℝ := 2 * s * (D + 2 * D + |bconst s|) + 1
  refine ⟨K₀, hK₁.trans (le_max_left _ _), M, by positivity, fun K hK L hL2 hLC ↦ ?_⟩
  dsimp only
  obtain ⟨hT_ge2, hlogT_lo, _, _, hu_bd, hv_bd⟩ := hcut K ((le_max_left _ _).trans hK) L hL2 hLC
  set T := allocSaddle s L K
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have hK3 : 3 ≤ K := (hK₁.trans (le_max_left _ _)).trans hK
    exact_mod_cast (by omega : 0 < K)
  have hT_pos : 0 < T := by linarith
  have hlogK_ge : 2 * L_thr ≤ Real.log (K : ℝ) := by
    have h1 : Real.exp (2 * L_thr) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hK))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlogT_ge : L_thr ≤ Real.log T := by linarith
  have hlogT_ge2 : 2 ≤ Real.log T := (le_max_left _ _).trans hlogT_ge
  have hlogT_pos : 0 < Real.log T := by linarith
  set α : ℝ := 1 / Real.log T
  have hα_pos : 0 < α := by positivity
  have hα_le_half : α ≤ 1 / 2 := by
    dsimp only [α]; rw [div_le_iff₀ hlogT_pos]; linarith
  set u : ℝ := (K : ℝ) * Real.log T / (Iconst s * T)
  set v : ℝ := allocLogPartition s L T * Real.log T / (s * Iconst s * T)
  set eu : ℝ := u - (1 + bconst s * α)
  set ev : ℝ := v - (1 + (1 + bconst s) * α)
  have heu : |eu| ≤ D * α ^ 2 := by
    have h1 : bconst s / Real.log T = bconst s * α := by dsimp only [α]; ring
    have h2 : D / (Real.log T) ^ 2 = D * α ^ 2 := by dsimp only [α]; ring
    dsimp only [eu]; rw [← h1, ← h2]; exact hu_bd
  have hev : |ev| ≤ D * α ^ 2 := by
    have h1 : (1 + bconst s) / Real.log T = (1 + bconst s) * α := by dsimp only [α]; ring
    have h2 : D / (Real.log T) ^ 2 = D * α ^ 2 := by dsimp only [α]; ring
    dsimp only [ev]; rw [← h1, ← h2]; exact hv_bd
  have hu_ge_half : (1 / 2 : ℝ) ≤ u := by
    have hα_bd : (|bconst s| + D) * α ≤ 1 / 4 := by
      have h4 : 4 * (|bconst s| + D) ≤ Real.log T := (le_max_right _ _).trans hlogT_ge
      dsimp only [α]; rw [mul_one_div, div_le_iff₀ hlogT_pos]; linarith
    have hα_sq : α ^ 2 ≤ α := by nlinarith
    have h1 : |u - 1| ≤ |bconst s| * α + D * α ^ 2 := by
      have hsub : u - 1 = bconst s * α + eu := by dsimp only [eu]; ring
      rw [hsub]
      calc |bconst s * α + eu| ≤ |bconst s * α| + |eu| := abs_add_le _ _
        _ = |bconst s| * α + |eu| := by rw [abs_mul, abs_of_pos hα_pos]
        _ ≤ |bconst s| * α + D * α ^ 2 := by linarith
    have h2 : |u - 1| ≤ 1 / 2 := by nlinarith
    linarith [(abs_le.mp h2).1]
  have hu_pos : 0 < u := by linarith
  have hvu_ratio : v / u = allocLogPartition s L T / (s * (K : ℝ)) := by
    dsimp only [u, v]
    field_simp [hs0.ne', hI_pos.ne', hT_pos.ne', hlogT_pos.ne', hK_pos.ne']
  have hnum_id : v - u * (1 + α) = ev - eu * (1 + α) - bconst s * α ^ 2 := by
    dsimp only [eu, ev]; ring
  have hnum_abs : |v - u * (1 + α)| ≤ (D + 2 * D + |bconst s|) * α ^ 2 := by
    rw [hnum_id]
    have h1 : |ev - eu * (1 + α) - bconst s * α ^ 2| ≤
        |ev| + |eu| * (1 + α) + |bconst s| * α ^ 2 := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hneg1 : |-(bconst s * α ^ 2)| = |bconst s| * α ^ 2 := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg α)]
      have hneg2 : |-(eu * (1 + α))| = |eu| * (1 + α) := by
        rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 + α)]
      linarith only [abs_add_le (ev + -(eu * (1 + α))) (-(bconst s * α ^ 2)),
        abs_add_le ev (-(eu * (1 + α))), hneg1, hneg2]
    nlinarith only [h1, heu, hev, hα_le_half, abs_nonneg eu]
  have hratio_bd : |v / u - (1 + α)| ≤ 2 * (D + 2 * D + |bconst s|) * α ^ 2 := by
    rw [show v / u - (1 + α) = (v - u * (1 + α)) / u by field_simp [hu_pos.ne'],
      abs_div, abs_of_pos hu_pos]
    calc |v - u * (1 + α)| / u
        ≤ ((D + 2 * D + |bconst s|) * α ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum_abs (by norm_num) hu_ge_half
      _ = 2 * (D + 2 * D + |bconst s|) * α ^ 2 := by ring
  have hfinal_id : allocLogPartition s L T - s * (K : ℝ) * (1 + 1 / Real.log T) =
      (s * (K : ℝ)) * (v / u - (1 + α)) := by
    rw [hvu_ratio]; dsimp only [α]; field_simp [hs0.ne', hK_pos.ne']
  rw [hfinal_id, abs_mul, abs_of_pos (by positivity)]
  calc s * (K : ℝ) * |v / u - (1 + α)|
      ≤ s * (K : ℝ) * (2 * (D + 2 * D + |bconst s|) * α ^ 2) :=
        mul_le_mul_of_nonneg_left hratio_bd (by positivity)
    _ = (2 * s * (D + 2 * D + |bconst s|)) * (K : ℝ) / (Real.log T) ^ 2 := by
        dsimp only [α]; ring
    _ ≤ M * (K : ℝ) / (Real.log T) ^ 2 := by
        gcongr; dsimp only [M]; linarith

/-- Two-step sharp expansion of $\log T_{K,L}$ (`eq:allocation-sharp-saddle`): for fixed $s > 1$
and $C > 0$, uniformly for $2 \le L \le C K^{1/s}$ with sufficiently large $K$,
$\log T_{K,L} = \log K + \log\log K - \log I_s + (\log\log K - \log I_s - b_s) / \log K
+ O_{s,C}((\log\log K)^2 / (\log K)^2)$. -/
theorem exists_log_allocSaddle_sharp_expansion {s : ℝ} (hs : 1 < s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ M > 0, ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L →
      L ≤ C * (K : ℝ) ^ (1 / s) →
      let T := allocSaddle s L K
      |Real.log T -
          (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst s) +
            (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s) - bconst s) / Real.log (K : ℝ))| ≤
        M * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
  obtain ⟨K₁, hK₁, D, hD_pos, hcut⟩ := exists_saddle_cutoff_equations hs hC
  have hI_pos : 0 < Iconst s := Iconst_pos hs
  let M_log : ℝ := Real.log 2 + |Real.log (Iconst s)|
  have hM_log_nn : 0 ≤ M_log := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  -- Derived constants for the two-step fixed-point refinement
  let D3 : ℝ := 2 * (|bconst s| + D) ^ 2 + D
  let D4 : ℝ := 2 * (1 + M_log)
  let D5 : ℝ := 2 * (1 + M_log)
  let D6 : ℝ := D5 + 2 * |bconst s| + 4 * D3
  let D7 : ℝ := 1 + |Real.log (Iconst s)| + D6
  let M : ℝ := 2 * D7 ^ 2 + D6 + |bconst s| * D4 + 4 * D3 + 1
  have hD3_nn : 0 ≤ D3 := by positivity
  have hD4_nn : 0 ≤ D4 := by positivity
  have hD6_nn : 0 ≤ D6 := by positivity
  -- Thresholds ensuring log log K ≥ 1 and all small arguments have |·| ≤ 1/2
  have hll_zero : Tendsto (fun K : ℕ ↦
      (1 + M_log + |Real.log (Iconst s)| + D6) *
        Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      tendsto_log_log_div_log_nat.const_mul (1 + M_log + |Real.log (Iconst s)| + D6)
  let L_thr : ℝ := max (Real.exp 1) (4 * (|bconst s| + D))
  have hev := (hll_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop (max K₁ (Nat.ceil (Real.exp (2 * L_thr)) + 1)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  refine ⟨max 3 K₀, le_max_left _ _, M, by positivity, fun K hK L hL2 hLC ↦ ?_⟩
  dsimp only
  obtain ⟨hll_small, hK_ge⟩ := hK₀ K ((le_max_right _ _).trans hK)
  obtain ⟨hT_ge2, hlogT_lo, _, hlogT_diff, hu_bd, _⟩ :=
    hcut K ((le_max_left _ _).trans hK_ge) L hL2 hLC
  set T := allocSaddle s L K
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hT_pos : 0 < T := by linarith only [hT_ge2]
  have hlogK_ge : 2 * L_thr ≤ Real.log (K : ℝ) := by
    have h1 : Real.exp (2 * L_thr) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hK_ge))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlogT_ge : L_thr ≤ Real.log T := by linarith only [hlogT_lo, hlogK_ge]
  have hlogK_ge_e : Real.exp 1 ≤ Real.log (K : ℝ) := by
    have hL : Real.exp 1 ≤ L_thr := le_max_left _ _
    linarith only [hL, hlogK_ge, Real.exp_pos 1]
  have hlogK_pos : 0 < Real.log (K : ℝ) := (Real.exp_pos 1).trans_le hlogK_ge_e
  have hlogK_ge1 : 1 ≤ Real.log (K : ℝ) :=
    (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hlogK_ge_e
  have hllK_ge1 : 1 ≤ Real.log (Real.log (K : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogK_ge_e
  have hllK_pos : 0 < Real.log (Real.log (K : ℝ)) := by linarith only [hllK_ge1]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hL : Real.exp 1 ≤ L_thr := le_max_left _ _
    linarith only [hL, hlogT_ge, Real.add_one_le_exp (1 : ℝ)]
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_ge1]
  -- Step 1: Saddle log equation `eq:allocation-saddle-log-equation`
  set u : ℝ := (K : ℝ) * Real.log T / (Iconst s * T)
  set x : ℝ := u - 1
  set eu : ℝ := u - (1 + bconst s / Real.log T)
  have hx_eq : x = bconst s / Real.log T + eu := by dsimp only [x, eu]; ring
  have hx_abs : |x| ≤ (|bconst s| + D) / Real.log T := by
    rw [hx_eq]
    have h1 : |bconst s / Real.log T + eu| ≤ |bconst s| / Real.log T + D / (Real.log T) ^ 2 := by
      calc |bconst s / Real.log T + eu|
          ≤ |bconst s / Real.log T| + |eu| := abs_add_le _ _
        _ = |bconst s| / Real.log T + |eu| := by rw [abs_div, abs_of_pos hlogT_pos]
        _ ≤ |bconst s| / Real.log T + D / (Real.log T) ^ 2 := by linarith only [hu_bd]
    have h2 : D / (Real.log T) ^ 2 ≤ D / Real.log T :=
      div_le_div_of_nonneg_left hD_pos.le hlogT_pos (by nlinarith only [hlogT_ge1])
    linarith only [h1, h2, add_div (|bconst s|) D (Real.log T)]
  have hx_half : -(1 / 2 : ℝ) ≤ x := by
    have h4 : 4 * (|bconst s| + D) ≤ Real.log T := (le_max_right _ _).trans hlogT_ge
    have hx_le : |x| ≤ 1 / 4 := hx_abs.trans ((div_le_iff₀ hlogT_pos).mpr (by linarith only [h4]))
    linarith only [(abs_le.mp hx_le).1]
  have hlog_u : Real.log (1 + x) =
      Real.log (K : ℝ) + Real.log (Real.log T) - Real.log (Iconst s) - Real.log T := by
    have h1x : 1 + x = u := by dsimp only [x]; ring
    rw [h1x]
    dsimp only [u]
    rw [Real.log_div (mul_pos hK_pos hlogT_pos).ne' (mul_pos hI_pos hT_pos).ne',
      Real.log_mul hK_pos.ne' hlogT_pos.ne', Real.log_mul hI_pos.ne' hT_pos.ne']
    ring
  have hsaddle_eq : |Real.log T -
      (Real.log (K : ℝ) - Real.log (Iconst s) + Real.log (Real.log T) - bconst s / Real.log T)| ≤
      D3 / (Real.log T) ^ 2 := by
    have hrew : Real.log T -
        (Real.log (K : ℝ) - Real.log (Iconst s) + Real.log (Real.log T) - bconst s / Real.log T) =
        -(Real.log (1 + x) - x) - eu := by
      rw [hlog_u, hx_eq]; ring
    rw [hrew]
    have hlog_err := abs_log_one_add_sub_le hx_half
    have hx_sq : x ^ 2 ≤ ((|bconst s| + D) / Real.log T) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have htri : |-(Real.log (1 + x) - x) - eu| ≤ |Real.log (1 + x) - x| + |eu| := by
      have h := abs_add_le (-(Real.log (1 + x) - x)) (-eu)
      rw [abs_neg, abs_neg] at h
      simpa [sub_eq_add_neg] using h
    calc |-(Real.log (1 + x) - x) - eu|
        ≤ 2 * ((|bconst s| + D) / Real.log T) ^ 2 + D / (Real.log T) ^ 2 := by
          linarith only [htri, hlog_err, hx_sq, hu_bd]
      _ = D3 / (Real.log T) ^ 2 := by dsimp only [D3]; ring
  -- Step 2: Reciprocal and first log-log comparisons `eq:allocation-log-comparisons`
  have hlogT_sub_logK : |Real.log T - Real.log (K : ℝ)| ≤
      (1 + M_log) * Real.log (Real.log (K : ℝ)) := by
    have hrew : Real.log T - Real.log (K : ℝ) =
        (Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))) +
          Real.log (Real.log (K : ℝ)) := by ring
    rw [hrew]
    calc |(Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))) +
            Real.log (Real.log (K : ℝ))|
        ≤ |Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))| +
            |Real.log (Real.log (K : ℝ))| := abs_add_le _ _
      _ ≤ M_log + Real.log (Real.log (K : ℝ)) := by
          rw [abs_of_pos hllK_pos]; linarith only [hlogT_diff]
      _ ≤ (1 + M_log) * Real.log (Real.log (K : ℝ)) := by
          nlinarith only [hM_log_nn, hllK_ge1]
  have hrecip_diff : |1 / Real.log T - 1 / Real.log (K : ℝ)| ≤
      D4 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by
    have hrew : 1 / Real.log T - 1 / Real.log (K : ℝ) =
        -(Real.log T - Real.log (K : ℝ)) / (Real.log T * Real.log (K : ℝ)) := by
      field_simp [hlogT_pos.ne', hlogK_pos.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hlogT_pos hlogK_pos)]
    calc |Real.log T - Real.log (K : ℝ)| / (Real.log T * Real.log (K : ℝ))
        ≤ ((1 + M_log) * Real.log (Real.log (K : ℝ))) /
            ((1 / 2) * Real.log (K : ℝ) * Real.log (K : ℝ)) :=
          div_le_div₀ (by positivity) hlogT_sub_logK (by positivity)
            (mul_le_mul_of_nonneg_right hlogT_lo hlogK_pos.le)
      _ = D4 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by
          dsimp only [D4]; ring
  set y1 : ℝ := (Real.log T - Real.log (K : ℝ)) / Real.log (K : ℝ)
  have hy1_abs : |y1| ≤ (1 + M_log) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
    dsimp only [y1]
    rw [abs_div, abs_of_pos hlogK_pos]
    exact div_le_div_of_nonneg_right hlogT_sub_logK hlogK_pos.le
  have hy1_half : |y1| ≤ 1 / 2 := by
    have hcoeff : 1 + M_log ≤ 1 + M_log + |Real.log (Iconst s)| + D6 := by
      linarith only [abs_nonneg (Real.log (Iconst s)), hD6_nn]
    have hle : (1 + M_log) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) ≤
        (1 + M_log + |Real.log (Iconst s)| + D6) *
          Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hllK_pos.le) hlogK_pos.le
    exact hy1_abs.trans (hle.trans hll_small.le)
  have hy1_ge_neg_half : -(1 / 2 : ℝ) ≤ y1 := by linarith only [(abs_le.mp hy1_half).1]
  have hll_first : |Real.log (Real.log T) - Real.log (Real.log (K : ℝ))| ≤
      D5 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
    have h1y1 : 1 + y1 = Real.log T / Real.log (K : ℝ) := by
      dsimp only [y1]; field_simp [hlogK_pos.ne']; ring
    have hlog_eq : Real.log (Real.log T) - Real.log (Real.log (K : ℝ)) = Real.log (1 + y1) := by
      rw [h1y1, Real.log_div hlogT_pos.ne' hlogK_pos.ne']
    rw [hlog_eq]
    have h1 := abs_log_one_add_sub_le hy1_ge_neg_half
    have h2 : |Real.log (1 + y1)| ≤ |y1| + 2 * y1 ^ 2 := by
      have h := abs_add_le (Real.log (1 + y1) - y1) y1
      rw [sub_add_cancel] at h; linarith only [h, h1]
    have h3 : 2 * y1 ^ 2 ≤ |y1| := by
      rw [← sq_abs]; nlinarith only [hy1_half, abs_nonneg y1]
    calc |Real.log (1 + y1)| ≤ 2 * |y1| := by linarith only [h2, h3]
      _ ≤ 2 * ((1 + M_log) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) := by
          linarith only [hy1_abs]
      _ = D5 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by dsimp only [D5]; ring
  -- Step 3: First refinement of log T `eq:allocation-logT-first-refinement`
  have hinv_logT_le : 1 / Real.log T ≤ 2 / Real.log (K : ℝ) :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hlogT_lo).trans_eq (by ring)
  have hinv_logT_sq_le : 1 / (Real.log T) ^ 2 ≤ 4 / (Real.log (K : ℝ)) ^ 2 := by
    calc 1 / (Real.log T) ^ 2 = (1 / Real.log T) ^ 2 := by ring
      _ ≤ (2 / Real.log (K : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_logT_le 2
      _ = 4 / (Real.log (K : ℝ)) ^ 2 := by ring
  have hlogT_first : |Real.log T -
      (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst s))| ≤
      D6 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
    have hrew : Real.log T -
        (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) =
        (Real.log T - (Real.log (K : ℝ) - Real.log (Iconst s) + Real.log (Real.log T) -
          bconst s / Real.log T)) +
          (Real.log (Real.log T) - Real.log (Real.log (K : ℝ))) - bconst s / Real.log T := by ring
    rw [hrew]
    set A1 := Real.log T - (Real.log (K : ℝ) - Real.log (Iconst s) + Real.log (Real.log T) -
      bconst s / Real.log T)
    set A2 := Real.log (Real.log T) - Real.log (Real.log (K : ℝ))
    have htri : |A1 + A2 - bconst s / Real.log T| ≤
        |A1| + |A2| + |bconst s| / Real.log T := by
      have h1 := abs_add_le (A1 + A2) (-(bconst s / Real.log T))
      have h2 := abs_add_le A1 A2
      rw [abs_neg, abs_div, abs_of_pos hlogT_pos] at h1
      simpa [sub_eq_add_neg] using h1.trans (by linarith only [h2])
    have hA1_le : |A1| ≤ (4 * D3) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
      have h1 : D3 / (Real.log T) ^ 2 ≤ 4 * D3 / (Real.log (K : ℝ)) ^ 2 := by
        calc D3 / (Real.log T) ^ 2 = D3 * (1 / (Real.log T) ^ 2) := by ring
          _ ≤ D3 * (4 / (Real.log (K : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hinv_logT_sq_le hD3_nn
          _ = 4 * D3 / (Real.log (K : ℝ)) ^ 2 := by ring
      have h2 : 4 * D3 / (Real.log (K : ℝ)) ^ 2 ≤
          (4 * D3) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
        have hden : Real.log (K : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith only [hlogK_ge1]
        have hstep1 : 4 * D3 / (Real.log (K : ℝ)) ^ 2 ≤ 4 * D3 / Real.log (K : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogK_pos hden
        have hstep2 : 4 * D3 / Real.log (K : ℝ) ≤
            (4 * D3) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hllK_ge1) hlogK_pos.le
        exact hstep1.trans hstep2
      exact hsaddle_eq.trans (h1.trans h2)
    have hb_le : |bconst s| / Real.log T ≤
        (2 * |bconst s|) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
      have h1 : |bconst s| / Real.log T ≤ 2 * |bconst s| / Real.log (K : ℝ) := by
        calc |bconst s| / Real.log T = |bconst s| * (1 / Real.log T) := by ring
          _ ≤ |bconst s| * (2 / Real.log (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_logT_le (abs_nonneg _)
          _ = 2 * |bconst s| / Real.log (K : ℝ) := by ring
      have h2 : 2 * |bconst s| / Real.log (K : ℝ) ≤
          (2 * |bconst s|) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hllK_ge1) hlogK_pos.le
      exact h1.trans h2
    calc |A1 + A2 - bconst s / Real.log T|
        ≤ (4 * D3) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) +
            D5 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) +
            (2 * |bconst s|) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
          linarith only [htri, hA1_le, hll_first, hb_le]
      _ = D6 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by dsimp only [D6]; ring
  -- Step 4: Second refinement of log log T `eq:allocation-loglogT-refinement`
  set r2 : ℝ :=
    (Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst s))) /
      Real.log (K : ℝ)
  have hr2_abs : |r2| ≤ D6 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by
    dsimp only [r2]
    rw [abs_div, abs_of_pos hlogK_pos]
    calc |Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst s))| /
            Real.log (K : ℝ)
        ≤ (D6 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) / Real.log (K : ℝ) :=
          div_le_div_of_nonneg_right hlogT_first hlogK_pos.le
      _ = D6 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by ring
  have hy1_decomp : y1 = (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ) +
      r2 := by
    dsimp only [y1, r2]; ring
  have hy1_abs2 : |y1| ≤ D7 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
    rw [hy1_decomp]
    have htri := abs_add_le
      ((Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ)) r2
    have h1 : |(Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ)| ≤
        (1 + |Real.log (Iconst s)|) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by
      rw [abs_div, abs_of_pos hlogK_pos]
      refine div_le_div_of_nonneg_right ?_ hlogK_pos.le
      have h := abs_sub (Real.log (Real.log (K : ℝ))) (Real.log (Iconst s))
      rw [abs_of_pos hllK_pos] at h
      nlinarith only [h, hllK_ge1, abs_nonneg (Real.log (Iconst s))]
    have h2 : |r2| ≤ D6 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) :=
      hr2_abs.trans (div_le_div_of_nonneg_left (by positivity) hlogK_pos
        (by nlinarith only [hlogK_ge1]))
    calc |((Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ)) + r2|
        ≤ (1 + |Real.log (Iconst s)|) * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) +
            D6 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by linarith only [htri, h1, h2]
      _ = D7 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) := by dsimp only [D7]; ring
  have hll_second : |Real.log (Real.log T) -
      (Real.log (Real.log (K : ℝ)) +
        (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ))| ≤
      (2 * D7 ^ 2 + D6) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
    have h1y1 : 1 + y1 = Real.log T / Real.log (K : ℝ) := by
      dsimp only [y1]; field_simp [hlogK_pos.ne']; ring
    have hlog_eq : Real.log (Real.log T) - Real.log (Real.log (K : ℝ)) = Real.log (1 + y1) := by
      rw [h1y1, Real.log_div hlogT_pos.ne' hlogK_pos.ne']
    have hrew : Real.log (Real.log T) -
        (Real.log (Real.log (K : ℝ)) +
          (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ)) =
        (Real.log (1 + y1) - y1) + r2 := by
      linarith only [hlog_eq, hy1_decomp]
    rw [hrew]
    have hlog_err := abs_log_one_add_sub_le hy1_ge_neg_half
    have hy1_sq : y1 ^ 2 ≤ (D7 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y1) hy1_abs2 2
    have hr2_le : |r2| ≤ D6 * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 :=
      hr2_abs.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith only [hllK_ge1]) hD6_nn) (sq_nonneg _))
    calc |(Real.log (1 + y1) - y1) + r2|
        ≤ |Real.log (1 + y1) - y1| + |r2| := abs_add_le _ _
      _ ≤ 2 * (D7 * Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ)) ^ 2 +
            D6 * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
          linarith only [hlog_err, hy1_sq, hr2_le]
      _ = (2 * D7 ^ 2 + D6) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
          ring
  -- Step 5: Assemble `eq:allocation-sharp-saddle`
  have hrew_final : Real.log T -
      (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst s) +
        (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s) - bconst s) / Real.log (K : ℝ)) =
      (Real.log T - (Real.log (K : ℝ) - Real.log (Iconst s) + Real.log (Real.log T) -
        bconst s / Real.log T)) +
      (Real.log (Real.log T) -
        (Real.log (Real.log (K : ℝ)) +
          (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ))) -
      bconst s * (1 / Real.log T - 1 / Real.log (K : ℝ)) := by ring
  rw [hrew_final]
  set E1 := Real.log T - (Real.log (K : ℝ) - Real.log (Iconst s) + Real.log (Real.log T) -
    bconst s / Real.log T)
  set E2 := Real.log (Real.log T) -
    (Real.log (Real.log (K : ℝ)) +
      (Real.log (Real.log (K : ℝ)) - Real.log (Iconst s)) / Real.log (K : ℝ))
  set E3 := bconst s * (1 / Real.log T - 1 / Real.log (K : ℝ))
  have htri : |E1 + E2 - E3| ≤ |E1| + |E2| + |E3| := by
    have h1 := abs_add_le (E1 + E2) (-E3)
    have h2 := abs_add_le E1 E2
    rw [abs_neg] at h1
    simpa [sub_eq_add_neg] using h1.trans (by linarith only [h2])
  have hE1 : |E1| ≤ (4 * D3) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
    have h1 : D3 / (Real.log T) ^ 2 ≤ 4 * D3 / (Real.log (K : ℝ)) ^ 2 := by
      calc D3 / (Real.log T) ^ 2 = D3 * (1 / (Real.log T) ^ 2) := by ring
        _ ≤ D3 * (4 / (Real.log (K : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hinv_logT_sq_le hD3_nn
        _ = 4 * D3 / (Real.log (K : ℝ)) ^ 2 := by ring
    have hsq : (1 : ℝ) ≤ (Real.log (Real.log (K : ℝ))) ^ 2 := by nlinarith only [hllK_ge1]
    have h2 : 4 * D3 / (Real.log (K : ℝ)) ^ 2 ≤
        (4 * D3) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hsq) (sq_nonneg _)
    exact hsaddle_eq.trans (h1.trans h2)
  have hE3 : |E3| ≤ (|bconst s| * D4) *
      (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
    dsimp only [E3]
    rw [abs_mul]
    have h1 : |bconst s| * |1 / Real.log T - 1 / Real.log (K : ℝ)| ≤
        (|bconst s| * D4) * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by
      calc |bconst s| * |1 / Real.log T - 1 / Real.log (K : ℝ)|
          ≤ |bconst s| * (D4 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hrecip_diff (abs_nonneg _)
        _ = (|bconst s| * D4) * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by ring
    refine h1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hbD4 : 0 ≤ |bconst s| * D4 := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hllK_ge1]) hbD4
  calc |E1 + E2 - E3|
      ≤ (4 * D3) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 +
          (2 * D7 ^ 2 + D6) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 +
          (|bconst s| * D4) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
        linarith only [htri, hE1, hll_second, hE3]
    _ = (2 * D7 ^ 2 + D6 + |bconst s| * D4 + 4 * D3) *
          (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by ring
    _ ≤ M * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
        dsimp only [M]; linarith only []

end SaddleAsymptotics

/-! ### Proposition `prop:allocation-sharp`: Sharp expansion of $-\log Z_{s,K}(L)$ -/

section MainExpansion

/-- Sharp fixed-dimension allocation expansion (`prop:allocation-sharp`,
`eq:allocation-sharp-expansion`): for a fixed integer $s \ge 2$ and real $C > 0$, uniformly for
$2 \le L \le C K^{1/s}$ as $K \to \infty$,
$$-\log Z_{s,K}(L) = \Phi_s(K) - \beta_s K + \frac{s K}{\log K}
  (\log\log K - \log I_s - 1 - b_s) + O_{s,C}\!\left(\frac{K(\log\log K)^2}{(\log K)^2}\right).$$
-/
theorem exists_neg_log_totalAllocWeight_sharp_expansion {s : ℕ} (hs : 2 ≤ s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ M > 0, ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L →
      L ≤ C * (K : ℝ) ^ (1 / (s : ℝ)) →
      |-Real.log (totalAllocWeight (s : ℝ) K L) -
          (Phi (s : ℝ) (K : ℝ) - betaconst (s : ℝ) * (K : ℝ) +
            ((s : ℝ) * (K : ℝ) / Real.log (K : ℝ)) *
              (Real.log (Real.log (K : ℝ)) - Real.log (Iconst (s : ℝ)) - 1 - bconst (s : ℝ)))| ≤
        M * ((K : ℝ) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2) := by
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := zero_lt_one.trans hs_gt1
  obtain ⟨K₁, hK₁, _, _, hcut⟩ := exists_saddle_cutoff_equations hs_gt1 hC
  obtain ⟨K₂, hK₂, M_F, hMF_pos, hF⟩ := exists_allocLogPartition_at_saddle_asymp hs_gt1 hC
  obtain ⟨K₃, hK₃, M_T, hMT_pos, hT_exp⟩ := exists_log_allocSaddle_sharp_expansion hs_gt1 hC
  let M_log : ℝ := Real.log 2 + |Real.log (Iconst (s : ℝ))|
  have hM_log_nn : 0 ≤ M_log := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  let D4 : ℝ := 2 * (1 + M_log)
  have hD4_nn : 0 ≤ D4 := by positivity
  let K_e : ℕ := Nat.ceil (Real.exp (Real.exp 1)) + 1
  let K₀ : ℕ := max (max K₁ K₂) (max K₃ K_e)
  let M : ℝ := (s : ℝ) * M_T + (s : ℝ) * D4 + 4 * M_F + 6 * (1 + Real.log (20 / 3) + 2) + 1
  have hlog203_nn : 0 ≤ Real.log (20 / 3) := Real.log_nonneg (by norm_num)
  refine ⟨K₀, (hK₁.trans (le_max_left _ _)).trans (le_max_left _ _), M, by positivity,
    fun K hK L hL2 hLC ↦ ?_⟩
  have hK_ge1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_ge2 : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_ge3 : K₃ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_ge_e : K_e ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK3 : 3 ≤ K := hK₁.trans hK_ge1
  have hK2 : 2 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge_exp : Real.exp (Real.exp 1) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hK_ge_e)
  have hlogK_ge_e : Real.exp 1 ≤ Real.log (K : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hK_ge_exp
  have hlogK_ge1 : 1 ≤ Real.log (K : ℝ) :=
    (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hlogK_ge_e
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith only [hlogK_ge1]
  have hllK_ge1 : 1 ≤ Real.log (Real.log (K : ℝ)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogK_ge_e
  have hllK_pos : 0 < Real.log (Real.log (K : ℝ)) := by linarith only [hllK_ge1]
  have hllK_sq_ge1 : (1 : ℝ) ≤ (Real.log (Real.log (K : ℝ))) ^ 2 := by nlinarith only [hllK_ge1]
  set T := allocSaddle (s : ℝ) L K
  obtain ⟨hT_ge2, hlogT_lo, _, hlogT_diff, _, _⟩ := hcut K hK_ge1 L hL2 hLC
  have hT_pos : 0 < T := by linarith only [hT_ge2]
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_lo, hlogK_pos]
  have hprob := neg_log_totalAllocWeight_saddle_bounds hs_gt1 L hK1 hT_pos
    (allocMean_allocSaddle hs_gt1 L hK1)
  have hF_bd := hF K hK_ge2 L hL2 hLC
  have hT_bd := hT_exp K hK_ge3 L hL2 hLC
  have hstirl := abs_log_factorial_sub_le hK2
  -- Reciprocal comparison 1 / log T - 1 / log K
  have hlogT_sub_logK : |Real.log T - Real.log (K : ℝ)| ≤
      (1 + M_log) * Real.log (Real.log (K : ℝ)) := by
    have hrew : Real.log T - Real.log (K : ℝ) =
        (Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))) +
          Real.log (Real.log (K : ℝ)) := by ring
    rw [hrew]
    calc |(Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))) +
            Real.log (Real.log (K : ℝ))|
        ≤ |Real.log T - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)))| +
            |Real.log (Real.log (K : ℝ))| := abs_add_le _ _
      _ ≤ M_log + Real.log (Real.log (K : ℝ)) := by
          rw [abs_of_pos hllK_pos]; linarith only [hlogT_diff]
      _ ≤ (1 + M_log) * Real.log (Real.log (K : ℝ)) := by
          nlinarith only [hM_log_nn, hllK_ge1]
  have hrecip_diff : |1 / Real.log T - 1 / Real.log (K : ℝ)| ≤
      D4 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by
    have hrew : 1 / Real.log T - 1 / Real.log (K : ℝ) =
        -(Real.log T - Real.log (K : ℝ)) / (Real.log T * Real.log (K : ℝ)) := by
      field_simp [hlogT_pos.ne', hlogK_pos.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hlogT_pos hlogK_pos)]
    calc |Real.log T - Real.log (K : ℝ)| / (Real.log T * Real.log (K : ℝ))
        ≤ ((1 + M_log) * Real.log (Real.log (K : ℝ))) /
            ((1 / 2) * Real.log (K : ℝ) * Real.log (K : ℝ)) :=
          div_le_div₀ (by positivity) hlogT_sub_logK (by positivity)
            (mul_le_mul_of_nonneg_right hlogT_lo hlogK_pos.le)
      _ = D4 * Real.log (Real.log (K : ℝ)) / (Real.log (K : ℝ)) ^ 2 := by
          dsimp only [D4]; ring
  -- Name the five error components
  set eP : ℝ := -Real.log (totalAllocWeight (s : ℝ) K L) -
    ((s : ℝ) * (K : ℝ) * Real.log T - allocLogPartition (s : ℝ) L T -
      Real.log (Nat.factorial K : ℝ))
  set eF : ℝ := allocLogPartition (s : ℝ) L T - (s : ℝ) * (K : ℝ) * (1 + 1 / Real.log T)
  set eS : ℝ := Real.log (Nat.factorial K : ℝ) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ))
  set eT : ℝ := Real.log T -
    (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) - Real.log (Iconst (s : ℝ)) +
      (Real.log (Real.log (K : ℝ)) - Real.log (Iconst (s : ℝ)) - bconst (s : ℝ)) /
        Real.log (K : ℝ))
  set eR : ℝ := 1 / Real.log T - 1 / Real.log (K : ℝ)
  have hdecomp : -Real.log (totalAllocWeight (s : ℝ) K L) -
      (Phi (s : ℝ) (K : ℝ) - betaconst (s : ℝ) * (K : ℝ) +
        ((s : ℝ) * (K : ℝ) / Real.log (K : ℝ)) *
          (Real.log (Real.log (K : ℝ)) - Real.log (Iconst (s : ℝ)) - 1 - bconst (s : ℝ))) =
      (s : ℝ) * (K : ℝ) * eT - (s : ℝ) * (K : ℝ) * eR - eF + (eP - eS) := by
    rw [Phi_def, betaconst_def]
    dsimp only [eP, eF, eS, eT, eR]
    field_simp [hlogK_pos.ne']; ring
  set err : ℝ := (K : ℝ) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2
  have herr_nn : 0 ≤ err := by positivity
  have hbound_eT : |(s : ℝ) * (K : ℝ) * eT| ≤ ((s : ℝ) * M_T) * err := by
    rw [abs_mul, abs_of_pos (mul_pos hs_pos hK_pos)]
    calc (s : ℝ) * (K : ℝ) * |eT|
        ≤ (s : ℝ) * (K : ℝ) *
            (M_T * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hT_bd (by positivity)
      _ = ((s : ℝ) * M_T) * err := by dsimp only [err]; ring
  have hbound_eR : |(s : ℝ) * (K : ℝ) * eR| ≤ ((s : ℝ) * D4) * err := by
    rw [abs_mul, abs_of_pos (mul_pos hs_pos hK_pos)]
    have heR_sq : |eR| ≤ D4 * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 :=
      hrecip_diff.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith only [hllK_ge1]) hD4_nn) (sq_nonneg _))
    calc (s : ℝ) * (K : ℝ) * |eR|
        ≤ (s : ℝ) * (K : ℝ) *
            (D4 * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left heR_sq (by positivity)
      _ = ((s : ℝ) * D4) * err := by dsimp only [err]; ring
  have hbound_eF : |eF| ≤ (4 * M_F) * err := by
    have hlogT_sq : (1 / 4) * (Real.log (K : ℝ)) ^ 2 ≤ (Real.log T) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlogT_lo 2
      have halg : ((1 / 2) * Real.log (K : ℝ)) ^ 2 = (1 / 4) * (Real.log (K : ℝ)) ^ 2 := by ring
      linarith only [hsq, halg]
    calc |eF| ≤ M_F * (K : ℝ) / (Real.log T) ^ 2 := hF_bd
      _ ≤ M_F * (K : ℝ) / ((1 / 4) * (Real.log (K : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogT_sq
      _ = (4 * M_F) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) := by ring
      _ ≤ (4 * M_F) * err := by
          dsimp only [err]
          have h1 : (K : ℝ) / (Real.log (K : ℝ)) ^ 2 ≤
              (K : ℝ) * (Real.log (Real.log (K : ℝ))) ^ 2 / (Real.log (K : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_right hK_pos.le hllK_sq_ge1) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbound_logK : |eP - eS| ≤ 6 * (1 + Real.log (20 / 3) + 2) * err := by
    have heP_abs : |eP| ≤ (1 / 2) * Real.log (K : ℝ) + Real.log (20 / 3) := by
      rw [abs_of_nonneg hprob.1]; exact hprob.2
    have hsum_abs : |eP - eS| ≤ (1 + Real.log (20 / 3) + 2) * Real.log (K : ℝ) := by
      have htri : |eP - eS| ≤ |eP| + |eS| := abs_sub eP eS
      nlinarith only [htri, heP_abs, hstirl, hlogK_ge1, hlog203_nn]
    have hcube : Real.log (K : ℝ) ≤ 6 * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) := by
      have h := log_cube_le_six_mul (by exact_mod_cast hK1 : (1 : ℝ) ≤ (K : ℝ))
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlogK_pos)]
      have h3 : Real.log (K : ℝ) * (Real.log (K : ℝ)) ^ 2 = (Real.log (K : ℝ)) ^ 3 := by ring
      linarith only [h, h3]
    have h1 : (K : ℝ) / (Real.log (K : ℝ)) ^ 2 ≤ err := by
      dsimp only [err]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hK_pos.le hllK_sq_ge1) (sq_nonneg _)
    calc |eP - eS|
        ≤ (1 + Real.log (20 / 3) + 2) * Real.log (K : ℝ) := hsum_abs
      _ ≤ (1 + Real.log (20 / 3) + 2) * (6 * err) :=
          mul_le_mul_of_nonneg_left (hcube.trans (by linarith only [h1])) (by positivity)
      _ = 6 * (1 + Real.log (20 / 3) + 2) * err := by ring
  rw [hdecomp]
  have htri1 := abs_add_le ((s : ℝ) * (K : ℝ) * eT - (s : ℝ) * (K : ℝ) * eR - eF) (eP - eS)
  have htri2 := abs_sub ((s : ℝ) * (K : ℝ) * eT - (s : ℝ) * (K : ℝ) * eR) eF
  have htri3 := abs_sub ((s : ℝ) * (K : ℝ) * eT) ((s : ℝ) * (K : ℝ) * eR)
  have htot : |(s : ℝ) * (K : ℝ) * eT - (s : ℝ) * (K : ℝ) * eR - eF + (eP - eS)| ≤
      ((s : ℝ) * M_T + (s : ℝ) * D4 + 4 * M_F + 6 * (1 + Real.log (20 / 3) + 2)) * err := by
    linarith only [htri1, htri2, htri3, hbound_eT, hbound_eR, hbound_eF, hbound_logK]
  exact htot.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith only []) herr_nn)

/-- Compact form of Proposition `prop:allocation-sharp` in terms of `Psi` and `errScale`: for a
fixed integer $s \ge 2$ and real $C > 0$, uniformly for $2 \le L \le C K^{1/s}$ as $K \to \infty$,
$|-\log Z_{s,K}(L) - \Psi_s(K)| \le M \cdot \mathcal{R}(K)$. -/
theorem exists_neg_log_totalAllocWeight_psi {s : ℕ} (hs : 2 ≤ s) {C : ℝ} (hC : 0 < C) :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∃ M > 0, ∀ (K : ℕ), K₀ ≤ K → ∀ (L : ℝ), 2 ≤ L →
      L ≤ C * (K : ℝ) ^ (1 / (s : ℝ)) →
      |-Real.log (totalAllocWeight (s : ℝ) K L) - Psi (s : ℝ) (K : ℝ)| ≤
        M * errScale (K : ℝ) := by
  simpa [Psi_def, errScale_def] using exists_neg_log_totalAllocWeight_sharp_expansion hs hC

end MainExpansion

end Papers.arxiv_2609_25457
