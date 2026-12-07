module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Yamagami, Mikio Hasegawa, Takatomo
   Mihana, Ryoichi Horisaki, Atsushi Uchida, "Autocorrelation effects in a stochastic-process
   model for solving two-armed bandit problems", arXiv:2603.05559 (v2),
   https://arxiv.org/abs/2603.05559. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05559.KroneckerStationary
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limiting Correct Decision Rate and Asymptotic Scaling

This module formalizes Section 3.2 (`\label{results:thm}`, Eqs. (8)–(11)) and the final evaluation
in Section 4.4 (`Eq. (43)`) of Yamagami et al., *Autocorrelation effects in a stochastic-process
model for solving two-armed bandit problems* (`arXiv:2603.05559v2`).

## Main declarations

- `cdrInfty`: closed-form asymptotic Correct Decision Rate $\mathrm{CDR}_\infty$ under
  $p_A + p_B = 1$.
- `sum_jointStationary_armA_eq_cdrInfty`: exact evaluation of the stationary probability mass on the
  arm-$A$ selection region.
- `tendsto_cdrSeq`: convergence $\lim_{n \to \infty} \mathrm{CDR}_{n+1} = \mathrm{CDR}_\infty$ for
  all $\lambda \in [-1, 1)$, proving $\lambda$-independence on the symmetric boundary
  $p_A + p_B = 1$.
- `cdrInfty_benchmark_four_half_seven_tenths`: verification that $\mathrm{CDR}_\infty \approx
  0.7855$ at $N = 4$, $x = 3.5$, $p_A = 0.7$.
- `tendsto_cdrInfty_half`, `cdrInfty_one`, `tendsto_cdrInfty_one`: boundary limits as
  $p_A \to 1/2$ and $p_A \to 1$.
- `approxCdrInfty`, `tendsto_cdrInfty_atTop`: large-threshold limit $\lim_{N \to \infty}
  \mathrm{CDR}_\infty = 1 - \frac{1}{2}\left(\frac{1 - p_A}{p_A}\right)^m$ with
  $m = N - \lfloor x \rfloor$.
- `strictMonoOn_approxCdrInfty`, `strictMonoOn_cdrInfty`: strict monotonicity in $p_A \in (1/2, 1)$.

## Source correspondence

- `cdrInfty`: Section 3.2, `\label{results:eq:CDRinfty}`.
- `sum_jointStationary_armA_eq_cdrInfty`: Section 4.4, `Eq. (43)`.
- `tendsto_cdrSeq`: Section 3.2, `\label{results:thm}`.
- `tendsto_cdrInfty_half`, `tendsto_cdrInfty_one`, `tendsto_cdrInfty_atTop`, `approxCdrInfty`,
  `strictMonoOn_approxCdrInfty`, `strictMonoOn_cdrInfty`: Section 3.2, `Eqs. (9)–(11)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_05559

open Filter Topology

/-! ### 1. Limiting Correct Decision Rate `CDR_∞` (`Eq. (8)` and `Eq. (43)`) -/

/-- Limiting Correct Decision Rate $\mathrm{CDR}_\infty$ for the
symmetric environment $p_A + p_B = 1$:
$$
\mathrm{CDR}_\infty = \frac{2 p_A^{2N+1} - p_A^{N-\lfloor x\rfloor}(1-p_A)^{N+\lfloor x\rfloor+1}
  - p_A^{N+\lfloor x\rfloor+1}(1-p_A)^{N-\lfloor x\rfloor}}{2(p_A^{2N+1} - (1-p_A)^{2N+1})}.
$$ -/
noncomputable def cdrInfty (N : ℕ) (x pA : ℝ) : ℝ :=
  (2 * pA ^ (2 * N + 1) -
      pA ^ (N - ⌊x⌋.toNat) * (1 - pA) ^ (N + ⌊x⌋.toNat + 1) -
      pA ^ (N + ⌊x⌋.toNat + 1) * (1 - pA) ^ (N - ⌊x⌋.toNat)) /
    (2 * (pA ^ (2 * N + 1) - (1 - pA) ^ (2 * N + 1)))

/-- Definitional equality for `cdrInfty`. -/
theorem cdrInfty_def (N : ℕ) (x pA : ℝ) :
    cdrInfty N x pA =
      (2 * pA ^ (2 * N + 1) -
          pA ^ (N - ⌊x⌋.toNat) * (1 - pA) ^ (N + ⌊x⌋.toNat + 1) -
          pA ^ (N + ⌊x⌋.toNat + 1) * (1 - pA) ^ (N - ⌊x⌋.toNat)) /
        (2 * (pA ^ (2 * N + 1) - (1 - pA) ^ (2 * N + 1))) :=
  rfl

private lemma partial_geom_sum_pair (N K : ℕ) (hK : K ≤ 2 * N + 1) (p q : ℝ) :
    (p - q) * ∑ k ∈ Finset.range K, p ^ (2 * N - k) * q ^ k =
      p ^ (2 * N + 1) - p ^ (2 * N + 1 - K) * q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have hidx : 2 * N + 1 - K = (2 * N - K) + 1 := by omega
    have hidx' : 2 * N + 1 - (K + 1) = 2 * N - K := by omega
    rw [hidx, hidx', pow_succ p (2 * N - K), pow_succ q K]
    ring

private lemma partial_geom_sum_ratio (N K : ℕ) (hK : K ≤ 2 * N + 1) (p : ℝ) :
    (∑ k ∈ Finset.range K, p ^ (2 * N - k) * (1 - p) ^ k) =
      p ^ (2 * N + 1 - K) * ∑ k ∈ Finset.range K, p ^ (K - 1 - k) * (1 - p) ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkK : k < K := Finset.mem_range.mp hk
  have hexp : 2 * N - k = (2 * N + 1 - K) + (K - 1 - k) := by omega
  rw [hexp, pow_add]
  ring

private lemma geom_ratio_sum_eq (K : ℕ) {p : ℝ} (hp : p ≠ 0) :
    (∑ k ∈ Finset.range K, p ^ (K - 1 - k) * (1 - p) ^ k) =
      p ^ (K - 1) * ∑ k ∈ Finset.range K, ((1 - p) / p) ^ k := by
  cases K with
  | zero => simp
  | succ K =>
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel]
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero k hp), mul_right_comm, ← pow_add,
      Nat.sub_add_cancel hkK]

private lemma cdrInfty_eq_ratio_sum {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N)
    {p : ℝ} (hp0 : p ≠ 0) (hp12 : p ≠ 1 / 2) :
    cdrInfty N x p =
      ((∑ k ∈ Finset.range (N + ⌊x⌋.toNat + 1), ((1 - p) / p) ^ k) +
          ∑ k ∈ Finset.range (N - ⌊x⌋.toNat), ((1 - p) / p) ^ k) /
        (2 * ∑ k ∈ Finset.range (2 * N + 1), ((1 - p) / p) ^ k) := by
  set m := ⌊x⌋.toNat
  have hm_cast : (m : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1.le)
  have hm_lt : m < N := by
    have hlt : ⌊x⌋ < (N : ℤ) := Int.floor_lt.mpr hx.2
    omega
  have hpq : p - (1 - p) = 2 * p - 1 := by ring
  have hpq_ne : 2 * p - 1 ≠ 0 := by intro h; apply hp12; linarith
  have h1 := partial_geom_sum_pair N (N + m + 1) (by omega) p (1 - p)
  have h2 := partial_geom_sum_pair N (N - m) (by omega) p (1 - p)
  have htot := partial_geom_sum_pair N (2 * N + 1) le_rfl p (1 - p)
  have hsub1 : 2 * N + 1 - (N + m + 1) = N - m := by omega
  have hsub2 : 2 * N + 1 - (N - m) = N + m + 1 := by omega
  have hsubt : 2 * N + 1 - (2 * N + 1) = 0 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  rw [hsubt, pow_zero, one_mul] at htot
  rw [hpq] at h1 h2 htot
  have hnum_factor :
      2 * p ^ (2 * N + 1) - p ^ (N - m) * (1 - p) ^ (N + m + 1) -
          p ^ (N + m + 1) * (1 - p) ^ (N - m) =
        (2 * p - 1) * p ^ (2 * N) *
          ((∑ k ∈ Finset.range (N + m + 1), ((1 - p) / p) ^ k) +
            ∑ k ∈ Finset.range (N - m), ((1 - p) / p) ^ k) := by
    have hs1 := partial_geom_sum_ratio N (N + m + 1) (by omega) p
    have hs2 := partial_geom_sum_ratio N (N - m) (by omega) p
    rw [hsub1, geom_ratio_sum_eq (N + m + 1) hp0] at hs1
    rw [hsub2, geom_ratio_sum_eq (N - m) hp0] at hs2
    have he1 : (N - m) + (N + m + 1 - 1) = 2 * N := by omega
    have he2 : (N + m + 1) + (N - m - 1) = 2 * N := by omega
    rw [← mul_assoc, ← pow_add, he1] at hs1
    rw [← mul_assoc, ← pow_add, he2] at hs2
    calc
      2 * p ^ (2 * N + 1) - p ^ (N - m) * (1 - p) ^ (N + m + 1) -
          p ^ (N + m + 1) * (1 - p) ^ (N - m)
        = (p ^ (2 * N + 1) - p ^ (N - m) * (1 - p) ^ (N + m + 1)) +
            (p ^ (2 * N + 1) - p ^ (N + m + 1) * (1 - p) ^ (N - m)) := by ring
      _ = (2 * p - 1) *
            ((∑ k ∈ Finset.range (N + m + 1), p ^ (2 * N - k) * (1 - p) ^ k) +
              ∑ k ∈ Finset.range (N - m), p ^ (2 * N - k) * (1 - p) ^ k) := by
          rw [← h1, ← h2]; ring
      _ = (2 * p - 1) * p ^ (2 * N) *
            ((∑ k ∈ Finset.range (N + m + 1), ((1 - p) / p) ^ k) +
              ∑ k ∈ Finset.range (N - m), ((1 - p) / p) ^ k) := by
          rw [hs1, hs2]; ring
  have hden_factor :
      2 * (p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1)) =
        (2 * p - 1) * p ^ (2 * N) *
          (2 * ∑ k ∈ Finset.range (2 * N + 1), ((1 - p) / p) ^ k) := by
    have hst := partial_geom_sum_ratio N (2 * N + 1) le_rfl p
    rw [hsubt, pow_zero, one_mul, geom_ratio_sum_eq (2 * N + 1) hp0] at hst
    simp only [Nat.add_sub_cancel] at hst
    calc
      2 * (p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1))
        = 2 * ((2 * p - 1) * ∑ k ∈ Finset.range (2 * N + 1), p ^ (2 * N - k) * (1 - p) ^ k) := by
          rw [← htot]
      _ = (2 * p - 1) * p ^ (2 * N) *
            (2 * ∑ k ∈ Finset.range (2 * N + 1), ((1 - p) / p) ^ k) := by
          rw [hst]; ring
  have hfac_ne : (2 * p - 1) * p ^ (2 * N) ≠ 0 := mul_ne_zero hpq_ne (pow_ne_zero _ hp0)
  rw [cdrInfty_def, hnum_factor, hden_factor, mul_div_mul_left _ _ hfac_ne]

/-- Exact evaluation of the stationary arm-$A$ probability (`Eq. (43)`): for $x \in (0, N)$ and
$1/2 < p_A \le 1$, summing `jointStationary N pA` over the arm-$A$ selection region yields
`cdrInfty N x pA`. -/
theorem sum_jointStationary_armA_eq_cdrInfty {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N)
    {pA : ℝ} (hpA : 1 / 2 < pA) (hpA1 : pA ≤ 1) :
    (∑ i : ThresholdState N with thresholdVal N i ≤ ⌊x⌋, jointStationary N pA (i, true)) +
      (∑ i : ThresholdState N with thresholdVal N i ≤ -⌊x⌋ - 1,
        jointStationary N pA (i, false)) =
      cdrInfty N x pA := by
  have hpA0 : 0 < pA := by linarith
  have hq0 : 0 ≤ 1 - pA := by linarith
  have hlt : 1 - pA < pA := by linarith
  have hden : 0 < pA ^ (2 * N + 1) - (1 - pA) ^ (2 * N + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt hq0 (by omega))
  set m := ⌊x⌋.toNat
  have hm_cast : (m : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1.le)
  have hm_lt : m < N := by
    have hlt' : ⌊x⌋ < (N : ℤ) := Int.floor_lt.mpr hx.2
    omega
  have hfilt1 :
      (Finset.univ.filter fun i : ThresholdState N ↦ thresholdVal N i ≤ ⌊x⌋) =
        Finset.univ.filter fun i : ThresholdState N ↦ (i : ℕ) < N + m + 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, thresholdVal_def, ← hm_cast]
    omega
  have hfilt2 :
      (Finset.univ.filter fun i : ThresholdState N ↦ thresholdVal N i ≤ -⌊x⌋ - 1) =
        Finset.univ.filter fun i : ThresholdState N ↦ (i : ℕ) < N - m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, thresholdVal_def, ← hm_cast]
    omega
  have hsum_range : ∀ K : ℕ, K ≤ 2 * N + 1 →
      (∑ i ∈ Finset.univ.filter (fun i : ThresholdState N ↦ (i : ℕ) < K),
        jointStationary N pA (i, true)) =
        ((2 * pA - 1) / (2 * (pA ^ (2 * N + 1) - (1 - pA) ^ (2 * N + 1)))) *
          ∑ k ∈ Finset.range K, pA ^ (2 * N - k) * (1 - pA) ^ k := by
    intro K hK
    have hsf :
        (∑ i ∈ Finset.univ.filter (fun i : ThresholdState N ↦ (i : ℕ) < K),
          jointStationary N pA (i, true)) =
          ∑ i : ThresholdState N, if (i : ℕ) < K then jointStationary N pA (i, true) else 0 :=
      Finset.sum_filter _ _
    rw [hsf]
    simp only [jointStationary_def, thresholdStationary_def]
    set C := ((2 * pA - 1) / (pA ^ (2 * N + 1) - (1 - pA) ^ (2 * N + 1))) * (1 / 2)
    have hterm : ∀ k : ℕ,
        ((2 * pA - 1) / (pA ^ (2 * N + 1) - (1 - pA) ^ (2 * N + 1))) *
            pA ^ (2 * N - k) * (1 - pA) ^ k * (1 / 2) =
          C * (pA ^ (2 * N - k) * (1 - pA) ^ k) := fun k ↦ by simp only [C]; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ if k < K then C * (pA ^ (2 * N - k) * (1 - pA) ^ k) else 0)]
    conv_lhs =>
      rw [show 2 * N + 1 = K + (2 * N + 1 - K) by omega, Finset.sum_range_add]
    have hleft :
        (∑ k ∈ Finset.range K, if k < K then C * (pA ^ (2 * N - k) * (1 - pA) ^ k) else 0) =
          C * ∑ k ∈ Finset.range K, pA ^ (2 * N - k) * (1 - pA) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Finset.mem_range.mp hk)]
    have hright :
        (∑ k ∈ Finset.range (2 * N + 1 - K),
          if K + k < K then C * (pA ^ (2 * N - (K + k)) * (1 - pA) ^ (K + k)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ (K + k < K) := by omega
      rw [ite_eq_right hnot]
    rw [hleft, hright, add_zero]
    simp only [C, div_mul_div_comm, mul_one, mul_comm _ (2 : ℝ)]
  have hfalse_eq : ∀ i : ThresholdState N,
      jointStationary N pA (i, false) = jointStationary N pA (i, true) := fun _ ↦ rfl
  simp_rw [hfalse_eq]
  rw [hfilt1, hfilt2, hsum_range (N + m + 1) (by omega), hsum_range (N - m) (by omega), ← mul_add]
  have h1 := partial_geom_sum_pair N (N + m + 1) (by omega) pA (1 - pA)
  have h2 := partial_geom_sum_pair N (N - m) (by omega) pA (1 - pA)
  have hsub1 : 2 * N + 1 - (N + m + 1) = N - m := by omega
  have hsub2 : 2 * N + 1 - (N - m) = N + m + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hpq : pA - (1 - pA) = 2 * pA - 1 := by ring
  rw [hpq] at h1 h2
  have hsum_add :
      (2 * pA - 1) *
          ((∑ k ∈ Finset.range (N + m + 1), pA ^ (2 * N - k) * (1 - pA) ^ k) +
            ∑ k ∈ Finset.range (N - m), pA ^ (2 * N - k) * (1 - pA) ^ k) =
        2 * pA ^ (2 * N + 1) - pA ^ (N - m) * (1 - pA) ^ (N + m + 1) -
          pA ^ (N + m + 1) * (1 - pA) ^ (N - m) := by
    rw [mul_add, h1, h2]
    ring
  rw [div_mul_eq_mul_div, hsum_add, cdrInfty_def]

/-! ### 2. Main convergence theorem -/

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Main convergence result: for $N \ge 1$, non-integer
$x \in (0, N) \setminus \mathbb{N}$, symmetric arm probabilities $p_A \in (1/2, 1]$ with
$p_A + p_B = 1$, and any two-valued Markov signal autocorrelation $\lambda \in [-1, 1)$, the
Correct Decision Rate $\mathrm{CDR}_{n+1}$ converges as $n \to \infty$ to $\mathrm{CDR}_\infty$,
independently of $\lambda$. -/
theorem tendsto_cdrSeq {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N)
    (hx_nat : ∀ k : ℕ, x ≠ k) {pA pB lam : ℝ} (hpA : 1 / 2 < pA) (hpA1 : pA ≤ 1)
    (hpAB : pA + pB = 1) (hlam : lam ∈ Set.Ico (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ cdrSeq N x pA pB (switchingProb lam) n) atTop
      (𝓝 (cdrInfty N x pA)) := by
  classical
  have hpB : pB = 1 - pA := by linarith
  have hpA0 : 0 < pA := by linarith
  have hpB0 : 0 ≤ pB := by linarith
  have hpB1 : pB ≤ 1 := by linarith
  have hProb := isProbDist_stateDist hN (x := x) hpA0.le hpA1 hpB0 hpB1
    (switchingProb_nonneg hlam.2.le) (switchingProb_le_one hlam.1)
  have hnonneg : ∀ k : ℕ, 0 ≤ cdrSeq N x pA pB (switchingProb lam) k := by
    intro k
    rw [cdrSeq_eq_sum_selectArm hx hx_nat]
    exact Finset.sum_nonneg fun s _ ↦ (hProb k).nonneg s
  have hlim :
      Tendsto (fun n : ℕ ↦ cdrSeq N x pA pB (switchingProb lam) n) atTop
        (𝓝 (cdrInfty N x pA)) := by
    rw [hpB, ← sum_jointStationary_armA_eq_cdrInfty hx hpA hpA1]
    simp_rw [cdrSeq_def]
    refine Tendsto.add ?_ ?_
    · exact tendsto_finset_sum_real _ _ _ fun i _ ↦
        tendsto_stateDist hN x hpA hpA1 (switchingProb lam) (i, true)
    · exact tendsto_finset_sum_real _ _ _ fun i _ ↦
        tendsto_stateDist hN x hpA hpA1 (switchingProb lam) (i, false)
  have hmax :
      Tendsto (fun n : ℕ ↦ max 0 (cdrSeq N x pA pB (switchingProb lam) n)) atTop
        (𝓝 (cdrInfty N x pA)) := by
    rw [← max_eq_right (ge_of_tendsto' hlim hnonneg)]
    exact tendsto_const_nhds.max hlim
  exact hmax.congr fun k ↦ max_eq_right (hnonneg k)

/-! ### 3. Asymptotics and monotonicity of `CDR_∞` -/

/-- Exact rational benchmark at $N = 4$, $x = 3.5$, $p_A = 0.7$ (`Section 3.2`):
$\mathrm{CDR}_\infty \approx 0.7855$. -/
theorem cdrInfty_benchmark_four_half_seven_tenths :
    0.7855 < cdrInfty 4 (7 / 2) (7 / 10) ∧ cdrInfty 4 (7 / 2) (7 / 10) < 0.7856 := by
  have hfl : ⌊(7 / 2 : ℝ)⌋ = 3 := by norm_num
  simp only [cdrInfty_def, hfl]
  norm_num

/-- Limit at the balanced-arm boundary: $\lim_{p_A \to 1/2} \mathrm{CDR}_\infty = 1/2$. -/
theorem tendsto_cdrInfty_half {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N) :
    Tendsto (fun p : ℝ ↦ cdrInfty N x p) (𝓝[≠] (1 / 2)) (𝓝 (1 / 2)) := by
  set m := ⌊x⌋.toNat
  have hm_cast : (m : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1.le)
  have hm_lt : m < N := by
    have hlt : ⌊x⌋ < (N : ℤ) := Int.floor_lt.mpr hx.2
    omega
  set a := N - m
  set b := N + m + 1
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b = 2 * N + 1 := by omega
  let num : ℝ → ℝ := fun p ↦
    2 * p ^ (2 * N + 1) - p ^ a * (1 - p) ^ b - p ^ b * (1 - p) ^ a
  let den : ℝ → ℝ := fun p ↦
    2 * (p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1))
  have h_one_sub : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) (1 / 2) := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id (1 / 2 : ℝ)).neg.const_add (1 : ℝ)
  have h_pow_id : ∀ k : ℕ, 1 ≤ k →
      HasDerivAt (fun p : ℝ ↦ p ^ k) ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) (1 / 2) := by
    intro k _
    simpa using hasDerivAt_pow k (1 / 2 : ℝ)
  have h_pow_sub : ∀ k : ℕ, 1 ≤ k →
      HasDerivAt (fun p : ℝ ↦ (1 - p) ^ k) (-((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1))) (1 / 2) := by
    intro k hk
    have hcomp :
        HasDerivAt (fun p : ℝ ↦ (1 - p) ^ k)
          (((k : ℝ) * (1 - (1 / 2 : ℝ)) ^ (k - 1)) * (-1)) (1 / 2) :=
      (hasDerivAt_pow k (1 - (1 / 2 : ℝ))).comp (1 / 2 : ℝ) h_one_sub
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at hcomp
    convert hcomp using 1
    ring
  have hnum_deriv :
      HasDerivAt num ((2 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N)) (1 / 2) := by
    have h1 := (h_pow_id (2 * N + 1) (by omega)).const_mul (2 : ℝ)
    have h2 := (h_pow_id a ha1).mul (h_pow_sub b hb1)
    have h3 := (h_pow_id b hb1).mul (h_pow_sub a ha1)
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hp1 : (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ (2 * N) := by
      rw [← pow_add, show a - 1 + b = 2 * N by omega]
    have hp2 : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - 1) = (1 / 2 : ℝ) ^ (2 * N) := by
      rw [← pow_add, show a + (b - 1) = 2 * N by omega]
    convert (h1.sub h2).sub h3 using 1
    rw [hhalf, show 2 * N + 1 - 1 = 2 * N by omega]
    calc
      (2 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N)
        = 2 * ((2 * N + 1 : ℕ) * (1 / 2 : ℝ) ^ (2 * N)) -
            ((a : ℝ) * ((1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ b) +
              (b : ℝ) * (-((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - 1)))) -
            ((b : ℝ) * ((1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ a) +
              (a : ℝ) * (-((1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (a - 1)))) := by
          rw [hp1, hp2, mul_comm ((1 / 2 : ℝ) ^ (b - 1)), mul_comm ((1 / 2 : ℝ) ^ b), hp1, hp2]
          ring
      _ = 2 * ((2 * N + 1 : ℕ) * (1 / 2 : ℝ) ^ (2 * N)) -
            ((a : ℝ) * (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ b +
              (1 / 2 : ℝ) ^ a * -((b : ℝ) * (1 / 2 : ℝ) ^ (b - 1))) -
            ((b : ℝ) * (1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ a +
              (1 / 2 : ℝ) ^ b * -((a : ℝ) * (1 / 2 : ℝ) ^ (a - 1))) := by ring
  have hden_deriv :
      HasDerivAt den ((4 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N)) (1 / 2) := by
    have h1 := h_pow_id (2 * N + 1) (by omega)
    have h2 := h_pow_sub (2 * N + 1) (by omega)
    convert (h1.sub h2).const_mul (2 : ℝ) using 1
    have h2N : 2 * N + 1 - 1 = 2 * N := by omega
    rw [h2N]
    ring
  have hnum0 : num (1 / 2) = 0 := by
    simp only [num]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add, ← pow_add, hab, Nat.add_comm b a, hab]
    ring
  have hden0 : den (1 / 2) = 0 := by
    simp only [den]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, sub_self, mul_zero]
  have hslope_num :
      Tendsto (fun p : ℝ ↦ (num p - num (1 / 2)) / (p - 1 / 2)) (𝓝[≠] (1 / 2))
        (𝓝 ((2 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hnum_deriv).congr fun p ↦ ?_
    exact slope_def_field num (1 / 2) p
  have hslope_den :
      Tendsto (fun p : ℝ ↦ (den p - den (1 / 2)) / (p - 1 / 2)) (𝓝[≠] (1 / 2))
        (𝓝 ((4 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hden_deriv).congr fun p ↦ ?_
    exact slope_def_field den (1 / 2) p
  have hden_deriv_ne : (4 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N) ≠ 0 := by
    positivity
  have hdiv := hslope_num.div hslope_den hden_deriv_ne
  have hval :
      ((2 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N)) /
        ((4 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N)) = 1 / 2 := by
    have hpos : ((2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N) ≠ 0 := by positivity
    calc
      ((2 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N)) /
          ((4 * (2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N))
        = (2 * (((2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N))) /
            (4 * (((2 * N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * N))) := by ring
      _ = 2 / 4 := mul_div_mul_right _ _ hpos
      _ = 1 / 2 := by norm_num
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp_sub : p - 1 / 2 ≠ 0 := sub_ne_zero.mpr hp
  simp only [Pi.div_apply, hnum0, hden0, sub_zero]
  rw [div_div_div_cancel_right₀ hp_sub]
  rfl

/-- At $p_A = 1$, $\mathrm{CDR}_\infty(N, x, 1) = 1$ for every $N \ge 1$ and $x \in (0, N)$. -/
theorem cdrInfty_one {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N) :
    cdrInfty N x 1 = 1 := by
  set m := ⌊x⌋.toNat
  have hm_cast : (m : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1.le)
  have hm_lt : m < N := by
    have hlt : ⌊x⌋ < (N : ℤ) := Int.floor_lt.mpr hx.2
    omega
  have ha : N - m ≠ 0 := by omega
  have hb : N + m + 1 ≠ 0 := by omega
  have h2N : 2 * N + 1 ≠ 0 := by omega
  simp only [cdrInfty_def, m, sub_self, one_pow, zero_pow ha, zero_pow hb, zero_pow h2N]
  norm_num

/-- Limit at the deterministic-arm boundary: $\lim_{p_A \to 1} \mathrm{CDR}_\infty = 1$. -/
theorem tendsto_cdrInfty_one {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N) :
    Tendsto (fun p : ℝ ↦ cdrInfty N x p) (𝓝 1) (𝓝 1) := by
  nth_rw 2 [← cdrInfty_one hN hx]
  have hc_sub : ContinuousAt (fun p : ℝ ↦ 1 - p) 1 := continuousAt_const.sub continuousAt_id
  have hnum :
      ContinuousAt (fun p : ℝ ↦
        2 * p ^ (2 * N + 1) -
          p ^ (N - ⌊x⌋.toNat) * (1 - p) ^ (N + ⌊x⌋.toNat + 1) -
          p ^ (N + ⌊x⌋.toNat + 1) * (1 - p) ^ (N - ⌊x⌋.toNat)) 1 :=
    ((continuousAt_const.mul (continuousAt_id.pow _)).sub
      ((continuousAt_id.pow _).mul (hc_sub.pow _))).sub
      ((continuousAt_id.pow _).mul (hc_sub.pow _))
  have hden :
      ContinuousAt (fun p : ℝ ↦ 2 * (p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1))) 1 :=
    continuousAt_const.mul ((continuousAt_id.pow _).sub (hc_sub.pow _))
  refine hnum.div hden ?_
  have h2N : 2 * N + 1 ≠ 0 := by omega
  simp only [sub_self, one_pow, zero_pow h2N]
  norm_num

/-- Large-threshold asymptotic function $f(p) = 1 - \frac{1}{2}\left(\frac{1 - p}{p}\right)^m$. -/
noncomputable def approxCdrInfty (m : ℕ) (p : ℝ) : ℝ :=
  1 - (1 / 2) * ((1 - p) / p) ^ m

/-- Definitional equality for `approxCdrInfty`. -/
theorem approxCdrInfty_def (m : ℕ) (p : ℝ) :
    approxCdrInfty m p = 1 - (1 / 2) * ((1 - p) / p) ^ m :=
  rfl

private lemma cdrInfty_eq_one_sub_ratio {N m : ℕ} (hNm : m ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {p : ℝ} (hp0 : p ≠ 0) :
    cdrInfty N (((N - m : ℕ) : ℝ) + δ) p =
      (1 - (1 / 2) * ((1 - p) / p) ^ (2 * N - m + 1) -
          (1 / 2) * ((1 - p) / p) ^ m) /
        (1 - ((1 - p) / p) ^ (2 * N + 1)) := by
  have hfloor : ⌊((N - m : ℕ) : ℝ) + δ⌋ = ((N - m : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith
  have htoNat : ⌊((N - m : ℕ) : ℝ) + δ⌋.toNat = N - m := by
    rw [hfloor, Int.toNat_natCast]
  have he1 : N - ⌊((N - m : ℕ) : ℝ) + δ⌋.toNat = m := by omega
  have he2 : N + ⌊((N - m : ℕ) : ℝ) + δ⌋.toNat + 1 = 2 * N - m + 1 := by omega
  have hp_pow : 2 * p ^ (2 * N + 1) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hp0)
  have hterm1 :
      (2 * p ^ (2 * N + 1)) * ((1 / 2) * ((1 - p) / p) ^ (2 * N - m + 1)) =
        p ^ m * (1 - p) ^ (2 * N - m + 1) := by
    have hexp : 2 * N + 1 = m + (2 * N - m + 1) := by omega
    rw [div_pow, hexp, pow_add p m (2 * N - m + 1)]
    calc
      2 * (p ^ m * p ^ (2 * N - m + 1)) * (1 / 2 * ((1 - p) ^ (2 * N - m + 1) /
          p ^ (2 * N - m + 1)))
        = p ^ m * (1 - p) ^ (2 * N - m + 1) *
            (p ^ (2 * N - m + 1) / p ^ (2 * N - m + 1)) := by ring
      _ = p ^ m * (1 - p) ^ (2 * N - m + 1) := by
          rw [div_self (pow_ne_zero _ hp0), mul_one]
  have hterm2 :
      (2 * p ^ (2 * N + 1)) * ((1 / 2) * ((1 - p) / p) ^ m) =
        p ^ (2 * N - m + 1) * (1 - p) ^ m := by
    have hexp : 2 * N + 1 = (2 * N - m + 1) + m := by omega
    rw [div_pow, hexp, pow_add p (2 * N - m + 1) m]
    calc
      2 * (p ^ (2 * N - m + 1) * p ^ m) * (1 / 2 * ((1 - p) ^ m / p ^ m))
        = p ^ (2 * N - m + 1) * (1 - p) ^ m * (p ^ m / p ^ m) := by ring
      _ = p ^ (2 * N - m + 1) * (1 - p) ^ m := by
          rw [div_self (pow_ne_zero _ hp0), mul_one]
  have hterm3 :
      (2 * p ^ (2 * N + 1)) * ((1 - p) / p) ^ (2 * N + 1) = 2 * (1 - p) ^ (2 * N + 1) := by
    rw [div_pow]
    calc
      2 * p ^ (2 * N + 1) * ((1 - p) ^ (2 * N + 1) / p ^ (2 * N + 1))
        = 2 * (1 - p) ^ (2 * N + 1) * (p ^ (2 * N + 1) / p ^ (2 * N + 1)) := by ring
      _ = 2 * (1 - p) ^ (2 * N + 1) := by
          rw [div_self (pow_ne_zero _ hp0), mul_one]
  simp only [cdrInfty_def, he1, he2]
  rw [← mul_div_mul_left
    (1 - (1 / 2) * ((1 - p) / p) ^ (2 * N - m + 1) - (1 / 2) * ((1 - p) / p) ^ m)
    (1 - ((1 - p) / p) ^ (2 * N + 1)) hp_pow]
  congr 1
  · symm
    rw [mul_sub, mul_sub, mul_one, hterm1, hterm2]
  · symm
    rw [mul_sub, mul_one, hterm3]
    ring

/-- Large-$N$ asymptotic limit: fixing $m = N - \lfloor x_N \rfloor$ via
$x_N = (N - m) + \delta$ with $\delta \in (0, 1)$, for $1/2 < p_A < 1$ we have
$\lim_{N \to \infty} \mathrm{CDR}_\infty(N, x_N, p_A) =
1 - \frac{1}{2}\left(\frac{1 - p_A}{p_A}\right)^m$. -/
theorem tendsto_cdrInfty_atTop (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {pA : ℝ} (hpA : 1 / 2 < pA) (hpA1 : pA < 1) :
    Tendsto (fun N : ℕ ↦ cdrInfty N (((N - m : ℕ) : ℝ) + δ) pA) atTop
      (𝓝 (approxCdrInfty m pA)) := by
  have hpA0 : 0 < pA := by linarith
  have hr0 : 0 ≤ (1 - pA) / pA := div_nonneg (by linarith) hpA0.le
  have hr1 : (1 - pA) / pA < 1 := (div_lt_one hpA0).mpr (by linarith)
  have hlim_r1 : Tendsto (fun N : ℕ ↦ ((1 - pA) / pA) ^ (2 * N + 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hsub
  have hlim_r2 : Tendsto (fun N : ℕ ↦ ((1 - pA) / pA) ^ (2 * N - m + 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ 2 * N - m + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b + m, by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hsub
  have hnum_lim :
      Tendsto
        (fun N : ℕ ↦
          1 - (1 / 2) * ((1 - pA) / pA) ^ (2 * N - m + 1) -
            (1 / 2) * ((1 - pA) / pA) ^ m) atTop
        (𝓝 (approxCdrInfty m pA)) := by
    have h1 :
        Tendsto (fun N : ℕ ↦ 1 - (1 / 2) * ((1 - pA) / pA) ^ (2 * N - m + 1)) atTop
          (𝓝 (1 - (1 / 2) * 0)) :=
      tendsto_const_nhds.sub (hlim_r2.const_mul (1 / 2))
    simpa [approxCdrInfty_def] using h1.sub tendsto_const_nhds
  have hden_lim : Tendsto (fun N : ℕ ↦ 1 - ((1 - pA) / pA) ^ (2 * N + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_r1
  have hquot := hnum_lim.div hden_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hNm
  exact (cdrInfty_eq_one_sub_ratio hNm hδ0 hδ1 hpA0.ne').symm

private lemma one_sub_div_strictAntiOn :
    StrictAntiOn (fun p : ℝ ↦ (1 - p) / p) (Set.Ioo (1 / 2 : ℝ) 1) := by
  intro p1 hp1 p2 hp2 hlt
  have hp1_pos : 0 < p1 := by linarith [hp1.1]
  have hp2_pos : 0 < p2 := by linarith [hp2.1]
  rw [div_lt_div_iff₀ hp2_pos hp1_pos]
  nlinarith

/-- For $m \ge 1$, the asymptotic curve $f(p) = 1 - \frac{1}{2}\left(\frac{1 - p}{p}\right)^m$
is strictly increasing for $p \in (1/2, 1)$ (`Section 3.2`). -/
theorem strictMonoOn_approxCdrInfty {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (approxCdrInfty m) (Set.Ioo (1 / 2 : ℝ) 1) := by
  intro p1 hp1 p2 hp2 hlt
  have hp1_pos : 0 < p1 := by linarith [hp1.1]
  have hp2_pos : 0 < p2 := by linarith [hp2.1]
  have hr2_nonneg : 0 ≤ (1 - p2) / p2 := div_nonneg (by linarith [hp2.2]) hp2_pos.le
  have hr_lt : (1 - p2) / p2 < (1 - p1) / p1 := one_sub_div_strictAntiOn hp1 hp2 hlt
  have hpow_lt : ((1 - p2) / p2) ^ m < ((1 - p1) / p1) ^ m :=
    pow_lt_pow_left₀ hr_lt hr2_nonneg (by omega)
  simp only [approxCdrInfty_def]
  linarith

private lemma geom_partial_ratio_strictAnti {A B : ℕ} (hA : 0 < A) (hAB : A < B) {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr : r2 < r1) :
    (∑ k ∈ Finset.range A, r1 ^ k) / (∑ j ∈ Finset.range B, r1 ^ j) <
      (∑ k ∈ Finset.range A, r2 ^ k) / (∑ j ∈ Finset.range B, r2 ^ j) := by
  have hden1 : 0 < ∑ j ∈ Finset.range B, r1 ^ j :=
    Finset.sum_pos (fun j _ ↦ pow_pos hr1 j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hden2 : 0 < ∑ j ∈ Finset.range B, r2 ^ j :=
    Finset.sum_pos (fun j _ ↦ pow_pos hr2 j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [div_lt_div_iff₀ hden1 hden2]
  have hsplit : ∀ r : ℝ,
      (∑ j ∈ Finset.range B, r ^ j) =
        (∑ j ∈ Finset.range A, r ^ j) + ∑ j ∈ Finset.Ico A B, r ^ j := by
    intro r
    rw [← Finset.sum_range_add_sum_Ico _ hAB.le]
  rw [hsplit r1, hsplit r2, mul_add, mul_add]
  have hdiag :
      (∑ k ∈ Finset.range A, r1 ^ k) * (∑ j ∈ Finset.range A, r2 ^ j) =
        (∑ k ∈ Finset.range A, r2 ^ k) * (∑ j ∈ Finset.range A, r1 ^ j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag, add_lt_add_iff_left, Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hA⟩ fun k hk ↦ ?_
  have hkA : k < A := Finset.mem_range.mp hk
  refine Finset.sum_lt_sum_of_nonempty ⟨A, Finset.mem_Ico.mpr ⟨le_rfl, hAB⟩⟩ fun j hj ↦ ?_
  have hjA : A ≤ j := (Finset.mem_Ico.mp hj).1
  have hjk : 1 ≤ j - k := by omega
  have heq1 : r1 ^ k * r2 ^ j = (r1 * r2) ^ k * r2 ^ (j - k) := by
    have hj_eq : j = k + (j - k) := by omega
    conv_lhs => rw [hj_eq, pow_add]
    rw [mul_pow]
    ring
  have heq2 : r2 ^ k * r1 ^ j = (r1 * r2) ^ k * r1 ^ (j - k) := by
    have hj_eq : j = k + (j - k) := by omega
    conv_lhs => rw [hj_eq, pow_add]
    rw [mul_pow]
    ring
  rw [heq1, heq2]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr hr2.le (by omega))
    (pow_pos (mul_pos hr1 hr2) k)

/-- For every $N \ge 1$ and $x \in (0, N)$, $\mathrm{CDR}_\infty(N, x, p_A)$ is strictly
increasing for $p_A \in (1/2, 1)$ (`Section 3.2`). -/
theorem strictMonoOn_cdrInfty {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N) :
    StrictMonoOn (fun p : ℝ ↦ cdrInfty N x p) (Set.Ioo (1 / 2 : ℝ) 1) := by
  set m := ⌊x⌋.toNat
  have hm_cast : (m : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx.1.le)
  have hm_lt : m < N := by
    have hlt : ⌊x⌋ < (N : ℤ) := Int.floor_lt.mpr hx.2
    omega
  intro p1 hp1 p2 hp2 hlt
  dsimp only
  have hp1_pos : 0 < p1 := by linarith [hp1.1]
  have hp2_pos : 0 < p2 := by linarith [hp2.1]
  have hr1_pos : 0 < (1 - p1) / p1 := div_pos (by linarith [hp1.2]) hp1_pos
  have hr2_pos : 0 < (1 - p2) / p2 := div_pos (by linarith [hp2.2]) hp2_pos
  have hr_lt : (1 - p2) / p2 < (1 - p1) / p1 := one_sub_div_strictAntiOn hp1 hp2 hlt
  rw [cdrInfty_eq_ratio_sum hx hp1_pos.ne' (by linarith [hp1.1]),
    cdrInfty_eq_ratio_sum hx hp2_pos.ne' (by linarith [hp2.1])]
  have h1 := geom_partial_ratio_strictAnti (by omega : 0 < N + m + 1)
    (by omega : N + m + 1 < 2 * N + 1) hr1_pos hr2_pos hr_lt
  have h2 := geom_partial_ratio_strictAnti (by omega : 0 < N - m)
    (by omega : N - m < 2 * N + 1) hr1_pos hr2_pos hr_lt
  calc
    ((∑ k ∈ Finset.range (N + m + 1), ((1 - p1) / p1) ^ k) +
        ∑ k ∈ Finset.range (N - m), ((1 - p1) / p1) ^ k) /
      (2 * ∑ k ∈ Finset.range (2 * N + 1), ((1 - p1) / p1) ^ k)
      = (1 / 2) *
          ((∑ k ∈ Finset.range (N + m + 1), ((1 - p1) / p1) ^ k) /
            (∑ k ∈ Finset.range (2 * N + 1), ((1 - p1) / p1) ^ k) +
          (∑ k ∈ Finset.range (N - m), ((1 - p1) / p1) ^ k) /
            (∑ k ∈ Finset.range (2 * N + 1), ((1 - p1) / p1) ^ k)) := by ring
    _ < (1 / 2) *
          ((∑ k ∈ Finset.range (N + m + 1), ((1 - p2) / p2) ^ k) /
            (∑ k ∈ Finset.range (2 * N + 1), ((1 - p2) / p2) ^ k) +
          (∑ k ∈ Finset.range (N - m), ((1 - p2) / p2) ^ k) /
            (∑ k ∈ Finset.range (2 * N + 1), ((1 - p2) / p2) ^ k)) := by linarith
    _ = ((∑ k ∈ Finset.range (N + m + 1), ((1 - p2) / p2) ^ k) +
          ∑ k ∈ Finset.range (N - m), ((1 - p2) / p2) ^ k) /
        (2 * ∑ k ∈ Finset.range (2 * N + 1), ((1 - p2) / p2) ^ k) := by ring

end Papers.arxiv_2603_05559
