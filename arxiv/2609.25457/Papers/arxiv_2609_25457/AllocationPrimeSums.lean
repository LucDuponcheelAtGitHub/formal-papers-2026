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

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2609_25457.AllocationKernel

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Prime-Sum Asymptotics for Allocation Kernels

Formalizes summability and the two-term asymptotic expansions for the all-prime sums
$\sum_p f(p / T)$ for $f \in \{h_s, g_s\}$ via summation by parts against the quantitative Prime
Number Theorem error bound $\pi(x) - \mathrm{Li}(x) = O(x / (\log x)^3)$ and integral comparison,
from Section 4.2 of Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

## Main declarations

- **Summability**: `summable_allocKernelH_prime`, `summable_allocKernelG_prime`.
- **Two-term prime-sum asymptotics**: `exists_prime_sum_allocKernel_asymp`,
  `exists_prime_sum_allocKernelH_asymp`, `exists_prime_sum_allocKernelG_asymp`.

## Source correspondence

`power_free_lattice_holes_v56.tex`, Section 4.2 (lines 1950–2102):
- `\label{eq:allocation-prime-kernel}`: `exists_prime_sum_allocKernel_asymp`.
- `\label{eq:allocation-mu-all}`: `summable_allocKernelH_prime`,
  `exists_prime_sum_allocKernelH_asymp`.
- `\label{eq:allocation-F-all}`: `summable_allocKernelG_prime`,
  `exists_prime_sum_allocKernelG_asymp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter MeasureTheory Set
open scoped BigOperators Topology

section PrimeSums

/-- Summability of $\sum_p T^s / (p^s + T^s)$ over `Nat.Primes` for `s > 1` and `T > 0`. -/
theorem summable_allocKernelH_prime {s T : ℝ} (hs : 1 < s) (hT : 0 < T) :
    Summable (fun p : Nat.Primes ↦ T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s)) := by
  have hbase : Summable (fun p : Nat.Primes ↦ T ^ s * (((p : ℕ) : ℝ) ^ s)⁻¹) :=
    ((summable_prime_gt_rpow_inv 0 hs).mul_left (T ^ s)).congr fun p ↦ by
      have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
      simp [hp]
  refine hbase.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    positivity [Real.rpow_pos_of_pos hT s, Real.rpow_pos_of_pos hp s]
  · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.rpow_pos_of_pos hp s) (by linarith [Real.rpow_pos_of_pos hT s]))
      (Real.rpow_pos_of_pos hT s).le

/-- Summability of $\sum_p \log(1 + (T / p)^s)$ over `Nat.Primes` for `s > 1` and `T > 0`. -/
theorem summable_allocKernelG_prime {s T : ℝ} (hs : 1 < s) (hT : 0 < T) :
    Summable (fun p : Nat.Primes ↦ Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)) := by
  have hbase : Summable (fun p : Nat.Primes ↦ T ^ s * (((p : ℕ) : ℝ) ^ s)⁻¹) :=
    ((summable_prime_gt_rpow_inv 0 hs).mul_left (T ^ s)).congr fun p ↦ by
      have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
      simp [hp]
  refine hbase.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    exact Real.log_nonneg (by linarith [Real.rpow_pos_of_pos (div_pos hT hp) s])
  · have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (T / ((p : ℕ) : ℝ)) ^ s)
    rw [Real.div_rpow hT.le hp.le, div_eq_mul_inv] at hlog ⊢; linarith

private lemma kernelSpec_summable_nat {s T : ℝ} {f f' : ℝ → ℝ} (hs : 1 < s) (hT : 0 < T)
    (hf : KernelSpec s f f') :
    Summable (fun n : ℕ ↦ if n.Prime then f ((n : ℝ) / T) else 0) := by
  obtain ⟨B, _, hlarge⟩ := hf.bound_large
  have htail : Summable (fun n : ℕ ↦ if T < (n : ℝ) then B * T ^ s * ((n : ℝ) ^ s)⁻¹ else 0) :=
    ((summable_nat_gt_rpow_inv T hs).mul_left (B * T ^ s)).congr fun n ↦ by split_ifs <;> simp
  have hfin : Summable (fun n : ℕ ↦
      if n ≤ ⌊T⌋₊ then (if n.Prime then f ((n : ℝ) / T) else 0) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (⌊T⌋₊ + 1)) fun n hn ↦ by
      have : ¬ n ≤ ⌊T⌋₊ := by simp only [Finset.mem_range, not_lt] at hn; omega
      simp [this]
  refine (hfin.add htail).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs with hp
    · exact hf.nonneg (div_pos (by exact_mod_cast hp.pos) hT)
    · exact le_rfl
  · by_cases hle : n ≤ ⌊T⌋₊
    · have hnot : ¬ T < (n : ℝ) := not_lt.mpr ((Nat.cast_le.mpr hle).trans (Nat.floor_le hT.le))
      simp [hle, hnot]
    · have hgt : T < (n : ℝ) :=
        (Nat.lt_floor_add_one T).trans_le (by exact_mod_cast (by omega : ⌊T⌋₊ + 1 ≤ n))
      simp only [hle, ↓reduceIte, zero_add, hgt]; split_ifs with hp
      · have hbd := hlarge ((one_le_div hT).mpr hgt.le)
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hT.le, inv_div] at hbd
        exact hbd.trans_eq (by ring)
      · positivity [Real.rpow_pos_of_pos hT s]

private lemma primeCounting_sub_eq_sum_Ioc (m n : ℕ) (hmn : m ≤ n) :
    (n.primeCounting : ℝ) - (m.primeCounting : ℝ) =
      ∑ k ∈ Finset.Ioc m n, if k.Prime then (1 : ℝ) else 0 := by
  have hcount : ∀ k : ℕ, (k.primeCounting : ℝ) =
      ∑ i ∈ Finset.range (k + 1), if i.Prime then (1 : ℝ) else 0 := fun k ↦ by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Finset.sum_boole]
  rw [hcount n, hcount m, sub_eq_iff_eq_add', ← Finset.sum_union]
  · congr 1; ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ioc] at hi1 hi2; omega

private lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume a b := by
  simpa [pow_one] using TauCeti.Real.intervalIntegrable_inv_log_pow 1 ha hb

private lemma logIntegral_sub_eq_integral {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    TauCeti.Real.logIntegral b - TauCeti.Real.logIntegral a = ∫ t in a..b, (Real.log t)⁻¹ := by
  rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def, sub_eq_iff_eq_add']
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log one_lt_two (by linarith))
    (intervalIntegrable_inv_log (by linarith) (by linarith))).symm

private lemma sum_Ioc_intervalIntegral_eq {g : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hg : ∀ k ∈ Finset.Ioc m n, IntervalIntegrable g volume ((k - 1 : ℕ) : ℝ) (k : ℝ)) :
    ∑ k ∈ Finset.Ioc m n, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t =
      ∫ t in (m : ℝ)..(n : ℝ), g t := by
  have hboth : IntervalIntegrable g volume (m : ℝ) (n : ℝ) ∧
      ∑ k ∈ Finset.Ioc m n, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t =
        ∫ t in (m : ℝ)..(n : ℝ), g t := by
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact ⟨IntervalIntegrable.refl, by simp⟩
      · obtain ⟨h1, hsum⟩ := ih (Nat.lt_succ_iff.mp hlt) fun k hk ↦ hg k (by
          simp only [Finset.mem_Ioc] at hk ⊢; omega)
        have h2 := hg (n + 1) (by simp only [Finset.mem_Ioc]; omega)
        rw [Nat.add_sub_cancel] at h2; refine ⟨h1.trans h2, ?_⟩
        have hsplit : Finset.Ioc m (n + 1) = insert (n + 1) (Finset.Ioc m n) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ioc]), hsum, add_comm]
        simpa [Nat.add_sub_cancel] using intervalIntegral.integral_add_adjacent_intervals h1 h2
  exact hboth.2

private lemma abs_sub_le_mul_of_deriv_bound {s T D : ℝ} {f f' : ℝ → ℝ}
    (hs : 1 < s) (hT : 0 < T) (hf : KernelSpec s f f')
    (hD : ∀ {v : ℝ}, 0 < v → |f' v| ≤ D * (v⁻¹ * allocKernelH s v))
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyx : y ≤ x + 1) :
    |f (y / T) - f (x / T)| ≤ D * (x⁻¹ * allocKernelH s (x / T)) := by
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  have hle_div : x / T ≤ y / T := div_le_div_of_nonneg_right hxy hT.le
  have hD_nn : 0 ≤ D := by
    have := hD one_pos
    have hpos : 0 < (1 : ℝ)⁻¹ * allocKernelH s 1 := by
      simpa using allocKernelH_pos (s := s) one_pos
    nlinarith [abs_nonneg (f' 1)]
  have hbound : ∀ z ∈ Icc (x / T) (y / T),
      ‖f' z‖ ≤ D * ((x / T)⁻¹ * allocKernelH s (x / T)) := by
    intro z hz; have hz0 : 0 < z := (div_pos hx hT).trans_le hz.1; rw [Real.norm_eq_abs]
    have hinv : z⁻¹ ≤ (x / T)⁻¹ := inv_anti₀ (div_pos hx hT) hz.1
    have hH : allocKernelH s z ≤ allocKernelH s (x / T) := by
      rw [allocKernelH_def, allocKernelH_def]
      exact inv_anti₀ (by positivity [Real.rpow_pos_of_pos (div_pos hx hT) s])
        (by linarith [Real.rpow_le_rpow (div_pos hx hT).le hz.1 hs0])
    calc |f' z| ≤ D * (z⁻¹ * allocKernelH s z) := hD hz0
      _ ≤ D * ((x / T)⁻¹ * allocKernelH s (x / T)) := by gcongr; exact (allocKernelH_pos hz0).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (x / T) (y / T))
    (f := f) (f' := f') (C := D * ((x / T)⁻¹ * allocKernelH s (x / T)))
    (fun z hz ↦ (hf.hasDeriv ((div_pos hx hT).trans_le hz.1)).hasDerivWithinAt)
    hbound (convex_Icc _ _) ⟨le_rfl, hle_div⟩ ⟨hle_div, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_div)] at hmvt
  have hstep : y / T - x / T ≤ 1 / T := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hT.le
  calc |f (y / T) - f (x / T)|
      ≤ D * ((x / T)⁻¹ * allocKernelH s (x / T)) * (y / T - x / T) := hmvt
    _ ≤ D * ((x / T)⁻¹ * allocKernelH s (x / T)) * (1 / T) := by
        gcongr; positivity [div_pos hx hT, allocKernelH_pos (s := s) (div_pos hx hT)]
    _ = D * (x⁻¹ * allocKernelH s (x / T)) := by field_simp [hx.ne', hT.ne']

private lemma four_le_sqrt_of_sixteen_le' {T : ℝ} (hT : 16 ≤ T) : 4 ≤ √T := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

private lemma one_le_log_of_four_le' {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_pow_le_const_mul_sqrt' {T : ℝ} (hT : 1 ≤ T) (k : ℕ) (hk : 1 ≤ k) :
    (Real.log T) ^ k ≤ (2 * (k : ℝ)) ^ k * √T := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hx0 : 0 ≤ Real.log T / (2 * (k : ℝ)) := div_nonneg (Real.log_nonneg hT) (by positivity)
  have hexp : Real.log T / (2 * (k : ℝ)) ≤ Real.exp (Real.log T / (2 * (k : ℝ))) := by
    linarith [Real.add_one_le_exp (Real.log T / (2 * (k : ℝ)))]
  have hpow := pow_le_pow_left₀ hx0 hexp k
  rw [div_pow, ← Real.exp_nat_mul] at hpow
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (k : ℝ) * (Real.log T / (2 * (k : ℝ))) = Real.log (√T) by
      rw [Real.log_sqrt hT0.le]; field_simp [hk0],
    Real.exp_log (Real.sqrt_pos.mpr hT0)] at hpow
  linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (k : ℝ)) ^ k)).mp hpow]

private lemma sqrt_le_mul_div_log_cube {T : ℝ} (hT : 16 ≤ T) :
    √T ≤ 216 * T / (Real.log T) ^ 3 := by
  have hT0 : 0 < T := by linarith
  have h3 := log_pow_le_const_mul_sqrt' (by linarith : 1 ≤ T) 3 (by omega); norm_num at h3
  rw [le_div_iff₀ (pow_pos (Real.log_pos (by linarith)) 3)]
  calc √T * (Real.log T) ^ 3 ≤ √T * (216 * √T) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg T)
    _ = 216 * (√T * √T) := by ring
    _ = 216 * T := by rw [Real.mul_self_sqrt hT0.le]

private lemma sqrt_mul_log_le_mul_div_log_cube {T : ℝ} (hT : 16 ≤ T) :
    √T * Real.log T ≤ 4096 * T / (Real.log T) ^ 3 := by
  have hT0 : 0 < T := by linarith
  have h4 := log_pow_le_const_mul_sqrt' (by linarith : 1 ≤ T) 4 (by omega); norm_num at h4
  rw [le_div_iff₀ (pow_pos (Real.log_pos (by linarith)) 3)]
  calc √T * Real.log T * (Real.log T) ^ 3 = √T * (Real.log T) ^ 4 := by ring
    _ ≤ √T * (4096 * √T) := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg T)
    _ = 4096 * (√T * √T) := by ring
    _ = 4096 * T := by rw [Real.mul_self_sqrt hT0.le]

private lemma integrableOn_div_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun x : ℝ ↦ f (x / T)) (Ioi 0) :=
  ((MeasureTheory.integrableOn_Ioi_comp_mul_right_iff f 0 (inv_pos.mpr hT)).mpr
    (by simpa [zero_mul] using hf)).congr_fun (fun _ _ ↦ by rw [div_eq_mul_inv]) measurableSet_Ioi

private lemma sum_Icc_allocKernelH_le {s T : ℝ} (hs : 1 < s) (hT : 0 < T)
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ j ∈ Finset.Icc M N, allocKernelH s ((j : ℝ) / T) ≤ Iconst s * T := by
  have hm_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hanti : AntitoneOn (fun x : ℝ ↦ allocKernelH s (x / T)) (Icc ((M - 1 : ℕ) : ℝ) (N : ℝ)) :=
    fun x hx _ _ hxy ↦ kernelSpec_antitoneOn (kernelSpec_allocKernelH hs)
      (div_pos (hm_pos.trans_le hx.1) hT) (div_pos ((hm_pos.trans_le hx.1).trans_le hxy) hT)
      (div_le_div_of_nonneg_right hxy hT.le)
  have hsum_ico := hanti.sum_le_integral_Ico (by omega : M - 1 ≤ N)
  have hbij : ∑ i ∈ Finset.Ico (M - 1) N, allocKernelH s (((i + 1 : ℕ) : ℝ) / T) =
      ∑ j ∈ Finset.Icc M N, allocKernelH s ((j : ℝ) / T) := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _ _ h; dsimp at h; omega
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
  rw [hbij, intervalIntegral.integral_of_le (by exact_mod_cast (by omega : M - 1 ≤ N))] at hsum_ico
  have hint_le : ∫ x in Ioc ((M - 1 : ℕ) : ℝ) (N : ℝ), allocKernelH s (x / T) ≤
      ∫ x in Ioi (0 : ℝ), allocKernelH s (x / T) := by
    refine setIntegral_mono_set (integrableOn_div_Ioi (integrableOn_allocKernelH hs) hT) ?_
      (Eventually.of_forall fun _ hx ↦ hm_pos.trans hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (allocKernelH_pos (div_pos hx hT)).le
  have heval : ∫ x in Ioi (0 : ℝ), allocKernelH s (x / T) = Iconst s * T := by
    have hch := MeasureTheory.integral_comp_mul_right_Ioi'
      (g := fun x : ℝ ↦ allocKernelH s (x / T)) 0 hT
    simp only [zero_mul, smul_eq_mul] at hch
    rw [← hch, setIntegral_congr_fun measurableSet_Ioi
      (fun v _ ↦ by rw [mul_div_cancel_right₀ v hT.ne']), setIntegral_allocKernelH hs, mul_comm]
  exact (hsum_ico.trans hint_le).trans_eq heval

private lemma sum_Ioc_by_parts (E b : ℕ → ℝ) {M N : ℕ} (hMN : M < N) :
    ∑ k ∈ Finset.Ioc M N, (E k - E (k - 1)) * b k =
      E N * b N - E M * b (M + 1) + ∑ k ∈ Finset.Ioc M (N - 1), E k * (b k - b (k + 1)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hMN) with rfl | hlt
    · have h1 : Finset.Ioc M (M + 1) = {M + 1} := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [h1, Finset.sum_singleton, Nat.add_sub_cancel, Finset.Ioc_self, Finset.sum_empty]; ring
    · have hsplit1 : Finset.Ioc M (n + 1) = insert (n + 1) (Finset.Ioc M n) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : n + 1 ∉ Finset.Ioc M n := by simp only [Finset.mem_Ioc]; omega
      have hsplit2 : Finset.Ioc M n = insert n (Finset.Ioc M (n - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot2 : n ∉ Finset.Ioc M (n - 1) := by simp only [Finset.mem_Ioc]; omega
      rw [hsplit1, Finset.sum_insert hnot1, ih hlt, Nat.add_sub_cancel,
        hsplit2, Finset.sum_insert hnot2]; ring

private lemma kernel_le_two_mul_log_of_mem_Icc {T A : ℝ} {f : ℝ → ℝ}
    (hT : 16 ≤ T) (hA : 0 < A) (hsmall : ∀ {v : ℝ}, 0 < v → v ≤ 1 → f v ≤ A * (1 + |Real.log v|))
    {x : ℝ} (hx1 : 1 ≤ x) (hxT : x ≤ T) :
    f (x / T) ≤ 2 * A * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hdiv_pos : 0 < x / T := div_pos hx0 hT0
  have hdiv_le1 : x / T ≤ 1 := (div_le_one hT0).mpr hxT
  have hlogT_ge1 : 1 ≤ Real.log T := one_le_log_of_four_le' (by linarith)
  have habs_log : |Real.log (x / T)| ≤ Real.log T := by
    rw [abs_of_nonpos (Real.log_nonpos hdiv_pos.le hdiv_le1), Real.log_div hx0.ne' hT0.ne']
    linarith [Real.log_nonneg hx1]
  nlinarith [hsmall hdiv_pos hdiv_le1]

private lemma abs_sum_unit_discretization_le {s T D : ℝ} {f f' : ℝ → ℝ}
    (hs : 1 < s) (hT : 16 ≤ T) (hf : KernelSpec s f f') (hD_pos : 0 < D)
    (hD : ∀ {v : ℝ}, 0 < v → |f' v| ≤ D * (v⁻¹ * allocKernelH s v))
    {N : ℕ} (hN : ⌊√T⌋₊ < N) :
    |∑ k ∈ Finset.Ioc ⌊√T⌋₊ N,
        ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (f ((k : ℝ) / T) - f (t / T)) / Real.log t| ≤
      (432 * D * Iconst s) * T / (Real.log T) ^ 3 := by
  set M : ℕ := ⌊√T⌋₊
  have hT0 : 0 < T := by linarith
  have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr hT0
  have hsqrt_ge4 : 4 ≤ √T := four_le_sqrt_of_sixteen_le' hT
  have hM_ge4 : 4 ≤ M := Nat.le_floor (by exact_mod_cast hsqrt_ge4)
  have hM_gt_half : √T / 2 ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one √T]
  have hanti_f := kernelSpec_antitoneOn hf
  have hterm_le : ∀ k ∈ Finset.Ioc M N,
      |∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (f ((k : ℝ) / T) - f (t / T)) / Real.log t| ≤
        D * (2 * (√T)⁻¹ * allocKernelH s (((k - 1 : ℕ) : ℝ) / T)) := by
    intro k hk
    have hk_mem := Finset.mem_Ioc.mp hk
    have hkm1_ge4 : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by linarith
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = k - 1 + 1)
    have hstep := abs_sub_le_mul_of_deriv_bound hs hT0 hf hD hkm1_pos
      (by linarith : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ)) (by linarith)
    have hint_bd : ‖∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        (f ((k : ℝ) / T) - f (t / T)) / Real.log t‖ ≤
        (D * (((k - 1 : ℕ) : ℝ)⁻¹ * allocKernelH s (((k - 1 : ℕ) : ℝ) / T))) *
          |(k : ℝ) - ((k - 1 : ℕ) : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := hkm1_pos.trans ht.1
      have hlogt_ge1 : 1 ≤ Real.log t := one_le_log_of_four_le' (by linarith [ht.1])
      have hf_k_le_t : f ((k : ℝ) / T) ≤ f (t / T) :=
        hanti_f (div_pos ht_pos hT0) (div_pos (ht_pos.trans_le ht.2) hT0)
          (div_le_div_of_nonneg_right ht.2 hT0.le)
      have hf_t_le_km1 : f (t / T) ≤ f (((k - 1 : ℕ) : ℝ) / T) :=
        hanti_f (div_pos hkm1_pos hT0) (div_pos ht_pos hT0)
          (div_le_div_of_nonneg_right ht.1.le hT0.le)
      have hnum : |f ((k : ℝ) / T) - f (t / T)| ≤
          |f ((k : ℝ) / T) - f (((k - 1 : ℕ) : ℝ) / T)| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le hlogt_ge1)]
      exact (div_le_self (abs_nonneg _) hlogt_ge1).trans (hnum.trans hstep)
    rw [Real.norm_eq_abs, show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by linarith, abs_one,
      mul_one] at hint_bd
    have hinv_le : ((k - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (√T)⁻¹ := by
      have hkm1_ge_M : (M : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ k - 1)
      simpa [inv_div, div_eq_mul_inv] using
        inv_anti₀ (half_pos hsqrt_pos) (hM_gt_half.trans hkm1_ge_M)
    exact hint_bd.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinv_le (allocKernelH_pos (div_pos hkm1_pos hT0)).le) hD_pos.le)
  have hsum_shift : ∑ k ∈ Finset.Ioc M N, allocKernelH s (((k - 1 : ℕ) : ℝ) / T) ≤
      ∑ j ∈ Finset.Icc M N, allocKernelH s ((j : ℝ) / T) := by
    have hbij : ∑ k ∈ Finset.Ioc M N, allocKernelH s (((k - 1 : ℕ) : ℝ) / T) =
        ∑ j ∈ Finset.Ico M N, allocKernelH s ((j : ℝ) / T) := by
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_Ico] at hk ⊢; omega
      · intro _ hk₁ _ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂; dsimp at h; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Ioc]; omega, rfl⟩
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun j hj _ ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : 0 < j)
    exact (allocKernelH_pos (div_pos hj_pos hT0)).le
  have hsum_H := hsum_shift.trans (sum_Icc_allocKernelH_le hs hT0 (by omega : 2 ≤ M) hN.le)
  have hI_pos := Iconst_pos hs
  have hmul_sqrt : (√T)⁻¹ * T = √T := by
    rw [inv_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hT0.le]
  calc |∑ k ∈ Finset.Ioc M N,
          ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (f ((k : ℝ) / T) - f (t / T)) / Real.log t|
      ≤ ∑ k ∈ Finset.Ioc M N,
          |∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (f ((k : ℝ) / T) - f (t / T)) / Real.log t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc M N, D * (2 * (√T)⁻¹ * allocKernelH s (((k - 1 : ℕ) : ℝ) / T)) :=
        Finset.sum_le_sum hterm_le
    _ = (2 * D * (√T)⁻¹) * ∑ k ∈ Finset.Ioc M N, allocKernelH s (((k - 1 : ℕ) : ℝ) / T) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (2 * D * (√T)⁻¹) * (Iconst s * T) := mul_le_mul_of_nonneg_left hsum_H (by positivity)
    _ = (2 * D * Iconst s) * √T := by
        calc (2 * D * (√T)⁻¹) * (Iconst s * T) = (2 * D * Iconst s) * ((√T)⁻¹ * T) := by ring
          _ = (2 * D * Iconst s) * √T := by rw [hmul_sqrt]
    _ ≤ (2 * D * Iconst s) * (216 * T / (Real.log T) ^ 3) :=
        mul_le_mul_of_nonneg_left (sqrt_le_mul_div_log_cube hT) (by positivity)
    _ = (432 * D * Iconst s) * T / (Real.log T) ^ 3 := by ring

private lemma abs_sum_pnt_by_parts_le {s T A B D C_pnt : ℝ} {f f' : ℝ → ℝ}
    (hs : 1 < s) (hT : 16 ≤ T) (hf : KernelSpec s f f')
    (hA : 0 < A) (hsmall : ∀ {v : ℝ}, 0 < v → v ≤ 1 → f v ≤ A * (1 + |Real.log v|))
    (_hB : 0 < B) (hlarge : ∀ {v : ℝ}, 1 ≤ v → f v ≤ B * v ^ (-s))
    (hD_pos : 0 < D) (hD : ∀ {v : ℝ}, 0 < v → |f' v| ≤ D * (v⁻¹ * allocKernelH s v))
    (hC_pnt : 0 < C_pnt)
    (hpnt : ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C_pnt * x / (Real.log x) ^ 3)
    {N : ℕ} (hN_M : ⌊√T⌋₊ < N) (hN_T : ⌊T⌋₊ < N) :
    |∑ k ∈ Finset.Ioc ⌊√T⌋₊ N,
        ((if k.Prime then (1 : ℝ) else 0) -
          ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (Real.log t)⁻¹) * f ((k : ℝ) / T)| ≤
      (8192 * C_pnt * A + 8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 +
        C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) := by
  set M : ℕ := ⌊√T⌋₊
  let E : ℕ → ℝ := fun n ↦ (n.primeCounting : ℝ) - TauCeti.Real.logIntegral (n : ℝ)
  have hT0 : 0 < T := by linarith
  have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr hT0
  have hsqrt_ge4 : 4 ≤ √T := four_le_sqrt_of_sixteen_le' hT
  have hM_ge4 : 4 ≤ M := Nat.le_floor (by exact_mod_cast hsqrt_ge4)
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hE_bd : ∀ n : ℕ, 2 ≤ n → |E n| ≤ C_pnt * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := fun n hn ↦ by
    simpa [E, Nat.floor_natCast] using hpnt (n : ℝ) (by exact_mod_cast hn)
  have hrewrite : ∑ k ∈ Finset.Ioc M N,
      ((if k.Prime then (1 : ℝ) else 0) -
        ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (Real.log t)⁻¹) * f ((k : ℝ) / T) =
      ∑ k ∈ Finset.Ioc M N, (E k - E (k - 1)) * f ((k : ℝ) / T) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ge5 : 5 ≤ k := by simp only [Finset.mem_Ioc] at hk; omega
    have hpc := primeCounting_sub_eq_sum_Ioc (k - 1) k (by omega)
    have hioc : Finset.Ioc (k - 1) k = {k} := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hioc, Finset.sum_singleton] at hpc
    have hli := logIntegral_sub_eq_integral (a := ((k - 1 : ℕ) : ℝ)) (b := (k : ℝ))
      (by exact_mod_cast (by omega : 2 ≤ k - 1)) (by exact_mod_cast (by omega : 2 ≤ k))
    congr 1; dsimp only [E]; linarith
  rw [hrewrite, sum_Ioc_by_parts E (fun k ↦ f ((k : ℝ) / T)) hN_M]
  have hEN_bd : |E N * f ((N : ℝ) / T)| ≤ C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) := by
    have hN_gt_T : T < (N : ℝ) :=
      (Nat.lt_floor_add_one T).trans_le (by exact_mod_cast (by omega : ⌊T⌋₊ + 1 ≤ N))
    have hN_pos : (0 : ℝ) < (N : ℝ) := hT0.trans hN_gt_T
    have hEN : |E N| ≤ C_pnt * (N : ℝ) :=
      (hE_bd N (by omega)).trans
        (div_le_self (by positivity) (one_le_pow₀ (one_le_log_of_four_le' (by linarith))))
    have hfN : |f ((N : ℝ) / T)| ≤ B * T ^ s * (N : ℝ) ^ (-s) := by
      rw [abs_of_nonneg (hf.nonneg (div_pos hN_pos hT0))]
      have hlg := hlarge ((one_le_div hT0).mpr hN_gt_T.le)
      rw [Real.rpow_neg (div_nonneg hN_pos.le hT0.le), Real.div_rpow hN_pos.le hT0.le,
        inv_div] at hlg
      calc f ((N : ℝ) / T) ≤ B * (T ^ s / (N : ℝ) ^ s) := hlg
        _ = B * T ^ s * ((N : ℝ) ^ s)⁻¹ := by ring
        _ = B * T ^ s * (N : ℝ) ^ (-s) := by rw [Real.rpow_neg hN_pos.le]
    rw [abs_mul]
    calc |E N| * |f ((N : ℝ) / T)|
        ≤ (C_pnt * (N : ℝ)) * (B * T ^ s * (N : ℝ) ^ (-s)) :=
          mul_le_mul hEN hfN (abs_nonneg _) (by positivity)
      _ = C_pnt * B * T ^ s * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-s)) := by rw [Real.rpow_one]; ring
      _ = C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) := by rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  have hEM_bd :
      |E M * f (((M + 1 : ℕ) : ℝ) / T)| ≤ (8192 * C_pnt * A) * T / (Real.log T) ^ 3 := by
    have hM_le_sqrt : (M : ℝ) ≤ √T := Nat.floor_le hsqrt_pos.le
    have hM_ge4_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
    have hEM : |E M| ≤ C_pnt * √T :=
      ((hE_bd M (by omega)).trans
        (div_le_self (by positivity) (one_le_pow₀ (one_le_log_of_four_le' hM_ge4_r)))).trans
        (mul_le_mul_of_nonneg_left hM_le_sqrt hC_pnt.le)
    have hM1_le_T : ((M + 1 : ℕ) : ℝ) ≤ T := by
      push_cast; nlinarith [Real.mul_self_sqrt hT0.le]
    have hfM1 : |f (((M + 1 : ℕ) : ℝ) / T)| ≤ 2 * A * Real.log T := by
      have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1)
      rw [abs_of_nonneg (hf.nonneg (div_pos hpos hT0))]
      exact kernel_le_two_mul_log_of_mem_Icc hT hA hsmall
        (by exact_mod_cast (by omega : 1 ≤ M + 1)) hM1_le_T
    rw [abs_mul]
    calc |E M| * |f (((M + 1 : ℕ) : ℝ) / T)|
        ≤ (C_pnt * √T) * (2 * A * Real.log T) := mul_le_mul hEM hfM1 (abs_nonneg _) (by positivity)
      _ = (2 * C_pnt * A) * (√T * Real.log T) := by ring
      _ ≤ (2 * C_pnt * A) * (4096 * T / (Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left (sqrt_mul_log_le_mul_div_log_cube hT) (by positivity)
      _ = (8192 * C_pnt * A) * T / (Real.log T) ^ 3 := by ring
  have hsum_bd :
      |∑ k ∈ Finset.Ioc M (N - 1), E k * (f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T))| ≤
        (8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 := by
    have hterm : ∀ k ∈ Finset.Ioc M (N - 1),
        |E k * (f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T))| ≤
          (8 * C_pnt * D / (Real.log T) ^ 3) * allocKernelH s ((k : ℝ) / T) := by
      intro k hk
      have hk_gt_M : M + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
      have hk_gt_sqrt : √T < (k : ℝ) :=
        (Nat.lt_floor_add_one √T).trans_le (by exact_mod_cast hk_gt_M)
      have hk_pos : (0 : ℝ) < (k : ℝ) := hsqrt_pos.trans hk_gt_sqrt
      have hlogk_ge : Real.log T / 2 ≤ Real.log (k : ℝ) := by
        rw [← Real.log_sqrt hT0.le]; exact Real.log_le_log hsqrt_pos hk_gt_sqrt.le
      have hlogk_cube : (Real.log T) ^ 3 / 8 ≤ (Real.log (k : ℝ)) ^ 3 := by
        linarith [pow_le_pow_left₀ (by positivity) hlogk_ge 3,
          show (Real.log T / 2) ^ 3 = (Real.log T) ^ 3 / 8 by ring]
      have hEk : |E k| ≤ 8 * C_pnt * (k : ℝ) / (Real.log T) ^ 3 := by
        calc |E k| ≤ C_pnt * (k : ℝ) / (Real.log (k : ℝ)) ^ 3 := hE_bd k (by omega)
          _ ≤ C_pnt * (k : ℝ) / ((Real.log T) ^ 3 / 8) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlogk_cube
          _ = 8 * C_pnt * (k : ℝ) / (Real.log T) ^ 3 := by ring
      have hdf : |f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T)| ≤
          D * ((k : ℝ)⁻¹ * allocKernelH s ((k : ℝ) / T)) := by
        rw [abs_sub_comm]
        exact abs_sub_le_mul_of_deriv_bound hs hT0 hf hD hk_pos
          (by exact_mod_cast (by omega : k ≤ k + 1)) (by push_cast; linarith)
      rw [abs_mul]
      calc |E k| * |f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T)|
          ≤ (8 * C_pnt * (k : ℝ) / (Real.log T) ^ 3) *
              (D * ((k : ℝ)⁻¹ * allocKernelH s ((k : ℝ) / T))) :=
            mul_le_mul hEk hdf (abs_nonneg _) (by positivity)
        _ = (8 * C_pnt * D / (Real.log T) ^ 3) * allocKernelH s ((k : ℝ) / T) := by
            field_simp [hk_pos.ne', hlogT_pos.ne']
    have hsub_icc : Finset.Ioc M (N - 1) ⊆ Finset.Icc M N := fun k hk ↦ by
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢; omega
    have hsum_H : ∑ k ∈ Finset.Ioc M (N - 1), allocKernelH s ((k : ℝ) / T) ≤ Iconst s * T := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun j hj _ ↦ ?_).trans
        (sum_Icc_allocKernelH_le hs hT0 (by omega : 2 ≤ M) hN_M.le)
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        simp only [Finset.mem_Icc] at hj; exact_mod_cast (by omega : 0 < j)
      exact (allocKernelH_pos (div_pos hj_pos hT0)).le
    calc |∑ k ∈ Finset.Ioc M (N - 1), E k * (f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T))|
        ≤ ∑ k ∈ Finset.Ioc M (N - 1), |E k * (f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc M (N - 1),
            (8 * C_pnt * D / (Real.log T) ^ 3) * allocKernelH s ((k : ℝ) / T) :=
          Finset.sum_le_sum hterm
      _ = (8 * C_pnt * D / (Real.log T) ^ 3) *
            ∑ k ∈ Finset.Ioc M (N - 1), allocKernelH s ((k : ℝ) / T) := by rw [← Finset.mul_sum]
      _ ≤ (8 * C_pnt * D / (Real.log T) ^ 3) * (Iconst s * T) :=
          mul_le_mul_of_nonneg_left hsum_H (by positivity)
      _ = (8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 := by ring
  have hring : (8192 * C_pnt * A) * T / (Real.log T) ^ 3 +
      (8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 +
      C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) =
      (8192 * C_pnt * A + 8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 +
        C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) := by ring
  linarith [abs_add_le (E N * f ((N : ℝ) / T) - E M * f (((M + 1 : ℕ) : ℝ) / T))
      (∑ k ∈ Finset.Ioc M (N - 1), E k * (f ((k : ℝ) / T) - f (((k + 1 : ℕ) : ℝ) / T))),
    abs_sub (E N * f ((N : ℝ) / T)) (E M * f (((M + 1 : ℕ) : ℝ) / T)),
    hEN_bd, hEM_bd, hsum_bd, hring]

private lemma exists_prime_sum_of_kernelSpec {s : ℝ} {f f' : ℝ → ℝ} (hs : 1 < s)
    (hf : KernelSpec s f f') :
    ∃ T₀ ≥ 2, ∃ C > 0, ∀ {T : ℝ}, T₀ ≤ T →
      |(∑' p : Nat.Primes, f (((p : ℕ) : ℝ) / T)) -
        ((T / Real.log T) * (∫ v in Ioi (0 : ℝ), f v) -
          (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), f v * Real.log v))| ≤
        C * T / (Real.log T) ^ 3 := by
  obtain ⟨A, hA, hsmall⟩ := hf.bound_small
  obtain ⟨B, _, hlarge⟩ := hf.bound_large
  obtain ⟨D, hD_pos, hD⟩ := hf.deriv_bound
  obtain ⟨C_pnt, hC_pnt, hpnt⟩ := exists_abs_primeCounting_sub_logIntegral_le 3
  obtain ⟨T₁, C₁, hT₁_ge16, hC₁, hmain_int⟩ := setIntegral_div_log_main_asymp hf
  have hI_pos := Iconst_pos hs
  set C_ps : ℝ := 16384 * A + 8192 * C_pnt * A + 8 * C_pnt * D * Iconst s + 432 * D * Iconst s
  have hC_ps_pos : 0 < C_ps := by positivity
  refine ⟨T₁, by linarith, C_ps + C₁, by positivity, fun {T} hT_ge ↦ ?_⟩
  have hT16 : 16 ≤ T := hT₁_ge16.trans hT_ge
  have hT0 : 0 < T := by linarith
  have hsqrt_pos : 0 < √T := Real.sqrt_pos.mpr hT0
  have hsqrt_ge4 : 4 ≤ √T := four_le_sqrt_of_sixteen_le' hT16
  set M : ℕ := ⌊√T⌋₊
  have hM_ge4 : 4 ≤ M := Nat.le_floor (by exact_mod_cast hsqrt_ge4)
  have hM_le_sqrt : (M : ℝ) ≤ √T := Nat.floor_le hsqrt_pos.le
  have hsqrt_le_T : √T ≤ T := by nlinarith [Real.mul_self_sqrt hT0.le]
  let g_nat : ℕ → ℝ := fun n ↦ if n.Prime then f ((n : ℝ) / T) else 0
  have hg_sum : Summable g_nat := kernelSpec_summable_nat hs hT0 hf
  have htsum_eq : (∑' p : Nat.Primes, f (((p : ℕ) : ℝ) / T)) = ∑' n : ℕ, g_nat n :=
    Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ f ((n : ℝ) / T))
  have hsmall_primes :
      |∑ n ∈ Finset.range (M + 1), g_nat n| ≤ (8192 * A) * T / (Real.log T) ^ 3 := by
    have hnn : 0 ≤ ∑ n ∈ Finset.range (M + 1), g_nat n := Finset.sum_nonneg fun n _ ↦ by
      dsimp only [g_nat]; split_ifs with hp
      · exact hf.nonneg (div_pos (by exact_mod_cast hp.pos) hT0)
      · exact le_rfl
    rw [abs_of_nonneg hnn]
    have hsplit0 : Finset.range (M + 1) = insert 0 (Finset.Ioc 0 M) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hg0 : g_nat 0 = 0 := by simp [g_nat, Nat.not_prime_zero]
    rw [hsplit0, Finset.sum_insert (by simp [Finset.mem_Ioc]), hg0, zero_add]
    have hterm_sm : ∀ n ∈ Finset.Ioc 0 M, g_nat n ≤ 2 * A * Real.log T := fun n hn ↦ by
      dsimp only [g_nat]; split_ifs with hp
      · have hn_mem := Finset.mem_Ioc.mp hn
        exact kernel_le_two_mul_log_of_mem_Icc hT16 hA hsmall (by exact_mod_cast hn_mem.1)
          ((Nat.cast_le.mpr hn_mem.2).trans (hM_le_sqrt.trans hsqrt_le_T))
      · positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
    calc ∑ n ∈ Finset.Ioc 0 M, g_nat n
        ≤ ∑ _n ∈ Finset.Ioc 0 M, (2 * A * Real.log T) := Finset.sum_le_sum hterm_sm
      _ = (M : ℝ) * (2 * A * Real.log T) := by simp [Nat.card_Ioc]
      _ ≤ √T * (2 * A * Real.log T) :=
          mul_le_mul_of_nonneg_right hM_le_sqrt
            (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)])
      _ = (2 * A) * (√T * Real.log T) := by ring
      _ ≤ (2 * A) * (4096 * T / (Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left (sqrt_mul_log_le_mul_div_log_cube hT16) (by positivity)
      _ = (8192 * A) * T / (Real.log T) ^ 3 := by ring
  have hfrac_int :
      |∫ x in (M : ℝ)..(√T), f (x / T) / Real.log x| ≤ (8192 * A) * T / (Real.log T) ^ 3 := by
    have hbd : ‖∫ x in (M : ℝ)..(√T), f (x / T) / Real.log x‖ ≤
        (2 * A * Real.log T) * |√T - (M : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Set.uIoc_of_le hM_le_sqrt] at hx
      have hM_ge4_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
      have hx_pos : 0 < x := by linarith [hx.1]
      have hlogx_ge1 : 1 ≤ Real.log x := one_le_log_of_four_le' (by linarith [hx.1])
      have hfx_nn : 0 ≤ f (x / T) := hf.nonneg (div_pos hx_pos hT0)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hfx_nn,
        abs_of_pos (zero_lt_one.trans_le hlogx_ge1)]
      exact (div_le_self hfx_nn hlogx_ge1).trans
        (kernel_le_two_mul_log_of_mem_Icc hT16 hA hsmall (by linarith [hx.1])
          (hx.2.trans hsqrt_le_T))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hM_le_sqrt)] at hbd
    have hlen_le_sqrt : √T - (M : ℝ) ≤ √T := by
      linarith [Nat.lt_floor_add_one √T, hsqrt_ge4]
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    calc |∫ x in (M : ℝ)..(√T), f (x / T) / Real.log x|
        ≤ (2 * A * Real.log T) * √T :=
          hbd.trans (mul_le_mul_of_nonneg_left hlen_le_sqrt (by positivity))
      _ = (2 * A) * (√T * Real.log T) := by ring
      _ ≤ (2 * A) * (4096 * T / (Real.log T) ^ 3) :=
          mul_le_mul_of_nonneg_left (sqrt_mul_log_le_mul_div_log_cube hT16) (by positivity)
      _ = (8192 * A) * T / (Real.log T) ^ 3 := by ring
  have hcont_f_log : ContinuousOn (fun x : ℝ ↦ f (x / T) / Real.log x) (Ici 2) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ (Real.log_pos (by linarith [mem_Ici.mp hx])).ne'
    · intro x hx
      have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
      exact (ContinuousAt.comp (g := f) (f := fun y : ℝ ↦ y / T)
        (hf.hasDeriv (div_pos hx0 hT0)).continuousAt
        (continuousAt_id.div_const T)).continuousWithinAt
    · exact Real.continuousOn_log.mono fun x hx ↦
        mem_compl_singleton_iff.mpr (by linarith [mem_Ici.mp hx])
  have hint_main_Ioi : IntegrableOn (fun x : ℝ ↦ f (x / T) / Real.log x) (Ioi (√T)) := by
    refine ((integrableOn_div_Ioi hf.int_f hT0).mono_set (Ioi_subset_Ioi hsqrt_pos.le)).mono'
      ((hcont_f_log.mono fun x hx ↦ mem_Ici.mpr (by linarith [mem_Ioi.mp hx])).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : √T < x := hx
    have hx0 : 0 < x := hsqrt_pos.trans hx_gt
    have hlogx_ge1 : 1 ≤ Real.log x := one_le_log_of_four_le' (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hf.nonneg (div_pos hx0 hT0)),
      abs_of_pos (zero_lt_one.trans_le hlogx_ge1)]
    exact div_le_self (hf.nonneg (div_pos hx0 hT0)) hlogx_ge1
  have hfin_N : ∀ N : ℕ, max (M + 1) (⌊T⌋₊ + 1) ≤ N →
      |(∑ n ∈ Finset.range (N + 1), g_nat n) - ∫ x in (√T)..(N : ℝ), f (x / T) / Real.log x| ≤
        C_ps * T / (Real.log T) ^ 3 + C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) := by
    intro N hN
    have hN_M : M < N := by omega
    have hN_T : ⌊T⌋₊ < N := by omega
    have hsum_split : ∑ n ∈ Finset.range (N + 1), g_nat n =
        (∑ n ∈ Finset.range (M + 1), g_nat n) + ∑ k ∈ Finset.Ioc M N, g_nat k := by
      have hu : Finset.range (N + 1) = Finset.range (M + 1) ∪ Finset.Ioc M N := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      have hd : Disjoint (Finset.range (M + 1)) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2; simp only [Finset.mem_range, Finset.mem_Ioc] at hn1 hn2; omega
      rw [hu, Finset.sum_union hd]
    have hint_split : ∫ x in (√T)..(N : ℝ), f (x / T) / Real.log x =
        (∑ k ∈ Finset.Ioc M N, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), f (t / T) / Real.log t) -
          ∫ x in (M : ℝ)..(√T), f (x / T) / Real.log x := by
      have hMN_int : ∫ x in (M : ℝ)..(N : ℝ), f (x / T) / Real.log x =
          (∫ x in (M : ℝ)..(√T), f (x / T) / Real.log x) +
            ∫ x in (√T)..(N : ℝ), f (x / T) / Real.log x := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact (hcont_f_log.mono fun x hx ↦ by
            rw [Set.uIcc_of_le hM_le_sqrt] at hx
            have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
            exact mem_Ici.mpr (by linarith [hx.1])).intervalIntegrable
        · have hsqrt_le_N : √T ≤ (N : ℝ) :=
            (Nat.lt_floor_add_one √T).le.trans (by exact_mod_cast hN_M)
          exact (hcont_f_log.mono fun x hx ↦ by
            rw [Set.uIcc_of_le hsqrt_le_N] at hx
            exact mem_Ici.mpr (by linarith [hx.1])).intervalIntegrable
      have hgrid := sum_Ioc_intervalIntegral_eq (g := fun t : ℝ ↦ f (t / T) / Real.log t) hN_M.le
        fun k hk ↦ by
          have hk_ge5 : 5 ≤ k := by simp only [Finset.mem_Ioc] at hk; omega
          have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
          exact (hcont_f_log.mono fun x hx ↦ by
            rw [Set.uIcc_of_le hle] at hx
            have : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
            exact mem_Ici.mpr (by linarith [hx.1])).intervalIntegrable
      linarith
    set S₁ : ℝ := ∑ k ∈ Finset.Ioc M N,
      ((if k.Prime then (1 : ℝ) else 0) -
        ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (Real.log t)⁻¹) * f ((k : ℝ) / T)
    set S₂ : ℝ := ∑ k ∈ Finset.Ioc M N,
      ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (f ((k : ℝ) / T) - f (t / T)) / Real.log t
    have htail_diff : (∑ k ∈ Finset.Ioc M N, g_nat k) -
        (∑ k ∈ Finset.Ioc M N, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), f (t / T) / Real.log t) =
        S₁ + S₂ := by
      dsimp only [S₁, S₂]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge5 : 5 ≤ k := by simp only [Finset.mem_Ioc] at hk; omega
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
      have hkm1_ge4 : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
      have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume
          ((k - 1 : ℕ) : ℝ) (k : ℝ) := intervalIntegrable_inv_log (by linarith) (by linarith)
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ f (t / T) / Real.log t) volume
          ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
        (hcont_f_log.mono fun x hx ↦ by
          rw [Set.uIcc_of_le hle] at hx
          exact mem_Ici.mpr (by linarith [hx.1])).intervalIntegrable
      have hint_diff :
          ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (f ((k : ℝ) / T) - f (t / T)) / Real.log t =
            (∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (Real.log t)⁻¹) * f ((k : ℝ) / T) -
              ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), f (t / T) / Real.log t := by
        have hcongr : (fun t : ℝ ↦ (f ((k : ℝ) / T) - f (t / T)) / Real.log t) =
            fun t : ℝ ↦ (Real.log t)⁻¹ * f ((k : ℝ) / T) - f (t / T) / Real.log t := by
          ext t; ring
        rw [hcongr, intervalIntegral.integral_sub (hint1.mul_const _) hint2,
          intervalIntegral.integral_mul_const]
      rw [hint_diff]; dsimp only [g_nat]; split_ifs <;> ring
    set S₀ : ℝ := ∑ n ∈ Finset.range (M + 1), g_nat n
    set I₀ : ℝ := ∫ x in (M : ℝ)..(√T), f (x / T) / Real.log x
    have halg : (∑ n ∈ Finset.range (N + 1), g_nat n) -
        ∫ x in (√T)..(N : ℝ), f (x / T) / Real.log x = S₀ + I₀ + S₁ + S₂ := by
      linarith [hsum_split, hint_split, htail_diff]
    have hS1 : |S₁| ≤ (8192 * C_pnt * A + 8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 +
        C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) :=
      abs_sum_pnt_by_parts_le hs hT16 hf hA hsmall ‹0 < B› hlarge hD_pos hD hC_pnt hpnt hN_M hN_T
    have hS2 : |S₂| ≤ (432 * D * Iconst s) * T / (Real.log T) ^ 3 :=
      abs_sum_unit_discretization_le hs hT16 hf hD_pos hD hN_M
    have hring : (8192 * A) * T / (Real.log T) ^ 3 + (8192 * A) * T / (Real.log T) ^ 3 +
        ((8192 * C_pnt * A + 8 * C_pnt * D * Iconst s) * T / (Real.log T) ^ 3 +
          C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s)) +
        (432 * D * Iconst s) * T / (Real.log T) ^ 3 =
        C_ps * T / (Real.log T) ^ 3 + C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s) := by
      dsimp only [C_ps]; ring
    rw [halg]
    linarith [abs_add_le (S₀ + I₀ + S₁) S₂, abs_add_le (S₀ + I₀) S₁, abs_add_le S₀ I₀,
      hsmall_primes, hfrac_int, hS1, hS2, hring]
  have htend_sum :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), g_nat n) atTop (𝓝 (∑' n : ℕ, g_nat n)) :=
    hg_sum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ x in (√T)..(N : ℝ), f (x / T) / Real.log x) atTop
      (𝓝 (∫ x in Ioi (√T), f (x / T) / Real.log x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (√T) hint_main_Ioi
      tendsto_natCast_atTop_atTop
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ C_ps * T / (Real.log T) ^ 3 + C_pnt * B * T ^ s * (N : ℝ) ^ (1 - s)) atTop
      (𝓝 (C_ps * T / (Real.log T) ^ 3)) := by
    have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - s)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s - 1)).comp
        tendsto_natCast_atTop_atTop).congr fun N ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    simpa using tendsto_const_nhds.add (hrpow.const_mul (C_pnt * B * T ^ s))
  have hps_lim : |(∑' n : ℕ, g_nat n) - ∫ x in Ioi (√T), f (x / T) / Real.log x| ≤
      C_ps * T / (Real.log T) ^ 3 :=
    le_of_tendsto_of_tendsto (htend_sum.sub htend_int).abs htend_rhs
      (eventually_atTop.mpr ⟨max (M + 1) (⌊T⌋₊ + 1), hfin_N⟩)
  have hmain := hmain_int hT_ge
  rw [htsum_eq]
  have hsplit_abs : |(∑' n : ℕ, g_nat n) -
      ((T / Real.log T) * (∫ v in Ioi (0 : ℝ), f v) -
        (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), f v * Real.log v))| =
      |((∑' n : ℕ, g_nat n) - ∫ x in Ioi (√T), f (x / T) / Real.log x) +
        ((∫ x in Ioi (√T), f (x / T) / Real.log x) -
          ((T / Real.log T) * (∫ v in Ioi (0 : ℝ), f v) -
            (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), f v * Real.log v)))| := by
    congr 1; ring
  rw [hsplit_abs]
  exact (abs_add_le _ _).trans ((add_le_add hps_lim hmain).trans_eq (by ring))

/-- Two-term prime-sum asymptotic expansion: for `1 < s` and
`f ∈ {allocKernelH s, allocKernelG s}`,
`∑_p f(p / T) = (T / log T) ∫_0^∞ f(v) dv - (T / (log T)^2) ∫_0^∞ f(v) log v dv`
`+ O_s(T / (log T)^3)`. -/
theorem exists_prime_sum_allocKernel_asymp {s : ℝ} (hs : 1 < s) {f : ℝ → ℝ}
    (hf : f = allocKernelH s ∨ f = allocKernelG s) :
    ∃ T₀ ≥ 2, ∃ C > 0, ∀ {T : ℝ}, T₀ ≤ T →
      |(∑' p : Nat.Primes, f (((p : ℕ) : ℝ) / T)) -
        ((T / Real.log T) * (∫ v in Ioi (0 : ℝ), f v) -
          (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), f v * Real.log v))| ≤
        C * T / (Real.log T) ^ 3 := by
  rcases hf with rfl | rfl
  · exact exists_prime_sum_of_kernelSpec hs (kernelSpec_allocKernelH hs)
  · exact exists_prime_sum_of_kernelSpec hs (kernelSpec_allocKernelG hs)

/-- Two-term asymptotic expansion for the mean-allocation all-prime sum: for `1 < s`,
`∑_p T^s / (p^s + T^s) = (I_s T / log T) (1 + b_s / log T) + O_s(T / (log T)^3)`. -/
theorem exists_prime_sum_allocKernelH_asymp {s : ℝ} (hs : 1 < s) :
    ∃ T₀ ≥ 2, ∃ C > 0, ∀ {T : ℝ}, T₀ ≤ T →
      |(∑' p : Nat.Primes, T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s)) -
        ((Iconst s * T / Real.log T) * (1 + bconst s / Real.log T))| ≤
        C * T / (Real.log T) ^ 3 := by
  obtain ⟨T₀, hT₀, C, hC, hasymp⟩ := exists_prime_sum_allocKernel_asymp hs (Or.inl rfl)
  refine ⟨T₀, hT₀, C, hC, fun {T} hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_ne : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
  have htsum : (∑' p : Nat.Primes, allocKernelH s (((p : ℕ) : ℝ) / T)) =
      ∑' p : Nat.Primes, T ^ s / (((p : ℕ) : ℝ) ^ s + T ^ s) :=
    tsum_congr fun p ↦ allocKernelH_div_eq hT_pos (by exact_mod_cast p.prop.pos)
  have hmain : (T / Real.log T) * (∫ v in Ioi (0 : ℝ), allocKernelH s v) -
      (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), allocKernelH s v * Real.log v) =
      (Iconst s * T / Real.log T) * (1 + bconst s / Real.log T) := by
    rw [setIntegral_allocKernelH hs, setIntegral_allocKernelH_mul_log hs]
    field_simp [hlogT_ne]; ring
  have h := hasymp hT
  rwa [htsum, hmain] at h

/-- Two-term asymptotic expansion for the log-partition all-prime sum: for `1 < s`,
`∑_p log(1 + (T / p)^s) = (s I_s T / log T) (1 + (1 + b_s) / log T) + O_s(T / (log T)^3)`. -/
theorem exists_prime_sum_allocKernelG_asymp {s : ℝ} (hs : 1 < s) :
    ∃ T₀ ≥ 2, ∃ C > 0, ∀ {T : ℝ}, T₀ ≤ T →
      |(∑' p : Nat.Primes, Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s)) -
        ((s * Iconst s * T / Real.log T) * (1 + (1 + bconst s) / Real.log T))| ≤
        C * T / (Real.log T) ^ 3 := by
  obtain ⟨T₀, hT₀, C, hC, hasymp⟩ := exists_prime_sum_allocKernel_asymp hs (Or.inr rfl)
  refine ⟨T₀, hT₀, C, hC, fun {T} hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_ne : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
  have htsum : (∑' p : Nat.Primes, allocKernelG s (((p : ℕ) : ℝ) / T)) =
      ∑' p : Nat.Primes, Real.log (1 + (T / ((p : ℕ) : ℝ)) ^ s) :=
    tsum_congr fun p ↦ allocKernelG_div_eq hT_pos (by exact_mod_cast p.prop.pos)
  have hmain : (T / Real.log T) * (∫ v in Ioi (0 : ℝ), allocKernelG s v) -
      (T / (Real.log T) ^ 2) * (∫ v in Ioi (0 : ℝ), allocKernelG s v * Real.log v) =
      (s * Iconst s * T / Real.log T) * (1 + (1 + bconst s) / Real.log T) := by
    rw [setIntegral_allocKernelG hs, setIntegral_allocKernelG_mul_log hs]
    field_simp [hlogT_ne]; ring
  have h := hasymp hT
  rwa [htsum, hmain] at h

end PrimeSums

end Papers.arxiv_2609_25457
