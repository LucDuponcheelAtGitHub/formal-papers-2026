module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12786.MemoryWellPosedness

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to the Exponential Decay-Rate Formula in `Theorem 3.3`

This module disproves the second sentence of `Theorem 3.3`
(`Suspension-Bridge-Cattaneo-Heat3.tex:1133`, proof `L1525`, `arXiv:2606.12786v2`), which asserts
that the viscoelastic suspension bridge semigroup $\{e^{t\mathcal{A}_2}\}_{t \ge 0}$ satisfies a
uniform exponential decay estimate with decay rate
$\beta = \min\{\gamma, \sigma, \kappa_1/2\} / C$ for a constant $C > 0$ independent of the memory
kernel $g$ (and in particular of its decay rate $\kappa_1 > 0$).

On the unit equal-wave-speed bridge parameters `BridgeParameters.unitEqualSpeeds` ($L = \pi$,
all positive constants equal to $1$, $m = 1$) and the family of strictly positive exponential
memory kernels
$$g_k(s) = \frac{3}{4} k^4 e^{-k^4 s}, \qquad \kappa_1 = k^4, \qquad
b_0 = \frac{3}{4} > 0, \qquad \tilde{b} = \frac{1}{4} > 0 \qquad (k \ge 100),$$
we have $\min\{\gamma, \sigma, \kappa_1/2\} = 1$ independently of $k$. By an explicit
minimum-modulus root localization on the complex disk $|z - i k / 2| < 2 / k$, the $k$-th
Fourier-mode characteristic polynomial possesses a root $z_k$ with $\mathrm{Re}(z_k) > -2 / k$
and an explicit nonzero eigenstate $U_k \in \mathcal{D}(\mathcal{A}_2)$ satisfying
$\mathcal{A}_2 U_k = z_k U_k$. Hence $z_k \in \sigma(\mathcal{A}_2)$, so any exponential growth
bound $\|e^{t\mathcal{A}_2}\| \le \alpha e^{-\omega t}$ forces $\omega \le -\mathrm{Re}(z_k) < 2/k$.
Taking $k$ sufficiently large rules out any kernel-independent $C > 0$ with decay rate
$\min\{\gamma, \sigma, \kappa_1/2\} / C$.

All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `counterexample_exponentialStability_rate_formula_unitEqualSpeeds`
- `counterexample_exponentialStability_rate_formula`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Theorem 3.3`, sentence 2 (L1133, proof L1525):
    `counterexample_exponentialStability_rate_formula_unitEqualSpeeds`,
    `counterexample_exponentialStability_rate_formula`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad H1ZeroSpace MemoryPhaseSpace

/-! ### 1. Local Minimum Modulus Root Existence for Complex Polynomials -/

section MinModulusRoot

private lemma exists_root_in_ball_of_norm_lt_sphere (P : Polynomial ℂ) (z₀ : ℂ) {r : ℝ}
    (hr : 0 < r) (hsphere : ∀ z : ℂ, ‖z - z₀‖ = r → ‖P.eval z₀‖ < ‖P.eval z‖) :
    ∃ z : ℂ, ‖z - z₀‖ < r ∧ P.eval z = 0 := by
  have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  have hne : (Metric.closedBall z₀ r).Nonempty := Metric.nonempty_closedBall.mpr hr.le
  obtain ⟨zs, hzs_mem, hzs_min⟩ := hcomp.exists_isMinOn hne P.continuous.norm.continuousOn
  have hzs_le : ‖zs - z₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hzs_mem
  have hzs_le_z0 : ‖P.eval zs‖ ≤ ‖P.eval z₀‖ :=
    hzs_min (Metric.mem_closedBall_self hr.le)
  have hzs_lt : ‖zs - z₀‖ < r :=
    lt_of_le_of_ne hzs_le fun heq ↦ (hsphere zs heq).not_ge hzs_le_z0
  refine ⟨zs, hzs_lt, ?_⟩
  by_contra hPzs_ne
  let Q : Polynomial ℂ := P.comp (Polynomial.X + Polynomial.C zs)
  have hQ_eval : ∀ h : ℂ, Q.eval h = P.eval (zs + h) := fun h ↦ by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      add_comm]
  have hQ0 : Q.coeff 0 = P.eval zs := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ_eval, add_zero]
  have hQ_nonconst : ∃ n : ℕ, 1 ≤ n ∧ Q.coeff n ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hconst : ∀ h : ℂ, Q.eval h = Q.coeff 0 := fun h ↦ by
      rw [Polynomial.eval_eq_sum_range]
      have h0 : 0 ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      rw [← Finset.add_sum_erase _ _ h0, pow_zero, mul_one]
      have hrest : ∑ x ∈ (Finset.range (Q.natDegree + 1)).erase 0, Q.coeff x * h ^ x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hnone x (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hx)), zero_mul]
      rw [hrest, add_zero]
    have hzr : ‖(z₀ + (r : ℂ)) - z₀‖ = r := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have heq1 : P.eval (z₀ + (r : ℂ)) = P.eval z₀ := by
      have h1 := hconst (z₀ + (r : ℂ) - zs)
      have h2 := hconst (z₀ - zs)
      rw [hQ_eval, add_sub_cancel] at h1 h2
      exact h1.trans h2.symm
    have hlt := hsphere (z₀ + (r : ℂ)) hzr
    rw [heq1] at hlt
    exact lt_irrefl _ hlt
  classical
  let m : ℕ := Nat.find hQ_nonconst
  have hm_spec : 1 ≤ m ∧ Q.coeff m ≠ 0 := Nat.find_spec hQ_nonconst
  have hm_pos : 0 < m := hm_spec.1
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_le_deg : m ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hm_spec.2
  have hQ_split : ∀ h : ℂ, Q.eval h = Q.coeff 0 + Q.coeff m * h ^ m +
      ∑ j ∈ (Finset.range (Q.natDegree + 1)).filter (fun j ↦ m < j), Q.coeff j * h ^ j := by
    intro h
    rw [Polynomial.eval_eq_sum_range]
    have h0_mem : 0 ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hm_mem : m ∈ (Finset.range (Q.natDegree + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_deg)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, pow_zero, mul_one,
      ← Finset.add_sum_erase _ _ hm_mem, ← add_assoc]
    congr 1
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨hj.2.ne',
        Finset.mem_erase.mpr ⟨(hm_pos.trans hj.2).ne', hj.1⟩⟩
    · intro j hj hjnot
      rw [Finset.mem_erase] at hj
      rcases hj with ⟨hj_ne_m, hj'⟩
      rw [Finset.mem_erase] at hj'
      rcases hj' with ⟨hj_ne_0, hj_rng⟩
      have hj_lt_m : j < m := by
        by_contra hge
        push Not at hge
        exact hjnot (Finset.mem_filter.mpr ⟨hj_rng, lt_of_le_of_ne hge (Ne.symm hj_ne_m)⟩)
      have hj_zero : Q.coeff j = 0 := by
        by_contra hne
        exact (Nat.find_min hQ_nonconst hj_lt_m) ⟨Nat.pos_of_ne_zero hj_ne_0, hne⟩
      rw [hj_zero, zero_mul]
  let a : ℂ := Q.coeff 0
  let b : ℂ := Q.coeff m
  have ha_ne : a ≠ 0 := by dsimp only [a]; rw [hQ0]; exact hPzs_ne
  have hb_ne : b ≠ 0 := hm_spec.2
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  let w : ℂ := -(a / (‖a‖ : ℂ)) / (b / (‖b‖ : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self ha_pos.ne', div_self hb_pos.ne', div_one]
  let u : ℂ := Complex.exp (((Complex.arg w / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_pow : u ^ m = w := by
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (((Complex.arg w / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Complex.arg w : ℂ) * Complex.I := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
      push_cast; field_simp [hmC]
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  have hbu : b * u ^ m = -((‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
    rw [hu_pow]
    have haC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hbC : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    dsimp only [w]; push_cast; field_simp [haC, hbC, hb_ne]
  let S_tail : Finset ℕ := (Finset.range (Q.natDegree + 1)).filter (fun j ↦ m < j)
  let M : ℝ := ∑ j ∈ S_tail, ‖Q.coeff j‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let t : ℝ := min ((r - ‖zs - z₀‖) / 2)
    (min (1 / 2) (min (‖a‖ / (2 * (‖b‖ + 1))) (‖b‖ / (2 * (M + 1)))))
  have ht_pos : 0 < t :=
    lt_min (half_pos (sub_pos.mpr hzs_lt))
      (lt_min (by norm_num) (lt_min (div_pos ha_pos (by positivity))
        (div_pos hb_pos (by positivity))))
  have ht_rad : t < r - ‖zs - z₀‖ :=
    (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hzs_lt))
  have ht_le_one : t ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num)
  have ht_a : t ≤ ‖a‖ / (2 * (‖b‖ + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht_M : t ≤ ‖b‖ / (2 * (M + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have htm_pos : 0 < t ^ m := pow_pos ht_pos m
  have htm_le_t : t ^ m ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht_pos.le ht_le_one hm_spec.1
  have htm_b_le_a : t ^ m * ‖b‖ ≤ ‖a‖ := by
    have h2 : t * (2 * (‖b‖ + 1)) ≤ ‖a‖ := (le_div_iff₀ (by positivity)).mp ht_a
    nlinarith
  have htM_lt : M * t < ‖b‖ / 2 := by
    have h1 : t * (2 * (M + 1)) ≤ ‖b‖ := (le_div_iff₀ (by positivity)).mp ht_M
    nlinarith
  let h : ℂ := (t : ℂ) * u
  have hh_norm : ‖h‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
  have hzh_mem : zs + h ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖zs + h - z₀‖ ≤ ‖zs - z₀‖ + ‖h‖ := by
      simpa only [add_sub_right_comm] using norm_add_le (zs - z₀) h
    linarith [hh_norm, ht_rad]
  have hmain_norm : ‖a + b * h ^ m‖ = ‖a‖ - t ^ m * ‖b‖ := by
    have hrew : a + b * h ^ m = ((1 - t ^ m * ‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
      have hhm : h ^ m = ((t ^ m : ℝ) : ℂ) * u ^ m := by
        simp only [h, mul_pow, Complex.ofReal_pow]
      rw [hhm, ← mul_assoc, mul_comm b, mul_assoc, hbu]
      push_cast; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg ?_]
    · field_simp [ha_pos.ne']
    · rw [sub_nonneg, div_le_one ha_pos]; exact htm_b_le_a
  have htail_norm : ‖∑ j ∈ S_tail, Q.coeff j * h ^ j‖ ≤ M * t * t ^ m := by
    calc ‖∑ j ∈ S_tail, Q.coeff j * h ^ j‖
        ≤ ∑ j ∈ S_tail, ‖Q.coeff j * h ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ S_tail, ‖Q.coeff j‖ * t ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow, hh_norm]
      _ ≤ ∑ j ∈ S_tail, ‖Q.coeff j‖ * t ^ (m + 1) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ht_pos.le ht_le_one (Finset.mem_filter.mp hj).2) (norm_nonneg _)
      _ = M * t ^ (m + 1) := by rw [← Finset.sum_mul]
      _ = M * t * t ^ m := by rw [pow_succ]; ring
  have hQ_lt : ‖P.eval (zs + h)‖ < ‖P.eval zs‖ := by
    rw [← hQ_eval, hQ_split h]
    have htri := norm_add_le (a + b * h ^ m) (∑ j ∈ S_tail, Q.coeff j * h ^ j)
    have hprod_lt : M * t * t ^ m < (‖b‖ / 2) * t ^ m := mul_lt_mul_of_pos_right htM_lt htm_pos
    have hlt1 : ‖a‖ - t ^ m * ‖b‖ + M * t * t ^ m < ‖a‖ := by nlinarith
    have hle2 : ‖a + b * h ^ m + ∑ j ∈ S_tail, Q.coeff j * h ^ j‖ < ‖a‖ :=
      lt_of_le_of_lt (htri.trans (add_le_add hmain_norm.le htail_norm)) hlt1
    simpa only [a, hQ0] using hle2
  exact hQ_lt.not_ge (hzs_min hzh_mem)

end MinModulusRoot

/-! ### 2. Fast Exponential Memory Kernel on `BridgeParameters.unitEqualSpeeds` -/

section FastExpKernel

private abbrev pUnit : BridgeParameters := BridgeParameters.unitEqualSpeeds

private lemma natCast_pow_four_ge {k : ℕ} (hk : 100 ≤ k) : (100000000 : ℝ) ≤ (k : ℝ) ^ 4 := by
  have hkR : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have h2 : (10000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith

private def fastExpKernel (k : ℕ) (hk : 100 ≤ k) : MemoryKernel pUnit where
  g := fun s ↦ ((3 / 4 : ℝ) * (k : ℝ) ^ 4) * Real.exp (-((k : ℝ) ^ 4) * s)
  g' := fun s ↦ -((k : ℝ) ^ 4) * (((3 / 4 : ℝ) * (k : ℝ) ^ 4) * Real.exp (-((k : ℝ) ^ 4) * s))
  κ₁ := (k : ℝ) ^ 4
  hg := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    exact expMemoryKernel_isExponentialMemoryKernel (by positivity) (by positivity)
  hbTilde := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hα : (0 : ℝ) < (3 / 4 : ℝ) * (k : ℝ) ^ 4 := by positivity
    have hκ : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
    rw [integral_Ioi_scaledExpMemoryKernel hα hκ, mul_div_cancel_right₀ (3 / 4 : ℝ) hκ.ne']
    change (0 : ℝ) < (1 : ℝ) - 3 / 4
    norm_num

private lemma fastExpKernel_b₀ (k : ℕ) (hk : 100 ≤ k) :
    (fastExpKernel k hk).b₀ = 3 / 4 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hα : (0 : ℝ) < (3 / 4 : ℝ) * (k : ℝ) ^ 4 := by positivity
  have hκ : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  rw [MemoryKernel.b₀_def]
  change ∫ s in Ioi (0 : ℝ), ((3 / 4 : ℝ) * (k : ℝ) ^ 4) * Real.exp (-((k : ℝ) ^ 4) * s) = 3 / 4
  rw [integral_Ioi_scaledExpMemoryKernel hα hκ, mul_div_cancel_right₀ _ hκ.ne']

private lemma fastExpKernel_b₀_pos (k : ℕ) (hk : 100 ≤ k) :
    0 < (fastExpKernel k hk).b₀ := by
  rw [fastExpKernel_b₀]; norm_num

private lemma fastExpKernel_bTilde (k : ℕ) (hk : 100 ≤ k) :
    (fastExpKernel k hk).bTilde = 1 / 4 := by
  rw [MemoryKernel.bTilde_def, fastExpKernel_b₀]
  change (1 : ℝ) - 3 / 4 = 1 / 4
  norm_num

private lemma fastExpKernel_min_rate (k : ℕ) (hk : 100 ≤ k) :
    min pUnit.γ (min pUnit.σ ((fastExpKernel k hk).κ₁ / 2)) = 1 := by
  change min (1 : ℝ) (min (1 : ℝ) ((k : ℝ) ^ 4 / 2)) = 1
  have hge : (1 : ℝ) ≤ (k : ℝ) ^ 4 / 2 := by linarith [natCast_pow_four_ge hk]
  rw [min_eq_left hge, min_self]

end FastExpKernel

/-! ### 3. Characteristic Polynomial and Disk Root Localization -/

section CharPoly

private lemma norm_sub_leading_ge {u v : ℂ} {c : ℝ} (h : ‖u - v‖ ≤ c) : ‖v‖ - c ≤ ‖u‖ := by
  have h1 : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
    have := norm_sub_le u (u - v)
    rwa [sub_sub_cancel] at this
  linarith

private lemma norm_sub_leading_le {u v : ℂ} {c : ℝ} (h : ‖u - v‖ ≤ c) : ‖u‖ ≤ ‖v‖ + c := by
  have h1 : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
    have := norm_add_le v (u - v)
    rwa [add_sub_cancel] at this
  linarith

private lemma norm_le_norm_add_add (u v : ℂ) : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
  have := norm_sub_le (u + v) v
  rwa [add_sub_cancel_right] at this

private def polyA (k : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ((k : ℂ) ^ 2 + 1)

private def polyB (k : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ((k : ℂ) ^ 2)

private def polyC (k : ℕ) : Polynomial ℂ :=
  Polynomial.X + Polynomial.C ((k : ℂ) ^ 4)

private def polyT (k : ℕ) : Polynomial ℂ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C ((k : ℂ) ^ 2)

private def polyX (k : ℕ) : Polynomial ℂ :=
  (Polynomial.X ^ 2 + 1) * polyA k - 1

private def polyY (k : ℕ) : Polynomial ℂ :=
  (Polynomial.X ^ 2 + Polynomial.C ((1 / 4 : ℂ) * (k : ℂ) ^ 2)) * polyC k +
    Polynomial.C ((3 / 4 : ℂ) * (k : ℂ) ^ 2) * Polynomial.X

private def polyQ (k : ℕ) : Polynomial ℂ :=
  polyX k * polyB k + Polynomial.C ((k : ℂ) ^ 2) * polyA k * polyT k

private def polyP (k : ℕ) : Polynomial ℂ :=
  polyY k * polyQ k + polyX k * polyC k * polyT k

private lemma eval_polyA (k : ℕ) (z : ℂ) :
    (polyA k).eval z = z ^ 2 + z + (k : ℂ) ^ 2 + 1 := by
  simp only [polyA, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma eval_polyB (k : ℕ) (z : ℂ) :
    (polyB k).eval z = z ^ 2 + z + (k : ℂ) ^ 2 := by
  simp only [polyB, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

private lemma eval_polyC (k : ℕ) (z : ℂ) :
    (polyC k).eval z = z + (k : ℂ) ^ 4 := by
  simp only [polyC, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

private lemma eval_polyT (k : ℕ) (z : ℂ) :
    (polyT k).eval z = 2 * z ^ 2 + 2 * z + (k : ℂ) ^ 2 := by
  simp only [polyT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

private lemma eval_polyX (k : ℕ) (z : ℂ) :
    (polyX k).eval z = (z ^ 2 + 1) * (polyA k).eval z - 1 := by
  simp only [polyX, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]

private lemma eval_polyY (k : ℕ) (z : ℂ) :
    (polyY k).eval z =
      (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) * (polyC k).eval z +
        (3 / 4 : ℂ) * (k : ℂ) ^ 2 * z := by
  simp only [polyY, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

private lemma eval_polyQ (k : ℕ) (z : ℂ) :
    (polyQ k).eval z =
      (polyX k).eval z * (polyB k).eval z +
        (k : ℂ) ^ 2 * (polyA k).eval z * (polyT k).eval z := by
  simp only [polyQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

private lemma eval_polyP (k : ℕ) (z : ℂ) :
    (polyP k).eval z =
      (polyY k).eval z * (polyQ k).eval z +
        (polyX k).eval z * (polyC k).eval z * (polyT k).eval z := by
  simp only [polyP, Polynomial.eval_add, Polynomial.eval_mul]

private lemma char_disk_basic {k : ℕ} (hk : 100 ≤ k) {z : ℂ}
    (hz : ‖z - ((k : ℂ) / 2) * Complex.I‖ ≤ 2 / (k : ℝ)) :
    ‖z‖ ≤ (51 / 100 : ℝ) * (k : ℝ) ∧
    (49 / 100 : ℝ) * (k : ℝ) ≤ ‖z‖ ∧
    ‖z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2‖ ≤ 21 / 10 ∧
    ‖(polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 2 ∧
    ‖(polyB k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 2 ∧
    ‖(polyT k).eval z - (1 / 2 : ℂ) * (k : ℂ) ^ 2‖ ≤ (1 / 50 : ℝ) * (k : ℝ) ^ 2 ∧
    ‖(polyC k).eval z - (k : ℂ) ^ 4‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 4 := by
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hK_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hK2 : (10000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hK4 : (100000000 : ℝ) ≤ (k : ℝ) ^ 4 := natCast_pow_four_ge hk
  set z₀ : ℂ := ((k : ℂ) / 2) * Complex.I
  set w : ℂ := z - z₀
  have hz_eq : z = z₀ + w := (add_sub_cancel z₀ z).symm
  have hz0_norm : ‖z₀‖ = (k : ℝ) / 2 := by
    simp only [z₀, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
  have h2K_le : 2 / (k : ℝ) ≤ (1 / 100 : ℝ) * (k : ℝ) := by rw [div_le_iff₀ hK_pos]; nlinarith
  have hz_ub : ‖z‖ ≤ (51 / 100 : ℝ) * (k : ℝ) := by
    rw [hz_eq]; linarith [norm_add_le z₀ w, hz0_norm, hz, h2K_le]
  have hz_lb : (49 / 100 : ℝ) * (k : ℝ) ≤ ‖z‖ := by
    have h1 : ‖z₀‖ ≤ ‖z‖ + ‖w‖ := by rw [hz_eq]; exact norm_le_norm_add_add z₀ w
    linarith [hz0_norm, hz, h2K_le]
  have hδ_eq : z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2 = Complex.I * (k : ℂ) * w + w ^ 2 := by
    rw [hz_eq]; simp only [z₀]; ring_nf; rw [Complex.I_sq]; ring
  have hδ_ub : ‖z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2‖ ≤ 21 / 10 := by
    rw [hδ_eq]
    have h1 := norm_add_le (Complex.I * (k : ℂ) * w) (w ^ 2)
    have h2 : ‖Complex.I * (k : ℂ) * w‖ = (k : ℝ) * ‖w‖ := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    have h3 : (k : ℝ) * ‖w‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_left hz hK_pos.le).trans_eq (mul_div_cancel₀ 2 hK_pos.ne')
    have h4 : ‖w ^ 2‖ ≤ (2 / (k : ℝ)) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h5 : (2 / (k : ℝ)) ^ 2 ≤ 1 / 10 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hK_pos)]; nlinarith
    linarith
  have hA_err : ‖(polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 2 := by
    rw [show (polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2 =
        (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) + z + 1 by rw [eval_polyA]; ring]
    have h1 := norm_add_le ((z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) + z) 1
    have h2 := norm_add_le (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) z
    rw [norm_one] at h1; nlinarith
  have hB_err : ‖(polyB k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 2 := by
    rw [show (polyB k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2 =
        (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) + z by rw [eval_polyB]; ring]
    have h1 := norm_add_le (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) z
    nlinarith
  have hT_err : ‖(polyT k).eval z - (1 / 2 : ℂ) * (k : ℂ) ^ 2‖ ≤ (1 / 50 : ℝ) * (k : ℝ) ^ 2 := by
    rw [show (polyT k).eval z - (1 / 2 : ℂ) * (k : ℂ) ^ 2 =
        2 * (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) + 2 * z by rw [eval_polyT]; ring]
    have h1 := norm_add_le (2 * (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2)) (2 * z)
    simp only [norm_mul, Complex.norm_ofNat] at h1; nlinarith
  have hC_err : ‖(polyC k).eval z - (k : ℂ) ^ 4‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 4 := by
    rw [show (polyC k).eval z - (k : ℂ) ^ 4 = z by rw [eval_polyC]; ring]
    nlinarith
  exact ⟨hz_ub, hz_lb, hδ_ub, hA_err, hB_err, hT_err, hC_err⟩

private lemma char_disk_XQ {k : ℕ} (hk : 100 ≤ k) {z : ℂ}
    (hz : ‖z - ((k : ℂ) / 2) * Complex.I‖ ≤ 2 / (k : ℝ)) :
    ‖(polyX k).eval z - (-(3 / 16 : ℂ) * (k : ℂ) ^ 4)‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 4 ∧
    ‖(polyQ k).eval z - (15 / 64 : ℂ) * (k : ℂ) ^ 6‖ ≤ (1 / 25 : ℝ) * (k : ℝ) ^ 6 := by
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hK2 : (10000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hK4 : (100000000 : ℝ) ≤ (k : ℝ) ^ 4 := natCast_pow_four_ge hk
  obtain ⟨_, _, hδ_ub, hA_err, hB_err, hT_err, _⟩ := char_disk_basic hk hz
  have h34 : ‖(3 / 4 : ℂ) * (k : ℂ) ^ 2‖ = (3 / 4 : ℝ) * (k : ℝ) ^ 2 := by
    simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  have h12 : ‖(1 / 2 : ℂ) * (k : ℂ) ^ 2‖ = (1 / 2 : ℝ) * (k : ℝ) ^ 2 := by
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  have hA_ub : ‖(polyA k).eval z‖ ≤ (76 / 100 : ℝ) * (k : ℝ) ^ 2 := by
    linarith [norm_sub_leading_le hA_err, h34]
  have hB_ub : ‖(polyB k).eval z‖ ≤ (76 / 100 : ℝ) * (k : ℝ) ^ 2 := by
    linarith [norm_sub_leading_le hB_err, h34]
  have hT_ub : ‖(polyT k).eval z‖ ≤ (52 / 100 : ℝ) * (k : ℝ) ^ 2 := by
    linarith [norm_sub_leading_le hT_err, h12]
  have hz2_err : ‖(z ^ 2 + 1) - (-(1 / 4 : ℂ) * (k : ℂ) ^ 2)‖ ≤ (1 / 200 : ℝ) * (k : ℝ) ^ 2 := by
    rw [show (z ^ 2 + 1) - (-(1 / 4 : ℂ) * (k : ℂ) ^ 2) =
        (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) + 1 by ring]
    have h1 := norm_add_le (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) 1
    rw [norm_one] at h1; nlinarith
  have hX_err : ‖(polyX k).eval z - (-(3 / 16 : ℂ) * (k : ℂ) ^ 4)‖ ≤
      (1 / 100 : ℝ) * (k : ℝ) ^ 4 := by
    rw [show (polyX k).eval z - (-(3 / 16 : ℂ) * (k : ℂ) ^ 4) =
        ((z ^ 2 + 1) - (-(1 / 4 : ℂ) * (k : ℂ) ^ 2)) * (polyA k).eval z +
        (-(1 / 4 : ℂ) * (k : ℂ) ^ 2) * ((polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2) - 1 by
      rw [eval_polyX]; ring]
    have h1 := norm_sub_le
      (((z ^ 2 + 1) - (-(1 / 4 : ℂ) * (k : ℂ) ^ 2)) * (polyA k).eval z +
        (-(1 / 4 : ℂ) * (k : ℂ) ^ 2) * ((polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2)) 1
    have h2 := norm_add_le
      (((z ^ 2 + 1) - (-(1 / 4 : ℂ) * (k : ℂ) ^ 2)) * (polyA k).eval z)
      ((-(1 / 4 : ℂ) * (k : ℂ) ^ 2) * ((polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2))
    rw [norm_one] at h1; rw [norm_mul, norm_mul] at h2
    have h14 : ‖(-(1 / 4 : ℂ) * (k : ℂ) ^ 2)‖ = (1 / 4 : ℝ) * (k : ℝ) ^ 2 := by
      simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat, norm_pow,
        Complex.norm_natCast]
    rw [h14] at h2
    have hm1 := mul_le_mul hz2_err hA_ub (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hA_err (show (0 : ℝ) ≤ (1 / 4 : ℝ) * (k : ℝ) ^ 2 by
      positivity)
    nlinarith
  have hQ_err : ‖(polyQ k).eval z - (15 / 64 : ℂ) * (k : ℂ) ^ 6‖ ≤
      (1 / 25 : ℝ) * (k : ℝ) ^ 6 := by
    rw [show (polyQ k).eval z - (15 / 64 : ℂ) * (k : ℂ) ^ 6 =
        (((polyX k).eval z - (-(3 / 16 : ℂ) * (k : ℂ) ^ 4)) * (polyB k).eval z +
          (-(3 / 16 : ℂ) * (k : ℂ) ^ 4) * ((polyB k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2)) +
        (k : ℂ) ^ 2 * (((polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2) * (polyT k).eval z +
          ((3 / 4 : ℂ) * (k : ℂ) ^ 2) * ((polyT k).eval z - (1 / 2 : ℂ) * (k : ℂ) ^ 2)) by
      rw [eval_polyQ]; ring]
    have h1 := norm_add_le
      (((polyX k).eval z - (-(3 / 16 : ℂ) * (k : ℂ) ^ 4)) * (polyB k).eval z +
        (-(3 / 16 : ℂ) * (k : ℂ) ^ 4) * ((polyB k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2))
      ((k : ℂ) ^ 2 * (((polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2) * (polyT k).eval z +
        ((3 / 4 : ℂ) * (k : ℂ) ^ 2) * ((polyT k).eval z - (1 / 2 : ℂ) * (k : ℂ) ^ 2)))
    have h2 := norm_add_le
      (((polyX k).eval z - (-(3 / 16 : ℂ) * (k : ℂ) ^ 4)) * (polyB k).eval z)
      ((-(3 / 16 : ℂ) * (k : ℂ) ^ 4) * ((polyB k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2))
    have h3 := norm_add_le
      (((polyA k).eval z - (3 / 4 : ℂ) * (k : ℂ) ^ 2) * (polyT k).eval z)
      (((3 / 4 : ℂ) * (k : ℂ) ^ 2) * ((polyT k).eval z - (1 / 2 : ℂ) * (k : ℂ) ^ 2))
    rw [norm_mul, norm_pow, Complex.norm_natCast] at h1
    rw [norm_mul, norm_mul] at h2 h3
    have hc1 : ‖(-(3 / 16 : ℂ) * (k : ℂ) ^ 4)‖ = (3 / 16 : ℝ) * (k : ℝ) ^ 4 := by
      simp only [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    rw [hc1] at h2; rw [h34] at h3
    have hm1 := mul_le_mul hX_err hB_ub (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hB_err (show (0 : ℝ) ≤ (3 / 16 : ℝ) * (k : ℝ) ^ 4 by
      positivity)
    have hm3 := mul_le_mul hA_err hT_ub (norm_nonneg _) (by positivity)
    have hm4 := mul_le_mul_of_nonneg_left hT_err (show (0 : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ) ^ 2 by
      positivity)
    have h3' := mul_le_mul_of_nonneg_left (h3.trans (add_le_add hm3 hm4)) (sq_nonneg (k : ℝ))
    nlinarith
  exact ⟨hX_err, hQ_err⟩

private lemma norm_polyXCT_le {k : ℕ} (hk : 100 ≤ k) {z : ℂ}
    (hz : ‖z - ((k : ℂ) / 2) * Complex.I‖ ≤ 2 / (k : ℝ)) :
    ‖(polyX k).eval z * (polyC k).eval z * (polyT k).eval z‖ ≤ (12 / 100 : ℝ) * (k : ℝ) ^ 10 := by
  obtain ⟨_, _, _, _, _, hT_err, hC_err⟩ := char_disk_basic hk hz
  obtain ⟨hX_err, _⟩ := char_disk_XQ hk hz
  have hX_ub : ‖(polyX k).eval z‖ ≤ (20 / 100 : ℝ) * (k : ℝ) ^ 4 := by
    have h2 : ‖(-(3 / 16 : ℂ) * (k : ℂ) ^ 4)‖ = (3 / 16 : ℝ) * (k : ℝ) ^ 4 := by
      simp only [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hK4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    linarith [norm_sub_leading_le hX_err, h2]
  have hC_ub : ‖(polyC k).eval z‖ ≤ (101 / 100 : ℝ) * (k : ℝ) ^ 4 := by
    have h2 : ‖(k : ℂ) ^ 4‖ = (k : ℝ) ^ 4 := by simp only [norm_pow, Complex.norm_natCast]
    linarith [norm_sub_leading_le hC_err, h2]
  have hT_ub : ‖(polyT k).eval z‖ ≤ (52 / 100 : ℝ) * (k : ℝ) ^ 2 := by
    have h2 : ‖(1 / 2 : ℂ) * (k : ℂ) ^ 2‖ = (1 / 2 : ℝ) * (k : ℝ) ^ 2 := by
      simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    linarith [norm_sub_leading_le hT_err, h2]
  rw [norm_mul, norm_mul]
  have hm1 := mul_le_mul hX_ub hC_ub (norm_nonneg _) (by positivity)
  have hm2 := mul_le_mul hm1 hT_ub (norm_nonneg _) (by positivity)
  have hK10 : (0 : ℝ) ≤ (k : ℝ) ^ 10 := by positivity
  nlinarith

private lemma norm_polyP_center_le {k : ℕ} (hk : 100 ≤ k) :
    ‖(polyP k).eval (((k : ℂ) / 2) * Complex.I)‖ ≤ (13 / 100 : ℝ) * (k : ℝ) ^ 10 := by
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hK_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set z₀ : ℂ := ((k : ℂ) / 2) * Complex.I
  have hz0_in : ‖z₀ - z₀‖ ≤ 2 / (k : ℝ) := by rw [sub_self, norm_zero]; positivity
  obtain ⟨_, hQ_err⟩ := char_disk_XQ hk hz0_in
  have hQ_ub : ‖(polyQ k).eval z₀‖ ≤ (3 / 10 : ℝ) * (k : ℝ) ^ 6 := by
    have h2 : ‖(15 / 64 : ℂ) * (k : ℂ) ^ 6‖ = (15 / 64 : ℝ) * (k : ℝ) ^ 6 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hK6 : (0 : ℝ) ≤ (k : ℝ) ^ 6 := by positivity
    linarith [norm_sub_leading_le hQ_err, h2]
  have hY0 : (polyY k).eval z₀ = (3 / 4 : ℂ) * (k : ℂ) ^ 2 * z₀ := by
    rw [eval_polyY, show z₀ ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2 = 0 by
      simp only [z₀]; ring_nf; rw [Complex.I_sq]; ring, zero_mul, zero_add]
  have hY0_le : ‖(polyY k).eval z₀‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 4 := by
    rw [hY0]
    simp only [z₀, norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast,
      Complex.norm_I, mul_one]
    have hK3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
    nlinarith [show (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 by ring]
  rw [eval_polyP]
  have htri := norm_add_le ((polyY k).eval z₀ * (polyQ k).eval z₀)
    ((polyX k).eval z₀ * (polyC k).eval z₀ * (polyT k).eval z₀)
  rw [norm_mul] at htri
  have hYQ := mul_le_mul hY0_le hQ_ub (norm_nonneg _) (by positivity)
  have hXCT := norm_polyXCT_le hk hz0_in
  have hK10 : (0 : ℝ) ≤ (k : ℝ) ^ 10 := by positivity
  nlinarith

private lemma norm_polyP_sphere_ge {k : ℕ} (hk : 100 ≤ k) {z : ℂ}
    (hz : ‖z - ((k : ℂ) / 2) * Complex.I‖ = 2 / (k : ℝ)) :
    (22 / 100 : ℝ) * (k : ℝ) ^ 10 ≤ ‖(polyP k).eval z‖ := by
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hK_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set z₀ : ℂ := ((k : ℂ) / 2) * Complex.I
  set w : ℂ := z - z₀
  obtain ⟨hz_ub, _, _, _, _, _, hC_err⟩ := char_disk_basic hk hz.le
  obtain ⟨_, hQ_err⟩ := char_disk_XQ hk hz.le
  have hC_lb : (99 / 100 : ℝ) * (k : ℝ) ^ 4 ≤ ‖(polyC k).eval z‖ := by
    have h2 : ‖(k : ℂ) ^ 4‖ = (k : ℝ) ^ 4 := by simp only [norm_pow, Complex.norm_natCast]
    linarith [norm_sub_leading_ge hC_err, h2]
  have hQ_lb : (19 / 100 : ℝ) * (k : ℝ) ^ 6 ≤ ‖(polyQ k).eval z‖ := by
    have h2 : ‖(15 / 64 : ℂ) * (k : ℂ) ^ 6‖ = (15 / 64 : ℝ) * (k : ℝ) ^ 6 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hK6 : (0 : ℝ) ≤ (k : ℝ) ^ 6 := by positivity
    linarith [norm_sub_leading_ge hQ_err, h2]
  have hδ_eq : z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2 = Complex.I * (k : ℂ) * w + w ^ 2 := by
    rw [show z = z₀ + w from (add_sub_cancel z₀ z).symm]
    simp only [z₀]; ring_nf; rw [Complex.I_sq]; ring
  have hδ_lb : (19 / 10 : ℝ) ≤ ‖z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2‖ := by
    rw [hδ_eq]
    have h1 := norm_le_norm_add_add (Complex.I * (k : ℂ) * w) (w ^ 2)
    have h2 : ‖Complex.I * (k : ℂ) * w‖ = 2 := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, hz]
      exact mul_div_cancel₀ 2 hK_pos.ne'
    have h3 : ‖w ^ 2‖ ≤ 1 / 10 := by
      rw [norm_pow, hz, div_pow, div_le_iff₀ (sq_pos_of_pos hK_pos)]; nlinarith
    linarith
  have hY_lb : (18 / 10 : ℝ) * (k : ℝ) ^ 4 ≤ ‖(polyY k).eval z‖ := by
    rw [eval_polyY]
    have h1 := norm_le_norm_add_add ((z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) * (polyC k).eval z)
      ((3 / 4 : ℂ) * (k : ℂ) ^ 2 * z)
    have h2 : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (k : ℝ) ^ 4) ≤
        ‖(z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) * (polyC k).eval z‖ := by
      rw [norm_mul]; exact mul_le_mul hδ_lb hC_lb (by positivity) (by positivity)
    have h3 : ‖(3 / 4 : ℂ) * (k : ℂ) ^ 2 * z‖ ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 4 := by
      rw [norm_mul, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow,
        Complex.norm_natCast]
      have h4 := mul_le_mul_of_nonneg_left hz_ub (show (0 : ℝ) ≤ (3 / 4 : ℝ) * (k : ℝ) ^ 2 by
        positivity)
      have hK3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
      nlinarith [show (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 by ring]
    have hK4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    nlinarith
  have hYQ_lb : (34 / 100 : ℝ) * (k : ℝ) ^ 10 ≤ ‖(polyY k).eval z * (polyQ k).eval z‖ := by
    rw [norm_mul]
    have hm := mul_le_mul hY_lb hQ_lb (by positivity) (by positivity)
    have hK10 : (0 : ℝ) ≤ (k : ℝ) ^ 10 := by positivity
    nlinarith
  rw [eval_polyP]
  have htri := norm_le_norm_add_add ((polyY k).eval z * (polyQ k).eval z)
    ((polyX k).eval z * (polyC k).eval z * (polyT k).eval z)
  have hXCT := norm_polyXCT_le hk hz.le
  linarith

private lemma exists_char_root (k : ℕ) (hk : 100 ≤ k) :
    ∃ z : ℂ,
      ‖z - ((k : ℂ) / 2) * Complex.I‖ < 2 / (k : ℝ) ∧
      (polyP k).eval z = 0 ∧
      -(2 / (k : ℝ)) < z.re ∧
      z + 1 ≠ 0 ∧
      (polyA k).eval z ≠ 0 ∧
      (polyB k).eval z ≠ 0 ∧
      (polyC k).eval z ≠ 0 ∧
      (polyQ k).eval z ≠ 0 := by
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hK_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hK10_pos : (0 : ℝ) < (k : ℝ) ^ 10 := by positivity
  set z₀ : ℂ := ((k : ℂ) / 2) * Complex.I
  have hsphere : ∀ z : ℂ, ‖z - z₀‖ = 2 / (k : ℝ) →
      ‖(polyP k).eval z₀‖ < ‖(polyP k).eval z‖ := fun z hz ↦ by
    linarith [norm_polyP_center_le hk, norm_polyP_sphere_ge hk hz]
  obtain ⟨z, hz_ball, hz_root⟩ :=
    exists_root_in_ball_of_norm_lt_sphere (polyP k) z₀ (div_pos two_pos hK_pos) hsphere
  obtain ⟨_, hz_lb, _, hA_err, hB_err, _, hC_err⟩ := char_disk_basic hk hz_ball.le
  obtain ⟨_, hQ_err⟩ := char_disk_XQ hk hz_ball.le
  have hre : -(2 / (k : ℝ)) < z.re := by
    have h1 : |z.re| ≤ ‖z - z₀‖ := by
      have hre_eq : (z - z₀).re = z.re := by simp [z₀]
      rw [← hre_eq]; exact Complex.abs_re_le_norm (z - z₀)
    linarith [(abs_le.mp h1).1]
  have hz1_ne : z + 1 ≠ 0 := fun h0 ↦ by
    have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left h0
    rw [hz_eq, norm_neg, norm_one] at hz_lb; nlinarith
  have h34 : ‖(3 / 4 : ℂ) * (k : ℂ) ^ 2‖ = (3 / 4 : ℝ) * (k : ℝ) ^ 2 := by
    simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  have hA_ne : (polyA k).eval z ≠ 0 := fun h0 ↦ by
    have h1 := norm_sub_leading_ge hA_err
    rw [h0, norm_zero, h34] at h1; nlinarith [sq_pos_of_pos hK_pos]
  have hB_ne : (polyB k).eval z ≠ 0 := fun h0 ↦ by
    have h1 := norm_sub_leading_ge hB_err
    rw [h0, norm_zero, h34] at h1; nlinarith [sq_pos_of_pos hK_pos]
  have hC_ne : (polyC k).eval z ≠ 0 := fun h0 ↦ by
    have h1 := norm_sub_leading_ge hC_err
    have h2 : ‖(k : ℂ) ^ 4‖ = (k : ℝ) ^ 4 := by simp only [norm_pow, Complex.norm_natCast]
    rw [h0, norm_zero, h2] at h1; linarith [natCast_pow_four_ge hk]
  have hQ_ne : (polyQ k).eval z ≠ 0 := fun h0 ↦ by
    have h1 := norm_sub_leading_ge hQ_err
    have h2 : ‖(15 / 64 : ℂ) * (k : ℂ) ^ 6‖ = (15 / 64 : ℝ) * (k : ℝ) ^ 6 := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hK6 : (0 : ℝ) < (k : ℝ) ^ 6 := by positivity
    rw [h0, norm_zero, h2] at h1; nlinarith
  exact ⟨z, hz_ball, hz_root, hre, hz1_ne, hA_ne, hB_ne, hC_ne, hQ_ne⟩

end CharPoly

/-! ### 4. Trigonometric Spatial Modes and Exponential Past-History Fibers -/

section ModesAndHistory

private def cosFn (k : ℕ) (x : ℝ) : ℂ := (Real.cos ((k : ℝ) * x) : ℂ)

private def sinFn (k : ℕ) (x : ℝ) : ℂ := (Real.sin ((k : ℝ) * x) : ℂ)

private lemma hasDerivAt_cosFn (k : ℕ) (x : ℝ) :
    HasDerivAt (cosFn k) (-((k : ℂ) * sinFn k x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (k : ℝ)
  have h2 := (Real.hasDerivAt_cos ((k : ℝ) * x)).comp x h1
  have h3 := (Complex.ofRealCLM.hasDerivAt (x := Real.cos ((k : ℝ) * x))).scomp x h2
  refine h3.congr_deriv ?_
  simp only [sinFn, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one, mul_one,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  ring

private lemma hasDerivAt_sinFn (k : ℕ) (x : ℝ) :
    HasDerivAt (sinFn k) ((k : ℂ) * cosFn k x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (k : ℝ)
  have h2 := (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x h1
  have h3 := (Complex.ofRealCLM.hasDerivAt (x := Real.sin ((k : ℝ) * x))).scomp x h2
  refine h3.congr_deriv ?_
  simp only [cosFn, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one, mul_one,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private lemma contDiffOn_cosFn (k : ℕ) : ContDiffOn ℝ 1 (cosFn k) (Icc 0 pUnit.L) :=
  (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id))).contDiffOn

private lemma contDiffOn_sinFn (k : ℕ) : ContDiffOn ℝ 1 (sinFn k) (Icc 0 pUnit.L) :=
  (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
    (contDiff_const.mul contDiff_id))).contDiffOn

private def cosW12 (k : ℕ) : H1Interval pUnit.L :=
  W12Complex.ofContDiffOn (contDiffOn_cosFn k)

private def sinW12 (k : ℕ) : H1Interval pUnit.L :=
  W12Complex.ofContDiffOn (contDiffOn_sinFn k)

private lemma deriv_cosW12 (k : ℕ) :
    W12Complex.deriv (cosW12 k) = -((k : ℂ) • W12Complex.value (sinW12 k)) := by
  apply Lp.ext
  filter_upwards [W12Complex.deriv_ofContDiffOn_ae (contDiffOn_cosFn k),
    W12Complex.value_ofContDiffOn_ae (contDiffOn_sinFn k),
    Lp.coeFn_neg ((k : ℂ) • W12Complex.value (sinW12 k)),
    Lp.coeFn_smul (k : ℂ) (W12Complex.value (sinW12 k))] with x hd hv hneg hsmul
  rw [hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  dsimp only [cosW12, sinW12]
  rw [hd, hv]
  exact (hasDerivAt_cosFn k x).deriv

private lemma deriv_sinW12 (k : ℕ) :
    W12Complex.deriv (sinW12 k) = (k : ℂ) • W12Complex.value (cosW12 k) := by
  apply Lp.ext
  filter_upwards [W12Complex.deriv_ofContDiffOn_ae (contDiffOn_sinFn k),
    W12Complex.value_ofContDiffOn_ae (contDiffOn_cosFn k),
    Lp.coeFn_smul (k : ℂ) (W12Complex.value (cosW12 k))] with x hd hv hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  dsimp only [sinW12, cosW12]
  rw [hd, hv]
  exact (hasDerivAt_sinFn k x).deriv

private lemma sinW12_mem_w12Zero (k : ℕ) :
    sinW12 k ∈ w12ZeroSubmodule volume (intervalOpen 0 pUnit.L) := by
  rw [W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero pUnit.hL,
    W12Complex.intervalOpenTraceL_apply]
  apply Prod.ext
  · change W12Complex.intervalOpenRepresentativeL pUnit.hL (sinW12 k) ⟨0, _⟩ = 0
    rw [sinW12, W12Complex.intervalRepresentativeL_ofContDiffOn]
    simp [sinFn]
  · change W12Complex.intervalOpenRepresentativeL pUnit.hL (sinW12 k) ⟨pUnit.L, _⟩ = 0
    rw [sinW12, W12Complex.intervalRepresentativeL_ofContDiffOn]
    simp only [sinFn]
    change (Real.sin ((k : ℝ) * Real.pi) : ℂ) = 0
    rw [Real.sin_nat_mul_pi, Complex.ofReal_zero]

private lemma cosW12_mem_zeroMean {k : ℕ} (hk : 100 ≤ k) :
    cosW12 k ∈ zeroMeanW12Submodule 0 pUnit.L := by
  have hder := W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule
    (sinW12_mem_w12Zero k)
  rw [deriv_sinW12] at hder
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : W12Complex.value (cosW12 k) ∈ zeroMeanL2Submodule 0 pUnit.L := by
    simpa only [smul_smul, inv_mul_cancel₀ hkC, one_smul] using
      (zeroMeanL2Submodule 0 pUnit.L).smul_mem (k : ℂ)⁻¹ hder
  rw [mem_zeroMeanW12Submodule_iff]
  exact (mem_zeroMeanL2Submodule_iff _).mp hval

private def cosMode (k : ℕ) (hk : 100 ≤ k) : H1ZeroMeanGrad pUnit.L :=
  ⟨⟨cosW12 k, cosW12_mem_zeroMean hk⟩⟩

private def sinMode (k : ℕ) : H1ZeroGrad pUnit.L :=
  ⟨⟨sinW12 k, sinW12_mem_w12Zero k⟩⟩

private def sinSpace (k : ℕ) : H1ZeroSpace pUnit :=
  H1ZeroSpace.ofGrad (sinMode k)

private lemma cosMode_val_eq (k : ℕ) (hk : 100 ≤ k) :
    (cosMode k hk).val = W12Complex.value (cosW12 k) := by
  rw [H1ZeroMeanGrad.val_def]; rfl

private lemma sinMode_val_eq (k : ℕ) :
    (sinMode k).val = W12Complex.value (sinW12 k) := by
  rw [H1ZeroGrad.val_def]; rfl

private lemma cosMode_deriv (k : ℕ) (hk : 100 ≤ k) :
    (cosMode k hk).deriv = -((k : ℂ) • (sinMode k).val) := by
  rw [H1ZeroMeanGrad.deriv_def, sinMode_val_eq]; exact deriv_cosW12 k

private lemma sinMode_deriv (k : ℕ) (hk : 100 ≤ k) :
    (sinMode k).deriv = (k : ℂ) • (cosMode k hk).val := by
  rw [H1ZeroGrad.deriv_def, cosMode_val_eq]; exact deriv_sinW12 k

private lemma sinMode_ne_zero {k : ℕ} (hk : 100 ≤ k) : sinMode k ≠ 0 := by
  intro h0
  have hw0 : sinW12 k = 0 := congrArg (fun u : H1ZeroGrad pUnit.L ↦ u.toW12.1) h0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set x : ℝ := Real.pi / (2 * (k : ℝ))
  have hx_mem : x ∈ Icc (0 : ℝ) pUnit.L := by
    refine ⟨by positivity, ?_⟩
    change Real.pi / (2 * (k : ℝ)) ≤ Real.pi
    rw [div_le_iff₀ (by positivity)]
    have hkR : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    nlinarith [Real.pi_pos]
  have heval := congrArg
    (fun w : H1Interval pUnit.L ↦ W12Complex.intervalOpenRepresentativeL pUnit.hL w ⟨x, hx_mem⟩) hw0
  rw [map_zero] at heval
  change W12Complex.intervalOpenRepresentativeL pUnit.hL (sinW12 k) ⟨x, hx_mem⟩ = 0 at heval
  rw [sinW12, W12Complex.intervalRepresentativeL_ofContDiffOn] at heval
  simp only [sinFn] at heval
  have harg : (k : ℝ) * x = Real.pi / 2 := by dsimp only [x]; field_simp [hk_pos.ne']
  rw [harg, Real.sin_pi_div_two, Complex.ofReal_one] at heval
  exact one_ne_zero heval

private lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (-a * (s : ℂ)) = 1 / a := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  let F : ℝ → ℂ := fun s ↦ -(a⁻¹ * Complex.exp (-a * (s : ℂ)))
  have hF_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-a * (s : ℂ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) s := by
      simpa only [mul_one] using h1.const_mul (-a)
    refine ((h2.cexp.const_mul a⁻¹).neg).congr_deriv ?_
    field_simp [ha_ne]
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
    (show Continuous F by dsimp only [F]; fun_prop).continuousWithinAt
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ s : ℝ, ‖F s‖ = ‖a‖⁻¹ * Real.exp (-a.re * s) := fun s ↦ by
      simp only [F, norm_neg, norm_mul, norm_inv, Complex.norm_exp, Complex.mul_re,
        Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
    simp_rw [hnorm]
    have hmul : Tendsto (fun s : ℝ ↦ -a.re * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hmul).const_mul ‖a‖⁻¹
  have hint : IntegrableOn (fun s : ℝ ↦ Complex.exp (-a * (s : ℂ))) (Ioi 0) volume := by
    have hdom := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, le_rfl]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hint hF_lim]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, neg_neg,
    one_div]

private lemma histZeta_memLp (k : ℕ) (hk : 100 ≤ k) {z : ℂ} (hz : -(2 / (k : ℝ)) < z.re) :
    MemLp (fun s : ℝ ↦ (z * Complex.exp (-z * (s : ℂ))) • sinSpace k) 2
      (pastHistoryMeasure (fastExpKernel k hk).g) := by
  let mk := fastExpKernel k hk
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (z * Complex.exp (-z * (s : ℂ))) • sinSpace k)
      (pastHistoryMeasure mk.g) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas,
    integrable_pastHistoryMeasure_iff mk.hg.aestronglyMeasurable_Ioi mk.hg.ae_nonneg_Ioi]
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hrate : 0 < 2 * z.re + (k : ℝ) ^ 4 := by
    have h1 : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [natCast_pow_four_ge hk]
  have hdom : IntegrableOn
      (fun s : ℝ ↦ ((3 / 4 : ℝ) * (k : ℝ) ^ 4 * (‖z‖ * ‖sinSpace k‖) ^ 2) *
        Real.exp (-(2 * z.re + (k : ℝ) ^ 4) * s)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0).const_mul _
  refine hdom.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, norm_smul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
  change (3 / 4 : ℝ) * (k : ℝ) ^ 4 * (‖z‖ * ‖sinSpace k‖) ^ 2 *
      Real.exp (-(2 * z.re + (k : ℝ) ^ 4) * s) =
    (3 / 4 : ℝ) * (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 4) * s) *
      (‖z‖ * Real.exp (-z.re * s) * ‖sinSpace k‖) ^ 2
  have hexp : Real.exp (-(2 * z.re + (k : ℝ) ^ 4) * s) =
      Real.exp (-((k : ℝ) ^ 4) * s) * (Real.exp (-z.re * s)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma histEta_memLp (k : ℕ) (hk : 100 ≤ k) {z : ℂ} (hz : -(2 / (k : ℝ)) < z.re) :
    MemLp (fun s : ℝ ↦ (1 - Complex.exp (-z * (s : ℂ))) • sinSpace k) 2
      (pastHistoryMeasure (fastExpKernel k hk).g) := by
  let mk := fastExpKernel k hk
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (1 - Complex.exp (-z * (s : ℂ))) • sinSpace k)
      (pastHistoryMeasure mk.g) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas,
    integrable_pastHistoryMeasure_iff mk.hg.aestronglyMeasurable_Ioi mk.hg.ae_nonneg_Ioi]
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hrate1 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  have hrate2 : 0 < 2 * z.re + (k : ℝ) ^ 4 := by
    have h1 : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [natCast_pow_four_ge hk]
  let C : ℝ := 2 * ((3 / 4 : ℝ) * (k : ℝ) ^ 4) * ‖sinSpace k‖ ^ 2
  have hdom : IntegrableOn
      (fun s : ℝ ↦ C * Real.exp (-((k : ℝ) ^ 4) * s) +
        C * Real.exp (-(2 * z.re + (k : ℝ) ^ 4) * s)) (Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate1) 0).const_mul C).add
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate2) 0).const_mul C)
  have hmeas_lhs : AEStronglyMeasurable
      (fun s : ℝ ↦ mk.g s • ‖(1 - Complex.exp (-z * (s : ℂ))) • sinSpace k‖ ^ 2)
      (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable (by
      change Continuous fun s : ℝ ↦
        ((3 / 4 : ℝ) * (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 4) * s)) •
          ‖(1 - Complex.exp (-z * (s : ℂ))) • sinSpace k‖ ^ 2
      fun_prop)
  refine hdom.mono' hmeas_lhs (Filter.Eventually.of_forall fun s ↦ ?_)
  have hg_nn : 0 ≤ mk.g s := by
    change 0 ≤ (3 / 4 : ℝ) * (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 4) * s); positivity
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hg_nn (sq_nonneg _)), norm_smul, mul_pow]
  have htri : ‖(1 : ℂ) - Complex.exp (-z * (s : ℂ))‖ ≤ 1 + Real.exp (-z.re * s) := by
    have h1 := norm_sub_le (1 : ℂ) (Complex.exp (-z * (s : ℂ)))
    simp only [norm_one, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero] at h1
    exact h1
  have hsq : ‖(1 : ℂ) - Complex.exp (-z * (s : ℂ))‖ ^ 2 ≤
      2 + 2 * (Real.exp (-z.re * s)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (1 - Real.exp (-z.re * s))]
  have hexp : Real.exp (-(2 * z.re + (k : ℝ) ^ 4) * s) =
      Real.exp (-((k : ℝ) ^ 4) * s) * (Real.exp (-z.re * s)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖sinSpace k‖)) hg_nn
  refine hstep.trans_eq ?_
  dsimp only [C, mk, fastExpKernel]; rw [hexp]; ring

private def histZeta (k : ℕ) (hk : 100 ≤ k) {z : ℂ} (hz : -(2 / (k : ℝ)) < z.re) :
    HistorySpace pUnit (fastExpKernel k hk) :=
  (histZeta_memLp k hk hz).toLp _

private def histEta (k : ℕ) (hk : 100 ≤ k) {z : ℂ} (hz : -(2 / (k : ℝ)) < z.re) :
    HistorySpace pUnit (fastExpKernel k hk) :=
  (histEta_memLp k hk hz).toLp _

private lemma histZeta_coeFn (k : ℕ) (hk : 100 ≤ k) {z : ℂ} (hz : -(2 / (k : ℝ)) < z.re) :
    (histZeta k hk hz : ℝ → H1ZeroSpace pUnit) =ᵐ[pastHistoryMeasure (fastExpKernel k hk).g]
      fun s : ℝ ↦ (z * Complex.exp (-z * (s : ℂ))) • sinSpace k :=
  (histZeta_memLp k hk hz).coeFn_toLp

private lemma histEta_coeFn (k : ℕ) (hk : 100 ≤ k) {z : ℂ} (hz : -(2 / (k : ℝ)) < z.re) :
    (histEta k hk hz : ℝ → H1ZeroSpace pUnit) =ᵐ[pastHistoryMeasure (fastExpKernel k hk).g]
      fun s : ℝ ↦ (1 - Complex.exp (-z * (s : ℂ))) • sinSpace k :=
  (histEta_memLp k hk hz).coeFn_toLp

private lemma pastHistoryPrimitive_histZeta (k : ℕ) (hk : 100 ≤ k) {z : ℂ}
    (hz : -(2 / (k : ℝ)) < z.re) :
    pastHistoryPrimitive (fastExpKernel k hk).hg (histZeta k hk hz) = histEta k hk hz := by
  let mk := fastExpKernel k hk
  apply Lp.ext
  have hpos_ae : ∀ᵐ s ∂pastHistoryMeasure mk.g, 0 < s := by
    rw [pastHistoryMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [pastHistoryPrimitive_coeFn mk.hg (histZeta k hk hz),
    histEta_coeFn k hk hz, hpos_ae] with s hprim heta hs0
  have hgs : 0 < mk.g s := by
    change 0 < (3 / 4 : ℝ) * (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 4) * s); positivity
  rw [hprim, ite_eq_left_iff.mpr fun h ↦ False.elim (h hgs), heta]
  have hae_Ioc := (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure mk.hg hs0 hgs)
    (histZeta_coeFn k hk hz)
  rw [intervalIntegral.integral_of_le hs0.le, integral_congr_ae hae_Ioc,
    ← intervalIntegral.integral_of_le hs0.le, intervalIntegral.integral_smul_const]
  congr 1
  let G : ℝ → ℂ := fun τ ↦ -Complex.exp (-z * (τ : ℂ))
  have hG : ∀ τ ∈ uIcc (0 : ℝ) s, HasDerivAt G (z * Complex.exp (-z * (τ : ℂ))) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ -z * (t : ℂ)) (-z) τ := by
      simpa only [mul_one] using h1.const_mul (-z)
    refine h2.cexp.neg.congr_deriv ?_; ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ z * Complex.exp (-z * (τ : ℂ))) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

private lemma pastHistoryIntegral_histEta (k : ℕ) (hk : 100 ≤ k) {z : ℂ}
    (hz : -(2 / (k : ℝ)) < z.re) :
    pastHistoryIntegralCLM (fastExpKernel k hk).hg.integrableOn
      (fastExpKernel k hk).hg.ae_nonneg_Ioi (histEta k hk hz) =
      ((3 / 4 : ℂ) * z / (z + (k : ℂ) ^ 4)) • sinSpace k := by
  let mk := fastExpKernel k hk
  rw [pastHistoryIntegralCLM_apply]
  have hae : ∀ᵐ s ∂volume.restrict (Ioi 0),
      mk.g s • (histEta k hk hz : ℝ → H1ZeroSpace pUnit) s =
        (((mk.g s : ℂ) * (1 - Complex.exp (-z * (s : ℂ)))) : ℂ) • sinSpace k := by
    filter_upwards [ae_eq_of_ae_pastHistoryMeasure mk.hg.aestronglyMeasurable_Ioi
      mk.hg.ae_nonneg_Ioi (histEta_coeFn k hk hz)] with s hs
    have hgs : 0 < mk.g s := by
      change 0 < (3 / 4 : ℝ) * (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 4) * s); positivity
    rw [hs hgs.ne', ← Complex.coe_smul, smul_smul]
  rw [integral_congr_ae hae, integral_smul_const]
  congr 1
  have hK : (100 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hK4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  have ha1 : (0 : ℝ) < ((k : ℂ) ^ 4).re := by
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re] using hK4_pos
  have ha2 : (0 : ℝ) < (z + (k : ℂ) ^ 4).re := by
    rw [Complex.add_re]
    have h1 : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hre_k4 : ((k : ℂ) ^ 4).re = (k : ℝ) ^ 4 := by
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre_k4]; linarith [natCast_pow_four_ge hk]
  have hfun_eq : (fun s : ℝ ↦ (mk.g s : ℂ) * (1 - Complex.exp (-z * (s : ℂ)))) =
      fun s : ℝ ↦ ((3 / 4 : ℂ) * (k : ℂ) ^ 4) *
        (Complex.exp (-((k : ℂ) ^ 4) * (s : ℂ)) -
          Complex.exp (-(z + (k : ℂ) ^ 4) * (s : ℂ))) := by
    ext s
    change (((3 / 4 : ℝ) * (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) ^ 4) * s) : ℝ) : ℂ) *
        (1 - Complex.exp (-z * (s : ℂ))) = _
    push_cast
    have hexp_mul : Complex.exp (-((k : ℂ) ^ 4) * (s : ℂ)) * Complex.exp (-z * (s : ℂ)) =
        Complex.exp (-(z + (k : ℂ) ^ 4) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -((3 / 4 : ℂ) * (k : ℂ) ^ 4) * hexp_mul
  rw [hfun_eq, integral_const_mul]
  have hint1 : IntegrableOn (fun s : ℝ ↦ Complex.exp (-((k : ℂ) ^ 4) * (s : ℂ)))
      (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha1) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, le_rfl]
  have hint2 : IntegrableOn (fun s : ℝ ↦ Complex.exp (-(z + (k : ℂ) ^ 4) * (s : ℂ)))
      (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha2) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, le_rfl]
  rw [integral_sub hint1 hint2, integral_Ioi_cexp_neg_mul ha1, integral_Ioi_cexp_neg_mul ha2]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzk_ne : z + (k : ℂ) ^ 4 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at ha2; exact lt_irrefl 0 ha2
  field_simp [hk_ne, hzk_ne]; ring

private lemma pastHistoryConst_sub_histZeta (k : ℕ) (hk : 100 ≤ k) {z : ℂ}
    (hz : -(2 / (k : ℝ)) < z.re) :
    pastHistoryConstCLM (fastExpKernel k hk).hg.integrableOn (z • sinSpace k) -
      histZeta k hk hz = z • histEta k hk hz := by
  let mk := fastExpKernel k hk
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub
      (pastHistoryConstCLM mk.hg.integrableOn (z • sinSpace k)) (histZeta k hk hz),
    Lp.coeFn_smul z (histEta k hk hz),
    pastHistoryConstCLM_coeFn mk.hg.integrableOn (z • sinSpace k),
    histZeta_coeFn k hk hz, histEta_coeFn k hk hz] with s hsub hsmul hconst hzeta heta
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hconst, hzeta, heta, smul_smul, ← sub_smul]
  congr 1; ring

end ModesAndHistory

/-! ### 5. Explicit Eigenstate of `memoryOp` and Rate-Formula Disproof -/

section EigenstateAndCounterexample

private lemma scalar_eq_v {k z A cφ : ℂ} (hA_eq : A = z ^ 2 + z + k ^ 2 + 1) (hA_ne : A ≠ 0) :
    -(k * (cφ / A)) * k + (cφ - cφ / A) - z * (cφ / A) = z * (z * (cφ / A)) := by
  field_simp [hA_ne]; rw [hA_eq]; ring

private lemma scalar_eq_Φ {k z A B T X Q : ℂ}
    (hB_eq : B = z ^ 2 + z + k ^ 2) (hT_eq : T = 2 * z ^ 2 + 2 * z + k ^ 2)
    (hX_eq : X = (z ^ 2 + 1) * A - 1) (hQ_eq : Q = X * B + k ^ 2 * A * T)
    (hA_ne : A ≠ 0) (hB_ne : B ≠ 0) (hQ_ne : Q ≠ 0) :
    let cφ := k * A * T / Q
    (-(k * cφ) * k + k) - (cφ - cφ / A) - (z * (z + 1) * (k * cφ - 1) / B) * k =
      z * (z * cφ) := by
  intro cφ; dsimp only [cφ]
  field_simp [hA_ne, hB_ne, hQ_ne]
  rw [hQ_eq, hX_eq, hT_eq, hB_eq]; ring

private lemma scalar_eq_Ψ {k z A B C T X Y Q : ℂ}
    (hB_eq : B = z ^ 2 + z + k ^ 2) (hT_eq : T = 2 * z ^ 2 + 2 * z + k ^ 2)
    (hY_eq : Y = (z ^ 2 + (1 / 4 : ℂ) * k ^ 2) * C + (3 / 4 : ℂ) * k ^ 2 * z)
    (hQ_eq : Q = X * B + k ^ 2 * A * T) (hP_zero : Y * Q + X * C * T = 0)
    (hB_ne : B ≠ 0) (hC_ne : C ≠ 0) (hQ_ne : Q ≠ 0) :
    let cφ := k * A * T / Q
    k * ((1 / 4 : ℂ) + (3 / 4 : ℂ) * z / C) * -k - (cφ * -k + 1) +
      z * (z + 1) * (k * cφ - 1) / B = z * z := by
  intro cφ; dsimp only [cφ]
  have hkcφ : k * (k * A * T / Q) - 1 = -(X * B) / Q := by
    field_simp [hQ_ne]; rw [hQ_eq]; ring
  rw [hkcφ]
  have hkcφ' : k * A * T / Q * -k + 1 = X * B / Q := by
    field_simp [hQ_ne]; rw [hQ_eq]; ring
  rw [hkcφ']
  field_simp [hB_ne, hC_ne, hQ_ne]
  have hBT : B + z * (z + 1) = T := by rw [hB_eq, hT_eq]; ring
  linear_combination -4 * hP_zero + 4 * Q * hY_eq - 4 * (X * C) * hBT

private lemma scalar_eq_θ {k z B cφ : ℂ} (hB_eq : B = z ^ 2 + z + k ^ 2)
    (hz1_ne : z + 1 ≠ 0) (hB_ne : B ≠ 0) :
    let cθ := z * (z + 1) * (k * cφ - 1) / B;
    -(-(k / (z + 1)) * cθ * -k) - (z * cφ * -k + z) = z * cθ := by
  intro cθ; dsimp only [cθ]
  field_simp [hz1_ne, hB_ne]; rw [hB_eq]; ring

private lemma exists_eigenvalue_memoryOp_fastExpKernel (k : ℕ) (hk : 100 ≤ k) :
    ∃ z : ℂ, -(2 / (k : ℝ)) < z.re ∧
      z ∈ (memoryOp pUnit (fastExpKernel k hk)).spectrum := by
  obtain ⟨z, _, hz_root, hre, hz1_ne, hA_ne, hB_ne, hC_ne, hQ_ne⟩ := exists_char_root k hk
  let mk := fastExpKernel k hk
  set A : ℂ := (polyA k).eval z
  set B : ℂ := (polyB k).eval z
  set C : ℂ := (polyC k).eval z
  set T : ℂ := (polyT k).eval z
  set X : ℂ := (polyX k).eval z
  set Y : ℂ := (polyY k).eval z
  set Q : ℂ := (polyQ k).eval z
  let cφ : ℂ := (k : ℂ) * A * T / Q
  let cu : ℂ := cφ / A
  let cv : ℂ := z * cu
  let cΦ : ℂ := z * cφ
  let cΨ : ℂ := z
  let cθ : ℂ := z * (z + 1) * ((k : ℂ) * cφ - 1) / B
  let cq : ℂ := -((k : ℂ) / (z + 1)) * cθ
  let U : MemoryPhaseSpace pUnit mk :=
    { u := cu • cosMode k hk
      v := cv • (cosMode k hk).valZeroMean
      φ := cφ • cosMode k hk
      Φ := cΦ • (cosMode k hk).valZeroMean
      ψ := sinMode k
      Ψ := cΨ • (sinMode k).val
      θ := cθ • (sinMode k).val
      q := cq • (cosMode k hk).val
      η := histEta k hk hre }
  have hcomb_val :
      (mk.bTilde : ℂ) • U.ψ.deriv +
        (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi U.η).deriv =
      W12Complex.value
        (((k : ℂ) * ((1 / 4 : ℂ) + (3 / 4 : ℂ) * z / C)) • cosW12 k) := by
    have hbt : (mk.bTilde : ℂ) = (1 / 4 : ℂ) := by
      rw [fastExpKernel_bTilde]; push_cast; rfl
    change (mk.bTilde : ℂ) • (sinMode k).deriv +
      (pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi (histEta k hk hre)).deriv = _
    rw [hbt, sinMode_deriv k hk, pastHistoryIntegral_histEta k hk hre, H1ZeroSpace.deriv_smul,
      sinSpace, H1ZeroSpace.deriv_ofGrad, sinMode_deriv k hk, ← W12Complex.valueL_apply, map_smul,
      W12Complex.valueL_apply, ← cosMode_val_eq k hk, smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [show C = z + (k : ℂ) ^ 4 from eval_polyC k z]; ring
  have hU_mem : U ∈ (memoryOp pUnit mk).domain := by
    rw [mem_memoryOp_domain_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨cv • cosW12 k, ?_⟩
      change W12Complex.value (cv • cosW12 k) =
        ((cv • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, ← cosMode_val_eq k hk,
        SetLike.val_smul, H1ZeroMeanGrad.valZeroMean_coe]
    · refine ⟨cΦ • cosW12 k, ?_⟩
      change W12Complex.value (cΦ • cosW12 k) =
        ((cΦ • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, ← cosMode_val_eq k hk,
        SetLike.val_smul, H1ZeroMeanGrad.valZeroMean_coe]
    · refine ⟨(-(k : ℂ) * cu) • sinW12 k,
        (w12ZeroSubmodule volume (intervalOpen 0 pUnit.L)).smul_mem _ (sinW12_mem_w12Zero k), ?_⟩
      change W12Complex.value ((-(k : ℂ) * cu) • sinW12 k) = (cu • cosMode k hk).deriv
      rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv k hk, ← W12Complex.valueL_apply, map_smul,
        W12Complex.valueL_apply, ← sinMode_val_eq k, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring
    · refine ⟨(-(k : ℂ) * cφ) • sinW12 k,
        (w12ZeroSubmodule volume (intervalOpen 0 pUnit.L)).smul_mem _ (sinW12_mem_w12Zero k), ?_⟩
      change W12Complex.value ((-(k : ℂ) * cφ) • sinW12 k) = (cφ • cosMode k hk).deriv
      rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv k hk, ← W12Complex.valueL_apply, map_smul,
        W12Complex.valueL_apply, ← sinMode_val_eq k, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring
    · refine ⟨cθ • sinW12 k,
        (w12ZeroSubmodule volume (intervalOpen 0 pUnit.L)).smul_mem _ (sinW12_mem_w12Zero k), ?_⟩
      change W12Complex.value (cθ • sinW12 k) = cθ • (sinMode k).val
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, ← sinMode_val_eq k]
    · refine ⟨cΨ • sinW12 k,
        (w12ZeroSubmodule volume (intervalOpen 0 pUnit.L)).smul_mem _ (sinW12_mem_w12Zero k), ?_⟩
      change W12Complex.value (cΨ • sinW12 k) = cΨ • (sinMode k).val
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, ← sinMode_val_eq k]
    · exact ⟨((k : ℂ) * ((1 / 4 : ℂ) + (3 / 4 : ℂ) * z / C)) • cosW12 k, hcomb_val.symm⟩
    · refine ⟨cq • cosW12 k, ?_⟩
      change W12Complex.value (cq • cosW12 k) = cq • (cosMode k hk).val
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, ← cosMode_val_eq k hk]
    · exact ⟨histZeta k hk hre, pastHistoryPrimitive_histZeta k hk hre⟩
  let Ud : (memoryOp pUnit mk).domain := ⟨U, hU_mem⟩
  have hVH1 : memDomVH1 Ud = cv • cosMode k hk := memDomVH1_eq_of_val_eq (by
    rw [H1ZeroMeanGrad.val_smul]; change cv • (cosMode k hk).val =
      ((cv • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)
    rw [SetLike.val_smul, H1ZeroMeanGrad.valZeroMean_coe])
  have hΦH1 : memDomΦH1 Ud = cΦ • cosMode k hk := memDomΦH1_eq_of_val_eq (by
    rw [H1ZeroMeanGrad.val_smul]; change cΦ • (cosMode k hk).val =
      ((cΦ • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)
    rw [SetLike.val_smul, H1ZeroMeanGrad.valZeroMean_coe])
  have hUxH1 : memDomUxH1 Ud = (-(k : ℂ) * cu) • sinMode k := memDomUxH1_eq_of_val_eq (by
    rw [H1ZeroGrad.val_smul]
    change (-(k : ℂ) * cu) • (sinMode k).val = (cu • cosMode k hk).deriv
    rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv k hk, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring)
  have hφxH1 : memDomφxH1 Ud = (-(k : ℂ) * cφ) • sinMode k := memDomφxH1_eq_of_val_eq (by
    rw [H1ZeroGrad.val_smul]
    change (-(k : ℂ) * cφ) • (sinMode k).val = (cφ • cosMode k hk).deriv
    rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv k hk, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring)
  have hθH1 : memDomθH1 Ud = cθ • sinMode k := memDomθH1_eq_of_val_eq (by
    rw [H1ZeroGrad.val_smul])
  have hΨH1 : memDomΨH1 Ud = cΨ • sinMode k := memDomΨH1_eq_of_val_eq (by
    rw [H1ZeroGrad.val_smul])
  have hComb : memDomCombinedW12 Ud =
      ((k : ℂ) * ((1 / 4 : ℂ) + (3 / 4 : ℂ) * z / C)) • cosW12 k :=
    memDomCombinedW12_eq_of_value_eq hcomb_val.symm
  have hQW12 : memDomQW12 Ud = cq • cosW12 k := memDomQW12_eq_of_value_eq (by
    change W12Complex.value (cq • cosW12 k) = cq • (cosMode k hk).val
    rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply, ← cosMode_val_eq k hk])
  have hEtaD : memDomEtaDeriv Ud = histZeta k hk hre :=
    memDomEtaDeriv_eq_of_primitive_eq (pastHistoryPrimitive_histZeta k hk hre)
  have hA_eq : A = z ^ 2 + z + (k : ℂ) ^ 2 + 1 := eval_polyA k z
  have hB_eq : B = z ^ 2 + z + (k : ℂ) ^ 2 := eval_polyB k z
  have hT_eq : T = 2 * z ^ 2 + 2 * z + (k : ℂ) ^ 2 := eval_polyT k z
  have hX_eq : X = (z ^ 2 + 1) * A - 1 := eval_polyX k z
  have hY_eq : Y = (z ^ 2 + (1 / 4 : ℂ) * (k : ℂ) ^ 2) * C + (3 / 4 : ℂ) * (k : ℂ) ^ 2 * z :=
    eval_polyY k z
  have hQ_eq : Q = X * B + (k : ℂ) ^ 2 * A * T := eval_polyQ k z
  have hP_zero : Y * Q + X * C * T = 0 := by rw [← eval_polyP k z]; exact hz_root
  have heig : memoryOp pUnit mk Ud = z • U := by
    apply MemoryPhaseSpace.ext
    · rw [memoryOp_u, hVH1, MemoryPhaseSpace.smul_u]
      change (z * cu) • cosMode k hk = z • (cu • cosMode k hk)
      rw [smul_smul]
    · apply Subtype.ext
      rw [memoryOp_v, hUxH1, MemoryPhaseSpace.smul_v, SetLike.val_smul, H1ZeroGrad.deriv_smul,
        sinMode_deriv k hk]
      change ((1 : ℝ)⁻¹ : ℂ) •
          (((1 : ℝ) : ℂ) • ((-(k : ℂ) * cu) • ((k : ℂ) • (cosMode k hk).val)) +
        ((1 : ℝ) : ℂ) • ((cφ • cosMode k hk).val - (cu • cosMode k hk).val) -
        ((1 : ℝ) : ℂ) • ((cv • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)) =
        z • ((cv • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)
      simp only [inv_one, Complex.ofReal_one, H1ZeroMeanGrad.val_smul, SetLike.val_smul,
        H1ZeroMeanGrad.valZeroMean_coe, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      have hsc := scalar_eq_v hA_eq hA_ne (cφ := cφ)
      simpa only [cv, cu, one_mul, neg_mul] using hsc
    · rw [memoryOp_φ, hΦH1, MemoryPhaseSpace.smul_φ]
      change (z * cφ) • cosMode k hk = z • (cφ • cosMode k hk)
      rw [smul_smul]
    · apply Subtype.ext
      rw [memoryOp_Φ, hφxH1, hθH1, MemoryPhaseSpace.smul_Φ, SetLike.val_smul,
        H1ZeroGrad.deriv_smul, H1ZeroGrad.deriv_smul, sinMode_deriv k hk]
      change ((1 : ℝ)⁻¹ : ℂ) • (((1 : ℝ) : ℂ) •
          ((-(k : ℂ) * cφ) • ((k : ℂ) • (cosMode k hk).val) + (k : ℂ) • (cosMode k hk).val) -
        ((1 : ℝ) : ℂ) • ((cφ • cosMode k hk).val - (cu • cosMode k hk).val) -
        ((1 : ℝ) : ℂ) • (cθ • ((k : ℂ) • (cosMode k hk).val))) =
        z • ((cΦ • (cosMode k hk).valZeroMean : _) : L2Interval pUnit.L)
      simp only [inv_one, Complex.ofReal_one, H1ZeroMeanGrad.val_smul, SetLike.val_smul,
        H1ZeroMeanGrad.valZeroMean_coe, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      have hsc := scalar_eq_Φ hB_eq hT_eq hX_eq hQ_eq hA_ne hB_ne hQ_ne
      simpa only [cΦ, cθ, cu, cφ, one_mul, neg_mul] using hsc
    · rw [memoryOp_ψ, hΨH1, MemoryPhaseSpace.smul_ψ]
    · rw [memoryOp_Ψ, hComb, MemoryPhaseSpace.smul_Ψ]
      change ((1 : ℝ)⁻¹ : ℂ) • (W12Complex.deriv
          (((k : ℂ) * ((1 / 4 : ℂ) + (3 / 4 : ℂ) * z / C)) • cosW12 k) -
        ((1 : ℝ) : ℂ) • ((cφ • cosMode k hk).deriv + (sinMode k).val) +
        ((1 : ℝ) : ℂ) • (cθ • (sinMode k).val)) =
        z • (cΨ • (sinMode k).val)
      rw [W12Complex.deriv_smul, deriv_cosW12 k, ← sinMode_val_eq k, H1ZeroMeanGrad.deriv_smul,
        cosMode_deriv k hk]
      simp only [inv_one, Complex.ofReal_one, one_smul, smul_smul, ← neg_smul]
      have hmid : (cφ * -(k : ℂ)) • (sinMode k).val + (sinMode k).val =
          (cφ * -(k : ℂ) + 1) • (sinMode k).val := by rw [add_smul, one_smul]
      rw [hmid, ← sub_smul, ← add_smul]
      congr 1
      have hsc := scalar_eq_Ψ hB_eq hT_eq hY_eq hQ_eq hP_zero hB_ne hC_ne hQ_ne
      simpa only [cΨ, cθ, cφ, one_mul] using hsc
    · rw [memoryOp_θ, hQW12, hΦH1, MemoryPhaseSpace.smul_θ]
      change ((1 : ℝ)⁻¹ : ℂ) • (-W12Complex.deriv (cq • cosW12 k) -
        ((1 : ℝ) : ℂ) • ((cΦ • cosMode k hk).deriv + cΨ • (sinMode k).val)) =
        z • (cθ • (sinMode k).val)
      rw [W12Complex.deriv_smul, deriv_cosW12 k, ← sinMode_val_eq k, H1ZeroMeanGrad.deriv_smul,
        cosMode_deriv k hk]
      simp only [inv_one, Complex.ofReal_one, smul_smul, ← neg_smul, ← add_smul, ← sub_smul]
      congr 1
      have hsc := scalar_eq_θ hB_eq hz1_ne hB_ne (cφ := cφ)
      simpa only [cq, cΦ, cΨ, cθ, one_mul] using hsc
    · rw [memoryOp_q, hθH1, MemoryPhaseSpace.smul_q]
      change ((1 : ℝ)⁻¹ : ℂ) • (-((1 : ℝ) : ℂ) • (cq • (cosMode k hk).val) -
        (cθ • sinMode k).deriv) = z • (cq • (cosMode k hk).val)
      rw [H1ZeroGrad.deriv_smul, sinMode_deriv k hk]
      simp only [inv_one, Complex.ofReal_one, smul_smul, ← sub_smul]
      congr 1
      dsimp only [cq]; field_simp [hz1_ne]; ring
    · rw [memoryOp_η, hEtaD, MemoryPhaseSpace.smul_η]
      have hΨS : memDomΨSpace Ud = z • sinSpace k := by
        apply H1ZeroSpace.toGrad_injective
        rw [memDomΨSpace_toGrad, hΨH1, H1ZeroSpace.toGrad_smul, sinSpace, H1ZeroSpace.toGrad_ofGrad]
      rw [hΨS]
      exact pastHistoryConst_sub_histZeta k hk hre
  have hU_ne : U ≠ 0 := fun h0 ↦ sinMode_ne_zero hk (congrArg MemoryPhaseSpace.ψ h0)
  have hap : z ∈ (memoryOp pUnit mk).approxPointSpectrum :=
    LinearPMap.mem_approxPointSpectrum_of_apply_eq_smul (w := Ud) hU_ne heig
  exact ⟨z, hre, LinearPMap.approxPointSpectrum_subset_spectrum _ hap⟩

/-- **Disproof of the exponential decay-rate formula in `Theorem 3.3`
on `BridgeParameters.unitEqualSpeeds`** (`arXiv:2606.12786v2`, L1133, proof L1525): there is no
kernel-independent constant $C > 0$ such that every strictly positive memory kernel $g$ ($b_0 > 0$)
admits a uniform exponential decay bound
$\|e^{t\mathcal{A}_2}\| \le \alpha e^{-(\min\{\gamma, \sigma, \kappa_1/2\}/C) t}$. -/
theorem counterexample_exponentialStability_rate_formula_unitEqualSpeeds :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ mk : MemoryKernel BridgeParameters.unitEqualSpeeds, 0 < mk.b₀ →
        ∃ α : ℝ, 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
          ‖(memorySemigroup BridgeParameters.unitEqualSpeeds
            mk).toStronglyContinuousSemigroup.realOperator t‖ ≤
            α * Real.exp (-(min BridgeParameters.unitEqualSpeeds.γ
              (min BridgeParameters.unitEqualSpeeds.σ (mk.κ₁ / 2)) / C) * t) := by
  rintro ⟨C, hC_pos, hrate⟩
  let k : ℕ := max 100 (Nat.ceil (2 * C) + 1)
  have hk : 100 ≤ k := le_max_left _ _
  have hk_gt : 2 * C < (k : ℝ) := by
    have h1 : (Nat.ceil (2 * C) + 1 : ℕ) ≤ k := le_max_right _ _
    have h2 : (Nat.ceil (2 * C) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    have h3 : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    linarith
  let mk := fastExpKernel k hk
  obtain ⟨α, hα_pos, hbound⟩ := hrate mk (fastExpKernel_b₀_pos k hk)
  obtain ⟨z, hz_re, hz_spec⟩ := exists_eigenvalue_memoryOp_fastExpKernel k hk
  let S := (memorySemigroup pUnit mk).toStronglyContinuousSemigroup
  have hS : S.IsComplexLinear := memorySemigroup_isComplexLinear pUnit mk
  have hgb : S.HasGrowthBound (-(1 / C)) (max α 1) := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound
      (le_max_right α 1) fun t ht ↦ ?_
    have h1 := hbound t ht
    rw [fastExpKernel_min_rate k hk] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left α 1) (Real.exp_nonneg _))
  have hre_gt : -(1 / C) < z.re := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlt : 2 / (k : ℝ) < 1 / C := by
      rw [div_lt_div_iff₀ hk_pos hC_pos, one_mul]; exact hk_gt
    linarith
  have hres : z ∈ (S.complexGenerator hS).resolventSet :=
    S.mem_resolventSet_complexGenerator hS hgb hre_gt
  rw [memorySemigroup_complexGenerator pUnit mk] at hres
  exact (LinearPMap.mem_spectrum_iff (memoryOp pUnit mk) z).mp hz_spec hres

/-- **Disproof of the universal exponential decay-rate formula in
`Theorem 3.3`** (`arXiv:2606.12786v2`, L1133, proof L1525): it is false that
for every `p : BridgeParameters` there exists a kernel-independent constant $C > 0$ such that
every strictly positive memory kernel $g$ ($b_0 > 0$) yields decay rate
$\min\{\gamma, \sigma, \kappa_1/2\} / C$. -/
theorem counterexample_exponentialStability_rate_formula :
    ¬ ∀ p : BridgeParameters, ∃ C : ℝ, 0 < C ∧
      ∀ mk : MemoryKernel p, 0 < mk.b₀ →
        ∃ α : ℝ, 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
          ‖(memorySemigroup p mk).toStronglyContinuousSemigroup.realOperator t‖ ≤
            α * Real.exp (-(min p.γ (min p.σ (mk.κ₁ / 2)) / C) * t) := fun h ↦
  counterexample_exponentialStability_rate_formula_unitEqualSpeeds
    (h BridgeParameters.unitEqualSpeeds)

end EigenstateAndCounterexample

end Papers.arxiv_2606_12786

end
