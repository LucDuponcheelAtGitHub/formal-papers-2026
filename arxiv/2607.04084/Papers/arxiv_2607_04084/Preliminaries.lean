module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao, "Extreme values of derivatives of
Dirichlet L-functions", arXiv:2607.04084v1 (2026-07-07), https://arxiv.org/abs/2607.04084. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.LSeries.DirichletOrdered
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Preliminaries: Truncated Dirichlet Series and the Long Resonator

This module formalizes Section 2 of Xinghua Cui, Zhifeng Peng, Yutong Song, and Shengbo Zhao,
*Extreme values of derivatives of Dirichlet $L$-functions* (`arXiv:2607.04084v1`, 2026-07-07):

- **Truncated logarithmic Dirichlet polynomials**: $P_\ell(\chi) = \sum_{n=1}^{q}
  (\log n)^\ell \chi(n)\,n^{-\sigma}$ (`Papers.arxiv_2607_04084.truncDerivPoly`) and the elementary
  mean-value upper bound for the principal character on $0 < \sigma < 1$
  (`Papers.arxiv_2607_04084.norm_truncDerivPoly_one_le`).
- **Quantitative truncation lemma**: for $\ell \in \mathbb{N}$ and $1/2 < \sigma < 1$,
  $(-1)^\ell L^{(\ell)}(\sigma, \chi) = P_\ell(\chi) + O_{\sigma,\ell}(q^{1/2-\sigma}
  (\log q)^{\ell+1})$ for all sufficiently large $q$ and all non-principal characters $\chi
  \pmod q$, proved via the ordered Dirichlet series representation of $L^{(\ell)}(\sigma,\chi)$,
  non-principal Pólya--Vinogradov cancellation, and discrete Abel summation by parts
  (`Papers.arxiv_2607_04084.norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le`).
- **Resonator cutoff**: $Y = \eta \log q \log\log q$ (`Papers.arxiv_2607_04084.resonatorCutoff`),
  positivity for $q \ge 16$, divergence $Y \to \infty$, sublinearity $Y / q \to 0$, and
  asymptotic $\log Y / \log\log q \to 1$.
- **Completely multiplicative resonator and auxiliary series**: the multiplicative weights $r(n)$
  supported on $Y$-smooth integers (`resonatorCoeff`), absolute convergence and
  Euler product factorization of $R(\chi) = \sum_{n \ge 1} r(n) \chi(n)$
  (`resonator`) with $|R(\chi_0)|^2 = 4^{\pi(Y)}$ for primes $q > Y$, and the
  auxiliary positive Dirichlet series $F(\tau) = \sum_{k \ge 1} r(k) k^{-\tau}$
  (`Papers.arxiv_2607_04084.resonatorZeta`) together with its Euler product and logarithmic-weight
  summability.

## Main declarations

- `Papers.arxiv_2607_04084.truncDerivPoly`, `Papers.arxiv_2607_04084.truncDerivPoly_def`,
  `Papers.arxiv_2607_04084.norm_truncDerivPoly_one_le`
- `Papers.arxiv_2607_04084.norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le`
- `Papers.arxiv_2607_04084.resonatorCutoff`, `Papers.arxiv_2607_04084.resonatorCutoff_def`,
  `resonatorCutoff_pos`, `tendsto_resonatorCutoff_atTop`,
  `Papers.arxiv_2607_04084.tendsto_resonatorCutoff_div_id_zero`,
  `Papers.arxiv_2607_04084.tendsto_log_resonatorCutoff_div_log_log`
- `Papers.arxiv_2607_04084.resonatorCoeff`, `Papers.arxiv_2607_04084.resonatorCoeff_def`,
  `Papers.arxiv_2607_04084.resonatorCoeff_zero`, `Papers.arxiv_2607_04084.resonatorCoeff_one`,
  `resonatorCoeff_mul`, `resonatorCoeff_prime_of_le`,
  `resonatorCoeff_prime_of_gt`, `resonatorCoeff_nonneg`,
  `Papers.arxiv_2607_04084.resonatorCoeff_le_one`,
  `Papers.arxiv_2607_04084.resonatorCoeff_eq_zero_of_dvd_of_gt`,
  `Papers.arxiv_2607_04084.isUnit_of_resonatorCoeff_ne_zero`
- `Papers.arxiv_2607_04084.resonator`, `Papers.arxiv_2607_04084.resonator_def`,
  `Papers.arxiv_2607_04084.summable_resonatorCoeff_mul_cpow_neg`,
  `Papers.arxiv_2607_04084.summable_norm_resonatorCoeff_mul_char`,
  `summable_resonatorCoeff_mul_char`, `resonator_eq_prod`,
  `Papers.arxiv_2607_04084.resonator_eq_prod_half`, `Papers.arxiv_2607_04084.norm_resonator_one_sq`
- `Papers.arxiv_2607_04084.resonatorZeta`, `Papers.arxiv_2607_04084.resonatorZeta_def`,
  `Papers.arxiv_2607_04084.summable_resonatorCoeff_div_rpow`,
  `Papers.arxiv_2607_04084.resonatorZeta_eq_prod`, `Papers.arxiv_2607_04084.resonatorZeta_pos`,
  `Papers.arxiv_2607_04084.summable_logPow_mul_resonatorCoeff_div_rpow`
- Concrete sanity and non-vacuity witnesses:
  `resonatorCoeff_three_six`, `resonatorCoeff_three_five`,
  `Papers.arxiv_2607_04084.exists_truncDerivPoly_witness`,
  `Papers.arxiv_2607_04084.exists_truncDerivPoly_modFive_witness`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec-pre}`),
together with the principal truncated-polynomial bound from Section 3 (`\label{sec-prove}`) and
the auxiliary series $F(\tau)$:
- Lemma 2.1 (`\label{lem1}`), Eqs. `\label{lem1-dirichlet}`--`\label{lem1-tail}`:
  `Papers.arxiv_2607_04084.truncDerivPoly`,
  `Papers.arxiv_2607_04084.norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le`.
- Principal bound in Section 3: `Papers.arxiv_2607_04084.norm_truncDerivPoly_one_le`.
- Cutoff $Y = \eta \log q \log\log q$: `resonatorCutoff` and its positivity and
  limit lemmas.
- Completely multiplicative weight $r(n)$: `resonatorCoeff` and its arithmetic
  API.
- Resonator $R(\chi)$ and Euler product: `Papers.arxiv_2607_04084.resonator`,
  `Papers.arxiv_2607_04084.resonator_eq_prod`, `Papers.arxiv_2607_04084.resonator_eq_prod_half`,
  `Papers.arxiv_2607_04084.norm_resonator_one_sq`.
- Auxiliary series $F(\tau)$: `Papers.arxiv_2607_04084.resonatorZeta`,
  `Papers.arxiv_2607_04084.resonatorZeta_eq_prod`, `Papers.arxiv_2607_04084.resonatorZeta_pos`,
  `Papers.arxiv_2607_04084.summable_logPow_mul_resonatorCoeff_div_rpow`.
-/

@[expose] public section

open Complex Filter Finset DirichletCharacter
open scoped Topology

namespace Papers.arxiv_2607_04084

/-! ### Truncated Dirichlet Polynomials and Lemma 1 -/

/-- The truncated logarithmic Dirichlet polynomial
$P_\ell(\chi) = \sum_{n = 1}^{q} (\log n)^\ell \chi(n)\,n^{-\sigma}$. -/
noncomputable def truncDerivPoly {q : ℕ} (ℓ : ℕ) (σ : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 q, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)

/-- Definitional unfolding of `DirichletCharacter.truncDerivPoly`. -/
theorem truncDerivPoly_def {q : ℕ} (ℓ : ℕ) (σ : ℝ) (χ : DirichletCharacter ℂ q) :
    truncDerivPoly ℓ σ χ =
      ∑ n ∈ Finset.Icc 1 q, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ) :=
  rfl

private lemma step_mul_rpow_neg_le_sub {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (1 - σ) * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ) := by
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ₁
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.sub_self, Nat.cast_zero, Real.zero_rpow h1mσ.ne', Nat.cast_one,
      Real.one_rpow, Real.one_rpow, mul_one, sub_zero]
    linarith
  · have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : n - 1 < n)
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - σ)) (Set.Icc ((n - 1 : ℕ) : ℝ) n) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t (1 - σ)
        (Or.inl (hn1_pos.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) n,
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - σ)) ((1 - σ) * t ^ (-σ)) t := by
      intro t ht
      have ht_pos : 0 < t := hn1_pos.trans ht.1
      simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl ht_pos.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - σ))
      (fun t ↦ (1 - σ) * t ^ (-σ)) hlt hcont hderiv
    have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
    rw [hdiff, div_one] at hslope
    rw [← hslope]
    have hc_pos : 0 < c := hn1_pos.trans hc.1
    have hpow_le : (n : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    exact mul_le_mul_of_nonneg_left hpow_le h1mσ.le

/-- Elementary upper bound for the principal character's truncated polynomial
$P_\ell(\chi_0)$ on $0 < \sigma < 1$:
$\|P_\ell(\chi_0)\| \le (1 - \sigma)^{-1} q^{1 - \sigma} (\log q)^\ell$. -/
theorem norm_truncDerivPoly_one_le {q : ℕ} (hq : 1 ≤ q) {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (ℓ : ℕ) :
    ‖truncDerivPoly ℓ σ (1 : DirichletCharacter ℂ q)‖ ≤
      (1 - σ)⁻¹ * (q : ℝ) ^ (1 - σ) * (Real.log q) ^ ℓ := by
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hterm : ∀ n ∈ Finset.Icc 1 q,
      ‖(Real.log n : ℂ) ^ ℓ * (1 : DirichletCharacter ℂ q) n / (n : ℂ) ^ (σ : ℂ)‖ ≤
        (Real.log q) ^ ℓ * (n : ℝ) ^ (-σ) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
    have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn.1)
    have hlog_le : Real.log n ≤ Real.log q := Real.log_le_log hn_pos (by exact_mod_cast hn.2)
    have hpow_le : (Real.log n) ^ ℓ ≤ (Real.log q) ^ ℓ :=
      pow_le_pow_left₀ hlog_n hlog_le ℓ
    have hnorm_log : ‖(Real.log n : ℂ) ^ ℓ‖ = (Real.log n) ^ ℓ := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_n]
    have hnorm_cpow : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.ofReal_re]
    have hchar : ‖(1 : DirichletCharacter ℂ q) n‖ ≤ 1 :=
      DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) n
    rw [norm_div, norm_mul, hnorm_log, hnorm_cpow, Real.rpow_neg hn_pos.le,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le σ))
    calc
      (Real.log n) ^ ℓ * ‖(1 : DirichletCharacter ℂ q) n‖
        ≤ (Real.log n) ^ ℓ * 1 := mul_le_mul_of_nonneg_left hchar (pow_nonneg hlog_n ℓ)
      _ = (Real.log n) ^ ℓ := mul_one _
      _ ≤ (Real.log q) ^ ℓ := hpow_le
  have hsum_rpow : ∑ n ∈ Finset.Icc 1 q, (n : ℝ) ^ (-σ) ≤ (1 - σ)⁻¹ * (q : ℝ) ^ (1 - σ) := by
    have hstep_sum :
        (1 - σ) * ∑ n ∈ Finset.Icc 1 q, (n : ℝ) ^ (-σ) ≤
          ∑ n ∈ Finset.Icc 1 q, ((n : ℝ) ^ (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn ↦
        step_mul_rpow_neg_le_sub hσ₀ hσ₁ (Finset.mem_Icc.mp hn).1
    have htelesc :
        ∑ n ∈ Finset.Icc 1 q, ((n : ℝ) ^ (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ)) =
          (q : ℝ) ^ (1 - σ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Nat.zero_add 1,
        ← Finset.sum_Ico_add (fun n : ℕ ↦ (n : ℝ) ^ (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ)) 0 q 1]
      have hcongr :
          ∑ k ∈ Finset.Ico 0 q,
              (((1 + k : ℕ) : ℝ) ^ (1 - σ) - ((1 + k - 1 : ℕ) : ℝ) ^ (1 - σ)) =
            ∑ k ∈ Finset.Ico 0 q, (((k + 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel_left, add_comm 1 k]
      rw [hcongr, Finset.sum_Ico_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - σ)) (Nat.zero_le q),
        Nat.cast_zero, Real.zero_rpow h1mσ.ne', sub_zero]
    rw [htelesc] at hstep_sum
    calc
      ∑ n ∈ Finset.Icc 1 q, (n : ℝ) ^ (-σ)
        = (1 - σ)⁻¹ * ((1 - σ) * ∑ n ∈ Finset.Icc 1 q, (n : ℝ) ^ (-σ)) := by
          field_simp [h1mσ.ne']
      _ ≤ (1 - σ)⁻¹ * (q : ℝ) ^ (1 - σ) :=
          mul_le_mul_of_nonneg_left hstep_sum (inv_nonneg.mpr h1mσ.le)
  rw [truncDerivPoly_def]
  calc
    ‖∑ n ∈ Finset.Icc 1 q, (Real.log n : ℂ) ^ ℓ * (1 : DirichletCharacter ℂ q) n /
        (n : ℂ) ^ (σ : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 q,
          ‖(Real.log n : ℂ) ^ ℓ * (1 : DirichletCharacter ℂ q) n / (n : ℂ) ^ (σ : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 q, (Real.log q) ^ ℓ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hterm
    _ = (Real.log q) ^ ℓ * ∑ n ∈ Finset.Icc 1 q, (n : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.log q) ^ ℓ * ((1 - σ)⁻¹ * (q : ℝ) ^ (1 - σ)) :=
        mul_le_mul_of_nonneg_left hsum_rpow (pow_nonneg hlog_q ℓ)
    _ = (1 - σ)⁻¹ * (q : ℝ) ^ (1 - σ) * (Real.log q) ^ ℓ := by ring

private lemma antitoneOn_logPow_div_rpow (ℓ : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ ℓ / t ^ σ) (Set.Ici (Real.exp (ℓ / σ))) := by
  let a : ℝ := Real.exp (ℓ / σ)
  have ha_pos : 0 < a := Real.exp_pos _
  let g : ℝ → ℝ := fun t ↦ (Real.log t) ^ ℓ * t ^ (-σ)
  have hge : ∀ t ∈ Set.Ici a, (Real.log t) ^ ℓ / t ^ σ = g t := fun t ht ↦ by
    simp only [g, Real.rpow_neg (ha_pos.trans_le ht).le, div_eq_mul_inv]
  have hg_anti : AntitoneOn g (Set.Ici a) := by
    let g' : ℝ → ℝ := fun t ↦
      ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) * t⁻¹) * t ^ (-σ) +
        (Real.log t) ^ ℓ * ((-σ) * t ^ (-σ - 1))
    have hcont : ContinuousOn g (Set.Ici a) := by
      intro t ht
      have ht_pos : 0 < t := ha_pos.trans_le ht
      exact (((Real.continuousAt_log ht_pos.ne').pow ℓ).mul
        (Real.continuousAt_rpow_const t (-σ) (Or.inl ht_pos.ne'))).continuousWithinAt
    have hderiv :
        ∀ t ∈ interior (Set.Ici a), HasDerivWithinAt g (g' t) (interior (Set.Ici a)) t := by
      intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ha_pos.trans ht
      have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ ℓ)
          ((ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').fun_pow ℓ
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (-σ)) ((-σ) * t ^ (-σ - 1)) t :=
        Real.hasDerivAt_rpow_const (p := -σ) (Or.inl ht_pos.ne')
      exact (h1.mul h2).hasDerivWithinAt
    have hnonpos : ∀ t ∈ interior (Set.Ici a), g' t ≤ 0 := by
      intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := ha_pos.trans ht
      have h1_le_a : 1 ≤ a := Real.one_le_exp (div_nonneg (Nat.cast_nonneg ℓ) hσ.le)
      have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg (h1_le_a.trans ht.le)
      have hlog_ge : (ℓ : ℝ) / σ ≤ Real.log t := by
        calc
          (ℓ : ℝ) / σ = Real.log a := (Real.log_exp _).symm
          _ ≤ Real.log t := Real.log_le_log ha_pos ht.le
      have hle_mul : (ℓ : ℝ) ≤ σ * Real.log t := by
        rw [mul_comm]
        exact (div_le_iff₀ hσ).mp hlog_ge
      have hpow_neg1 : t⁻¹ * t ^ (-σ) = t ^ (-σ - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
        ring_nf
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp only [g', Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg ht_pos.le _)
      · have hpow_split : (Real.log t) ^ ℓ = (Real.log t) ^ (ℓ - 1) * Real.log t := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hℓ), pow_succ]
        have hfactor :
            g' t = (Real.log t) ^ (ℓ - 1) * t ^ (-σ - 1) * ((ℓ : ℝ) - σ * Real.log t) := by
          dsimp only [g']
          rw [hpow_split]
          calc
            (ℓ : ℝ) * (Real.log t) ^ (ℓ - 1) * t⁻¹ * t ^ (-σ) +
                (Real.log t) ^ (ℓ - 1) * Real.log t * ((-σ) * t ^ (-σ - 1))
              = (Real.log t) ^ (ℓ - 1) * (ℓ : ℝ) * (t⁻¹ * t ^ (-σ)) -
                  (Real.log t) ^ (ℓ - 1) * t ^ (-σ - 1) * (σ * Real.log t) := by ring
            _ = (Real.log t) ^ (ℓ - 1) * t ^ (-σ - 1) * ((ℓ : ℝ) - σ * Real.log t) := by
                  rw [hpow_neg1]; ring
        rw [hfactor]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg hlog_nonneg _) (Real.rpow_nonneg ht_pos.le _))
          (sub_nonpos.mpr hle_mul)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) hcont hderiv hnonpos
  intro x hx y hy hxy
  dsimp only
  rw [hge x hx, hge y hy]
  exact hg_anti hx hy hxy

private lemma norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le_explicit (ℓ : ℕ) {σ : ℝ}
    (hσ_lo : 1 / 2 < σ) {q : ℕ} (hq : max 3 (Nat.ceil (Real.exp (ℓ / σ)) + 1) ≤ q) [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ‖ ≤
      4 * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) := by
  have hσ : 0 < σ := by linarith
  have hq3 : 3 ≤ q := (le_max_left _ _).trans hq
  have hq_exp : Real.exp (ℓ / σ) ≤ (q : ℝ) := by
    have hceil : Nat.ceil (Real.exp (ℓ / σ)) + 1 ≤ q := (le_max_right _ _).trans hq
    have h1 : Real.exp (ℓ / σ) ≤ (Nat.ceil (Real.exp (ℓ / σ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (ℓ / σ)) : ℝ) ≤ q := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (ℓ / σ)) ≤ q)
    exact h1.trans h2
  have ha_ge1 : 1 ≤ Real.exp (ℓ / σ) := Real.one_le_exp (div_nonneg (Nat.cast_nonneg ℓ) hσ.le)
  have hanti : AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ ℓ / t ^ σ) (Set.Ici (Real.exp (ℓ / σ))) :=
    antitoneOn_logPow_div_rpow ℓ hσ
  let g : ℝ → ℝ := fun t ↦ (Real.log t) ^ ℓ / t ^ σ
  have hg_nonneg : ∀ {t : ℝ}, 1 ≤ t → 0 ≤ g t := fun {t} ht ↦
    div_nonneg (pow_nonneg (Real.log_nonneg ht) ℓ) (Real.rpow_nonneg (zero_le_one.trans ht) σ)
  have htend :
      Filter.Tendsto
        (fun N : ℕ ↦ ‖(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) -
          truncDerivPoly ℓ σ χ‖)
        Filter.atTop
        (𝓝 ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ‖) := by
    have hlim :=
      (DirichletCharacter.tendsto_sum_Icc_logPow_mul_div_cpow_eq_iteratedDeriv_LFunction
        hχ ℓ (s := (σ : ℂ)) (by simpa using hσ)).sub_const (truncDerivPoly ℓ σ χ)
    exact hlim.norm
  have hev :
      ∀ᶠ N : ℕ in Filter.atTop,
        ‖(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) -
          truncDerivPoly ℓ σ χ‖ ≤
          4 * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) := by
    filter_upwards [Filter.eventually_ge_atTop (q + 1)] with N hN
    have hsplit :
        (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ ℓ * χ n / (n : ℂ) ^ (σ : ℂ)) -
          truncDerivPoly ℓ σ χ =
          ∑ n ∈ Finset.Ico (q + 1) (N + 1), (χ n : ℂ) * ((g n : ℝ) : ℂ) := by
      rw [truncDerivPoly_def]
      have hIcc_eq : Finset.Icc 1 N = Finset.Icc 1 q ∪ Finset.Ico (q + 1) (N + 1) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Ico (q + 1) (N + 1)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1
        simp only [Finset.mem_Ico] at hn2
        omega
      rw [hIcc_eq, Finset.sum_union hdisj, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_Ico] at hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hcpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0]
      simp only [g, Complex.ofReal_div, Complex.ofReal_pow, hcpow]
      ring
    rw [hsplit]
    have hMN : q + 1 < N + 1 := by omega
    have habel :=
      LSeries.norm_sum_Ico_mul_le_of_partial_bound (fun n ↦ (χ n : ℂ)) (fun n ↦ ((g n : ℝ) : ℂ))
        hMN (B := 2 * Real.sqrt q * (1 + Real.log q))
        (fun P _ _ ↦ DirichletCharacter.norm_sum_Ico_le_polyaVinogradov hχ (q + 1) P)
    have hvar :
        ‖((g ((N + 1 - 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ +
            ∑ k ∈ Finset.Ico (q + 1) (N + 1 - 1),
              ‖((g (k : ℝ) : ℝ) : ℂ) - ((g ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
          g q := by
      have hN1 : N + 1 - 1 = N := Nat.add_sub_cancel N 1
      rw [hN1]
      have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hnormN : ‖((g (N : ℝ) : ℝ) : ℂ)‖ = g N := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hg_nonneg hN_ge1)]
      have hsum_eq :
          ∑ k ∈ Finset.Ico (q + 1) N, ‖((g (k : ℝ) : ℝ) : ℂ) - ((g ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ =
            g (q + 1 : ℕ) - g N := by
        have hterm_eq :
            ∀ k ∈ Finset.Ico (q + 1) N,
              ‖((g (k : ℝ) : ℝ) : ℂ) - ((g ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ =
                g (k : ℝ) - g ((k + 1 : ℕ) : ℝ) := by
          intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk_mem : (k : ℝ) ∈ Set.Ici (Real.exp (ℓ / σ)) :=
            hq_exp.trans (by exact_mod_cast (by omega : q ≤ k))
          have hk1_mem : ((k + 1 : ℕ) : ℝ) ∈ Set.Ici (Real.exp (ℓ / σ)) :=
            hq_exp.trans (by exact_mod_cast (by omega : q ≤ k + 1))
          have hgk_ge : g ((k + 1 : ℕ) : ℝ) ≤ g (k : ℝ) :=
            hanti hk_mem hk1_mem (by exact_mod_cast Nat.le_succ k)
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgk_ge)]
        rw [Finset.sum_congr rfl hterm_eq]
        have htele :
            ∑ k ∈ Finset.Ico (q + 1) N, (g (k : ℝ) - g ((k + 1 : ℕ) : ℝ)) =
              -(∑ k ∈ Finset.Ico (q + 1) N, (g ((k + 1 : ℕ) : ℝ) - g (k : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [htele, Finset.sum_Ico_sub (fun k : ℕ ↦ g (k : ℝ)) hN]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [hnormN, hsum_eq]
      have hq_mem : (q : ℝ) ∈ Set.Ici (Real.exp (ℓ / σ)) := hq_exp
      have hq1_mem : ((q + 1 : ℕ) : ℝ) ∈ Set.Ici (Real.exp (ℓ / σ)) :=
        hq_exp.trans (by exact_mod_cast Nat.le_succ q)
      have hq1_le : g ((q + 1 : ℕ) : ℝ) ≤ g (q : ℝ) :=
        hanti hq_mem hq1_mem (by exact_mod_cast Nat.le_succ q)
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel] using hq1_le
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h1_lt_logq : 1 < Real.log q := by
      have hq3_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hexp1 : Real.exp 1 < (q : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log q := Real.log_lt_log (Real.exp_pos 1) hexp1
    have hB_nonneg : 0 ≤ 2 * Real.sqrt q * (1 + Real.log q) := by positivity
    have hpow_eq : Real.sqrt q / (q : ℝ) ^ σ = (q : ℝ) ^ (1 / 2 - σ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hq_pos]
    have hgq : 0 ≤ g q := hg_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    calc
      ‖∑ n ∈ Finset.Ico (q + 1) (N + 1), (χ n : ℂ) * ((g n : ℝ) : ℂ)‖
        ≤ 2 * Real.sqrt q * (1 + Real.log q) *
            (‖((g ((N + 1 - 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ +
              ∑ k ∈ Finset.Ico (q + 1) (N + 1 - 1),
                ‖((g (k : ℝ) : ℝ) : ℂ) - ((g ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖) := habel
      _ ≤ 2 * Real.sqrt q * (1 + Real.log q) * g q := mul_le_mul_of_nonneg_left hvar hB_nonneg
      _ ≤ 2 * Real.sqrt q * (2 * Real.log q) * g q := by
          gcongr
          linarith
      _ = 4 * (Real.sqrt q / (q : ℝ) ^ σ) * ((Real.log q) ^ ℓ * Real.log q) := by
          dsimp only [g]
          ring
      _ = 4 * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) := by
          rw [hpow_eq, ← pow_succ]
  exact le_of_tendsto htend hev

/-- **Truncated Dirichlet series approximation for $L^{(\ell)}(\sigma, \chi)$**: for any
$\ell \in \mathbb{N}$ and $\sigma \in (1/2, 1)$, there exist $C > 0$ and $Q \ge 3$ such that for
every modulus $q \ge Q$ and every non-principal character $\chi \pmod q$,
$\|(-1)^\ell L^{(\ell)}(\sigma, \chi) - P_\ell(\chi)\| \le C q^{1/2-\sigma}
(\log q)^{\ell+1}$. -/
theorem norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le (ℓ : ℕ) {σ : ℝ}
    (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ, 3 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ‖ ≤
          C * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) := by
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ_hi
  refine ⟨4 + (1 - σ), add_pos (by norm_num) h1mσ,
    max 3 (Nat.ceil (Real.exp (ℓ / σ)) + 1), le_max_left _ _, ?_⟩
  intro q hq _ χ hχ
  have hbase := norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le_explicit ℓ hσ_lo hq hχ
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog_nonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hrhs_nonneg : 0 ≤ (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) :=
    mul_nonneg (Real.rpow_nonneg hq_pos.le _) (pow_nonneg hlog_nonneg _)
  have h4le : (4 : ℝ) ≤ 4 + (1 - σ) := le_add_of_nonneg_right h1mσ.le
  calc
    ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ χ.LFunction (σ : ℂ) - truncDerivPoly ℓ σ χ‖
      ≤ 4 * ((q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1)) := by
          simpa only [mul_assoc] using hbase
    _ ≤ (4 + (1 - σ)) * ((q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1)) :=
        mul_le_mul_of_nonneg_right h4le hrhs_nonneg
    _ = (4 + (1 - σ)) * (q : ℝ) ^ (1 / 2 - σ) * (Real.log q) ^ (ℓ + 1) := by ring

/-! ### Long Resonator Cutoff $Y = \eta \log q \log\log q$ -/

/-- The long-resonator prime cutoff $Y = \eta \log q \log\log q$. -/
noncomputable def resonatorCutoff (η : ℝ) (q : ℕ) : ℝ :=
  η * Real.log q * Real.log (Real.log q)

/-- Definitional unfolding of `DirichletCharacter.resonatorCutoff`. -/
theorem resonatorCutoff_def (η : ℝ) (q : ℕ) :
    resonatorCutoff η q = η * Real.log q * Real.log (Real.log q) :=
  rfl

private lemma one_lt_log_log_of_sixteen_le {q : ℕ} (hq : 16 ≤ q) :
    1 < Real.log (Real.log q) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h16pos : (0 : ℝ) < 16 := by norm_num
  have hlog16 : Real.log (16 : ℕ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hexp1_lt_log16 : Real.exp 1 < Real.log (16 : ℕ) := by
    rw [hlog16]
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hlog_le : Real.log (16 : ℕ) ≤ Real.log q :=
    Real.log_le_log h16pos (by exact_mod_cast hq)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.log q) :=
        Real.log_lt_log (Real.exp_pos 1) (hexp1_lt_log16.trans_le hlog_le)

/-- For $\eta > 0$ and $q \ge 16$, the resonator cutoff $Y = \eta \log q \log\log q$ is strictly
positive. -/
theorem resonatorCutoff_pos {η : ℝ} (hη : 0 < η) {q : ℕ} (hq : 16 ≤ q) :
    0 < resonatorCutoff η q := by
  have hloglog : 1 < Real.log (Real.log q) := one_lt_log_log_of_sixteen_le hq
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [resonatorCutoff_def]
  positivity

/-- For any $\eta > 0$, the resonator cutoff `DirichletCharacter.resonatorCutoff η q` tends to
$+\infty$ as $q \to \infty$. -/
theorem tendsto_resonatorCutoff_atTop {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (resonatorCutoff η) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun q : ℕ ↦ Real.log q) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun q : ℕ ↦ Real.log (Real.log q)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hmul : resonatorCutoff η = fun q : ℕ ↦ η * (Real.log q * Real.log (Real.log q)) := by
    ext q
    rw [resonatorCutoff_def]
    ring
  rw [hmul]
  exact Filter.Tendsto.const_mul_atTop hη (hlog.atTop_mul_atTop₀ hloglog)

/-- The resonator cutoff grows sublinearly: `resonatorCutoff η q / q → 0` as $q \to \infty$. -/
theorem tendsto_resonatorCutoff_div_id_zero (η : ℝ) :
    Filter.Tendsto (fun q : ℕ ↦ resonatorCutoff η q / q) Filter.atTop (nhds 0) := by
  have hhalf :
      Filter.Tendsto (fun q : ℕ ↦ Real.log q / (q : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hsq :
      Filter.Tendsto (fun q : ℕ ↦ (Real.log q / (q : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
        Filter.atTop (nhds 0) := by
    simpa using hhalf.pow 2
  have hmid :
      Filter.Tendsto (fun q : ℕ ↦ Real.log q * Real.log (Real.log q) / q)
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 16] with q hq
      have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hloglog : 0 < Real.log (Real.log q) :=
        zero_lt_one.trans (one_lt_log_log_of_sixteen_le hq)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 16] with q hq
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hloglog_le : Real.log (Real.log q) ≤ Real.log q :=
        (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      have hpow_sq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        norm_num
      rw [div_pow, hpow_sq, sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hloglog_le hlog_pos.le) hq_pos.le
  simpa [resonatorCutoff_def, mul_div_assoc, mul_assoc] using hmid.const_mul η

/-- For $\eta > 0$, $\log(\eta \log q \log\log q) / \log\log q \to 1$ as $q \to \infty$. -/
theorem tendsto_log_resonatorCutoff_div_log_log {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun q : ℕ ↦ Real.log (resonatorCutoff η q) / Real.log (Real.log q))
      Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun q : ℕ ↦ Real.log q) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun q : ℕ ↦ Real.log (Real.log q)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have ht1 : Filter.Tendsto (fun q : ℕ ↦ Real.log η / Real.log (Real.log q))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hloglog
  have ht2 :
      Filter.Tendsto (fun q : ℕ ↦ Real.log (Real.log (Real.log q)) / Real.log (Real.log q))
        Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hloglog
  have hsum :
      Filter.Tendsto
        (fun q : ℕ ↦
          Real.log η / Real.log (Real.log q) + 1 +
            Real.log (Real.log (Real.log q)) / Real.log (Real.log q))
        Filter.atTop (nhds (0 + 1 + 0)) :=
    (ht1.add tendsto_const_nhds).add ht2
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 16] with q hq
  have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hloglog_pos : 0 < Real.log (Real.log q) :=
    zero_lt_one.trans (one_lt_log_log_of_sixteen_le hq)
  rw [resonatorCutoff_def, Real.log_mul (mul_pos hη hlog_pos).ne' hloglog_pos.ne',
    Real.log_mul hη.ne' hlog_pos.ne']
  field_simp [hloglog_pos.ne']

/-! ### Completely Multiplicative Resonator Coefficients $r(n)$ -/

/-- The completely multiplicative resonator coefficient function $r : \mathbb{N} \to \mathbb{R}$
taking $r(p) = 1/2$ for primes $p \le Y$ and $r(p) = 0$ for primes $p > Y$, bundled as a
`MonoidWithZeroHom`. -/
noncomputable def resonatorCoeff (Y : ℝ) : ℕ →*₀ ℝ where
  toFun n :=
    if n = 0 then 0
    else if ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y then
      (1 / 2 : ℝ) ^ (∑ p ∈ n.primeFactors, n.factorization p)
    else 0
  map_zero' := rfl
  map_one' := by
    simp [Nat.primeFactors_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [hm, hn, hmn, ↓reduceIte]
    have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors := Nat.primeFactors_mul hm hn
    by_cases hYmn : ∀ p ∈ (m * n).primeFactors, (p : ℝ) ≤ Y
    · have hYm : ∀ p ∈ m.primeFactors, (p : ℝ) ≤ Y := fun p hp ↦
        hYmn p (hpf ▸ Finset.mem_union_left _ hp)
      have hYn : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y := fun p hp ↦
        hYmn p (hpf ▸ Finset.mem_union_right _ hp)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hYmn).elim, ite_eq_left_iff.mpr fun h ↦ (h hYm).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hYn).elim, ← pow_add]
      congr 1
      have hm_sub : m.primeFactors ⊆ m.primeFactors ∪ n.primeFactors := Finset.subset_union_left
      have hn_sub : n.primeFactors ⊆ m.primeFactors ∪ n.primeFactors := Finset.subset_union_right
      have hsm :
          ∑ p ∈ m.primeFactors, m.factorization p =
            ∑ p ∈ m.primeFactors ∪ n.primeFactors, m.factorization p := by
        refine Finset.sum_subset hm_sub fun p _ hp ↦ ?_
        exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hsn :
          ∑ p ∈ n.primeFactors, n.factorization p =
            ∑ p ∈ m.primeFactors ∪ n.primeFactors, n.factorization p := by
        refine Finset.sum_subset hn_sub fun p _ hp ↦ ?_
        exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hpf, hsm, hsn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    · have hnot :
          ¬ (∀ p ∈ m.primeFactors, (p : ℝ) ≤ Y) ∨ ¬ (∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y) := by
        by_contra! hboth
        apply hYmn
        intro p hp
        rw [hpf, Finset.mem_union] at hp
        exact hp.elim (hboth.1 p) (hboth.2 p)
      rw [ite_eq_right_iff.mpr fun h ↦ (hYmn h).elim]
      rcases hnot with hm_bad | hn_bad
      · rw [ite_eq_right_iff.mpr fun h ↦ (hm_bad h).elim, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hn_bad h).elim, mul_zero]

/-- Definitional unfolding of `DirichletCharacter.resonatorCoeff`. -/
theorem resonatorCoeff_def (Y : ℝ) (n : ℕ) :
    resonatorCoeff Y n =
      if n = 0 then 0
      else if ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y then
        (1 / 2 : ℝ) ^ (∑ p ∈ n.primeFactors, n.factorization p)
      else 0 :=
  rfl

/-- Evaluation of `resonatorCoeff Y` at `0`. -/
@[simp, grind =]
theorem resonatorCoeff_zero (Y : ℝ) : resonatorCoeff Y 0 = 0 :=
  map_zero (resonatorCoeff Y)

/-- Evaluation of `resonatorCoeff Y` at `1`. -/
@[simp, grind =]
theorem resonatorCoeff_one (Y : ℝ) : resonatorCoeff Y 1 = 1 :=
  map_one (resonatorCoeff Y)

/-- Complete multiplicativity of `resonatorCoeff Y`. -/
@[simp, grind =]
theorem resonatorCoeff_mul (Y : ℝ) (m n : ℕ) :
    resonatorCoeff Y (m * n) = resonatorCoeff Y m * resonatorCoeff Y n :=
  map_mul (resonatorCoeff Y) m n

/-- At a prime $p \le Y$, `resonatorCoeff Y p = 1 / 2`. -/
theorem resonatorCoeff_prime_of_le {Y : ℝ} {p : ℕ} (hp : p.Prime) (hpY : (p : ℝ) ≤ Y) :
    resonatorCoeff Y p = 1 / 2 := by
  rw [resonatorCoeff_def]
  simp [hp.ne_zero, hp.primeFactors, hpY, hp.factorization_self]

/-- At a prime $p > Y$, `resonatorCoeff Y p = 0`. -/
theorem resonatorCoeff_prime_of_gt {Y : ℝ} {p : ℕ} (hp : p.Prime) (hpY : Y < p) :
    resonatorCoeff Y p = 0 := by
  rw [resonatorCoeff_def]
  simp [hp.ne_zero, hp.primeFactors, not_le.mpr hpY]

/-- Nonnegativity of `resonatorCoeff Y n`. -/
theorem resonatorCoeff_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ resonatorCoeff Y n := by
  rw [resonatorCoeff_def]
  split_ifs <;> positivity

/-- Every resonator coefficient satisfies `resonatorCoeff Y n ≤ 1`. -/
theorem resonatorCoeff_le_one (Y : ℝ) (n : ℕ) : resonatorCoeff Y n ≤ 1 := by
  rw [resonatorCoeff_def]
  split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact zero_le_one

/-- If a prime $p > Y$ divides $n$, then `resonatorCoeff Y n = 0`. -/
theorem resonatorCoeff_eq_zero_of_dvd_of_gt {Y : ℝ} {p n : ℕ} (hp : p.Prime) (hpY : Y < p)
    (hpn : p ∣ n) : resonatorCoeff Y n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact resonatorCoeff_zero Y
  · have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    rw [resonatorCoeff_def, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
      ite_eq_right_iff.mpr fun hall ↦ (not_le_of_gt hpY (hall p hp_mem)).elim]

/-- For a prime modulus $q > Y$, any $n$ with `resonatorCoeff Y n ≠ 0` is a unit modulo $q$. -/
theorem isUnit_of_resonatorCoeff_ne_zero {Y : ℝ} {q n : ℕ} (hq : q.Prime) (hqY : Y < q)
    (hn : resonatorCoeff Y n ≠ 0) : IsUnit (n : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hqn
  exact hn (resonatorCoeff_eq_zero_of_dvd_of_gt hq hqY hqn)

private lemma resonatorCoeff_eq_zero_of_notMem_smoothNumbers (Y : ℝ) {n : ℕ}
    (hn : n ∉ (⌊max Y 0⌋₊ + 1).smoothNumbers) : resonatorCoeff Y n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact resonatorCoeff_zero Y
  · rw [Nat.mem_smoothNumbers'] at hn
    push Not at hn
    obtain ⟨p, hp, hpn, hNp⟩ := hn
    have hp_gt : max Y 0 < p := by
      by_contra! hle
      have : p ≤ ⌊max Y 0⌋₊ := Nat.le_floor hle
      omega
    exact resonatorCoeff_eq_zero_of_dvd_of_gt hp ((le_max_left Y 0).trans_lt hp_gt) hpn

private lemma summable_resonatorCoeff (Y : ℝ) : Summable (resonatorCoeff Y) := by
  let N : ℕ := ⌊max Y 0⌋₊ + 1
  have hp_lt : ∀ {p : ℕ}, p.Prime → ‖(resonatorCoeff Y).toMonoidHom p‖ < 1 := by
    intro p hp
    change ‖resonatorCoeff Y p‖ < 1
    rw [Real.norm_of_nonneg (resonatorCoeff_nonneg Y p)]
    by_cases hpY : (p : ℝ) ≤ Y
    · rw [resonatorCoeff_prime_of_le hp hpY]; norm_num
    · rw [resonatorCoeff_prime_of_gt hp (lt_of_not_ge hpY)]; norm_num
  have hsub : Summable (fun m : N.smoothNumbers ↦ resonatorCoeff Y m) := by
    simpa [Real.norm_of_nonneg (resonatorCoeff_nonneg Y _)] using
      (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp_lt N).1
  have hsupp : Function.support (resonatorCoeff Y) ⊆ N.smoothNumbers := by
    intro n hn
    by_contra hn_mem
    exact hn (resonatorCoeff_eq_zero_of_notMem_smoothNumbers Y hn_mem)
  have hind : Summable (N.smoothNumbers.indicator (resonatorCoeff Y)) :=
    summable_subtype_iff_indicator.mp hsub
  simpa [Set.indicator_eq_self.mpr hsupp] using hind

/-! ### The Resonator $R(\chi)$ and Auxiliary Series $F(\tau)$ -/

/-- The long resonator $R(\chi) = \sum_{n \ge 1} r(n) \chi(n)$. -/
noncomputable def resonator {q : ℕ} (Y : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑' n : ℕ, (resonatorCoeff Y n : ℂ) * χ n

/-- Definitional unfolding of `DirichletCharacter.resonator`. -/
theorem resonator_def {q : ℕ} (Y : ℝ) (χ : DirichletCharacter ℂ q) :
    resonator Y χ = ∑' n : ℕ, (resonatorCoeff Y n : ℂ) * χ n :=
  rfl

/-- Absolute summability of $\sum_{n \ge 1} r(n) a(n) n^{-\tau}$ for any $\tau \ge 0$ and any
sequence $a : \mathbb{N} \to \mathbb{C}$ with $\|a(n)\| \le 1$. -/
theorem summable_resonatorCoeff_mul_cpow_neg (Y : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖(resonatorCoeff Y n : ℂ) * a n / (n : ℂ) ^ (τ : ℂ)‖) := by
  refine (summable_resonatorCoeff Y).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ τ := Real.one_le_rpow (by exact_mod_cast hn_pos) hτ
    have hnorm_cpow : ‖(n : ℂ) ^ (τ : ℂ)‖ = (n : ℝ) ^ τ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.ofReal_re]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (resonatorCoeff_nonneg Y n),
      hnorm_cpow]
    calc
      resonatorCoeff Y n * ‖a n‖ / (n : ℝ) ^ τ
        ≤ resonatorCoeff Y n * 1 / 1 := by
          refine div_le_div₀ (mul_nonneg (resonatorCoeff_nonneg Y n) zero_le_one)
            (mul_le_mul_of_nonneg_left (ha n) (resonatorCoeff_nonneg Y n)) zero_lt_one hpow_ge
      _ = resonatorCoeff Y n := by ring

/-- Norm summability of the resonator series $R(\chi)$. -/
theorem summable_norm_resonatorCoeff_mul_char {q : ℕ} (Y : ℝ) (χ : DirichletCharacter ℂ q) :
    Summable (fun n : ℕ ↦ ‖(resonatorCoeff Y n : ℂ) * χ n‖) := by
  simpa only [Complex.ofReal_zero, Complex.cpow_zero, div_one] using
    summable_resonatorCoeff_mul_cpow_neg Y le_rfl (fun n ↦ χ.norm_le_one n)

/-- Unconditional summability of the resonator series $R(\chi)$. -/
theorem summable_resonatorCoeff_mul_char {q : ℕ} (Y : ℝ) (χ : DirichletCharacter ℂ q) :
    Summable (fun n : ℕ ↦ (resonatorCoeff Y n : ℂ) * χ n) :=
  (summable_norm_resonatorCoeff_mul_char Y χ).of_norm

private lemma tsum_eq_prod_primesLE_of_smooth_support {F : Type*} [NormedField F] [CompleteSpace F]
    (f : ℕ →*₀ F) (Y : ℝ) (hf : ∀ {p : ℕ}, p.Prime → ‖f.toMonoidHom p‖ < 1)
    (hsupp : ∀ {n : ℕ}, n ∉ (⌊Y⌋₊ + 1).smoothNumbers → f n = 0) :
    ∑' n : ℕ, f n = ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - f p)⁻¹ := by
  have hhas :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (⌊Y⌋₊ + 1)).2
  have hsub : Function.support (fun n ↦ f n) ⊆ (⌊Y⌋₊ + 1).smoothNumbers := by
    intro n hn
    by_contra hn_mem
    exact hn (hsupp hn_mem)
  have htsum : ∑' n : ℕ, f n = ∑' m : (⌊Y⌋₊ + 1).smoothNumbers, f m :=
    (tsum_subtype_eq_of_support_subset hsub).symm
  have hprod : ∑' m : (⌊Y⌋₊ + 1).smoothNumbers, f m = ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - f p)⁻¹ :=
    hhas.tsum_eq
  exact htsum.trans hprod

/-- Euler product factorization of $R(\chi)$ for $Y \ge 0$ in terms of $r(p) \chi(p)$. -/
theorem resonator_eq_prod {q : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (χ : DirichletCharacter ℂ q) :
    resonator Y χ = ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (resonatorCoeff Y p : ℂ) * χ p)⁻¹ := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n ↦ (resonatorCoeff Y n : ℂ) * χ n
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n ↦ by
        rw [resonatorCoeff_mul, Complex.ofReal_mul, Nat.cast_mul, map_mul]
        ring }
  have hp_lt : ∀ {p : ℕ}, p.Prime → ‖f.toMonoidHom p‖ < 1 := by
    intro p hp
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (resonatorCoeff_nonneg Y p)]
    have hr_le : resonatorCoeff Y p ≤ 1 / 2 := by
      by_cases hpY : (p : ℝ) ≤ Y
      · rw [resonatorCoeff_prime_of_le hp hpY]
      · rw [resonatorCoeff_prime_of_gt hp (lt_of_not_ge hpY)]; norm_num
    calc
      resonatorCoeff Y p * ‖χ p‖ ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul hr_le (χ.norm_le_one p) (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  have hsupp : ∀ {n : ℕ}, n ∉ (⌊Y⌋₊ + 1).smoothNumbers → f n = 0 := by
    intro n hn_mem
    have hmax : max Y 0 = Y := max_eq_left hY
    have hn_mem' : n ∉ (⌊max Y 0⌋₊ + 1).smoothNumbers := by simpa [hmax] using hn_mem
    simp [f, resonatorCoeff_eq_zero_of_notMem_smoothNumbers Y hn_mem']
  rw [resonator_def]
  exact tsum_eq_prod_primesLE_of_smooth_support f Y hp_lt hsupp

/-- Euler product factorization $R(\chi) = \prod_{p \le Y} (1 - \chi(p)/2)^{-1}$ for $Y \ge 0$. -/
theorem resonator_eq_prod_half {q : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (χ : DirichletCharacter ℂ q) :
    resonator Y χ = ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - χ p / 2)⁻¹ := by
  rw [resonator_eq_prod hY χ]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp (Nat.le_of_mem_primesLE hp)
  rw [resonatorCoeff_prime_of_le hp_prime hpY, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- For a prime modulus $q > Y \ge 0$, the principal resonator satisfies
$\|R(\chi_0)\|^2 = 4^{\pi(Y)}$. -/
theorem norm_resonator_one_sq {q : ℕ} (hq : q.Prime) {Y : ℝ} (hY : 0 ≤ Y) (hYq : Y < q) :
    ‖resonator Y (1 : DirichletCharacter ℂ q)‖ ^ 2 = (4 : ℝ) ^ Nat.primeCounting ⌊Y⌋₊ := by
  rw [resonator_eq_prod_half hY]
  have hprod :
      ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (1 : DirichletCharacter ℂ q) p / 2)⁻¹ =
        (2 : ℂ) ^ Nat.primeCounting ⌊Y⌋₊ := by
    have hterm :
        ∀ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (1 : DirichletCharacter ℂ q) p / 2)⁻¹ = (2 : ℂ) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp (Nat.le_of_mem_primesLE hp)
      have hp_lt_q : p < q := by exact_mod_cast hpY.trans_lt hYq
      have hunit : IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hq.coprime_iff_not_dvd]
        exact Nat.not_dvd_of_pos_of_lt hp_prime.pos hp_lt_q
      rw [MulChar.one_apply hunit]
      norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.primesLE_card_eq_primeCounting]
  rw [hprod, norm_pow, Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The auxiliary resonator Dirichlet series $F(\tau) = \sum_{k \ge 1} r(k)\,k^{-\tau}$. -/
noncomputable def resonatorZeta (Y τ : ℝ) : ℝ :=
  ∑' k : ℕ, resonatorCoeff Y k / (k : ℝ) ^ τ

/-- Definitional unfolding of `DirichletCharacter.resonatorZeta`. -/
theorem resonatorZeta_def (Y τ : ℝ) :
    resonatorZeta Y τ = ∑' k : ℕ, resonatorCoeff Y k / (k : ℝ) ^ τ :=
  rfl

/-- Summability of $r(k)\,k^{-\tau}$ over $k \in \mathbb{N}$ for every $\tau \ge 0$. -/
theorem summable_resonatorCoeff_div_rpow (Y : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Summable (fun k : ℕ ↦ resonatorCoeff Y k / (k : ℝ) ^ τ) := by
  have h := summable_resonatorCoeff_mul_cpow_neg Y hτ (a := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)
  refine h.congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hnorm_cpow : ‖(k : ℂ) ^ (τ : ℂ)‖ = (k : ℝ) ^ τ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
        Complex.ofReal_re]
    rw [mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (resonatorCoeff_nonneg Y k),
      hnorm_cpow]

/-- Euler product factorization $F(\tau) = \prod_{p \le Y} (1 - \frac{1}{2 p^\tau})^{-1}$ for
$Y \ge 0$ and $\tau \ge 0$. -/
theorem resonatorZeta_eq_prod {Y τ : ℝ} (hY : 0 ≤ Y) (hτ : 0 ≤ τ) :
    resonatorZeta Y τ = ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - 1 / (2 * (p : ℝ) ^ τ))⁻¹ := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun k ↦ resonatorCoeff Y k / (k : ℝ) ^ τ
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n ↦ by
        rw [resonatorCoeff_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), div_mul_div_comm] }
  have hp_lt : ∀ {p : ℕ}, p.Prime → ‖f.toMonoidHom p‖ < 1 := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ τ := Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) hτ
    have hf_nonneg : 0 ≤ f p :=
      div_nonneg (resonatorCoeff_nonneg Y p) (Real.rpow_nonneg hp_pos.le τ)
    have hr_le : resonatorCoeff Y p ≤ 1 / 2 := by
      by_cases hpY : (p : ℝ) ≤ Y
      · rw [resonatorCoeff_prime_of_le hp hpY]
      · rw [resonatorCoeff_prime_of_gt hp (lt_of_not_ge hpY)]; norm_num
    change ‖f p‖ < 1
    rw [Real.norm_of_nonneg hf_nonneg]
    calc
      resonatorCoeff Y p / (p : ℝ) ^ τ ≤ (1 / 2 : ℝ) / 1 :=
        div_le_div₀ (by norm_num) hr_le zero_lt_one hpow_ge
      _ < 1 := by norm_num
  have hsupp : ∀ {k : ℕ}, k ∉ (⌊Y⌋₊ + 1).smoothNumbers → f k = 0 := by
    intro k hk_mem
    have hmax : max Y 0 = Y := max_eq_left hY
    have hk_mem' : k ∉ (⌊max Y 0⌋₊ + 1).smoothNumbers := by simpa [hmax] using hk_mem
    simp [f, resonatorCoeff_eq_zero_of_notMem_smoothNumbers Y hk_mem']
  rw [resonatorZeta_def]
  change ∑' k : ℕ, f k = _
  rw [tsum_eq_prod_primesLE_of_smooth_support f Y hp_lt hsupp]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp (Nat.le_of_mem_primesLE hp)
  change (1 - resonatorCoeff Y p / (p : ℝ) ^ τ)⁻¹ = _
  rw [resonatorCoeff_prime_of_le hp_prime hpY]
  ring_nf

/-- Strict positivity $F(\tau) > 0$ for $Y \ge 0$ and $\tau \ge 0$. -/
theorem resonatorZeta_pos {Y τ : ℝ} (hY : 0 ≤ Y) (hτ : 0 ≤ τ) : 0 < resonatorZeta Y τ := by
  rw [resonatorZeta_eq_prod hY hτ]
  refine Finset.prod_pos fun p hp ↦ inv_pos.mpr ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hpow_ge : (1 : ℝ) ≤ (p : ℝ) ^ τ :=
    Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le) hτ
  have hdiv_le : 1 / (2 * (p : ℝ) ^ τ) ≤ 1 / 2 := by
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  linarith

/-- Summability of the logarithmically weighted resonator series
$\sum_{k \ge 1} (\log k)^\ell r(k)\,k^{-\sigma}$ for every $\sigma > 0$ and
$\ell \in \mathbb{N}$. -/
theorem summable_logPow_mul_resonatorCoeff_div_rpow (Y : ℝ) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ) :
    Summable (fun k : ℕ ↦ (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ) := by
  let δ : ℝ := σ / (2 * ((ℓ : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hsum_half :
      Summable (fun k : ℕ ↦ (δ ^ ℓ)⁻¹ * (resonatorCoeff Y k / (k : ℝ) ^ (σ / 2))) :=
    (summable_resonatorCoeff_div_rpow Y (by linarith)).mul_left (δ ^ ℓ)⁻¹
  refine hsum_half.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      exact div_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hk1) ℓ)
        (resonatorCoeff_nonneg Y k)) (Real.rpow_nonneg (zero_le_one.trans hk1) σ)
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk1
      have hlog_nonneg : 0 ≤ Real.log k := Real.log_nonneg hk1
      have hlog_le : Real.log k ≤ (k : ℝ) ^ δ / δ := by
        have h1 : δ * Real.log k = Real.log ((k : ℝ) ^ δ) := by
          rw [Real.log_rpow hk_pos δ]
        have h2 : Real.log ((k : ℝ) ^ δ) ≤ (k : ℝ) ^ δ :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos δ)).trans (by linarith)
        exact (le_div_iff₀ hδ).mpr (by linarith)
      have hpow_le : (Real.log k) ^ ℓ ≤ (k : ℝ) ^ (σ / 2) / δ ^ ℓ := by
        have h1 : (Real.log k) ^ ℓ ≤ ((k : ℝ) ^ δ / δ) ^ ℓ := pow_le_pow_left₀ hlog_nonneg hlog_le ℓ
        have h2 : ((k : ℝ) ^ δ / δ) ^ ℓ = (k : ℝ) ^ (δ * ℓ) / δ ^ ℓ := by
          rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ δ) ℓ, ← Real.rpow_mul hk_pos.le]
        have hδℓ : δ * ℓ ≤ σ / 2 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        have h3 : (k : ℝ) ^ (δ * ℓ) ≤ (k : ℝ) ^ (σ / 2) :=
          Real.rpow_le_rpow_of_exponent_le hk1 hδℓ
        exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 (pow_nonneg hδ.le ℓ))
      have hpow_split : (k : ℝ) ^ σ = (k : ℝ) ^ (σ / 2) * (k : ℝ) ^ (σ / 2) := by
        rw [← Real.rpow_add hk_pos, add_halves]
      have hk_half_pos : 0 < (k : ℝ) ^ (σ / 2) := Real.rpow_pos_of_pos hk_pos (σ / 2)
      calc
        (Real.log k) ^ ℓ * resonatorCoeff Y k / (k : ℝ) ^ σ
          ≤ ((k : ℝ) ^ (σ / 2) / δ ^ ℓ) * resonatorCoeff Y k / (k : ℝ) ^ σ := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_le (resonatorCoeff_nonneg Y k))
              (Real.rpow_nonneg hk_pos.le σ)
        _ = (δ ^ ℓ)⁻¹ * (resonatorCoeff Y k / (k : ℝ) ^ (σ / 2)) := by
            rw [hpow_split]
            field_simp [hk_half_pos.ne', hδ.ne']

/-! ### Concrete Sanity and Non-Vacuity Witnesses -/

/-- Sanity check on `resonatorCoeff`: $r(6) = 1/4$ when $Y = 3$ (since $6 = 2 \cdot 3$ with
primes $2, 3 \le 3$). -/
theorem resonatorCoeff_three_six : resonatorCoeff 3 6 = 1 / 4 := by
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h6, resonatorCoeff_mul, resonatorCoeff_prime_of_le Nat.prime_two (by norm_num),
    resonatorCoeff_prime_of_le Nat.prime_three (by norm_num)]
  norm_num

/-- Sanity check on `resonatorCoeff`: $r(5) = 0$ when $Y = 3$ (since $5 > 3$ is prime). -/
theorem resonatorCoeff_three_five : resonatorCoeff 3 5 = 0 :=
  resonatorCoeff_prime_of_gt (by decide) (by norm_num)

/-- Non-vacuity witness instantiating `norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le` at
$\ell = 1$ and $\sigma = 3/4$ on a concrete non-principal character modulo $3 Q$ lifted from a
non-principal character modulo $3$. -/
theorem exists_truncDerivPoly_witness :
    ∃ (C : ℝ) (_ : 0 < C) (q : ℕ) (_ : 3 ≤ q) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      χ ≠ 1 ∧
        ‖(-1 : ℂ) ^ 1 * iteratedDeriv 1 χ.LFunction ((3 / 4 : ℝ) : ℂ) -
            truncDerivPoly 1 (3 / 4) χ‖ ≤
          C * (q : ℝ) ^ (1 / 2 - (3 / 4 : ℝ)) * (Real.log q) ^ 2 := by
  obtain ⟨C, hC, Q, hQ, hbound⟩ :=
    norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le 1 (σ := 3 / 4) (by norm_num) (by norm_num)
  obtain ⟨χ₃, hχ₃⟩ :=
    exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 3) (a := (2 : ZMod 3)) (by decide)
  have hχ₃_ne : χ₃ ≠ 1 := by
    intro h1
    rw [h1, MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))] at hχ₃
    exact hχ₃ rfl
  let q : ℕ := 3 * Q
  have hq3 : 3 ≤ q := by omega
  have hqQ : Q ≤ q := by omega
  have hq_ne : NeZero q := ⟨by omega⟩
  let χ : DirichletCharacter ℂ q := changeLevel (dvd_mul_right 3 Q) χ₃
  have hχ_ne : χ ≠ 1 := by
    simpa [χ, changeLevel_eq_one_iff (dvd_mul_right 3 Q)] using hχ₃_ne
  exact ⟨C, hC, q, hq3, hq_ne, χ, hχ_ne, hbound q hqQ χ hχ_ne⟩

/-- Concrete modulus-$5$ non-vacuity witness for the explicit truncation error bound at
$\ell = 1$, $\sigma = 3 / 4$. -/
theorem exists_truncDerivPoly_modFive_witness :
    ∃ χ₅ : DirichletCharacter ℂ 5, χ₅ ≠ 1 ∧
      ‖(-1 : ℂ) ^ 1 * iteratedDeriv 1 χ₅.LFunction ((3 / 4 : ℝ) : ℂ) -
          truncDerivPoly 1 (3 / 4) χ₅‖ ≤
        4 * (5 : ℝ) ^ (1 / 2 - (3 / 4 : ℝ)) * (Real.log 5) ^ 2 := by
  obtain ⟨χ₅, hχ₅⟩ :=
    exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 5) (a := (2 : ZMod 5)) (by decide)
  have hχ₅_ne : χ₅ ≠ 1 := by
    intro h1
    rw [h1, MulChar.one_apply (by decide : IsUnit (2 : ZMod 5))] at hχ₅
    exact hχ₅ rfl
  have hexp_lt : Real.exp ((1 : ℕ) / (3 / 4 : ℝ)) < 4 := by
    have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow3 : (Real.exp ((1 : ℕ) / (3 / 4 : ℝ))) ^ 3 < (4 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have harg : (3 : ℕ) * ((1 : ℕ) / (3 / 4 : ℝ)) = 4 := by norm_num
      rw [harg]
      have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        simp [← Real.exp_nat_mul]
      rw [hexp4]
      calc
        (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
        _ < (4 : ℝ) ^ 3 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow3
  have hceil : Nat.ceil (Real.exp ((1 : ℕ) / (3 / 4 : ℝ))) + 1 ≤ 5 := by
    have hle4 : Nat.ceil (Real.exp ((1 : ℕ) / (3 / 4 : ℝ))) ≤ 4 := Nat.ceil_le.mpr hexp_lt.le
    omega
  exact ⟨χ₅, hχ₅_ne, norm_iteratedDeriv_LFunction_sub_truncDerivPoly_le_explicit 1
    (by norm_num) (max_le (by norm_num) hceil) hχ₅_ne⟩

end Papers.arxiv_2607_04084
