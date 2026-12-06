/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2610_19175.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Annihilating Euler Differential Operator and Single-Zero Integrals

This module formalizes the operator algebra of $\mathcal{E} = x \frac{\mathrm{d}}{\mathrm{d}x}$
and $\mathscr{D}_k = \mathcal{E} \prod_{j=1}^k (\mathcal{E} - 2j)$, its explicit kernel action on
$f_\gamma(x) = \log(1 + x^2 / \gamma^2)$, and the single-zero improper integrals used in Sections 3,
4, and 5 of Artur Kawalec, *Even and Odd Integer Values of the Secondary Zeta Function*
(`arXiv:2610.19175v1`):

* `annihilatingOp_add`, `annihilatingOp_const_mul`, `annihilatingOp_sub`, `annihilatingOp_congr`:
  linearity and local congruence of $\mathscr{D}_k$ built on `MeasureTheory.eulerHomogOp`.
* `eulerHomogOp_pow`, `eulerHomogOp_comm_annihilatingOp`, `annihilatingOp_even_pow_eq_zero`: action
  on monomials, commutativity of `MeasureTheory.eulerHomogOp` with $\mathscr{D}_k$, and
  annihilation of $x^{2m}$ for $1 \le m \le k$.
* `eulerHomogOp_comp_sq_div` and `annihilatingOp_singleZeroLog`: the substitution identity
  $\mathcal{E} = 2 t \frac{\mathrm{d}}{\mathrm{d}t}$ for $t = x^2/\gamma^2$ and the closed-form
  kernel formula
  $\mathscr{D}_k f_\gamma(x) = (-1)^k 2^{k+1} k! \, x^{2k+2} / (\gamma^2 + x^2)^{k+1}$.
* `integral_Ioi_x_div_sq_add_sq_pow`, `integrableOn_Ioi_annihilatingOp_singleZeroLog_even`,
  `integral_Ioi_annihilatingOp_singleZeroLog_even`: the single-zero even-index integral.
* `deriv_singleZeroRemainder`, `nonneg_neg_one_pow_mul_singleZeroRemainder`,
  `integrableOn_Ioi_singleZeroRemainder_div`, `integral_Ioi_singleZeroRemainder_div`,
  `integral_Ioi_singleZeroLog_sub_poly`: derivative, sign, integrability, and improper integral of
  the normalized Taylor remainder $r_k(y)$.
* `integral_Ioi_inv_sq_add_sq_pow`, `integral_Ioi_inv_sq_add_sq_pow_eq_gamma`,
  `integral_Ioi_annihilatingOp_singleZeroLog_odd`: the single-zero odd-index and beta integrals.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2610_19175

/-! ### 1. Operator algebra and annihilation of even monomials -/

/-- Local congruence of the annihilating operator $\mathscr{D}_k$. -/
theorem annihilatingOp_congr (k : ℕ) {f g : ℝ → ℝ} {x : ℝ} (hfg : f =ᶠ[𝓝 x] g) :
    annihilatingOp k f x = annihilatingOp k g x := by
  induction k generalizing x with
  | zero => exact eulerHomogOp_congr_nhds hfg
  | succ k ih =>
    simp only [annihilatingOp_succ_apply]
    have h_ev : annihilatingOp k f =ᶠ[𝓝 x] annihilatingOp k g := by
      filter_upwards [eventually_eventually_nhds.mpr hfg] with y hy using ih hy
    rw [eulerHomogOp_congr_nhds h_ev, ih hfg]

/-- Smoothness preservation for `MeasureTheory.eulerHomogOp` on `ℝ → ℝ`. -/
theorem contDiff_eulerHomogOp {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (MeasureTheory.eulerHomogOp f) := by
  have hderiv : ContDiff ℝ (n : WithTop ℕ∞) (deriv f) :=
    (contDiff_succ_iff_deriv.mp hf).2.2
  rw [MeasureTheory.eulerHomogOp_def]
  exact contDiff_id.smul hderiv

/-- Smoothness preservation for `annihilatingOp k`. -/
theorem contDiff_annihilatingOp (k n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n + k + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (annihilatingOp k f) := by
  induction k generalizing n with
  | zero =>
    simpa using contDiff_eulerHomogOp hf
  | succ k ih =>
    have hf' : ContDiff ℝ (((n + 1) + k + 1 : ℕ) : WithTop ℕ∞) f := by
      convert hf using 2
      omega
    have hk : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (annihilatingOp k f) := ih (n + 1) hf'
    have hk_n : ContDiff ℝ (n : WithTop ℕ∞) (annihilatingOp k f) :=
      hk.of_le (by exact_mod_cast Nat.le_succ n)
    change ContDiff ℝ (n : WithTop ℕ∞)
      (fun x ↦ MeasureTheory.eulerHomogOp (annihilatingOp k f) x -
        2 * ((k + 1 : ℕ) : ℝ) * annihilatingOp k f x)
    exact (contDiff_eulerHomogOp hk).sub (contDiff_const.mul hk_n)

/-- Differentiability of `annihilatingOp k f` when $f \in C^{k+2}(\mathbb{R})$. -/
theorem differentiable_annihilatingOp (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f) :
    Differentiable ℝ (annihilatingOp k f) := by
  have hf' : ContDiff ℝ ((1 + k + 1 : ℕ) : WithTop ℕ∞) f := by
    convert hf using 2
    omega
  exact (contDiff_annihilatingOp k 1 hf').differentiable one_ne_zero

/-- Additivity of $\mathscr{D}_k$ on $C^{k+1}$ functions. -/
theorem annihilatingOp_add (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g) (x : ℝ) :
    annihilatingOp k (fun t ↦ f t + g t) x = annihilatingOp k f x + annihilatingOp k g x := by
  induction k generalizing x with
  | zero =>
    exact MeasureTheory.eulerHomogOp_add (hf.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x)
  | succ k ih =>
    have hf1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hg1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g :=
      hg.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hfun : annihilatingOp k (fun t ↦ f t + g t) =
        annihilatingOp k f + annihilatingOp k g :=
      funext (fun t ↦ ih hf1 hg1 t)
    simp only [annihilatingOp_succ_apply, hfun]
    rw [MeasureTheory.eulerHomogOp_add (differentiable_annihilatingOp k hf x)
      (differentiable_annihilatingOp k hg x)]
    simp only [Pi.add_apply]
    ring

/-- Scalar homogeneity of $\mathscr{D}_k$ on $C^{k+1}$ functions. -/
theorem annihilatingOp_const_mul (k : ℕ) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f) (x : ℝ) :
    annihilatingOp k (fun t ↦ c * f t) x = c * annihilatingOp k f x := by
  induction k generalizing x with
  | zero =>
    simpa only [annihilatingOp_zero, Pi.smul_apply, smul_eq_mul] using
      congrFun (MeasureTheory.eulerHomogOp_fun_const_smul c f) x
  | succ k ih =>
    have hf1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hfun : annihilatingOp k (fun t ↦ c * f t) = fun t ↦ c * annihilatingOp k f t :=
      funext (fun t ↦ ih hf1 t)
    simp only [annihilatingOp_succ_apply, hfun]
    have hmul := congrFun (MeasureTheory.eulerHomogOp_fun_const_smul c (annihilatingOp k f)) x
    simp only [Pi.smul_apply, smul_eq_mul] at hmul
    rw [hmul]
    ring

/-- Subtractivity of $\mathscr{D}_k$ on $C^{k+1}$ functions. -/
theorem annihilatingOp_sub (k : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g) (x : ℝ) :
    annihilatingOp k (fun t ↦ f t - g t) x = annihilatingOp k f x - annihilatingOp k g x := by
  induction k generalizing x with
  | zero =>
    exact MeasureTheory.eulerHomogOp_sub (hf.differentiable one_ne_zero x)
      (hg.differentiable one_ne_zero x)
  | succ k ih =>
    have hf1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hg1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g :=
      hg.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have hfun : annihilatingOp k (fun t ↦ f t - g t) =
        annihilatingOp k f - annihilatingOp k g :=
      funext (fun t ↦ ih hf1 hg1 t)
    simp only [annihilatingOp_succ_apply, hfun]
    rw [MeasureTheory.eulerHomogOp_sub (differentiable_annihilatingOp k hf x)
      (differentiable_annihilatingOp k hg x)]
    simp only [Pi.sub_apply]
    ring

/-- Action of the centered Euler operator on monomials: $\mathcal{E}(x^n) = n x^n$. -/
theorem eulerHomogOp_pow (n : ℕ) (x : ℝ) :
    MeasureTheory.eulerHomogOp (fun t : ℝ ↦ t ^ n) x = (n : ℝ) * x ^ n := by
  cases n with
  | zero =>
    simp [MeasureTheory.eulerHomogOp_apply]
  | succ m =>
    rw [MeasureTheory.eulerHomogOp_apply, smul_eq_mul, (hasDerivAt_pow (m + 1) x).deriv]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Commutativity of `MeasureTheory.eulerHomogOp` with $\mathscr{D}_k$:
$\mathcal{E}(\mathscr{D}_k f)(x) = \mathscr{D}_k(\mathcal{E} f)(x)$. -/
theorem eulerHomogOp_comm_annihilatingOp (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f) (x : ℝ) :
    MeasureTheory.eulerHomogOp (annihilatingOp k f) x =
      annihilatingOp k (MeasureTheory.eulerHomogOp f) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hf_prev : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ (k + 2))
    have hk_diff : Differentiable ℝ (annihilatingOp k f) :=
      differentiable_annihilatingOp k hf_prev
    have hEk_diff : Differentiable ℝ (MeasureTheory.eulerHomogOp (annihilatingOp k f)) := by
      have hf' : ContDiff ℝ ((2 + k + 1 : ℕ) : WithTop ℕ∞) f := by
        convert hf using 2
        omega
      exact (contDiff_eulerHomogOp (contDiff_annihilatingOp k 2 hf')).differentiable one_ne_zero
    have hfun : MeasureTheory.eulerHomogOp (annihilatingOp k f) =
        annihilatingOp k (MeasureTheory.eulerHomogOp f) :=
      funext (fun t ↦ ih hf_prev t)
    change MeasureTheory.eulerHomogOp
      (MeasureTheory.eulerHomogOp (annihilatingOp k f) -
        fun y ↦ 2 * ((k + 1 : ℕ) : ℝ) * annihilatingOp k f y) x = _
    have hcm := congrFun (MeasureTheory.eulerHomogOp_fun_const_smul
      (2 * ((k + 1 : ℕ) : ℝ)) (annihilatingOp k f)) x
    simp only [Pi.smul_apply, smul_eq_mul] at hcm
    rw [MeasureTheory.eulerHomogOp_sub (hEk_diff x) ((hk_diff x).const_mul _),
      hcm, annihilatingOp_succ_apply, hfun]

/-- Explicit monomial eigenvalue formula for $\mathscr{D}_k$. -/
theorem annihilatingOp_pow (k n : ℕ) (x : ℝ) :
    annihilatingOp k (fun t ↦ t ^ n) x =
      (n : ℝ) * (∏ j ∈ Finset.Icc 1 k, ((n : ℝ) - 2 * (j : ℝ))) * x ^ n := by
  induction k generalizing x with
  | zero =>
    rw [annihilatingOp_zero, eulerHomogOp_pow]
    simp
  | succ k ih =>
    have hfun : annihilatingOp k (fun t ↦ t ^ n) =
        fun t ↦ ((n : ℝ) * ∏ j ∈ Finset.Icc 1 k, ((n : ℝ) - 2 * (j : ℝ))) * t ^ n :=
      funext (fun t ↦ ih t)
    simp only [annihilatingOp_succ_apply, hfun]
    have hcm := congrFun (MeasureTheory.eulerHomogOp_fun_const_smul
      ((n : ℝ) * ∏ j ∈ Finset.Icc 1 k, ((n : ℝ) - 2 * (j : ℝ))) (fun t : ℝ ↦ t ^ n)) x
    simp only [Pi.smul_apply, smul_eq_mul] at hcm
    rw [hcm, eulerHomogOp_pow]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnotmem]
    ring

/-- $\mathscr{D}_k$ annihilates every even monomial $x^{2m}$ with $1 \le m \le k$
(Sections 3 and 5). -/
theorem annihilatingOp_even_pow_eq_zero {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (x : ℝ) :
    annihilatingOp k (fun t ↦ t ^ (2 * m)) x = 0 := by
  rw [annihilatingOp_pow]
  have hmem : m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hm1, hmk⟩
  have hprod : ∏ j ∈ Finset.Icc 1 k, (((2 * m : ℕ) : ℝ) - 2 * (j : ℝ)) = 0 := by
    refine Finset.prod_eq_zero hmem ?_
    push_cast
    ring
  rw [hprod]
  ring

/-! ### 2. Single-zero kernel formula -/

/-- Substitution identity $\mathcal{E}(y \mapsto g(y^2 / \gamma^2))(x) =
2 (x^2 / \gamma^2) g'(x^2 / \gamma^2)$. -/
theorem eulerHomogOp_comp_sq_div {g : ℝ → ℝ} {γ x : ℝ}
    (hg : DifferentiableAt ℝ g (x ^ 2 / γ ^ 2)) :
    MeasureTheory.eulerHomogOp (fun y ↦ g (y ^ 2 / γ ^ 2)) x =
      2 * (x ^ 2 / γ ^ 2) * deriv g (x ^ 2 / γ ^ 2) := by
  have hu : HasDerivAt (fun y : ℝ ↦ y ^ 2 / γ ^ 2) (2 * x / γ ^ 2) x := by
    convert ((hasDerivAt_pow 2 x).div_const (γ ^ 2)) using 1
    simp
  have hcomp : HasDerivAt (fun y : ℝ ↦ g (y ^ 2 / γ ^ 2))
      (deriv g (x ^ 2 / γ ^ 2) * (2 * x / γ ^ 2)) x :=
    hg.hasDerivAt.comp x hu
  simp only [MeasureTheory.eulerHomogOp_apply, smul_eq_mul, hcomp.deriv]
  ring

private noncomputable def kernelRationalProfile (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) * (t ^ (k + 1) / (1 + t) ^ (k + 1))

private lemma hasDerivAt_pow_div_one_add_pow (k : ℕ) {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (1 + s) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * t ^ k / (1 + t) ^ (k + 2)) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
    simpa using hasDerivAt_pow (k + 1) t
  have hv : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (1 + t) ^ k) t := by
    convert (hasDerivAt_pow (k + 1) (1 + t)).comp t ((hasDerivAt_id t).const_add 1) using 1
    · rfl
    · simp
  have hv0 : (1 + t) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht
  convert hu.div hv hv0 using 1
  have hpow1 : (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ (1 + t) k
  have hpow2 : (1 + t) ^ (k + 2) = (1 + t) ^ k * (1 + t) ^ 2 := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, hpow1]
    ring
  have hpk0 : (1 + t) ^ k ≠ 0 := pow_ne_zero k ht
  rw [hpow1, hpow2]
  field_simp [hpk0, ht]
  ring

private lemma annihilatingOp_singleZeroLog_profile (k : ℕ) {γ : ℝ} (x : ℝ) :
    annihilatingOp k (singleZeroLog γ) x = kernelRationalProfile k (x ^ 2 / γ ^ 2) := by
  have ht_pos : ∀ y : ℝ, 0 < 1 + y ^ 2 / γ ^ 2 := fun y ↦ by positivity
  induction k generalizing x with
  | zero =>
    have hg : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t))
        (1 / (1 + x ^ 2 / γ ^ 2)) (x ^ 2 / γ ^ 2) := by
      convert ((hasDerivAt_id (x ^ 2 / γ ^ 2)).const_add 1).log (ht_pos x).ne' using 1
      · ext t
        simp
      · simp
    have hfun : singleZeroLog γ = fun y ↦ Real.log (1 + y ^ 2 / γ ^ 2) :=
      funext (singleZeroLog_def γ)
    rw [annihilatingOp_zero, hfun, eulerHomogOp_comp_sq_div hg.differentiableAt, hg.deriv]
    simp only [kernelRationalProfile, pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    ring
  | succ k ih =>
    have hfun : annihilatingOp k (singleZeroLog γ) =
        fun y ↦ kernelRationalProfile k (y ^ 2 / γ ^ 2) :=
      funext ih
    have hprof_deriv : HasDerivAt (kernelRationalProfile k)
        ((-1 : ℝ) ^ k * 2 ^ (k + 1) * ((k + 1).factorial : ℝ) *
          ((x ^ 2 / γ ^ 2) ^ k / (1 + x ^ 2 / γ ^ 2) ^ (k + 2))) (x ^ 2 / γ ^ 2) := by
      have hd := (hasDerivAt_pow_div_one_add_pow k (ht_pos x).ne').const_mul
        ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ))
      convert hd using 1
      · rfl
      · rw [Nat.factorial_succ, Nat.cast_mul]
        ring
    rw [annihilatingOp_succ_apply, hfun, eulerHomogOp_comp_sq_div hprof_deriv.differentiableAt,
      hprof_deriv.deriv]
    simp only [kernelRationalProfile, Nat.factorial_succ, Nat.cast_mul]
    set t := x ^ 2 / γ ^ 2
    have ht1 : 1 + t ≠ 0 := (ht_pos x).ne'
    have hpow : (1 + t) ^ (k + 2) = (1 + t) ^ (k + 1) * (1 + t) := pow_succ (1 + t) (k + 1)
    have hpow_k1 : (1 + t) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht1
    have hpow_k2 : (1 + t) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) ht1
    have ht_pow1 : t ^ (k + 1) = t * t ^ k := by rw [pow_succ']
    have ht_pow2 : t ^ (k + 2) = t * t ^ (k + 1) := by rw [pow_succ']
    rw [hpow, ht_pow1, ht_pow2]
    field_simp [hpow_k1, ht1]
    ring

/-- Explicit kernel action of $\mathscr{D}_k$ on $f_\gamma(x) = \log(1 + x^2 / \gamma^2)$
(Section 5 Lemma, eq. `(eq:Dkernel)`):
$\mathscr{D}_k f_\gamma(x) = (-1)^k 2^{k+1} k! \frac{x^{2k+2}}{(\gamma^2 + x^2)^{k+1}}$. -/
theorem annihilatingOp_singleZeroLog (k : ℕ) {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    annihilatingOp k (singleZeroLog γ) x =
      (-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
        (x ^ (2 * k + 2) / (γ ^ 2 + x ^ 2) ^ (k + 1)) := by
  rw [annihilatingOp_singleZeroLog_profile k x]
  simp only [kernelRationalProfile]
  congr 1
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hγ_pow : (γ ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hγ2
  have hsum : γ ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hsum_pow : (γ ^ 2 + x ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hsum
  have h1t : (1 + x ^ 2 / γ ^ 2) ^ (k + 1) ≠ 0 := by positivity
  rw [div_pow, show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
  have hmul : (1 + x ^ 2 / γ ^ 2) ^ (k + 1) * (γ ^ 2) ^ (k + 1) = (γ ^ 2 + x ^ 2) ^ (k + 1) := by
    rw [← mul_pow]
    congr 1
    field_simp [hγ2]
  rw [← hmul]
  field_simp [hγ_pow, h1t]

/-! ### 3. Single-zero even integral -/

private lemma hasDerivAt_neg_inv_pow_add_sq {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -1 / (2 * (k : ℝ) * (γ ^ 2 + t ^ 2) ^ k))
      (x / (γ ^ 2 + x ^ 2) ^ (k + 1)) x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase : γ ^ 2 + x ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγ) (sq_nonneg x))
  have hpow_ne : (γ ^ 2 + x ^ 2) ^ k ≠ 0 := pow_ne_zero k hbase
  have hinner : HasDerivAt (fun t : ℝ ↦ (γ ^ 2 + t ^ 2) ^ k)
      ((k : ℝ) * (γ ^ 2 + x ^ 2) ^ (k - 1) * (2 * x)) x := by
    have hq : HasDerivAt (fun t : ℝ ↦ γ ^ 2 + t ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add (γ ^ 2))
    convert (hasDerivAt_pow k (γ ^ 2 + x ^ 2)).comp x hq using 1
    rfl
  have hinv : HasDerivAt (fun t : ℝ ↦ ((γ ^ 2 + t ^ 2) ^ k)⁻¹)
      (-((k : ℝ) * (γ ^ 2 + x ^ 2) ^ (k - 1) * (2 * x)) / ((γ ^ 2 + x ^ 2) ^ k) ^ 2) x :=
    hinner.inv hpow_ne
  convert hinv.const_mul (-1 / (2 * (k : ℝ))) using 1
  · ext t
    ring
  · have hpow_k : (γ ^ 2 + x ^ 2) ^ k = (γ ^ 2 + x ^ 2) ^ (k - 1) * (γ ^ 2 + x ^ 2) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    have hpow_k1 : (γ ^ 2 + x ^ 2) ^ (k + 1) = (γ ^ 2 + x ^ 2) ^ k * (γ ^ 2 + x ^ 2) :=
      pow_succ (γ ^ 2 + x ^ 2) k
    have hkm1_ne : (γ ^ 2 + x ^ 2) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hbase
    rw [hpow_k1, hpow_k]
    field_simp [hk0, hkm1_ne, hbase]

private lemma tendsto_neg_inv_pow_add_sq_atTop {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ -1 / (2 * (k : ℝ) * (γ ^ 2 + x ^ 2) ^ k)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ γ ^ 2 + x ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop (γ ^ 2) (tendsto_pow_atTop (by decide))
  have hpow : Tendsto (fun x : ℝ ↦ (γ ^ 2 + x ^ 2) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp hsq
  have hden : Tendsto (fun x : ℝ ↦ 2 * (k : ℝ) * (γ ^ 2 + x ^ 2) ^ k) atTop atTop :=
    hpow.const_mul_atTop (by positivity)
  exact tendsto_const_nhds.div_atTop hden

private lemma integrableOn_Ioi_x_div_sq_add_sq_pow {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x : ℝ ↦ x / (γ ^ 2 + x ^ 2) ^ (k + 1)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_inv_pow_add_sq hk hγ.ne' x)
    (fun x hx ↦ by positivity [mem_Ioi.mp hx])
    (tendsto_neg_inv_pow_add_sq_atTop hk γ)

/-- Elementary rational improper integral for the even-index formula (Section 3):
$\int_0^\infty \frac{x}{(\gamma^2 + x^2)^{k+1}} \, \mathrm{d}x = \frac{1}{2 k \gamma^{2k}}$. -/
theorem integral_Ioi_x_div_sq_add_sq_pow {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), x / (γ ^ 2 + x ^ 2) ^ (k + 1) = 1 / (2 * (k : ℝ) * γ ^ (2 * k)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ ↦ hasDerivAt_neg_inv_pow_add_sq hk hγ.ne' x)
    (fun x hx ↦ by positivity [mem_Ioi.mp hx])
    (tendsto_neg_inv_pow_add_sq_atTop hk γ)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, ← pow_mul, zero_sub]
  ring

/-- Integrability of $\mathscr{D}_k f_\gamma(x) / x^{2k+1}$ on $(0, \infty)$ for $k \ge 1$,
$\gamma > 0$. -/
theorem integrableOn_Ioi_annihilatingOp_singleZeroLog_even
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x ↦ annihilatingOp k (singleZeroLog γ) x / x ^ (2 * k + 1)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_Ioi_x_div_sq_add_sq_pow hk hγ).const_mul
    ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ))) (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
  rw [annihilatingOp_singleZeroLog k hγ.ne' x, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
    pow_succ x (2 * k + 1)]
  have hpow0 : x ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hx0
  field_simp [hpow0]

/-- Single-zero even-index integral (Section 3 proof):
$\int_0^\infty \frac{\mathscr{D}_k f_\gamma(x)}{x^{2k+1}} \, \mathrm{d}x =
(-1)^k 2^k (k - 1)! \, \gamma^{-2k}$. -/
theorem integral_Ioi_annihilatingOp_singleZeroLog_even
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), annihilatingOp k (singleZeroLog γ) x / x ^ (2 * k + 1) =
      (-1 : ℝ) ^ k * 2 ^ k * ((k - 1).factorial : ℝ) * γ ^ (-(2 * (k : ℝ))) := by
  have heq : EqOn (fun x ↦ annihilatingOp k (singleZeroLog γ) x / x ^ (2 * k + 1))
      (fun x ↦ ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ)) *
        (x / (γ ^ 2 + x ^ 2) ^ (k + 1))) (Ioi 0) := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    dsimp only
    rw [annihilatingOp_singleZeroLog k hγ.ne' x, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
      pow_succ x (2 * k + 1)]
    have hpow0 : x ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hx0
    field_simp [hpow0]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
    integral_Ioi_x_div_sq_add_sq_pow hk hγ]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt hk)).symm
  have hrpow : γ ^ (-(2 * (k : ℝ))) = (γ ^ (2 * k))⁻¹ := by
    rw [Real.rpow_neg hγ.le, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hfac, hrpow, pow_succ]
  field_simp [hk0, pow_ne_zero (2 * k) hγ.ne']

/-! ### 4. Single-zero remainder properties and integral -/

private lemma hasDerivAt_singleZeroRemainder (k : ℕ) (y : ℝ) :
    HasDerivAt (singleZeroRemainder k) (2 * (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (1 + y ^ 2)) y := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (2 * y / (1 + y ^ 2)) y := by
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    convert hq.log (by positivity : 1 + y ^ 2 ≠ 0) using 1
  have hterm : ∀ m ∈ Finset.Icc 1 k,
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (t ^ (2 * m) / (m : ℝ)))
        ((-1 : ℝ) ^ (m + 1) * (2 * y ^ (2 * m - 1))) y := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * m)) (((2 * m : ℕ) : ℝ) * y ^ (2 * m - 1)) y :=
      hasDerivAt_pow (2 * m) y
    convert (hp.div_const (m : ℝ)).const_mul ((-1 : ℝ) ^ (m + 1)) using 1
    push_cast
    field_simp [hm0]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (t ^ (2 * m) / (m : ℝ)))
      (∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (2 * y ^ (2 * m - 1))) y := by
    convert HasDerivAt.sum hterm using 1
    ext t
    simp
  have hfun : singleZeroRemainder k = fun t ↦ Real.log (1 + t ^ 2) -
      ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (t ^ (2 * m) / (m : ℝ)) :=
    funext (singleZeroRemainder_def k)
  rw [hfun]
  convert hlog.sub hsum using 1
  have hreindex : ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (2 * y ^ (2 * m - 1)) =
      2 * y * ∑ j ∈ Finset.range k, (-y ^ 2) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpow_y : y ^ (2 * m - 1) = y * (y ^ 2) ^ (m - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        omega
      have hpow_neg : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m - 1) := by
        rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
        norm_num
      rw [hpow_y, hpow_neg, neg_pow]
      ring
  rw [hreindex]
  have hgeom : (1 + y ^ 2) * ∑ j ∈ Finset.range k, (-y ^ 2) ^ j =
      1 - (-1 : ℝ) ^ k * y ^ (2 * k) := by
    have hmul : (-y ^ 2 - 1) * ∑ j ∈ Finset.range k, (-y ^ 2) ^ j = (-y ^ 2) ^ k - 1 :=
      mul_geom_sum (-y ^ 2) k
    rw [neg_pow, ← pow_mul] at hmul
    linarith
  have hnum_eq : 2 * y - 2 * y * ((1 + y ^ 2) * ∑ j ∈ Finset.range k, (-y ^ 2) ^ j) =
      2 * (-1 : ℝ) ^ k * y ^ (2 * k + 1) := by
    rw [hgeom, show 2 * k + 1 = 2 * k + 1 by rfl, pow_succ]
    ring
  have hden : 1 + y ^ 2 ≠ 0 := by positivity
  rw [← hnum_eq]
  field_simp [hden]

/-- Derivative of the normalized single-zero remainder (Section 4 proof):
$r_k'(y) = \frac{2 (-1)^k y^{2k+1}}{1 + y^2}$. -/
theorem deriv_singleZeroRemainder (k : ℕ) (y : ℝ) :
    deriv (singleZeroRemainder k) y = 2 * (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (1 + y ^ 2) :=
  (hasDerivAt_singleZeroRemainder k y).deriv

private lemma singleZeroRemainder_zero (k : ℕ) : singleZeroRemainder k 0 = 0 := by
  rw [singleZeroRemainder_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_one,
    zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [zero_pow (by omega : 2 * m ≠ 0)]
  ring

private lemma hasDerivAt_signed_remainder (k : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * singleZeroRemainder k t)
      (2 * y ^ (2 * k + 1) / (1 + y ^ 2)) y := by
  convert (hasDerivAt_singleZeroRemainder k y).const_mul ((-1 : ℝ) ^ k) using 1
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc 2 * y ^ (2 * k + 1) / (1 + y ^ 2)
      = 2 * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * y ^ (2 * k + 1) / (1 + y ^ 2) := by rw [hsign]; ring
    _ = (-1 : ℝ) ^ k * (2 * (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (1 + y ^ 2)) := by ring

/-- Sign property of the normalized single-zero remainder (Section 4 proof):
$(-1)^k r_k(y) \ge 0$ for every $y \ge 0$. -/
theorem nonneg_neg_one_pow_mul_singleZeroRemainder (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (-1 : ℝ) ^ k * singleZeroRemainder k y := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (-1 : ℝ) ^ k * singleZeroRemainder k t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hasDerivAt_signed_remainder k t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_signed_remainder k t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hasDerivAt_signed_remainder k t).deriv]
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := ht.le
    positivity
  have h0 : (-1 : ℝ) ^ k * singleZeroRemainder k 0 = 0 := by
    rw [singleZeroRemainder_zero, mul_zero]
  rw [← h0]
  exact hmono self_mem_Ici hy hy

private lemma signed_singleZeroRemainder_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (-1 : ℝ) ^ k * singleZeroRemainder k y ≤ 2 * y ^ (2 * k + 2) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [singleZeroRemainder_zero]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ (-1 : ℝ) ^ k * singleZeroRemainder k t)
    (fun t : ℝ ↦ 2 * t ^ (2 * k + 1) / (1 + t ^ 2)) hy_pos
    (fun t _ ↦ (hasDerivAt_signed_remainder k t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_signed_remainder k t)
  rw [singleZeroRemainder_zero, mul_zero, sub_zero, sub_zero, eq_comm,
    div_eq_iff hy_pos.ne'] at hslope
  rw [hslope]
  have hc0 : 0 ≤ c := hc.1.le
  have hden : 1 ≤ 1 + c ^ 2 := by nlinarith
  have hfrac : 2 * c ^ (2 * k + 1) / (1 + c ^ 2) ≤ 2 * y ^ (2 * k + 1) := by
    calc 2 * c ^ (2 * k + 1) / (1 + c ^ 2)
        ≤ 2 * c ^ (2 * k + 1) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = 2 * c ^ (2 * k + 1) := div_one _
      _ ≤ 2 * y ^ (2 * k + 1) := by gcongr; exact hc.2.le
  calc 2 * c ^ (2 * k + 1) / (1 + c ^ 2) * y
      ≤ (2 * y ^ (2 * k + 1)) * y := mul_le_mul_of_nonneg_right hfrac hy
    _ = 2 * y ^ (2 * k + 2) := by rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; ring

private lemma abs_singleZeroRemainder_le_near_zero (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |singleZeroRemainder k y| ≤ 2 * y ^ (2 * k + 2) := by
  have hnonneg : 0 ≤ (-1 : ℝ) ^ k * singleZeroRemainder k y :=
    nonneg_neg_one_pow_mul_singleZeroRemainder k hy
  have habs : |singleZeroRemainder k y| = (-1 : ℝ) ^ k * singleZeroRemainder k y := by
    rw [← abs_of_nonneg hnonneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  exact signed_singleZeroRemainder_le k hy

/-- Integrability of $r_k(y) / y^{2k+2}$ on $(0, \infty)$ for $k \ge 1$. -/
theorem integrableOn_Ioi_singleZeroRemainder_div {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun y : ℝ ↦ singleZeroRemainder k y / y ^ (2 * k + 2)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable
        (fun y : ℝ ↦ singleZeroRemainder k y / y ^ (2 * k + 2)) (volume.restrict (Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro y hy
      have hy0 : y ≠ 0 := (mem_Ioc.mp hy).1.ne'
      exact ((hasDerivAt_singleZeroRemainder k y).continuousAt.div
        ((continuous_pow (2 * k + 2)).continuousAt) (pow_ne_zero _ hy0)).continuousWithinAt
    refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rcases mem_Ioc.mp hy with ⟨hy0, hy1⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hy0 _)]
    exact (div_le_iff₀ (pow_pos hy0 _)).mpr (abs_singleZeroRemainder_le_near_zero k hy0.le)
  · have hdom : IntegrableOn (fun y : ℝ ↦ (2 + (k : ℝ)) * y ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro y hy
      have hy0 : y ≠ 0 := (zero_lt_one.trans (mem_Ioi.mp hy)).ne'
      exact ((hasDerivAt_singleZeroRemainder k y).continuousAt.div
        ((continuous_pow (2 * k + 2)).continuousAt) (pow_ne_zero _ hy0)).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy1 : 1 < y := mem_Ioi.mp hy
      have hy0 : 0 < y := zero_lt_one.trans hy1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hy0 _)]
      have hlog : Real.log (1 + y ^ 2) ≤ 2 * y ^ (2 * k) := by
        calc Real.log (1 + y ^ 2)
            ≤ 1 + y ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = y ^ 2 := by ring
          _ ≤ 2 * y ^ 2 := by nlinarith
          _ ≤ 2 * y ^ (2 * k) := by
              gcongr
              · exact hy1.le
              · omega
      have hsum_abs : |∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))| ≤
          (k : ℝ) * y ^ (2 * k) := by
        calc |∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))|
            ≤ ∑ m ∈ Finset.Icc 1 k, |(-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 k, y ^ (2 * k) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (by positivity)]
              have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              calc y ^ (2 * m) / (m : ℝ)
                  ≤ y ^ (2 * m) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hm_ge1
                _ = y ^ (2 * m) := div_one _
                _ ≤ y ^ (2 * k) := pow_le_pow_right₀ hy1.le (by omega)
          _ = (k : ℝ) * y ^ (2 * k) := by
              simp [Nat.card_Icc]
      have hnum : |singleZeroRemainder k y| ≤ (2 + (k : ℝ)) * y ^ (2 * k) := by
        rw [singleZeroRemainder_def]
        calc |Real.log (1 + y ^ 2) -
              ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))|
            ≤ |Real.log (1 + y ^ 2)| +
              |∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))| :=
              abs_sub _ _
          _ = Real.log (1 + y ^ 2) +
              |∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ))| := by
              rw [abs_of_nonneg (Real.log_nonneg (by nlinarith))]
          _ ≤ 2 * y ^ (2 * k) + (k : ℝ) * y ^ (2 * k) := add_le_add hlog hsum_abs
          _ = (2 + (k : ℝ)) * y ^ (2 * k) := by ring
      calc |singleZeroRemainder k y| / y ^ (2 * k + 2)
          ≤ ((2 + (k : ℝ)) * y ^ (2 * k)) / y ^ (2 * k + 2) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg hy0.le _)
        _ = (2 + (k : ℝ)) * y ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, pow_add]
            field_simp [pow_ne_zero (2 * k) hy0.ne', pow_ne_zero 2 hy0.ne']

private lemma hasDerivAt_neg_inv_odd_pow (k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -1 / ((2 * (k : ℝ) + 1) * t ^ (2 * k + 1)))
      (1 / y ^ (2 * k + 2)) y := by
  have hk0 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hpow_ne : y ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hy
  have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ (2 * k + 1))⁻¹)
      (-(((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k)) / (y ^ (2 * k + 1)) ^ 2) y :=
    (hasDerivAt_pow (2 * k + 1) y).inv hpow_ne
  convert hinv.const_mul (-1 / (2 * (k : ℝ) + 1)) using 1
  · ext t
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · have hpow1 : y ^ (2 * k + 1) = y ^ (2 * k) * y := pow_succ y (2 * k)
    have hpow2 : y ^ (2 * k + 2) = y ^ (2 * k) * y ^ 2 := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, hpow1]
      ring
    have hpk0 : y ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hy
    rw [hpow1, hpow2]
    push_cast
    field_simp [hk0, hpk0, hy]

private lemma tendsto_singleZeroRemainder_mul_boundary_nhdsGT (k : ℕ) :
    Tendsto (fun y : ℝ ↦
      singleZeroRemainder k y * (-1 / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))))
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun y : ℝ ↦ 2 / (2 * (k : ℝ) + 1) * y) ?_ ?_
    (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.const_mul (2 / (2 * (k : ℝ) + 1))).continuousAt.tendsto.trans
        (by simp)))
  · filter_upwards with y
    exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hk0 : 0 < 2 * (k : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_one,
      abs_of_pos (mul_pos hk0 (pow_pos hy0 _))]
    calc |singleZeroRemainder k y| * (1 / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1)))
        ≤ (2 * y ^ (2 * k + 2)) * (1 / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))) :=
          mul_le_mul_of_nonneg_right (abs_singleZeroRemainder_le_near_zero k hy0.le) (by positivity)
      _ = 2 / (2 * (k : ℝ) + 1) * y := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
          field_simp [hk0.ne', pow_ne_zero (2 * k + 1) hy0.ne']

private lemma tendsto_singleZeroRemainder_mul_boundary_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun y : ℝ ↦
      singleZeroRemainder k y * (-1 / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))))
      atTop (𝓝 0) := by
  have hk0 : 0 < 2 * (k : ℝ) + 1 := by positivity
  have heq : ∀ᶠ y : ℝ in atTop,
      singleZeroRemainder k y * (-1 / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))) =
      -(Real.log (1 + y ^ 2) / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))) +
        ∑ m ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (m + 1) / ((m : ℝ) * (2 * (k : ℝ) + 1)) *
            (y ^ (2 * k + 1 - 2 * m))⁻¹ := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [singleZeroRemainder_def, sub_mul, Finset.sum_mul, sub_eq_add_neg]
    congr 1
    · ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsplit : y ^ (2 * k + 1) = y ^ (2 * m) * y ^ (2 * k + 1 - 2 * m) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow_ne : y ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hy0.ne'
      rw [hsplit]
      simp only [div_eq_mul_inv, mul_inv]
      have hcancel : y ^ (2 * m) * (y ^ (2 * m))⁻¹ = 1 := mul_inv_cancel₀ hpow_ne
      calc -((-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) * (m : ℝ)⁻¹) *
            (-1 * ((2 * (k : ℝ) + 1)⁻¹ *
              ((y ^ (2 * m))⁻¹ * (y ^ (2 * k + 1 - 2 * m))⁻¹))))
          = (y ^ (2 * m) * (y ^ (2 * m))⁻¹) *
              ((-1 : ℝ) ^ (m + 1) * ((m : ℝ)⁻¹ * (2 * (k : ℝ) + 1)⁻¹) *
                (y ^ (2 * k + 1 - 2 * m))⁻¹) := by ring
        _ = (-1 : ℝ) ^ (m + 1) * ((m : ℝ)⁻¹ * (2 * (k : ℝ) + 1)⁻¹) *
              (y ^ (2 * k + 1 - 2 * m))⁻¹ := by rw [hcancel, one_mul]
  rw [tendsto_congr' heq, show (0 : ℝ) = -0 + 0 by simp]
  refine Tendsto.add ?_ ?_
  · refine Tendsto.neg (squeeze_zero' (g := fun y : ℝ ↦ 2 * y⁻¹) ?_ ?_ ?_)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
      have hy0 : 0 < y := mem_Ioi.mp hy
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (by positivity)
    · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with y hy
      have hy1 : 1 < y := mem_Ioi.mp hy
      have hy0 : 0 < y := zero_lt_one.trans hy1
      have hlog : Real.log (1 + y ^ 2) ≤ 2 * y ^ 2 := by
        calc Real.log (1 + y ^ 2)
            ≤ 1 + y ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = y ^ 2 := by ring
          _ ≤ 2 * y ^ 2 := by nlinarith
      have hpow : y ^ 3 ≤ y ^ (2 * k + 1) := pow_le_pow_right₀ hy1.le (by omega)
      calc Real.log (1 + y ^ 2) / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))
          ≤ (2 * y ^ 2) / (1 * y ^ 3) := by
            refine div_le_div₀ (by positivity) hlog (by positivity) ?_
            nlinarith [pow_pos hy0 3]
        _ = 2 * y⁻¹ := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
            field_simp [hy0.ne']
    · simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  · suffices ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ k) →
        Tendsto (fun y : ℝ ↦ ∑ m ∈ s,
          (-1 : ℝ) ^ (m + 1) / ((m : ℝ) * (2 * (k : ℝ) + 1)) * (y ^ (2 * k + 1 - 2 * m))⁻¹)
          atTop (𝓝 0) from
      this (Finset.Icc 1 k) fun _ hm ↦ (Finset.mem_Icc.mp hm).2
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [← add_zero (0 : ℝ)]
      refine Tendsto.add ?_ (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
      have hak : a ≤ k := hs a (Finset.mem_insert_self a s)
      have hlim : Tendsto (fun y : ℝ ↦ (y ^ (2 * k + 1 - 2 * a))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : 2 * k + 1 - 2 * a ≠ 0))
      simpa using hlim.const_mul ((-1 : ℝ) ^ (a + 1) / ((a : ℝ) * (2 * (k : ℝ) + 1)))

/-- Normalized single-zero remainder improper integral (Section 4 proof):
$\int_0^\infty \frac{r_k(y)}{y^{2k+2}} \, \mathrm{d}y = \frac{(-1)^k \pi}{2k + 1}$. -/
theorem integral_Ioi_singleZeroRemainder_div {k : ℕ} (hk : 1 ≤ k) :
    ∫ y in Ioi (0 : ℝ), singleZeroRemainder k y / y ^ (2 * k + 2) =
      (-1 : ℝ) ^ k * Real.pi / (2 * (k : ℝ) + 1) := by
  let u : ℝ → ℝ := singleZeroRemainder k
  let u' : ℝ → ℝ := fun y ↦ 2 * (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (1 + y ^ 2)
  let v : ℝ → ℝ := fun y ↦ -1 / ((2 * (k : ℝ) + 1) * y ^ (2 * k + 1))
  let v' : ℝ → ℝ := fun y ↦ 1 / y ^ (2 * k + 2)
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hu'v_eq : EqOn (u' * v)
      (fun y : ℝ ↦ (-2 * (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * (1 + y ^ 2)⁻¹) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    simp only [Pi.mul_apply, u', v]
    have hpow0 : y ^ (2 * k + 1) ≠ 0 := pow_ne_zero (2 * k + 1) hy0.ne'
    have hden0 : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hk0, hpow0, hden0]
  have hu'v_int : IntegrableOn (u' * v) (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_inv_one_add_sq.integrableOn.const_mul _) hu'v_eq.symm
      measurableSet_Ioi
  have huv'_eq : (u * v') = fun y : ℝ ↦ singleZeroRemainder k y / y ^ (2 * k + 2) := by
    ext y
    simp [Pi.mul_apply, u, v', div_eq_mul_inv]
  have huv'_int : IntegrableOn (u * v') (Ioi 0) := by
    rw [huv'_eq]
    exact integrableOn_Ioi_singleZeroRemainder_div hk
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_singleZeroRemainder k y)
    (fun y hy ↦ hasDerivAt_neg_inv_odd_pow k (mem_Ioi.mp hy).ne')
    huv'_int hu'v_int
    (tendsto_singleZeroRemainder_mul_boundary_nhdsGT k)
    (tendsto_singleZeroRemainder_mul_boundary_atTop hk)
  change ∫ y in Ioi (0 : ℝ), (u * v') y = 0 - 0 - ∫ y in Ioi (0 : ℝ), (u' * v) y at hibp
  rw [huv'_eq] at hibp
  rw [hibp, setIntegral_congr_fun measurableSet_Ioi hu'v_eq, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_one_add_sq]
  simp only [Real.arctan_zero, sub_zero]
  field_simp [hk0]
  ring

/-- Scaled single-zero remainder improper integral (Section 4 proof):
$\int_0^\infty \frac{f_\gamma(x) - \sum_{m=1}^k (-1)^{m+1} \frac{\gamma^{-2m}}{m} x^{2m}}{x^{2k+2}}
\, \mathrm{d}x = \frac{(-1)^k \pi}{2k + 1} \gamma^{-(2k+1)}$. -/
theorem integral_Ioi_singleZeroLog_sub_poly {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ),
      (singleZeroLog γ x -
        ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (γ ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) /
        x ^ (2 * k + 2) =
      (-1 : ℝ) ^ k * Real.pi / (2 * (k : ℝ) + 1) * γ ^ (-(2 * (k : ℝ) + 1)) := by
  let g : ℝ → ℝ := fun x ↦
    (singleZeroLog γ x -
      ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (γ ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) /
      x ^ (2 * k + 2)
  have hscale : EqOn (fun y : ℝ ↦ g (γ * y))
      (fun y : ℝ ↦ γ ^ (-(2 * (k : ℝ) + 2)) * (singleZeroRemainder k y / y ^ (2 * k + 2)))
      (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    simp only [g, singleZeroLog_def, singleZeroRemainder_def]
    have hlog : Real.log (1 + (γ * y) ^ 2 / γ ^ 2) = Real.log (1 + y ^ 2) := by
      congr 1
      field_simp [hγ.ne']
    have hsum : ∑ m ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (m + 1) * (γ ^ (-(2 * (m : ℝ))) / (m : ℝ)) * (γ * y) ^ (2 * m) =
        ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (y ^ (2 * m) / (m : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hrpow : γ ^ (-(2 * (m : ℝ))) = (γ ^ (2 * m))⁻¹ := by
        rw [Real.rpow_neg hγ.le, show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hrpow, mul_pow]
      field_simp [pow_ne_zero (2 * m) hγ.ne']
    have hden : γ ^ (-(2 * (k : ℝ) + 2)) = (γ ^ (2 * k + 2))⁻¹ := by
      rw [Real.rpow_neg hγ.le, show 2 * (k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hlog, hsum, hden, mul_pow]
    field_simp [pow_ne_zero (2 * k + 2) hγ.ne', pow_ne_zero (2 * k + 2) hy0.ne']
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' g 0 hγ
  rw [mul_zero, smul_eq_mul] at hcomp
  rw [← hcomp, setIntegral_congr_fun measurableSet_Ioi hscale, MeasureTheory.integral_const_mul,
    integral_Ioi_singleZeroRemainder_div hk]
  have hpow1 : γ ^ (-(2 * (k : ℝ) + 2)) = (γ ^ (2 * k + 2))⁻¹ := by
    rw [Real.rpow_neg hγ.le, show 2 * (k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hpow2 : γ ^ (-(2 * (k : ℝ) + 1)) = (γ ^ (2 * k + 1))⁻¹ := by
    rw [Real.rpow_neg hγ.le, show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hpow1, hpow2, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
  field_simp [hγ.ne', pow_ne_zero (2 * k + 1) hγ.ne']

/-! ### 5. Single-zero odd integral and beta integral -/

private lemma integrableOn_Ioi_inv_one_add_sq_pow (k : ℕ) :
    IntegrableOn (fun y : ℝ ↦ 1 / (1 + y ^ 2) ^ (k + 1)) (Ioi 0) := by
  refine integrable_inv_one_add_sq.integrableOn.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hne : ∀ y : ℝ, (1 + y ^ 2) ^ (k + 1) ≠ 0 := fun y ↦ by positivity
    fun_prop (disch := exact hne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have hbase : 1 ≤ 1 + y ^ 2 := by nlinarith
    have hpow : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ (k + 1) := le_self_pow₀ hbase (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (by positivity) hpow

private lemma hasDerivAt_inv_one_add_sq_pow (k : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ (k + 1))
      (-2 * ((k + 1 : ℕ) : ℝ) * y / (1 + y ^ 2) ^ (k + 2)) y := by
  have hbase : 0 < 1 + y ^ 2 := by positivity
  have hpow_ne : (1 + y ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hbase.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (1 + y ^ 2) ^ k * (2 * y)) y := by
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    convert (hasDerivAt_pow (k + 1) (1 + y ^ 2)).comp y hq using 1
    · rfl
    · simp
  convert hinner.inv hpow_ne using 1
  · ext t
    simp [one_div]
  · have hpow1 : (1 + y ^ 2) ^ (k + 1) = (1 + y ^ 2) ^ k * (1 + y ^ 2) :=
      pow_succ (1 + y ^ 2) k
    have hpow2 : (1 + y ^ 2) ^ (k + 2) = (1 + y ^ 2) ^ k * (1 + y ^ 2) ^ 2 := by
      rw [show k + 2 = k + 1 + 1 by omega, pow_succ, hpow1]
      ring
    have hpk0 : (1 + y ^ 2) ^ k ≠ 0 := pow_ne_zero k hbase.ne'
    rw [hpow1, hpow2]
    field_simp [hpk0, hbase.ne']

private lemma tendsto_inv_one_add_sq_pow_mul_self_nhdsGT (k : ℕ) :
    Tendsto (fun y : ℝ ↦ (1 / (1 + y ^ 2) ^ (k + 1)) * y) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hne : ∀ y : ℝ, (1 + y ^ 2) ^ (k + 1) ≠ 0 := fun y ↦ by positivity
  have hcont : Continuous (fun y : ℝ ↦ (1 / (1 + y ^ 2) ^ (k + 1)) * y) := by
    fun_prop (disch := exact hne)
  simpa using hcont.continuousAt (x := 0).tendsto

private lemma tendsto_inv_one_add_sq_pow_mul_self_atTop (k : ℕ) :
    Tendsto (fun y : ℝ ↦ (1 / (1 + y ^ 2) ^ (k + 1)) * y) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    positivity
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hbase : 1 ≤ 1 + y ^ 2 := by nlinarith
    have hpow : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ (k + 1) := le_self_pow₀ hbase (by omega)
    calc (1 / (1 + y ^ 2) ^ (k + 1)) * y
        ≤ (1 / (1 + y ^ 2)) * y :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow)
            hy0.le
      _ ≤ (1 / y ^ 2) * y := by
          gcongr
          nlinarith
      _ = y⁻¹ := by
          rw [sq]
          field_simp [hy0.ne']

private lemma integral_Ioi_inv_one_add_sq_pow (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ 2) ^ (k + 1) =
      Real.pi * ((2 * k - 1).doubleFactorial : ℝ) / (2 ^ (k + 1) * (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    have heq : (fun y : ℝ ↦ 1 / (1 + y ^ 2) ^ (0 + 1)) = fun y : ℝ ↦ (1 + y ^ 2)⁻¹ := by
      ext y
      simp
    rw [heq, integral_Ioi_inv_one_add_sq]
    simp
  | succ k ih =>
    let u : ℝ → ℝ := fun y ↦ 1 / (1 + y ^ 2) ^ (k + 1)
    let u' : ℝ → ℝ := fun y ↦ -2 * ((k + 1 : ℕ) : ℝ) * y / (1 + y ^ 2) ^ (k + 2)
    let v : ℝ → ℝ := fun y ↦ y
    let v' : ℝ → ℝ := fun _ ↦ 1
    have hu'v_eq : (u' * v) = fun y : ℝ ↦
        (-2 * ((k + 1 : ℕ) : ℝ)) *
          (1 / (1 + y ^ 2) ^ (k + 1) - 1 / (1 + y ^ 2) ^ (k + 2)) := by
      ext y
      simp only [Pi.mul_apply, u', v]
      have hpow : (1 + y ^ 2) ^ (k + 2) = (1 + y ^ 2) ^ (k + 1) * (1 + y ^ 2) :=
        pow_succ (1 + y ^ 2) (k + 1)
      have hden0 : 1 + y ^ 2 ≠ 0 := by positivity
      have hpow0 : (1 + y ^ 2) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hden0
      rw [hpow]
      field_simp [hpow0, hden0]
      ring
    have hu'v_int : IntegrableOn (u' * v) (Ioi 0) := by
      rw [hu'v_eq]
      exact ((integrableOn_Ioi_inv_one_add_sq_pow k).sub
        (integrableOn_Ioi_inv_one_add_sq_pow (k + 1))).const_mul _
    have huv'_eq : (u * v') = u := by
      ext y
      simp [Pi.mul_apply, v']
    have huv'_int : IntegrableOn (u * v') (Ioi 0) := by
      rw [huv'_eq]
      exact integrableOn_Ioi_inv_one_add_sq_pow k
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hasDerivAt_inv_one_add_sq_pow k y)
      (fun y _ ↦ hasDerivAt_id y)
      huv'_int hu'v_int
      (tendsto_inv_one_add_sq_pow_mul_self_nhdsGT k)
      (tendsto_inv_one_add_sq_pow_mul_self_atTop k)
    change ∫ y in Ioi (0 : ℝ), (u * v') y = 0 - 0 - ∫ y in Ioi (0 : ℝ), (u' * v) y at hibp
    rw [huv'_eq, hu'v_eq, MeasureTheory.integral_const_mul,
      integral_sub (integrableOn_Ioi_inv_one_add_sq_pow k)
        (integrableOn_Ioi_inv_one_add_sq_pow (k + 1))] at hibp
    have hk1_ne : (2 * ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hrec : ∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ 2) ^ (k + 2) =
        ((2 * k + 1 : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) *
          ∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ 2) ^ (k + 1) := by
      have hlin : (2 * ((k + 1 : ℕ) : ℝ)) *
          (∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ 2) ^ (k + 2)) =
          ((2 * k + 1 : ℕ) : ℝ) *
            (∫ y in Ioi (0 : ℝ), 1 / (1 + y ^ 2) ^ (k + 1)) := by
        push_cast at hibp ⊢
        linarith [hibp]
      rw [div_mul_eq_mul_div, eq_div_iff hk1_ne]
      linarith
    rw [hrec, ih]
    have hdfac : ((2 * (k + 1) - 1).doubleFactorial : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
      have hnat : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
        cases k with
        | zero => simp
        | succ m =>
          have h1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
          have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [h1, h2, Nat.doubleFactorial_add_two]
          ring
      exact_mod_cast hnat
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hdfac, hfac, pow_succ]
    field_simp [hk1_ne, pow_ne_zero (k + 1) (two_ne_zero : (2 : ℝ) ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    ring

/-- Beta-type rational improper integral (Section 5 proof):
$\int_0^\infty \frac{\mathrm{d}x}{(\gamma^2 + x^2)^{k+1}} =
\frac{\pi (2k - 1)!!}{2^{k+1} k!} \gamma^{-(2k+1)}$. -/
theorem integral_Ioi_inv_sq_add_sq_pow (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), 1 / (γ ^ 2 + x ^ 2) ^ (k + 1) =
      Real.pi * ((2 * k - 1).doubleFactorial : ℝ) / (2 ^ (k + 1) * (k.factorial : ℝ)) *
        γ ^ (-(2 * (k : ℝ) + 1)) := by
  let g : ℝ → ℝ := fun x ↦ 1 / (γ ^ 2 + x ^ 2) ^ (k + 1)
  have hscale : EqOn (fun y : ℝ ↦ g (γ * y))
      (fun y : ℝ ↦ (γ ^ (2 * k + 2))⁻¹ * (1 / (1 + y ^ 2) ^ (k + 1))) (Ioi 0) := by
    intro y _
    simp only [g]
    have hfac : (γ ^ 2 + (γ * y) ^ 2) ^ (k + 1) = γ ^ (2 * k + 2) * (1 + y ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, ← mul_pow]
      congr 1
      ring
    rw [hfac]
    field_simp [pow_ne_zero (2 * k + 2) hγ.ne', pow_ne_zero (k + 1) (by positivity : 1 + y ^ 2 ≠ 0)]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' g 0 hγ
  rw [mul_zero, smul_eq_mul] at hcomp
  rw [← hcomp, setIntegral_congr_fun measurableSet_Ioi hscale, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_one_add_sq_pow k]
  have hrpow : γ ^ (-(2 * (k : ℝ) + 1)) = (γ ^ (2 * k + 1))⁻¹ := by
    rw [Real.rpow_neg hγ.le, show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hrpow, show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
  field_simp [hγ.ne', pow_ne_zero (2 * k + 1) hγ.ne']

/-- Gamma-function form of the beta-type rational improper integral (Section 5 proof):
$\int_0^\infty \frac{\mathrm{d}x}{(\gamma^2 + x^2)^{k+1}} =
\frac{\sqrt{\pi}\,\Gamma(k + \tfrac{1}{2})}{2\,\Gamma(k + 1)} \gamma^{-(2k+1)}$. -/
theorem integral_Ioi_inv_sq_add_sq_pow_eq_gamma (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), 1 / (γ ^ 2 + x ^ 2) ^ (k + 1) =
      Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / (2 * Real.Gamma ((k : ℝ) + 1)) *
        γ ^ (-(2 * (k : ℝ) + 1)) := by
  rw [integral_Ioi_inv_sq_add_sq_pow k hγ]
  congr 1
  have hdup := Real.Gamma_mul_Gamma_add_half ((k : ℝ) + 1)
  have hgam_nat : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have hgam_half : Real.Gamma (((k : ℝ) + 1) + 1 / 2) =
      ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
    rw [show ((k : ℝ) + 1) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  have hgam_2k2 : Real.Gamma (2 * ((k : ℝ) + 1)) = ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * ((k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial (2 * k + 1)]
  have hfac_split : ((2 * k + 1).factorial : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) *
        (2 ^ k * (k.factorial : ℝ)) := by
    have h1 : (2 * k + 1)! = (2 * k + 1)‼ * (2 * k)‼ :=
      Nat.factorial_eq_mul_doubleFactorial (2 * k)
    have h2 : (2 * k)‼ = 2 ^ k * k ! := Nat.doubleFactorial_two_mul k
    have h3 : (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      cases k with
      | zero => simp
      | succ m =>
        have ha : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        have hb : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [ha, hb, Nat.doubleFactorial_add_two]
    rw [h1, h2, h3]
    push_cast
    ring
  have hrpow2 : (2 : ℝ) ^ (1 - 2 * ((k : ℝ) + 1)) = ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
    rw [show 1 - 2 * ((k : ℝ) + 1) = -((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [hgam_nat, hgam_half, hgam_2k2, hfac_split, hrpow2] at hdup
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hk_half_ne : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [hgam_nat]
  have hmul_eq : (k.factorial : ℝ) * (((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2)) *
      Real.sqrt Real.pi =
      (((2 * k + 1 : ℕ) : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) * (2 ^ k * (k.factorial : ℝ)) *
        ((2 : ℝ) ^ (2 * k + 1))⁻¹ * Real.sqrt Real.pi) * Real.sqrt Real.pi := by
    rw [hdup]
  rw [mul_assoc _ (Real.sqrt Real.pi) (Real.sqrt Real.pi), hpi_sq] at hmul_eq
  have hpow2_split : (2 : ℝ) ^ (2 * k + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow2_split] at hmul_eq
  have hhalf_eq : (k : ℝ) + 1 / 2 = ((k : ℝ) * 2 + 1) / 2 := by ring
  rw [hhalf_eq] at hmul_eq ⊢
  push_cast at hmul_eq
  field_simp [hk_half_ne, hfac_ne, pow_ne_zero k h2_ne, pow_ne_zero (k + 1) h2_ne] at hmul_eq ⊢
  exact hmul_eq.symm

/-- Integrability of $\mathscr{D}_k f_\gamma(x) / x^{2k+2}$ on $(0, \infty)$ for $k \ge 1$,
$\gamma > 0$. -/
theorem integrableOn_Ioi_annihilatingOp_singleZeroLog_odd
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x ↦ annihilatingOp k (singleZeroLog γ) x / x ^ (2 * k + 2)) (Ioi 0) := by
  have hbase_int : IntegrableOn (fun x : ℝ ↦ 1 / (γ ^ 2 + x ^ 2) ^ (k + 1)) (Ioi 0) := by
    let C : ℝ := max 1 (((γ ^ 2) ^ (k + 1))⁻¹)
    have hbound : IntegrableOn (fun x : ℝ ↦ C * ((γ ^ 2)⁻¹ * (1 + (γ⁻¹ * x) ^ 2)⁻¹)) (Ioi 0) :=
      ((integrable_inv_one_add_mul_sq (inv_ne_zero hγ.ne')).integrableOn.const_mul _).const_mul C
    refine hbound.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hne : ∀ x : ℝ, (γ ^ 2 + x ^ 2) ^ (k + 1) ≠ 0 := fun x ↦ by positivity
      fun_prop (disch := exact hne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hrew : (γ ^ 2)⁻¹ * (1 + (γ⁻¹ * x) ^ 2)⁻¹ = 1 / (γ ^ 2 + x ^ 2) := by
        field_simp [hγ.ne', (by positivity : γ ^ 2 + x ^ 2 ≠ 0)]
      rw [hrew]
      by_cases h1 : 1 ≤ γ ^ 2 + x ^ 2
      · have hpow : γ ^ 2 + x ^ 2 ≤ (γ ^ 2 + x ^ 2) ^ (k + 1) :=
          le_self_pow₀ h1 (Nat.succ_ne_zero k)
        calc 1 / (γ ^ 2 + x ^ 2) ^ (k + 1)
            ≤ 1 / (γ ^ 2 + x ^ 2) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
          _ = 1 * (1 / (γ ^ 2 + x ^ 2)) := (one_mul _).symm
          _ ≤ C * (1 / (γ ^ 2 + x ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at h1
        have hpow : (γ ^ 2) ^ (k + 1) ≤ (γ ^ 2 + x ^ 2) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) (k + 1)
        have hinv1 : 1 ≤ 1 / (γ ^ 2 + x ^ 2) :=
          (one_le_div (by positivity)).mpr h1.le
        calc 1 / (γ ^ 2 + x ^ 2) ^ (k + 1)
            ≤ 1 / (γ ^ 2) ^ (k + 1) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
          _ = (((γ ^ 2) ^ (k + 1))⁻¹) * 1 := by rw [one_div, mul_one]
          _ ≤ (((γ ^ 2) ^ (k + 1))⁻¹) * (1 / (γ ^ 2 + x ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ ≤ C * (1 / (γ ^ 2 + x ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine IntegrableOn.congr_fun (hbase_int.const_mul
    ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ))) (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
  rw [annihilatingOp_singleZeroLog k hγ.ne' x]
  have hpow0 : x ^ (2 * k + 2) ≠ 0 := pow_ne_zero (2 * k + 2) hx0
  have hpos : 0 < k := hk
  field_simp [hpow0, Nat.ne_of_gt hpos]

/-- Single-zero odd-index integral (Section 5 proof):
$\int_0^\infty \frac{\mathscr{D}_k f_\gamma(x)}{x^{2k+2}} \, \mathrm{d}x =
(-1)^k \pi (2k - 1)!! \, \gamma^{-(2k+1)}$. -/
theorem integral_Ioi_annihilatingOp_singleZeroLog_odd
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), annihilatingOp k (singleZeroLog γ) x / x ^ (2 * k + 2) =
      (-1 : ℝ) ^ k * Real.pi * ((2 * k - 1).doubleFactorial : ℝ) * γ ^ (-(2 * (k : ℝ) + 1)) := by
  have heq : EqOn (fun x ↦ annihilatingOp k (singleZeroLog γ) x / x ^ (2 * k + 2))
      (fun x ↦ ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ)) *
        (1 / (γ ^ 2 + x ^ 2) ^ (k + 1))) (Ioi 0) := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    dsimp only
    rw [annihilatingOp_singleZeroLog k hγ.ne' x]
    have hpow0 : x ^ (2 * k + 2) ≠ 0 := pow_ne_zero (2 * k + 2) hx0
    field_simp [hpow0]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_sq_add_sq_pow k hγ]
  have hk_pos : 0 < k := hk
  have h2_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) two_ne_zero
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [h2_ne, hfac_ne, Nat.ne_of_gt hk_pos]

end Papers.arxiv_2610_19175
