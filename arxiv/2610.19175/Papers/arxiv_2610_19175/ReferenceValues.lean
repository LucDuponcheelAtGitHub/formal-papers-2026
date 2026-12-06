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
public import Papers.arxiv_2610_19175.DifferentialOperator
public import Papers.arxiv_2610_19175.EvenValues

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Explicit Operator Expansions and Reference Formulas for $Z(2)$ to $Z(7)$

This module formalizes Section 6 and the quick-reference instances in Sections 3 and 5 of Artur
Kawalec, *Even and Odd Integer Values of the Secondary Zeta Function* (`arXiv:2610.19175v1`):

* Explicit differential operator expansions `\label{eq:D1expanded}`,
  and `\label{eq:D3expanded}` for $\mathscr{D}_1, \mathscr{D}_2, \mathscr{D}_3$ acting on smooth
  functions and on $L(x) = \log(\xi(x + \tfrac{1}{2})/\xi(\tfrac{1}{2}))$.
* Derivative formulas `\label{eq:LprimeXi}`–`\label{eq:LfourthXi}` expressing
  $L'(x), L''(x), L'''(x), L^{(4)}(x)$ in terms of $\xi(x + \tfrac{1}{2})$ and its derivatives,
  together with the central evaluations $L''(0), L^{(4)}(0), L^{(6)}(0)$.
* Local centered formulas `\label{eq:Z2localreference}`, and
  `\label{eq:Z6localreference}` for $Z(2), Z(4), Z(6)$.
* Exact integrand identities for all reference formulas of $Z(2)$ through $Z(7)$:
  `\label{eq:Z2evenintegral}`, and
  `\label{eq:Z7ordinaryxi}`.

All unconditional operator/integrand identities and `*_of_rh` conditional companions are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), while the
unconditionalized headline formulas discharge `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2610_19175

/-! ### 1. Explicit expansions of $\mathscr{D}_1, \mathscr{D}_2, \mathscr{D}_3$ -/

private lemma hasDerivAt_iteratedDeriv_of_contDiff {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  have hdiff : Differentiable ℝ (iteratedDeriv n f) :=
    ContDiff.differentiable_iteratedDeriv n hf (by exact_mod_cast Nat.lt_succ_self n)
  rw [iteratedDeriv_succ]
  exact hdiff.differentiableAt.hasDerivAt

/-- Explicit differential expansion `\label{eq:D1expanded}` of $\mathscr{D}_1$:
$(\mathscr{D}_1 f)(x) = x^2 f''(x) - x f'(x)$. -/
theorem annihilatingOp_one_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (2 : WithTop ℕ∞) f) (x : ℝ) :
    annihilatingOp 1 f x = x ^ 2 * iteratedDeriv 2 f x - x * iteratedDeriv 1 f x := by
  have hf2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f := hf
  have h0 : MeasureTheory.eulerHomogOp f = fun t ↦ t * iteratedDeriv 1 f t :=
    funext fun t ↦ by rw [MeasureTheory.eulerHomogOp_apply, smul_eq_mul, iteratedDeriv_one]
  have hd : deriv (fun t ↦ t * iteratedDeriv 1 f t) x =
      1 * iteratedDeriv 1 f x + x * iteratedDeriv 2 f x :=
    ((hasDerivAt_id x).mul (hasDerivAt_iteratedDeriv_of_contDiff hf2 x)).deriv
  rw [annihilatingOp_succ_apply, annihilatingOp_zero, h0, MeasureTheory.eulerHomogOp_apply,
    smul_eq_mul, hd]
  norm_num
  ring

/-- Explicit differential expansion `\label{eq:D2expanded}` of $\mathscr{D}_2$:
$(\mathscr{D}_2 f)(x) = x^3 f'''(x) - 3 x^2 f''(x) + 3 x f'(x)$. -/
theorem annihilatingOp_two_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (3 : WithTop ℕ∞) f) (x : ℝ) :
    annihilatingOp 2 f x =
      x ^ 3 * iteratedDeriv 3 f x - 3 * x ^ 2 * iteratedDeriv 2 f x +
        3 * x * iteratedDeriv 1 f x := by
  have hf2 : ContDiff ℝ (2 : WithTop ℕ∞) f := hf.of_le (by decide)
  have hf3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) f := hf
  have h1 : annihilatingOp 1 f =
      fun t ↦ t ^ 2 * iteratedDeriv 2 f t - t * iteratedDeriv 1 f t :=
    funext (annihilatingOp_one_eq hf2)
  have hd_term1 : HasDerivAt (fun t ↦ t ^ 2 * iteratedDeriv 2 f t)
      (2 * x ^ (2 - 1) * iteratedDeriv 2 f x + x ^ 2 * iteratedDeriv 3 f x) x :=
    (hasDerivAt_pow 2 x).mul (hasDerivAt_iteratedDeriv_of_contDiff hf3 x)
  have hd_term2 : HasDerivAt (fun t ↦ t * iteratedDeriv 1 f t)
      (1 * iteratedDeriv 1 f x + x * iteratedDeriv 2 f x) x :=
    (hasDerivAt_id x).mul
      (hasDerivAt_iteratedDeriv_of_contDiff (hf2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f) x)
  have hd : deriv (fun t ↦ t ^ 2 * iteratedDeriv 2 f t - t * iteratedDeriv 1 f t) x =
      (2 * x ^ (2 - 1) * iteratedDeriv 2 f x + x ^ 2 * iteratedDeriv 3 f x) -
        (1 * iteratedDeriv 1 f x + x * iteratedDeriv 2 f x) :=
    (hd_term1.sub hd_term2).deriv
  rw [annihilatingOp_succ_apply, h1, MeasureTheory.eulerHomogOp_apply, smul_eq_mul, hd]
  norm_num
  ring

/-- Explicit differential expansion `\label{eq:D3expanded}` of $\mathscr{D}_3$:
$(\mathscr{D}_3 f)(x) = x^4 f^{(4)}(x) - 6 x^3 f'''(x) + 15 x^2 f''(x) - 15 x f'(x)$. -/
theorem annihilatingOp_three_eq {f : ℝ → ℝ} (hf : ContDiff ℝ (4 : WithTop ℕ∞) f) (x : ℝ) :
    annihilatingOp 3 f x =
      x ^ 4 * iteratedDeriv 4 f x - 6 * x ^ 3 * iteratedDeriv 3 f x +
        15 * x ^ 2 * iteratedDeriv 2 f x - 15 * x * iteratedDeriv 1 f x := by
  have hf2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f := hf.of_le (by decide)
  have hf3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) f := hf.of_le (by decide)
  have hf4 : ContDiff ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) f := hf
  have h2 : annihilatingOp 2 f = fun t ↦
      t ^ 3 * iteratedDeriv 3 f t - 3 * t ^ 2 * iteratedDeriv 2 f t +
        3 * t * iteratedDeriv 1 f t :=
    funext (annihilatingOp_two_eq hf3)
  have hd_term1 : HasDerivAt (fun t ↦ t ^ 3 * iteratedDeriv 3 f t)
      (3 * x ^ (3 - 1) * iteratedDeriv 3 f x + x ^ 3 * iteratedDeriv 4 f x) x :=
    (hasDerivAt_pow 3 x).mul (hasDerivAt_iteratedDeriv_of_contDiff hf4 x)
  have hd_term2 : HasDerivAt (fun t ↦ 3 * t ^ 2 * iteratedDeriv 2 f t)
      ((3 * (2 * x ^ (2 - 1))) * iteratedDeriv 2 f x + 3 * x ^ 2 * iteratedDeriv 3 f x) x :=
    ((hasDerivAt_pow 2 x).const_mul 3).mul (hasDerivAt_iteratedDeriv_of_contDiff hf3 x)
  have hd_term3 : HasDerivAt (fun t ↦ 3 * t * iteratedDeriv 1 f t)
      ((3 * 1) * iteratedDeriv 1 f x + 3 * x * iteratedDeriv 2 f x) x :=
    ((hasDerivAt_id x).const_mul 3).mul (hasDerivAt_iteratedDeriv_of_contDiff hf2 x)
  have hd : deriv (fun t ↦
      t ^ 3 * iteratedDeriv 3 f t - 3 * t ^ 2 * iteratedDeriv 2 f t +
        3 * t * iteratedDeriv 1 f t) x =
      (3 * x ^ (3 - 1) * iteratedDeriv 3 f x + x ^ 3 * iteratedDeriv 4 f x) -
        ((3 * (2 * x ^ (2 - 1))) * iteratedDeriv 2 f x + 3 * x ^ 2 * iteratedDeriv 3 f x) +
        ((3 * 1) * iteratedDeriv 1 f x + 3 * x * iteratedDeriv 2 f x) :=
    ((hd_term1.sub hd_term2).add hd_term3).deriv
  rw [annihilatingOp_succ_apply, h2, MeasureTheory.eulerHomogOp_apply, smul_eq_mul, hd]
  norm_num
  ring

/-- Expansion `\label{eq:D1expanded}` applied to $L(x)$:
$(\mathscr{D}_1 L)(x) = x^2 L''(x) - x L'(x)$. -/
theorem annihilatingOp_one_centeredLogXi (x : ℝ) :
    annihilatingOp 1 centeredLogXi x =
      x ^ 2 * iteratedDeriv 2 centeredLogXi x - x * iteratedDeriv 1 centeredLogXi x :=
  annihilatingOp_one_eq (contDiff_centeredLogXi.of_le le_top) x

/-- Expansion `\label{eq:D2expanded}` applied to $L(x)$:
$(\mathscr{D}_2 L)(x) = x^3 L'''(x) - 3 x^2 L''(x) + 3 x L'(x)$. -/
theorem annihilatingOp_two_centeredLogXi (x : ℝ) :
    annihilatingOp 2 centeredLogXi x =
      x ^ 3 * iteratedDeriv 3 centeredLogXi x - 3 * x ^ 2 * iteratedDeriv 2 centeredLogXi x +
        3 * x * iteratedDeriv 1 centeredLogXi x :=
  annihilatingOp_two_eq (contDiff_centeredLogXi.of_le le_top) x

/-- Expansion `\label{eq:D3expanded}` applied to $L(x)$:
$(\mathscr{D}_3 L)(x) = x^4 L^{(4)}(x) - 6 x^3 L'''(x) + 15 x^2 L''(x) - 15 x L'(x)$. -/
theorem annihilatingOp_three_centeredLogXi (x : ℝ) :
    annihilatingOp 3 centeredLogXi x =
      x ^ 4 * iteratedDeriv 4 centeredLogXi x - 6 * x ^ 3 * iteratedDeriv 3 centeredLogXi x +
        15 * x ^ 2 * iteratedDeriv 2 centeredLogXi x - 15 * x * iteratedDeriv 1 centeredLogXi x :=
  annihilatingOp_three_eq (contDiff_centeredLogXi.of_le le_top) x

/-! ### 2. Derivatives of $L(x)$ in terms of $\xi(x + \tfrac{1}{2})$ and central values -/

private noncomputable def xiRealShift (x : ℝ) : ℝ :=
  (riemannXi ((x : ℂ) + 1 / 2)).re

private lemma xiRealShift_pos (x : ℝ) : 0 < xiRealShift x := by
  dsimp [xiRealShift]
  have h := riemannXi_ofReal_pos (x + 1 / 2)
  push_cast at h
  exact h

private lemma xiRealShift_ne_zero (x : ℝ) : xiRealShift x ≠ 0 :=
  (xiRealShift_pos x).ne'

private lemma contDiff_xiRealShift : ContDiff ℝ (⊤ : WithTop ℕ∞) xiRealShift := by
  have hξ : ContDiff ℝ (⊤ : WithTop ℕ∞) riemannXi :=
    ContDiff.restrict_scalars ℝ (analyticOnNhd_riemannXi.contDiff (n := (⊤ : WithTop ℕ∞)))
  have hshift : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ ↦ (x : ℂ) + 1 / 2) :=
    (Complex.ofRealCLM.contDiff).add contDiff_const
  exact Complex.reCLM.contDiff.comp (hξ.comp hshift)

private lemma hasDerivAt_xiRealShift (x : ℝ) :
    HasDerivAt xiRealShift (iteratedDeriv 1 xiRealShift x) x :=
  hasDerivAt_iteratedDeriv_of_contDiff (n := 0) (contDiff_xiRealShift.of_le le_top) x

private lemma hasDerivAt_iteratedDeriv_xiRealShift (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n xiRealShift) (iteratedDeriv (n + 1) xiRealShift x) x :=
  hasDerivAt_iteratedDeriv_of_contDiff (contDiff_xiRealShift.of_le le_top) x

private lemma iteratedDeriv_xiRealShift (n : ℕ) (x : ℝ) :
    iteratedDeriv n xiRealShift x = (iteratedDeriv n riemannXi ((x : ℂ) + 1 / 2)).re := by
  have hcomplex : ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun u : ℝ ↦ riemannXi ((u : ℂ) + 1 / 2)) t =
        iteratedDeriv k riemannXi ((t : ℂ) + 1 / 2) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
      have hdiff : Differentiable ℂ (iteratedDeriv k riemannXi) :=
        ContDiff.differentiable_iteratedDeriv k
          (analyticOnNhd_riemannXi.contDiff (n := (⊤ : WithTop ℕ∞))) (by simp)
      have hshift : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + 1 / 2) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (1 / 2 : ℂ)
      simpa [Function.comp_def] using ((hdiff.differentiableAt.hasDerivAt).scomp t hshift).deriv
  have hre : ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k xiRealShift t =
        (iteratedDeriv k (fun u : ℝ ↦ riemannXi ((u : ℂ) + 1 / 2)) t).re := by
    intro k
    induction k with
    | zero => intro t; rfl
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
      have hdiff : Differentiable ℝ
          (iteratedDeriv k (fun u : ℝ ↦ riemannXi ((u : ℂ) + 1 / 2))) := by
        have hcomp : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun u : ℝ ↦ riemannXi ((u : ℂ) + 1 / 2)) :=
          (ContDiff.restrict_scalars ℝ (analyticOnNhd_riemannXi.contDiff
            (n := (⊤ : WithTop ℕ∞)))).comp ((Complex.ofRealCLM.contDiff).add contDiff_const)
        exact ContDiff.differentiable_iteratedDeriv k hcomp (by simp)
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiff.differentiableAt.hasDerivAt).deriv
  rw [hre, hcomplex]

private lemma iteratedDeriv_one_xiRealShift_zero : iteratedDeriv 1 xiRealShift 0 = 0 := by
  rw [iteratedDeriv_xiRealShift 1 0]
  have h := iteratedDeriv_riemannXi_odd_half_zero 0
  simp only [mul_zero, zero_add, Complex.ofReal_zero] at h ⊢
  rw [h, Complex.zero_re]

private lemma iteratedDeriv_three_xiRealShift_zero : iteratedDeriv 3 xiRealShift 0 = 0 := by
  rw [iteratedDeriv_xiRealShift 3 0]
  have h := iteratedDeriv_riemannXi_odd_half_zero 1
  simp only [Nat.reduceMul, Nat.reduceAdd, Complex.ofReal_zero, zero_add] at h ⊢
  rw [h, Complex.zero_re]

private lemma iteratedDeriv_five_xiRealShift_zero : iteratedDeriv 5 xiRealShift 0 = 0 := by
  rw [iteratedDeriv_xiRealShift 5 0]
  have h := iteratedDeriv_riemannXi_odd_half_zero 2
  simp only [Nat.reduceMul, Nat.reduceAdd, Complex.ofReal_zero, zero_add] at h ⊢
  rw [h, Complex.zero_re]

private lemma hasDerivAt_inv_pow_xiRealShift (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (xiRealShift t ^ m)⁻¹)
      (-(m : ℝ) * xiRealShift x ^ (m - 1) * iteratedDeriv 1 xiRealShift x /
        (xiRealShift x ^ m) ^ 2) x := by
  have hp : HasDerivAt (fun t ↦ xiRealShift t ^ m)
      ((m : ℝ) * xiRealShift x ^ (m - 1) * iteratedDeriv 1 xiRealShift x) x :=
    (hasDerivAt_xiRealShift x).pow m
  have hinv := hp.inv (pow_ne_zero m (xiRealShift_ne_zero x))
  convert hinv using 1
  ring

private lemma hasDerivAt_iteratedDeriv_one_centeredLogXi (x : ℝ) :
    HasDerivAt (iteratedDeriv 1 centeredLogXi)
      (iteratedDeriv 2 xiRealShift x / xiRealShift x -
        (iteratedDeriv 1 xiRealShift x) ^ 2 / (xiRealShift x) ^ 2) x := by
  have h1 : iteratedDeriv 1 centeredLogXi =
      fun t ↦ iteratedDeriv 1 xiRealShift t * (xiRealShift t)⁻¹ := by
    ext t
    rw [iteratedDeriv_one]
    have hlog : centeredLogXi = fun u ↦ Real.log (xiRealShift u / xiRealShift 0) :=
      funext fun u ↦ by simp [centeredLogXi_def, xiRatio_def, xiRealShift]
    have hd : HasDerivAt (fun u ↦ Real.log (xiRealShift u / xiRealShift 0))
        ((iteratedDeriv 1 xiRealShift t / xiRealShift 0) /
          (xiRealShift t / xiRealShift 0)) t :=
      ((hasDerivAt_xiRealShift t).div_const (xiRealShift 0)).log
        (div_ne_zero (xiRealShift_ne_zero t) (xiRealShift_ne_zero 0))
    rw [hlog, hd.deriv, div_div_div_cancel_right₀ (xiRealShift_ne_zero 0), div_eq_mul_inv]
  rw [h1]
  have hd := (hasDerivAt_iteratedDeriv_xiRealShift 1 x).mul
    ((hasDerivAt_xiRealShift x).inv (xiRealShift_ne_zero x))
  refine hd.congr_deriv ?_
  have hf0 : xiRealShift x ≠ 0 := xiRealShift_ne_zero x
  simp only [Pi.inv_apply]
  field_simp [hf0]
  ring

private lemma hasDerivAt_iteratedDeriv_two_centeredLogXi (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 centeredLogXi)
      (iteratedDeriv 3 xiRealShift x / xiRealShift x -
        3 * iteratedDeriv 1 xiRealShift x * iteratedDeriv 2 xiRealShift x /
          (xiRealShift x) ^ 2 +
        2 * (iteratedDeriv 1 xiRealShift x) ^ 3 / (xiRealShift x) ^ 3) x := by
  have h2 : iteratedDeriv 2 centeredLogXi = fun t ↦
      iteratedDeriv 2 xiRealShift t * (xiRealShift t)⁻¹ -
        (iteratedDeriv 1 xiRealShift t) ^ 2 * (xiRealShift t ^ 2)⁻¹ := by
    ext t
    rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_one_centeredLogXi t).deriv,
      div_eq_mul_inv, div_eq_mul_inv]
  rw [h2]
  have hd1 := (hasDerivAt_iteratedDeriv_xiRealShift 2 x).mul
    ((hasDerivAt_xiRealShift x).inv (xiRealShift_ne_zero x))
  have hd2 := ((hasDerivAt_iteratedDeriv_xiRealShift 1 x).pow 2).mul
    (hasDerivAt_inv_pow_xiRealShift 2 x)
  refine (hd1.sub hd2).congr_deriv ?_
  have hf0 : xiRealShift x ≠ 0 := xiRealShift_ne_zero x
  simp only [Pi.inv_apply]
  norm_num
  field_simp [hf0]
  ring

private lemma hasDerivAt_iteratedDeriv_three_centeredLogXi (x : ℝ) :
    HasDerivAt (iteratedDeriv 3 centeredLogXi)
      (iteratedDeriv 4 xiRealShift x / xiRealShift x -
        (4 * iteratedDeriv 1 xiRealShift x * iteratedDeriv 3 xiRealShift x +
          3 * (iteratedDeriv 2 xiRealShift x) ^ 2) / (xiRealShift x) ^ 2 +
        12 * (iteratedDeriv 1 xiRealShift x) ^ 2 * iteratedDeriv 2 xiRealShift x /
          (xiRealShift x) ^ 3 -
        6 * (iteratedDeriv 1 xiRealShift x) ^ 4 / (xiRealShift x) ^ 4) x := by
  have h3 : iteratedDeriv 3 centeredLogXi = fun t ↦
      iteratedDeriv 3 xiRealShift t * (xiRealShift t)⁻¹ -
        (3 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 2 xiRealShift t) *
          (xiRealShift t ^ 2)⁻¹ +
        (2 * (iteratedDeriv 1 xiRealShift t) ^ 3) * (xiRealShift t ^ 3)⁻¹ := by
    ext t
    rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_centeredLogXi t).deriv]
    simp only [div_eq_mul_inv]
  rw [h3]
  have hd1 := (hasDerivAt_iteratedDeriv_xiRealShift 3 x).mul
    ((hasDerivAt_xiRealShift x).inv (xiRealShift_ne_zero x))
  have hd2_num : HasDerivAt
      (fun t ↦ 3 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 2 xiRealShift t)
      ((3 * iteratedDeriv 2 xiRealShift x) * iteratedDeriv 2 xiRealShift x +
        3 * iteratedDeriv 1 xiRealShift x * iteratedDeriv 3 xiRealShift x) x :=
    ((hasDerivAt_iteratedDeriv_xiRealShift 1 x).const_mul 3).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 2 x)
  have hd2 := hd2_num.mul (hasDerivAt_inv_pow_xiRealShift 2 x)
  have hd3 := (((hasDerivAt_iteratedDeriv_xiRealShift 1 x).pow 3).const_mul 2).mul
    (hasDerivAt_inv_pow_xiRealShift 3 x)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  have hf0 : xiRealShift x ≠ 0 := xiRealShift_ne_zero x
  simp only [Pi.inv_apply]
  norm_num
  field_simp [hf0]
  ring

private lemma hasDerivAt_iteratedDeriv_four_centeredLogXi (x : ℝ) :
    HasDerivAt (iteratedDeriv 4 centeredLogXi)
      (iteratedDeriv 5 xiRealShift x / xiRealShift x -
        (5 * iteratedDeriv 1 xiRealShift x * iteratedDeriv 4 xiRealShift x +
          10 * iteratedDeriv 2 xiRealShift x * iteratedDeriv 3 xiRealShift x) /
          (xiRealShift x) ^ 2 +
        (20 * (iteratedDeriv 1 xiRealShift x) ^ 2 * iteratedDeriv 3 xiRealShift x +
          30 * iteratedDeriv 1 xiRealShift x * (iteratedDeriv 2 xiRealShift x) ^ 2) /
          (xiRealShift x) ^ 3 -
        60 * (iteratedDeriv 1 xiRealShift x) ^ 3 * iteratedDeriv 2 xiRealShift x /
          (xiRealShift x) ^ 4 +
        24 * (iteratedDeriv 1 xiRealShift x) ^ 5 / (xiRealShift x) ^ 5) x := by
  have h4 : iteratedDeriv 4 centeredLogXi = fun t ↦
      iteratedDeriv 4 xiRealShift t * (xiRealShift t)⁻¹ -
        (4 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 3 xiRealShift t +
          3 * (iteratedDeriv 2 xiRealShift t) ^ 2) * (xiRealShift t ^ 2)⁻¹ +
        (12 * (iteratedDeriv 1 xiRealShift t) ^ 2 * iteratedDeriv 2 xiRealShift t) *
          (xiRealShift t ^ 3)⁻¹ -
        (6 * (iteratedDeriv 1 xiRealShift t) ^ 4) * (xiRealShift t ^ 4)⁻¹ := by
    ext t
    rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_three_centeredLogXi t).deriv]
    simp only [div_eq_mul_inv]
  rw [h4]
  have hd1 := (hasDerivAt_iteratedDeriv_xiRealShift 4 x).mul
    ((hasDerivAt_xiRealShift x).inv (xiRealShift_ne_zero x))
  have hd2_a : HasDerivAt
      (fun t ↦ 4 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 3 xiRealShift t)
      ((4 * iteratedDeriv 2 xiRealShift x) * iteratedDeriv 3 xiRealShift x +
        4 * iteratedDeriv 1 xiRealShift x * iteratedDeriv 4 xiRealShift x) x :=
    ((hasDerivAt_iteratedDeriv_xiRealShift 1 x).const_mul 4).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 3 x)
  have hd2_b : HasDerivAt (fun t ↦ 3 * (iteratedDeriv 2 xiRealShift t) ^ 2)
      (3 * ((2 : ℝ) * iteratedDeriv 2 xiRealShift x ^ (2 - 1) *
        iteratedDeriv 3 xiRealShift x)) x :=
    ((hasDerivAt_iteratedDeriv_xiRealShift 2 x).pow 2).const_mul 3
  have hd2 := (hd2_a.add hd2_b).mul (hasDerivAt_inv_pow_xiRealShift 2 x)
  have hd3_num : HasDerivAt
      (fun t ↦ 12 * (iteratedDeriv 1 xiRealShift t) ^ 2 * iteratedDeriv 2 xiRealShift t)
      ((12 * ((2 : ℝ) * iteratedDeriv 1 xiRealShift x ^ (2 - 1) *
        iteratedDeriv 2 xiRealShift x)) * iteratedDeriv 2 xiRealShift x +
        12 * (iteratedDeriv 1 xiRealShift x) ^ 2 * iteratedDeriv 3 xiRealShift x) x :=
    (((hasDerivAt_iteratedDeriv_xiRealShift 1 x).pow 2).const_mul 12).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 2 x)
  have hd3 := hd3_num.mul (hasDerivAt_inv_pow_xiRealShift 3 x)
  have hd4 := (((hasDerivAt_iteratedDeriv_xiRealShift 1 x).pow 4).const_mul 6).mul
    (hasDerivAt_inv_pow_xiRealShift 4 x)
  refine (((hd1.sub hd2).add hd3).sub hd4).congr_deriv ?_
  have hf0 : xiRealShift x ≠ 0 := xiRealShift_ne_zero x
  simp only [Pi.inv_apply]
  norm_num
  field_simp [hf0]
  ring

/-- Formula `\label{eq:LprimeXi}` for $L'(x)$ in terms of $\xi(x + \tfrac{1}{2})$. -/
theorem iteratedDeriv_one_centeredLogXi (x : ℝ) :
    iteratedDeriv 1 centeredLogXi x =
      (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
        (riemannXi ((x : ℂ) + 1 / 2)).re := by
  rw [iteratedDeriv_one, deriv_centeredLogXi]
  have him : (riemannXi ((x : ℂ) + 1 / 2)).im = 0 := by
    have h := riemannXi_ofReal_im_eq_zero (x + 1 / 2)
    push_cast at h
    exact h
  have hreal : riemannXi ((x : ℂ) + 1 / 2) = (((riemannXi ((x : ℂ) + 1 / 2)).re : ℝ) : ℂ) :=
    Complex.ext rfl him
  rw [iteratedDeriv_one]
  conv_lhs =>
    rw [hreal, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]

/-- Formula `\label{eq:LsecondXi}` for $L''(x)$ in terms of $\xi(x + \tfrac{1}{2})$. -/
theorem iteratedDeriv_two_centeredLogXi (x : ℝ) :
    iteratedDeriv 2 centeredLogXi x =
      (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (riemannXi ((x : ℂ) + 1 / 2)).re -
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_one_centeredLogXi x).deriv,
    iteratedDeriv_xiRealShift 1 x, iteratedDeriv_xiRealShift 2 x]
  rfl

/-- Formula `\label{eq:LthirdXi}` for $L'''(x)$ in terms of $\xi(x + \tfrac{1}{2})$. -/
theorem iteratedDeriv_three_centeredLogXi (x : ℝ) :
    iteratedDeriv 3 centeredLogXi x =
      (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (riemannXi ((x : ℂ) + 1 / 2)).re -
        3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 +
        2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
          ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_centeredLogXi x).deriv,
    iteratedDeriv_xiRealShift 1 x, iteratedDeriv_xiRealShift 2 x, iteratedDeriv_xiRealShift 3 x]
  rfl

/-- Formula `\label{eq:LfourthXi}` for $L^{(4)}(x)$ in terms of $\xi(x + \tfrac{1}{2})$. -/
theorem iteratedDeriv_four_centeredLogXi (x : ℝ) :
    iteratedDeriv 4 centeredLogXi x =
      (iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
          (riemannXi ((x : ℂ) + 1 / 2)).re -
        (4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
              (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re +
            3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) /
          ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 +
        12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 -
        6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
          ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_three_centeredLogXi x).deriv,
    iteratedDeriv_xiRealShift 1 x, iteratedDeriv_xiRealShift 2 x, iteratedDeriv_xiRealShift 3 x,
    iteratedDeriv_xiRealShift 4 x]
  rfl

/-- Central second derivative $L''(0) = \xi''(\tfrac{1}{2}) / \xi(\tfrac{1}{2})$. -/
theorem iteratedDeriv_two_centeredLogXi_zero :
    iteratedDeriv 2 centeredLogXi 0 =
      (iteratedDeriv 2 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re := by
  rw [iteratedDeriv_two_centeredLogXi 0]
  simp only [Complex.ofReal_zero, zero_add]
  have h1 : (iteratedDeriv 1 riemannXi (1 / 2)).re = 0 := by
    have h := iteratedDeriv_riemannXi_odd_half_zero 0
    simp only [mul_zero, zero_add] at h
    rw [h, Complex.zero_re]
  rw [h1]
  ring

/-- Central fourth derivative
$L^{(4)}(0) = \xi^{(4)}(\tfrac{1}{2}) / \xi(\tfrac{1}{2})
- 3(\xi''(\tfrac{1}{2}) / \xi(\tfrac{1}{2}))^2$. -/
theorem iteratedDeriv_four_centeredLogXi_zero :
    iteratedDeriv 4 centeredLogXi 0 =
      (iteratedDeriv 4 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re -
        3 * ((iteratedDeriv 2 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re) ^ 2 := by
  rw [iteratedDeriv_four_centeredLogXi 0]
  simp only [Complex.ofReal_zero, zero_add]
  have h1 : (iteratedDeriv 1 riemannXi (1 / 2)).re = 0 := by
    have h := iteratedDeriv_riemannXi_odd_half_zero 0
    simp only [mul_zero, zero_add] at h
    rw [h, Complex.zero_re]
  rw [h1]
  ring

/-- Central sixth derivative
$L^{(6)}(0) = \xi^{(6)}(\tfrac{1}{2}) / \xi(\tfrac{1}{2})
- 15 \xi''(\tfrac{1}{2})\xi^{(4)}(\tfrac{1}{2}) / \xi(\tfrac{1}{2})^2
+ 30 (\xi''(\tfrac{1}{2}))^3 / \xi(\tfrac{1}{2})^3$. -/
theorem iteratedDeriv_six_centeredLogXi_zero :
    iteratedDeriv 6 centeredLogXi 0 =
      (iteratedDeriv 6 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re -
        15 * (iteratedDeriv 2 riemannXi (1 / 2)).re * (iteratedDeriv 4 riemannXi (1 / 2)).re /
          ((riemannXi (1 / 2)).re) ^ 2 +
        30 * ((iteratedDeriv 2 riemannXi (1 / 2)).re) ^ 3 /
          ((riemannXi (1 / 2)).re) ^ 3 := by
  have h5 : iteratedDeriv 5 centeredLogXi = fun t ↦
      iteratedDeriv 5 xiRealShift t * (xiRealShift t)⁻¹ -
        (5 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 4 xiRealShift t +
          10 * iteratedDeriv 2 xiRealShift t * iteratedDeriv 3 xiRealShift t) *
          (xiRealShift t ^ 2)⁻¹ +
        (20 * (iteratedDeriv 1 xiRealShift t) ^ 2 * iteratedDeriv 3 xiRealShift t +
          30 * iteratedDeriv 1 xiRealShift t * (iteratedDeriv 2 xiRealShift t) ^ 2) *
          (xiRealShift t ^ 3)⁻¹ -
        (60 * (iteratedDeriv 1 xiRealShift t) ^ 3 * iteratedDeriv 2 xiRealShift t) *
          (xiRealShift t ^ 4)⁻¹ +
        (24 * (iteratedDeriv 1 xiRealShift t) ^ 5) * (xiRealShift t ^ 5)⁻¹ := by
    ext t
    rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_four_centeredLogXi t).deriv]
    simp only [div_eq_mul_inv]
  have hd1 := (hasDerivAt_iteratedDeriv_xiRealShift 5 0).mul
    ((hasDerivAt_xiRealShift 0).inv (xiRealShift_ne_zero 0))
  have hd2_a : HasDerivAt
      (fun t ↦ 5 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 4 xiRealShift t)
      ((5 * iteratedDeriv 2 xiRealShift 0) * iteratedDeriv 4 xiRealShift 0 +
        5 * iteratedDeriv 1 xiRealShift 0 * iteratedDeriv 5 xiRealShift 0) 0 :=
    ((hasDerivAt_iteratedDeriv_xiRealShift 1 0).const_mul 5).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 4 0)
  have hd2_b : HasDerivAt
      (fun t ↦ 10 * iteratedDeriv 2 xiRealShift t * iteratedDeriv 3 xiRealShift t)
      ((10 * iteratedDeriv 3 xiRealShift 0) * iteratedDeriv 3 xiRealShift 0 +
        10 * iteratedDeriv 2 xiRealShift 0 * iteratedDeriv 4 xiRealShift 0) 0 :=
    ((hasDerivAt_iteratedDeriv_xiRealShift 2 0).const_mul 10).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 3 0)
  have hd2 := (hd2_a.add hd2_b).mul (hasDerivAt_inv_pow_xiRealShift 2 0)
  have hd3_a : HasDerivAt
      (fun t ↦ 20 * (iteratedDeriv 1 xiRealShift t) ^ 2 * iteratedDeriv 3 xiRealShift t)
      ((20 * ((2 : ℝ) * iteratedDeriv 1 xiRealShift 0 ^ (2 - 1) *
        iteratedDeriv 2 xiRealShift 0)) * iteratedDeriv 3 xiRealShift 0 +
        20 * (iteratedDeriv 1 xiRealShift 0) ^ 2 * iteratedDeriv 4 xiRealShift 0) 0 :=
    (((hasDerivAt_iteratedDeriv_xiRealShift 1 0).pow 2).const_mul 20).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 3 0)
  have hd3_b : HasDerivAt
      (fun t ↦ 30 * iteratedDeriv 1 xiRealShift t * (iteratedDeriv 2 xiRealShift t) ^ 2)
      ((30 * iteratedDeriv 2 xiRealShift 0) * (iteratedDeriv 2 xiRealShift 0) ^ 2 +
        30 * iteratedDeriv 1 xiRealShift 0 * ((2 : ℝ) * iteratedDeriv 2 xiRealShift 0 ^ (2 - 1) *
          iteratedDeriv 3 xiRealShift 0)) 0 :=
    ((hasDerivAt_iteratedDeriv_xiRealShift 1 0).const_mul 30).mul
      ((hasDerivAt_iteratedDeriv_xiRealShift 2 0).pow 2)
  have hd3 := (hd3_a.add hd3_b).mul (hasDerivAt_inv_pow_xiRealShift 3 0)
  have hd4_num : HasDerivAt
      (fun t ↦ 60 * (iteratedDeriv 1 xiRealShift t) ^ 3 * iteratedDeriv 2 xiRealShift t)
      ((60 * ((3 : ℝ) * iteratedDeriv 1 xiRealShift 0 ^ (3 - 1) *
        iteratedDeriv 2 xiRealShift 0)) * iteratedDeriv 2 xiRealShift 0 +
        60 * (iteratedDeriv 1 xiRealShift 0) ^ 3 * iteratedDeriv 3 xiRealShift 0) 0 :=
    (((hasDerivAt_iteratedDeriv_xiRealShift 1 0).pow 3).const_mul 60).mul
      (hasDerivAt_iteratedDeriv_xiRealShift 2 0)
  have hd4 := hd4_num.mul (hasDerivAt_inv_pow_xiRealShift 4 0)
  have hd5 := (((hasDerivAt_iteratedDeriv_xiRealShift 1 0).pow 5).const_mul 24).mul
    (hasDerivAt_inv_pow_xiRealShift 5 0)
  have hd_all : deriv (fun t ↦
      iteratedDeriv 5 xiRealShift t * (xiRealShift t)⁻¹ -
        (5 * iteratedDeriv 1 xiRealShift t * iteratedDeriv 4 xiRealShift t +
          10 * iteratedDeriv 2 xiRealShift t * iteratedDeriv 3 xiRealShift t) *
          (xiRealShift t ^ 2)⁻¹ +
        (20 * (iteratedDeriv 1 xiRealShift t) ^ 2 * iteratedDeriv 3 xiRealShift t +
          30 * iteratedDeriv 1 xiRealShift t * (iteratedDeriv 2 xiRealShift t) ^ 2) *
          (xiRealShift t ^ 3)⁻¹ -
        (60 * (iteratedDeriv 1 xiRealShift t) ^ 3 * iteratedDeriv 2 xiRealShift t) *
          (xiRealShift t ^ 4)⁻¹ +
        (24 * (iteratedDeriv 1 xiRealShift t) ^ 5) * (xiRealShift t ^ 5)⁻¹) 0 = _ :=
    ((((hd1.sub hd2).add hd3).sub hd4).add hd5).deriv
  rw [iteratedDeriv_succ, h5, hd_all]
  simp only [Pi.inv_apply, Pi.pow_apply, Pi.add_apply, iteratedDeriv_one_xiRealShift_zero,
    iteratedDeriv_three_xiRealShift_zero, iteratedDeriv_five_xiRealShift_zero,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  have hf0 : xiRealShift 0 ≠ 0 := xiRealShift_ne_zero 0
  have h0_eq : xiRealShift 0 = (riemannXi (1 / 2)).re := by
    simp [xiRealShift]
  have h2_eq : iteratedDeriv 2 xiRealShift 0 = (iteratedDeriv 2 riemannXi (1 / 2)).re := by
    rw [iteratedDeriv_xiRealShift 2 0]; simp
  have h4_eq : iteratedDeriv 4 xiRealShift 0 = (iteratedDeriv 4 riemannXi (1 / 2)).re := by
    rw [iteratedDeriv_xiRealShift 4 0]; simp
  have h6_eq : iteratedDeriv 6 xiRealShift 0 = (iteratedDeriv 6 riemannXi (1 / 2)).re := by
    rw [iteratedDeriv_xiRealShift 6 0]; simp
  rw [← h0_eq, ← h2_eq, ← h4_eq, ← h6_eq]
  field_simp [hf0]
  ring

/-! ### 3. Local centered formulas for $Z(2), Z(4), Z(6)$ -/

/-- Local central derivative formula `\label{eq:Z2localreference}` in terms of $L''(0)$
(explicit RH hypothesis form): $Z(2) = \frac{1}{2} L''(0)$. -/
theorem secondaryZetaReal_two_local_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 2 = 1 / 2 * iteratedDeriv 2 centeredLogXi 0 := by
  have h := secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh hRH (m := 1) le_rfl
  norm_num at h ⊢
  exact h

/-- Local central derivative formula `\label{eq:Z2localreference}` in terms of $L''(0)$:
$Z(2) = \frac{1}{2} L''(0)$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_local :
    secondaryZetaReal 2 = 1 / 2 * iteratedDeriv 2 centeredLogXi 0 :=
  secondaryZetaReal_two_local_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Local central derivative formula `\label{eq:Z2localreference}` in terms of $\xi$ (explicit RH
hypothesis form): $Z(2) = \frac{1}{2} \frac{\xi''(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}$. -/
theorem secondaryZetaReal_two_local_xi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 2 =
      1 / 2 * ((iteratedDeriv 2 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re) := by
  rw [secondaryZetaReal_two_local_of_rh hRH, iteratedDeriv_two_centeredLogXi_zero]

/-- Local central derivative formula `\label{eq:Z2localreference}` in terms of $\xi$:
$Z(2) = \frac{1}{2} \frac{\xi''(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_local_xi :
    secondaryZetaReal 2 =
      1 / 2 * ((iteratedDeriv 2 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re) :=
  secondaryZetaReal_two_local_xi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Local central derivative formula `\label{eq:Z4localreference}` in terms of $L^{(4)}(0)$
(explicit RH hypothesis form): $Z(4) = -\frac{1}{12} L^{(4)}(0)$. -/
theorem secondaryZetaReal_four_local_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 4 = -(1 / 12) * iteratedDeriv 4 centeredLogXi 0 := by
  have h := secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh hRH (m := 2) (by decide)
  norm_num at h ⊢
  exact h

/-- Local central derivative formula `\label{eq:Z4localreference}` in terms of $L^{(4)}(0)$:
$Z(4) = -\frac{1}{12} L^{(4)}(0)$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_four_local :
    secondaryZetaReal 4 = -(1 / 12) * iteratedDeriv 4 centeredLogXi 0 :=
  secondaryZetaReal_four_local_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Local central derivative formula `\label{eq:Z4localreference}` in terms of $\xi$ (explicit RH
hypothesis form):
$Z(4) = -\frac{1}{12}\left[\frac{\xi^{(4)}(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}
- 3\left(\frac{\xi''(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}\right)^2\right]$. -/
theorem secondaryZetaReal_four_local_xi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 4 =
      -(1 / 12) * ((iteratedDeriv 4 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re -
        3 * ((iteratedDeriv 2 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re) ^ 2) := by
  rw [secondaryZetaReal_four_local_of_rh hRH, iteratedDeriv_four_centeredLogXi_zero]

/-- Local central derivative formula `\label{eq:Z4localreference}` in terms of $\xi$:
$Z(4) = -\frac{1}{12}\left[\frac{\xi^{(4)}(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}
- 3\left(\frac{\xi''(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}\right)^2\right]$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_four_local_xi :
    secondaryZetaReal 4 =
      -(1 / 12) * ((iteratedDeriv 4 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re -
        3 * ((iteratedDeriv 2 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re) ^ 2) :=
  secondaryZetaReal_four_local_xi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Local central derivative formula `\label{eq:Z6localreference}` in terms of $L^{(6)}(0)$
(explicit RH hypothesis form): $Z(6) = \frac{1}{240} L^{(6)}(0)$. -/
theorem secondaryZetaReal_six_local_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 6 = 1 / 240 * iteratedDeriv 6 centeredLogXi 0 := by
  have h := secondaryZetaReal_two_mul_eq_iteratedDeriv_centeredLogXi_of_rh hRH (m := 3) (by decide)
  norm_num at h ⊢
  exact h

/-- Local central derivative formula `\label{eq:Z6localreference}` in terms of $L^{(6)}(0)$:
$Z(6) = \frac{1}{240} L^{(6)}(0)$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_six_local :
    secondaryZetaReal 6 = 1 / 240 * iteratedDeriv 6 centeredLogXi 0 :=
  secondaryZetaReal_six_local_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Local central derivative formula `\label{eq:Z6localreference}` in terms of $\xi$ (explicit RH
hypothesis form):
$Z(6) = \frac{1}{240}\left[\frac{\xi^{(6)}(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}
- \frac{15\xi''(\tfrac{1}{2})\xi^{(4)}(\tfrac{1}{2})}{[\xi(\tfrac{1}{2})]^2}
+ \frac{30[\xi''(\tfrac{1}{2})]^3}{[\xi(\tfrac{1}{2})]^3}\right]$. -/
theorem secondaryZetaReal_six_local_xi_of_rh (hRH : RiemannHypothesis) :
    secondaryZetaReal 6 =
      1 / 240 * ((iteratedDeriv 6 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re -
        15 * (iteratedDeriv 2 riemannXi (1 / 2)).re * (iteratedDeriv 4 riemannXi (1 / 2)).re /
          ((riemannXi (1 / 2)).re) ^ 2 +
        30 * ((iteratedDeriv 2 riemannXi (1 / 2)).re) ^ 3 /
          ((riemannXi (1 / 2)).re) ^ 3) := by
  rw [secondaryZetaReal_six_local_of_rh hRH, iteratedDeriv_six_centeredLogXi_zero]

/-- Local central derivative formula `\label{eq:Z6localreference}` in terms of $\xi$:
$Z(6) = \frac{1}{240}\left[\frac{\xi^{(6)}(\tfrac{1}{2})}{\xi(\tfrac{1}{2})}
- \frac{15\xi''(\tfrac{1}{2})\xi^{(4)}(\tfrac{1}{2})}{[\xi(\tfrac{1}{2})]^2}
+ \frac{30[\xi''(\tfrac{1}{2})]^3}{[\xi(\tfrac{1}{2})]^3}\right]$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_six_local_xi :
    secondaryZetaReal 6 =
      1 / 240 * ((iteratedDeriv 6 riemannXi (1 / 2)).re / (riemannXi (1 / 2)).re -
        15 * (iteratedDeriv 2 riemannXi (1 / 2)).re * (iteratedDeriv 4 riemannXi (1 / 2)).re /
          ((riemannXi (1 / 2)).re) ^ 2 +
        30 * ((iteratedDeriv 2 riemannXi (1 / 2)).re) ^ 3 /
          ((riemannXi (1 / 2)).re) ^ 3) :=
  secondaryZetaReal_six_local_xi_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 4. Integrand identities for $Z(2), Z(4), Z(6)$ -/

/-- Integrand identity `\label{eq:Z2evenintegral}` / `\label{eq:Z2referenceintegral}`:
$-\frac{1}{2} \frac{(\mathscr{D}_1 L)(x)}{x^3}
= \frac{1}{2}\left(\frac{L'(x)}{x^2} - \frac{L''(x)}{x}\right)$ for $x \ne 0$. -/
theorem Z2_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    (-1 : ℝ) ^ 1 / (2 ^ 1 * ((1 - 1).factorial : ℝ)) *
        (annihilatingOp 1 centeredLogXi x / x ^ 3) =
      1 / 2 * (iteratedDeriv 1 centeredLogXi x / x ^ 2 -
        iteratedDeriv 2 centeredLogXi x / x) := by
  rw [annihilatingOp_one_centeredLogXi]
  norm_num
  field_simp [hx]
  ring

/-- Ordinary-$\xi$ integrand identity `\label{eq:Z2ordinaryxi}` for $Z(2)$ ($x \ne 0$). -/
theorem Z2_ordinaryxi_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    1 / 2 * (iteratedDeriv 1 centeredLogXi x / x ^ 2 -
        iteratedDeriv 2 centeredLogXi x / x) =
      1 / 2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x * (riemannXi ((x : ℂ) + 1 / 2)).re) +
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2)) := by
  rw [iteratedDeriv_one_centeredLogXi, iteratedDeriv_two_centeredLogXi]
  have hξ : (riemannXi ((x : ℂ) + 1 / 2)).re ≠ 0 := xiRealShift_ne_zero x
  field_simp [hx, hξ]
  ring

/-- Integrand identity `\label{eq:Z4evenintegral}` / `\label{eq:Z4referenceintegral}`:
$\frac{1}{4} \frac{(\mathscr{D}_2 L)(x)}{x^5}
= \frac{1}{4}\left(\frac{L'''(x)}{x^2} - \frac{3 L''(x)}{x^3} + \frac{3 L'(x)}{x^4}\right)$
for $x \ne 0$. -/
theorem Z4_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    (-1 : ℝ) ^ 2 / (2 ^ 2 * ((2 - 1).factorial : ℝ)) *
        (annihilatingOp 2 centeredLogXi x / x ^ 5) =
      1 / 4 * (iteratedDeriv 3 centeredLogXi x / x ^ 2 -
        3 * iteratedDeriv 2 centeredLogXi x / x ^ 3 +
        3 * iteratedDeriv 1 centeredLogXi x / x ^ 4) := by
  rw [annihilatingOp_two_centeredLogXi]
  norm_num
  field_simp [hx]

/-- Ordinary-$\xi$ integrand identity `\label{eq:Z4ordinaryxi}` for $Z(4)$ ($x \ne 0$). -/
theorem Z4_ordinaryxi_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    1 / 4 * (iteratedDeriv 3 centeredLogXi x / x ^ 2 -
        3 * iteratedDeriv 2 centeredLogXi x / x ^ 3 +
        3 * iteratedDeriv 1 centeredLogXi x / x ^ 4) =
      1 / 4 * ((iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
        2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
          (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
        3 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
        3 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
        3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [iteratedDeriv_one_centeredLogXi, iteratedDeriv_two_centeredLogXi,
    iteratedDeriv_three_centeredLogXi]
  have hξ : (riemannXi ((x : ℂ) + 1 / 2)).re ≠ 0 := xiRealShift_ne_zero x
  field_simp [hx, hξ]
  ring

/-- Integrand identity `\label{eq:Z6evenintegral}` / `\label{eq:Z6referenceintegral}`:
$-\frac{1}{16} \frac{(\mathscr{D}_3 L)(x)}{x^7} = -\frac{1}{16}\left(\frac{L^{(4)}(x)}{x^3}
- \frac{6 L'''(x)}{x^4} + \frac{15 L''(x)}{x^5} - \frac{15 L'(x)}{x^6}\right)$ for $x \ne 0$. -/
theorem Z6_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    (-1 : ℝ) ^ 3 / (2 ^ 3 * ((3 - 1).factorial : ℝ)) *
        (annihilatingOp 3 centeredLogXi x / x ^ 7) =
      -(1 / 16) * (iteratedDeriv 4 centeredLogXi x / x ^ 3 -
        6 * iteratedDeriv 3 centeredLogXi x / x ^ 4 +
        15 * iteratedDeriv 2 centeredLogXi x / x ^ 5 -
        15 * iteratedDeriv 1 centeredLogXi x / x ^ 6) := by
  rw [annihilatingOp_three_centeredLogXi]
  norm_num
  field_simp [hx]

/-- Ordinary-$\xi$ integrand identity `\label{eq:Z6ordinaryxi}` for $Z(6)$ ($x \ne 0$). -/
theorem Z6_ordinaryxi_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    -(1 / 16) * (iteratedDeriv 4 centeredLogXi x / x ^ 3 -
        6 * iteratedDeriv 3 centeredLogXi x / x ^ 4 +
        15 * iteratedDeriv 2 centeredLogXi x / x ^ 5 -
        15 * iteratedDeriv 1 centeredLogXi x / x ^ 6) =
      -(1 / 16) * ((iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
        3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
        12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
        6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4) -
        6 * (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
        18 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
        12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) +
        15 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        15 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
        15 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 6 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [iteratedDeriv_one_centeredLogXi, iteratedDeriv_two_centeredLogXi,
    iteratedDeriv_three_centeredLogXi, iteratedDeriv_four_centeredLogXi]
  have hξ : (riemannXi ((x : ℂ) + 1 / 2)).re ≠ 0 := xiRealShift_ne_zero x
  field_simp [hx, hξ]
  ring

/-! ### 5. Integrand identities for $Z(3), Z(5), Z(7)$ -/

/-- Explicit expansion $P_1(x) = Z(2) x^2$. -/
theorem evenTaylorPoly_one_eq (x : ℝ) :
    evenTaylorPoly 1 x = secondaryZetaReal 2 * x ^ 2 := by
  rw [evenTaylorPoly_def, Finset.Icc_self, Finset.sum_singleton]
  norm_num

/-- Explicit expansion $P_2(x) = Z(2) x^2 - \frac{1}{2} Z(4) x^4$. -/
theorem evenTaylorPoly_two_eq (x : ℝ) :
    evenTaylorPoly 2 x =
      secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 := by
  rw [evenTaylorPoly_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num
  ring

/-- Explicit expansion $P_3(x) = Z(2) x^2 - \frac{1}{2} Z(4) x^4 + \frac{1}{3} Z(6) x^6$. -/
theorem evenTaylorPoly_three_eq (x : ℝ) :
    evenTaylorPoly 3 x =
      secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
        1 / 3 * secondaryZetaReal 6 * x ^ 6 := by
  rw [evenTaylorPoly_def]
  have hIcc : Finset.Icc 1 3 = insert 1 {2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num
  ring

/-- Remainder integrand identity `\label{eq:Z3remainder}` for $Z(3)$. -/
theorem Z3_remainder_integrand_eq (x : ℝ) :
    (-1 : ℝ) ^ 1 * (2 * 1 + 1 : ℝ) / Real.pi *
        ((centeredLogXi x - evenTaylorPoly 1 x) / x ^ 4) =
      3 / Real.pi * ((secondaryZetaReal 2 * x ^ 2 - centeredLogXi x) / x ^ 4) := by
  rw [evenTaylorPoly_one_eq]
  ring

/-- Direct $\xi$-function integrand identity `\label{eq:Z3xi}` for $Z(3)$. -/
theorem Z3_xi_integrand_eq (x : ℝ) :
    3 / Real.pi * ((secondaryZetaReal 2 * x ^ 2 - centeredLogXi x) / x ^ 4) =
      3 / Real.pi * ((secondaryZetaReal 2 * x ^ 2 -
        Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) / x ^ 4) := by
  rw [centeredLogXi_def, xiRatio_def]

/-- Derivative integrand identity `\label{eq:Z3quick}` / `\label{eq:Z3derivative}` for $Z(3)$
($x \ne 0$). -/
theorem Z3_derivative_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    (-1 : ℝ) ^ 1 / (Real.pi * ((2 * 1 - 1)‼ : ℝ)) *
        (annihilatingOp 1 centeredLogXi x / x ^ 4) =
      1 / Real.pi * (iteratedDeriv 1 centeredLogXi x / x ^ 3 -
        iteratedDeriv 2 centeredLogXi x / x ^ 2) := by
  rw [annihilatingOp_one_centeredLogXi]
  norm_num
  field_simp [hx, Real.pi_ne_zero]
  ring

/-- Ordinary-$\xi$ integrand identity `\label{eq:Z3ordinaryxi}` for $Z(3)$ ($x \ne 0$). -/
theorem Z3_ordinaryxi_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    1 / Real.pi * (iteratedDeriv 1 centeredLogXi x / x ^ 3 -
        iteratedDeriv 2 centeredLogXi x / x ^ 2) =
      1 / Real.pi * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 2 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
        ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 2 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2)) := by
  rw [iteratedDeriv_one_centeredLogXi, iteratedDeriv_two_centeredLogXi]
  have hξ : (riemannXi ((x : ℂ) + 1 / 2)).re ≠ 0 := xiRealShift_ne_zero x
  field_simp [hx, hξ, Real.pi_ne_zero]
  ring

/-- Remainder integrand identity `\label{eq:Z5remainder}` for $Z(5)$. -/
theorem Z5_remainder_integrand_eq (x : ℝ) :
    (-1 : ℝ) ^ 2 * (2 * 2 + 1 : ℝ) / Real.pi *
        ((centeredLogXi x - evenTaylorPoly 2 x) / x ^ 6) =
      5 / Real.pi *
        ((centeredLogXi x - secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) /
          x ^ 6) := by
  rw [evenTaylorPoly_two_eq]
  ring

/-- Direct $\xi$-function integrand identity `\label{eq:Z5xi}` for $Z(5)$. -/
theorem Z5_xi_integrand_eq (x : ℝ) :
    5 / Real.pi *
        ((centeredLogXi x - secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) /
          x ^ 6) =
      5 / Real.pi *
        ((Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re) -
            secondaryZetaReal 2 * x ^ 2 + 1 / 2 * secondaryZetaReal 4 * x ^ 4) / x ^ 6) := by
  rw [centeredLogXi_def, xiRatio_def]

/-- Derivative integrand identity `\label{eq:Z5quick}` / `\label{eq:Z5derivative}` for $Z(5)$
($x \ne 0$). -/
theorem Z5_derivative_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    (-1 : ℝ) ^ 2 / (Real.pi * ((2 * 2 - 1)‼ : ℝ)) *
        (annihilatingOp 2 centeredLogXi x / x ^ 6) =
      1 / (3 * Real.pi) * (iteratedDeriv 3 centeredLogXi x / x ^ 3 -
        3 * iteratedDeriv 2 centeredLogXi x / x ^ 4 +
        3 * iteratedDeriv 1 centeredLogXi x / x ^ 5) := by
  rw [annihilatingOp_two_centeredLogXi]
  have hdf : (2 * 2 - 1)‼ = 3 := by decide
  rw [hdf]
  norm_num
  field_simp [hx, Real.pi_ne_zero]

/-- Ordinary-$\xi$ integrand identity `\label{eq:Z5ordinaryxi}` for $Z(5)$ ($x \ne 0$). -/
theorem Z5_ordinaryxi_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    1 / (3 * Real.pi) * (iteratedDeriv 3 centeredLogXi x / x ^ 3 -
        3 * iteratedDeriv 2 centeredLogXi x / x ^ 4 +
        3 * iteratedDeriv 1 centeredLogXi x / x ^ 5) =
      1 / (3 * Real.pi) * ((iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
        2 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
          (x ^ 3 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
        3 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
        3 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
        3 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [iteratedDeriv_one_centeredLogXi, iteratedDeriv_two_centeredLogXi,
    iteratedDeriv_three_centeredLogXi]
  have hξ : (riemannXi ((x : ℂ) + 1 / 2)).re ≠ 0 := xiRealShift_ne_zero x
  field_simp [hx, hξ, Real.pi_ne_zero]
  ring

/-- Remainder integrand identity `\label{eq:Z7remainder}` for $Z(7)$. -/
theorem Z7_remainder_integrand_eq (x : ℝ) :
    (-1 : ℝ) ^ 3 * (2 * 3 + 1 : ℝ) / Real.pi *
        ((centeredLogXi x - evenTaylorPoly 3 x) / x ^ 8) =
      7 / Real.pi *
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 - centeredLogXi x) / x ^ 8) := by
  rw [evenTaylorPoly_three_eq]
  ring

/-- Direct $\xi$-function integrand identity `\label{eq:Z7xi}` for $Z(7)$. -/
theorem Z7_xi_integrand_eq (x : ℝ) :
    7 / Real.pi *
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 - centeredLogXi x) / x ^ 8) =
      7 / Real.pi *
        ((secondaryZetaReal 2 * x ^ 2 - 1 / 2 * secondaryZetaReal 4 * x ^ 4 +
            1 / 3 * secondaryZetaReal 6 * x ^ 6 -
            Real.log ((riemannXi ((x : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) / x ^ 8) := by
  rw [centeredLogXi_def, xiRatio_def]

/-- Derivative integrand identity `\label{eq:Z7quick}` / `\label{eq:Z7derivative}` for $Z(7)$
($x \ne 0$). -/
theorem Z7_derivative_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    (-1 : ℝ) ^ 3 / (Real.pi * ((2 * 3 - 1)‼ : ℝ)) *
        (annihilatingOp 3 centeredLogXi x / x ^ 8) =
      -(1 / (15 * Real.pi)) * (iteratedDeriv 4 centeredLogXi x / x ^ 4 -
        6 * iteratedDeriv 3 centeredLogXi x / x ^ 5 +
        15 * iteratedDeriv 2 centeredLogXi x / x ^ 6 -
        15 * iteratedDeriv 1 centeredLogXi x / x ^ 7) := by
  rw [annihilatingOp_three_centeredLogXi]
  have hdf : (2 * 3 - 1)‼ = 15 := by decide
  rw [hdf]
  norm_num
  field_simp [hx, Real.pi_ne_zero]

/-- Ordinary-$\xi$ integrand identity `\label{eq:Z7ordinaryxi}` for $Z(7)$ ($x \ne 0$). -/
theorem Z7_ordinaryxi_integrand_eq {x : ℝ} (hx : x ≠ 0) :
    -(1 / (15 * Real.pi)) * (iteratedDeriv 4 centeredLogXi x / x ^ 4 -
        6 * iteratedDeriv 3 centeredLogXi x / x ^ 5 +
        15 * iteratedDeriv 2 centeredLogXi x / x ^ 6 -
        15 * iteratedDeriv 1 centeredLogXi x / x ^ 7) =
      -(1 / (15 * Real.pi)) * ((iteratedDeriv 4 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        4 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
        3 * ((iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) +
        12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) -
        6 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4 /
          (x ^ 4 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 4) -
        6 * (iteratedDeriv 3 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 5 * (riemannXi ((x : ℂ) + 1 / 2)).re) +
        18 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re *
            (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
        12 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3 /
          (x ^ 5 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 3) +
        15 * (iteratedDeriv 2 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 6 * (riemannXi ((x : ℂ) + 1 / 2)).re) -
        15 * ((iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2 /
          (x ^ 6 * ((riemannXi ((x : ℂ) + 1 / 2)).re) ^ 2) -
        15 * (iteratedDeriv 1 riemannXi ((x : ℂ) + 1 / 2)).re /
          (x ^ 7 * (riemannXi ((x : ℂ) + 1 / 2)).re)) := by
  rw [iteratedDeriv_one_centeredLogXi, iteratedDeriv_two_centeredLogXi,
    iteratedDeriv_three_centeredLogXi, iteratedDeriv_four_centeredLogXi]
  have hξ : (riemannXi ((x : ℂ) + 1 / 2)).re ≠ 0 := xiRealShift_ne_zero x
  field_simp [hx, hξ, Real.pi_ne_zero]
  ring

end Papers.arxiv_2610_19175
