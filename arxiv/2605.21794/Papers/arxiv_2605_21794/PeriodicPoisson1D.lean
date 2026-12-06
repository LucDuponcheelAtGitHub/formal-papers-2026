module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandela B. Quashie, J. W. Burby, Andrew J.
   Christlieb, Qi Tang, "A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
   System", arXiv:2605.21794, https://arxiv.org/abs/2605.21794v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21794.PeriodicGreens

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Distributional Solvability and Uniqueness for the 1D Periodic Monopole-Dipole Poisson Equation

This module formalizes under standard Lean axioms the distributional solvability, weak $H^1$
pairing, periodic Weyl uniqueness, and multi-particle decorated superposition theory for the
one-dimensional periodic Vlasov-Poisson equation from `arXiv:2605.21794v1`, building on the
single-source periodic Green's potentials constructed in
`Papers.arxiv_2605_21794.PeriodicGreens`.

## Main declarations

- `Papers.arxiv_2605_21794.IsPeriodicSmoothTest`,
  `Papers.arxiv_2605_21794.IsPeriodicMonopoleDipoleSol`: smooth $L$-periodic test functions
  and distributional zero-mean monopole-dipole Poisson solutions.
- `Papers.arxiv_2605_21794.integral_deriv_monopolePotential_mul_eq`,
  `Papers.arxiv_2605_21794.integral_deriv_monopolePotential_mul_eq_of_le`: weak $H^1$ pairing
  for the monopole potential against continuous piecewise-$C^1$ periodic test functions.
- `Papers.arxiv_2605_21794.periodic_weyl_ae_eq_zero`,
  `Papers.arxiv_2605_21794.periodic_poisson_1d_iff_and_unique`: one-dimensional periodic Weyl
  lemma and full existence, neutrality characterization $n_0 L = \psi^{\ast}$, smoothness, jump,
  and uniqueness theorem.
- `Papers.arxiv_2605_21794.exactMultiParticlePotential`,
  `Papers.arxiv_2605_21794.IsPeriodicMultiParticleSol`,
  `Papers.arxiv_2605_21794.periodic_multiParticle_poisson_iff_and_unique`,
  `Papers.arxiv_2605_21794.exists_nondegenerate_twoParticle_benchmark`: multi-particle
  superposition, neutrality $n_0 L = \sum_a \psi_a^{\ast}$, distinct-particle jump relations,
  uniqueness, and a non-degenerate two-particle benchmark.

## Source correspondence

- `main.tex`, Section 5:
  `\label{eq:poisson}`, `\label{eq:neutrality}` — formalized via
  `IsPeriodicMultiParticleSol`, `exactMultiParticlePotential`,
  `IsPeriodicMultiParticleSol.neutrality`, and `periodic_multiParticle_poisson_iff_and_unique`.
- `numerical-analysis.tex`, Section 6:
  `\label{thm:periodic-poisson-1d}`,
  `\label{rem:multi-particle}` — formalized via `IsPeriodicMonopoleDipoleSol`,
  `periodic_poisson_1d_iff_and_unique`, `IsPeriodicMultiParticleSol`, and
  `hasJumpAt_exactMultiParticlePotential_of_injective`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_21794

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Weak $H^1$ identity, distributional formulation, Weyl lemma, and uniqueness -/

/-- Smooth $L$-periodic test functions on $\mathbb{R}$ (representing $C^\infty(\mathbb{T})$). -/
def IsPeriodicSmoothTest (L : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ Function.Periodic w L

theorem isPeriodicSmoothTest_def (L : ℝ) (w : ℝ → ℝ) :
    IsPeriodicSmoothTest L w ↔ ContDiff ℝ ∞ w ∧ Function.Periodic w L := Iff.rfl

theorem isPeriodicSmoothTest_const (L c : ℝ) : IsPeriodicSmoothTest L (fun _ ↦ c) :=
  ⟨contDiff_const, fun _ ↦ rfl⟩

/-- Distributional solution of the zero-mean periodic monopole-dipole Poisson problem
$-\varphi''(q) = \psi^{\ast}\,\delta(q - Q) + p^{\ast}\,\delta'(q - Q) - n_0$ on $\mathbb{T}$. -/
def IsPeriodicMonopoleDipoleSol (L Q ψStar pStar n₀ : ℝ) (φ : ℝ → ℝ) : Prop :=
  Function.Periodic φ L ∧
    IntervalIntegrable φ volume 0 L ∧
    (∫ q in (0 : ℝ)..L, φ q = 0) ∧
    ∀ w : ℝ → ℝ, IsPeriodicSmoothTest L w →
      -(∫ q in (0 : ℝ)..L, φ q * iteratedDeriv 2 w q) =
        ψStar * w Q - pStar * deriv w Q - n₀ * (∫ q in (0 : ℝ)..L, w q)

theorem isPeriodicMonopoleDipoleSol_def (L Q ψStar pStar n₀ : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀ φ ↔
      Function.Periodic φ L ∧
        IntervalIntegrable φ volume 0 L ∧
        (∫ q in (0 : ℝ)..L, φ q = 0) ∧
        ∀ w : ℝ → ℝ, IsPeriodicSmoothTest L w →
          -(∫ q in (0 : ℝ)..L, φ q * iteratedDeriv 2 w q) =
            ψStar * w Q - pStar * deriv w Q - n₀ * (∫ q in (0 : ℝ)..L, w q) := Iff.rfl

/-- Core Fubini integration-by-parts identity for affine ramps against weak/piecewise-$C^1$
periodic derivatives on $[Q, Q + L]$. -/
private lemma integral_affine_mul_weakDeriv_eq {L Q c : ℝ} (hL : 0 < L)
    {v v' : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v L)
    (hv'_int : IntervalIntegrable v' volume Q (Q + L))
    (hv_ftc : ∀ a b : ℝ, Q ≤ a → a ≤ b → b ≤ Q + L → v b - v a = ∫ q in a..b, v' q) :
    ∫ q in Q..(Q + L), c * ((q - Q) / L - 1 / 2) * v' q =
      c * v Q - (c / L) * (∫ q in (0 : ℝ)..L, v q) := by
  set μ : Measure ℝ := volume.restrict (Ioc Q (Q + L))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let f : ℝ → ℝ → ℝ := fun t q ↦ S.indicator (fun p : ℝ × ℝ ↦ v' p.2) (t, q)
  have hv'_ion : IntegrableOn v' (Ioc Q (Q + L)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hv'_int
  have hdom_int : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖v' p.2‖) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod hv'_ion.norm
  have hf_meas : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) :=
    (hv'_ion.aestronglyMeasurable.comp_snd).indicator hS_meas
  have hf_int : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine hdom_int.mono' hf_meas (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp [Function.uncurry, f, hp]
    · simp [Function.uncurry, f, hp]
  have hswap := MeasureTheory.integral_integral_swap hf_int
  have hleft : (∫ q, (∫ t, f t q ∂μ) ∂μ) = ∫ q in Q..(Q + L), (q - Q) * v' q := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ ?_
    have hcongr : EqOn (fun t ↦ f t q) ((Ioo Q q).indicator fun _ ↦ v' q) (Ioc Q (Q + L)) := by
      intro t ht
      by_cases htq : t < q
      · have hm : t ∈ Ioo Q q := ⟨ht.1, htq⟩
        simp [f, S, htq, hm]
      · have hm : t ∉ Ioo Q q := fun h ↦ htq h.2
        simp [f, S, htq, hm]
    change ∫ t in Ioc Q (Q + L), f t q = (q - Q) * v' q
    have hsub1 : Ioc Q (Q + L) ∩ Ioo Q q = Ioo Q q :=
      inter_eq_right.mpr fun t ht ↦ ⟨ht.1, ht.2.le.trans hq.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioo,
      hsub1, setIntegral_const, Real.volume_real_Ioo_of_le hq.1.le, smul_eq_mul]
  have hright : (∫ t, (∫ q, f t q ∂μ) ∂μ) = L * v Q - ∫ t in (0 : ℝ)..L, v t := by
    have hinner : EqOn (fun t ↦ ∫ q, f t q ∂μ) (fun t ↦ v Q - v t) (Ioc Q (Q + L)) := by
      intro t ht
      change ∫ q in Ioc Q (Q + L), f t q = v Q - v t
      have hcongr : EqOn (fun q ↦ f t q) ((Ioc t (Q + L)).indicator v') (Ioc Q (Q + L)) := by
        intro q hq
        by_cases htq : t < q
        · have hm : q ∈ Ioc t (Q + L) := ⟨htq, hq.2⟩
          simp [f, S, htq, hm]
        · have hm : q ∉ Ioc t (Q + L) := fun h ↦ htq h.1
          simp [f, S, htq, hm]
      have hsub2 : Ioc Q (Q + L) ∩ Ioc t (Q + L) = Ioc t (Q + L) :=
        inter_eq_right.mpr fun q hq ↦ ⟨ht.1.trans hq.1, hq.2⟩
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioc,
        hsub2, ← intervalIntegral.integral_of_le ht.2,
        ← hv_ftc t (Q + L) ht.1.le ht.2 le_rfl, hv_per Q]
    change ∫ t in Ioc Q (Q + L), (∫ q, f t q ∂μ) = L * v Q - ∫ t in (0 : ℝ)..L, v t
    rw [setIntegral_congr_fun measurableSet_Ioc hinner,
      ← intervalIntegral.integral_of_le (by linarith : Q ≤ Q + L),
      intervalIntegral.integral_sub intervalIntegrable_const (hv_cont.intervalIntegrable Q (Q + L)),
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
      hv_per.intervalIntegral_add_eq Q 0, zero_add]
  have hramp : ∫ q in Q..(Q + L), (q - Q) * v' q = L * v Q - ∫ t in (0 : ℝ)..L, v t := by
    rw [← hleft, ← hswap, hright]
  have hconst_int : ∫ q in Q..(Q + L), v' q = 0 := by
    rw [← hv_ftc Q (Q + L) le_rfl (by linarith) le_rfl, hv_per Q, sub_self]
  have hlin_int : IntervalIntegrable (fun q ↦ (q - Q) * v' q) volume Q (Q + L) :=
    hv'_int.continuousOn_mul (by fun_prop)
  have heq_integrand : (fun q ↦ c * ((q - Q) / L - 1 / 2) * v' q) =
      fun q ↦ (c / L) * ((q - Q) * v' q) - (c / 2) * v' q := by
    ext q; ring
  rw [heq_integrand,
    intervalIntegral.integral_sub (hlin_int.const_mul (c / L)) (hv'_int.const_mul (c / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hramp, hconst_int]
  field_simp [hL.ne']; ring

/-- Weak $H^1$-form identity for `monopolePotential` against any continuous $L$-periodic
piecewise-$C^1$ test function $v$:
$\int_0^L \varphi_M'(q)\,v'(q)\,dq = \psi^{\ast} v(Q) - (\psi^{\ast}/L)\int_0^L v(q)\,dq$. -/
theorem integral_deriv_monopolePotential_mul_eq_of_le {L Q ψStar : ℝ} (hL : 0 < L)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v L)
    (hdv_int : IntervalIntegrable (deriv v) volume 0 L)
    (hv_ftc : ∀ a b : ℝ, Q ≤ a → a ≤ b → b ≤ Q + L → v b - v a = ∫ q in a..b, deriv v q) :
    ∫ q in (0 : ℝ)..L, deriv (monopolePotential L Q ψStar) q * deriv v q =
      ψStar * v Q - (ψStar / L) * (∫ q in (0 : ℝ)..L, v q) := by
  have hdv_intQ := hv_per.deriv.intervalIntegrable₀ hL.ne' hdv_int Q (Q + L)
  have hshift := ((periodic_monopolePotential L Q ψStar).deriv.mul hv_per.deriv
    ).intervalIntegral_add_eq 0 Q
  rw [zero_add] at hshift
  change ∫ q in (0 : ℝ)..L, (deriv (monopolePotential L Q ψStar) * deriv v) q = _
  rw [hshift]
  have hae : ∀ᵐ q ∂volume, q ∈ uIoc Q (Q + L) →
      (deriv (monopolePotential L Q ψStar) * deriv v) q =
        ψStar * ((q - Q) / L - 1 / 2) * deriv v q := by
    have hne : ∀ᵐ q ∂volume, q ≠ Q + L := by simp [ae_iff]
    filter_upwards [hne] with q hne' hq
    rw [uIoc_of_le (by linarith)] at hq
    have hqoo : q ∈ Ioo Q (Q + L) := ⟨hq.1, lt_of_le_of_ne hq.2 hne'⟩
    have hq0 : q ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
      push_cast; exact ⟨by linarith [hqoo.1], by linarith [hqoo.2]⟩
    change deriv (monopolePotential L Q ψStar) q * deriv v q = _
    rw [deriv_monopolePotential hL (ne_add_int_mul_of_mem_Ioo hL 0 hq0),
      dipolePotential_eq_on_Ioo hL hqoo]
  rw [intervalIntegral.integral_congr_ae hae]
  exact integral_affine_mul_weakDeriv_eq hL hv_cont hv_per hdv_intQ hv_ftc

/-- Weak $H^1$-form identity for `monopolePotential` against any continuous $L$-periodic
piecewise-$C^1$ test function $v$ (with integrability on $[Q, Q + L]$). -/
theorem integral_deriv_monopolePotential_mul_eq {L Q ψStar : ℝ} (hL : 0 < L)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_per : Function.Periodic v L)
    (hdv_int : IntervalIntegrable (deriv v) volume Q (Q + L))
    (hv_ftc : ∀ a b : ℝ, Q ≤ a → b ≤ Q + L → v b - v a = ∫ q in a..b, deriv v q) :
    ∫ q in (0 : ℝ)..L, deriv (monopolePotential L Q ψStar) q * deriv v q =
      ψStar * v Q - (ψStar / L) * (∫ q in (0 : ℝ)..L, v q) :=
  integral_deriv_monopolePotential_mul_eq_of_le hL hv_cont hv_per
    (hv_per.deriv.intervalIntegrable hL.ne' hdv_int 0 L)
    (fun a b ha _ hb ↦ hv_ftc a b ha hb)

/-- Necessity of charge neutrality: any distributional solution of the single-source periodic
Poisson equation satisfies $n_0 L = \psi^{\ast}$. -/
theorem IsPeriodicMonopoleDipoleSol.neutrality {L Q ψStar pStar n₀ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀ φ) :
    n₀ * L = ψStar := by
  have htest := hsol.2.2.2 (fun _ ↦ (1 : ℝ)) (isPeriodicSmoothTest_const L 1)
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by ext; exact deriv_const _ 1
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext; exact deriv_const _ 0
  simp only [hd2, hd1, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, neg_zero, mul_one,
    sub_zero, intervalIntegral.integral_const, smul_eq_mul] at htest
  linarith

/-- Existence of distributional solution: when $L > 0$ and $n_0 L = \psi^{\ast}$,
`exactSingleSourcePotential L Q ψStar pStar` solves the periodic monopole-dipole Poisson problem. -/
theorem isPeriodicMonopoleDipoleSol_exactSingleSourcePotential {L : ℝ} (hL : 0 < L)
    (Q ψStar pStar n₀ : ℝ) (hneut : n₀ * L = ψStar) :
    IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀
      (exactSingleSourcePotential L Q ψStar pStar) := by
  refine ⟨periodic_exactSingleSourcePotential L Q ψStar pStar,
    intervalIntegrable_exactSingleSourcePotential hL Q ψStar pStar 0 L,
    integral_exactSingleSourcePotential_eq_zero hL Q ψStar pStar, ?_⟩
  intro w ⟨hw_smooth, hw_per⟩
  have hw_d1_smooth : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw_smooth).2
  have hw_d2_smooth : ContDiff ℝ ∞ (deriv (deriv w)) :=
    (contDiff_infty_iff_deriv.mp hw_d1_smooth).2
  have hw_d2_eq : iteratedDeriv 2 w = deriv (deriv w) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hw_diff : Differentiable ℝ w := (contDiff_infty_iff_deriv.mp hw_smooth).1
  have hw_d1_diff : Differentiable ℝ (deriv w) := (contDiff_infty_iff_deriv.mp hw_d1_smooth).1
  have hdipole : ∫ q in (0 : ℝ)..L, dipolePotential L Q pStar q * iteratedDeriv 2 w q =
      pStar * deriv w Q := by
    have hshift := ((periodic_dipolePotential L Q pStar).mul (hw_per.iteratedDeriv 2)
      ).intervalIntegral_add_eq 0 Q
    rw [zero_add] at hshift
    change ∫ q in (0 : ℝ)..L, (dipolePotential L Q pStar * iteratedDeriv 2 w) q = _
    rw [hshift]
    have hae : ∀ᵐ q ∂volume, q ∈ uIoc Q (Q + L) →
        (dipolePotential L Q pStar * iteratedDeriv 2 w) q =
          pStar * ((q - Q) / L - 1 / 2) * deriv (deriv w) q := by
      have hne : ∀ᵐ q ∂volume, q ≠ Q + L := by simp [ae_iff]
      filter_upwards [hne] with q hne' hq
      rw [uIoc_of_le (by linarith)] at hq
      change dipolePotential L Q pStar q * iteratedDeriv 2 w q = _
      rw [dipolePotential_eq_on_Ioo hL ⟨hq.1, lt_of_le_of_ne hq.2 hne'⟩, hw_d2_eq]
    rw [intervalIntegral.integral_congr_ae hae,
      integral_affine_mul_weakDeriv_eq hL hw_d1_smooth.continuous hw_per.deriv
        (hw_d2_smooth.continuous.intervalIntegrable Q (Q + L))
        (fun a b _ _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (hw_d1_diff x).hasDerivAt)
          (hw_d2_smooth.continuous.intervalIntegrable a b)).symm)]
    have hmean_dw : ∫ q in (0 : ℝ)..L, deriv w q = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hw_diff x).hasDerivAt)
        (hw_d1_smooth.continuous.intervalIntegrable 0 L)]
      have hw0 : w L = w 0 := by simpa using hw_per 0
      linarith
    rw [hmean_dw, mul_zero, sub_zero]
  have hmonopole : ∫ q in (0 : ℝ)..L, monopolePotential L Q ψStar q * iteratedDeriv 2 w q =
      -(ψStar * w Q - n₀ * (∫ q in (0 : ℝ)..L, w q)) := by
    have hshift := ((periodic_monopolePotential L Q ψStar).mul (hw_per.iteratedDeriv 2)
      ).intervalIntegral_add_eq 0 Q
    rw [zero_add] at hshift
    change ∫ q in (0 : ℝ)..L, (monopolePotential L Q ψStar * iteratedDeriv 2 w) q = _
    rw [hshift]
    change ∫ q in Q..(Q + L), monopolePotential L Q ψStar q * iteratedDeriv 2 w q = _
    rw [hw_d2_eq]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := Q) (b := Q + L)
      (u := monopolePotential L Q ψStar) (u' := deriv (monopolePotential L Q ψStar))
      (v := deriv w) (v' := deriv (deriv w))
      (continuous_monopolePotential hL Q ψStar).continuousOn
      hw_d1_smooth.continuous.continuousOn
      (fun x hx ↦ by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
        have hx0 : x ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
          push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hne := ne_add_int_mul_of_mem_Ioo hL 0 hx0
        rw [deriv_monopolePotential hL hne]
        exact hasDerivAt_monopolePotential hL hne)
      (fun x _ ↦ (hw_d1_diff x).hasDerivAt)
      (by
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc Q (Q + L) →
            dipolePotential L Q ψStar x = deriv (monopolePotential L Q ψStar) x := by
          have hne : ∀ᵐ x ∂volume, x ≠ Q + L := by simp [ae_iff]
          filter_upwards [hne] with x hne' hx
          rw [uIoc_of_le (by linarith)] at hx
          have hx0 : x ∈ Ioo (Q + (0 : ℤ) * L) (Q + ((0 : ℤ) + 1 : ℤ) * L) := by
            push_cast; exact ⟨by linarith [hx.1], by linarith [lt_of_le_of_ne hx.2 hne']⟩
          exact (deriv_monopolePotential hL (ne_add_int_mul_of_mem_Ioo hL 0 hx0)).symm
        exact (intervalIntegrable_dipolePotential hL Q ψStar Q (Q + L)).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr hae))
      (hw_d2_smooth.continuous.intervalIntegrable Q (Q + L))
    rw [hibp, periodic_monopolePotential L Q ψStar Q, hw_per.deriv Q, sub_self, zero_sub]
    have hshift_h1 := ((periodic_monopolePotential L Q ψStar).deriv.mul hw_per.deriv
      ).intervalIntegral_add_eq Q 0
    rw [zero_add] at hshift_h1
    change -(∫ q in Q..(Q + L), (deriv (monopolePotential L Q ψStar) * deriv w) q) = _
    rw [hshift_h1]
    change -(∫ q in (0 : ℝ)..L, deriv (monopolePotential L Q ψStar) q * deriv w q) = _
    rw [integral_deriv_monopolePotential_mul_eq_of_le hL hw_smooth.continuous hw_per
      (hw_d1_smooth.continuous.intervalIntegrable 0 L)
      (fun a b _ _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hw_diff x).hasDerivAt)
        (hw_d1_smooth.continuous.intervalIntegrable a b)).symm)]
    have hn₀ : ψStar / L = n₀ := by rw [← hneut, mul_div_cancel_right₀ _ hL.ne']
    rw [hn₀]
  have hw_it2_cont : Continuous (iteratedDeriv 2 w) := hw_d2_eq ▸ hw_d2_smooth.continuous
  have hadd : (fun q ↦ exactSingleSourcePotential L Q ψStar pStar q * iteratedDeriv 2 w q) =
      fun q ↦ monopolePotential L Q ψStar q * iteratedDeriv 2 w q +
        dipolePotential L Q pStar q * iteratedDeriv 2 w q := by
    ext q; simp [exactSingleSourcePotential_def, add_mul]
  rw [hadd, intervalIntegral.integral_add
    ((intervalIntegrable_monopolePotential hL Q ψStar 0 L).mul_continuousOn
      hw_it2_cont.continuousOn)
    ((intervalIntegrable_dipolePotential hL Q pStar 0 L).mul_continuousOn
      hw_it2_cont.continuousOn),
    hmonopole, hdipole]
  ring

/-- Smooth zero-mean $L$-periodic primitive of a smooth zero-mean $L$-periodic function. -/
private lemma exists_periodicSmoothTest_deriv_eq {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : IsPeriodicSmoothTest L g) (hmean : ∫ q in (0 : ℝ)..L, g q = 0) :
    ∃ G : ℝ → ℝ, IsPeriodicSmoothTest L G ∧ (∫ q in (0 : ℝ)..L, G q = 0) ∧ deriv G = g := by
  rcases hg with ⟨hg_smooth, hg_per⟩
  set G₀ : ℝ → ℝ := fun q ↦ ∫ s in (0 : ℝ)..q, g s
  have hG₀_deriv : ∀ q, HasDerivAt G₀ (g q) q := fun q ↦
    intervalIntegral.integral_hasDerivAt_right (hg_smooth.continuous.intervalIntegrable 0 q)
      (hg_smooth.continuous.stronglyMeasurableAtFilter volume (nhds q))
      hg_smooth.continuous.continuousAt
  have hG₀_d : deriv G₀ = g := funext fun q ↦ (hG₀_deriv q).deriv
  have hG₀_smooth : ContDiff ℝ ∞ G₀ :=
    contDiff_infty_iff_deriv.mpr ⟨fun q ↦ (hG₀_deriv q).differentiableAt, hG₀_d ▸ hg_smooth⟩
  have hG₀_per : Function.Periodic G₀ L := fun q ↦ by
    dsimp [G₀]
    rw [hg_per.intervalIntegral_add_eq_add 0 q
      (fun a b ↦ hg_smooth.continuous.intervalIntegrable a b), zero_add, hmean, add_zero]
  set c : ℝ := (1 / L) * ∫ s in (0 : ℝ)..L, G₀ s
  set G : ℝ → ℝ := fun q ↦ G₀ q - c
  refine ⟨G, ⟨hG₀_smooth.sub contDiff_const, fun q ↦ by simp [G, hG₀_per q]⟩, ?_, ?_⟩
  · dsimp [G, c]
    rw [intervalIntegral.integral_sub (hG₀_smooth.continuous.intervalIntegrable 0 L)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hL.ne']; ring
  · ext q; dsimp [G]; rw [((hG₀_deriv q).sub_const c).deriv]

/-- First step of the 1D periodic Weyl lemma: if an $L$-periodic integrable zero-mean function $u$
is orthogonal to $w''$ for all smooth $L$-periodic $w$, then $u$ is orthogonal to all smooth
$L$-periodic test functions $\eta$. -/
theorem periodic_weyl_forall_smoothTest {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu_int : IntervalIntegrable u volume 0 L) (hu_mean : ∫ q in (0 : ℝ)..L, u q = 0)
    (hu_weyl : ∀ w : ℝ → ℝ, IsPeriodicSmoothTest L w →
      ∫ q in (0 : ℝ)..L, u q * iteratedDeriv 2 w q = 0) :
    ∀ η : ℝ → ℝ, IsPeriodicSmoothTest L η → ∫ q in (0 : ℝ)..L, u q * η q = 0 := by
  intro η ⟨hη_smooth, hη_per⟩
  set c : ℝ := (1 / L) * ∫ s in (0 : ℝ)..L, η s
  set η₀ : ℝ → ℝ := fun q ↦ η q - c
  have hη₀_test : IsPeriodicSmoothTest L η₀ :=
    ⟨hη_smooth.sub contDiff_const, fun q ↦ by simp [η₀, hη_per q]⟩
  have hη₀_mean : ∫ q in (0 : ℝ)..L, η₀ q = 0 := by
    dsimp [η₀, c]
    rw [intervalIntegral.integral_sub (hη_smooth.continuous.intervalIntegrable 0 L)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hL.ne']; ring
  obtain ⟨W₁, hW₁_test, hW₁_mean, hW₁_d⟩ :=
    exists_periodicSmoothTest_deriv_eq hL hη₀_test hη₀_mean
  obtain ⟨w, hw_test, -, hw_d⟩ :=
    exists_periodicSmoothTest_deriv_eq hL hW₁_test hW₁_mean
  have hw_d2 : iteratedDeriv 2 w = η₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hw_d, hW₁_d]
  have h0 := hu_weyl w hw_test
  rw [hw_d2] at h0
  have hsplit : (fun q ↦ u q * η₀ q) = fun q ↦ u q * η q - u q * c := by
    ext q; dsimp [η₀]; ring
  rw [hsplit, intervalIntegral.integral_sub
    (hu_int.mul_continuousOn hη_smooth.continuous.continuousOn) (hu_int.mul_const c),
    intervalIntegral.integral_mul_const, hu_mean, zero_mul, sub_zero] at h0
  exact h0

/-- Smooth $L$-periodization of a test function $g$ compactly supported inside an open period
$(a, a + L)$. -/
private lemma exists_periodicSmoothTest_eqOn_of_tsupport_subset_Ioo {L a : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Ioo a (a + L)) :
    ∃ η : ℝ → ℝ, IsPeriodicSmoothTest L η ∧ EqOn η g (Icc a (a + L)) := by
  have hg0 : ∀ x, x ∉ Ioo a (a + L) → g x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgs h)
  obtain ⟨εa, hεa, hga⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hgs h).1.ne rfl)
  obtain ⟨εb, hεb, hgb⟩ := Metric.eventually_nhds_iff.mp
    (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hgs h).2.ne rfl)
  set η : ℝ → ℝ := fun q ↦ g (a + Int.fract ((q - a) / L) * L)
  have hη_per : Function.Periodic η L := fun q ↦ by
    dsimp [η]
    have harg : (q + L - a) / L = (q - a) / L + 1 := by field_simp [hL.ne']; ring
    rw [harg, Int.fract_add_one]
  have hη_eqOn : EqOn η g (Icc a (a + L)) := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with rfl | hlt
    · rw [hη_per a]; dsimp [η]; simp [hg0 a (by simp), hg0 (a + L) (by simp)]
    · dsimp [η]
      have h0 : 0 ≤ (q - a) / L := div_nonneg (sub_nonneg.mpr hq.1) hL.le
      have h1 : (q - a) / L < 1 := (div_lt_one hL).mpr (by linarith)
      rw [Int.fract_eq_self.mpr ⟨h0, h1⟩, div_mul_cancel₀ _ hL.ne', add_sub_cancel]
  have hη_smooth : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro q₀
    by_cases hlat : ∀ m : ℤ, q₀ ≠ a + m * L
    · set m : ℤ := ⌊(q₀ - a) / L⌋
      have hmem := mem_Ioo_floor_shift hL hlat
      have hev : η =ᶠ[nhds q₀] fun q ↦ g (q - m * L) := by
        filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with q hq
        dsimp [η]
        have hfl : ⌊(q - a) / L⌋ = m := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hL).mpr (by linarith [hq.1]),
            (div_lt_iff₀ hL).mpr (by push_cast at hq; linarith [hq.2])⟩
        rw [Int.fract, hfl]
        congr 1
        field_simp [hL.ne']; ring
      exact ((hg.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
    · push Not at hlat
      rcases hlat with ⟨m, rfl⟩
      set δ : ℝ := min (L / 2) (min (εa / 2) (εb / 2))
      have hδ_pos : 0 < δ := by positivity
      have hev : η =ᶠ[nhds (a + m * L)] 0 := by
        filter_upwards [Ioo_mem_nhds (sub_lt_self (a + m * L) hδ_pos)
          (lt_add_of_pos_right (a + m * L) hδ_pos)] with q hq
        dsimp [η]
        have hδL : δ ≤ L / 2 := min_le_left _ _
        have hδa : δ ≤ εa / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hδb : δ ≤ εb / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rcases le_or_gt (a + m * L) q with hge | hlt
        · have harg : (q - a) / L = (q - (a + m * L)) / L + (m : ℝ) := by
            field_simp [hL.ne']; ring
          have h0 : 0 ≤ (q - (a + m * L)) / L := div_nonneg (sub_nonneg.mpr hge) hL.le
          have h1 : (q - (a + m * L)) / L < 1 := (div_lt_one hL).mpr (by linarith [hq.2])
          rw [harg, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩,
            div_mul_cancel₀ _ hL.ne']
          refine hga ?_
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [hq.2]
        · have harg : (q - a) / L = (L + q - (a + m * L)) / L + ((m - 1 : ℤ) : ℝ) := by
            push_cast; field_simp [hL.ne']; ring
          have h0 : 0 ≤ (L + q - (a + m * L)) / L := div_nonneg (by linarith [hq.1]) hL.le
          have h1 : (L + q - (a + m * L)) / L < 1 := (div_lt_one hL).mpr (by linarith)
          rw [harg, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩,
            div_mul_cancel₀ _ hL.ne']
          refine hgb ?_
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith [hq.1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨η, ⟨hη_smooth, hη_per⟩, hη_eqOn⟩

/-- **1D Periodic Weyl Lemma**: if $u$ is $L$-periodic, interval-integrable on $[0, L]$ with zero
mean, and orthogonal to $w''$ for every smooth $L$-periodic $w$, then $u = 0$ almost everywhere on
$\mathbb{R}$. -/
theorem periodic_weyl_ae_eq_zero {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu_per : Function.Periodic u L) (hu_int : IntervalIntegrable u volume 0 L)
    (hu_mean : ∫ q in (0 : ℝ)..L, u q = 0)
    (hu_weyl : ∀ w : ℝ → ℝ, IsPeriodicSmoothTest L w →
      ∫ q in (0 : ℝ)..L, u q * iteratedDeriv 2 w q = 0) :
    u =ᵐ[volume] 0 := by
  have hall := periodic_weyl_forall_smoothTest hL hu_int hu_mean hu_weyl
  have hu_all_int : ∀ a b : ℝ, IntervalIntegrable u volume a b :=
    hu_per.intervalIntegrable₀ hL.ne' hu_int
  have hae_Ioo : ∀ a : ℝ, ∀ᵐ q ∂volume, q ∈ Ioo a (a + L) → u q = 0 := by
    intro a
    have hloc : LocallyIntegrableOn u (Ioo a (a + L)) volume :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (hu_all_int a (a + L))).mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg _ hgs
    obtain ⟨η, hη_test, hη_eqOn⟩ :=
      exists_periodicSmoothTest_eqOn_of_tsupport_subset_Ioo hL hg hgs
    have hg0 : ∀ x, x ∉ Ioc a (a + L) → g x • u x = 0 := by
      intro x hx
      have hnot : x ∉ tsupport g := fun h ↦ hx ⟨(hgs h).1, (hgs h).2.le⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + L)]
    have hcongr : EqOn (fun x ↦ g x • u x) (fun x ↦ (u * η) x) (uIcc a (a + L)) := by
      rw [uIcc_of_le (by linarith)]
      intro x hx
      change g x * u x = u x * η x
      rw [mul_comm, hη_eqOn hx]
    rw [intervalIntegral.integral_congr hcongr,
      (hu_per.mul hη_test.2).intervalIntegral_add_eq a 0, zero_add]
    exact hall η hη_test
  have hcover : ∀ᵐ q ∂volume, ∀ m : ℤ,
      (q ∈ Ioo (m * L) (m * L + L) → u q = 0) ∧
      (q ∈ Ioo (m * L - L / 2) (m * L - L / 2 + L) → u q = 0) :=
    ae_all_iff.mpr fun m ↦ (hae_Ioo (m * L)).and (hae_Ioo (m * L - L / 2))
  filter_upwards [hcover] with q hq
  let m : ℤ := ⌊q / L⌋
  have hlo : (m : ℝ) * L ≤ q := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (q / L)) hL.le
    rwa [div_mul_cancel₀ _ hL.ne'] at h1
  have hhi : q < (m : ℝ) * L + L := by
    have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (q / L)) hL
    rw [div_mul_cancel₀ _ hL.ne'] at h1
    linarith
  by_cases hEq : q = (m : ℝ) * L
  · exact (hq m).2 ⟨by linarith [hEq], by linarith [hEq]⟩
  · exact (hq m).1 ⟨lt_of_le_of_ne hlo (Ne.symm hEq), hhi⟩

/-- Smoothness of `iteratedDeriv 2 w` for any smooth periodic test function $w$. -/
private lemma continuous_iteratedDeriv_two_of_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    Continuous (iteratedDeriv 2 w) := by
  have hd1 : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have hd2 : ContDiff ℝ ∞ (deriv (deriv w)) := (contDiff_infty_iff_deriv.mp hd1).2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hd2.continuous

/-- Almost-everywhere uniqueness for the periodic monopole-dipole Poisson problem. -/
theorem IsPeriodicMonopoleDipoleSol.ae_eq_exactSingleSourcePotential
    {L Q ψStar pStar n₀ : ℝ} (hL : 0 < L) {φ : ℝ → ℝ}
    (hsol : IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀ φ) :
    φ =ᵐ[volume] exactSingleSourcePotential L Q ψStar pStar := by
  have hneut := hsol.neutrality
  have hexact := isPeriodicMonopoleDipoleSol_exactSingleSourcePotential hL Q ψStar pStar n₀ hneut
  set φ₀ := exactSingleSourcePotential L Q ψStar pStar
  have hdiff_zero : (fun q ↦ φ q - φ₀ q) =ᵐ[volume] 0 := by
    refine periodic_weyl_ae_eq_zero hL (hsol.1.sub hexact.1) (hsol.2.1.sub hexact.2.1) ?_ ?_
    · rw [intervalIntegral.integral_sub hsol.2.1 hexact.2.1, hsol.2.2.1, hexact.2.2.1, sub_self]
    · intro w hw
      have hw2 := continuous_iteratedDeriv_two_of_smooth hw.1
      have h1 := hsol.2.2.2 w hw
      have h2 := hexact.2.2.2 w hw
      have hsub : (fun q ↦ (φ q - φ₀ q) * iteratedDeriv 2 w q) =
          fun q ↦ φ q * iteratedDeriv 2 w q - φ₀ q * iteratedDeriv 2 w q := by
        ext q; ring
      rw [hsub, intervalIntegral.integral_sub (hsol.2.1.mul_continuousOn hw2.continuousOn)
        (hexact.2.1.mul_continuousOn hw2.continuousOn)]
      linarith
  filter_upwards [hdiff_zero] with q hq
  exact sub_eq_zero.mp hq

/-- Pointwise everywhere uniqueness under off-particle continuity and matching particle-point
regularization $\varphi(Q) = \psi^{\ast} L / 12$. -/
theorem IsPeriodicMonopoleDipoleSol.eq_exactSingleSourcePotential
    {L Q ψStar pStar n₀ : ℝ} (hL : 0 < L) {φ : ℝ → ℝ}
    (hsol : IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀ φ)
    (hcont : ContinuousOn φ {q : ℝ | ∀ m : ℤ, q ≠ Q + m * L})
    (hQval : φ Q = ψStar * (L / 12)) :
    φ = exactSingleSourcePotential L Q ψStar pStar := by
  have hae := hsol.ae_eq_exactSingleSourcePotential hL
  ext q
  by_cases hlat : ∀ m : ℤ, q ≠ Q + m * L
  · set m : ℤ := ⌊(q - Q) / L⌋
    have hmem := mem_Ioo_floor_shift hL hlat
    let U := Ioo (Q + m * L) (Q + (m + 1 : ℤ) * L)
    have hU_sub : U ⊆ {x : ℝ | ∀ k : ℤ, x ≠ Q + k * L} :=
      fun x hx ↦ ne_add_int_mul_of_mem_Ioo hL m hx
    have hφ_contU : ContinuousOn φ U := hcont.mono hU_sub
    have hexact_contU : ContinuousOn (exactSingleSourcePotential L Q ψStar pStar) U :=
      fun x hx ↦ (contDiffAt_exactSingleSourcePotential hL (hU_sub hx)).continuousAt
        |>.continuousWithinAt
    exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isOpen_Ioo hφ_contU hexact_contU hmem
  · push Not at hlat
    rcases hlat with ⟨m, rfl⟩
    rw [hsol.1.int_mul m Q, hQval,
      (periodic_exactSingleSourcePotential L Q ψStar pStar).int_mul m Q,
      exactSingleSourcePotential_self]

/-- Complete single-source periodic monopole-dipole Poisson theorem on $[0, L)$: solvability iff
neutrality $n_0 L = \psi^{\ast}$, explicit solution `exactSingleSourcePotential`, uniqueness up to
null sets, classical smoothness and $-\varphi'' = -n_0$ on $[0, L) \setminus \{Q\}$, and interface
jump relations $[\varphi]_Q = -p^{\ast}$, $[\varphi']_Q = -\psi^{\ast}$. -/
theorem periodic_poisson_1d_iff_and_unique (L Q ψStar pStar n₀ : ℝ)
    (hL : 0 < L) (hQ : Q ∈ Ico 0 L) :
    ((∃ φ : ℝ → ℝ, IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀ φ) ↔ n₀ * L = ψStar) ∧
    (n₀ * L = ψStar →
      IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀
        (exactSingleSourcePotential L Q ψStar pStar) ∧
      (∀ φ : ℝ → ℝ, IsPeriodicMonopoleDipoleSol L Q ψStar pStar n₀ φ →
        φ =ᵐ[volume] exactSingleSourcePotential L Q ψStar pStar) ∧
      (∀ q ∈ Ico 0 L, q ≠ Q →
        ContDiffAt ℝ ∞ (exactSingleSourcePotential L Q ψStar pStar) q ∧
        -iteratedDeriv 2 (exactSingleSourcePotential L Q ψStar pStar) q = -n₀) ∧
      HasJumpAt (exactSingleSourcePotential L Q ψStar pStar) Q (-pStar) ∧
      HasJumpAt (deriv (exactSingleSourcePotential L Q ψStar pStar)) Q (-ψStar)) := by
  refine ⟨⟨fun ⟨_, hφ⟩ ↦ hφ.neutrality,
    fun hneut ↦ ⟨_, isPeriodicMonopoleDipoleSol_exactSingleSourcePotential hL Q ψStar pStar n₀
      hneut⟩⟩, fun hneut ↦ ?_⟩
  refine ⟨isPeriodicMonopoleDipoleSol_exactSingleSourcePotential hL Q ψStar pStar n₀ hneut,
    fun _ hφ ↦ hφ.ae_eq_exactSingleSourcePotential hL, ?_,
    hasJumpAt_exactSingleSourcePotential hL Q ψStar pStar,
    hasJumpAt_deriv_exactSingleSourcePotential hL Q ψStar pStar⟩
  intro q hq hqQ
  have hlat : ∀ m : ℤ, q ≠ Q + m * L := by
    intro m hEq
    have hm1 : -1 < m := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
        (by linarith [hq.1, hQ.2] : (-1 : ℝ) * L < (m : ℝ) * L)
    have hm2 : m < 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
        (by linarith [hq.2, hQ.1] : (m : ℝ) * L < (1 : ℝ) * L)
    have hm0 : m = 0 := by omega
    exact hqQ (by simpa [hm0] using hEq)
  refine ⟨contDiffAt_exactSingleSourcePotential hL hlat, ?_⟩
  rw [iteratedDeriv_two_exactSingleSourcePotential hL hlat, ← hneut, mul_div_cancel_right₀ _ hL.ne']

/-! ### Multi-particle decorated charge superposition and neutrality -/

/-- Exact periodic electrostatic potential generated by $N_p$ decorated particles with positions
`Q`, monopole weights `ψStar`, and dipole weights `pStar`. -/
noncomputable def exactMultiParticlePotential (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (q : ℝ) : ℝ :=
  ∑ a : Fin N_p, exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q

theorem exactMultiParticlePotential_def (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (q : ℝ) :
    exactMultiParticlePotential L N_p Q ψStar pStar q =
      ∑ a : Fin N_p, exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q := by rfl

@[simp]
theorem exactMultiParticlePotential_one (L : ℝ) (Q ψStar pStar : Fin 1 → ℝ) (q : ℝ) :
    exactMultiParticlePotential L 1 Q ψStar pStar q =
      exactSingleSourcePotential L (Q 0) (ψStar 0) (pStar 0) q := by
  simp [exactMultiParticlePotential]

/-- Distributional solution of the $N_p$-particle periodic decorated Poisson equation
$-\varphi''(q) = \sum_{a=1}^{N_p}
  \bigl(\psi_a^{\ast}\delta(q - Q_a) + p_a^{\ast}\delta'(q - Q_a)\bigr) - n_0$
with zero mean on $[0, L]$. -/
def IsPeriodicMultiParticleSol (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (n₀ : ℝ) (φ : ℝ → ℝ) : Prop :=
  Function.Periodic φ L ∧
    IntervalIntegrable φ volume 0 L ∧
    (∫ q in (0 : ℝ)..L, φ q = 0) ∧
    ∀ w : ℝ → ℝ, IsPeriodicSmoothTest L w →
      -(∫ q in (0 : ℝ)..L, φ q * iteratedDeriv 2 w q) =
        (∑ a : Fin N_p, (ψStar a * w (Q a) - pStar a * deriv w (Q a))) -
          n₀ * (∫ q in (0 : ℝ)..L, w q)

theorem isPeriodicMultiParticleSol_def (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (n₀ : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀ φ ↔
      Function.Periodic φ L ∧
        IntervalIntegrable φ volume 0 L ∧
        (∫ q in (0 : ℝ)..L, φ q = 0) ∧
        ∀ w : ℝ → ℝ, IsPeriodicSmoothTest L w →
          -(∫ q in (0 : ℝ)..L, φ q * iteratedDeriv 2 w q) =
            (∑ a : Fin N_p, (ψStar a * w (Q a) - pStar a * deriv w (Q a))) -
              n₀ * (∫ q in (0 : ℝ)..L, w q) := Iff.rfl

@[simp]
theorem isPeriodicMultiParticleSol_one_iff (L : ℝ) (Q ψStar pStar : Fin 1 → ℝ)
    (n₀ : ℝ) (φ : ℝ → ℝ) :
    IsPeriodicMultiParticleSol L 1 Q ψStar pStar n₀ φ ↔
      IsPeriodicMonopoleDipoleSol L (Q 0) (ψStar 0) (pStar 0) n₀ φ := by
  simp [IsPeriodicMultiParticleSol, IsPeriodicMonopoleDipoleSol]

theorem periodic_exactMultiParticlePotential (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) :
    Function.Periodic (exactMultiParticlePotential L N_p Q ψStar pStar) L := fun q ↦ by
  simp only [exactMultiParticlePotential]
  exact Finset.sum_congr rfl fun a _ ↦
    periodic_exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q

/-- Descent of `exactMultiParticlePotential` to `AddCircle L`. -/
noncomputable def exactMultiParticlePotentialTorus (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) : AddCircle L → ℝ :=
  (periodic_exactMultiParticlePotential L N_p Q ψStar pStar).lift

@[simp, grind =]
theorem exactMultiParticlePotentialTorus_coe (L : ℝ) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (q : ℝ) :
    exactMultiParticlePotentialTorus L N_p Q ψStar pStar (q : AddCircle L) =
      exactMultiParticlePotential L N_p Q ψStar pStar q := by rfl

theorem intervalIntegrable_exactMultiParticlePotential {L : ℝ} (hL : 0 < L) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (a b : ℝ) :
    IntervalIntegrable (exactMultiParticlePotential L N_p Q ψStar pStar) volume a b := by
  have hEq : exactMultiParticlePotential L N_p Q ψStar pStar =
      ∑ i ∈ Finset.univ, exactSingleSourcePotential L (Q i) (ψStar i) (pStar i) := by
    ext q; simp [exactMultiParticlePotential]
  rw [hEq]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    intervalIntegrable_exactSingleSourcePotential hL (Q i) (ψStar i) (pStar i) a b

theorem memLp_exactMultiParticlePotential {L : ℝ} (hL : 0 < L) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (p : ℝ≥0∞) :
    MemLp (exactMultiParticlePotential L N_p Q ψStar pStar) p (volume.restrict (Ioc 0 L)) := by
  unfold exactMultiParticlePotential
  exact memLp_finsetSum Finset.univ fun i _ ↦
    memLp_exactSingleSourcePotential hL (Q i) (ψStar i) (pStar i) p

theorem integral_exactMultiParticlePotential_eq_zero {L : ℝ} (hL : 0 < L) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) :
    ∫ q in (0 : ℝ)..L, exactMultiParticlePotential L N_p Q ψStar pStar q = 0 := by
  unfold exactMultiParticlePotential
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    intervalIntegrable_exactSingleSourcePotential hL (Q i) (ψStar i) (pStar i) 0 L]
  simp [integral_exactSingleSourcePotential_eq_zero hL]

/-- Necessity of the multi-particle neutrality constraint
$n_0 L = \sum_{a=1}^{N_p} \psi_a^{\ast}$. -/
theorem IsPeriodicMultiParticleSol.neutrality {L : ℝ} {N_p : ℕ}
    {Q ψStar pStar : Fin N_p → ℝ} {n₀ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀ φ) :
    n₀ * L = ∑ a : Fin N_p, ψStar a := by
  have htest := hsol.2.2.2 (fun _ ↦ (1 : ℝ)) (isPeriodicSmoothTest_const L 1)
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by ext; exact deriv_const _ 1
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; ext; exact deriv_const _ 0
  simp only [hd2, hd1, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, neg_zero, mul_one,
    sub_zero, intervalIntegral.integral_const, smul_eq_mul] at htest
  linarith

/-- Existence of the multi-particle periodic Poisson solution under neutrality
$n_0 L = \sum_a \psi_a^{\ast}$. -/
theorem isPeriodicMultiParticleSol_exactMultiParticlePotential {L : ℝ} (hL : 0 < L)
    (N_p : ℕ) (Q ψStar pStar : Fin N_p → ℝ) (n₀ : ℝ)
    (hneut : n₀ * L = ∑ a : Fin N_p, ψStar a) :
    IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀
      (exactMultiParticlePotential L N_p Q ψStar pStar) := by
  refine ⟨periodic_exactMultiParticlePotential L N_p Q ψStar pStar,
    intervalIntegrable_exactMultiParticlePotential hL N_p Q ψStar pStar 0 L,
    integral_exactMultiParticlePotential_eq_zero hL N_p Q ψStar pStar, ?_⟩
  intro w hw
  have hw2_cont := continuous_iteratedDeriv_two_of_smooth hw.1
  have hper_each : ∀ a : Fin N_p,
      IsPeriodicMonopoleDipoleSol L (Q a) (ψStar a) (pStar a) (ψStar a / L)
        (exactSingleSourcePotential L (Q a) (ψStar a) (pStar a)) :=
    fun a ↦ isPeriodicMonopoleDipoleSol_exactSingleSourcePotential hL (Q a) (ψStar a) (pStar a)
      (ψStar a / L) (div_mul_cancel₀ _ hL.ne')
  have hsum_fn : (fun q ↦ exactMultiParticlePotential L N_p Q ψStar pStar q *
      iteratedDeriv 2 w q) =
      fun q ↦ ∑ a : Fin N_p, exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q *
        iteratedDeriv 2 w q := by
    ext q; simp [exactMultiParticlePotential, Finset.sum_mul]
  rw [hsum_fn, intervalIntegral.integral_finsetSum fun a _ ↦
    (intervalIntegrable_exactSingleSourcePotential hL (Q a) (ψStar a) (pStar a) 0 L
      ).mul_continuousOn hw2_cont.continuousOn,
    ← Finset.sum_neg_distrib]
  have hterms : (∑ a : Fin N_p, -(∫ q in (0 : ℝ)..L,
      exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q * iteratedDeriv 2 w q)) =
      ∑ a : Fin N_p, (ψStar a * w (Q a) - pStar a * deriv w (Q a) -
        (ψStar a / L) * (∫ q in (0 : ℝ)..L, w q)) :=
    Finset.sum_congr rfl fun a _ ↦ (hper_each a).2.2.2 w hw
  rw [hterms, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hneut,
    mul_div_cancel_right₀ _ hL.ne']

/-- Almost-everywhere uniqueness for the multi-particle periodic Poisson problem. -/
theorem IsPeriodicMultiParticleSol.ae_eq_exactMultiParticlePotential {L : ℝ} (hL : 0 < L)
    {N_p : ℕ} {Q ψStar pStar : Fin N_p → ℝ} {n₀ : ℝ} {φ : ℝ → ℝ}
    (hsol : IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀ φ) :
    φ =ᵐ[volume] exactMultiParticlePotential L N_p Q ψStar pStar := by
  have hneut := hsol.neutrality
  have hexact := isPeriodicMultiParticleSol_exactMultiParticlePotential hL N_p Q ψStar pStar
    n₀ hneut
  set φ₀ := exactMultiParticlePotential L N_p Q ψStar pStar
  have hdiff_zero : (fun q ↦ φ q - φ₀ q) =ᵐ[volume] 0 := by
    refine periodic_weyl_ae_eq_zero hL (hsol.1.sub hexact.1) (hsol.2.1.sub hexact.2.1) ?_ ?_
    · rw [intervalIntegral.integral_sub hsol.2.1 hexact.2.1, hsol.2.2.1, hexact.2.2.1, sub_self]
    · intro w hw
      have hw2_cont := continuous_iteratedDeriv_two_of_smooth hw.1
      have h1 := hsol.2.2.2 w hw
      have h2 := hexact.2.2.2 w hw
      have hsub : (fun q ↦ (φ q - φ₀ q) * iteratedDeriv 2 w q) =
          fun q ↦ φ q * iteratedDeriv 2 w q - φ₀ q * iteratedDeriv 2 w q := by
        ext q; ring
      rw [hsub, intervalIntegral.integral_sub
        (hsol.2.1.mul_continuousOn hw2_cont.continuousOn)
        (hexact.2.1.mul_continuousOn hw2_cont.continuousOn)]
      linarith
  filter_upwards [hdiff_zero] with q hq
  exact sub_eq_zero.mp hq

/-- Interface jumps of `exactMultiParticlePotential` at each particle $Q_a$ when particle locations
are distinct in $[0, L)$. -/
theorem hasJumpAt_exactMultiParticlePotential_of_injective {L : ℝ} (hL : 0 < L) {N_p : ℕ}
    {Q ψStar pStar : Fin N_p → ℝ} (hQ : ∀ a : Fin N_p, Q a ∈ Ico 0 L)
    (hinj : Function.Injective Q) (a : Fin N_p) :
    HasJumpAt (exactMultiParticlePotential L N_p Q ψStar pStar) (Q a) (-pStar a) ∧
    HasJumpAt (deriv (exactMultiParticlePotential L N_p Q ψStar pStar)) (Q a) (-ψStar a) := by
  have hlat_other : ∀ b : Fin N_p, b ≠ a → ∀ m : ℤ, Q a ≠ Q b + m * L := by
    intro b hba m hEq
    have hm1 : -1 < m := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
        (by linarith [(hQ a).1, (hQ b).2] : (-1 : ℝ) * L < (m : ℝ) * L)
    have hm2 : m < 1 := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hL).mp
        (by linarith [(hQ a).2, (hQ b).1] : (m : ℝ) * L < (1 : ℝ) * L)
    have hm0 : m = 0 := by omega
    exact hba (hinj (by simpa [hm0] using hEq.symm))
  set rest : ℝ → ℝ := fun q ↦ ∑ b ∈ Finset.univ.erase a,
    exactSingleSourcePotential L (Q b) (ψStar b) (pStar b) q
  have hrest_smooth : ContDiffAt ℝ ∞ rest (Q a) := by
    dsimp [rest]
    exact ContDiffAt.sum fun b hb ↦ contDiffAt_exactSingleSourcePotential hL
      (hlat_other b (Finset.ne_of_mem_erase hb))
  have hsplit : exactMultiParticlePotential L N_p Q ψStar pStar =
      fun q ↦ exactSingleSourcePotential L (Q a) (ψStar a) (pStar a) q + rest q := by
    ext q
    dsimp [exactMultiParticlePotential, rest]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  constructor
  · rw [hsplit]
    have h := (hasJumpAt_exactSingleSourcePotential hL (Q a) (ψStar a) (pStar a)).add
      (hasJumpAt_zero_of_continuousAt hrest_smooth.continuousAt)
    rw [add_zero] at h
    exact h
  · have hrest_d1_smooth : ContDiffAt ℝ ∞ (deriv rest) (Q a) :=
      hrest_smooth.derivWithin (by simp)
    have hrest_c1 : ContDiffAt ℝ (1 : ℕ) rest (Q a) := hrest_smooth.of_le (by simp)
    have hrest_diff : ∀ᶠ q in nhds (Q a), DifferentiableAt ℝ rest q :=
      (hrest_c1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt one_ne_zero
    have hsum : HasJumpAt
        (fun q ↦ deriv (exactSingleSourcePotential L (Q a) (ψStar a) (pStar a)) q + deriv rest q)
        (Q a) (-ψStar a) := by
      have h := (hasJumpAt_deriv_exactSingleSourcePotential hL (Q a) (ψStar a) (pStar a)).add
        (hasJumpAt_zero_of_continuousAt hrest_d1_smooth.continuousAt)
      rw [add_zero] at h
      exact h
    rw [hsplit]
    refine hsum.congr_off_point ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (Q a) hL),
        nhdsWithin_le_nhds hrest_diff] with q hq hrd
      have hq0 : q ∈ Ioo (Q a + (0 : ℤ) * L) (Q a + ((0 : ℤ) + 1 : ℤ) * L) := by
        push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hda := (hasDerivAt_exactSingleSourcePotential hL
        (pStar := pStar a) (ψStar := ψStar a)
        (ne_add_int_mul_of_mem_Ioo hL 0 hq0)).differentiableAt
      exact (deriv_add hda hrd).symm
    · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (Q a) hL),
        nhdsWithin_le_nhds hrest_diff] with q hq hrd
      have hq1 : q ∈ Ioo (Q a + (-1 : ℤ) * L) (Q a + ((-1 : ℤ) + 1 : ℤ) * L) := by
        push_cast; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hda := (hasDerivAt_exactSingleSourcePotential hL
        (pStar := pStar a) (ψStar := ψStar a)
        (ne_add_int_mul_of_mem_Ioo hL (-1) hq1)).differentiableAt
      exact (deriv_add hda hrd).symm

/-- Full multi-particle periodic Poisson solvability and uniqueness theorem: solvable iff
$n_0 L = \sum_{a=1}^{N_p} \psi_a^{\ast}$, with unique $L^1_{\mathrm{loc}}$ solution given by
`exactMultiParticlePotential`. -/
theorem periodic_multiParticle_poisson_iff_and_unique (L : ℝ) (hL : 0 < L) (N_p : ℕ)
    (Q ψStar pStar : Fin N_p → ℝ) (n₀ : ℝ) :
    ((∃ φ : ℝ → ℝ, IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀ φ) ↔
      n₀ * L = ∑ a : Fin N_p, ψStar a) ∧
    (n₀ * L = ∑ a : Fin N_p, ψStar a →
      IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀
        (exactMultiParticlePotential L N_p Q ψStar pStar) ∧
      ∀ φ : ℝ → ℝ, IsPeriodicMultiParticleSol L N_p Q ψStar pStar n₀ φ →
        φ =ᵐ[volume] exactMultiParticlePotential L N_p Q ψStar pStar) :=
  ⟨⟨fun ⟨_, hφ⟩ ↦ hφ.neutrality,
    fun hneut ↦ ⟨_, isPeriodicMultiParticleSol_exactMultiParticlePotential hL N_p Q ψStar pStar
      n₀ hneut⟩⟩,
    fun hneut ↦ ⟨isPeriodicMultiParticleSol_exactMultiParticlePotential hL N_p Q ψStar pStar
      n₀ hneut, fun _ hφ ↦ hφ.ae_eq_exactMultiParticlePotential hL⟩⟩

/-- Concrete non-vacuity benchmark: two distinct decorated particles in $[0, 1)$ with nonzero
monopole and dipole weights satisfying neutrality $n_0 L = \psi_0^{\ast} + \psi_1^{\ast}$,
inhabiting `IsPeriodicMultiParticleSol` with non-degenerate interface jumps. -/
theorem exists_nondegenerate_twoParticle_benchmark :
    ∃ (L : ℝ) (Q ψStar pStar : Fin 2 → ℝ) (n₀ : ℝ) (φ : ℝ → ℝ),
      0 < L ∧
      Function.Injective Q ∧
      (∀ a : Fin 2, Q a ∈ Ico 0 L ∧ ψStar a ≠ 0 ∧ pStar a ≠ 0) ∧
      n₀ * L = ∑ a : Fin 2, ψStar a ∧
      IsPeriodicMultiParticleSol L 2 Q ψStar pStar n₀ φ ∧
      ∀ a : Fin 2, HasJumpAt φ (Q a) (-pStar a) ∧ HasJumpAt (deriv φ) (Q a) (-ψStar a) := by
  let L : ℝ := 1
  let Q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let ψStar : Fin 2 → ℝ := ![1, 2]
  let pStar : Fin 2 → ℝ := ![1, -1]
  let n₀ : ℝ := 3
  have hL : 0 < L := by norm_num [L]
  have hQ : ∀ a : Fin 2, Q a ∈ Ico 0 L := fun a ↦ by fin_cases a <;> norm_num [Q, L]
  have hinj : Function.Injective Q := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Q] <;> norm_num at hab
  have hneut : n₀ * L = ∑ a : Fin 2, ψStar a := by simp [Fin.sum_univ_two, n₀, L, ψStar]; norm_num
  refine ⟨L, Q, ψStar, pStar, n₀, exactMultiParticlePotential L 2 Q ψStar pStar, hL, hinj, ?_,
    hneut, isPeriodicMultiParticleSol_exactMultiParticlePotential hL 2 Q ψStar pStar n₀ hneut,
    fun a ↦ hasJumpAt_exactMultiParticlePotential_of_injective hL hQ hinj a⟩
  intro a; fin_cases a <;> norm_num [Q, ψStar, pStar, L]

end Papers.arxiv_2605_21794
