module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.InverseMap
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Raney Asymptotics and Uniform Estimates

This module formalizes Appendix `\ref{app:raney-asymp}` and Lemma `\ref{lem:raney-gap}` from
Appendix `\ref{app:rankone-form}` of Oleg Alekseev, *Spectral Structure of the Mixed Hessian of
the Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`):

* Exact Robbins–Stirling multiplicative representation of `raneyCoeff s p m`, uniform upper bound
  (`\label{prop:raney-uniform}`), and exponential gap away from the critical slope
  (`\label{lem:raney-gap}`).
* Repaired uniform one-term asymptotic expansion (`\label{lem:raney-uniform-expansion}`) with the
  sharp error bound $|\varepsilon_{s,p}(m)| \le C_s p^2 / m$, together with fixed-$p$ asymptotics
  for $R_{s,p}(m)$ and $R_{s,p}(m)^2$ (`\label{prop:raney-asymp}`).
* Compiling counterexample disproving the unguarded $O(1/m)$ error bound claimed in
  `\label{lem:raney-uniform-expansion}` (`appendices/app-raney-asymptotics.tex:135–146`).

## Source correspondence

* Appendix `\ref{app:raney-asymptotics}` (`appendices/app-raney-asymptotics.tex`):
  `\label{prop:raney-asymp}`, `\label{prop:raney-uniform}`,
  `\label{lem:raney-uniform-expansion}`.
* Appendix `\ref{app:rankone-form}` (`appendices/app-rankone.tex`):
  `\label{lem:raney-gap}`.

## Formalization notes

* `\label{lem:raney-uniform-expansion}` (`appendices/app-raney-asymptotics.tex:135–146`)
  states $|\varepsilon_{s,p}(m)| \le C_{s,\theta}/m$ uniformly for $1 \le p \le \theta m$. This
  omits the $-m\Phi(p/m) \asymp -p^2/m$ convexity term; along $p = k, m = 2k$ at $s = 2,
  \theta = 1/2$, $\varepsilon_{2,k}(2k) \to -1$ exponentially
  (`raneyCoeff_uniform_expansion_erratum_counterexample`). The repaired sharp bound
  $|\varepsilon_{s,p}(m)| \le C_s p^2 / m$ holds uniformly for all $p \ge 1, m \ge 1$
  (`raneyCoeff_uniform_expansion_repaired`).
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped PowerSeries ENNReal Real

namespace Papers.arxiv_2603_23424

/-! ### Raney amplitude and convex entropy function -/

section AmplitudeAndPhi

/-- The asymptotic Raney amplitude
$A_{s,p} := \frac{p M^p}{\sqrt{2\pi s (s-1)}} =
\frac{p}{\sqrt{2\pi}} \frac{s^{p-1/2}}{(s-1)^{p+1/2}}$. -/
noncomputable def raneyAmp (s p : ℕ) : ℝ :=
  (p : ℝ) * MVal s ^ p / Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1))

/-- Unfolding identity for `raneyAmp`. -/
theorem raneyAmp_def (s p : ℕ) :
    raneyAmp s p = (p : ℝ) * MVal s ^ p / Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1)) :=
  rfl

/-- Positivity of `raneyAmp s p` for `2 ≤ s` and `1 ≤ p`. -/
theorem raneyAmp_pos {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) : 0 < raneyAmp s p := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hM : 0 < MVal s := MVal_pos hs
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [raneyAmp_def]
  positivity

/-- Equivalence with the half-integer-power formula in `\eqref{eq:app-Raney-asymp}`. -/
theorem raneyAmp_eq_rpow {s p : ℕ} (hs : 2 ≤ s) :
    raneyAmp s p = (p : ℝ) / Real.sqrt (2 * Real.pi) *
      ((s : ℝ) ^ ((p : ℝ) - 1 / 2) / ((s : ℝ) - 1) ^ ((p : ℝ) + 1 / 2)) := by
  have hs0 : (0 : ℝ) < s := by positivity
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hsqrt : Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1)) =
      Real.sqrt (2 * Real.pi) * ((s : ℝ) ^ (1 / 2 : ℝ) * ((s : ℝ) - 1) ^ (1 / 2 : ℝ)) := by
    rw [mul_assoc (2 * Real.pi), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hs0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hs_pow : (s : ℝ) ^ (p : ℝ) = (s : ℝ) ^ ((p : ℝ) - 1 / 2) * (s : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs0]; ring_nf
  have hs1_pow : ((s : ℝ) - 1) ^ ((p : ℝ) + 1 / 2) =
      ((s : ℝ) - 1) ^ (p : ℝ) * ((s : ℝ) - 1) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add hs1]
  rw [raneyAmp_def, MVal_def, div_pow, ← Real.rpow_natCast (s : ℝ) p,
    ← Real.rpow_natCast ((s : ℝ) - 1) p, hsqrt, hs_pow, hs1_pow]
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hr1 : (s : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hr2 : ((s : ℝ) - 1) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hr3 : ((s : ℝ) - 1) ^ (p : ℝ) ≠ 0 := by positivity
  field_simp [h2pi, hr1, hr2, hr3]

/-- The convex rate function $\Phi_s(t) := \log(\zeta_c^{-1}) + t\log M -
[(s+t)\log(s+t) - (s-1+t)\log(s-1+t)]$. -/
noncomputable def phiConv (s : ℕ) (t : ℝ) : ℝ :=
  Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s) -
    (((s : ℝ) + t) * Real.log ((s : ℝ) + t) - ((s : ℝ) - 1 + t) * Real.log ((s : ℝ) - 1 + t))

theorem phiConv_def (s : ℕ) (t : ℝ) :
    phiConv s t = Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s) -
      (((s : ℝ) + t) * Real.log ((s : ℝ) + t) - ((s : ℝ) - 1 + t) * Real.log ((s : ℝ) - 1 + t)) :=
  rfl

/-- Derivative of `phiConv s` for `t ≥ 0`:
$\Phi_s'(t) = \log M - \log\!\bigl(\frac{s+t}{s-1+t}\bigr)$. -/
noncomputable def phiDeriv (s : ℕ) (t : ℝ) : ℝ :=
  Real.log (MVal s) - Real.log (((s : ℝ) + t) / ((s : ℝ) - 1 + t))

theorem phiConv_zero {s : ℕ} (hs : 2 ≤ s) : phiConv s 0 = 0 := by
  have hs0 : (0 : ℝ) < s := by positivity
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hpow : (s : ℝ) ^ s ≠ 0 := by positivity
  have hpow1 : ((s : ℝ) - 1) ^ (s - 1) ≠ 0 := by positivity
  rw [phiConv, zero_mul, add_zero, add_zero, add_zero, inv_zetaC_eq s,
    Real.log_div hpow hpow1, Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ s)]
  push_cast
  ring

theorem phiDeriv_zero (s : ℕ) : phiDeriv s 0 = 0 := by
  rw [phiDeriv, add_zero, add_zero, MVal_def, sub_self]

theorem hasDerivAt_phiConv {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (phiConv s) (phiDeriv s t) t := by
  have hs1 : (0 : ℝ) < s - 1 + t := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hs0 : (0 : ℝ) < s + t := by linarith
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log ((zetaC s)⁻¹) + u * Real.log (MVal s))
      (Real.log (MVal s)) t := by
    have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log (MVal s)) (Real.log (MVal s)) t := by
      simpa using (hasDerivAt_id' t).mul_const (Real.log (MVal s))
    exact hmul.const_add (Real.log ((zetaC s)⁻¹))
  have h2 : HasDerivAt (fun u : ℝ ↦ ((s : ℝ) + u) * Real.log ((s : ℝ) + u))
      (Real.log ((s : ℝ) + t) + 1) t := by
    have ha : HasDerivAt (fun u : ℝ ↦ (s : ℝ) + u) 1 t := (hasDerivAt_id' t).const_add (s : ℝ)
    refine (ha.fun_mul (ha.log hs0.ne')).congr_deriv ?_
    rw [one_mul, mul_div_cancel₀ _ hs0.ne', add_comm]
  have h3 : HasDerivAt (fun u : ℝ ↦ ((s : ℝ) - 1 + u) * Real.log ((s : ℝ) - 1 + u))
      (Real.log ((s : ℝ) - 1 + t) + 1) t := by
    have hb : HasDerivAt (fun u : ℝ ↦ (s : ℝ) - 1 + u) 1 t :=
      (hasDerivAt_id' t).const_add ((s : ℝ) - 1)
    refine (hb.fun_mul (hb.log hs1.ne')).congr_deriv ?_
    rw [one_mul, mul_div_cancel₀ _ hs1.ne', add_comm]
  have htot := h1.fun_sub (h2.fun_sub h3)
  refine htot.congr_deriv ?_
  rw [phiDeriv, Real.log_div hs0.ne' hs1.ne']
  ring

theorem hasDerivAt_phiDeriv {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (phiDeriv s) (1 / (((s : ℝ) + t) * ((s : ℝ) - 1 + t))) t := by
  have hs2 : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
  have hs1 : (0 : ℝ) < s - 1 + t := by linarith
  have hs0 : (0 : ℝ) < s + t := by linarith
  have hnum : HasDerivAt (fun u : ℝ ↦ Real.log ((s : ℝ) + u)) (1 / ((s : ℝ) + t)) t :=
    ((hasDerivAt_id' t).const_add (s : ℝ)).log hs0.ne'
  have hden : HasDerivAt (fun u : ℝ ↦ Real.log ((s : ℝ) - 1 + u)) (1 / ((s : ℝ) - 1 + t)) t :=
    ((hasDerivAt_id' t).const_add ((s : ℝ) - 1)).log hs1.ne'
  have hsub := (hnum.fun_sub hden).const_sub (Real.log (MVal s))
  have hcongr : (fun u : ℝ ↦ Real.log (MVal s) -
      (Real.log ((s : ℝ) + u) - Real.log ((s : ℝ) - 1 + u))) =ᶠ[𝓝 t] phiDeriv s := by
    filter_upwards [eventually_gt_nhds (by linarith : -(1 / 2 : ℝ) < t)] with u hu
    have hu0 : (s : ℝ) + u ≠ 0 := by linarith
    have hu1 : (s : ℝ) - 1 + u ≠ 0 := by linarith
    rw [phiDeriv, Real.log_div hu0 hu1]
  refine (hsub.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  field_simp [hs0.ne', hs1.ne']
  ring

theorem phiDeriv_mono {s : ℕ} (hs : 2 ≤ s) : MonotoneOn (phiDeriv s) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_phiDeriv hs hx).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun x hx ↦ (hasDerivAt_phiDeriv hs hx.le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    rw [Set.mem_Ioi] at hx
    rw [(hasDerivAt_phiDeriv hs hx.le).deriv]
    have hs1 : (0 : ℝ) < s - 1 + x := by
      have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
      linarith
    have hs0 : (0 : ℝ) < s + x := by linarith
    positivity

theorem phiDeriv_nonneg {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phiDeriv s t := by
  rw [← phiDeriv_zero s]
  exact phiDeriv_mono hs le_rfl ht ht

theorem phiDeriv_pos {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 < t) : 0 < phiDeriv s t := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hs1t : (0 : ℝ) < s - 1 + t := by linarith
  have hlt : ((s : ℝ) + t) / ((s : ℝ) - 1 + t) < MVal s := by
    rw [MVal_def, div_lt_div_iff₀ hs1t hs1]
    nlinarith
  rw [phiDeriv, sub_pos]
  exact Real.log_lt_log (by positivity) hlt

theorem phiConv_nonneg {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ phiConv s t := by
  have hmono : MonotoneOn (phiConv s) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hasDerivAt_phiConv hs hx).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx ↦ (hasDerivAt_phiConv hs hx.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      rw [(hasDerivAt_phiConv hs hx.le).deriv]
      exact phiDeriv_nonneg hs hx.le
  rw [← phiConv_zero hs]
  exact hmono le_rfl ht ht

theorem phiDeriv_le_div {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    phiDeriv s t ≤ t / ((s : ℝ) * ((s : ℝ) - 1)) := by
  let g : ℝ → ℝ := fun u ↦ phiDeriv s u - u / ((s : ℝ) * ((s : ℝ) - 1))
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      exact ((hasDerivAt_phiDeriv hs hx).fun_sub
        ((hasDerivAt_id' x).div_const ((s : ℝ) * ((s : ℝ) - 1)))).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      exact ((hasDerivAt_phiDeriv hs hx.le).fun_sub
        ((hasDerivAt_id' x).div_const
          ((s : ℝ) * ((s : ℝ) - 1)))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      have hd : HasDerivAt g (1 / (((s : ℝ) + x) * ((s : ℝ) - 1 + x)) -
          1 / ((s : ℝ) * ((s : ℝ) - 1))) x := by
        simpa using (hasDerivAt_phiDeriv hs hx.le).fun_sub
          ((hasDerivAt_id' x).div_const ((s : ℝ) * ((s : ℝ) - 1)))
      rw [hd.deriv, sub_nonpos]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (s : ℝ) ≤ (s : ℝ) + x := le_add_of_nonneg_right hx.le
      have h2 : (s : ℝ) - 1 ≤ (s : ℝ) - 1 + x := le_add_of_nonneg_right hx.le
      exact mul_le_mul h1 h2 hs1.le (by linarith)
  have h0 : g t ≤ g 0 := hanti le_rfl ht ht
  simp only [g, phiDeriv_zero s, zero_div, sub_zero] at h0
  linarith

theorem phiConv_le_sq_div {s : ℕ} (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    phiConv s t ≤ t ^ 2 / (2 * (s : ℝ) * ((s : ℝ) - 1)) := by
  let g : ℝ → ℝ := fun u ↦ phiConv s u - u ^ 2 / (2 * (s : ℝ) * ((s : ℝ) - 1))
  have hs0 : (0 : ℝ) < s := by positivity
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      exact ((hasDerivAt_phiConv hs hx).fun_sub
        (((hasDerivAt_pow 2 x).div_const
          (2 * (s : ℝ) * ((s : ℝ) - 1))))).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      exact ((hasDerivAt_phiConv hs hx.le).fun_sub
        (((hasDerivAt_pow 2 x).div_const
          (2 * (s : ℝ) * ((s : ℝ) - 1))))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * (s : ℝ) * ((s : ℝ) - 1)))
          (x / ((s : ℝ) * ((s : ℝ) - 1))) x := by
        refine ((hasDerivAt_pow 2 x).div_const (2 * (s : ℝ) * ((s : ℝ) - 1))).congr_deriv ?_
        have hden1 : 2 * (s : ℝ) * ((s : ℝ) - 1) ≠ 0 := by positivity
        have hden2 : (s : ℝ) * ((s : ℝ) - 1) ≠ 0 := by positivity
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hden1, hden2]
      have hd : HasDerivAt g (phiDeriv s x - x / ((s : ℝ) * ((s : ℝ) - 1))) x :=
        (hasDerivAt_phiConv hs hx.le).fun_sub hsq
      rw [hd.deriv, sub_nonpos]
      exact phiDeriv_le_div hs hx.le
  have h0 : g t ≤ g 0 := hanti le_rfl ht ht
  simp only [g, phiConv_zero hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h0
  linarith

theorem phiConv_ge_linear {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : 0 < θ) {t : ℝ} (ht : θ ≤ t) :
    (phiDeriv s (θ / 2) / 2) * t ≤ phiConv s t := by
  let c : ℝ := phiDeriv s (θ / 2)
  let g : ℝ → ℝ := fun u ↦ phiConv s u - c * (u - θ / 2)
  have hmono : MonotoneOn g (Set.Ici (θ / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (θ / 2)) ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) hx
      exact ((hasDerivAt_phiConv hs hx0).fun_sub
        (((hasDerivAt_id' x).sub_const _).const_mul c)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.le
      exact ((hasDerivAt_phiConv hs hx0).fun_sub
        (((hasDerivAt_id' x).sub_const _).const_mul c)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [Set.mem_Ioi] at hx
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.le
      have hc_der : HasDerivAt (fun u : ℝ ↦ c * (u - θ / 2)) c x := by
        simpa using ((hasDerivAt_id' x).sub_const (θ / 2)).const_mul c
      rw [((hasDerivAt_phiConv hs hx0).fun_sub hc_der).deriv, sub_nonneg]
      exact phiDeriv_mono hs (div_nonneg hθ.le zero_le_two) hx0 hx.le
  have hge : g (θ / 2) ≤ g t :=
    hmono (by simp) (show θ / 2 ≤ t by linarith) (by linarith)
  simp only [g, sub_self, mul_zero, sub_zero] at hge
  have hphi_half : 0 ≤ phiConv s (θ / 2) := phiConv_nonneg hs (by positivity)
  have hc_pos : 0 < c := phiDeriv_pos hs (by positivity)
  have ht_half : t / 2 ≤ t - θ / 2 := by linarith
  calc
    (c / 2) * t = c * (t / 2) := by ring
    _ ≤ c * (t - θ / 2) := mul_le_mul_of_nonneg_left ht_half hc_pos.le
    _ ≤ phiConv s (θ / 2) + c * (t - θ / 2) := le_add_of_nonneg_left hphi_half
    _ ≤ phiConv s t := by linarith

end AmplitudeAndPhi

/-! ### Exact Robbins–Stirling representation and uniform asymptotics -/

section RaneyStirling

private lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 : ℝ) / 2) = (x * Real.sqrt x)⁻¹ := by
  have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx.le, h32,
    Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Exact multiplicative identity for `raneyCoeff s p m` (`2 ≤ s`, `1 ≤ p`, `1 ≤ m`) from
Robbins's factorial identity. -/
theorem raneyCoeff_eq_raneyAmp_mul_exp {s p m : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (raneyCoeff s (p : ℤ) m : ℝ) =
      raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.sqrt (((s : ℝ) * ((s : ℝ) - 1)) /
          (((s : ℝ) + (p : ℝ) / m) * ((s : ℝ) - 1 + (p : ℝ) / m))) *
        Real.exp (-(m : ℝ) * phiConv s ((p : ℝ) / m) +
          (Real.robbinsRem (s * m + p) - Real.robbinsRem m -
            Real.robbinsRem ((s - 1) * m + p))) := by
  let N : ℕ := s * m + p
  let K : ℕ := (s - 1) * m + p
  let t : ℝ := (p : ℝ) / m
  have hNK : m + K = N := by
    dsimp only [N, K]
    calc
      m + ((s - 1) * m + p) = (1 + (s - 1)) * m + p := by ring
      _ = s * m + p := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ s)]
  have hmN : m ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by omega
  have hK1 : 1 ≤ K := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs1_pos : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hch_eq : (N.choose m : ℝ) =
      (N.factorial : ℝ) / ((m.factorial : ℝ) * (K.factorial : ℝ)) := by
    have hnat : N.choose m * m.factorial * K.factorial = N.factorial := by
      have hsub : N - m = K := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial hmN
    have hcast : (N.choose m : ℝ) * ((m.factorial : ℝ) * (K.factorial : ℝ)) =
        (N.factorial : ℝ) := by
      exact_mod_cast (by linarith : N.choose m * (m.factorial * K.factorial) = N.factorial)
    have hden : (m.factorial : ℝ) * (K.factorial : ℝ) ≠ 0 := by
      have hm_f : m.factorial ≠ 0 := Nat.factorial_ne_zero m
      have hK_f : K.factorial ≠ 0 := Nat.factorial_ne_zero K
      positivity
    exact eq_div_of_mul_eq hden hcast
  have hfacN := Real.factorial_eq_stirling_mul_exp_robbinsRem hN1
  have hfacm := Real.factorial_eq_stirling_mul_exp_robbinsRem hm
  have hfacK := Real.factorial_eq_stirling_mul_exp_robbinsRem hK1
  have hN_real : (N : ℝ) = m * (s + t) := by
    dsimp only [N, t]
    push_cast
    field_simp [hm_pos.ne']
  have hK_real : (K : ℝ) = m * (s - 1 + t) := by
    dsimp only [K, t]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    field_simp [hm_pos.ne']
  have he_cancel : ((N : ℝ) / Real.exp 1) ^ N /
      (((m : ℝ) / Real.exp 1) ^ m * ((K : ℝ) / Real.exp 1) ^ K) =
      (N : ℝ) ^ N / ((m : ℝ) ^ m * (K : ℝ) ^ K) := by
    have hexp_pos : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
    have hpow_e : (Real.exp 1 : ℝ) ^ N = (Real.exp 1 : ℝ) ^ m * (Real.exp 1 : ℝ) ^ K := by
      rw [← pow_add, hNK]
    rw [div_pow, div_pow, div_pow, hpow_e]
    have h1 : (Real.exp 1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ hexp_pos
    have h2 : (Real.exp 1 : ℝ) ^ K ≠ 0 := pow_ne_zero _ hexp_pos
    have h3 : (m : ℝ) ^ m ≠ 0 := pow_ne_zero _ hm_pos.ne'
    have h4 : (K : ℝ) ^ K ≠ 0 := pow_ne_zero _ hK_pos.ne'
    field_simp [h1, h2, h3, h4]
  have hpow_exp : (N : ℝ) ^ N / ((m : ℝ) ^ m * (K : ℝ) ^ K) =
      Real.exp ((m : ℝ) * (((s : ℝ) + t) * Real.log ((s : ℝ) + t) -
        ((s : ℝ) - 1 + t) * Real.log ((s : ℝ) - 1 + t))) := by
    have hlogN : Real.log (N : ℝ) = Real.log m + Real.log ((s : ℝ) + t) := by
      rw [hN_real, Real.log_mul hm_pos.ne' (by positivity)]
    have hlogK : Real.log (K : ℝ) = Real.log m + Real.log ((s : ℝ) - 1 + t) := by
      rw [hK_real, Real.log_mul hm_pos.ne' (by positivity)]
    have hsum_cast : (N : ℝ) - m - K = 0 := by
      have : (m : ℝ) + K = N := by exact_mod_cast hNK
      linarith
    have harg : (N : ℝ) * Real.log N - m * Real.log m - K * Real.log K =
        m * (((s : ℝ) + t) * Real.log ((s : ℝ) + t) -
          ((s : ℝ) - 1 + t) * Real.log ((s : ℝ) - 1 + t)) := by
      rw [hlogN, hlogK]
      calc
        (N : ℝ) * (Real.log m + Real.log (s + t)) - m * Real.log m -
            K * (Real.log m + Real.log (s - 1 + t))
          = ((N : ℝ) - m - K) * Real.log m + (N : ℝ) * Real.log (s + t) -
              K * Real.log (s - 1 + t) := by ring
        _ = (m * (s + t)) * Real.log (s + t) - (m * (s - 1 + t)) * Real.log (s - 1 + t) := by
              rw [hsum_cast, zero_mul, zero_add, hN_real, hK_real]
        _ = m * ((s + t) * Real.log (s + t) - (s - 1 + t) * Real.log (s - 1 + t)) := by ring
    rw [← harg, Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hN_pos, Real.exp_log hm_pos, Real.exp_log hK_pos, div_div]
  have hpre_exp : (zetaC s)⁻¹ ^ m * MVal s ^ p =
      Real.exp (m * (Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s))) := by
    have hz_pos : 0 < (zetaC s)⁻¹ := inv_pos.mpr (zetaC_pos hs)
    have hM_pos : 0 < MVal s := MVal_pos hs
    have hp_eq : (p : ℝ) = m * t := by dsimp only [t]; field_simp [hm_pos.ne']
    rw [show m * (Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s)) =
        (m : ℕ) * Real.log ((zetaC s)⁻¹) + (p : ℕ) * Real.log (MVal s) by rw [hp_eq]; ring]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hz_pos, Real.exp_log hM_pos]
  have hsqrt_part : (p : ℝ) / N * (Real.sqrt (2 * Real.pi * N) /
      (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * K))) =
      (p : ℝ) / Real.sqrt (2 * Real.pi * s * (s - 1)) * (m : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.sqrt ((s * (s - 1)) / ((s + t) * (s - 1 + t))) := by
    rw [rpow_neg_three_halves hm_pos]
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_mul hpi.le (N : ℝ), Real.sqrt_mul hpi.le (m : ℝ), Real.sqrt_mul hpi.le (K : ℝ),
      mul_assoc (2 * Real.pi) (s : ℝ) (s - 1 : ℝ), Real.sqrt_mul hpi.le,
      Real.sqrt_div (by positivity),
      Real.sqrt_mul hs_pos.le ((s : ℝ) - 1), Real.sqrt_mul (by positivity : 0 ≤ (s : ℝ) + t),
      hN_real, hK_real, Real.sqrt_mul hm_pos.le (s + t), Real.sqrt_mul hm_pos.le (s - 1 + t)]
    have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hsqm : Real.sqrt m ≠ 0 := by positivity
    have hsqs : Real.sqrt s ≠ 0 := by positivity
    have hsqs1 : Real.sqrt (s - 1) ≠ 0 := by positivity
    have hsqst : Real.sqrt (s + t) ≠ 0 := by positivity
    have hsqs1t : Real.sqrt (s - 1 + t) ≠ 0 := by positivity
    have hst_sq : Real.sqrt (s + t) * Real.sqrt (s + t) = s + t :=
      Real.mul_self_sqrt (by positivity)
    have hst_pos : s + t ≠ 0 := by positivity
    { calc
        (p : ℝ) / (m * (s + t)) * (Real.sqrt (2 * Real.pi) * (Real.sqrt m * Real.sqrt (s + t)) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt m *
              (Real.sqrt (2 * Real.pi) * (Real.sqrt m * Real.sqrt (s - 1 + t)))))
          = (p : ℝ) / (Real.sqrt (2 * Real.pi) * (Real.sqrt s * Real.sqrt (s - 1))) *
              (m * Real.sqrt m)⁻¹ *
              (Real.sqrt s * Real.sqrt (s - 1) / (Real.sqrt (s + t) * Real.sqrt (s - 1 + t))) := by
            field_simp [hm_pos.ne', hst_pos, hsq2pi, hsqm, hsqs, hsqs1, hsqst, hsqs1t]
            exact Real.sq_sqrt (by positivity) }
  rw [raneyCoeff_eq_choose s hp m]
  change (p : ℝ) / N * (N.choose m : ℝ) = _
  rw [hch_eq, hfacN, hfacm, hfacK]
  have h1 : Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N *
      Real.exp (Real.robbinsRem N) /
      (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m * Real.exp (Real.robbinsRem m) *
        (Real.sqrt (2 * Real.pi * K) * ((K : ℝ) / Real.exp 1) ^ K *
          Real.exp (Real.robbinsRem K))) =
      (Real.sqrt (2 * Real.pi * N) /
        (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * K))) *
        (((N : ℝ) / Real.exp 1) ^ N /
          (((m : ℝ) / Real.exp 1) ^ m * ((K : ℝ) / Real.exp 1) ^ K)) *
        Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K) := by
    rw [Real.exp_sub, Real.exp_sub]
    ring
  rw [h1, he_cancel, hpow_exp]
  rw [← mul_assoc ((p : ℝ) / N), ← mul_assoc ((p : ℝ) / N), hsqrt_part, raneyAmp_def]
  have hphi_eq : -(m : ℝ) * phiConv s t +
      (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K) =
      -(m * (Real.log ((zetaC s)⁻¹) + t * Real.log (MVal s))) +
        m * ((s + t) * Real.log (s + t) - (s - 1 + t) * Real.log (s - 1 + t)) +
        (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K) := by
    rw [phiConv]; ring
  rw [hphi_eq, Real.exp_add, Real.exp_add, Real.exp_neg, ← hpre_exp]
  have hzM : (zetaC s)⁻¹ ^ m * MVal s ^ p ≠ 0 := by
    have := (inv_pos.mpr (zetaC_pos hs)).ne'
    have := (MVal_pos hs).ne'
    positivity
  have hprod_eq : (p : ℝ) * MVal s ^ p / Real.sqrt (2 * Real.pi * s * (s - 1)) *
      (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.sqrt ((s * (s - 1)) / ((s + t) * (s - 1 + t))) *
      (((zetaC s)⁻¹ ^ m * MVal s ^ p)⁻¹ *
        Real.exp (m * ((s + t) * Real.log (s + t) - (s - 1 + t) * Real.log (s - 1 + t))) *
        Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K)) =
      (p : ℝ) / Real.sqrt (2 * Real.pi * s * (s - 1)) * (m : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.sqrt ((s * (s - 1)) / ((s + t) * (s - 1 + t))) *
        Real.exp (m * ((s + t) * Real.log (s + t) - (s - 1 + t) * Real.log (s - 1 + t))) *
        Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K) := by
    calc
      _ = ((zetaC s)⁻¹ ^ m * MVal s ^ p) * ((zetaC s)⁻¹ ^ m * MVal s ^ p)⁻¹ *
          ((p : ℝ) / Real.sqrt (2 * Real.pi * s * (s - 1)) * (m : ℝ) ^ (-(3 : ℝ) / 2) *
            Real.sqrt ((s * (s - 1)) / ((s + t) * (s - 1 + t))) *
            Real.exp (m * ((s + t) * Real.log (s + t) - (s - 1 + t) * Real.log (s - 1 + t))) *
            Real.exp (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem K)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hzM, one_mul]
  rw [hprod_eq]

private lemma robbinsRem_diff_bounds {s p m : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    -(1 : ℝ) / (6 * m) <
        Real.robbinsRem (s * m + p) - Real.robbinsRem m - Real.robbinsRem ((s - 1) * m + p) ∧
      Real.robbinsRem (s * m + p) - Real.robbinsRem m - Real.robbinsRem ((s - 1) * m + p) <
        1 / (12 * m) := by
  have hN1 : 1 ≤ s * m + p := by omega
  have hK1 : 1 ≤ (s - 1) * m + p := by omega
  have hN_ge : m ≤ s * m + p := by nlinarith
  have hK_ge : m ≤ (s - 1) * m + p := by
    have : 1 ≤ s - 1 := by omega
    nlinarith
  have hN_lo := Real.one_div_twelve_mul_add_one_lt_robbinsRem hN1
  have hN_hi := Real.robbinsRem_lt_one_div_twelve_mul hN1
  have hm_lo := Real.one_div_twelve_mul_add_one_lt_robbinsRem hm
  have hm_hi := Real.robbinsRem_lt_one_div_twelve_mul hm
  have hK_lo := Real.one_div_twelve_mul_add_one_lt_robbinsRem hK1
  have hK_hi := Real.robbinsRem_lt_one_div_twelve_mul hK1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_hi' : 1 / (12 * ((s * m + p : ℕ) : ℝ)) ≤ 1 / (12 * m) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hK_hi' : 1 / (12 * (((s - 1) * m + p : ℕ) : ℝ)) ≤ 1 / (12 * m) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hN_lo' : 0 < Real.robbinsRem (s * m + p) := lt_trans (by positivity) hN_lo
  have hm_lo' : 0 < Real.robbinsRem m := lt_trans (by positivity) hm_lo
  have hK_lo' : 0 < Real.robbinsRem ((s - 1) * m + p) := lt_trans (by positivity) hK_lo
  have h6 : -(1 : ℝ) / (6 * m) = -(1 / (12 * m)) - 1 / (12 * m) := by ring
  constructor
  · rw [h6]
    linarith
  · linarith

/-- **Uniform upper bound for Raney numbers (`\label{prop:raney-uniform}`):**
there exists `C > 0` depending only on `s` such that for all `p ≥ 1` and `m ≥ 1`,
$R_{s,p}(m) \le C p M^p \zeta_c^{-m} m^{-3/2}$, and for all `p ≥ 1` and `m ≥ 0`,
$R_{s,p}(m) \le C' p M^p \zeta_c^{-m} (1 + m)^{-3/2}$. -/
theorem raneyCoeff_uniform_bound {s : ℕ} (hs : 2 ≤ s) :
    ∃ C > 0,
      (∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
        (raneyCoeff s (p : ℤ) m : ℝ) ≤
          C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) ∧
      (∀ p m : ℕ, 1 ≤ p →
        (raneyCoeff s (p : ℤ) m : ℝ) ≤
          C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m * ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  let C₀ : ℝ := Real.exp (1 / 12) / Real.sqrt (2 * Real.pi * s * (s - 1))
  let C : ℝ := max (2 ^ (3 / 2 : ℝ) * C₀) 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hC_pos : 0 < C := lt_max_of_lt_right zero_lt_one
  refine ⟨C, hC_pos, fun p m hp hm ↦ ?_, fun p m hp ↦ ?_⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hid := raneyCoeff_eq_raneyAmp_mul_exp hs hp hm
    have hsqrt_le : Real.sqrt (((s : ℝ) * (s - 1)) /
        (((s : ℝ) + (p : ℝ) / m) * ((s : ℝ) - 1 + (p : ℝ) / m))) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      exact mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity)) hs1.le (by positivity)
    have hphi_nn : 0 ≤ phiConv s ((p : ℝ) / m) := phiConv_nonneg hs (by positivity)
    have hrob := (robbinsRem_diff_bounds hs hp hm).2
    have hrob_le : Real.robbinsRem (s * m + p) - Real.robbinsRem m -
        Real.robbinsRem ((s - 1) * m + p) ≤ 1 / 12 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h12 : (1 : ℝ) / (12 * m) ≤ 1 / 12 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hexp_le : Real.exp (-(m : ℝ) * phiConv s ((p : ℝ) / m) +
        (Real.robbinsRem (s * m + p) - Real.robbinsRem m -
          Real.robbinsRem ((s - 1) * m + p))) ≤ Real.exp (1 / 12) := by
      refine Real.exp_le_exp.mpr ?_
      have hneg : -(m : ℝ) * phiConv s ((p : ℝ) / m) ≤ 0 := by nlinarith
      linarith
    have hC₀_le_C : C₀ ≤ C := by
      have h2_ge : (1 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by
        simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      calc
        C₀ = 1 * C₀ := (one_mul _).symm
        _ ≤ 2 ^ (3 / 2 : ℝ) * C₀ := mul_le_mul_of_nonneg_right h2_ge hC₀_pos.le
        _ ≤ C := le_max_left _ _
    rw [hid]
    calc
      raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) *
          Real.sqrt (((s : ℝ) * (s - 1)) / (((s : ℝ) + (p : ℝ) / m) *
            ((s : ℝ) - 1 + (p : ℝ) / m))) *
          Real.exp (-(m : ℝ) * phiConv s ((p : ℝ) / m) +
            (Real.robbinsRem (s * m + p) - Real.robbinsRem m -
              Real.robbinsRem ((s - 1) * m + p)))
        ≤ raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) * 1 * Real.exp (1 / 12) := by
            have hA : 0 ≤ raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) := by
              have := (raneyAmp_pos hs hp).le
              have := (inv_pos.mpr (zetaC_pos hs)).le
              positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hA) hexp_le
              (Real.exp_pos _).le (by positivity)
      _ = C₀ * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) := by
            rw [raneyAmp_def]; dsimp only [C₀]; ring
      _ ≤ C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) := by
            have := (inv_pos.mpr (zetaC_pos hs)).le
            have := (MVal_pos hs).le
            gcongr
  · cases m with
    | zero =>
      simp only [raneyCoeff_zero_right, Int.cast_one, pow_zero, mul_one, add_zero, Nat.cast_one,
        Real.one_rpow]
      have h1C : (1 : ℝ) ≤ C := le_max_right _ _
      have h1p : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have h1M : (1 : ℝ) ≤ MVal s ^ p := one_le_pow₀ (one_lt_MVal hs).le
      calc
        (1 : ℝ) ≤ C * 1 * 1 := by linarith
        _ ≤ C * (p : ℝ) * MVal s ^ p := by gcongr
    | succ k =>
      let m' : ℕ := k + 1
      have hm' : 1 ≤ m' := Nat.succ_pos k
      have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
      have hstep : (raneyCoeff s (p : ℤ) m' : ℝ) ≤
          C₀ * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(3 : ℝ) / 2) := by
        have hid := raneyCoeff_eq_raneyAmp_mul_exp hs hp hm'
        have hsqrt_le : Real.sqrt (((s : ℝ) * (s - 1)) /
            (((s : ℝ) + (p : ℝ) / m') * ((s : ℝ) - 1 + (p : ℝ) / m'))) ≤ 1 := by
          rw [Real.sqrt_le_one, div_le_one (by positivity)]
          exact mul_le_mul (le_add_of_nonneg_right (by positivity))
            (le_add_of_nonneg_right (by positivity)) hs1.le (by positivity)
        have hrob := (robbinsRem_diff_bounds hs hp hm').2
        have hm1 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
        have h12 : (1 : ℝ) / (12 * m') ≤ 1 / 12 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hexp_le : Real.exp (-(m' : ℝ) * phiConv s ((p : ℝ) / m') +
            (Real.robbinsRem (s * m' + p) - Real.robbinsRem m' -
              Real.robbinsRem ((s - 1) * m' + p))) ≤ Real.exp (1 / 12) := by
          refine Real.exp_le_exp.mpr ?_
          have hneg : -(m' : ℝ) * phiConv s ((p : ℝ) / m') ≤ 0 := by
            have := phiConv_nonneg hs (show (0 : ℝ) ≤ (p : ℝ) / m' by positivity)
            nlinarith
          linarith
        rw [hid]
        calc
          raneyAmp s p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(3 : ℝ) / 2) *
              Real.sqrt (((s : ℝ) * (s - 1)) / (((s : ℝ) + (p : ℝ) / m') *
                ((s : ℝ) - 1 + (p : ℝ) / m'))) *
              Real.exp (-(m' : ℝ) * phiConv s ((p : ℝ) / m') +
                (Real.robbinsRem (s * m' + p) - Real.robbinsRem m' -
                  Real.robbinsRem ((s - 1) * m' + p)))
            ≤ raneyAmp s p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(3 : ℝ) / 2) *
                1 * Real.exp (1 / 12) := by
                have hA : 0 ≤ raneyAmp s p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(3 : ℝ) / 2) := by
                  have := (raneyAmp_pos hs hp).le
                  have := (inv_pos.mpr (zetaC_pos hs)).le
                  positivity
                exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hA) hexp_le
                  (Real.exp_pos _).le (by positivity)
          _ = C₀ * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(3 : ℝ) / 2) := by
                rw [raneyAmp_def]; dsimp only [C₀]; ring
      have hpow_cmp : (m' : ℝ) ^ (-(3 : ℝ) / 2) ≤
          2 ^ (3 / 2 : ℝ) * ((1 + m' : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
        have h1m : ((1 + m' : ℕ) : ℝ) ≤ 2 * m' := by
          push_cast; linarith [show (1 : ℝ) ≤ m' by exact_mod_cast hm']
        have hpos1 : (0 : ℝ) < (1 + m' : ℕ) := by positivity
        have h2m_rpow : (2 : ℝ) ^ (3 / 2 : ℝ) * (m' : ℝ) ^ (3 / 2 : ℝ) =
            (2 * (m' : ℝ)) ^ (3 / 2 : ℝ) :=
          (Real.mul_rpow (by norm_num) hm'_pos.le).symm
        have hrpow_le : ((1 + m' : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
            (2 : ℝ) ^ (3 / 2 : ℝ) * (m' : ℝ) ^ (3 / 2 : ℝ) := by
          rw [h2m_rpow]
          exact Real.rpow_le_rpow hpos1.le h1m (by norm_num)
        rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hm'_pos.le,
          Real.rpow_neg hpos1.le, ← div_eq_mul_inv, ← one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hrpow_le
      calc
        (raneyCoeff s (p : ℤ) m' : ℝ)
          ≤ C₀ * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m' * (m' : ℝ) ^ (-(3 : ℝ) / 2) := hstep
        _ ≤ C₀ * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m' *
              (2 ^ (3 / 2 : ℝ) * ((1 + m' : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) := by
            have := (inv_pos.mpr (zetaC_pos hs)).le
            have := (MVal_pos hs).le
            gcongr
        _ = (2 ^ (3 / 2 : ℝ) * C₀) * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m' *
              ((1 + m' : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by ring
        _ ≤ C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m' *
              ((1 + m' : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
            have := (inv_pos.mpr (zetaC_pos hs)).le
            have := (MVal_pos hs).le
            gcongr
            exact le_max_left _ _

/-- **Uniform exponential gap away from the critical slope (`\label{lem:raney-gap}`):**
for fixed `s ≥ 2` and `θ > 0`, there exist `C > 0` and `c > 0` such that for all `p ≥ 1`, `m ≥ 1`
with `(p : ℝ) ≥ θ * m`,
$R_{s,p}(m) \le C p M^p \zeta_c^{-m} m^{-3/2} e^{-c p}$. -/
theorem raneyCoeff_uniform_gap {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C > 0, ∃ c > 0, ∀ p m : ℕ, 1 ≤ p → 1 ≤ m → θ * m ≤ p →
      (raneyCoeff s (p : ℤ) m : ℝ) ≤
        C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) *
          Real.exp (-c * p) := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  let C : ℝ := Real.exp (1 / 12) / Real.sqrt (2 * Real.pi * s * (s - 1))
  let c : ℝ := phiDeriv s (θ / 2) / 2
  have hC : 0 < C := by positivity
  have hc : 0 < c := div_pos (phiDeriv_pos hs (by positivity)) zero_lt_two
  refine ⟨C, hC, c, hc, fun p m hp hm hpm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht_ge : θ ≤ (p : ℝ) / m := (le_div_iff₀ hm_pos).mpr hpm
  have hphi_ge := phiConv_ge_linear hs hθ ht_ge
  have hm_phi : c * p ≤ m * phiConv s ((p : ℝ) / m) := by
    have hp_eq : (p : ℝ) = m * ((p : ℝ) / m) := by field_simp [hm_pos.ne']
    calc
      c * p = c * (m * ((p : ℝ) / m)) := by congr 1
      _ = m * (c * ((p : ℝ) / m)) := by ring
      _ ≤ m * phiConv s ((p : ℝ) / m) := mul_le_mul_of_nonneg_left hphi_ge hm_pos.le
  have hrob := (robbinsRem_diff_bounds hs hp hm).2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h12 : (1 : ℝ) / (12 * m) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp_le : Real.exp (-(m : ℝ) * phiConv s ((p : ℝ) / m) +
      (Real.robbinsRem (s * m + p) - Real.robbinsRem m -
        Real.robbinsRem ((s - 1) * m + p))) ≤ Real.exp (1 / 12) * Real.exp (-c * p) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hsqrt_le : Real.sqrt (((s : ℝ) * (s - 1)) /
      (((s : ℝ) + (p : ℝ) / m) * ((s : ℝ) - 1 + (p : ℝ) / m))) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by positivity)]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) hs1.le (by positivity)
  rw [raneyCoeff_eq_raneyAmp_mul_exp hs hp hm]
  calc
    raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.sqrt (((s : ℝ) * (s - 1)) / (((s : ℝ) + (p : ℝ) / m) *
          ((s : ℝ) - 1 + (p : ℝ) / m))) *
        Real.exp (-(m : ℝ) * phiConv s ((p : ℝ) / m) +
          (Real.robbinsRem (s * m + p) - Real.robbinsRem m -
            Real.robbinsRem ((s - 1) * m + p)))
      ≤ raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) * 1 *
          (Real.exp (1 / 12) * Real.exp (-c * p)) := by
          have hA : 0 ≤ raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) := by
            have := (raneyAmp_pos hs hp).le
            have := (inv_pos.mpr (zetaC_pos hs)).le
            positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hA) hexp_le
            (Real.exp_pos _).le (by positivity)
    _ = C * (p : ℝ) * MVal s ^ p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) *
          Real.exp (-c * p) := by
          rw [raneyAmp_def]; dsimp only [C]; ring

/-- **Repaired uniform one-term Raney expansion (`\label{lem:raney-uniform-expansion}`):**
for `s ≥ 2`, there exists `C > 0` depending only on `s` such that for *all* integers `p ≥ 1` and
`m ≥ 1`, writing
$R_{s,p}(m) = A_{s,p} \zeta_c^{-m} m^{-3/2} (1 + \varepsilon_{s,p}(m))$, one has
$|\varepsilon_{s,p}(m)| \le C p^2 / m$. -/
theorem raneyCoeff_uniform_expansion_repaired {s : ℕ} (hs : 2 ≤ s) :
    ∃ C > 0, ∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
      |(raneyCoeff s (p : ℤ) m : ℝ) /
          (raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) - 1| ≤
        C * (p : ℝ) ^ 2 / m := by
  have hs1 : (0 : ℝ) < s - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hs_pos : (0 : ℝ) < s := by positivity
  let C : ℝ := 4 + 2 / ((s : ℝ) - 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun p m hp hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hden_ne : raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) ≠ 0 := by
    have := raneyAmp_pos hs hp
    have := inv_pos.mpr (zetaC_pos hs)
    positivity
  rw [raneyCoeff_eq_raneyAmp_mul_exp hs hp hm, mul_assoc,
    mul_div_cancel_left₀ _ hden_ne]
  set t : ℝ := (p : ℝ) / m
  set A : ℝ := Real.sqrt (((s : ℝ) * (s - 1)) / (((s : ℝ) + t) * ((s : ℝ) - 1 + t)))
  set B : ℝ := Real.exp (-(m : ℝ) * phiConv s t)
  set Δ : ℝ := Real.robbinsRem (s * m + p) - Real.robbinsRem m -
    Real.robbinsRem ((s - 1) * m + p)
  have hAB_eq : A * Real.exp (-(m : ℝ) * phiConv s t + Δ) = A * B * Real.exp Δ := by
    rw [Real.exp_add]; ring
  rw [hAB_eq]
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_le : A ≤ 1 := by
    dsimp only [A]
    rw [Real.sqrt_le_one, div_le_one (by positivity)]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) hs1.le (by positivity)
  have hB_pos : 0 < B := Real.exp_pos _
  have hB_le : B ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := phiConv_nonneg hs (show 0 ≤ t by positivity)
    nlinarith)
  have hrob := robbinsRem_diff_bounds hs hp hm
  have hΔ_abs : |Δ| ≤ 1 / (6 * m) := by
    have hneg : -(1 / (6 * (m : ℝ))) = -(1 : ℝ) / (6 * m) := by ring
    have h6pos : (1 : ℝ) / (12 * m) ≤ 1 / (6 * m) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_le, hneg]
    constructor <;> linarith [hrob.1, hrob.2]
  have hΔ_le1 : |Δ| ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h16 : (1 : ℝ) / (6 * m) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hExp_le : Real.exp Δ ≤ Real.exp (1 / 12) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h12 : (1 : ℝ) / (12 * m) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact Real.exp_le_exp.mpr (by linarith [hrob.2])
  rcases le_or_gt m p with hmp | hpm
  · have h1_le_pq : 1 ≤ (p : ℝ) ^ 2 / m := by
      have hm_le_p : (m : ℝ) ≤ p := by exact_mod_cast hmp
      rw [one_le_div hm_pos]
      nlinarith
    have hprod_pos : 0 < A * B * Real.exp Δ := by positivity
    have hprod_le2 : A * B * Real.exp Δ ≤ 2 := by
      have hexp1 : Real.exp (1 / 12 : ℝ) ≤ 2 := by
        have h12 : Real.exp (1 / 12 : ℝ) ^ 12 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have hlt2 : Real.exp (1 / 12 : ℝ) ^ 12 < (2 : ℝ) ^ 12 := by
          rw [h12]
          linarith [Real.exp_one_lt_d9]
        exact (lt_of_pow_lt_pow_left₀ 12 (by norm_num) hlt2).le
      calc
        A * B * Real.exp Δ ≤ 1 * 1 * Real.exp (1 / 12) := by
          exact mul_le_mul (mul_le_mul hA_le hB_le hB_pos.le zero_le_one) hExp_le
            (Real.exp_pos _).le (by norm_num)
        _ ≤ 2 := by linarith
    have habs_le1 : |A * B * Real.exp Δ - 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      |A * B * Real.exp Δ - 1| ≤ 1 := habs_le1
      _ ≤ 1 * ((p : ℝ) ^ 2 / m) := by linarith
      _ ≤ C * (p : ℝ) ^ 2 / m := by
        have : 1 ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ 2 / ((s : ℝ) - 1) by positivity]
        rw [mul_div_assoc']
        gcongr
  · have ht_lt1 : t < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hpm)
    have ht_nn : 0 ≤ t := by positivity
    have hE_diff : |Real.exp Δ - 1| ≤ 2 * |Δ| := by
      have hsub := Real.abs_exp_sub_one_sub_id_le hΔ_le1
      have hsq : Δ ^ 2 ≤ |Δ| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg Δ]
      have htri : |Real.exp Δ - 1| ≤ |Real.exp Δ - 1 - Δ| + |Δ| := by
        calc
          |Real.exp Δ - 1| = |(Real.exp Δ - 1 - Δ) + Δ| := by ring_nf
          _ ≤ |Real.exp Δ - 1 - Δ| + |Δ| := abs_add_le _ _
      linarith
    have hE_bound : |Real.exp Δ - 1| ≤ 1 / (3 * m) := by
      have h23 : 2 * (1 / (6 * (m : ℝ))) = 1 / (3 * m) := by ring
      linarith [hΔ_abs]
    have hA_diff : 1 - A ≤ (2 / ((s : ℝ) - 1)) * t := by
      let r : ℝ := ((s : ℝ) * (s - 1)) / (((s : ℝ) + t) * ((s : ℝ) - 1 + t))
      have hr_nn : 0 ≤ r := by positivity
      have hr_le : r ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact mul_le_mul (le_add_of_nonneg_right ht_nn) (le_add_of_nonneg_right ht_nn) hs1.le
          (by positivity)
      have h1_r : 1 - Real.sqrt r ≤ 1 - r := by
        nlinarith [Real.sq_sqrt hr_nn, Real.sqrt_nonneg r]
      have hr_eq : 1 - r = ((2 * (s : ℝ) - 1) * t + t ^ 2) /
          (((s : ℝ) + t) * ((s : ℝ) - 1 + t)) := by
        dsimp only [r]
        have hden : ((s : ℝ) + t) * ((s : ℝ) - 1 + t) ≠ 0 := by positivity
        field_simp [hden]
        ring
      have hnum_le : (2 * (s : ℝ) - 1) * t + t ^ 2 ≤ 2 * (s : ℝ) * t := by nlinarith
      have hden_ge : (s : ℝ) * (s - 1) ≤ ((s : ℝ) + t) * ((s : ℝ) - 1 + t) :=
        mul_le_mul (le_add_of_nonneg_right ht_nn) (le_add_of_nonneg_right ht_nn) hs1.le
          (by positivity)
      have hdiv_le : ((2 * (s : ℝ) - 1) * t + t ^ 2) / (((s : ℝ) + t) * ((s : ℝ) - 1 + t)) ≤
          2 * (s : ℝ) * t / ((s : ℝ) * (s - 1)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      have hsimp : 2 * (s : ℝ) * t / ((s : ℝ) * (s - 1)) = (2 / ((s : ℝ) - 1)) * t := by
        field_simp [hs_pos.ne', hs1.ne']
      exact h1_r.trans (hr_eq ▸ (hdiv_le.trans_eq hsimp))
    have hB_diff : 1 - B ≤ (p : ℝ) ^ 2 / (2 * (s : ℝ) * (s - 1) * m) := by
      have hphi_le := phiConv_le_sq_div hs ht_nn
      have h1e : 1 - Real.exp (-(m : ℝ) * phiConv s t) ≤ (m : ℝ) * phiConv s t := by
        have := Real.add_one_le_exp (-(m : ℝ) * phiConv s t)
        linarith
      have hmphi : (m : ℝ) * phiConv s t ≤ (p : ℝ) ^ 2 / (2 * (s : ℝ) * (s - 1) * m) := by
        calc
          (m : ℝ) * phiConv s t ≤ m * (t ^ 2 / (2 * s * (s - 1))) :=
            mul_le_mul_of_nonneg_left hphi_le hm_pos.le
          _ = (p : ℝ) ^ 2 / (2 * s * (s - 1) * m) := by
            dsimp only [t]; field_simp [hm_pos.ne']
      exact h1e.trans hmphi
    have hAB_le1 : A * B ≤ 1 := by
      calc
        A * B ≤ 1 * 1 := mul_le_mul hA_le hB_le hB_pos.le zero_le_one
        _ = 1 := one_mul 1
    have h1AB_nn : 0 ≤ 1 - A * B := sub_nonneg.mpr hAB_le1
    have hAB_diff : 1 - A * B ≤ (1 - A) + (1 - B) := by nlinarith
    have htri : |A * B * Real.exp Δ - 1| ≤
        A * B * |Real.exp Δ - 1| + (1 - A * B) := by
      have h1 : A * B * Real.exp Δ - 1 = A * B * (Real.exp Δ - 1) - (1 - A * B) := by ring
      have h2 := abs_sub (A * B * (Real.exp Δ - 1)) (1 - A * B)
      rw [abs_mul, abs_of_pos (mul_pos hA_pos hB_pos), abs_of_nonneg h1AB_nn] at h2
      rwa [h1]
    have hp_sq_ge : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have h2s_le : 1 / (2 * (s : ℝ) * (s - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
      nlinarith
    have hmul_ab : A * B * |Real.exp Δ - 1| ≤ 1 * (1 / (3 * m)) :=
      mul_le_mul hAB_le1 hE_bound (abs_nonneg _) zero_le_one
    calc
      |A * B * Real.exp Δ - 1|
        ≤ A * B * |Real.exp Δ - 1| + (1 - A * B) := htri
      _ ≤ 1 * (1 / (3 * m)) + (2 / ((s : ℝ) - 1)) * t +
            (p : ℝ) ^ 2 / (2 * (s : ℝ) * (s - 1) * m) := by linarith
      _ ≤ (p : ℝ) ^ 2 / m + (2 / ((s : ℝ) - 1)) * ((p : ℝ) ^ 2 / m) + (p : ℝ) ^ 2 / m := by
          have hterm1 : 1 * (1 / (3 * (m : ℝ))) ≤ (p : ℝ) ^ 2 / m := by
            rw [one_mul, div_le_div_iff₀ (by positivity) hm_pos]
            nlinarith
          have hterm2 : (2 / ((s : ℝ) - 1)) * t ≤ (2 / ((s : ℝ) - 1)) * ((p : ℝ) ^ 2 / m) := by
            gcongr; dsimp only [t]; exact div_le_div_of_nonneg_right hp_sq_ge hm_pos.le
          have hterm3 : (p : ℝ) ^ 2 / (2 * (s : ℝ) * (s - 1) * m) ≤ (p : ℝ) ^ 2 / m := by
            rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm ((p : ℝ) ^ 2)]
            calc
              (2 * (s : ℝ) * (s - 1))⁻¹ * (p : ℝ) ^ 2 * (m : ℝ)⁻¹
                ≤ 1 * (p : ℝ) ^ 2 * (m : ℝ)⁻¹ := by
                  have h2s' : (2 * (s : ℝ) * (s - 1))⁻¹ ≤ 1 := by rwa [← one_div]
                  gcongr
              _ = (p : ℝ) ^ 2 / m := by rw [one_mul, div_eq_mul_inv]
          linarith
      _ ≤ C * (p : ℝ) ^ 2 / m := by
          dsimp only [C]
          have hpos_pm : 0 ≤ (p : ℝ) ^ 2 / m := by positivity
          have : (p : ℝ) ^ 2 / m + (2 / ((s : ℝ) - 1)) * ((p : ℝ) ^ 2 / m) + (p : ℝ) ^ 2 / m =
              (2 + 2 / ((s : ℝ) - 1)) * ((p : ℝ) ^ 2 / m) := by ring
          rw [this, mul_div_assoc']
          gcongr
          linarith

/-- **Erratum counterexample for `\label{lem:raney-uniform-expansion}`:**
at `s = 2`, `θ = 1 / 2`, the claimed uniform bound `|\varepsilon_{2,p}(m)| \le C / m` for all
`p ≤ m / 2` fails along the diagonal `p = k`, `m = 2 * k`, where the ratio decays exponentially as
`(3125 / 3456) ^ k` so `\varepsilon_{2,k}(2k) \to -1`. -/
theorem raneyCoeff_uniform_expansion_erratum_counterexample :
    ¬∃ C > 0, ∀ p m : ℕ, 1 ≤ p → 1 ≤ m → (p : ℝ) ≤ (1 / 2 : ℝ) * m →
      |(raneyCoeff 2 (p : ℤ) m : ℝ) /
          (raneyAmp 2 p * (zetaC 2)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) - 1| ≤
        C / m := by
  rintro ⟨C, hC, hbd⟩
  have hphi : phiConv 2 (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log (3456 / 3125) := by
    rw [phiConv, inv_zetaC_eq 2, MVal_def]
    norm_num
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog3456 :
        Real.log (3456 / 3125 : ℝ) = 7 * Real.log 2 + 3 * Real.log 3 - 5 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (3456 : ℝ) = 2 ^ 7 * 3 ^ 3 by norm_num,
        show (3125 : ℝ) = 5 ^ 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog4, hlog52, hlog32, hlog3456]
    ring
  have hc_pos : 0 < (1 / 2 : ℝ) * Real.log (3456 / 3125) := by
    have : 1 < (3456 / 3125 : ℝ) := by norm_num
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hlim : Tendsto (fun k : ℕ ↦
      Real.exp (-((2 * k : ℕ) : ℝ) * phiConv 2 (1 / 2 : ℝ)) * Real.exp (1 / 12) + C / (2 * k))
      atTop (𝓝 0) := by
    have hbase : Real.exp (-(2 * ((1 / 2 : ℝ) * Real.log (3456 / 3125)))) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-((2 * k : ℕ) : ℝ) * phiConv 2 (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have hpow : (fun k : ℕ ↦ Real.exp (-((2 * k : ℕ) : ℝ) * phiConv 2 (1 / 2 : ℝ))) =
          fun k : ℕ ↦ (Real.exp (-(2 * phiConv 2 (1 / 2 : ℝ)))) ^ k := by
        ext k
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast; ring
      rw [hpow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (by rwa [hphi])
    have h2 : Tendsto (fun k : ℕ ↦ C / ((2 * k : ℕ) : ℝ)) atTop (𝓝 0) := by
      simp_rw [Nat.cast_mul, Nat.cast_ofNat]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [Nat.cast_mul, Nat.cast_ofNat, zero_mul, zero_add] using
      (h1.mul_const (Real.exp (1 / 12))).add h2
  obtain ⟨k, hk1, hlt⟩ :=
    ((eventually_ge_atTop 1).and
      (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hk_pos : 1 ≤ k := hk1
  have hm_pos : 1 ≤ 2 * k := by omega
  have hslope : (k : ℝ) ≤ (1 / 2 : ℝ) * (2 * k : ℕ) := by push_cast; linarith
  have hbound := hbd k (2 * k) hk_pos hm_pos hslope
  have hid := raneyCoeff_eq_raneyAmp_mul_exp (s := 2) (p := k) (m := 2 * k) le_rfl hk_pos hm_pos
  have hden_ne : raneyAmp 2 k * (zetaC 2)⁻¹ ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≠ 0 := by
    have := raneyAmp_pos le_rfl hk_pos
    have := inv_pos.mpr (zetaC_pos le_rfl)
    positivity
  have hratio : (raneyCoeff 2 (k : ℤ) (2 * k) : ℝ) /
      (raneyAmp 2 k * (zetaC 2)⁻¹ ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) =
      Real.sqrt (((2 : ℝ) * (2 - 1)) /
        (((2 : ℝ) + (k : ℝ) / (2 * k : ℕ)) * ((2 : ℝ) - 1 + (k : ℝ) / (2 * k : ℕ)))) *
      Real.exp (-((2 * k : ℕ) : ℝ) * phiConv 2 ((k : ℝ) / (2 * k : ℕ)) +
        (Real.robbinsRem (2 * (2 * k) + k) - Real.robbinsRem (2 * k) -
          Real.robbinsRem ((2 - 1) * (2 * k) + k))) := by
    rw [hid, mul_assoc, mul_div_cancel_left₀ _ hden_ne]
    norm_num
  have hhk : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [this]
  have hsqrt_le : Real.sqrt (((2 : ℝ) * (2 - 1)) /
      (((2 : ℝ) + (1 / 2 : ℝ)) * ((2 : ℝ) - 1 + (1 / 2 : ℝ)))) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hrob := (robbinsRem_diff_bounds (s := 2) (p := k) (m := 2 * k) le_rfl hk_pos hm_pos).2
  have hm1_real : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hm_pos
  have h12 : (1 : ℝ) / (12 * ((2 * k : ℕ) : ℝ)) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hratio_le : (raneyCoeff 2 (k : ℤ) (2 * k) : ℝ) /
      (raneyAmp 2 k * (zetaC 2)⁻¹ ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      Real.exp (-((2 * k : ℕ) : ℝ) * phiConv 2 (1 / 2 : ℝ)) * Real.exp (1 / 12) := by
    rw [hratio, hhk, Real.exp_add]
    calc
      Real.sqrt _ * (Real.exp _ * Real.exp _)
        ≤ 1 * (Real.exp _ * Real.exp (1 / 12)) := by
          refine mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le)
            (by positivity) zero_le_one
      _ = _ := one_mul _
  have hlow : 1 - (raneyCoeff 2 (k : ℤ) (2 * k) : ℝ) /
      (raneyAmp 2 k * (zetaC 2)⁻¹ ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      |(raneyCoeff 2 (k : ℤ) (2 * k) : ℝ) /
        (raneyAmp 2 k * (zetaC 2)⁻¹ ^ (2 * k) * ((2 * k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) - 1| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hlt hbound hratio_le hlow
  linarith

/-- **Fixed-`p` Raney asymptotics (`\label{prop:raney-asymp}`):**
$R_{s,p}(m) / (A_{s,p} \zeta_c^{-m} m^{-3/2}) - 1 = O(m^{-1})$ as $m \to \infty$, and likewise
for $R_{s,p}(m)^2 / (A_{s,p}^2 \zeta_c^{-2m} m^{-3}) - 1 = O(m^{-1})$. -/
theorem raneyCoeff_isAsymptotic {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (fun m : ℕ ↦
      (raneyCoeff s (p : ℤ) m : ℝ) /
        (raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) - 1) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
  obtain ⟨C, hC, hbd⟩ := raneyCoeff_uniform_expansion_repaired hs
  refine IsBigO.of_bound (C * (p : ℝ) ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hinv_nn : 0 ≤ ((m : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hinv_nn]
  calc
    |(raneyCoeff s (p : ℤ) m : ℝ) /
        (raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) - 1|
      ≤ C * (p : ℝ) ^ 2 / m := hbd p m hp hm
    _ = C * (p : ℝ) ^ 2 * ((m : ℝ))⁻¹ := div_eq_mul_inv _ _

/-- Squared Raney asymptotic formula `\eqref{eq:app-Raney-square-asymp}` in
`\label{prop:raney-asymp}`. -/
theorem raneyCoeff_sq_isAsymptotic {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (fun m : ℕ ↦
      (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 /
        (raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * m) * (m : ℝ) ^ (-3 : ℤ)) - 1) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
  let ε : ℕ → ℝ := fun m ↦
    (raneyCoeff s (p : ℤ) m : ℝ) /
      (raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) - 1
  have hε := raneyCoeff_isAsymptotic hs hp
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    hε.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hε_bdd : ∀ᶠ m in atTop, |ε m| ≤ 1 := by
    filter_upwards [hε_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with m hm
    simpa [Real.dist_eq] using hm.le
  obtain ⟨C, hbd⟩ := hε.bound
  refine IsBigO.of_bound (3 * C) ?_
  filter_upwards [hbd, hε_bdd, eventually_ge_atTop 1] with m hm h1 hm1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hrpow : ((m : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ (-3 : ℤ) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (-(3 : ℝ) / 2)) 2, ← Real.rpow_mul hm_pos.le]
    norm_num [Real.rpow_intCast]
  have hpow2 : ((zetaC s)⁻¹ ^ m) ^ 2 = (zetaC s)⁻¹ ^ (2 * m) := by
    rw [← pow_mul, mul_comm m 2]
  have hden : raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2) ≠ 0 := by
    have := raneyAmp_pos hs hp
    have := inv_pos.mpr (zetaC_pos hs)
    positivity
  have hsq_eq : (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 /
      (raneyAmp s p ^ 2 * (zetaC s)⁻¹ ^ (2 * m) * (m : ℝ) ^ (-3 : ℤ)) - 1 =
      (ε m + 2) * ε m := by
    rw [← hrpow, ← hpow2, show raneyAmp s p ^ 2 * ((zetaC s)⁻¹ ^ m) ^ 2 *
        ((m : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 =
        (raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 by ring,
      ← div_pow]
    dsimp only [ε]
    ring
  rw [hsq_eq, Real.norm_eq_abs, abs_mul]
  have hm' : |ε m| ≤ C * ‖((m : ℝ))⁻¹‖ := by simpa [ε, Real.norm_eq_abs] using hm
  have hC_nn : 0 ≤ C := by
    have hnn : 0 ≤ |ε m| := abs_nonneg _
    have hinv : 0 < ‖((m : ℝ))⁻¹‖ := by
      rw [norm_inv, Real.norm_of_nonneg hm_pos.le]
      exact inv_pos.mpr hm_pos
    exact nonneg_of_mul_nonneg_left (hnn.trans hm') hinv
  calc
    |ε m + 2| * |ε m| ≤ (|ε m| + 2) * |ε m| := by
      gcongr; exact abs_add_le _ _ |>.trans (by norm_num)
    _ ≤ 3 * (C * ‖((m : ℝ))⁻¹‖) := by gcongr; linarith
    _ = 3 * C * ‖((m : ℝ))⁻¹‖ := by ring

end RaneyStirling

end Papers.arxiv_2603_23424
