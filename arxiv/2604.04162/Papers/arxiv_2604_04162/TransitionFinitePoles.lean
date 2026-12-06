module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.TransitionHolomorphic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Explicit Finite-Pole Transition Formula for Absolutely Continuous Laplace Pairs

This module formalizes Lemma `lem:transitionforfinite` (`eq:transitionformula`) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`, Section 3):

- The entire kernel `finitePoleKer t s = ∫ u in 0..t, exp (s * u)`, which equals
  `(exp (s * t) - 1) / s` for `s ≠ 0` and `t` at `s = 0`, together with its higher complex
  derivatives `iteratedDeriv k (finitePoleKer t) z = ∫ u in 0..t, u ^ k * exp (z * u)`. This
  handles poles at `s = 0` and `s ≠ 0` uniformly without dividing by `i p`.
- Explicit residue evaluation `residue_sub_one_cexp_mul_div_of_laurent` (and its arbitrary-point
  generalization `residue_sub_one_cexp_mul_div_of_laurent_at`) as well as the repaired derivative
  identity `hasDerivAt_residue_cexp_mul_div_of_laurent` for `p ≠ 0`.
- The explicit finite-pole transition formula in primitive form
  (`lem_transitionforfinite_primitive`), almost-everywhere form (`lem_transitionforfinite_ae`),
  pointwise form at continuity points (`lem_transitionforfinite_of_continuousAt`), continuous form
  (`lem_transitionforfinite`), and arbitrary-separatrix variants.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Lemma 3.4 (L339–417), Eq. (10)
    (L344–346): `finitePoleKer`, `residue_sub_one_cexp_mul_div_of_laurent`,
    `hasDerivAt_residue_cexp_mul_div_of_laurent`, `lem_transitionforfinite_primitive`,
    `lem_transitionforfinite_ae`, `lem_transitionforfinite_of_continuousAt`,
    `lem_transitionforfinite`.

## Source notes

In `Revised_Laplace_ghosts.tex` (`arXiv:2604.04162v2`, L339–417), Eq. (10) at L345 reads
`e^{i p_n t}`, whereas the unnumbered display at L360–372 (L367) divides by `(i p_n)^{m+1}`
(invalid at `p_n = 0`), L411–414 omits the `e^{i t p_n}` factor in the final equality of Eq. (12),
and for locally integrable `(f_l, f_r)` the identity holds almost everywhere and at every
continuity point of `f_r - f_l`. The formalized statements incorporate these standard corrections.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Entire Finite-Pole Kernel and Its Higher Derivatives -/

/-- The entire Laplace-inversion kernel $\int_0^t e^{s u}\,du$ for $t \in \mathbb{R}$ and
$s \in \mathbb{C}$, extending $(e^{s t} - 1)/s$ smoothly across $s = 0$. -/
noncomputable def finitePoleKer (t : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..t, Complex.exp (s * (u : ℂ))

/-- Function-level unfolding of `finitePoleKer`. -/
theorem finitePoleKer_def (t : ℝ) :
    finitePoleKer t = fun s : ℂ ↦ ∫ u in (0 : ℝ)..t, Complex.exp (s * (u : ℂ)) := by
  ext s
  rw [finitePoleKer]

/-- Pointwise evaluation of `finitePoleKer`. -/
@[simp, grind =]
theorem finitePoleKer_apply (t : ℝ) (s : ℂ) :
    finitePoleKer t s = ∫ u in (0 : ℝ)..t, Complex.exp (s * (u : ℂ)) := by
  rw [finitePoleKer]

/-- Away from $s = 0$, `finitePoleKer t s` equals $(e^{s t} - 1) / s$. -/
theorem finitePoleKer_eq_div_of_ne_zero {t : ℝ} {s : ℂ} (hs : s ≠ 0) :
    finitePoleKer t s = (Complex.exp (s * (t : ℂ)) - 1) / s := by
  rw [finitePoleKer_apply, integral_exp_mul_complex hs]
  simp

/-- At $s = 0$, `finitePoleKer t 0` equals $t$. -/
theorem finitePoleKer_zero (t : ℝ) : finitePoleKer t 0 = (t : ℂ) := by
  simp [finitePoleKer_apply]

private lemma hasDerivAt_integral_pow_mul_cexp (t : ℝ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun s : ℂ ↦ ∫ u in (0 : ℝ)..t, (u : ℂ) ^ k * Complex.exp (s * (u : ℂ)))
      (∫ u in (0 : ℝ)..t, (u : ℂ) ^ (k + 1) * Complex.exp (z * (u : ℂ))) z := by
  let F : ℂ → ℝ → ℂ := fun s u ↦ (u : ℂ) ^ k * Complex.exp (s * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s u ↦ (u : ℂ) ^ (k + 1) * Complex.exp (s * (u : ℂ))
  let B : ℝ := |t| ^ (k + 1) * Real.exp ((‖z‖ + 1) * |t|)
  have hF_meas : ∀ᶠ s in 𝓝 z, AEStronglyMeasurable (F s) (volume.restrict (Ι 0 t)) :=
    Eventually.of_forall fun s ↦
      (by fun_prop : Continuous (F s)).aestronglyMeasurable.restrict
  have hF_int : IntervalIntegrable (F z) volume 0 t :=
    (by fun_prop : Continuous (F z)).intervalIntegrable 0 t
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι 0 t)) :=
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable.restrict
  have h_bound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) t → ∀ s ∈ Metric.ball z 1, ‖F' s u‖ ≤ B :=
    Eventually.of_forall fun u hu s hs ↦ by
      have hu_uIcc : u ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc hu
      have hu_abs : |u| ≤ |t| := by
        rw [abs_le]
        have hmin : -|t| ≤ min (0 : ℝ) t := le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)
        have hmax : max (0 : ℝ) t ≤ |t| := max_le (abs_nonneg t) (le_abs_self t)
        exact ⟨hmin.trans hu_uIcc.1, hu_uIcc.2.trans hmax⟩
      have hs_norm : ‖s‖ ≤ ‖z‖ + 1 := by
        have hdist : ‖s - z‖ < 1 := mem_ball_iff_norm.mp hs
        calc ‖s‖ = ‖(s - z) + z‖ := by ring_nf
          _ ≤ ‖s - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 + ‖z‖ := by linarith
          _ = ‖z‖ + 1 := by ring
      have hre : (s * (u : ℂ)).re ≤ (‖z‖ + 1) * |t| := by
        calc (s * (u : ℂ)).re = s.re * u := by simp
          _ ≤ |s.re * u| := le_abs_self _
          _ = |s.re| * |u| := abs_mul _ _
          _ ≤ ‖s‖ * |u| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm s) (abs_nonneg u)
          _ ≤ (‖z‖ + 1) * |t| := mul_le_mul hs_norm hu_abs (abs_nonneg u) (by positivity)
      calc ‖F' s u‖ = ‖(u : ℂ)‖ ^ (k + 1) * Real.exp (s * (u : ℂ)).re := by
            simp [F', norm_pow, Complex.norm_exp]
        _ = |u| ^ (k + 1) * Real.exp (s * (u : ℂ)).re := by
            simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |t| ^ (k + 1) * Real.exp ((‖z‖ + 1) * |t|) := by
            gcongr
  have h_diff : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) t → ∀ s ∈ Metric.ball z 1,
      HasDerivAt (fun w : ℂ ↦ F w u) (F' s u) s :=
    Eventually.of_forall fun u _ s _ ↦ by
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (u : ℂ)))
          (Complex.exp (s * (u : ℂ)) * (1 * (u : ℂ))) s :=
        ((hasDerivAt_id s).mul_const (u : ℂ)).cexp
      refine (hd.const_mul ((u : ℂ) ^ k)).congr_deriv ?_
      dsimp only [F']
      rw [pow_succ]
      ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (Metric.ball_mem_nhds z one_pos) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2

/-- Complex derivative of `finitePoleKer t` at `z`. -/
theorem hasDerivAt_finitePoleKer (t : ℝ) (z : ℂ) :
    HasDerivAt (finitePoleKer t)
      (∫ u in (0 : ℝ)..t, (u : ℂ) * Complex.exp (z * (u : ℂ))) z := by
  have h := hasDerivAt_integral_pow_mul_cexp t 0 z
  have hfun : finitePoleKer t =
      fun s : ℂ ↦ ∫ u in (0 : ℝ)..t, (u : ℂ) ^ 0 * Complex.exp (s * (u : ℂ)) := by
    ext s; simp [finitePoleKer_apply]
  rw [hfun]
  simpa using h

/-- `finitePoleKer t` is entire on $\mathbb{C}$. -/
theorem differentiable_finitePoleKer (t : ℝ) : Differentiable ℂ (finitePoleKer t) :=
  fun z ↦ (hasDerivAt_finitePoleKer t z).differentiableAt

/-- `finitePoleKer t` is analytic at every `z : ℂ`. -/
theorem analyticAt_finitePoleKer (t : ℝ) (z : ℂ) : AnalyticAt ℂ (finitePoleKer t) z :=
  (differentiable_finitePoleKer t).differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)

/-- The $k$-th complex derivative of `finitePoleKer t` at `z` equals
$\int_0^t u^k e^{z u}\,du$. -/
theorem iteratedDeriv_finitePoleKer (t : ℝ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (finitePoleKer t) z =
      ∫ u in (0 : ℝ)..t, (u : ℂ) ^ k * Complex.exp (z * (u : ℂ)) := by
  induction k generalizing z with
  | zero =>
    simp [finitePoleKer_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (finitePoleKer t) =
        fun s : ℂ ↦ ∫ u in (0 : ℝ)..t, (u : ℂ) ^ k * Complex.exp (s * (u : ℂ)) :=
      funext ih
    rw [hfun]
    exact (hasDerivAt_integral_pow_mul_cexp t k z).deriv

/-! ### Explicit Residue Evaluation for Principal Parts -/

private lemma meromorphicAt_finsetSum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ S, MeromorphicAt (f i) z₀) : MeromorphicAt (∑ i ∈ S, f i) z₀ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z₀).meromorphicAt
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Explicit residue at an arbitrary point $z_0 \in \mathbb{C}$ of $(e^{s t} - 1) F(s) / s$
when $F$ has a finite principal part $\sum_{k=1}^r a_k / (s - z_0)^k$ near $z_0$. -/
theorem residue_sub_one_cexp_mul_div_of_laurent_at {z₀ : ℂ} {r : ℕ} {a : ℕ → ℂ}
    {F g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀)
    (hF : F =ᶠ[𝓝[≠] z₀] fun s ↦ g s + ∑ k ∈ Finset.Icc 1 r, a k / (s - z₀) ^ k)
    (t : ℝ) :
    TauCeti.Contour.residue (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s) z₀ =
      ∫ u in (0 : ℝ)..t, Complex.exp (z₀ * (u : ℂ)) *
        ∑ k ∈ Finset.Icc 1 r, a k * ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  have hne0 : ∀ᶠ s in 𝓝[≠] z₀, s ≠ 0 := by
    by_cases hz₀ : z₀ = 0
    · subst hz₀; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀)
  have hG_eq : (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s) =ᶠ[𝓝[≠] z₀]
      (fun s : ℂ ↦ finitePoleKer t s * g s) +
        ∑ k ∈ Finset.Icc 1 r, (fun s : ℂ ↦ a k * (finitePoleKer t s / (s - z₀) ^ k)) := by
    filter_upwards [hF, hne0] with s hsF hs0
    simp only [Pi.add_apply, Finset.sum_apply]
    calc (Complex.exp (s * (t : ℂ)) - 1) * F s / s
        = ((Complex.exp (s * (t : ℂ)) - 1) / s) * F s := by ring
      _ = finitePoleKer t s * F s := by rw [finitePoleKer_eq_div_of_ne_zero hs0]
      _ = finitePoleKer t s * (g s + ∑ k ∈ Finset.Icc 1 r, a k / (s - z₀) ^ k) := by rw [hsF]
      _ = finitePoleKer t s * g s +
            ∑ k ∈ Finset.Icc 1 r, a k * (finitePoleKer t s / (s - z₀) ^ k) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have hhol_an : AnalyticAt ℂ (fun s : ℂ ↦ finitePoleKer t s * g s) z₀ :=
    (analyticAt_finitePoleKer t z₀).mul hg
  have hterm_mero : ∀ k ∈ Finset.Icc 1 r,
      MeromorphicAt (fun s : ℂ ↦ a k * (finitePoleKer t s / (s - z₀) ^ k)) z₀ := fun k _ ↦
    ((analyticAt_const (v := a k)).meromorphicAt).fun_mul
      ((analyticAt_finitePoleKer t z₀).meromorphicAt.fun_div
        (((analyticAt_id.sub (analyticAt_const (v := z₀))).pow k).meromorphicAt))
  have hsum_mero : MeromorphicAt
      (∑ k ∈ Finset.Icc 1 r, fun s : ℂ ↦ a k * (finitePoleKer t s / (s - z₀) ^ k)) z₀ :=
    meromorphicAt_finsetSum (Finset.Icc 1 r) hterm_mero
  rw [TauCeti.Contour.residue_congr_nhdsNE hG_eq,
    TauCeti.Contour.residue_add hhol_an.meromorphicAt hsum_mero,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hhol_an, zero_add,
    TauCeti.Contour.residue_sum _ hterm_mero]
  have hres_term : ∀ k ∈ Finset.Icc 1 r,
      TauCeti.Contour.residue (fun s : ℂ ↦ a k * (finitePoleKer t s / (s - z₀) ^ k)) z₀ =
        ∫ u in (0 : ℝ)..t, Complex.exp (z₀ * (u : ℂ)) *
          (a k * ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : (fun s : ℂ ↦ finitePoleKer t s / (s - z₀) ^ k) =
        fun s : ℂ ↦ finitePoleKer t s / (s - z₀) ^ ((k - 1) + 1) := by
      ext s; rw [Nat.sub_add_cancel hk1]
    rw [TauCeti.Contour.residue_const_mul, hpow,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt (analyticAt_finitePoleKer t z₀) (k - 1),
      iteratedDeriv_finitePoleKer]
    have hint_eq :
        a k * ((∫ u in (0 : ℝ)..t, (u : ℂ) ^ (k - 1) * Complex.exp (z₀ * (u : ℂ))) /
            ((k - 1).factorial : ℂ)) =
          ∫ u in (0 : ℝ)..t,
            a k * ((u : ℂ) ^ (k - 1) * Complex.exp (z₀ * (u : ℂ)) /
              ((k - 1).factorial : ℂ)) := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    rw [hint_eq]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hres_term, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Finset.mul_sum]
  · intro k _
    exact (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (z₀ * (u : ℂ)) *
      (a k * ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)))).intervalIntegrable 0 t

/-- Explicit residue at $s = i p$ of $(e^{s t} - 1) F(s) / s$ when $F$ has principal part
$\sum_{k=1}^r a_k / (s - i p)^k$ around $s = i p$. -/
theorem residue_sub_one_cexp_mul_div_of_laurent {p : ℝ} {r : ℕ} {a : ℕ → ℂ} {F g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g ((p : ℂ) * Complex.I))
    (hF : F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ g s + ∑ k ∈ Finset.Icc 1 r, a k / (s - (p : ℂ) * Complex.I) ^ k)
    (t : ℝ) :
    TauCeti.Contour.residue (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s)
        ((p : ℂ) * Complex.I) =
      ∫ u in (0 : ℝ)..t, Complex.exp ((p : ℂ) * Complex.I * (u : ℂ)) *
        ∑ k ∈ Finset.Icc 1 r, a k * ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) :=
  residue_sub_one_cexp_mul_div_of_laurent_at hg hF t

/-- Derivative with respect to $t$ of $\mathrm{Res}_{s = i p}(e^{s t} F(s) / s)$ for $p \ne 0$,
supplying the $e^{i p t}$ factor omitted in the source presentation. -/
theorem hasDerivAt_residue_cexp_mul_div_of_laurent {p : ℝ} (hp : p ≠ 0) {r : ℕ}
    {a : ℕ → ℂ} {F g : ℂ → ℂ} (hg : AnalyticAt ℂ g ((p : ℂ) * Complex.I))
    (hF : F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ g s + ∑ k ∈ Finset.Icc 1 r, a k / (s - (p : ℂ) * Complex.I) ^ k)
    (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (u : ℂ)) * F s / s) ((p : ℂ) * Complex.I))
      (Complex.exp ((p : ℂ) * Complex.I * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 r, a k * ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)))
      t := by
  let s₀ : ℂ := (p : ℂ) * Complex.I
  have hs₀ : s₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hp) Complex.I_ne_zero
  have hsum_mero : MeromorphicAt
      (fun s : ℂ ↦ g s + ∑ k ∈ Finset.Icc 1 r, a k / (s - s₀) ^ k) s₀ := by
    refine hg.meromorphicAt.fun_add ?_
    have hfun : (fun s : ℂ ↦ ∑ k ∈ Finset.Icc 1 r, a k / (s - s₀) ^ k) =
        ∑ k ∈ Finset.Icc 1 r, fun s : ℂ ↦ a k / (s - s₀) ^ k := by
      ext s; simp
    rw [hfun]
    exact meromorphicAt_finsetSum (Finset.Icc 1 r) fun k _ ↦
      (analyticAt_const (v := a k)).meromorphicAt.fun_div
        (((analyticAt_id.sub (analyticAt_const (v := s₀))).pow k).meromorphicAt)
  have hF_mero : MeromorphicAt F s₀ := hsum_mero.congr hF.symm
  have hinv_an : AnalyticAt ℂ (fun s : ℂ ↦ s⁻¹) s₀ := analyticAt_id.inv hs₀
  have hF_div_mero : MeromorphicAt (fun s : ℂ ↦ F s / s) s₀ := by
    simpa only [div_eq_mul_inv] using hF_mero.fun_mul hinv_an.meromorphicAt
  have hsub_mero : ∀ u : ℝ,
      MeromorphicAt (fun s : ℂ ↦ (Complex.exp (s * (u : ℂ)) - 1) * F s / s) s₀ := fun u ↦ by
    have hexp : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (s * (u : ℂ)) - 1) s₀ :=
      ((analyticAt_id.mul (analyticAt_const (v := (u : ℂ)))).cexp).sub
        (analyticAt_const (v := (1 : ℂ)))
    have hmul : (fun s : ℂ ↦ (Complex.exp (s * (u : ℂ)) - 1) * F s / s) =
        fun s : ℂ ↦ (Complex.exp (s * (u : ℂ)) - 1) * (F s / s) := by
      ext s; ring
    rw [hmul]
    exact hexp.meromorphicAt.fun_mul hF_div_mero
  have hres_eq : ∀ u : ℝ,
      TauCeti.Contour.residue (fun s : ℂ ↦ Complex.exp (s * (u : ℂ)) * F s / s) s₀ =
        (∫ v in (0 : ℝ)..u, Complex.exp (s₀ * (v : ℂ)) *
          ∑ k ∈ Finset.Icc 1 r, a k * ((v : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))) +
          TauCeti.Contour.residue (fun s : ℂ ↦ F s / s) s₀ := fun u ↦ by
    have hsum_fn : (fun s : ℂ ↦ Complex.exp (s * (u : ℂ)) * F s / s) =
        (fun s : ℂ ↦ (Complex.exp (s * (u : ℂ)) - 1) * F s / s) + fun s : ℂ ↦ F s / s := by
      ext s; simp only [Pi.add_apply]; ring
    rw [hsum_fn, TauCeti.Contour.residue_add (hsub_mero u) hF_div_mero,
      residue_sub_one_cexp_mul_div_of_laurent hg hF u]
  let integrand : ℝ → ℂ := fun v ↦ Complex.exp (s₀ * (v : ℂ)) *
    ∑ k ∈ Finset.Icc 1 r, a k * ((v : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))
  have hint_cont : Continuous integrand := by
    refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun k _ ↦ ?_)
    fun_prop
  have hd := ((hint_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).add_const
    (TauCeti.Contour.residue (fun s : ℂ ↦ F s / s) s₀)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  exact hres_eq u

/-! ### Finite-Pole Transition Formula for Absolutely Continuous Laplace Pairs -/

/-- **Primitive finite-pole transition formula on an arbitrary separatrix**
(`lem:transitionforfinite` in integrated form on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_primitive_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k) :
    ∀ t : ℝ, absContPrimitive f_r t - absContPrimitive f_l t =
      ∫ u in (0 : ℝ)..t, ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (u : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  intro t
  have hcor := cor_finitepoles_of_separatrix hac hcb hLP.toIsLaplacePair hPL hAn t
  rw [hcor]
  have hres : ∀ p ∈ P,
      TauCeti.Contour.residue
          (fun s : ℂ ↦ (Complex.exp (s * (t : ℂ)) - 1) * F s / s)
          ((c : ℂ) + (p : ℂ) * Complex.I) =
        ∫ u in (0 : ℝ)..t, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (u : ℂ)) *
          ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
            ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := fun p hp ↦
    residue_sub_one_cexp_mul_div_of_laurent_at (hg p hp) (hLaurent p hp) t
  rw [Finset.sum_congr rfl hres, ← intervalIntegral.integral_finsetSum]
  intro p _
  exact (by fun_prop : Continuous fun u : ℝ ↦
    Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (u : ℂ)) *
      ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
        ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ))).intervalIntegrable 0 t

private lemma integral_sub_eq_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k) :
    (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, f_r u - f_l u) =
      fun x : ℝ ↦ ∫ u in (0 : ℝ)..x,
        ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (u : ℂ)) *
          ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
            ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  ext x
  have hi_r := (hLP.locInt_right.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    (a := 0) (b := x)
  have hi_l := (hLP.locInt_left.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    (a := 0) (b := x)
  rw [intervalIntegral.integral_sub hi_r hi_l, ← absContPrimitive_apply f_r,
    ← absContPrimitive_apply f_l]
  exact lem_transitionforfinite_primitive_of_separatrix hac hcb hLP hPL hAn hg hLaurent x

/-- **Almost-everywhere finite-pole transition formula on an arbitrary separatrix**
(`lem:transitionforfinite` on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_ae_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k) :
    (fun t : ℝ ↦ f_r t - f_l t) =ᵐ[volume] fun t : ℝ ↦
      ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  let diff : ℝ → ℂ := fun u ↦ f_r u - f_l u
  have hdiff_loc : LocallyIntegrable diff volume := hLP.locInt_right.sub hLP.locInt_left
  have hrhs_cont : Continuous fun u : ℝ ↦
      ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (u : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
    refine continuous_finsetSum P fun p _ ↦ ?_
    exact Continuous.mul (by fun_prop) (continuous_finsetSum _ fun k _ ↦ by fun_prop)
  have hprim_eq := integral_sub_eq_of_separatrix hac hcb hLP hPL hAn hg hLaurent
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hdiff_loc] with t ht
  have hd_diff : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, diff u) (diff t) t := ht 0
  rw [hprim_eq] at hd_diff
  exact hd_diff.unique (hrhs_cont.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- **Pointwise finite-pole transition formula at continuity points on an arbitrary separatrix**
(`lem:transitionforfinite` on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_of_continuousAt_of_separatrix {a c b : ℝ} (hac : a < c)
    (hcb : c < b) {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k)
    {t : ℝ} (ht : ContinuousAt (fun u : ℝ ↦ f_r u - f_l u) t) :
    f_r t - f_l t =
      ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  let diff : ℝ → ℂ := fun u ↦ f_r u - f_l u
  have hdiff_loc : LocallyIntegrable diff volume := hLP.locInt_right.sub hLP.locInt_left
  have hrhs_cont : Continuous fun u : ℝ ↦
      ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (u : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
    refine continuous_finsetSum P fun p _ ↦ ?_
    exact Continuous.mul (by fun_prop) (continuous_finsetSum _ fun k _ ↦ by fun_prop)
  have hprim_eq := integral_sub_eq_of_separatrix hac hcb hLP hPL hAn hg hLaurent
  have hd_diff : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, diff u) (diff t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hdiff_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)
      hdiff_loc.aestronglyMeasurable.stronglyMeasurableAtFilter ht
  rw [hprim_eq] at hd_diff
  exact hd_diff.unique (hrhs_cont.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- **Continuous finite-pole transition formula on an arbitrary separatrix**
(`lem:transitionforfinite` on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k)
    (hcont : Continuous (fun u : ℝ ↦ f_r u - f_l u)) :
    ∀ t : ℝ, f_r t - f_l t =
      ∑ p ∈ P, Complex.exp (((c : ℂ) + (p : ℂ) * Complex.I) * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := fun t ↦
  lem_transitionforfinite_of_continuousAt_of_separatrix hac hcb hLP hPL hAn hg hLaurent
    (hcont.continuousAt (x := t))

/-- **Primitive finite-pole transition formula** (`lem:transitionforfinite` in integrated form
along the imaginary axis $\mathrm{Re}\,s = 0$). -/
theorem lem_transitionforfinite_primitive {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k / (s - (p : ℂ) * Complex.I) ^ k) :
    ∀ t : ℝ, absContPrimitive f_r t - absContPrimitive f_l t =
      ∫ u in (0 : ℝ)..t, ∑ p ∈ P, Complex.exp ((p : ℂ) * Complex.I * (u : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((u : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_primitive_of_separatrix ha hb hLP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp)

/-- **Almost-everywhere finite-pole transition formula** (`lem:transitionforfinite`). -/
theorem lem_transitionforfinite_ae {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k / (s - (p : ℂ) * Complex.I) ^ k) :
    (fun t : ℝ ↦ f_r t - f_l t) =ᵐ[volume] fun t : ℝ ↦
      ∑ p ∈ P, Complex.exp ((p : ℂ) * Complex.I * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_ae_of_separatrix ha hb hLP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp)

/-- **Pointwise finite-pole transition formula at continuity points**
(`lem:transitionforfinite`). -/
theorem lem_transitionforfinite_of_continuousAt {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k / (s - (p : ℂ) * Complex.I) ^ k)
    {t : ℝ} (ht : ContinuousAt (fun u : ℝ ↦ f_r u - f_l u) t) :
    f_r t - f_l t =
      ∑ p ∈ P, Complex.exp ((p : ℂ) * Complex.I * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_of_continuousAt_of_separatrix ha hb hLP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp) ht

/-- **Finite-pole transition formula** (`lem:transitionforfinite`) when `f_r - f_l` is
continuous. -/
theorem lem_transitionforfinite {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    (hLP : IsAbsContLaplacePair F f_l f_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {g : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (g p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ g p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k / (s - (p : ℂ) * Complex.I) ^ k)
    (hcont : Continuous (fun u : ℝ ↦ f_r u - f_l u)) :
    ∀ t : ℝ, f_r t - f_l t =
      ∑ p ∈ P, Complex.exp ((p : ℂ) * Complex.I * (t : ℂ)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((t : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_of_separatrix ha hb hLP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp) hcont

end Papers.arxiv_2604_04162
