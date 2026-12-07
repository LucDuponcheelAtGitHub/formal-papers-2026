module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Analytical continuation of
   prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)", arXiv:2603.25076v2,
   https://arxiv.org/abs/2603.25076v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.VonKoch
public import Papers.arxiv_2603_25076.StieltjesRemainder

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight

/-!
# Conditional Analytic Continuation of Prime Zeta (`arXiv:2603.25076v2`)

This module formalizes the conditional analytic continuation of the prime zeta function to the
slit half-plane $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > \frac{1}{2}\} \setminus (\frac{1}{2}, 1]$
and Theorem 1 / Eq (3), (11), (12), (14), (15) from Sections 1–2 of Artur Kawalec, *Analytical
continuation of prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)* (`arXiv:2603.25076v2`).

All theorems in this module are proved under standard Lean axioms taking `hRH : RiemannHypothesis`
explicitly where the Riemann Hypothesis is invoked.

## Main declarations

- `Papers.arxiv_2603_25076.slitHalfPlane`,
  `Papers.arxiv_2603_25076.isOpen_slitHalfPlane`,
  `Papers.arxiv_2603_25076.isPreconnected_slitHalfPlane`: the slit half-plane domain
  $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > \tfrac{1}{2}\} \setminus (\tfrac{1}{2}, 1]$.
- `Papers.arxiv_2603_25076.primeZetaContAt`,
  `Papers.arxiv_2603_25076.primeZetaCont`: the Stieltjes-integral continuation formula Eq (12).
- `Papers.arxiv_2603_25076.primeZetaCont_eq_primeZeta_of_one_lt_re`: unconditional agreement
  with `PaperLib.Complex.primeZeta` for $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2603_25076.integrableOn_Ioi_remainder_of_rh`,
  `Papers.arxiv_2603_25076.primeZetaContAt_eq_primeZetaCont_of_rh`,
  `Papers.arxiv_2603_25076.differentiableOn_primeZetaCont_of_rh`,
  `Papers.arxiv_2603_25076.eqOn_primeZetaCont_of_rh`: conditional holomorphicity, cutoff
  independence, and uniqueness of `primeZetaCont` under `RiemannHypothesis`.
- `Papers.arxiv_2603_25076.isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh`,
  `Papers.arxiv_2603_25076.isBigO_remainder_integral_of_rh`,
  `Papers.arxiv_2603_25076.isBigO_boundary_std_of_rh`,
  `Papers.arxiv_2603_25076.isBigO_boundary_avg_of_rh`,
  `Papers.arxiv_2603_25076.isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_with_boundary_of_rh`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_of_rh`: Eq (11), (12), (14), (15), and
  Theorem 1 / Eq (3) under `RiemannHypothesis`.

## Source correspondence

- `prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`:
  - Theorem 1 / Eq (3) (L52–60): `slitHalfPlane`, `primeZetaCont`,
    `differentiableOn_primeZetaCont_of_rh`, `eqOn_primeZetaCont_of_rh`,
    `isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh`, `tendsto_primeZetaCont_of_rh`.
  - Eq (11) (L105–108): `RiemannHypothesis.isBigO_primeCounting_sub_pvLogIntegral_sqrt_mul_log`,
    `isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh`.
  - Eq (12) (L111–120): `primeZetaContAt`, `primeZetaContAt_eq_primeZetaCont_of_rh`,
    `isBigO_remainder_integral_of_rh`.
  - Eq (14)–(15) (L130–138): `isBigO_boundary_std_of_rh`, `isBigO_boundary_avg_of_rh`,
    `tendsto_primeZetaCont_with_boundary_of_rh`.

## Formalization notes

- Lines 130–138 write the error rate as $O(x^{1/2 - s}\log x)$; on complex $s$ the asymptotic
  order of a modulus is $O(x^{1/2 - \mathrm{Re}(s)}\log x)$ (`x ^ (1 / 2 - s.re) * Real.log x`).
-/

public section

namespace Papers.arxiv_2603_25076

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### The Slit Half-Plane Domain $\mathrm{Re}(s) > 1/2$ Minus $(1/2, 1]$ -/

/-- The slit half-plane $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > \tfrac{1}{2}\} \setminus
(\tfrac{1}{2}, 1]$. -/
def slitHalfPlane : Set ℂ :=
  {s : ℂ | (1 / 2 : ℝ) < s.re ∧ (s.im ≠ 0 ∨ 1 < s.re)}

/-- Definitional unfolding lemma for `slitHalfPlane`. -/
lemma slitHalfPlane_def :
    slitHalfPlane = {s : ℂ | (1 / 2 : ℝ) < s.re ∧ (s.im ≠ 0 ∨ 1 < s.re)} := by
  rfl

/-- Membership characterization for `slitHalfPlane`. -/
@[simp]
lemma mem_slitHalfPlane_iff {s : ℂ} :
    s ∈ slitHalfPlane ↔ (1 / 2 : ℝ) < s.re ∧ (s.im ≠ 0 ∨ 1 < s.re) := by
  rfl

/-- Every point of `slitHalfPlane` satisfies $s \ne 1$. -/
lemma ne_one_of_mem_slitHalfPlane {s : ℂ} (hs : s ∈ slitHalfPlane) : s ≠ 1 := by
  intro h1
  subst h1
  simp at hs

/-- Every $s \in \mathrm{slitHalfPlane}$ maps $(s - 1)\log x$ into `Complex.slitPlane` for
$x > 1$. -/
lemma mul_log_mem_slitPlane_of_mem_slitHalfPlane {s : ℂ} (hs : s ∈ slitHalfPlane) {x : ℝ}
    (hx : 1 < x) :
    (s - 1) * (Real.log x : ℂ) ∈ Complex.slitPlane := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [Complex.mem_slitPlane_iff]
  rcases hs.2 with him | hre
  · right
    have him_eq : ((s - 1) * (Real.log x : ℂ)).im = s.im * Real.log x := by simp
    rw [him_eq]
    exact mul_ne_zero him hlog.ne'
  · left
    have hre_eq : ((s - 1) * (Real.log x : ℂ)).re = (s.re - 1) * Real.log x := by simp
    rw [hre_eq]
    exact mul_pos (sub_pos.mpr hre) hlog

/-- `slitHalfPlane` is open in $\mathbb{C}$. -/
theorem isOpen_slitHalfPlane : IsOpen slitHalfPlane := by
  have h1 : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have h3 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  simpa only [slitHalfPlane, Set.ofPred_and, Set.ofPred_or] using h1.inter (h2.union h3)

/-- `slitHalfPlane` is preconnected in $\mathbb{C}$. -/
theorem isPreconnected_slitHalfPlane : IsPreconnected slitHalfPlane := by
  let S₁ : Set ℂ := {s : ℂ | 1 < s.re}
  let S₂ : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ 0 < s.im}
  let S₃ : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.im < 0}
  have hS₁ : IsPreconnected S₁ := (convex_halfSpace_re_gt 1).isPreconnected
  have hS₂ : Convex ℝ S₂ := by
    intro x hx y hy a b ha hb hab
    simp only [S₂, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simpa [one_div] using hy
    · constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]
  have hS₃ : Convex ℝ S₃ := by
    intro x hx y hy a b ha hb hab
    simp only [S₃, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simpa [one_div] using hy
    · constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]
  have h12 : IsPreconnected (S₁ ∪ S₂) := by
    refine hS₁.union' ?_ hS₂.isPreconnected
    exact ⟨(2 : ℂ) + I, by simp [S₁], by simp [S₂]; norm_num⟩
  have h123 : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) := by
    refine h12.union' ?_ hS₃.isPreconnected
    exact ⟨(2 : ℂ) - I, Or.inl (by simp [S₁]), by simp [S₃]; norm_num⟩
  have heq : (S₁ ∪ S₂) ∪ S₃ = slitHalfPlane := by
    ext s
    simp only [S₁, S₂, S₃, slitHalfPlane, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((hs1 | ⟨hs1, him⟩) | ⟨hs1, him⟩)
      · exact ⟨by linarith, Or.inr hs1⟩
      · exact ⟨hs1, Or.inl him.ne'⟩
      · exact ⟨hs1, Or.inl him.ne⟩
    · rintro ⟨hs1, him | hs_gt⟩
      · rcases lt_or_gt_of_ne him with hneg | hpos
        · exact Or.inr ⟨hs1, hneg⟩
        · exact Or.inl (Or.inr ⟨hs1, hpos⟩)
      · exact Or.inl (Or.inl hs_gt)
  rwa [heq] at h123

/-! ### Stieltjes Continuation Formula and Unconditional Agreement on $\mathrm{Re}(s) > 1$ -/

/-- The cutoff-$x$ Abel/Stieltjes continuation expression from Eq (12):
$$\sum_{p \le x} p^{-s} + E_1((s - 1)\log x) - \frac{\pi(x) - \mathrm{li}(x)}{x^s}
  + s \int_x^\infty t^{-s-1}(\pi(t) - \mathrm{li}(t))\,dt.$$ -/
noncomputable def primeZetaContAt (x : ℝ) (s : ℂ) : ℂ :=
  (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
    Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
    ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s) +
    s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
      ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)

/-- Definitional unfolding lemma for `primeZetaContAt`. -/
lemma primeZetaContAt_def (x : ℝ) (s : ℂ) :
    primeZetaContAt x s =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
  rfl

/-- Pointwise evaluation of `primeZetaContAt`. -/
@[simp]
lemma primeZetaContAt_apply (x : ℝ) (s : ℂ) :
    primeZetaContAt x s =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
  rfl

/-- The Stieltjes-integral analytic continuation `primeZetaCont s` of the prime zeta function on
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) > \tfrac{1}{2}\} \setminus (\tfrac{1}{2}, 1]$,
anchored at $x = 2$. -/
noncomputable def primeZetaCont (s : ℂ) : ℂ :=
  primeZetaContAt 2 s

/-- Definitional unfolding lemma for `primeZetaCont`. -/
lemma primeZetaCont_def : primeZetaCont = fun s : ℂ ↦ primeZetaContAt 2 s := by rfl

/-- Pointwise evaluation of `primeZetaCont`. -/
@[simp]
lemma primeZetaCont_apply (s : ℂ) : primeZetaCont s = primeZetaContAt 2 s := by rfl

/-- Unconditional agreement of `primeZetaCont s` with `PaperLib.Complex.primeZeta s` on the
classical convergence half-plane $1 < \mathrm{Re}(s)$. -/
theorem primeZetaCont_eq_primeZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    primeZetaCont s = PaperLib.Complex.primeZeta s := by
  rw [primeZetaCont_apply, primeZetaContAt_apply]
  exact (primeZeta_eq_partial_add_expIntegralE1_sub_boundary_add_integral hs le_rfl).symm

/-! ### Remainder Integrability, Cutoff Independence, Holomorphicity, and Uniqueness under RH -/

/-- Strong measurability of the Abel-summation remainder integrand on $(x, \infty)$ for all
$s \in \mathbb{C}$ and $x \ge 2$. -/
lemma aestronglyMeasurable_Ioi_remainder (s : ℂ) {x : ℝ} (hx : 2 ≤ x) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (volume.restrict (Ioi x)) := by
  have hunion : Ioi x = ⋃ n : ℕ, Ioc x (x + (n : ℝ) + 1) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - x)
      exact ⟨n, ht, by linarith⟩
    · rintro ⟨_, ht, _⟩
      exact ht
  rw [hunion, aestronglyMeasurable_iUnion_iff]
  intro n
  exact (integrableOn_cpow_neg_sub_one_mul_remainder (s := s) hx
    (by linarith)).aestronglyMeasurable

/-- Under `RiemannHypothesis`, the remainder integrand $t^{-s-1}(\pi(t) - \mathrm{li}(t))$ is
integrable on $(x, \infty)$ for all $\mathrm{Re}(s) > \frac{1}{2}$ and $x \ge 2$. -/
theorem integrableOn_Ioi_remainder_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (Ioi x) := by
  obtain ⟨C, hC_pos, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
  set η : ℝ := s.re - 1 / 2
  have hη : 0 < η := sub_pos.mpr hs
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (t ^ (-1 - η) * Real.log t)) (Ioi x) :=
    ((TauCeti.integrableOn_rpow_mul_log hη).mono_set
      (Ioi_subset_Ioi (by linarith : (1 : ℝ) ≤ x))).const_mul C
  refine hdom.mono' (aestronglyMeasurable_Ioi_remainder s hx) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht2 : 2 ≤ t := hx.trans ht.le
  have ht_pos : 0 < t := by linarith
  have hfl : (⌊t⌋₊.primeCounting : ℝ) = primeCountingStd t := by simp [primeCountingStd_apply]
  have hrem := hbd t ht2
  rw [hfl] at hrem
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, neg_re, one_re,
    Complex.norm_real, Real.norm_eq_abs]
  have hexp : t ^ (-s.re - 1) * Real.sqrt t = t ^ (-1 - η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
    congr 1
    dsimp only [η]
    ring
  calc t ^ (-s.re - 1) * |primeCountingStd t - Real.pvLogIntegral t|
      ≤ t ^ (-s.re - 1) * (C * Real.sqrt t * Real.log t) :=
        mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg ht_pos.le _)
    _ = C * ((t ^ (-s.re - 1) * Real.sqrt t) * Real.log t) := by ring
    _ = C * (t ^ (-1 - η) * Real.log t) := by rw [hexp]

/-- Under `RiemannHypothesis`, the continuation formula Eq (12) `primeZetaContAt x s` is
independent of the cutoff $x \ge 2$ for every $\mathrm{Re}(s) > \tfrac{1}{2}$ with $s \ne 1$. -/
theorem primeZetaContAt_eq_primeZetaCont_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) {x : ℝ} (hx : 2 ≤ x) :
    primeZetaContAt x s = primeZetaCont s := by
  have hint2 := integrableOn_Ioi_remainder_of_rh hRH hs (le_rfl : (2 : ℝ) ≤ 2)
  have hint_ioc := integrableOn_cpow_neg_sub_one_mul_remainder (s := s) le_rfl hx
  have hint_ioi := integrableOn_Ioi_remainder_of_rh hRH hs hx
  have hsplit :
      ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) =
        (∫ t in Ioc (2 : ℝ) x, (t : ℂ) ^ (-s - 1) *
            ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) +
          ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
            ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_ioi
  have habel := finite_interval_abel_pvLogIntegral_eq hs1 le_rfl hx
  rw [primeZetaCont_apply, primeZetaContAt_apply, primeZetaContAt_apply, hsplit, mul_add, ← habel]
  ring

private lemma hasDerivAt_remainder_integral_of_rh (hRH : RiemannHypothesis) {s₀ : ℂ}
    (hs₀ : 1 / 2 < s₀.re) :
    HasDerivAt
      (fun s : ℂ ↦ ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      (∫ t in Ioi (2 : ℝ), -(Real.log t : ℂ) * (t : ℂ) ^ (-s₀ - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      s₀ := by
  obtain ⟨C, hC_pos, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
  set δ : ℝ := (s₀.re - 1 / 2) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let F : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (-s - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1) *
      ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun t ↦ (C / δ) * (t ^ (-1 - δ) * Real.log t)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (2 : ℝ))) :=
    Eventually.of_forall fun s ↦ aestronglyMeasurable_Ioi_remainder s le_rfl
  have hF_int : Integrable (F s₀) (volume.restrict (Ioi (2 : ℝ))) :=
    integrableOn_Ioi_remainder_of_rh hRH hs₀ le_rfl
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (2 : ℝ))) := by
    have hlog_m : AEStronglyMeasurable (fun t : ℝ ↦ -(Real.log t : ℂ))
        (volume.restrict (Ioi (2 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact continuousOn_of_forall_continuousAt fun t (ht : 2 < t) ↦
        (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (by linarith))).neg
    have hmul : F' s₀ = fun t : ℝ ↦ (-(Real.log t : ℂ)) * F s₀ t := by
      ext t; dsimp only [F', F]; ring
    rw [hmul]
    exact hlog_m.mul (aestronglyMeasurable_Ioi_remainder s₀ le_rfl)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (2 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t) s hs_ball
    have ht_pos : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have hdist : ‖s - s₀‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs_ball
    have habs_re : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa [sub_re] using Complex.abs_re_le_norm (s - s₀)
    have hs_re : 1 / 2 + 2 * δ ≤ s.re := by
      have h1 := (abs_le.mp (habs_re.trans hdist.le)).1
      dsimp only [δ] at h1 ⊢
      linarith
    have hfl : (⌊t⌋₊.primeCounting : ℝ) = primeCountingStd t := by simp [primeCountingStd_apply]
    have hrem := hbd t ht.le
    rw [hfl] at hrem
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_rpow : Real.log t ≤ t ^ δ / δ := Real.log_le_rpow_div ht_pos.le hδ
    have hrpow_le : t ^ (-s.re - 1) * Real.sqrt t ≤ t ^ (-1 - 2 * δ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, neg_re, one_re,
      Complex.norm_real, Real.norm_eq_abs]
    calc Real.log t * t ^ (-s.re - 1) * |primeCountingStd t - Real.pvLogIntegral t|
        ≤ Real.log t * t ^ (-s.re - 1) * (C * Real.sqrt t * Real.log t) := by gcongr
      _ = C * (t ^ (-s.re - 1) * Real.sqrt t) * (Real.log t * Real.log t) := by ring
      _ ≤ C * t ^ (-1 - 2 * δ) * (Real.log t * (t ^ δ / δ)) := by gcongr
      _ = (C / δ) * ((t ^ (-1 - 2 * δ) * t ^ δ) * Real.log t) := by ring
      _ = (C / δ) * (t ^ (-1 - δ) * Real.log t) := by
          rw [← Real.rpow_add ht_pos, show (-1 - 2 * δ) + δ = -1 - δ by ring]
  have hbound_int : Integrable bound (volume.restrict (Ioi (2 : ℝ))) :=
    ((TauCeti.integrableOn_rpow_mul_log hδ).mono_set
      (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))).const_mul (C / δ)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (2 : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t) s _
    have ht_pos : 0 < t := by linarith
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hd_exp : HasDerivAt (fun w : ℂ ↦ -w - 1) (-1) s :=
      (hasDerivAt_id s).neg.sub_const 1
    have hd_cpow := hd_exp.const_cpow (Or.inl ht_c)
    have hd_mul := hd_cpow.mul_const ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)
    refine hd_mul.congr_deriv ?_
    dsimp only [F']
    rw [← Complex.ofReal_log ht_pos.le]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

/-- Differentiability of the remainder-integral term in `primeZetaCont` on the entire half-plane
$\mathrm{Re}(s) > \tfrac{1}{2}$ under `RiemannHypothesis`. -/
lemma differentiableOn_remainder_integral_of_rh (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ s * ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
      {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s hs
  exact ((hasDerivAt_id s).mul (hasDerivAt_remainder_integral_of_rh hRH
    hs)).differentiableAt.differentiableWithinAt

/-- **Holomorphicity part of Theorem 1**: under `RiemannHypothesis`, `primeZetaCont` is complex
differentiable (holomorphic) on the slit half-plane
`slitHalfPlane = {s : ℂ | 1 / 2 < s.re ∧ (s.im ≠ 0 ∨ 1 < s.re)}`. -/
theorem differentiableOn_primeZetaCont_of_rh (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ primeZetaCont slitHalfPlane := by
  intro s hs
  have hs_re : (1 / 2 : ℝ) < s.re := hs.1
  have hd_sum : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℂ) ^ (-w)) s := by
    refine DifferentiableAt.fun_sum fun p hp ↦ ?_
    have hp_pos : 0 < p := (Nat.mem_primesLE.mp hp).2.pos
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    exact ((hasDerivAt_id s).neg.const_cpow (Or.inl hp_c)).differentiableAt
  have hd_e1 : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.expIntegralE1 ((w - 1) * (Real.log 2 : ℂ))) s := by
    have hz_slit := mul_log_mem_slitPlane_of_mem_slitHalfPlane hs one_lt_two
    have hd_arg : HasDerivAt (fun w : ℂ ↦ (w - 1) * (Real.log 2 : ℂ)) (Real.log 2 : ℂ) s := by
      simpa using ((hasDerivAt_id s).sub_const 1).mul_const (Real.log 2 : ℂ)
    exact ((Complex.hasDerivAt_expIntegralE1 hz_slit).comp s hd_arg).differentiableAt
  have hd_bd : DifferentiableAt ℂ (fun w : ℂ ↦
      ((primeCountingStd 2 - Real.pvLogIntegral 2 : ℝ) : ℂ) * (2 : ℂ) ^ (-w)) s := by
    refine DifferentiableAt.const_mul ?_ _
    exact ((hasDerivAt_id s).neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).differentiableAt
  have hd_int : DifferentiableAt ℂ
      (fun w : ℂ ↦ w * ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-w - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) s :=
    ((hasDerivAt_id s).mul (hasDerivAt_remainder_integral_of_rh hRH hs_re)).differentiableAt
  have heq : primeZetaCont = fun w : ℂ ↦
      (∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℂ) ^ (-w)) +
        Complex.expIntegralE1 ((w - 1) * (Real.log 2 : ℂ)) -
        ((primeCountingStd 2 - Real.pvLogIntegral 2 : ℝ) : ℂ) * (2 : ℂ) ^ (-w) +
        w * ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-w - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ) := by
    ext w
    simp [primeZetaCont_apply, primeZetaContAt_apply]
  rw [heq]
  exact (((hd_sum.add hd_e1).sub hd_bd).add hd_int).differentiableWithinAt

/-- **Uniqueness of the analytic continuation**: under `RiemannHypothesis`, any function holomorphic
on `slitHalfPlane` that agrees with `PaperLib.Complex.primeZeta` on $\{s \mid 1 < \mathrm{Re}(s)\}$
equals `primeZetaCont` everywhere on `slitHalfPlane`. -/
theorem eqOn_primeZetaCont_of_rh (hRH : RiemannHypothesis) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g slitHalfPlane)
    (hagree : ∀ s : ℂ, 1 < s.re → g s = PaperLib.Complex.primeZeta s) :
    EqOn g primeZetaCont slitHalfPlane := by
  have hg_an : AnalyticOnNhd ℂ g slitHalfPlane := hg.analyticOnNhd isOpen_slitHalfPlane
  have hp_an : AnalyticOnNhd ℂ primeZetaCont slitHalfPlane :=
    (differentiableOn_primeZetaCont_of_rh hRH).analyticOnNhd isOpen_slitHalfPlane
  have h2_mem : (2 : ℂ) ∈ slitHalfPlane := by simp; norm_num
  have hev : g =ᶠ[𝓝 (2 : ℂ)] primeZetaCont := by
    have h_open : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_in : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
    filter_upwards [h_open.mem_nhds h2_in] with s (hs : 1 < s.re)
    rw [hagree s hs, primeZetaCont_eq_primeZeta_of_one_lt_re hs]
  exact hg_an.eqOn_of_preconnected_of_eventuallyEq hp_an isPreconnected_slitHalfPlane h2_mem hev

/-! ### Asymptotics (Eq (11), (12), (14), (15)) and Theorem 1 Limit under RH -/

/-- **Eq (11) for `primeCountingAvg`**: under `RiemannHypothesis`,
$\pi_{\mathrm{avg}}(x) - \mathrm{li}(x) = O(\sqrt{x} \log x)$ as $x \to \infty$. -/
theorem isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ primeCountingAvg x - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x := by
  obtain ⟨C, hC_pos, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
  set K : ℝ := C + 1 / (2 * Real.sqrt 2 * Real.log 2)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hdiff := abs_primeCountingAvg_sub_primeCountingStd_le x
  have hstd := hbd x hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_ge : Real.sqrt 2 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hprod_ge : Real.sqrt 2 * Real.log 2 ≤ Real.sqrt x * Real.log x :=
    mul_le_mul hsqrt_ge hlog_ge hlog2_pos.le (Real.sqrt_nonneg _)
  have hhalf : (1 / 2 : ℝ) ≤ (1 / (2 * Real.sqrt 2 * Real.log 2)) * (Real.sqrt x * Real.log x) := by
    calc (1 / 2 : ℝ) = (1 / (2 * Real.sqrt 2 * Real.log 2)) * (Real.sqrt 2 * Real.log 2) := by
          field_simp [hlog2_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      _ ≤ (1 / (2 * Real.sqrt 2 * Real.log 2)) * (Real.sqrt x * Real.log x) := by gcongr
  have htri : |primeCountingAvg x - Real.pvLogIntegral x| ≤
      |primeCountingAvg x - primeCountingStd x| + |primeCountingStd x - Real.pvLogIntegral x| := by
    have hid : primeCountingAvg x - Real.pvLogIntegral x =
        (primeCountingAvg x - primeCountingStd x) +
          (primeCountingStd x - Real.pvLogIntegral x) := by
      ring
    rw [hid]
    exact abs_add_le _ _
  have hfl : (⌊x⌋₊.primeCounting : ℝ) = primeCountingStd x := by simp [primeCountingStd_apply]
  rw [hfl] at hstd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith)))]
  calc |primeCountingAvg x - Real.pvLogIntegral x|
      ≤ 1 / 2 + C * Real.sqrt x * Real.log x := htri.trans (add_le_add hdiff hstd)
    _ ≤ (1 / (2 * Real.sqrt 2 * Real.log 2)) * (Real.sqrt x * Real.log x) +
          C * (Real.sqrt x * Real.log x) := by
        linarith
    _ = K * (Real.sqrt x * Real.log x) := by dsimp only [K]; ring

private lemma integral_Ioi_rpow_mul_log_eq {η x : ℝ} (hη : 0 < η) (hx : 2 ≤ x) :
    ∫ t in Ioi x, t ^ (-1 - η) * Real.log t =
      (x ^ (-η) / η) * (Real.log x + 1 / η) := by
  let G : ℝ → ℝ := fun u ↦ -(u ^ (-η) / η) * (Real.log u + 1 / η)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) * Real.log t) (Ioi x) :=
    (TauCeti.integrableOn_rpow_mul_log hη).mono_set (Ioi_subset_Ioi (by linarith : (1 : ℝ) ≤ x))
  have hderiv : ∀ y : ℝ, x ≤ y → ∀ t ∈ uIcc x y, HasDerivAt G (t ^ (-1 - η) * Real.log t) t := by
    intro y hy t ht
    rw [uIcc_of_le hy] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(u ^ (-η) / η)) (t ^ (-η - 1)) t := by
      have hd_p := (Real.hasDerivAt_rpow_const (p := -η) (x := t) (Or.inl ht_pos.ne')).div_const η
      refine hd_p.fun_neg.congr_deriv ?_
      field_simp [hη.ne']
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log u + 1 / η) t⁻¹ t :=
      (Real.hasDerivAt_log ht_pos.ne').add_const (1 / η)
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow_mul : t ^ (-η) * t⁻¹ = t ^ (-η - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos, sub_eq_add_neg]
    have hpow_eq : t ^ (-η - 1) = t ^ (-1 - η) := by ring_nf
    calc t ^ (-η - 1) * (Real.log t + 1 / η) + -(t ^ (-η) / η) * t⁻¹
        = t ^ (-η - 1) * Real.log t + t ^ (-η - 1) / η - (t ^ (-η) * t⁻¹) / η := by ring
      _ = t ^ (-η - 1) * Real.log t := by rw [hpow_mul]; ring
      _ = t ^ (-1 - η) * Real.log t := by rw [hpow_eq]
  have h_ev : (fun y : ℝ ↦ ∫ t in x..y, t ^ (-1 - η) * Real.log t) =ᶠ[atTop]
      fun y : ℝ ↦ G y - G x := by
    filter_upwards [eventually_ge_atTop x] with y hy
    have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 - η) * Real.log t) volume x y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
        (hint.mono_set Ioc_subset_Ioi_self)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv y hy) hi
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun y : ℝ ↦ (2 / η ^ 2) * y ^ (-(η / 2)) + (1 / η ^ 2) * y ^ (-η)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hy_pos : 0 < y := by linarith
      have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
      have hlog_le : Real.log y ≤ y ^ (η / 2) / (η / 2) :=
        Real.log_le_rpow_div hy_pos.le (half_pos hη)
      have hpow_nn : 0 ≤ y ^ (-η) := Real.rpow_nonneg hy_pos.le _
      have hfac : y ^ (-η) * (y ^ (η / 2) / (η / 2)) = (2 / η) * y ^ (-(η / 2)) := by
        have hm : y ^ (-η) * y ^ (η / 2) = y ^ (-(η / 2)) := by
          rw [← Real.rpow_add hy_pos]
          congr 1
          ring
        calc y ^ (-η) * (y ^ (η / 2) / (η / 2))
            = (2 / η) * (y ^ (-η) * y ^ (η / 2)) := by ring
          _ = (2 / η) * y ^ (-(η / 2)) := by rw [hm]
      rw [Real.norm_eq_abs]
      dsimp only [G]
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hpow_nn hη.le),
        abs_of_nonneg (add_nonneg hlog_nn (div_nonneg zero_le_one hη.le))]
      calc (y ^ (-η) / η) * (Real.log y + 1 / η)
          ≤ (y ^ (-η) / η) * (y ^ (η / 2) / (η / 2) + 1 / η) := by gcongr
        _ = (1 / η) * (y ^ (-η) * (y ^ (η / 2) / (η / 2))) + (1 / η ^ 2) * y ^ (-η) := by ring
        _ = (2 / η ^ 2) * y ^ (-(η / 2)) + (1 / η ^ 2) * y ^ (-η) := by rw [hfac]; ring
    · have h1 : Tendsto (fun y : ℝ ↦ y ^ (-(η / 2))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (half_pos hη)
      have h2 : Tendsto (fun y : ℝ ↦ y ^ (-η)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hη
      simpa only [mul_zero, add_zero] using
        (h1.const_mul (2 / η ^ 2)).add (h2.const_mul (1 / η ^ 2))
  have h_lhs := MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hint tendsto_id
  have h_rhs : Tendsto (fun y : ℝ ↦ G y - G x) atTop (𝓝 (-G x)) := by
    simpa using hG_lim.sub tendsto_const_nhds
  have heq := tendsto_nhds_unique (h_lhs.congr' h_ev) h_rhs
  dsimp only [G] at heq
  linarith

/-- **Eq (12) asymptotic integral estimate**: under `RiemannHypothesis`, for every
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > \tfrac{1}{2}$,
$$s \int_x^\infty t^{-s-1}(\pi(t) - \mathrm{li}(t))\,dt =
  O\!\left(x^{1/2 - \mathrm{Re}(s)} \log x\right)$$
as $x \to \infty$. -/
theorem isBigO_remainder_integral_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    (fun x : ℝ ↦ s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x := by
  obtain ⟨C, hC_pos, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
  set η : ℝ := s.re - 1 / 2
  have hη : 0 < η := sub_pos.mpr hs
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := ‖s‖ * C * (1 / η + 1 / (η ^ 2 * Real.log 2))
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C * (t ^ (-1 - η) * Real.log t)) (Ioi x) :=
    ((TauCeti.integrableOn_rpow_mul_log hη).mono_set
      (Ioi_subset_Ioi (by linarith : (1 : ℝ) ≤ x))).const_mul C
  have hint_rem := integrableOn_Ioi_remainder_of_rh hRH hs hx
  have hmono :
      ‖∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)‖ ≤
        ∫ t in Ioi x, C * (t ^ (-1 - η) * Real.log t) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint_rem.norm hint_dom measurableSet_Ioi fun t (ht : x < t) ↦ ?_
    have ht2 : 2 ≤ t := hx.trans ht.le
    have ht_pos : 0 < t := by linarith
    have hfl : (⌊t⌋₊.primeCounting : ℝ) = primeCountingStd t := by simp [primeCountingStd_apply]
    have hrem := hbd t ht2
    rw [hfl] at hrem
    have hexp : t ^ (-s.re - 1) * Real.sqrt t = t ^ (-1 - η) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
      congr 1
      dsimp only [η]
      ring
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, neg_re, one_re,
      Complex.norm_real, Real.norm_eq_abs]
    calc t ^ (-s.re - 1) * |primeCountingStd t - Real.pvLogIntegral t|
        ≤ t ^ (-s.re - 1) * (C * Real.sqrt t * Real.log t) :=
          mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg ht_pos.le _)
      _ = C * ((t ^ (-s.re - 1) * Real.sqrt t) * Real.log t) := by ring
      _ = C * (t ^ (-1 - η) * Real.log t) := by rw [hexp]
  have heval :
      ∫ t in Ioi x, C * (t ^ (-1 - η) * Real.log t) =
        C * ((x ^ (-η) / η) * (Real.log x + 1 / η)) := by
    rw [integral_const_mul, integral_Ioi_rpow_mul_log_eq hη hx]
  have h_log_bd : Real.log x + 1 / η ≤ (1 + 1 / (η * Real.log 2)) * Real.log x := by
    have h1 : 1 / η ≤ (1 / (η * Real.log 2)) * Real.log x := by
      calc 1 / η = (1 / (η * Real.log 2)) * Real.log 2 := by
            field_simp [hη.ne', hlog2_pos.ne']
        _ ≤ (1 / (η * Real.log 2)) * Real.log x := by gcongr
    linarith
  have hη_neg : -η = (1 / 2 : ℝ) - s.re := by dsimp only [η]; ring
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
    (Real.log_nonneg (by linarith)))]
  calc ‖s‖ * ‖∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)‖
      ≤ ‖s‖ * (C * ((x ^ (-η) / η) * (Real.log x + 1 / η))) :=
        mul_le_mul_of_nonneg_left (hmono.trans_eq heval) (norm_nonneg _)
    _ ≤ ‖s‖ * (C * ((x ^ (-η) / η) * ((1 + 1 / (η * Real.log 2)) * Real.log x))) := by
        gcongr
    _ = K * (x ^ ((1 / 2 : ℝ) - s.re) * Real.log x) := by
        rw [hη_neg]
        dsimp only [K]
        field_simp [hη.ne', hlog2_pos.ne']

/-- **Eq (14) for `primeCountingStd`**: under `RiemannHypothesis`,
$$\frac{\pi(x) - \mathrm{li}(x)}{x^s} = O\!\left(x^{1/2 - \mathrm{Re}(s)} \log x\right)$$
as $x \to \infty$. -/
theorem isBigO_boundary_std_of_rh (hRH : RiemannHypothesis) (s : ℂ) :
    (fun x : ℝ ↦ ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x := by
  obtain ⟨C, _, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hfl : (⌊x⌋₊.primeCounting : ℝ) = primeCountingStd x := by simp [primeCountingStd_apply]
  have hrem := hbd x hx
  rw [hfl] at hrem
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, neg_re,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
      (Real.log_nonneg (by linarith)))]
  have hexp : Real.sqrt x * x ^ (-s.re) = x ^ ((1 / 2 : ℝ) - s.re) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, sub_eq_add_neg]
  calc |primeCountingStd x - Real.pvLogIntegral x| * x ^ (-s.re)
      ≤ (C * Real.sqrt x * Real.log x) * x ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hrem (Real.rpow_nonneg hx_pos.le _)
    _ = C * ((Real.sqrt x * x ^ (-s.re)) * Real.log x) := by ring
    _ = C * (x ^ ((1 / 2 : ℝ) - s.re) * Real.log x) := by rw [hexp]

/-- **Eq (14) for `primeCountingAvg`**: under `RiemannHypothesis`,
$$\frac{\pi_{\mathrm{avg}}(x) - \mathrm{li}(x)}{x^s} =
  O\!\left(x^{1/2 - \mathrm{Re}(s)} \log x\right)$$
as $x \to \infty$. -/
theorem isBigO_boundary_avg_of_rh (hRH : RiemannHypothesis) (s : ℂ) :
    (fun x : ℝ ↦ ((primeCountingAvg x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s))
        =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x := by
  have h_avg := isBigO_primeCountingAvg_sub_pvLogIntegral_of_rh hRH
  obtain ⟨C, _, hbd⟩ := h_avg.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hbd
  obtain ⟨M, hM⟩ := hbd
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 2 M)] with x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxM : M ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have h1 := hM x hxM
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith)))] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, neg_re,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
      (Real.log_nonneg (by linarith)))]
  have hexp : Real.sqrt x * x ^ (-s.re) = x ^ ((1 / 2 : ℝ) - s.re) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, sub_eq_add_neg]
  calc |primeCountingAvg x - Real.pvLogIntegral x| * x ^ (-s.re)
      ≤ (C * (Real.sqrt x * Real.log x)) * x ^ (-s.re) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _)
    _ = C * ((Real.sqrt x * x ^ (-s.re)) * Real.log x) := by ring
    _ = C * (x ^ ((1 / 2 : ℝ) - s.re) * Real.log x) := by rw [hexp]

/-- **Eq (12) & Eq (15) convergence-rate estimate**: under `RiemannHypothesis`, for every
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > \tfrac{1}{2}$ and $s \ne 1$,
$$\sum_{p \le x} p^{-s} + E_1((s - 1)\log x) - P_{\mathrm{cont}}(s) =
  O\!\left(x^{1/2 - \mathrm{Re}(s)} \log x\right) \qquad (x \to \infty).$$ -/
theorem isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh (hRH : RiemannHypothesis)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) - primeZetaCont s) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x := by
  have h_rem := isBigO_remainder_integral_of_rh hRH hs
  have h_bd := isBigO_boundary_std_of_rh hRH s
  have h_comb := h_bd.sub h_rem
  refine h_comb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have heq := primeZetaContAt_eq_primeZetaCont_of_rh hRH hs hs1 hx
  rw [← heq, primeZetaContAt_apply]
  ring

/-- Vanishing of $x^{1/2 - \mathrm{Re}(s)} \log x$ as $x \to \infty$ when $\mathrm{Re}(s) >
\tfrac{1}{2}$. -/
private lemma tendsto_rpow_half_sub_re_mul_log {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x) atTop (𝓝 0) := by
  set η : ℝ := s.re - 1 / 2
  have hη : 0 < η := sub_pos.mpr hs
  rw [show (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x) =
      fun x : ℝ ↦ x ^ (-η) * Real.log x by ext x; dsimp only [η]; ring_nf]
  refine squeeze_zero' (g := fun x : ℝ ↦ (2 / η) * x ^ (-(η / 2))) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog := Real.log_le_rpow_div hx_pos.le (half_pos hη)
    have hpow : x ^ (-η) * (x ^ (η / 2) / (η / 2)) = (2 / η) * x ^ (-(η / 2)) := by
      have hm : x ^ (-η) * x ^ (η / 2) = x ^ (-(η / 2)) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        ring
      calc x ^ (-η) * (x ^ (η / 2) / (η / 2))
          = (2 / η) * (x ^ (-η) * x ^ (η / 2)) := by rw [div_div_eq_mul_div]; ring
        _ = (2 / η) * x ^ (-(η / 2)) := by rw [hm]
    calc x ^ (-η) * Real.log x
        ≤ x ^ (-η) * (x ^ (η / 2) / (η / 2)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx_pos.le _)
      _ = (2 / η) * x ^ (-(η / 2)) := hpow
  · have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(η / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (half_pos hη)
    simpa using h1.const_mul (2 / η)

/-- **Eq (15) limit with the boundary term retained**: under `RiemannHypothesis`, for every
$\mathrm{Re}(s) > \tfrac{1}{2}$ with $s \ne 1$,
$$\lim_{x \to \infty} \left\{\sum_{p \le x} p^{-s} + E_1((s - 1)\log x)
  - \frac{\pi(x) - \mathrm{li}(x)}{x^s}\right\} = P_{\mathrm{cont}}(s).$$ -/
theorem tendsto_primeZetaCont_with_boundary_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
        ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s))
      atTop (𝓝 (primeZetaCont s)) := by
  have h_rem := isBigO_remainder_integral_of_rh hRH hs
  have h_zero : Tendsto (fun x : ℝ ↦
      -s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h_neg := h_rem.neg_left.trans_tendsto (tendsto_rpow_half_sub_re_mul_log hs)
    simpa [neg_mul] using h_neg
  have h_ev : (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
      Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) -
      ((primeCountingStd x - Real.pvLogIntegral x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) =ᶠ[atTop]
      fun x : ℝ ↦ primeZetaCont s +
        (-s * ∫ t in Ioi x, (t : ℂ) ^ (-s - 1) *
          ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have heq := primeZetaContAt_eq_primeZetaCont_of_rh hRH hs hs1 hx
    rw [← heq, primeZetaContAt_apply]
    ring
  refine Tendsto.congr' h_ev.symm ?_
  simpa using (tendsto_const_nhds (x := primeZetaCont s)).add h_zero

/-- **Theorem 1 / Eq (3)**: under `RiemannHypothesis`, for every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > \tfrac{1}{2}$ and $s \ne 1$,
$$\lim_{x \to \infty} \left\{\sum_{p \le x} p^{-s} + E_1((s - 1)\log x)\right\} =
  P_{\mathrm{cont}}(s).$$ -/
theorem tendsto_primeZetaCont_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
        Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)))
      atTop (𝓝 (primeZetaCont s)) := by
  have h_rate := isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh hRH hs hs1
  have h_zero := h_rate.trans_tendsto (tendsto_rpow_half_sub_re_mul_log hs)
  have h_ev : (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
      Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ))) =ᶠ[atTop]
      fun x : ℝ ↦ primeZetaCont s +
        ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
          Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) - primeZetaCont s) :=
    Eventually.of_forall fun x ↦ by ring
  refine Tendsto.congr' h_ev.symm ?_
  simpa using (tendsto_const_nhds (x := primeZetaCont s)).add h_zero

end Papers.arxiv_2603_25076
