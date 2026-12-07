module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.Fourier.AnalyticSublevel
import PaperLib.Analysis.Fourier.LacunaryLevelSet
import Papers.arxiv_2608_27326.CrystalFloquet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $C^1$ and $C^{1+\alpha}$ Van der Corput Estimates, Dispersive Corollaries, and Nonflatness

Formalization of Section 4 (`CCrystals.tex:879-997`) and Theorems 1.6(i)–(ii) of
Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_27326.c1_vanDerCorput` & `c1_vanDerCorput_of_contDiff`: Theorem 4.1.
- `Papers.arxiv_2608_27326.counterexample_lacunary_dispersive_zero` &
  `lacunaryCrystal_dispersive`: Corollary 4.2 / Theorem 1.6(i).
- `Papers.arxiv_2608_27326.holderSeminormOn`, `holderNormOn`, `c1AlphaNormOn`: Hölder norms.
- `Papers.arxiv_2608_27326.counterexample_c1Alpha_vanDerCorput_homogeneous` &
  `c1Alpha_vanDerCorput`: Theorem 4.3 (literal counterexample + repaired bound).
- `Papers.arxiv_2608_27326.poly_oscIntegral_of_periodic_analytic`,
  `poly_dispersion_of_analytic_floquet`, `poly_dispersion_of_locallyFinite`,
  `poly_dispersion_of_hasExpDecay`: Corollaries 4.4–4.5 / Theorem 1.6(ii).
- `Papers.arxiv_2608_27326.IsDeltaNonflat`, `frostman_of_isDeltaNonflat`,
  `flatExpDeriv`, `flatExpPhase`, `dimH_graph_eq_one_of_isDeltaNonflat`: §4.2 comparisons.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

namespace Papers.arxiv_2608_27326

/-! ### 1. Hölder norms, nonflatness, and Section 4.2 example definitions -/

/-- The $\alpha$-Hölder seminorm of `f : ℝ → E` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
def holderSeminormOn {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : ℝ → E) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
    x ≠ y ∧ r = ‖f x - f y‖ / |x - y| ^ α}

/-- Definitional unfolding of `holderSeminormOn`. -/
theorem holderSeminormOn_def {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : ℝ → E) :
    holderSeminormOn α f = sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      x ≠ y ∧ r = ‖f x - f y‖ / |x - y| ^ α} := by
  rw [holderSeminormOn]

/-- The $\alpha$-Hölder norm `‖f‖_{C^α([0,1])}` as `sup_{[0,1]} ‖f‖ + [f]_{C^α([0,1])}`. -/
@[nolint defsWithUnderscore]
def holderNormOn {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' Set.Icc (0 : ℝ) 1) + holderSeminormOn α f

/-- Definitional unfolding of `holderNormOn`. -/
theorem holderNormOn_def {E : Type*} [NormedAddCommGroup E] (α : ℝ) (f : ℝ → E) :
    holderNormOn α f =
      sSup ((fun x ↦ ‖f x‖) '' Set.Icc (0 : ℝ) 1) + holderSeminormOn α f := by
  rw [holderNormOn]

/-- The $C^{1+\alpha}([0,1])$ norm `sup_{[0,1]} |h| + ‖h'‖_{C^α([0,1])}`. -/
@[nolint defsWithUnderscore]
def c1AlphaNormOn (α : ℝ) (h h' : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) + holderNormOn α h'

/-- Definitional unfolding of `c1AlphaNormOn`. -/
theorem c1AlphaNormOn_def (α : ℝ) (h h' : ℝ → ℝ) :
    c1AlphaNormOn α h h' = sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) + holderNormOn α h' := by
  rw [c1AlphaNormOn]

/-- Algom–Chang–Wu–Wu $\delta$-nonflatness of `f : ℝ → ℝ` on a subset `J ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
def IsDeltaNonflat (δ : ℝ) (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A ⊆ J, Bornology.IsBounded A →
    Metric.diam (f '' A) < (2 : ℝ) ^ (-(n : ℤ)) →
      ∃ (I : Finset ℝ), (I.card : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) ∧
        A ⊆ ⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))

/-- Definitional unfolding of `IsDeltaNonflat`. -/
theorem isDeltaNonflat_def (δ : ℝ) (f : ℝ → ℝ) (J : Set ℝ) :
    IsDeltaNonflat δ f J =
      (∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A ⊆ J, Bornology.IsBounded A →
        Metric.diam (f '' A) < (2 : ℝ) ^ (-(n : ℤ)) →
          ∃ (I : Finset ℝ), (I.card : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) ∧
            A ⊆ ⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) := by
  rw [IsDeltaNonflat]

/-- Equivalence characterization of `IsDeltaNonflat`. -/
@[simp] theorem isDeltaNonflat_iff (δ : ℝ) (f : ℝ → ℝ) (J : Set ℝ) :
    IsDeltaNonflat δ f J ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A ⊆ J, Bornology.IsBounded A →
        Metric.diam (f '' A) < (2 : ℝ) ^ (-(n : ℤ)) →
          ∃ (I : Finset ℝ), (I.card : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) ∧
            A ⊆ ⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ))) := by
  rw [IsDeltaNonflat]

/-- Smooth flat-at-zero bump derivative `f(x) = exp(-1/x^2)` for `x > 0`, `0` for `x ≤ 0`. -/
@[nolint defsWithUnderscore]
def flatExpDeriv (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.exp (-(x ^ 2)⁻¹)

/-- Definitional unfolding of `flatExpDeriv`. -/
theorem flatExpDeriv_def :
    flatExpDeriv = fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else Real.exp (-(x ^ 2)⁻¹) := by
  funext x; rw [flatExpDeriv]

/-- Evaluation of `flatExpDeriv` for `x ≤ 0`. -/
@[simp] theorem flatExpDeriv_of_nonpos {x : ℝ} (hx : x ≤ 0) : flatExpDeriv x = 0 := by
  rw [flatExpDeriv]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `flatExpDeriv` for `0 < x`. -/
@[simp] theorem flatExpDeriv_of_pos {x : ℝ} (hx : 0 < x) :
    flatExpDeriv x = Real.exp (-(x ^ 2)⁻¹) := by
  rw [flatExpDeriv]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Antiderivative phase `h(θ) = ∫_0^θ flatExpDeriv x dx` from Section 4.2 Example (ii). -/
@[nolint defsWithUnderscore]
def flatExpPhase (θ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..θ, flatExpDeriv x

/-- Pointwise evaluation of `flatExpPhase`. -/
@[simp] theorem flatExpPhase_apply (θ : ℝ) :
    flatExpPhase θ = ∫ x in (0 : ℝ)..θ, flatExpDeriv x := by
  rw [flatExpPhase]

/-- Function-level unfolding of `flatExpPhase`. -/
theorem flatExpPhase_def : flatExpPhase = fun θ : ℝ ↦ ∫ x in (0 : ℝ)..θ, flatExpDeriv x :=
  funext flatExpPhase_apply

/-! ### 2. Unified dyadic oscillatory bound and Theorem 4.1 (`thm:c1vandercorput`) -/

private lemma two_pow_mul_zpow (n : ℕ) : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

private lemma dyadic_step_mem_Icc (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (by positivity)).trans_eq (two_pow_mul_zpow n)⟩

private lemma norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal]

private lemma intervalIntegral_sum_dyadic (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) :
    ∫ θ in (0 : ℝ)..1, f θ = ∑ k ∈ Finset.range (2 ^ n), ∫ θ in
      ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))..(((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))), f θ := by
  let δ : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hpart : ∀ N ≤ 2 ^ n,
      ∑ k ∈ Finset.range N, ∫ θ in ((k : ℝ) * δ)..(((k + 1 : ℕ) : ℝ) * δ), f θ =
        ∫ θ in (0 : ℝ)..((N : ℝ) * δ), f θ := by
    intro N hN; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt hN),
        intervalIntegral.integral_add_adjacent_intervals]
      · exact hf.mono_set (Set.uIcc_subset_uIcc (by simp)
          (Set.Icc_subset_uIcc (dyadic_step_mem_Icc n N (Nat.le_of_lt hN))))
      · exact hf.mono_set (Set.uIcc_subset_uIcc
          (Set.Icc_subset_uIcc (dyadic_step_mem_Icc n N (Nat.le_of_lt hN)))
          (Set.Icc_subset_uIcc (dyadic_step_mem_Icc n (N + 1) hN)))
  rw [hpart (2 ^ n) le_rfl, two_pow_mul_zpow n]

/-- Unified dyadic oscillatory integral bound underlying Theorems 4.1 and 4.3. -/
theorem oscIntegral_dyadic_bound {h h' : ℝ → ℝ} {χ : ℝ → ℂ}
    (hh : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Set.Icc 0 1) θ)
    (hχ_cont : ContinuousOn χ (Set.Icc 0 1))
    {Cχ ωχ ωh' : ℝ} (hCχ : 0 ≤ Cχ) (_ : 0 ≤ ωχ) (hωh'_nn : 0 ≤ ωh')
    (hχ_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖χ θ‖ ≤ Cχ) (n : ℕ)
    (hωχ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| ≤ (2 : ℝ) ^ (-(n : ℤ)) → ‖χ x - χ y‖ ≤ ωχ)
    (hωh' : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| ≤ (2 : ℝ) ^ (-(n : ℤ)) → |h' x - h' y| ≤ ωh')
    {ξ : ℝ} (hξ : ξ ≠ 0) (m : ℝ) :
    let δ : ℝ := (2 : ℝ) ^ (-(n : ℤ))
    let σ : ℝ := (Real.pi * |ξ| * δ)⁻¹
    let r : ℝ := ωh' + Real.sqrt σ
    ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖ ≤
      ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') + Cχ * Real.sqrt σ +
        Cχ * volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - r) (m / ξ + r)) := by
  intro δ σ r
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := fun θ hθ ↦ (hh θ hθ).continuousWithinAt
  let f : ℝ → ℂ := fun θ ↦
    Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (Complex.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
      Complex.continuous_ofReal.comp_continuousOn <|
        (continuousOn_const.mul hh_cont).sub (continuousOn_const.mul continuousOn_id)).mul hχ_cont
  have hf_int : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable_of_Icc zero_le_one
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) * δ
  have hx_mem : ∀ k ∈ Finset.range (2 ^ n), x k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    dyadic_step_mem_Icc n k (Finset.mem_range.mp hk).le
  have hsub_mem : ∀ k ∈ Finset.range (2 ^ n), ∀ u ∈ Set.Icc (0 : ℝ) 1,
      x k + δ * u ∈ Set.Icc (0 : ℝ) 1 := fun k hk u hu ↦
    ⟨by have := (hx_mem k hk).1; nlinarith [hu.1],
     by have := (dyadic_step_mem_Icc n (k + 1) (Finset.mem_range.mp hk)).2
        have : δ * u ≤ δ := mul_le_of_le_one_right hδ_pos.le hu.2
        linarith [show ((k + 1 : ℕ) : ℝ) * δ = x k + δ by push_cast [x]; ring]⟩
  let E_lin : ℕ → ℝ → ℂ := fun k u ↦
    Complex.exp (2 * Real.pi * Complex.I * ((δ * (ξ * h' (x k) - m) * u : ℝ) : ℂ))
  have hpiece : ∀ k ∈ Finset.range (2 ^ n),
      ‖∫ θ in (x k)..(((k + 1 : ℕ) : ℝ) * δ), f θ‖ ≤ δ * (ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') +
        Cχ * ‖∫ u in (0 : ℝ)..1, E_lin k u‖) := by
    intro k hk
    have hresc := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := f) δ
      (x k)
    rw [mul_zero, zero_add, mul_one, show δ + x k = ((k + 1 : ℕ) : ℝ) * δ by
      push_cast [x]; ring] at hresc
    rw [← hresc, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
    let c₀ : ℂ :=
      χ (x k) * Complex.exp (2 * Real.pi * Complex.I * ((ξ * h (x k) - m * x k : ℝ) : ℂ))
    have hc₀_norm : ‖c₀‖ ≤ Cχ := by
      rw [norm_mul, norm_exp_two_pi_I_mul, mul_one]; exact hχ_bdd (x k) (hx_mem k hk)
    let diff : ℝ → ℂ := fun u ↦ f (δ * u + x k) - c₀ * E_lin k u
    have hdiff_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖diff u‖ ≤ ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') := by
      intro u hu
      have hθ_mem := hsub_mem k hk u hu
      have hδu : δ * u ≤ δ := mul_le_of_le_one_right hδ_pos.le hu.2
      have hχ_err := hωχ (x k + δ * u) hθ_mem (x k) (hx_mem k hk) (by
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hδ_pos.le hu.1)]; exact hδu)
      have hI_sub : Set.Icc (x k) (x k + δ * u) ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.Icc_subset_Icc (hx_mem k hk).1 hθ_mem.2
      have hmvt := (convex_Icc (x k) (x k + δ * u)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t ↦ h t - h' (x k) * t) (f' := fun t ↦ h' t - h' (x k) * 1)
        (fun t ht ↦ ((hh t (hI_sub ht)).sub
          ((hasDerivWithinAt_id t (Set.Icc 0 1)).const_mul (h' (x k)))).mono hI_sub)
        (fun t ht ↦ by
          rw [mul_one, Real.norm_eq_abs]
          exact hωh' t (hI_sub ht) (x k) (hx_mem k hk) (by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]))
        (Set.left_mem_Icc.mpr (by nlinarith [hu.1, hδ_pos]))
        (Set.right_mem_Icc.mpr (by nlinarith [hu.1, hδ_pos]))
      have hlin_err : |h (x k + δ * u) - h (x k) - h' (x k) * (δ * u)| ≤ ωh' * δ := by
        rw [← Real.norm_eq_abs, show h (x k + δ * u) - h (x k) - h' (x k) * (δ * u) =
          (h (x k + δ * u) - h' (x k) * (x k + δ * u)) - (h (x k) - h' (x k) * x k) by ring]
        exact hmvt.trans (mul_le_mul_of_nonneg_left (by
          rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hδ_pos.le hu.1)]
          exact hδu) hωh'_nn)
      let E_err : ℂ := Complex.exp (2 * Real.pi * Complex.I *
        ((ξ * (h (x k + δ * u) - h (x k) - h' (x k) * (δ * u)) : ℝ) : ℂ))
      have hE_prod : Complex.exp (2 * Real.pi * Complex.I * ((ξ * h (x k) - m * x k : ℝ) : ℂ)) *
          E_err * E_lin k u = Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * h (x k + δ * u) - m * (x k + δ * u) : ℝ) : ℂ)) := by
        dsimp only [E_err, E_lin]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast
        ring
      have hE_err_norm : ‖E_err - 1‖ ≤ 2 * Real.pi * |ξ| * δ * ωh' := by
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi *
          (ξ * (h (x k + δ * u) - h (x k) - h' (x k) * (δ * u))))).trans_eq' ?_ |>.trans ?_
        · congr 2; dsimp only [E_err]; congr 1; push_cast; ring
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_pos Real.pi_pos]
          calc 2 * Real.pi * (|ξ| * |h (x k + δ * u) - h (x k) - h' (x k) * (δ * u)|)
              ≤ 2 * Real.pi * (|ξ| * (ωh' * δ)) := by gcongr
            _ = 2 * Real.pi * |ξ| * δ * ωh' := by ring
      rw [show diff u = (χ (x k + δ * u) - χ (x k)) * Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * h (x k + δ * u) - m * (x k + δ * u) : ℝ) : ℂ)) +
          c₀ * (E_err - 1) * E_lin k u by
        dsimp only [diff, f, c₀]; rw [add_comm (δ * u) (x k), ← hE_prod]; ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_exp_two_pi_I_mul, mul_one]; exact hχ_err
      · rw [norm_mul, norm_mul, norm_exp_two_pi_I_mul, mul_one]
        exact mul_le_mul hc₀_norm hE_err_norm (norm_nonneg _) hCχ
    have hint_f : IntervalIntegrable (fun u ↦ f (δ * u + x k)) volume 0 1 :=
      (hf_cont.comp (by fun_prop) fun u hu ↦ by rw [add_comm]; exact hsub_mem k hk u hu
        ).intervalIntegrable_of_Icc zero_le_one
    have hint_E : IntervalIntegrable (E_lin k) volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
    have hdiff_int : ‖∫ u in (0 : ℝ)..1, diff u‖ ≤ ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') :=
      (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ hdiff_bdd u
        (by simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hu)).trans_eq (by simp)
    calc ‖∫ u in (0 : ℝ)..1, f (δ * u + x k)‖
        = ‖((∫ u in (0 : ℝ)..1, f (δ * u + x k)) - c₀ * ∫ u in (0 : ℝ)..1, E_lin k u) +
            c₀ * ∫ u in (0 : ℝ)..1, E_lin k u‖ := by ring_nf
      _ ≤ ‖∫ u in (0 : ℝ)..1, diff u‖ + ‖c₀ * ∫ u in (0 : ℝ)..1, E_lin k u‖ := by
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub hint_f (hint_E.const_mul c₀)]; exact norm_add_le _ _
      _ ≤ ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') + Cχ * ‖∫ u in (0 : ℝ)..1, E_lin k u‖ := by
          rw [norm_mul]
          exact add_le_add hdiff_int (mul_le_mul_of_nonneg_right hc₀_norm (norm_nonneg _))
  have hE_bound : ∀ k ∈ Finset.range (2 ^ n), ‖∫ u in (0 : ℝ)..1, E_lin k u‖ ≤
      Real.sqrt σ + if |h' (x k) - m / ξ| ≤ Real.sqrt σ then 1 else 0 := fun k _ ↦ by
    simp_rw [show ∀ u : ℝ, E_lin k u =
      Complex.exp (Complex.I * ((2 * Real.pi * δ * (ξ * h' (x k) - m) : ℝ) : ℂ) * (u : ℂ)) by
      intro u; dsimp [E_lin]; congr 1; push_cast; ring]
    split_ifs with hk
    · refine ((intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun u _ ↦ by
        rw [show Complex.I * ((2 * Real.pi * δ * (ξ * h' (x k) - m) : ℝ) : ℂ) * (u : ℂ) =
          Complex.I * ((2 * Real.pi * δ * (ξ * h' (x k) - m) * u : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal]).trans_eq (by simp)).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    · push Not at hk; have hsqrt_pos := Real.sqrt_pos.mpr hσ_pos
      have ha_eq :
          2 * Real.pi * δ * (ξ * h' (x k) - m) = 2 * Real.pi * δ * ξ * (h' (x k) - m / ξ) := by
        field_simp
      have ha_ne : 2 * Real.pi * δ * (ξ * h' (x k) - m) ≠ 0 := by
        rw [ha_eq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero Real.two_pi_pos.ne' hδ_pos.ne') hξ)
          (abs_pos.mp (hsqrt_pos.trans hk))
      rw [integral_exp_mul_complex
            (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha_ne)),
        Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero, norm_div,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ha_eq, abs_mul,
        abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hδ_pos, add_zero]
      calc ‖Complex.exp (Complex.I * ((2 * Real.pi * δ * ξ * (h' (x k) - m / ξ) : ℝ) : ℂ)) - 1‖ /
              (2 * Real.pi * δ * |ξ| * |h' (x k) - m / ξ|)
          ≤ (1 + 1) / (2 * Real.pi * δ * |ξ| * |h' (x k) - m / ξ|) := by
            gcongr; refine (norm_sub_le _ _).trans ?_
            rw [Complex.norm_exp_I_mul_ofReal, norm_one]
        _ = σ / |h' (x k) - m / ξ| := by dsimp [σ]; field_simp; ring
        _ ≤ Real.sqrt σ := by
            rw [div_le_iff₀ (hsqrt_pos.trans hk)]
            calc σ = Real.sqrt σ * Real.sqrt σ := (Real.mul_self_sqrt hσ_pos.le).symm
              _ ≤ Real.sqrt σ * |h' (x k) - m / ξ| :=
                mul_le_mul_of_nonneg_left hk.le hsqrt_pos.le
  let S : Finset ℕ := (Finset.range (2 ^ n)).filter (fun k ↦ |h' (x k) - m / ξ| ≤ Real.sqrt σ)
  have hS_vol : δ * (S.card : ℝ) ≤
      volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - r) (m / ξ + r)) := by
    let T : ℕ → Set ℝ := fun k ↦ Set.Ioc (x k) (((k + 1 : ℕ) : ℝ) * δ)
    have hT_sub : ∀ k ∈ S, T k ⊆ Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - r) (m / ξ + r) := by
      intro k hk; obtain ⟨hkr, hkc⟩ := Finset.mem_filter.mp hk; intro θ hθ
      have hk' : k + 1 ≤ 2 ^ n := Finset.mem_range.mp hkr
      have hθI : θ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(dyadic_step_mem_Icc n k (Nat.le_of_lt hk')).1.trans hθ.1.le,
         hθ.2.trans (dyadic_step_mem_Icc n (k + 1) hk').2⟩
      have hdist : |θ - x k| ≤ δ := by
        rw [abs_of_pos (sub_pos.mpr hθ.1)]
        linarith [hθ.2, show ((k + 1 : ℕ) : ℝ) * δ - x k = δ by push_cast [x]; ring]
      have htot := (abs_add_le (h' θ - h' (x k)) (h' (x k) - m / ξ)).trans
        (add_le_add (hωh' θ hθI (x k) (hx_mem k hkr) hdist) hkc)
      rw [sub_add_sub_cancel] at htot
      rcases abs_sub_le_iff.mp htot with ⟨hlo, hhi⟩
      exact ⟨hθI, by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hT_disj : (S : Set ℕ).PairwiseDisjoint T := fun i _ j _ hij ↦
      Set.disjoint_iff.mpr fun θ ⟨hi, hj⟩ ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have : (((i + 1 : ℕ) : ℝ) * δ) ≤ x j :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hδ_pos.le
          linarith [hi.2, hj.1]
        · have : (((j + 1 : ℕ) : ℝ) * δ) ≤ x i :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hδ_pos.le
          linarith [hi.1, hj.2]
    calc δ * (S.card : ℝ)
        = ∑ k ∈ S, volume.real (T k) := by
          rw [Finset.sum_congr rfl fun k _ ↦ show volume.real (T k) = δ by
            rw [Real.volume_real_Ioc_of_le (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_succ k) hδ_pos.le)]; push_cast [x]; ring]
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = volume.real (⋃ k ∈ S, T k) := (measureReal_biUnion_finset hT_disj
          (fun _ _ ↦ measurableSet_Ioc) (fun _ _ ↦ measure_Ioc_lt_top.ne)).symm
      _ ≤ volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - r) (m / ξ + r)) :=
          measureReal_mono (Set.iUnion₂_subset hT_sub)
            ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
  have h1_sum : (∑ _k ∈ Finset.range (2 ^ n), δ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact two_pow_mul_zpow n
  have hS_sum : (∑ k ∈ Finset.range (2 ^ n),
      δ * (if |h' (x k) - m / ξ| ≤ Real.sqrt σ then (1 : ℝ) else 0)) = δ * (S.card : ℝ) := by
    simp only [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  calc ‖∫ θ in (0 : ℝ)..1, f θ‖
      = ‖∑ k ∈ Finset.range (2 ^ n), ∫ θ in (x k)..(((k + 1 : ℕ) : ℝ) * δ), f θ‖ := by
        rw [intervalIntegral_sum_dyadic f hf_int n]
    _ ≤ ∑ k ∈ Finset.range (2 ^ n), ‖∫ θ in (x k)..(((k + 1 : ℕ) : ℝ) * δ), f θ‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ n), δ * (ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') +
          Cχ * (Real.sqrt σ + if |h' (x k) - m / ξ| ≤ Real.sqrt σ then 1 else 0)) :=
        Finset.sum_le_sum fun k hk ↦ (hpiece k hk).trans <|
          mul_le_mul_of_nonneg_left (by gcongr; exact hE_bound k hk) hδ_pos.le
    _ = (ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') + Cχ * Real.sqrt σ) +
          Cχ * (δ * (S.card : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1_sum, one_mul]
        rw [show ∑ k ∈ Finset.range (2 ^ n), δ * (Cχ *
            (if |h' (x k) - m / ξ| ≤ Real.sqrt σ then (1 : ℝ) else 0)) =
            Cχ * ∑ k ∈ Finset.range (2 ^ n),
              δ * (if |h' (x k) - m / ξ| ≤ Real.sqrt σ then (1 : ℝ) else 0) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hS_sum]
        ring
    _ ≤ ωχ + Cχ * (2 * Real.pi * |ξ| * δ * ωh') + Cχ * Real.sqrt σ +
          Cχ * volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - r) (m / ξ + r)) := by gcongr

private lemma uniform_nonAtomic_sublevel_of_continuousOn {h' : ℝ → ℝ}
    (hh' : ContinuousOn h' (Set.Icc 0 1))
    (hlevel : ∀ y : ℝ, volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | h' θ = y}) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ y : ℝ, volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (y - δ₁) (y + δ₁)) ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hh'.abs).bddAbove
  let M : ℝ := max 1 M₀
  have hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |h' θ| ≤ M := fun θ hθ ↦
    (hM₀ ⟨θ, hθ, rfl⟩).trans (le_max_right _ _)
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hlocal : ∀ y₀ : ℝ, ∃ r > 0, μ.real (h' ⁻¹' Set.Icc (y₀ - 2 * r) (y₀ + 2 * r)) < ε := by
    intro y₀
    let A : ℕ → Set ℝ := fun k ↦
      Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (y₀ - 1 / (k + 1 : ℝ)) (y₀ + 1 / (k + 1 : ℝ))
    have hA_inter : (⋂ k : ℕ, A k) = Set.Icc 0 1 ∩ {θ : ℝ | h' θ = y₀} := by
      ext θ; simp only [A, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc,
        Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨(h 0).1, le_antisymm ?_ ?_⟩, fun h k ↦ ⟨h.1, ?_, ?_⟩⟩
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ; linarith [(h k).2.2]
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ; linarith [(h k).2.1]
      · rw [h.2]; linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
      · rw [h.2]; linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
    have ht := tendsto_measure_iInter_atTop (μ := volume) (s := A)
      (fun k ↦ (hh'.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Icc).measurableSet.nullMeasurableSet)
      (fun _ _ hij ↦ Set.inter_subset_inter_right _ <| Set.preimage_mono <|
        Set.Icc_subset_Icc (by gcongr) (by gcongr))
      ⟨0, ((measure_mono (Set.inter_subset_left : A 0 ⊆ Set.Icc 0 1)).trans_lt
        measure_Icc_lt_top).ne⟩
    dsimp only [Function.comp_def] at ht; rw [hA_inter, hlevel y₀] at ht
    have hreal : Tendsto (fun k : ℕ ↦
        μ.real (h' ⁻¹' Set.Icc (y₀ - 1 / (k + 1 : ℝ)) (y₀ + 1 / (k + 1 : ℝ)))) atTop (𝓝 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht).congr fun k ↦ by
        simp only [μ, Measure.real, Measure.restrict_apply' measurableSet_Icc, A,
          Function.comp_def, Set.inter_comm]
    obtain ⟨k, hk⟩ := (hreal.eventually (gt_mem_nhds hε)).exists
    refine ⟨1 / (2 * (k + 1 : ℝ)), by positivity, ?_⟩
    rwa [show 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) by field_simp]
  choose r_of hr_pos hr_bound using hlocal
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := -M - 1) (b := M + 1)).elim_finite_subcover
    (fun y₀ : ℝ ↦ Set.Ioo (y₀ - r_of y₀) (y₀ + r_of y₀)) (fun _ ↦ isOpen_Ioo)
    (fun y₀ _ ↦ Set.mem_iUnion.mpr ⟨y₀, by linarith [hr_pos y₀], by linarith [hr_pos y₀]⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.mp <| ht (⟨by linarith [le_max_left (1 : ℝ) M₀],
      by linarith [le_max_left (1 : ℝ) M₀]⟩ : (0 : ℝ) ∈ Set.Icc (-M - 1) (M + 1))
    exact ⟨y₀, hy₀⟩
  let δ₁ : ℝ := min 1 (t.inf' ht_ne r_of)
  refine ⟨δ₁, lt_min zero_lt_one ((Finset.lt_inf'_iff ht_ne).mpr fun y₀ _ ↦ hr_pos y₀), fun y ↦ ?_⟩
  by_cases hy : y ∈ Set.Icc (-M - 1) (M + 1)
  · obtain ⟨y₀, hy₀t, hyy₀⟩ := Set.mem_iUnion₂.mp (ht hy)
    have hδ_le : δ₁ ≤ r_of y₀ := (min_le_right _ _).trans (Finset.inf'_le _ hy₀t)
    rw [show volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (y - δ₁) (y + δ₁)) =
        μ.real (h' ⁻¹' Set.Icc (y - δ₁) (y + δ₁)) by
      simp only [μ, Measure.real, Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]]
    refine (measureReal_mono (Set.preimage_mono (Set.Icc_subset_Icc (by linarith [hyy₀.1])
      (by linarith [hyy₀.2]))) ?_).trans (hr_bound y₀).le
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  · have hdisj : Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (y - δ₁) (y + δ₁) = ∅ := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_empty_iff_false,
        iff_false, not_and, and_imp]
      intro h0 h1 _ _; have := abs_le.mp (hM θ ⟨h0, h1⟩)
      have := min_le_left (1 : ℝ) (t.inf' ht_ne r_of)
      exact hy ⟨by linarith, by linarith⟩
    rw [hdisj, measureReal_empty]; exact hε.le

/-- **Theorem 4.1 (`thm:c1vandercorput`, $C^1$ Van der Corput)**:
if `h : [0, 1] → ℝ` is $C^1$ (`HasDerivWithinAt` with continuous `h'` on `[0, 1]`) whose
derivative level sets have Lebesgue measure zero, then for any continuous `χ : [0, 1] → ℂ`,
`sup_{m ∈ ℝ} |∫_0^1 exp(2π i (ξ h(θ) - m θ)) χ(θ) dθ| → 0` as `|ξ| → ∞`. -/
theorem c1_vanDerCorput {h h' : ℝ → ℝ} {χ : ℝ → ℂ}
    (hh : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Set.Icc 0 1) θ)
    (hh' : ContinuousOn h' (Set.Icc 0 1)) (hχ : ContinuousOn χ (Set.Icc 0 1))
    (hlevel : ∀ y : ℝ, volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | h' θ = y}) = 0) :
    Tendsto (fun ξ : ℝ ↦ ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨Mχ, hMχ⟩ := (isCompact_Icc.image_of_continuousOn hχ.norm).bddAbove
  let Cχ : ℝ := max 1 Mχ
  have hCχ_pos : 0 < Cχ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hχ_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖χ θ‖ ≤ Cχ := fun θ hθ ↦
    (hMχ ⟨θ, hθ, rfl⟩).trans (le_max_right _ _)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ :=
    uniform_nonAtomic_sublevel_of_continuousOn hh' hlevel (by positivity : 0 < ε / (8 * Cχ))
  let η : ℝ := min ((ε / (16 * Real.pi * Cχ)) ^ 2)
    (min ((ε / (8 * Cχ)) ^ 4) (min ((δ₁ / 2) ^ 4) (δ₁ / 2)))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  obtain ⟨r₁, hr₁_pos, hr₁_bd⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hχ)) (ε / 8) (by positivity)
  obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh')) η hη_pos
  let r₀ : ℝ := min 1 (min r₁ r₂)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (lt_min hr₁_pos hr₂_pos)
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually
    (Filter.eventually_ge_atTop (max 1 (2 / (r₀ * Real.sqrt η))))] with ξ hξR
  have hξ_ge : max 1 (2 / (r₀ * Real.sqrt η)) ≤ |ξ| := by simpa only [Real.norm_eq_abs] using hξR
  have hξ_ne : ξ ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hξ_ge))
  have hX_ge2 : 2 / r₀ ≤ |ξ| * Real.sqrt η :=
    calc 2 / r₀ = (2 / (r₀ * Real.sqrt η)) * Real.sqrt η := by
          field_simp [hr₀_pos.ne', (Real.sqrt_pos.mpr hη_pos).ne']
      _ ≤ |ξ| * Real.sqrt η := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hξ_ge)
          (Real.sqrt_nonneg _)
  have hX_gt1 : 1 < |ξ| * Real.sqrt η :=
    lt_of_lt_of_le (by rw [one_lt_div hr₀_pos]; linarith [min_le_left (1 : ℝ) (min r₁ r₂)]) hX_ge2
  let n : ℕ := Nat.ceil (Real.logb 2 (|ξ| * Real.sqrt η))
  have h2n_lo : |ξ| * Real.sqrt η ≤ (2 : ℝ) ^ n := by
    calc |ξ| * Real.sqrt η = (2 : ℝ) ^ Real.logb 2 (|ξ| * Real.sqrt η) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (lt_trans zero_lt_one hX_gt1)).symm
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have h2n_hi : (2 : ℝ) ^ n ≤ 2 * (|ξ| * Real.sqrt η) := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (|ξ| * Real.sqrt η) + 1) := Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (Nat.ceil_lt_add_one (Real.logb_pos (by norm_num) hX_gt1).le).le
      _ = 2 * (|ξ| * Real.sqrt η) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one,
            Real.rpow_logb (by norm_num) (by norm_num) (lt_trans zero_lt_one hX_gt1), mul_comm]
  let δ : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hδ_eq : δ = ((2 : ℝ) ^ n)⁻¹ := by dsimp [δ]; rw [zpow_neg, zpow_natCast]
  have hδ_lt_r0 : δ < r₀ := by
    rw [hδ_eq]; calc ((2 : ℝ) ^ n)⁻¹ ≤ (|ξ| * Real.sqrt η)⁻¹ := inv_anti₀ (by positivity) h2n_lo
      _ ≤ (2 / r₀)⁻¹ := inv_anti₀ (by positivity) hX_ge2
      _ = r₀ / 2 := by rw [inv_div]
      _ < r₀ := half_lt_self hr₀_pos
  have hσ_le : (Real.pi * |ξ| * δ)⁻¹ ≤ Real.sqrt η := by
    have hinv : (2 * (|ξ| * Real.sqrt η))⁻¹ ≤ δ := hδ_eq ▸ inv_anti₀ (by positivity) h2n_hi
    calc (Real.pi * |ξ| * δ)⁻¹ ≤ (2 * |ξ| * (2 * (|ξ| * Real.sqrt η))⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right Real.two_le_pi
            (abs_nonneg _)) hinv (by positivity) (by positivity))
      _ = Real.sqrt η := by field_simp [hξ_ne, (Real.sqrt_pos.mpr hη_pos).ne']
  have hterm2 : Cχ * (2 * Real.pi * |ξ| * δ * η) ≤ ε / 8 := by
    have h1 : |ξ| * δ ≤ (Real.sqrt η)⁻¹ := by
      rw [hδ_eq]
      calc |ξ| * ((2 : ℝ) ^ n)⁻¹ ≤ |ξ| * (|ξ| * Real.sqrt η)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2n_lo) (abs_nonneg _)
        _ = (Real.sqrt η)⁻¹ := by field_simp [hξ_ne, (Real.sqrt_pos.mpr hη_pos).ne']
    have hδm : |ξ| * δ * η ≤ Real.sqrt η :=
      calc |ξ| * δ * η = (|ξ| * δ) * (Real.sqrt η * Real.sqrt η) := by
            rw [Real.mul_self_sqrt hη_pos.le]
        _ ≤ (Real.sqrt η)⁻¹ * (Real.sqrt η * Real.sqrt η) := by gcongr
        _ = Real.sqrt η := by field_simp [(Real.sqrt_pos.mpr hη_pos).ne']
    have h2 : Real.sqrt η ≤ ε / (16 * Real.pi * Cχ) :=
      (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc Cχ * (2 * Real.pi * |ξ| * δ * η) = 2 * Real.pi * Cχ * (|ξ| * δ * η) := by ring
      _ ≤ 2 * Real.pi * Cχ * (ε / (16 * Real.pi * Cχ)) := by gcongr; exact hδm.trans h2
      _ = ε / 8 := by field_simp [Real.pi_ne_zero, hCχ_pos.ne']; norm_num
  have hsqrt4_ε : Real.sqrt (Real.sqrt η) ≤ ε / (8 * Cχ) := by
    refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
      ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq ?_
    rw [show (ε / (8 * Cχ)) ^ 4 = ((ε / (8 * Cχ)) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt4_δ : Real.sqrt (Real.sqrt η) ≤ δ₁ / 2 := by
    refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))).trans_eq ?_
    rw [show (δ₁ / 2) ^ 4 = ((δ₁ / 2) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hterm3 : Cχ * Real.sqrt ((Real.pi * |ξ| * δ)⁻¹) ≤ ε / 8 :=
    calc Cχ * Real.sqrt ((Real.pi * |ξ| * δ)⁻¹) ≤ Cχ * Real.sqrt (Real.sqrt η) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hσ_le) hCχ_pos.le
      _ ≤ Cχ * (ε / (8 * Cχ)) := mul_le_mul_of_nonneg_left hsqrt4_ε hCχ_pos.le
      _ = ε / 8 := by field_simp [hCχ_pos.ne']
  have hr_le : η + Real.sqrt ((Real.pi * |ξ| * δ)⁻¹) ≤ δ₁ :=
    calc η + Real.sqrt ((Real.pi * |ξ| * δ)⁻¹) ≤ δ₁ / 2 + Real.sqrt (Real.sqrt η) :=
          add_le_add ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            (Real.sqrt_le_sqrt hσ_le)
      _ ≤ δ₁ / 2 + δ₁ / 2 := by gcongr
      _ = δ₁ := by ring
  have hsup_le : ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖ ≤ ε / 2 := by
    refine ciSup_le fun m ↦ ?_
    have hdy := oscIntegral_dyadic_bound (ωχ := ε / 8) hh hχ hCχ_pos.le (by positivity) hη_pos.le
      hχ_bdd n
      (fun x hx y hy hxy ↦ by
        simpa only [Complex.dist_eq] using (hr₁_bd x hx y hy (by
          rw [Real.dist_eq]; exact hxy.trans_lt (hδ_lt_r0.trans_le ((min_le_right _ _).trans
            (min_le_left _ _))))).le)
      (fun x hx y hy hxy ↦ by
        simpa only [Real.dist_eq] using (hr₂_bd x hx y hy (by
          rw [Real.dist_eq]; exact hxy.trans_lt (hδ_lt_r0.trans_le ((min_le_right _ _).trans
            (min_le_right _ _))))).le) hξ_ne m
    have hvol : Cχ * volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ -
        (η + Real.sqrt ((Real.pi * |ξ| * δ)⁻¹))) (m / ξ +
        (η + Real.sqrt ((Real.pi * |ξ| * δ)⁻¹)))) ≤ ε / 8 := by
      have hfin : volume (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - δ₁) (m / ξ + δ₁)) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
      calc Cχ * volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ -
              (η + Real.sqrt ((Real.pi * |ξ| * δ)⁻¹))) (m / ξ +
              (η + Real.sqrt ((Real.pi * |ξ| * δ)⁻¹))))
          ≤ Cχ * volume.real (Set.Icc 0 1 ∩ h' ⁻¹' Set.Icc (m / ξ - δ₁) (m / ξ + δ₁)) :=
            mul_le_mul_of_nonneg_left (measureReal_mono (Set.inter_subset_inter_right _
              (Set.preimage_mono (Set.Icc_subset_Icc (by linarith) (by linarith)))) hfin)
              hCχ_pos.le
        _ ≤ Cχ * (ε / (8 * Cχ)) := mul_le_mul_of_nonneg_left (hδ₁_bd (m / ξ)) hCχ_pos.le
        _ = ε / 8 := by field_simp [hCχ_pos.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  linarith

/-- **Theorem 4.1 (`ContDiff ℝ 1` form)**: $C^1$ Van der Corput lemma when `h : ℝ → ℝ` is
globally $C^1$ (`ContDiff ℝ 1 h`). -/
theorem c1_vanDerCorput_of_contDiff {h : ℝ → ℝ} {χ : ℝ → ℂ}
    (hh : ContDiff ℝ 1 h) (hχ : ContinuousOn χ (Set.Icc 0 1))
    (hlevel : ∀ y : ℝ, volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | deriv h θ = y}) = 0) :
    Tendsto (fun ξ : ℝ ↦ ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖)
      (cocompact ℝ) (𝓝 0) :=
  c1_vanDerCorput (fun θ _ ↦ (hh.differentiable (by norm_num) θ).hasDerivAt.hasDerivWithinAt)
    (hh.continuous_deriv (by norm_num)).continuousOn hχ hlevel

end Papers.arxiv_2608_27326
