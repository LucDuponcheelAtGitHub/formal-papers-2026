module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851v2,
   https://arxiv.org/abs/2602.07851v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07851.DoubleIntegratorCritical

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Best-Approximation Optimal Control Solution to Infeasible `(PDI)` (Theorem 2)

Complete analytical characterization of the unique best-approximation control pair `(u_A^*, u_B^*)`
for the infeasible double-integrator optimal control problem `(PDI)` (`0 < a < a_c`) from Theorem 2
(eqs. (18)–(23), lines 426–590) of Burachik--Caldwell--Kaya--Moursi
(*Best Approximation Optimal Control for Infeasible Double Integrator and Douglas--Rachford
Algorithm*, `arXiv:2602.07851v2`), together with the boundary-saturation counterexample on
`(s₀, sf, v₀, vf, a) = (0, 4, 0, 10, 1)`:

1. `IsDIBestApproxPair`, `diUncLeft` ($L_0$), `diUncRight` ($L_1$), and `IsDISwitchingSol`
   (eqs. (20)–(21)).
2. Case `(a)(i)` (`sf - s₀ ≠ (v₀ + vf) / 2`, `v₀ ≠ vf`):
   - `diBestApprox_case_ai_const_upper` ($a \le \min(L_0, L_1)$, $u_{\mathcal{B}}^* = +a$ a.e.),
   - `diBestApprox_case_ai_const_lower` ($\max(L_0, L_1) \le -a$, $u_{\mathcal{B}}^* = -a$ a.e.),
   - `diBestApprox_case_ai_switch` (interior regime, unique $(t_s, c_1) \in (0, 1) \times
     \mathbb{R}$ solving eqs. (20)–(21) with $r = -\mathrm{sgn}(c_1) a$).
3. Case `(a)(ii)` (`diBestApprox_case_aii`, `v₀ = vf`, $t_s = 1/2$, eq. (22)).
4. Case `(b)` (`diBestApprox_case_b`, `sf - s₀ = (v₀ + vf) / 2`, constant $u_{\mathcal{B}}^* =
   \pm a$ a.e., eq. (23)).
5. Global uniqueness `existsUnique_isDIBestApproxPair`, unified theorem `diBestApprox_infeasible`,
   and counterexample `counterexample_di_infeasible_thm2_ai`.

## Main declarations

* `Papers.arxiv_2602_07851.IsDIBestApproxPair`,
  `Papers.arxiv_2602_07851.diUncLeft`, `Papers.arxiv_2602_07851.diUncRight`,
  `Papers.arxiv_2602_07851.IsDISwitchingSol`,
  `Papers.arxiv_2602_07851.existsUnique_diSwitchingSol_of_case_ai`,
  `Papers.arxiv_2602_07851.not_le_min_and_not_max_le_of_mul_nonpos`,
  `Papers.arxiv_2602_07851.diBestApprox_case_ai_const_upper`,
  `Papers.arxiv_2602_07851.diBestApprox_case_ai_const_lower`,
  `Papers.arxiv_2602_07851.diBestApprox_case_ai_switch`,
  `Papers.arxiv_2602_07851.diBestApprox_case_aii`,
  `Papers.arxiv_2602_07851.diBestApprox_case_b`,
  `Papers.arxiv_2602_07851.existsUnique_isDIBestApproxPair`,
  `Papers.arxiv_2602_07851.diBestApprox_infeasible`,
  `Papers.arxiv_2602_07851.counterexample_di_infeasible_thm2_ai`

## Source correspondence

* `infeasible_DI.tex`, Section 3 (lines 426–590): Theorem 2, eqs. (18)–(23).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_07851

section BestApproximationTheorem2

private lemma isFiniteMeasure_restrict_Icc'' : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

private lemma intervalIntegrable_of_lp'' (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable u volume 0 1 :=
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc''
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    ((Lp.memLp u).integrable fact_one_le_two_ennreal.elim)

private lemma intervalIntegrable_one_sub_mul_of_lp''
    (u : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (1 - t) * u t) volume 0 1 :=
  (intervalIntegrable_of_lp'' u).continuousOn_mul (by fun_prop)

private lemma ae_Ioc_of_ae_Icc'' {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P t) :
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma memLp_of_continuousOn_Icc_real'' {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict_Icc''
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hM t ht).trans (le_max_left M 0)

private lemma integral_affine_zero_one'' (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (c₁ * t + c₂)) = c₁ / 2 + c₂ := by
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x) (c₁ * t + c₂) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add ((hasDerivAt_id' t).const_mul c₂)
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma integral_one_sub_mul_affine_zero_one'' (c₁ c₂ : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (c₁ * t + c₂)) = c₁ / 6 + c₂ / 2 := by
  have hrew : (fun t : ℝ ↦ (1 - t) * (c₁ * t + c₂)) =
      fun t : ℝ ↦ c₁ * t + c₂ - c₁ * t ^ 2 - c₂ * t := by ext t; ring
  rw [hrew]
  have hp : ∀ t, HasDerivAt (fun x : ℝ ↦ c₁ / 2 * x ^ 2 + c₂ * x - c₁ / 3 * x ^ 3 - c₂ / 2 * x ^ 2)
      (c₁ * t + c₂ - c₁ * t ^ 2 - c₂ * t) t := fun t ↦ by
    have hd := ((((hasDerivAt_pow 2 t).const_mul (c₁ / 2)).add
      ((hasDerivAt_id' t).const_mul c₂)).sub ((hasDerivAt_pow 3 t).const_mul (c₁ / 3))).sub
      ((hasDerivAt_pow 2 t).const_mul (c₂ / 2))
    convert hd using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num; ring

private lemma toLp_mem_diDynamicsSet_of_integrals'' {s₀ sf v₀ vf : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (h1 : ∫ t in (0 : ℝ)..1, f t = vf - v₀)
    (h2 : ∫ t in (0 : ℝ)..1, (1 - t) * f t = sf - s₀ - v₀) :
    hf.toLp f ∈ diDynamicsSet s₀ sf v₀ vf := by
  rw [mem_diDynamicsSet_iff_integrals]
  have hi1 : (∫ t in (0 : ℝ)..1, (hf.toLp f : ℝ → ℝ) t) = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_congr_ae (ae_Ioc_of_ae_Icc'' hf.coeFn_toLp)
  have hi2 : (∫ t in (0 : ℝ)..1, (1 - t) * (hf.toLp f : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..1, (1 - t) * f t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioc_of_ae_Icc'' hf.coeFn_toLp] with t ht hm; rw [ht hm]
  rw [hi1, hi2]; exact ⟨h1, h2⟩

private lemma inner_affine_sub_eq_zero_of_mem_diDynamicsSet'' {s₀ sf v₀ vf c₁ c₂ : ℝ}
    {v p q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (hp : p ∈ diDynamicsSet s₀ sf v₀ vf) (hq : q ∈ diDynamicsSet s₀ sf v₀ vf)
    (hv : v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂) :
    ⟪v, q - p⟫_ℝ = 0 := by
  rw [mem_diDynamicsSet_iff_integrals] at hq hp
  have hq₁ : ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, (q t - p t) := intervalIntegral.integral_congr_ae
          (ae_Ioc_of_ae_Icc'' (Lp.coeFn_sub q p))
      _ = 0 := by rw [intervalIntegral.integral_sub (intervalIntegrable_of_lp'' q)
          (intervalIntegrable_of_lp'' p), hq.1, hp.1, sub_self]
  have hq₂ : ∫ t in (0 : ℝ)..1,
      (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    calc ∫ t in (0 : ℝ)..1, (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t
      _ = ∫ t in (0 : ℝ)..1, ((1 - t) * q t - (1 - t) * p t) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_Ioc_of_ae_Icc'' (Lp.coeFn_sub q p)] with t ht hmem
          rw [ht hmem, Pi.sub_apply]; ring
      _ = 0 := by rw [intervalIntegral.integral_sub (intervalIntegrable_one_sub_mul_of_lp'' q)
          (intervalIntegrable_one_sub_mul_of_lp'' p), hq.2, hp.2, sub_self]
  have hqt : ∫ t in (0 : ℝ)..1,
      t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t = 0 := by
    have hsub : (fun t : ℝ ↦ t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) =
        fun t : ℝ ↦ (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t -
          (1 - t) * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t := by ext t; ring
    rw [hsub, intervalIntegral.integral_sub (intervalIntegrable_of_lp'' (q - p))
      (intervalIntegrable_one_sub_mul_of_lp'' (q - p)), hq₁, hq₂, sub_zero]
  rw [L2.inner_def, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_eq : (∫ t in (0 : ℝ)..1, ⟪v t, (q - p) t⟫_ℝ) =
      c₁ * (∫ t in (0 : ℝ)..1, t * (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) +
        c₂ * (∫ t in (0 : ℝ)..1, (q - p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) t) := by
    rw [← intervalIntegral.integral_const_mul c₁, ← intervalIntegral.integral_const_mul c₂,
      ← intervalIntegral.integral_add
        ((intervalIntegrable_of_lp'' (q - p)).continuousOn_mul (by fun_prop) |>.const_mul c₁)
        ((intervalIntegrable_of_lp'' (q - p)).const_mul c₂)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioc_of_ae_Icc'' hv] with t ht hmem
    rw [RCLike.inner_apply, conj_trivial, ht hmem]; ring
  rw [hint_eq, hqt, hq₁, mul_zero, mul_zero, add_zero]

/-- Best approximation optimality predicate for Problem `(PDI)`. -/
def IsDIBestApproxPair (s₀ sf v₀ vf a : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) ×
      Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) : Prop :=
  p.1 ∈ diDynamicsSet s₀ sf v₀ vf ∧ p.2 ∈ diBoxSet a ∧
    ∀ wA ∈ diDynamicsSet s₀ sf v₀ vf, ∀ wB ∈ diBoxSet a,
      (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wA - wB‖ ^ 2

/-- Definitional unfolding of `IsDIBestApproxPair`. -/
lemma isDIBestApproxPair_def (s₀ sf v₀ vf a : ℝ)
    (p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) ×
      Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IsDIBestApproxPair s₀ sf v₀ vf a p =
      (p.1 ∈ diDynamicsSet s₀ sf v₀ vf ∧ p.2 ∈ diBoxSet a ∧
        ∀ wA ∈ diDynamicsSet s₀ sf v₀ vf, ∀ wB ∈ diBoxSet a,
          (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wA - wB‖ ^ 2) := by
  unfold IsDIBestApproxPair; rfl

/-- Equivalence unfolding of `IsDIBestApproxPair`. -/
@[grind =]
lemma isDIBestApproxPair_iff {s₀ sf v₀ vf a : ℝ}
    {p : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) ×
      Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))} :
    IsDIBestApproxPair s₀ sf v₀ vf a p ↔
      p.1 ∈ diDynamicsSet s₀ sf v₀ vf ∧ p.2 ∈ diBoxSet a ∧
        ∀ wA ∈ diDynamicsSet s₀ sf v₀ vf, ∀ wB ∈ diBoxSet a,
          (1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖wA - wB‖ ^ 2 := by
  unfold IsDIBestApproxPair; rfl

/-- Left endpoint `L₀ = 6 (sf - s₀) - 4 v₀ - 2 vf` of the unconstrained affine control. -/
def diUncLeft (s₀ sf v₀ vf : ℝ) : ℝ := 6 * (sf - s₀) - 4 * v₀ - 2 * vf

/-- Definitional unfolding of `diUncLeft`. -/
lemma diUncLeft_def (s₀ sf v₀ vf : ℝ) :
    diUncLeft s₀ sf v₀ vf = 6 * (sf - s₀) - 4 * v₀ - 2 * vf := by
  unfold diUncLeft; rfl

/-- Right endpoint `L₁ = 2 v₀ + 4 vf - 6 (sf - s₀)` of the unconstrained affine control. -/
def diUncRight (s₀ sf v₀ vf : ℝ) : ℝ := 2 * v₀ + 4 * vf - 6 * (sf - s₀)

/-- Definitional unfolding of `diUncRight`. -/
lemma diUncRight_def (s₀ sf v₀ vf : ℝ) :
    diUncRight s₀ sf v₀ vf = 2 * v₀ + 4 * vf - 6 * (sf - s₀) := by
  unfold diUncRight; rfl

/-- Switching equation system (eqs. (20)–(21)) for `(ts, c₁)` with `r = -Real.sign c₁ * a`. -/
noncomputable def IsDISwitchingSol (s₀ sf v₀ vf a ts c₁ : ℝ) : Prop :=
  c₁ ≠ 0 ∧
    let r := -Real.sign c₁ * a
    (2 * r - c₁) * ts + (1 / 2 : ℝ) * c₁ - vf + v₀ - r = 0 ∧
      (r - c₁) * ts ^ 2 + (v₀ - vf + c₁ - r) * ts - (1 / 3 : ℝ) * c₁ +
        (1 / 2 : ℝ) * r + vf + s₀ - sf = 0

/-- Definitional unfolding of `IsDISwitchingSol`. -/
lemma isDISwitchingSol_def (s₀ sf v₀ vf a ts c₁ : ℝ) :
    IsDISwitchingSol s₀ sf v₀ vf a ts c₁ =
      (c₁ ≠ 0 ∧
        let r := -Real.sign c₁ * a
        (2 * r - c₁) * ts + (1 / 2 : ℝ) * c₁ - vf + v₀ - r = 0 ∧
          (r - c₁) * ts ^ 2 + (v₀ - vf + c₁ - r) * ts - (1 / 3 : ℝ) * c₁ +
            (1 / 2 : ℝ) * r + vf + s₀ - sf = 0) := by
  unfold IsDISwitchingSol; rfl

/-- Equivalence unfolding of `IsDISwitchingSol`. -/
@[grind =]
lemma isDISwitchingSol_iff {s₀ sf v₀ vf a ts c₁ : ℝ} :
    IsDISwitchingSol s₀ sf v₀ vf a ts c₁ ↔
      c₁ ≠ 0 ∧
        let r := -Real.sign c₁ * a
        (2 * r - c₁) * ts + (1 / 2 : ℝ) * c₁ - vf + v₀ - r = 0 ∧
          (r - c₁) * ts ^ 2 + (v₀ - vf + c₁ - r) * ts - (1 / 3 : ℝ) * c₁ +
            (1 / 2 : ℝ) * r + vf + s₀ - sf = 0 := by
  unfold IsDISwitchingSol; rfl

/-- Equivalent polynomial elimination form of `IsDISwitchingSol` in terms of `L₀` and `L₁`. -/
lemma isDISwitchingSol_iff_g (s₀ sf v₀ vf a ts c₁ : ℝ) :
    IsDISwitchingSol s₀ sf v₀ vf a ts c₁ ↔
      c₁ ≠ 0 ∧
        let r := -Real.sign c₁ * a
        let L₀ := diUncLeft s₀ sf v₀ vf
        let L₁ := diUncRight s₀ sf v₀ vf
        c₁ = (L₁ - L₀) + 12 * r * ts * (1 - ts) ∧
          (1 - ts) * L₀ + ts * L₁ + r * (-12 * ts ^ 3 + 18 * ts ^ 2 - 8 * ts + 1) = 0 := by
  rw [isDISwitchingSol_iff]; dsimp only [diUncLeft, diUncRight]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hc, hg⟩ ↦ ⟨?_, ?_⟩⟩
  · linear_combination -6 * (2 * h2 - (2 * ts - 1) * h1)
  · linear_combination (ts - 1 / 2) * (6 * (2 * h2 - (2 * ts - 1) * h1)) - h1
  · linear_combination -(ts - 1 / 2) * hc - hg
  · linear_combination -(ts ^ 2 - ts + 1 / 3) * hc - (ts - 1 / 2) * hg

private lemma isDISwitchingSol_neg (s₀ sf v₀ vf a ts c₁ : ℝ) :
    IsDISwitchingSol (-s₀) (-sf) (-v₀) (-vf) a ts (-c₁) ↔
      IsDISwitchingSol s₀ sf v₀ vf a ts c₁ := by
  rw [isDISwitchingSol_iff, isDISwitchingSol_iff, neg_ne_zero, Real.sign_neg]
  dsimp only
  rw [show -(-Real.sign c₁) * a = -(-Real.sign c₁ * a) by ring]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Bounds `| -12 t³ + 18 t² - 8 t + 1 | ≤ 1` for `t ∈ [0, 1]`. -/
lemma di_p_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -1 ≤ -12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1 ∧ -12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1 ≤ 1 := by
  have h1 : 1 - (-12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1) =
      2 * t * (6 * (t - 3 / 4) ^ 2 + 5 / 8) := by ring
  have h2 : 1 + (-12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1) =
      2 * (1 - t) * (6 * (t - 1 / 4) ^ 2 + 5 / 8) := by ring
  have hp1 : 0 ≤ 2 * t * (6 * (t - 3 / 4) ^ 2 + 5 / 8) :=
    mul_nonneg (mul_nonneg two_pos.le ht.1) (by positivity)
  have hp2 : 0 ≤ 2 * (1 - t) * (6 * (t - 1 / 4) ^ 2 + 5 / 8) :=
    mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr ht.2)) (by positivity)
  constructor <;> linarith

/-- Strict bounds `-1 < -12 t³ + 18 t² - 8 t + 1 < 1` for `t ∈ (0, 1)`. -/
lemma di_p_strict {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    -1 < -12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1 ∧ -12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1 < 1 := by
  have h1 : 1 - (-12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1) =
      2 * t * (6 * (t - 3 / 4) ^ 2 + 5 / 8) := by ring
  have h2 : 1 + (-12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1) =
      2 * (1 - t) * (6 * (t - 1 / 4) ^ 2 + 5 / 8) := by ring
  have hp1 : 0 < 2 * t * (6 * (t - 3 / 4) ^ 2 + 5 / 8) :=
    mul_pos (mul_pos two_pos ht.1) (by positivity)
  have hp2 : 0 < 2 * (1 - t) * (6 * (t - 1 / 4) ^ 2 + 5 / 8) :=
    mul_pos (mul_pos two_pos (sub_pos.mpr ht.2)) (by positivity)
  constructor <;> linarith

private lemma diBangBangGap_mul_sub_nonneg {a c₁ c₂ w t : ℝ} (hw : |w| ≤ a) :
    0 ≤ (c₁ * t + c₂) * (diBangBangGap a c₁ c₂ t - w) := by
  have hwicc := abs_le.mp hw; rw [diBangBangGap_apply]
  split_ifs with h
  · exact mul_nonneg h (sub_nonneg.mpr hwicc.2)
  · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp h).le (sub_nonpos.mpr hwicc.1)

private lemma isDIBestApproxPair_of_affine_gap {s₀ sf v₀ vf a : ℝ}
    {uA uB : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))}
    (huA : uA ∈ diDynamicsSet s₀ sf v₀ vf) (huB : uB ∈ diBoxSet a) (c₁ c₂ : ℝ)
    (hgap : uA - uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂)
    (hbb : uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a c₁ c₂)
    (hne : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧ IsDIBestApproxPair s₀ sf v₀ vf a (uA, uB) := by
  have hbest : IsDIBestApproxPair s₀ sf v₀ vf a (uA, uB) := by
    refine ⟨huA, huB, fun wA hwA wB hwB ↦ ?_⟩
    have hA0 := inner_affine_sub_eq_zero_of_mem_diDynamicsSet'' huA hwA hgap
    have hB0 : ⟪uA - uB, wB - uB⟫_ℝ ≤ 0 := by
      rw [L2.inner_def]; refine integral_nonpos_of_ae ?_
      filter_upwards [hgap, hbb, mem_diBoxSet_iff.mp hwB, Lp.coeFn_sub wB uB] with
        t htgap htbb hwt hsub
      rw [RCLike.inner_apply, conj_trivial, htgap, hsub, Pi.sub_apply, htbb, Pi.zero_apply]
      have hnn := diBangBangGap_mul_sub_nonneg (a := a) (c₁ := c₁) (c₂ := c₂) (t := t) hwt
      linarith
    have hsq : ‖uA - uB‖ ^ 2 ≤ ‖wA - wB‖ ^ 2 := by
      rw [show wA - wB = (uA - uB) + ((wA - uA) - (wB - uB)) by abel, norm_add_sq_real,
        inner_sub_right, hA0, zero_sub]
      nlinarith [sq_nonneg ‖(wA - uA) - (wB - uB)‖]
    linarith
  refine ⟨⟨(uA, uB), hbest, ?_⟩, hbest⟩
  rintro ⟨wA, wB⟩ ⟨hwA, hwB, hmin⟩
  have hnorm_eq : ‖wA - wB‖ = ‖uA - uB‖ := by
    have h1 := hmin uA huA uB huB
    have h2 := hbest.2.2 wA hwA wB hwB
    have hsq : ‖wA - wB‖ ^ 2 = ‖uA - uB‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (wA - wB), norm_nonneg (uA - uB)]
  have hdiff_gap : wA - wB = uA - uB := by
    have hmA := convex_diDynamicsSet s₀ sf v₀ vf huA hwA
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmB := convex_diBoxSet a huB hwB
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_le : ‖uA - uB‖ ^ 2 ≤ ‖((1 / 2 : ℝ) • uA + (1 / 2 : ℝ) • wA) -
        ((1 / 2 : ℝ) • uB + (1 / 2 : ℝ) • wB)‖ ^ 2 := by
      have hm := hbest.2.2 _ hmA _ hmB
      linarith
    have hmid_eq : ((1 / 2 : ℝ) • uA + (1 / 2 : ℝ) • wA) -
        ((1 / 2 : ℝ) • uB + (1 / 2 : ℝ) • wB) = (1 / 2 : ℝ) • ((uA - uB) + (wA - wB)) := by
      module
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid_le
    ring_nf at hmid_le
    have hpar := parallelogram_law_with_norm ℝ (uA - uB) (wA - wB)
    have hnorm_sq : ‖wA - wB‖ ^ 2 = ‖uA - uB‖ ^ 2 := by rw [hnorm_eq]
    have hsub0 : ‖(uA - uB) - (wA - wB)‖ ^ 2 ≤ 0 := by linarith [hnorm_sq, hpar, hmid_le]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by
      nlinarith [norm_nonneg ((uA - uB) - (wA - wB))]) (norm_nonneg _)))).symm
  have hwB_vi : ⟪uA - uB, uB - wB⟫_ℝ ≤ 0 := by
    have hproj : wB ∈ Metric.metricProjSet (diBoxSet a) wA :=
      Metric.mem_metricProjSet_iff_norm.mpr ⟨hwB, fun v hv ↦ by
        have hsq := hmin wA hwA v hv
        nlinarith [norm_nonneg (wA - wB), norm_nonneg (wA - v)]⟩
    have hvi := ((Metric.mem_metricProjSet_iff_inner_le_zero (convex_diBoxSet a)).mp hproj).2
      uB huB
    rwa [hdiff_gap] at hvi
  have hprod_nonneg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ (c₁ * t + c₂) * (uB t - wB t) := by
    filter_upwards [hbb, mem_diBoxSet_iff.mp hwB] with t htbb hwt
    rw [htbb]; exact diBangBangGap_mul_sub_nonneg hwt
  have hprod_ae0 : (fun t ↦ (c₁ * t + c₂) * (uB t - wB t)) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    have hint_int : Integrable (fun t ↦ (c₁ * t + c₂) * (uB t - wB t))
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      refine (L2.integrable_inner (𝕜 := ℝ) (uA - uB) (uB - wB)).congr ?_
      filter_upwards [hgap, Lp.coeFn_sub uB wB] with t htgap hsub
      rw [RCLike.inner_apply, conj_trivial, htgap, hsub, Pi.sub_apply]; ring
    have hint_le : ∫ t, (c₁ * t + c₂) * (uB t - wB t) ∂volume.restrict (Icc (0 : ℝ) 1) ≤ 0 := by
      have hid : ∫ t, (c₁ * t + c₂) * (uB t - wB t) ∂volume.restrict (Icc (0 : ℝ) 1) =
          ⟪uA - uB, uB - wB⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hgap, Lp.coeFn_sub uB wB] with t htgap hsub
        rw [RCLike.inner_apply, conj_trivial, htgap, hsub, Pi.sub_apply]; ring
      exact hid ▸ hwB_vi
    exact (integral_eq_zero_iff_of_nonneg_ae hprod_nonneg hint_int).mp
      (le_antisymm hint_le (integral_nonneg_of_ae hprod_nonneg))
  have hlin_nz : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), c₁ * t + c₂ ≠ 0 := by
    rcases eq_or_ne c₁ 0 with rfl | hc₁
    · exact ae_of_all _ fun t ↦ by simpa using hne.resolve_left (not_not.mpr rfl)
    · have hne_pt : ∀ᵐ t : ℝ, t ≠ -c₂ / c₁ := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae hne_pt] with t ht hz
      exact ht (eq_div_iff hc₁ |>.mpr (by linarith))
  have hwB_eq : wB = uB := Lp.ext <| by
    filter_upwards [hprod_ae0, hlin_nz] with t hp hnz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hnz)).symm
  have hwA_eq : wA = uA := by
    rw [← sub_eq_zero, show wA - uA = (wA - wB) - (uA - uB) + (wB - uB) by abel,
      hdiff_gap, hwB_eq, sub_self, sub_self, add_zero]
  exact Prod.ext hwA_eq hwB_eq

private lemma diBestApproxPair_of_const_box {s₀ sf v₀ vf a r c₁ c₂ : ℝ}
    (hr : |r| = a) (hne : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hbb : (fun _ : ℝ ↦ r) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a c₁ c₂)
    (h1 : r + c₁ / 2 + c₂ = vf - v₀) (h2 : r / 2 + c₁ / 6 + c₂ / 2 = sf - s₀ - v₀) :
    (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ r) ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂ := by
  have hfB := memLp_of_continuousOn_Icc_real'' (continuousOn_const (c := r))
  have hfA := memLp_of_continuousOn_Icc_real''
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ r + (c₁ * t + c₂)) (Icc 0 1))
  let uB := hfB.toLp fun _ ↦ r
  let uA := hfA.toLp fun t ↦ r + (c₁ * t + c₂)
  have huB_ae : uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ r := hfB.coeFn_toLp
  have huA_mem : uA ∈ diDynamicsSet s₀ sf v₀ vf := by
    refine toLp_mem_diDynamicsSet_of_integrals'' hfA ?_ ?_
    · rw [show (fun t : ℝ ↦ r + (c₁ * t + c₂)) = fun t ↦ c₁ * t + (r + c₂) by ext t; ring,
        integral_affine_zero_one'']; linarith
    · rw [show (fun t : ℝ ↦ (1 - t) * (r + (c₁ * t + c₂))) =
        fun t ↦ (1 - t) * (c₁ * t + (r + c₂)) by ext t; ring,
        integral_one_sub_mul_affine_zero_one'']; linarith
  have huB_mem : uB ∈ diBoxSet a := by
    rw [mem_diBoxSet_iff]; filter_upwards [huB_ae] with t ht; rw [ht, hr]
  have hgap : uA - uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + c₂ := by
    filter_upwards [Lp.coeFn_sub uA uB, hfA.coeFn_toLp, huB_ae] with t hsub hA hB
    rw [hsub, Pi.sub_apply, hA, hB]; ring
  obtain ⟨huniq, hbest⟩ := isDIBestApproxPair_of_affine_gap huA_mem huB_mem c₁ c₂ hgap
    (huB_ae.trans hbb) hne
  exact ⟨huniq, fun p hp ↦ by rw [huniq.unique hp hbest]; exact ⟨huB_ae, hgap⟩⟩

/-- Construction and uniqueness of the best approximation pair from any interior switching
solution `(ts, c₁)` of `IsDISwitchingSol`. -/
theorem diBestApproxPair_of_switchingSol {s₀ sf v₀ vf a ts c₁ : ℝ}
    (ha : 0 < a) (hts : ts ∈ Ioo (0 : ℝ) 1) (hsol : IsDISwitchingSol s₀ sf v₀ vf a ts c₁) :
    (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch (-Real.sign c₁ * a) ts ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * (t - ts) := by
  have hc₁ := hsol.1
  let r := -Real.sign c₁ * a
  let uB := (memLp_diSingleSwitch r ts).toLp (diSingleSwitch r ts)
  have haff_memLp := memLp_of_continuousOn_Icc_real''
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ c₁ * t + (-c₁ * ts)) (Icc 0 1))
  let affLp := haff_memLp.toLp fun t ↦ c₁ * t + (-c₁ * ts)
  let uA := uB + affLp
  have huB_ae : uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch r ts :=
    (memLp_diSingleSwitch r ts).coeFn_toLp
  have hgap : uA - uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * t + (-c₁ * ts) := by
    have hsub : uA - uB = affLp := by dsimp only [uA]; abel
    filter_upwards [haff_memLp.coeFn_toLp] with t ht; rw [hsub, ht]
  have huA_mem : uA ∈ diDynamicsSet s₀ sf v₀ vf := by
    rw [mem_diDynamicsSet_iff_integrals]
    have hts_icc := Ioo_subset_Icc_self hts
    have hsol' := (isDISwitchingSol_iff.mp hsol).2
    have hadd_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → (uA : ℝ → ℝ) t =
        diSingleSwitch r ts t + (c₁ * t + (-c₁ * ts)) := by
      filter_upwards [ae_Ioc_of_ae_Icc'' (Lp.coeFn_add uB affLp), ae_Ioc_of_ae_Icc'' huB_ae,
        ae_Ioc_of_ae_Icc'' haff_memLp.coeFn_toLp] with t hA hB hAff hm
      rw [hA hm, Pi.add_apply, hB hm, hAff hm]
    have h_int_B : IntervalIntegrable (diSingleSwitch r ts) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((memLp_diSingleSwitch r ts).integrable fact_one_le_two_ennreal.elim)
    have hi₁ : ∫ t in (0 : ℝ)..1, (uA : ℝ → ℝ) t = vf - v₀ := by
      rw [intervalIntegral.integral_congr_ae hadd_ae,
        intervalIntegral.integral_add h_int_B (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral_diSingleSwitch hts_icc, integral_affine_zero_one'']
      dsimp only [r] at hsol' ⊢; linarith [hsol'.1]
    have hi₂ : ∫ t in (0 : ℝ)..1, (1 - t) * (uA : ℝ → ℝ) t = sf - s₀ - v₀ := by
      have hadd2 : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → (1 - t) * (uA : ℝ → ℝ) t =
          (1 - t) * diSingleSwitch r ts t + (1 - t) * (c₁ * t + (-c₁ * ts)) := by
        filter_upwards [hadd_ae] with t ht hm; rw [ht hm]; ring
      rw [intervalIntegral.integral_congr_ae hadd2,
        intervalIntegral.integral_add (h_int_B.continuousOn_mul (by fun_prop))
          (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral_one_sub_mul_diSingleSwitch hts_icc, integral_one_sub_mul_affine_zero_one'']
      have hmul := congrArg (fun x ↦ (1 - ts) * x) hsol'.1
      dsimp only [r] at hsol' hmul ⊢
      ring_nf at hsol' hmul ⊢
      linarith [hsol'.2, hmul]
    exact ⟨hi₁, hi₂⟩
  have huB_mem : uB ∈ diBoxSet a := by
    refine toLp_diSingleSwitch_mem_diBoxSet ?_
    have hsign : |Real.sign c₁| = 1 := by
      rcases lt_or_gt_of_ne hc₁ with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    rw [show r = -Real.sign c₁ * a by rfl, abs_mul, abs_neg, hsign, one_mul, abs_of_pos ha]
  have hbb_ae : uB =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a c₁ (-c₁ * ts) := by
    have hneg_mul : c₁ * (-c₁ * ts) < 0 := by
      rw [show c₁ * (-c₁ * ts) = -(c₁ ^ 2 * ts) by ring]
      exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hc₁) hts.1)
    have hopp : (-c₁ * ts) * (c₁ + (-c₁ * ts)) ≤ 0 := by
      rw [show (-c₁ * ts) * (c₁ + (-c₁ * ts)) = -(c₁ ^ 2 * ts * (1 - ts)) by ring]
      exact neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (sq_nonneg c₁) hts.1.le) (sub_nonneg.mpr hts.2.le))
    have hbb := diBangBangGap_ae_eq_diSingleSwitch (a := a) hneg_mul hopp
    have hr_eq : Real.sign (-c₁ * ts) * a = r := by
      dsimp only [r]
      rcases lt_or_gt_of_ne hc₁ with h | h
      · rw [Real.sign_of_pos (mul_pos (neg_pos.mpr h) hts.1)]
        rw [Real.sign_of_neg h]
        ring
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h) hts.1),
          Real.sign_of_pos h]
    have hdiv : -(-c₁ * ts) / c₁ = ts := by field_simp [hc₁]
    rw [hdiv, hr_eq] at hbb
    exact huB_ae.trans hbb.symm
  obtain ⟨huniq, hbest⟩ := isDIBestApproxPair_of_affine_gap huA_mem huB_mem c₁ (-c₁ * ts)
    hgap hbb_ae (Or.inl hc₁)
  refine ⟨huniq, fun p hp ↦ ?_⟩
  rw [huniq.unique hp hbest]
  exact ⟨huB_ae, by filter_upwards [hgap] with t ht; rw [ht]; ring⟩

private lemma sq_sub_crit_neg_of_lt_diCritBound {s₀ sf v₀ vf a : ℝ} (ha : 0 < a)
    (hlt : a < diCritBound s₀ sf v₀ vf) :
    a ^ 2 - 4 * a * |(sf - s₀) - (v₀ + vf) / 2| - (vf - v₀) ^ 2 < 0 := by
  let D := 2 * (sf - s₀) - (v₀ + vf)
  let Δ := vf - v₀
  have hD : 4 * a * |(sf - s₀) - (v₀ + vf) / 2| = 2 * a * |D| := by
    rw [show (sf - s₀) - (v₀ + vf) / 2 = D / 2 by dsimp only [D]; ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ring
  rw [hD]
  rw [diCritBound_def] at hlt
  change a < |D| + Real.sqrt (D ^ 2 + Δ ^ 2) at hlt
  rcases le_or_gt a |D| with hle | hgt
  · rcases eq_or_lt_of_le (abs_nonneg D) with hD0 | _
    · rw [← hD0] at hle; linarith
    · nlinarith [mul_neg_of_pos_of_neg ha (by linarith : a - 2 * |D| < 0), sq_nonneg Δ]
  · have hsq : (a - |D|) ^ 2 < Real.sqrt (D ^ 2 + Δ ^ 2) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hgt).le two_ne_zero
    rw [Real.sq_sqrt (by positivity), ← sq_abs D] at hsq; linarith

private lemma exists_diSwitchingSol_of_lt_left_right {s₀ sf v₀ vf a : ℝ} (hv : v₀ ≠ vf)
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf)
    (hord : diUncLeft s₀ sf v₀ vf < diUncRight s₀ sf v₀ vf)
    (hmin : diUncLeft s₀ sf v₀ vf < a) (hmax : -a < diUncRight s₀ sf v₀ vf) :
    ∃ ts ∈ Ioo (0 : ℝ) 1, ∃ c₁ : ℝ, 0 < c₁ ∧ IsDISwitchingSol s₀ sf v₀ vf a ts c₁ := by
  let L₀ := diUncLeft s₀ sf v₀ vf
  let L₁ := diUncRight s₀ sf v₀ vf
  let Δ := vf - v₀
  let d := (sf - s₀) - (v₀ + vf) / 2
  have hd_abs : |d| = -d := abs_of_neg (by
    have h : L₁ - L₀ = -12 * d := by dsimp only [L₀, L₁, diUncLeft, diUncRight, d]; ring
    linarith)
  let c₁f : ℝ → ℝ := fun t ↦ (L₁ - L₀) - 12 * a * t * (1 - t)
  let g : ℝ → ℝ := fun t ↦ (1 - t) * L₀ + t * L₁ - a * (-12 * t ^ 3 + 18 * t ^ 2 - 8 * t + 1)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_id : ∀ t, g t = c₁f t * (t - 1 / 2) + Δ + a * (2 * t - 1) := fun t ↦ by
    dsimp only [g, c₁f, L₀, L₁, diUncLeft, diUncRight, Δ]; ring
  have hg_half : g (1 / 2) = Δ := by dsimp only [g, L₀, L₁, diUncLeft, diUncRight, Δ]; ring
  let t_a := (1 - Δ / a) / 2
  have h2ta : Δ + a * (2 * t_a - 1) = 0 := by dsimp only [t_a]; field_simp [ha.ne']; ring
  have hc1_ta : 0 < c₁f t_a := by
    have hmul : a * c₁f t_a = 3 * (Δ ^ 2 + 4 * a * (-d) - a ^ 2) := by
      dsimp only [c₁f, t_a, L₀, L₁, diUncLeft, diUncRight, Δ, d]; field_simp [ha.ne']; ring
    rw [← hd_abs] at hmul
    exact pos_of_mul_pos_right (by linarith [sq_sub_crit_neg_of_lt_diCritBound ha hac]) ha.le
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hv.symm : Δ ≠ 0) with hΔ_neg | hΔ_pos
  · let t_high := min 1 t_a
    have hth_gt : 1 / 2 < t_high := lt_min (by norm_num)
      (by have := div_neg_of_neg_of_pos hΔ_neg ha; dsimp only [t_a]; linarith)
    have hg_high : 0 < g t_high := by
      rcases le_or_gt 1 t_a with h1 | h1
      · have hm : t_high = 1 := min_eq_left h1
        rw [hm]; have hg1 : g 1 = L₁ + a := by dsimp only [g]; ring
        linarith
      · have hm : t_high = t_a := min_eq_right h1.le
        rw [hm, hg_id, add_assoc, h2ta, add_zero]
        exact mul_pos hc1_ta
          (by have := div_neg_of_neg_of_pos hΔ_neg ha; dsimp only [t_a]; linarith)
    obtain ⟨ts, hts, hgts⟩ := intermediate_value_Ioo hth_gt.le hg_cont.continuousOn
      ⟨by rw [hg_half]; exact hΔ_neg, hg_high⟩
    have hc₁_pos : 0 < c₁f ts := by
      have hsolve : c₁f ts * (2 * ts - 1) = -2 * (Δ + a * (2 * ts - 1)) := by
        linarith [hg_id ts, hgts]
      have h1 : 2 * ts - 1 < 2 * t_a - 1 := by linarith [hts.2.trans_le (min_le_right _ _)]
      have hmul : a * (2 * ts - 1) < -Δ := by nlinarith [mul_lt_mul_of_pos_left h1 ha, h2ta]
      exact pos_of_mul_pos_left (by rw [hsolve]; linarith) (by linarith [hts.1])
    refine ⟨ts, ⟨by linarith [hts.1], hts.2.trans_le (min_le_left _ _)⟩, c₁f ts, hc₁_pos, ?_⟩
    rw [isDISwitchingSol_iff_g]
    refine ⟨hc₁_pos.ne', by rw [Real.sign_of_pos hc₁_pos]; dsimp only [c₁f]; ring, ?_⟩
    rw [Real.sign_of_pos hc₁_pos]
    dsimp only [g] at hgts
    linarith [hgts]
  · let t_low := max 0 t_a
    have htl_lt : t_low < 1 / 2 := max_lt (by norm_num)
      (by have := div_pos hΔ_pos ha; dsimp only [t_a]; linarith)
    have hg_low : g t_low < 0 := by
      rcases le_or_gt t_a 0 with h0 | h0
      · have hm : t_low = 0 := max_eq_left h0
        rw [hm]; have hg0 : g 0 = L₀ - a := by dsimp only [g]; ring
        linarith
      · have hm : t_low = t_a := max_eq_right h0.le
        rw [hm, hg_id, add_assoc, h2ta, add_zero]
        exact mul_neg_of_pos_of_neg hc1_ta
          (by have := div_pos hΔ_pos ha; dsimp only [t_a]; linarith)
    obtain ⟨ts, hts, hgts⟩ := intermediate_value_Ioo htl_lt.le hg_cont.continuousOn
      ⟨hg_low, by rw [hg_half]; exact hΔ_pos⟩
    have hc₁_pos : 0 < c₁f ts := by
      have hsolve : c₁f ts * (1 - 2 * ts) = 2 * (Δ - a * (1 - 2 * ts)) := by
        linarith [hg_id ts, hgts]
      have h1 : 1 - 2 * ts < 1 - 2 * t_a := by linarith [(le_max_right _ _).trans_lt hts.1]
      have hmul : a * (1 - 2 * ts) < Δ := by nlinarith [mul_lt_mul_of_pos_left h1 ha, h2ta]
      exact pos_of_mul_pos_left (by rw [hsolve]; linarith) (by linarith [hts.2])
    refine ⟨ts, ⟨(le_max_left _ _).trans_lt hts.1, by linarith [hts.2]⟩, c₁f ts, hc₁_pos, ?_⟩
    rw [isDISwitchingSol_iff_g]
    refine ⟨hc₁_pos.ne', by rw [Real.sign_of_pos hc₁_pos]; dsimp only [c₁f]; ring, ?_⟩
    rw [Real.sign_of_pos hc₁_pos]
    dsimp only [g] at hgts
    linarith [hgts]

private lemma exists_diSwitchingSol_of_case_ai {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ ≠ vf)
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf)
    (hn1 : ¬a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf))
    (hn2 : ¬max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a) :
    ∃ ts ∈ Ioo (0 : ℝ) 1, ∃ c₁ : ℝ, IsDISwitchingSol s₀ sf v₀ vf a ts c₁ := by
  have hne : diUncLeft s₀ sf v₀ vf ≠ diUncRight s₀ sf v₀ vf := fun h ↦ by
    rw [diUncLeft_def, diUncRight_def] at h; exact hd (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, not_le] at hn1; rw [max_eq_right hlt.le, not_le] at hn2
    obtain ⟨ts, hts, c₁, _, hsol⟩ := exists_diSwitchingSol_of_lt_left_right hv ha hac hlt hn1 hn2
    exact ⟨ts, hts, c₁, hsol⟩
  · have hac' : a < diCritBound (-s₀) (-sf) (-v₀) (-vf) := by
      convert hac using 1; simp only [diCritBound_def]
      congr 1
      · rw [show 2 * (-sf - -s₀) - (-v₀ + -vf) = -(2 * (sf - s₀) - (v₀ + vf)) by ring, abs_neg]
      · congr 1; ring
    have hL0 : diUncLeft (-s₀) (-sf) (-v₀) (-vf) = -diUncLeft s₀ sf v₀ vf := by
      simp only [diUncLeft_def]; ring
    have hL1 : diUncRight (-s₀) (-sf) (-v₀) (-vf) = -diUncRight s₀ sf v₀ vf := by
      simp only [diUncRight_def]; ring
    rw [min_eq_right hgt.le, not_le] at hn1; rw [max_eq_left hgt.le, not_le] at hn2
    obtain ⟨ts, hts, c₁, _, hsol⟩ := exists_diSwitchingSol_of_lt_left_right
      (fun h ↦ hv (by linarith)) ha hac' (by linarith [hL0, hL1])
      (by linarith [hL0]) (by linarith [hL1])
    exact ⟨ts, hts, -c₁, (isDISwitchingSol_neg s₀ sf v₀ vf a ts (-c₁)).mp (by simpa using hsol)⟩

/-- Equality of slope and root `(c₁, ts)` from a.e. equality of `t ↦ c₁ * (t - ts)` on `[0, 1]`
when `c₁ ≠ 0`. -/
lemma eq_of_affine_ae_eq {c₁ c₁' ts ts' : ℝ} (hc₁ : c₁ ≠ 0)
    (hae : (fun t : ℝ ↦ c₁ * (t - ts)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t : ℝ ↦ c₁' * (t - ts')) : c₁' = c₁ ∧ ts' = ts := by
  have hae_ioc := ae_Ioc_of_ae_Icc'' hae
  have h1 : ∫ t in (0 : ℝ)..1, (c₁ * t - c₁ * ts) = ∫ t in (0 : ℝ)..1, (c₁' * t - c₁' * ts') := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ioc] with t ht hmem
    linarith [ht hmem]
  have h2 : ∫ t in (0 : ℝ)..1, (1 - t) * (c₁ * t - c₁ * ts) =
      ∫ t in (0 : ℝ)..1, (1 - t) * (c₁' * t - c₁' * ts') := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ioc] with t ht hmem
    calc (1 - t) * (c₁ * t - c₁ * ts) = (1 - t) * (c₁ * (t - ts)) := by ring
      _ = (1 - t) * (c₁' * (t - ts')) := by rw [ht hmem]
      _ = (1 - t) * (c₁' * t - c₁' * ts') := by ring
  rw [show (fun t : ℝ ↦ c₁ * t - c₁ * ts) = fun t ↦ c₁ * t + (-c₁ * ts) by ext t; ring,
    show (fun t : ℝ ↦ c₁' * t - c₁' * ts') = fun t ↦ c₁' * t + (-c₁' * ts') by ext t; ring,
    integral_affine_zero_one'', integral_affine_zero_one''] at h1
  rw [show (fun t : ℝ ↦ (1 - t) * (c₁ * t - c₁ * ts)) =
      fun t ↦ (1 - t) * (c₁ * t + (-c₁ * ts)) by ext t; ring,
    show (fun t : ℝ ↦ (1 - t) * (c₁' * t - c₁' * ts')) =
      fun t ↦ (1 - t) * (c₁' * t + (-c₁' * ts')) by ext t; ring,
    integral_one_sub_mul_affine_zero_one'', integral_one_sub_mul_affine_zero_one''] at h2
  have hc_eq : c₁' = c₁ := by linarith
  exact ⟨hc_eq, mul_left_cancel₀ hc₁ (by rw [hc_eq] at h1; linarith)⟩

/-- Unique interior switching solution when neither boundary-saturated regime holds. -/
theorem existsUnique_diSwitchingSol_of_case_ai {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ ≠ vf)
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf)
    (hn1 : ¬a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf))
    (hn2 : ¬max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a) :
    ∃! q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol s₀ sf v₀ vf a q.1 q.2 := by
  obtain ⟨ts, hts, c₁, hsol⟩ := exists_diSwitchingSol_of_case_ai hd hv ha hac hn1 hn2
  obtain ⟨huniq_p, hbest⟩ := diBestApproxPair_of_switchingSol ha hts hsol
  refine ⟨(ts, c₁), ⟨hts, hsol⟩, fun ⟨ts', c₁'⟩ ⟨hts', hsol'⟩ ↦ ?_⟩
  obtain ⟨_, hbest'⟩ := diBestApproxPair_of_switchingSol ha hts' hsol'
  obtain ⟨p, hp, _⟩ := huniq_p
  obtain ⟨hc, hts_eq⟩ := eq_of_affine_ae_eq hsol.1 ((hbest p hp).2.symm.trans (hbest' p hp).2)
  exact Prod.ext hts_eq hc

/-- Nonnegativity/positivity check: if `L₀ * L₁ ≤ 0` and `0 < a`, neither boundary saturation
occurs. -/
theorem not_le_min_and_not_max_le_of_mul_nonpos {L₀ L₁ a : ℝ} (ha : 0 < a) (hmul : L₀ * L₁ ≤ 0) :
    ¬a ≤ min L₀ L₁ ∧ ¬max L₀ L₁ ≤ -a :=
  ⟨fun h ↦ by nlinarith [h.trans (min_le_left _ _), h.trans (min_le_right _ _)],
   fun h ↦ by nlinarith [le_trans (le_max_left L₀ L₁) h, le_trans (le_max_right L₀ L₁) h]⟩

/-- Upper boundary-saturated case: when `a ≤ min L₀ L₁`, the optimal box control is `a` a.e. -/
theorem diBestApprox_case_ai_const_upper {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (_hv : v₀ ≠ vf)
    (ha : 0 < a) (_hac : a < diCritBound s₀ sf v₀ vf)
    (hle : a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf)) :
    (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ a) ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun t ↦ (diUncRight s₀ sf v₀ vf - diUncLeft s₀ sf v₀ vf) * t +
            (diUncLeft s₀ sf v₀ vf - a) := by
  let L₀ := diUncLeft s₀ sf v₀ vf
  let L₁ := diUncRight s₀ sf v₀ vf
  have hne : L₁ - L₀ ≠ 0 := fun h ↦ by
    dsimp only [L₀, L₁, diUncLeft, diUncRight] at h; exact hd (by linarith)
  have hbb : (fun _ : ℝ ↦ a) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      diBangBangGap a (L₁ - L₀) (L₀ - a) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [diBangBangGap_apply]
    have hnn : 0 ≤ (L₁ - L₀) * t + (L₀ - a) := by
      rw [show (L₁ - L₀) * t + (L₀ - a) = (1 - t) * (L₀ - a) + t * (L₁ - a) by ring]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hle.trans (min_le_left _ _))))
        (mul_nonneg ht.1 (sub_nonneg.mpr (hle.trans (min_le_right _ _))))
    simp only [hnn, ↓reduceIte]
  exact diBestApproxPair_of_const_box (abs_of_pos ha) (Or.inl hne) hbb
    (by dsimp only [L₀, L₁, diUncLeft, diUncRight]; ring)
    (by dsimp only [L₀, L₁, diUncLeft, diUncRight]; ring)

/-- Lower boundary-saturated case: when `max L₀ L₁ ≤ -a`, the optimal box control is `-a` a.e. -/
theorem diBestApprox_case_ai_const_lower {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (_hv : v₀ ≠ vf)
    (ha : 0 < a) (_hac : a < diCritBound s₀ sf v₀ vf)
    (hle : max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a) :
    (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ -a) ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun t ↦ (diUncRight s₀ sf v₀ vf - diUncLeft s₀ sf v₀ vf) * t +
            (diUncLeft s₀ sf v₀ vf + a) := by
  let L₀ := diUncLeft s₀ sf v₀ vf
  let L₁ := diUncRight s₀ sf v₀ vf
  have hne : L₁ - L₀ ≠ 0 := fun h ↦ by
    dsimp only [L₀, L₁, diUncLeft, diUncRight] at h; exact hd (by linarith)
  have hbb : (fun _ : ℝ ↦ -a) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      diBangBangGap a (L₁ - L₀) (L₀ + a) := by
    have hpt : ∀ᵐ t : ℝ, t ≠ -(L₀ + a) / (L₁ - L₀) := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hpt] with t ht hne_t
    rw [diBangBangGap_apply]
    have hle0 : (L₁ - L₀) * t + (L₀ + a) ≤ 0 := by
      rw [show (L₁ - L₀) * t + (L₀ + a) = (1 - t) * (L₀ + a) + t * (L₁ + a) by ring]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2)
          (by linarith [le_trans (le_max_left L₀ L₁) hle]))
        (mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith [le_trans (le_max_right L₀ L₁) hle]))
    have hnz : (L₁ - L₀) * t + (L₀ + a) ≠ 0 := fun hz ↦
      hne_t (eq_div_iff hne |>.mpr (by linarith))
    simp only [(lt_of_le_of_ne hle0 hnz).not_ge, ↓reduceIte]
  exact diBestApproxPair_of_const_box (by rw [abs_neg, abs_of_pos ha]) (Or.inl hne) hbb
    (by dsimp only [L₀, L₁, diUncLeft, diUncRight]; ring)
    (by dsimp only [L₀, L₁, diUncLeft, diUncRight]; ring)

/-- Interior-switching case when `sf - s₀ ≠ (v₀ + vf) / 2`, `v₀ ≠ vf`, and neither boundary
saturation holds (Theorem 2(a)(i)). -/
theorem diBestApprox_case_ai_switch {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ ≠ vf)
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf)
    (hn1 : ¬a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf))
    (hn2 : ¬max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a) :
    (∃! q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsDISwitchingSol s₀ sf v₀ vf a q.1 q.2) ∧
      (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ ts c₁ : ℝ, ts ∈ Ioo (0 : ℝ) 1 → IsDISwitchingSol s₀ sf v₀ vf a ts c₁ →
        ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
          p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch (-Real.sign c₁ * a) ts ∧
          p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * (t - ts) := by
  have huniq_sw := existsUnique_diSwitchingSol_of_case_ai hd hv ha hac hn1 hn2
  rcases huniq_sw with ⟨⟨ts, c₁⟩, ⟨hts, hsol⟩, _⟩
  exact ⟨existsUnique_diSwitchingSol_of_case_ai hd hv ha hac hn1 hn2,
    (diBestApproxPair_of_switchingSol ha hts hsol).1, fun ts' c₁' hts' hsol' ↦
      (diBestApproxPair_of_switchingSol ha hts' hsol').2⟩

/-- Equal-velocity infeasible case: when `sf - s₀ ≠ (v₀ + vf) / 2` and `v₀ = vf`, switching
occurs at `t_s = 1 / 2` (Theorem 2(a)(ii)). -/
theorem diBestApprox_case_aii {s₀ sf v₀ vf a : ℝ}
    (_hd : sf - s₀ ≠ (v₀ + vf) / 2) (hv : v₀ = vf)
    (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf) :
    let r := if 4 * (vf + s₀ - sf) < -a then a else -a
    let c₁ := 12 * (vf + s₀ - sf) + 3 * r
    IsDISwitchingSol s₀ sf v₀ vf a (1 / 2) c₁ ∧
      (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch r (1 / 2) ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ c₁ * (t - 1 / 2) := by
  rw [diCritBound_eq_of_v_eq hv] at hac
  let r := if 4 * (vf + s₀ - sf) < -a then a else -a
  let c₁ := 12 * (vf + s₀ - sf) + 3 * r
  have hr_eq : -Real.sign c₁ * a = r := by
    by_cases h : 4 * (vf + s₀ - sf) < -a
    · have hr : r = a := by simp only [r, h, ↓reduceIte]
      have hc : c₁ < 0 := by dsimp only [c₁]; rw [hr]; linarith
      rw [Real.sign_of_neg hc, hr]; ring
    · have hgt : a < 4 * (vf + s₀ - sf) := by
        rcases abs_cases (vf + s₀ - sf) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hr : r = -a := by simp only [r, h, ↓reduceIte]
      have hc : 0 < c₁ := by dsimp only [c₁]; rw [hr]; linarith
      rw [Real.sign_of_pos hc, hr]; ring
  have hc₁_ne : c₁ ≠ 0 := by
    intro hc; rw [hc, Real.sign_zero, neg_zero, zero_mul] at hr_eq
    dsimp only [r] at hr_eq; split_ifs at hr_eq <;> linarith
  have hsol : IsDISwitchingSol s₀ sf v₀ vf a (1 / 2) c₁ := by
    rw [isDISwitchingSol_iff_g]
    refine ⟨hc₁_ne, ?_, ?_⟩
    · rw [hr_eq]; dsimp only [c₁, diUncLeft, diUncRight]; rw [hv]; ring
    · rw [hr_eq]; dsimp only [diUncLeft, diUncRight]; rw [hv]; ring
  obtain ⟨huniq, hbest⟩ := diBestApproxPair_of_switchingSol ha (by norm_num) hsol
  refine ⟨hsol, huniq, fun p hp ↦ ?_⟩
  have h := hbest p hp; rw [hr_eq] at h; exact h

/-- Symmetric displacement case `sf - s₀ = (v₀ + vf) / 2`: the optimal box control is constant
(Theorem 2(b)). -/
theorem diBestApprox_case_b {s₀ sf v₀ vf a : ℝ}
    (hd : sf - s₀ = (v₀ + vf) / 2) (ha : 0 < a) (hac : a < diCritBound s₀ sf v₀ vf) :
    let r := if a < vf - v₀ then a else -a
    v₀ ≠ vf ∧ (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
      ∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ r) ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ vf - v₀ - r) := by
  rw [diCritBound_eq_of_half_sum hd] at hac
  have hv : v₀ ≠ vf := fun h ↦ by rw [h, sub_self, abs_zero] at hac; linarith
  let r := if a < vf - v₀ then a else -a
  let c₂ := vf - v₀ - r
  have hc₂_ne : c₂ ≠ 0 := by
    by_cases h : a < vf - v₀
    · have hr : r = a := by simp only [r, h, ↓reduceIte]
      dsimp only [c₂]; rw [hr]; linarith
    · have hlt : vf - v₀ < -a := by
        rcases abs_cases (vf - v₀) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hr : r = -a := by simp only [r, h, ↓reduceIte]
      dsimp only [c₂]; rw [hr]; linarith
  have hbb : (fun _ : ℝ ↦ r) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diBangBangGap a 0 c₂ :=
    ae_of_all _ fun t ↦ by
      rw [diBangBangGap_apply, zero_mul, zero_add]
      by_cases h : a < vf - v₀
      · have hr : r = a := by simp only [r, h, ↓reduceIte]
        have hc : 0 ≤ c₂ := by dsimp only [c₂]; rw [hr]; linarith
        simp only [hc, ↓reduceIte, hr]
      · have hlt : vf - v₀ < -a := by
          rcases abs_cases (vf - v₀) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hr : r = -a := by simp only [r, h, ↓reduceIte]
        have hc : ¬(0 ≤ c₂) := by dsimp only [c₂]; rw [hr]; linarith
        simp only [hc, ↓reduceIte, hr]
  have hr_abs : |r| = a := by dsimp only [r]; split_ifs <;> simp [abs_of_pos ha]
  obtain ⟨huniq, hbest⟩ := diBestApproxPair_of_const_box (s₀ := s₀) (sf := sf) (v₀ := v₀)
    (vf := vf) (r := r) (c₁ := 0) (c₂ := c₂) hr_abs (Or.inr hc₂_ne) hbb
    (by dsimp only [c₂]; ring) (by dsimp only [c₂]; rw [hd]; ring)
  refine ⟨hv, huniq, fun p hp ↦ ?_⟩
  have h := hbest p hp; simp only [zero_mul, zero_add] at h; exact h

/-- Global existence and uniqueness of the best approximation pair whenever `0 < a < a_c`. -/
theorem existsUnique_isDIBestApproxPair {s₀ sf v₀ vf a : ℝ} (ha : 0 < a)
    (hac : a < diCritBound s₀ sf v₀ vf) : ∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p := by
  by_cases hd : sf - s₀ = (v₀ + vf) / 2
  · exact (diBestApprox_case_b hd ha hac).2.1
  · by_cases hv : v₀ = vf
    · exact (diBestApprox_case_aii hd hv ha hac).2.1
    · by_cases h1 : a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf)
      · exact (diBestApprox_case_ai_const_upper hd hv ha hac h1).1
      · by_cases h2 : max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a
        · exact (diBestApprox_case_ai_const_lower hd hv ha hac h2).1
        · exact (diBestApprox_case_ai_switch hd hv ha hac h1 h2).2.1

/-- **Theorem 2**: Complete analytical classification of the
unique best-approximation control pair `(u_A^*, u_B^*)` for Problem `(PDI)` whenever
`0 < a < diCritBound s₀ sf v₀ vf`. -/
theorem diBestApprox_infeasible {s₀ sf v₀ vf a : ℝ} (ha : 0 < a)
    (hac : a < diCritBound s₀ sf v₀ vf) :
    (∃! p, IsDIBestApproxPair s₀ sf v₀ vf a p) ∧
    (∀ p, IsDIBestApproxPair s₀ sf v₀ vf a p →
      (sf - s₀ ≠ (v₀ + vf) / 2 →
        (v₀ ≠ vf →
          (a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ∧
            p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ a) ∨
          (max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a ∧
            p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ -a) ∨
          (∃ ts ∈ Ioo (0 : ℝ) 1, ∃ c₁ : ℝ,
            IsDISwitchingSol s₀ sf v₀ vf a ts c₁ ∧
            p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
              diSingleSwitch (-Real.sign c₁ * a) ts)) ∧
        (v₀ = vf →
          let r := if 4 * (vf + s₀ - sf) < -a then a else -a
          p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] diSingleSwitch r (1 / 2))) ∧
      (sf - s₀ = (v₀ + vf) / 2 →
        v₀ ≠ vf ∧
        let r := if a < vf - v₀ then a else -a
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ r)) := by
  refine ⟨existsUnique_isDIBestApproxPair ha hac,
    fun p hp ↦ ⟨fun hd ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩, fun hd ↦ ?_⟩⟩
  · by_cases h1 : a ≤ min (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf)
    · exact Or.inl ⟨h1, ((diBestApprox_case_ai_const_upper hd hv ha hac h1).2 p hp).1⟩
    · by_cases h2 : max (diUncLeft s₀ sf v₀ vf) (diUncRight s₀ sf v₀ vf) ≤ -a
      · exact Or.inr (Or.inl ⟨h2, ((diBestApprox_case_ai_const_lower hd hv ha hac h2).2 p hp).1⟩)
      · obtain ⟨⟨⟨ts, c₁⟩, ⟨hts, hsol⟩, _⟩, _, hswitch⟩ :=
          diBestApprox_case_ai_switch hd hv ha hac h1 h2
        exact Or.inr (Or.inr ⟨ts, hts, c₁, hsol, (hswitch ts c₁ hts hsol p hp).1⟩)
  · exact ((diBestApprox_case_aii hd hv ha hac).2.2 p hp).1
  · obtain ⟨hv, _, hb⟩ := diBestApprox_case_b hd ha hac
    exact ⟨hv, (hb p hp).1⟩

/-- Boundary-saturation counterexample `(s₀, sf, v₀, vf, a) = (0, 4, 0, 10, 1)`: the problem is
infeasible, the unique optimal box control is constant `1` a.e., and no `ts ∈ [0, 1]` solves the
switching equations. -/
theorem counterexample_di_infeasible_thm2_ai :
    1 < diCritBound 0 4 0 10 ∧
      (∃! p, IsDIBestApproxPair 0 4 0 10 1 p) ∧
      (∀ p, IsDIBestApproxPair 0 4 0 10 1 p →
        p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ ↦ (1 : ℝ)) ∧
        p.1 - p.2 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ 12 * t + 3) ∧
      ¬∃ ts ∈ Icc (0 : ℝ) 1, ∃ c₁ : ℝ, IsDISwitchingSol 0 4 0 10 1 ts c₁ := by
  have hac : 1 < diCritBound 0 4 0 10 := by
    rw [diCritBound_def]
    have hpos : 0 ≤ Real.sqrt ((2 * (4 - 0 : ℝ) - (0 + 10)) ^ 2 + (10 - 0) ^ 2) :=
      Real.sqrt_nonneg _
    linarith [show |2 * (4 - 0 : ℝ) - (0 + 10)| = 2 by norm_num]
  have hup := diBestApprox_case_ai_const_upper (s₀ := 0) (sf := 4) (v₀ := 0) (vf := 10) (a := 1)
    (by norm_num) (by norm_num) one_pos hac (by simp [diUncLeft_def, diUncRight_def]; norm_num)
  refine ⟨hac, hup.1, fun p hp ↦ ?_, ?_⟩
  · have h := hup.2 p hp
    simp only [diUncLeft_def, diUncRight_def] at h
    convert h using 2; ring_nf
  · rintro ⟨ts, hts, c₁, hsol⟩
    rw [isDISwitchingSol_iff_g] at hsol
    rcases hsol with ⟨hc₁_ne, hc₁_eq, hg⟩
    simp only [diUncLeft_def, diUncRight_def] at hc₁_eq hg
    have hr_le : -1 ≤ -Real.sign c₁ * 1 := by
      rcases lt_or_gt_of_ne hc₁_ne with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have hprod : 0 ≤ ts * (1 - ts) ∧ ts * (1 - ts) ≤ 1 / 4 :=
      ⟨mul_nonneg hts.1 (sub_nonneg.mpr hts.2), by nlinarith [sq_nonneg (ts - 1 / 2)]⟩
    have hc₁_pos : 0 < c₁ := by nlinarith [hr_le, hprod.1, hprod.2]
    have hr_eq : -Real.sign c₁ * 1 = -1 := by rw [Real.sign_of_pos hc₁_pos]; ring
    rw [hr_eq] at hg
    have hp := (di_p_bounds hts).2
    linarith [hts.1, hts.2]

end BestApproximationTheorem2

end Papers.arxiv_2602_07851
