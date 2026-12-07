module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadeus Brandes, "The Preservation
   Tradeoff: A Thermodynamic Bound in the Diminishing-Returns Regime", arXiv:2602.06046 (v2),
   https://arxiv.org/abs/2602.06046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06046.DiminishingReturns
public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The 30–50% Preservation Band, Exact Linear Optimum, and Smooth Saturation

This module formalizes the conditional lower bound, exact Lambert $W$ linear reference solution,
30–50% preservation band, smooth saturation bound, and Figure 1 benchmarks from Sections 4–5 of
Amadeus Brandes's *"The Preservation Tradeoff: A Thermodynamic Bound in the Diminishing-Returns
Regime"* (`arXiv:2602.06046v2`):

1. **Half-capacity cutoff function $c(a)$ (Eq. 15)**: $c(a) = (e^{a/2} - 1) / (a/2) > 1$ is
   strictly increasing on $(0, \infty)$.
2. **Exact closed-form linear reference optimum via `Real.lambertW`**: for $g(\kappa) = a\kappa$
   ($a > 0$), $\kappa^*(a) = (a + 1 - W(e^{a+1})) / a \in (0, 1/2)$ is the unique interior and
   global maximizer of effective throughput on $[0, 1]$, satisfies $\kappa^*(a) \ge 1 / (1 + c(a))$,
   and is strictly decreasing in $a$.
3. **30–50% Preservation Band**: for $a \in (0, 3]$ (in particular near the thermodynamic
   efficiency frontier $a \in [2, 3]$), $\kappa^*(a) \in (0.30, 0.50) \subset [0.30, 0.50]$.
4. **Smooth saturation stiffness bound (Definition 2)**: for any diminishing-returns system with
   $g'(0) / g'(1/2) \le M$, $\mathcal{S}_{1/2} \le M \cdot c(g'(0))$.
5. **Figure 1 (`\ref{fig:equilibrium}`) benchmark**: numerical enclosure of the $a = 2$
   intersection $(\kappa^*(2), \mathcal{S}_{\kappa^*(2)}) \approx (0.396, 1.525)$.

## Main declarations

* `Papers.arxiv_2602_06046.linearReferenceCutoff`,
  `Papers.arxiv_2602_06046.linearReferenceCutoff_def`,
  `Papers.arxiv_2602_06046.preservationStiffness_linear_half`,
  `Papers.arxiv_2602_06046.one_lt_linearReferenceCutoff`,
  `Papers.arxiv_2602_06046.linearReferenceCutoff_strictMonoOn`.
* `Papers.arxiv_2602_06046.linearReferenceOptimum`,
  `Papers.arxiv_2602_06046.linearReferenceOptimum_def`,
  `Papers.arxiv_2602_06046.exp_mul_linearReferenceOptimum`,
  `Papers.arxiv_2602_06046.linearReferenceOptimum_mem_Ioo_half`,
  `Papers.arxiv_2602_06046.stiffness_odds_linearReferenceOptimum`,
  `Papers.arxiv_2602_06046.isMaxOn_Icc_linearReferenceOptimum`,
  `Papers.arxiv_2602_06046.eq_linearReferenceOptimum_of_isLocalMax`,
  `Papers.arxiv_2602_06046.linearReferenceOptimum_lower_bound`,
  `Papers.arxiv_2602_06046.linearReferenceOptimum_strictAntiOn`,
  `Papers.arxiv_2602_06046.preservation_band_of_frontier`,
  `Papers.arxiv_2602_06046.fig1_benchmark_a2`,
  `Papers.arxiv_2602_06046.smooth_saturation_stiffness_half_le`.

## Source correspondence

In `preservation_tradeoff_arXiv_ABrandes.tex` (`arXiv:2602.06046v2`):
* Section 4 (Definition 2, Smooth Saturation): `smooth_saturation_stiffness_half_le`.
* Section 5 (Lower Bound Conditional, Eq. `\ref{eq:c_of_a}`): `linearReferenceCutoff`,
  `preservationStiffness_linear_half`, `one_lt_linearReferenceCutoff`,
  `linearReferenceCutoff_strictMonoOn`, `linearReferenceOptimum`,
  `isMaxOn_Icc_linearReferenceOptimum`, `eq_linearReferenceOptimum_of_isLocalMax`,
  `linearReferenceOptimum_lower_bound`, `linearReferenceOptimum_strictAntiOn`,
  `preservation_band_of_frontier`.
* Figure `\ref{fig:equilibrium}` (Section 5.1): `fig1_benchmark_a2`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_06046

open Filter Set
open scoped Topology

/-! ### Cutoff Function and Exact Linear Reference Optimum -/

/-- Reference stiffness function $c(a) = \mathcal{S}_{1/2} = (e^{a/2} - 1) / (a/2)$ at the
half-capacity boundary $\kappa = 1/2$ (Eq. `\ref{eq:c_of_a}`). -/
def linearReferenceCutoff (a : ℝ) : ℝ :=
  (Real.exp (a / 2) - 1) / (a / 2)

/-- Definitional unfolding of `linearReferenceCutoff`. -/
theorem linearReferenceCutoff_def (a : ℝ) :
    linearReferenceCutoff a = (Real.exp (a / 2) - 1) / (a / 2) :=
  rfl

/-- At $\kappa = 1/2$, the linear reference stiffness equals $c(a)$. -/
theorem preservationStiffness_linear_half {a : ℝ} (ha : a ≠ 0) :
    preservationStiffness (expSaturationReliability (fun x ↦ a * x)) (1 / 2) =
      linearReferenceCutoff a := by
  rw [preservationStiffness_linear_eq ha (by norm_num), linearReferenceCutoff_def]
  ring_nf

/-- For every $a > 0$, $c(a) > 1$. -/
theorem one_lt_linearReferenceCutoff {a : ℝ} (ha : 0 < a) :
    1 < linearReferenceCutoff a := by
  rw [linearReferenceCutoff_def, one_lt_div (by linarith)]
  have ha2 : a / 2 ≠ 0 := by linarith
  linarith [Real.add_one_lt_exp ha2]

private theorem exp_sub_one_div_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ (Real.exp x - 1) / x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  obtain ⟨c₀, hc₀, hsec₀⟩ :=
    exists_hasDerivAt_eq_slope Real.exp Real.exp hx0 Real.continuous_exp.continuousOn
      (fun z _ ↦ Real.hasDerivAt_exp z)
  obtain ⟨c₁, hc₁, hsec₁⟩ :=
    exists_hasDerivAt_eq_slope Real.exp Real.exp hxy Real.continuous_exp.continuousOn
      (fun z _ ↦ Real.hasDerivAt_exp z)
  rw [Real.exp_zero, sub_zero] at hsec₀
  have hc_lt : Real.exp c₀ < Real.exp c₁ := Real.exp_lt_exp.mpr (hc₀.2.trans hc₁.1)
  rw [hsec₀, hsec₁] at hc_lt
  have hcross : (Real.exp x - 1) * (y - x) < (Real.exp y - Real.exp x) * x := by
    have h1 := (div_lt_div_iff₀ hx0 (sub_pos.mpr hxy)).mp hc_lt
    linarith
  rw [div_lt_div_iff₀ hx0 hy0]
  nlinarith

/-- The cutoff function $c(a) = (e^{a/2} - 1) / (a/2)$ is strictly increasing on $(0, \infty)$. -/
theorem linearReferenceCutoff_strictMonoOn :
    StrictMonoOn linearReferenceCutoff (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [linearReferenceCutoff_def, linearReferenceCutoff_def]
  exact exp_sub_one_div_strictMonoOn (half_pos ha) (half_pos hb)
    (div_lt_div_of_pos_right hab two_pos)

/-- Exact closed-form optimal maintenance allocation
$\kappa^*(a) = (a + 1 - W(e^{a+1})) / a$ for the linear reference regime $g(\kappa) = a\kappa$,
expressed via the principal Lambert $W$ branch `Real.lambertW`. -/
def linearReferenceOptimum (a : ℝ) : ℝ :=
  (a + 1 - Real.lambertW (Real.exp (a + 1))) / a

/-- Definitional unfolding of `linearReferenceOptimum`. -/
theorem linearReferenceOptimum_def (a : ℝ) :
    linearReferenceOptimum a = (a + 1 - Real.lambertW (Real.exp (a + 1))) / a :=
  rfl

private theorem one_lt_lambertW_exp_add_one {a : ℝ} (ha : 0 < a) :
    1 < Real.lambertW (Real.exp (a + 1)) := by
  have hexp_pos : 0 < Real.exp (a + 1) := Real.exp_pos (a + 1)
  have heneg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_nonneg : -Real.exp (-1) ≤ Real.exp (a + 1) := by linarith
  have he1_nonneg : -Real.exp (-1) ≤ Real.exp 1 := by
    have : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  conv_lhs => rw [← Real.lambertW_exp_one]
  exact Real.lambertW_strictMonoOn he1_nonneg hexp_nonneg (Real.exp_lt_exp.mpr (by linarith))

private theorem lambertW_exp_add_one_lt {a : ℝ} (ha : 0 < a) :
    Real.lambertW (Real.exp (a + 1)) < a + 1 := by
  have hexp_pos : 0 < Real.exp (a + 1) := Real.exp_pos (a + 1)
  have heneg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_nonneg : -Real.exp (-1) ≤ Real.exp (a + 1) := by linarith
  have hmul_pos : 0 < (a + 1) * Real.exp (a + 1) := by positivity
  have hmul_nonneg : -Real.exp (-1) ≤ (a + 1) * Real.exp (a + 1) := by linarith
  have hlt : Real.lambertW (Real.exp (a + 1)) <
      Real.lambertW ((a + 1) * Real.exp (a + 1)) :=
    Real.lambertW_strictMonoOn hexp_nonneg hmul_nonneg (by nlinarith)
  rwa [Real.lambertW_mul_exp_self (by linarith)] at hlt

/-- Basic exponential identity at the linear reference optimum:
$e^{a \kappa^*(a)} = a(1 - \kappa^*(a)) + 1$ for every $a > 0$. -/
theorem exp_mul_linearReferenceOptimum {a : ℝ} (ha : 0 < a) :
    Real.exp (a * linearReferenceOptimum a) = a * (1 - linearReferenceOptimum a) + 1 := by
  set w := Real.lambertW (Real.exp (a + 1))
  have hexp_pos : 0 < Real.exp (a + 1) := Real.exp_pos (a + 1)
  have heneg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_nonneg : -Real.exp (-1) ≤ Real.exp (a + 1) := by linarith
  have hw_eq : w * Real.exp w = Real.exp (a + 1) := Real.lambertW_mul_exp hexp_nonneg
  have harg1 : a * linearReferenceOptimum a = (a + 1) - w := by
    rw [linearReferenceOptimum_def]
    dsimp only [w]
    field_simp [ha.ne']
  have harg2 : a * (1 - linearReferenceOptimum a) + 1 = w := by
    rw [linearReferenceOptimum_def]
    dsimp only [w]
    field_simp [ha.ne']
    ring
  rw [harg1, harg2, Real.exp_sub, ← hw_eq, mul_div_cancel_right₀ w (Real.exp_pos w).ne']

/-- For every $a > 0$, $\kappa^*(a) \in (0, 1 / 2)$. -/
theorem linearReferenceOptimum_mem_Ioo_half {a : ℝ} (ha : 0 < a) :
    linearReferenceOptimum a ∈ Set.Ioo 0 (1 / 2) := by
  have hw1 := one_lt_lambertW_exp_add_one ha
  have hw2 := lambertW_exp_add_one_lt ha
  refine ⟨?_, ?_⟩
  · rw [linearReferenceOptimum_def]
    exact div_pos (by linarith) ha
  · have hexp_eq := exp_mul_linearReferenceOptimum ha
    have hk0 : 0 < linearReferenceOptimum a := by
      rw [linearReferenceOptimum_def]
      exact div_pos (by linarith) ha
    have hpos : a * linearReferenceOptimum a ≠ 0 := (mul_pos ha hk0).ne'
    have hexp_gt : a * linearReferenceOptimum a + 1 < Real.exp (a * linearReferenceOptimum a) := by
      linarith [Real.add_one_lt_exp hpos]
    rw [hexp_eq] at hexp_gt
    nlinarith

/-- For every $a > 0$, $\kappa^*(a)$ satisfies the Stiffness-Odds Identity
$\mathcal{S}_{\kappa^*(a)} = (1 - \kappa^*(a)) / \kappa^*(a)$. -/
theorem stiffness_odds_linearReferenceOptimum {a : ℝ} (ha : 0 < a) :
    preservationStiffness (expSaturationReliability (fun κ ↦ a * κ)) (linearReferenceOptimum a) =
      resourceOdds (linearReferenceOptimum a) := by
  have hk := linearReferenceOptimum_mem_Ioo_half ha
  rw [preservationStiffness_linear_eq ha.ne' hk.1.ne', resourceOdds_def,
    exp_mul_linearReferenceOptimum ha]
  field_simp [ha.ne', hk.1.ne']
  ring

/-- Global optimality of $\kappa^*(a)$ on $[0, 1]$ for the linear reference regime
$g(\kappa) = a\kappa$ ($a > 0$). -/
theorem isMaxOn_Icc_linearReferenceOptimum {a : ℝ} (ha : 0 < a) :
    IsMaxOn (effectiveThroughput (expSaturationReliability (fun κ ↦ a * κ)))
      (Set.Icc 0 1) (linearReferenceOptimum a) := by
  set R := expSaturationReliability (fun κ ↦ a * κ)
  set f := effectiveThroughput R
  set k0 := linearReferenceOptimum a
  have hk0 : k0 ∈ Set.Ioo 0 (1 / 2) := linearReferenceOptimum_mem_Ioo_half ha
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (a * Real.exp (-a * x)) x := fun x ↦ by
    have hg : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    simpa [R, neg_mul] using hasDerivAt_expSaturationReliability hg
  have hf_deriv : ∀ x : ℝ,
      HasDerivAt f ((1 + a * (1 - x)) * Real.exp (-a * x) - 1) x := fun x ↦ by
    refine (hasDerivAt_effectiveThroughput (hR_deriv x)).congr_deriv ?_
    simp only [R, expSaturationReliability_def]
    ring_nf
  have hf'_zero : (1 + a * (1 - k0)) * Real.exp (-a * k0) - 1 = 0 := by
    have hexp : Real.exp (a * k0) = a * (1 - k0) + 1 := exp_mul_linearReferenceOptimum ha
    have hneg : Real.exp (-a * k0) = (Real.exp (a * k0))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hneg]
    have hpos : 0 < Real.exp (a * k0) := Real.exp_pos (a * k0)
    rw [hexp] at hpos ⊢
    field_simp [hpos.ne']
    ring
  have hf'_pos_left : ∀ x ∈ Set.Ioo 0 k0, 0 < (1 + a * (1 - x)) * Real.exp (-a * x) - 1 := by
    intro x hx
    have h1 : 1 + a * (1 - k0) < 1 + a * (1 - x) := by nlinarith [hx.2]
    have h2 : Real.exp (-a * k0) < Real.exp (-a * x) := Real.exp_lt_exp.mpr (by nlinarith [hx.2])
    have h3 : 0 < 1 + a * (1 - k0) := by nlinarith [hk0.2]
    have h4 : 0 < Real.exp (-a * k0) := Real.exp_pos (-a * k0)
    nlinarith
  have hf'_neg_right : ∀ x ∈ Set.Ioo k0 1, (1 + a * (1 - x)) * Real.exp (-a * x) - 1 < 0 := by
    intro x hx
    have h1 : 1 + a * (1 - x) < 1 + a * (1 - k0) := by nlinarith [hx.1]
    have h2 : Real.exp (-a * x) < Real.exp (-a * k0) := Real.exp_lt_exp.mpr (by nlinarith [hx.1])
    have h3 : 0 ≤ 1 + a * (1 - x) := by nlinarith [hx.2]
    have h4 : 0 < Real.exp (-a * x) := Real.exp_pos (-a * x)
    nlinarith
  intro x hx
  rcases lt_trichotomy x k0 with hlt | rfl | hgt
  · have hmono : MonotoneOn f (Set.Icc 0 k0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 k0)
        (fun z _ ↦ (hf_deriv z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro z hz
      rw [(hf_deriv z).deriv]
      exact (hf'_pos_left z hz).le
    exact hmono ⟨hx.1, hlt.le⟩ ⟨hk0.1.le, le_refl k0⟩ hlt.le
  · exact le_rfl
  · have hanti : AntitoneOn f (Set.Icc k0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc k0 1)
        (fun z _ ↦ (hf_deriv z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hf_deriv z).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro z hz
      rw [(hf_deriv z).deriv]
      exact (hf'_neg_right z hz).le
    exact hanti ⟨le_refl k0, by linarith [hk0.2]⟩ ⟨hgt.le, hx.2⟩ hgt.le

/-- Uniqueness of the interior global maximizer in the linear reference regime: any interior
local maximizer $\kappa^* \in (0, 1)$ of $T_{\mathrm{eff}}$ for $g(\kappa) = a\kappa$ ($a > 0$)
equals `linearReferenceOptimum a`. -/
theorem eq_linearReferenceOptimum_of_isLocalMax {a κ : ℝ} (ha : 0 < a)
    (hκ : κ ∈ Set.Ioo 0 1)
    (hmax : IsLocalMax (effectiveThroughput (expSaturationReliability (fun x ↦ a * x))) κ) :
    κ = linearReferenceOptimum a := by
  have hg : HasDerivAt (fun x : ℝ ↦ a * x) a κ := by
    simpa using (hasDerivAt_id κ).const_mul a
  have hR := hasDerivAt_expSaturationReliability hg
  have hRpos : 0 < expSaturationReliability (fun x ↦ a * x) κ :=
    (expSaturationReliability_mem_Ioo (mul_pos ha hκ.1)).1
  have hid := stiffness_odds_identity_of_isLocalMax hκ hmax hR hRpos.ne'
  rw [preservationStiffness_linear_eq ha.ne' hκ.1.ne'] at hid
  have hexp_eq : Real.exp (a * κ) = a * (1 - κ) + 1 := by
    field_simp [ha.ne', hκ.1.ne'] at hid
    linarith
  have hw_eq : (a * (1 - κ) + 1) * Real.exp (a * (1 - κ) + 1) = Real.exp (a + 1) := by
    have hadd : Real.exp (a * κ) * Real.exp (Real.exp (a * κ)) =
        Real.exp (a * κ + Real.exp (a * κ)) := (Real.exp_add _ _).symm
    rw [← hexp_eq, hadd, hexp_eq]
    congr 1
    ring
  have hexp_pos : 0 < Real.exp (a + 1) := Real.exp_pos (a + 1)
  have heneg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_nonneg : -Real.exp (-1) ≤ Real.exp (a + 1) := by linarith
  have hw : Real.lambertW (Real.exp (a + 1)) = a * (1 - κ) + 1 :=
    (Real.lambertW_eq_iff hexp_nonneg (by nlinarith [hκ.2])).mpr hw_eq
  rw [linearReferenceOptimum_def, hw]
  field_simp [ha.ne']
  ring

/-- Conditional lower bound $\kappa^*(a) \ge 1 / (1 + c(a))$ for the linear reference regime
$g(\kappa) = a\kappa$ ($a > 0$). -/
theorem linearReferenceOptimum_lower_bound {a : ℝ} (ha : 0 < a) :
    1 / (1 + linearReferenceCutoff a) ≤ linearReferenceOptimum a := by
  have hk := linearReferenceOptimum_mem_Ioo_half ha
  have hid := stiffness_odds_linearReferenceOptimum ha
  have hmono : preservationStiffness (expSaturationReliability (fun κ ↦ a * κ))
      (linearReferenceOptimum a) ≤ linearReferenceCutoff a := by
    rw [preservationStiffness_linear_eq ha.ne' hk.1.ne', linearReferenceCutoff_def]
    exact (exp_sub_one_div_strictMonoOn (mul_pos ha hk.1) (half_pos ha)
      (by nlinarith [hk.2])).le
  rw [hid, resourceOdds_def, div_le_iff₀ hk.1] at hmono
  have hc_pos : 0 < 1 + linearReferenceCutoff a := by
    linarith [one_lt_linearReferenceCutoff ha]
  rw [div_le_iff₀ hc_pos]
  nlinarith

/-- The optimal maintenance fraction $\kappa^*(a)$ is strictly decreasing in the rate parameter
$a > 0$: more efficient error suppression achieves target reliability with less maintenance. -/
theorem linearReferenceOptimum_strictAntiOn :
    StrictAntiOn linearReferenceOptimum (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hka := linearReferenceOptimum_mem_Ioo_half ha0
  have hkb := linearReferenceOptimum_mem_Ioo_half hb0
  by_contra hle
  push Not at hle
  have h1 : a * linearReferenceOptimum a < b * linearReferenceOptimum b :=
    calc
      a * linearReferenceOptimum a < b * linearReferenceOptimum a :=
        mul_lt_mul_of_pos_right hab hka.1
      _ ≤ b * linearReferenceOptimum b :=
        mul_le_mul_of_nonneg_left hle hb0.le
  have h2 : (Real.exp (a * linearReferenceOptimum a) - 1) / (a * linearReferenceOptimum a) <
      (Real.exp (b * linearReferenceOptimum b) - 1) / (b * linearReferenceOptimum b) :=
    exp_sub_one_div_strictMonoOn (mul_pos ha0 hka.1) (mul_pos hb0 hkb.1) h1
  rw [← preservationStiffness_linear_eq ha0.ne' hka.1.ne',
    ← preservationStiffness_linear_eq hb0.ne' hkb.1.ne',
    stiffness_odds_linearReferenceOptimum ha0,
    stiffness_odds_linearReferenceOptimum hb0] at h2
  have h3 : resourceOdds (linearReferenceOptimum b) ≤ resourceOdds (linearReferenceOptimum a) :=
    resourceOdds_strictAntiOn.antitoneOn hka.1 hkb.1 hle
  linarith

/-! ### 30–50% Preservation Band, Smooth Saturation, and Figure 1 Benchmark -/

private theorem exp_one_bounds :
    (271828 / 100000 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 271829 / 100000 := by
  refine ⟨?_, ?_⟩
  · have hpos := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpos
    norm_num at hpos
    linarith
  · have hhi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)
      (by norm_num : 0 < 10)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hhi
    norm_num at hhi
    linarith

private theorem exp_two_bounds :
    (738904 / 100000 : ℝ) ≤ Real.exp 2 ∧ Real.exp 2 ≤ 738911 / 100000 := by
  have he2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he2_eq]
  have hlo := exp_one_bounds.1
  have hhi := exp_one_bounds.2
  have hpos := (Real.exp_pos 1).le
  refine ⟨?_, ?_⟩ <;> nlinarith

private theorem lambertW_exp_four_lt :
    Real.lambertW (Real.exp 4) < 2928 / 1000 := by
  have hexp_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have heneg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_nonneg : -Real.exp (-1) ≤ Real.exp 4 := by linarith
  have he4_lt : Real.exp 4 < 5460 / 100 := by
    have he4_eq : Real.exp 4 = (Real.exp 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4_eq]
    have hhi := exp_two_bounds.2
    have hpos := (Real.exp_pos 2).le
    nlinarith
  have h927_gt : (25269 / 10000 : ℝ) < Real.exp (927 / 1000) := by
    have hpos := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 927 / 1000) 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpos
    norm_num at hpos
    linarith
  have h2927_gt : (18671 / 1000 : ℝ) < Real.exp (2927 / 1000) := by
    have hsplit : Real.exp (2927 / 1000) = Real.exp 2 * Real.exp (927 / 1000) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit]
    have hlo := exp_two_bounds.1
    have hm1 := mul_lt_mul_of_pos_left h927_gt (Real.exp_pos 2)
    have hm2 := mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 25269 / 10000)
    linarith
  have hle : Real.lambertW (Real.exp 4) ≤ 2927 / 1000 := by
    rw [Real.lambertW_le_iff hexp_nonneg (by norm_num)]
    have hm := mul_lt_mul_of_pos_left h2927_gt (by norm_num : (0 : ℝ) < 2927 / 1000)
    linarith
  linarith

/-- **30–50% Preservation Band (`\ref{sec:convergence}`, Section 5)**: for any system in the
linear reference regime operating near or below the upper thermodynamic efficiency frontier
$a \in (0, 3]$ (and in particular on $a \in [2, 3]$), the unique optimal maintenance fraction
$\kappa^*(a)$ lies strictly inside $(0.30, 0.50) \subset [0.30, 0.50]$. -/
theorem preservation_band_of_frontier {a : ℝ} (ha0 : 0 < a) (ha3 : a ≤ 3) :
    linearReferenceOptimum a ∈ Set.Ioo (3 / 10) (1 / 2) := by
  have hk := linearReferenceOptimum_mem_Ioo_half ha0
  refine ⟨?_, hk.2⟩
  have hanti : linearReferenceOptimum 3 ≤ linearReferenceOptimum a :=
    linearReferenceOptimum_strictAntiOn.antitoneOn ha0 (by norm_num) ha3
  have hk3 : 357 / 1000 < linearReferenceOptimum 3 := by
    rw [linearReferenceOptimum_def]
    have hw := lambertW_exp_four_lt
    linarith
  linarith

/-- Figure 1 (`\ref{fig:equilibrium}`) benchmark for $a = 2$: $\kappa^*(2) \in (0.395, 0.397)$
and $\mathcal{S}_{\kappa^*(2)} \in (1.51, 1.54)$ (matching the plotted intersection
$(0.396, 1.525)$). -/
theorem fig1_benchmark_a2 :
    linearReferenceOptimum 2 ∈ Set.Ioo (395 / 1000) (397 / 1000) ∧
      preservationStiffness (expSaturationReliability (fun κ ↦ 2 * κ))
        (linearReferenceOptimum 2) ∈ Set.Ioo (151 / 100) (154 / 100) := by
  have hexp_pos : 0 < Real.exp 3 := Real.exp_pos 3
  have heneg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_nonneg : -Real.exp (-1) ≤ Real.exp 3 := by linarith
  have he3_eq : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he3_lo : (200854 / 10000 : ℝ) < Real.exp 3 := by
    rw [he3_eq]
    have h1 := exp_two_bounds.1
    have h2 := exp_one_bounds.1
    nlinarith [Real.exp_pos 2, Real.exp_pos 1]
  have he3_hi : Real.exp 3 < 200858 / 10000 := by
    rw [he3_eq]
    have h1 := exp_two_bounds.2
    have h2 := exp_one_bounds.2
    nlinarith [Real.exp_pos 2, Real.exp_pos 1]
  have he207_lt : Real.exp (207 / 1000) < 123000 / 100000 := by
    have hhi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 207 / 1000)
      (by norm_num : (207 / 1000 : ℝ) ≤ 1) (by norm_num : 0 < 5)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hhi
    norm_num at hhi
    linarith
  have he2207_lt : Real.exp (2207 / 1000) < 90890 / 10000 := by
    have hsplit : Real.exp (2207 / 1000) = Real.exp 2 * Real.exp (207 / 1000) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit]
    have hhi := exp_two_bounds.2
    have hm1 := mul_lt_mul_of_pos_left he207_lt (Real.exp_pos 2)
    have hm2 := mul_le_mul_of_nonneg_right hhi (by norm_num : (0 : ℝ) ≤ 123000 / 100000)
    linarith
  have he209_gt : (123244 / 100000 : ℝ) < Real.exp (209 / 1000) := by
    have hpos := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 209 / 1000) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpos
    norm_num at hpos
    linarith
  have he2209_gt : (91065 / 10000 : ℝ) < Real.exp (2209 / 1000) := by
    have hsplit : Real.exp (2209 / 1000) = Real.exp 2 * Real.exp (209 / 1000) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit]
    have hlo := exp_two_bounds.1
    have hm1 := mul_lt_mul_of_pos_left he209_gt (Real.exp_pos 2)
    have hm2 := mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 123244 / 100000)
    linarith
  have hw_lo : (2206 / 1000 : ℝ) < Real.lambertW (Real.exp 3) := by
    have hm := mul_lt_mul_of_pos_left he2207_lt (by norm_num : (0 : ℝ) < 2207 / 1000)
    have hmul : (2207 / 1000 : ℝ) * Real.exp (2207 / 1000) ≤ Real.exp 3 := by linarith
    have hle : (2207 / 1000 : ℝ) ≤ Real.lambertW (Real.exp 3) :=
      (Real.le_lambertW_iff hexp_nonneg (by norm_num)).mpr hmul
    linarith
  have hw_hi : Real.lambertW (Real.exp 3) < 2210 / 1000 := by
    have hm := mul_lt_mul_of_pos_left he2209_gt (by norm_num : (0 : ℝ) < 2209 / 1000)
    have hmul : Real.exp 3 ≤ (2209 / 1000 : ℝ) * Real.exp (2209 / 1000) := by linarith
    have hle : Real.lambertW (Real.exp 3) ≤ 2209 / 1000 :=
      (Real.lambertW_le_iff hexp_nonneg (by norm_num)).mpr hmul
    linarith
  have hk_bounds : linearReferenceOptimum 2 ∈ Set.Ioo (395 / 1000) (397 / 1000) := by
    rw [linearReferenceOptimum_def]
    constructor <;> linarith
  refine ⟨hk_bounds, ?_⟩
  rw [stiffness_odds_linearReferenceOptimum (by norm_num), resourceOdds_def]
  constructor
  · rw [lt_div_iff₀ (by linarith [hk_bounds.1])]
    linarith [hk_bounds.2]
  · rw [div_lt_iff₀ (by linarith [hk_bounds.1])]
    linarith [hk_bounds.1]

/-- Smooth-saturation stiffness bound (Definition 2, Section 4): if a system in the
diminishing-returns regime satisfies $g'(0) > 0$, $g'(1/2) > 0$, and $g'(0) / g'(1/2) \le M$,
then $\mathcal{S}_{1/2} \le M \cdot c(g'(0))$. -/
theorem smooth_saturation_stiffness_half_le {g : ℝ → ℝ} {M : ℝ}
    (hs : IsSmoothSaturation g M)
    (hg0_deriv : HasDerivAt g (deriv g 0) 0)
    (hg_half_deriv : HasDerivAt g (deriv g (1 / 2)) (1 / 2)) :
    preservationStiffness (expSaturationReliability g) (1 / 2) ≤
      M * linearReferenceCutoff (deriv g 0) := by
  have hslope : g (1 / 2) - g 0 ≤ deriv g 0 * (1 / 2 - 0) := by
    have hsec : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        g (1 / 2) - g 0 ≤ (1 / 2) * slope g 0 (t * (1 / 2)) := by
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
      have hh_mem : (1 / 2 : ℝ) ∈ Set.Ici 0 := by norm_num
      have hconv := hs.concaveOn.2 h0_mem hh_mem
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv
      rw [slope_def_field, sub_zero]
      have ht_half : 0 < t * (1 / 2) := mul_pos ht.1 (by norm_num)
      rw [mul_div_assoc', le_div_iff₀ ht_half]
      nlinarith
    have ht_tendsto : Tendsto (fun t : ℝ ↦ t * (1 / 2)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : ContinuousAt (fun t : ℝ ↦ t * (1 / 2)) 0 :=
          continuousAt_id.mul continuousAt_const
        have hwithin : ContinuousWithinAt (fun t : ℝ ↦ t * (1 / 2)) (Set.Ioi 0) 0 :=
          h0.continuousWithinAt
        rw [ContinuousWithinAt, zero_mul] at hwithin
        exact hwithin
      · filter_upwards [eventually_nhdsWithin_of_forall (fun t (ht : 0 < t) ↦ ht)] with t ht
        exact (mul_pos ht (by norm_num)).ne'
    have hlim : Tendsto (fun t : ℝ ↦ (1 / 2) * slope g 0 (t * (1 / 2))) (𝓝[>] 0)
        (𝓝 ((1 / 2) * deriv g 0)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hg0_deriv).comp ht_tendsto).const_mul (1 / 2)
    have hle_lim : (1 / 2) * (g (1 / 2) - g 0) ≤ (1 / 2) * ((1 / 2) * deriv g 0) := by
      have hlim2 : Tendsto (fun t : ℝ ↦ (1 / 2) * ((1 / 2) * slope g 0 (t * (1 / 2)))) (𝓝[>] 0)
          (𝓝 ((1 / 2) * ((1 / 2) * deriv g 0))) := hlim.const_mul (1 / 2)
      refine ge_of_tendsto hlim2 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have := hsec t ht
      linarith
    linarith
  rw [hs.zero_eq, sub_zero, sub_zero] at hslope
  have hg_half_le : g (1 / 2) ≤ deriv g 0 / 2 := by linarith
  have hexp_le : Real.exp (g (1 / 2)) - 1 ≤ Real.exp (deriv g 0 / 2) - 1 := by
    linarith [Real.exp_le_exp.mpr hg_half_le]
  have hratio : deriv g 0 ≤ M * deriv g (1 / 2) :=
    (div_le_iff₀ hs.deriv_half_pos).mp hs.rate_ratio_le
  rw [preservationStiffness_expSaturation_eq (by norm_num) hg_half_deriv hs.deriv_half_pos.ne',
    linearReferenceCutoff_def]
  have hden1 : 0 < (1 / 2 : ℝ) * deriv g (1 / 2) := mul_pos (by norm_num) hs.deriv_half_pos
  have hden2 : 0 < deriv g 0 / 2 := half_pos hs.deriv_zero_pos
  rw [div_le_iff₀ hden1]
  have hmul_le : M * ((Real.exp (deriv g 0 / 2) - 1) / (deriv g 0 / 2)) *
      ((1 / 2) * deriv g (1 / 2)) =
      (Real.exp (deriv g 0 / 2) - 1) * (M * deriv g (1 / 2) / deriv g 0) := by
    field_simp [hs.deriv_zero_pos.ne']
  rw [hmul_le]
  have hratio_ge : 1 ≤ M * deriv g (1 / 2) / deriv g 0 :=
    (one_le_div hs.deriv_zero_pos).mpr hratio
  have hexp_nonneg : 0 ≤ Real.exp (deriv g 0 / 2) - 1 := by
    linarith [Real.one_le_exp hden2.le]
  nlinarith

end Papers.arxiv_2602_06046
