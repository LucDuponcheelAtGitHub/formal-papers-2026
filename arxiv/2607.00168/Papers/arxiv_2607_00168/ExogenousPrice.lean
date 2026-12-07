module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjin Tong, Luca-Andrei Manea, "Data
   Sharing and Competition in Learning-by-Deploying Industries: Insights from Robotics and
   Beyond", arXiv:2607.00168 (v1), https://arxiv.org/abs/2607.00168. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2607_00168.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exogenous-Price Baseline Model for Learning-by-Deploying Industries

Formalization of the two-period exogenous-price baseline model in Section 3
of Tong and Manea (`arXiv:2607.00168v1`), proved under standard Lean axioms:

1. **Period-2 capacity rule and reduced-form continuation value**:
   - Uniqueness and interiority of the optimal period-2 capacity rule `period2OptCap` on
     `Set.Ici K₁` (`period2OptCap_gt`, `isMaxOn_period2ExogenousProfit_period2OptCap`,
     `eq_period2OptCap_of_isMaxOn`, `twoPeriodExogenousProfit_period2OptCap`).
   - Derivative and monotonicity of the continuation value `contValue` (`hasDerivAt_contValue`,
     `monotoneOn_contValue`, `strictMonoOn_contValue`), reduced-form first-order derivatives
     (`hasDerivAt_valNF`, `hasDerivAt_valNP_left`, `hasDerivAt_valSP`), FOC differences
     (`focSP_sub_focNP`, `focNP_sub_focNF`), and the symmetric Pooled Nash equilibrium bridge
     (`isNashEquilibriumOn_valNP`).
2. **Welfare ladder, underinvestment, capacity reversal, and welfare wedges**:
   - Welfare-ladder lemma (`valNF_eqCapNF1_le_valSP_eqCapNP1`, `valNF_eqCapNF1_lt_valSP_eqCapNP1`)
     and dynamic welfare ladder (`welfareNF_le_welfareNP`, `welfareNP_le_welfareSP`,
     `welfareNF_lt_welfareNP`, `welfareNP_lt_welfareSP`).
   - Strategic underinvestment of Pooled Nash relative to the Pooled Social Planner in both
     periods (`eqCapNP1_le_eqCapSP1`, `eqCapNP2_le_eqCapSP2`, `eqCapNP1_lt_eqCapSP1`,
     `eqCapNP2_lt_eqCapSP2`, `deriv_pos_of_strictMonoOn_of_concaveOn`).
   - Capacity-reversal sign test (`eqCapNP1_gt_eqCapNF1_iff`, `eqCapNP1_eq_eqCapNF1_iff`,
     `eqCapNP1_lt_eqCapNF1_iff`) and welfare-wedge characterization (`welfareWedgePool_nonneg`,
     `welfareWedgeCoord_nonneg`, `eqCap_const_eq`, `welfareWedgePool_eq_zero_of_const`,
     `welfareWedgeCoord_eq_zero_of_const`, `welfareWedgePool_pos`, `welfareWedgeCoord_pos`).
3. **Intended-domain instantiations and sign-reversal witnesses**:
   - Regularity, strict monotonicity, strict concavity, boundedness, and $C^2$ smoothness of
     `saturatingLearningCurve` (`isRegularExogenous_saturatingLearningCurve`) and constant
     learning (`isRegularExogenous_const_one`), together with explicit positive and negative
     witnesses for `reversalSignTest` (`reversalSignTest_sign_indeterminacy`).

## Main declarations

- `Papers.arxiv_2607_00168.period2OptCap_gt`,
  `Papers.arxiv_2607_00168.isMaxOn_period2ExogenousProfit_period2OptCap`,
  `Papers.arxiv_2607_00168.eq_period2OptCap_of_isMaxOn`,
  `Papers.arxiv_2607_00168.twoPeriodExogenousProfit_period2OptCap`.
- `Papers.arxiv_2607_00168.hasDerivAt_contValue`,
  `Papers.arxiv_2607_00168.monotoneOn_contValue`,
  `Papers.arxiv_2607_00168.strictMonoOn_contValue`,
  `Papers.arxiv_2607_00168.hasDerivAt_valNF`,
  `Papers.arxiv_2607_00168.hasDerivAt_valNP_left`,
  `Papers.arxiv_2607_00168.hasDerivAt_valSP`,
  `Papers.arxiv_2607_00168.isNashEquilibriumOn_valNP`.
- `Papers.arxiv_2607_00168.valNF_eqCapNF1_le_valSP_eqCapNP1`,
  `Papers.arxiv_2607_00168.welfareNF_le_welfareNP`,
  `Papers.arxiv_2607_00168.welfareNP_le_welfareSP`,
  `Papers.arxiv_2607_00168.eqCapNP1_le_eqCapSP1`,
  `Papers.arxiv_2607_00168.eqCapNP2_le_eqCapSP2`,
  `Papers.arxiv_2607_00168.eqCapNP1_gt_eqCapNF1_iff`,
  `Papers.arxiv_2607_00168.welfareWedgePool_nonneg`,
  `Papers.arxiv_2607_00168.welfareWedgeCoord_nonneg`,
  `Papers.arxiv_2607_00168.welfareWedgePool_pos`,
  `Papers.arxiv_2607_00168.welfareWedgeCoord_pos`.
- `Papers.arxiv_2607_00168.isRegularExogenous_saturatingLearningCurve`,
  `Papers.arxiv_2607_00168.isRegularExogenous_const_one`,
  `Papers.arxiv_2607_00168.reversalSignTest_sign_indeterminacy`.

## Source correspondence

- Lemma 1 (`main.tex`, lines 132–142 and 567–571):
  `period2OptCap_gt`, `isMaxOn_period2ExogenousProfit_period2OptCap`,
  `eq_period2OptCap_of_isMaxOn`, `twoPeriodExogenousProfit_period2OptCap`.
- Equations (1)–(7) (`main.tex`, lines 143–207):
  `hasDerivAt_contValue`, `monotoneOn_contValue`, `strictMonoOn_contValue`, `valNP_diag`,
  `hasDerivAt_valNF`, `hasDerivAt_valNP_left`, `hasDerivAt_valSP`, `focSP_sub_focNP`,
  `focNP_sub_focNF`, `isNashEquilibriumOn_valNP`.
- Lemma 2 (`main.tex`, lines 216–222 and 572–598): `valNF_eqCapNF1_le_valSP_eqCapNP1`,
  `valNF_eqCapNF1_lt_valSP_eqCapNP1`.
- Proposition 1 (`main.tex`, lines 226–232 and 611–615): `welfareNF_le_welfareNP`,
  `welfareNP_le_welfareSP`, `welfareNF_lt_welfareNP`, `welfareNP_lt_welfareSP`.
- Proposition 2 (`main.tex`, lines 234–242 and 617–638): `deriv_pos_of_strictMonoOn_of_concaveOn`,
  `eqCapNP1_le_eqCapSP1`, `eqCapNP2_le_eqCapSP2`, `eqCapNP1_lt_eqCapSP1`, `eqCapNP2_lt_eqCapSP2`.
- Proposition 3 (`main.tex`, lines 244–259 and 640–644): `eqCapNP1_gt_eqCapNF1_iff`,
  `eqCapNP1_eq_eqCapNF1_iff`, `eqCapNP1_lt_eqCapNF1_iff`.
- Proposition 4 (`main.tex`, lines 265–278 and 646–651): `welfareWedgePool_nonneg`,
  `welfareWedgeCoord_nonneg`, `eqCap_const_eq`, `welfareWedgePool_eq_zero_of_const`,
  `welfareWedgeCoord_eq_zero_of_const`, `welfareWedgePool_pos`, `welfareWedgeCoord_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00168

section PrivateHelpers

/-- Algebraic simplification `r ^ 2 / (2 * c₂) * (2 * a) = r ^ 2 / c₂ * a` valid for all `c₂`. -/
private theorem sq_div_two_mul_twice (r c₂ a : ℝ) :
    r ^ 2 / (2 * c₂) * (2 * a) = r ^ 2 / c₂ * a := by
  have hhalf : (2 : ℝ)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  calc
    r ^ 2 / (2 * c₂) * (2 * a)
        = r ^ 2 * c₂⁻¹ * ((2 : ℝ)⁻¹ * 2) * a := by
          rw [div_eq_mul_inv, mul_inv]
          ring
    _ = r ^ 2 / c₂ * a := by
          rw [hhalf, mul_one, div_eq_mul_inv]

/-- Unified derivative for the reduced two-period objective
$z \mapsto r \eta(0) z - \frac{c_1}{2} z^2 + \delta \phi(z, \alpha z + \beta)$. -/
private theorem hasDerivAt_reducedObj {r c₁ c₂ δ α β x η' : ℝ} {η : ℝ → ℝ}
    (hη : HasDerivAt η η' (α * x + β)) :
    HasDerivAt
      (fun z ↦ r * η 0 * z - (c₁ / 2) * z ^ 2 + δ * contValue r c₂ η z (α * z + β))
      (r * η 0 - c₁ * x +
        δ * (r * (η (α * x + β) + α * x * η') + α * r ^ 2 / c₂ * η (α * x + β) * η'))
      x := by
  have haff : HasDerivAt (fun z : ℝ ↦ α * z + β) α x := by
    simpa using ((hasDerivAt_id' x).const_mul α).fun_add (hasDerivAt_const x β)
  have hη_comp : HasDerivAt (fun z ↦ η (α * z + β)) (η' * α) x :=
    HasDerivAt.comp x hη haff
  have hlin : HasDerivAt (fun z ↦ r * η 0 * z) (r * η 0) x := by
    simpa using (hasDerivAt_id' x).const_mul (r * η 0)
  have hquad : HasDerivAt (fun z ↦ (c₁ / 2) * z ^ 2)
      ((c₁ / 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id' x).fun_pow 2).const_mul (c₁ / 2)
  have hrz : HasDerivAt (fun z ↦ r * z) r x := by
    simpa using (hasDerivAt_id' x).const_mul r
  have hphi_K : HasDerivAt (fun z ↦ r * z * η (α * z + β))
      (r * η (α * x + β) + r * x * (η' * α)) x :=
    hrz.fun_mul hη_comp
  have hphi_N : HasDerivAt (fun z ↦ r ^ 2 / (2 * c₂) * (η (α * z + β)) ^ 2)
      (r ^ 2 / (2 * c₂) * (((2 : ℕ) : ℝ) * η (α * x + β) ^ (2 - 1) * (η' * α))) x :=
    (hη_comp.fun_pow 2).const_mul (r ^ 2 / (2 * c₂))
  have hphi : HasDerivAt (fun z ↦ contValue r c₂ η z (α * z + β))
      ((r * η (α * x + β) + r * x * (η' * α)) +
        r ^ 2 / (2 * c₂) * (((2 : ℕ) : ℝ) * η (α * x + β) ^ (2 - 1) * (η' * α))) x := by
    simpa only [contValue_def] using hphi_K.fun_add hphi_N
  have htot := (hlin.fun_sub hquad).fun_add (hphi.const_mul δ)
  have hquad_eq : (c₁ / 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1) = c₁ * x := by
    norm_num
    ring
  have hquad2_eq : r ^ 2 / (2 * c₂) * (((2 : ℕ) : ℝ) * η (α * x + β) ^ (2 - 1) * (η' * α)) =
      α * r ^ 2 / c₂ * η (α * x + β) * η' := by
    norm_num
    calc
      r ^ 2 / (2 * c₂) * (2 * η (α * x + β) * (η' * α))
          = r ^ 2 / (2 * c₂) * (2 * (η (α * x + β) * η' * α)) := by ring
      _ = r ^ 2 / c₂ * (η (α * x + β) * η' * α) := sq_div_two_mul_twice _ _ _
      _ = α * r ^ 2 / c₂ * η (α * x + β) * η' := by ring
  have heq : r * η 0 - (c₁ / 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1) +
      δ * ((r * η (α * x + β) + r * x * (η' * α)) +
        r ^ 2 / (2 * c₂) * (((2 : ℕ) : ℝ) * η (α * x + β) ^ (2 - 1) * (η' * α))) =
      r * η 0 - c₁ * x +
        δ * (r * (η (α * x + β) + α * x * η') + α * r ^ 2 / c₂ * η (α * x + β) * η') := by
    rw [hquad_eq, hquad2_eq]
    ring
  exact heq ▸ htot

/-- Interior stationary point of a strictly concave function on `[0, ∞)` is a global maximizer
on `[0, ∞)`. -/
private theorem isMaxOn_Ici_of_strictConcaveOn_of_hasDerivAt_zero {f : ℝ → ℝ} {x : ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (hx : 0 < x) (hd : HasDerivAt f 0 x) :
    IsMaxOn f (Set.Ici (0 : ℝ)) x := by
  rw [isMaxOn_iff]
  intro y hy
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := hx.le
  have hfd : DifferentiableAt ℝ f x := hd.differentiableAt
  have hderiv : deriv f x = 0 := hd.deriv
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hsl : deriv f x ≤ slope f y x := hf.concaveOn.deriv_le_slope hy hx_mem hyx hfd
    rw [hderiv, slope_def_field] at hsl
    have hsub : 0 < x - y := sub_pos.mpr hyx
    rw [le_div_iff₀ hsub, zero_mul] at hsl
    linarith
  · exact le_rfl
  · have hsl : slope f x y ≤ deriv f x := hf.concaveOn.slope_le_deriv hx_mem hy hxy hfd
    rw [hderiv, slope_def_field] at hsl
    have hsub : 0 < y - x := sub_pos.mpr hxy
    rw [div_le_iff₀ hsub, zero_mul] at hsl
    linarith

/-- Strict concavity on `[0, ∞)` from a derivative `g` that is strictly antitone on `(0, ∞)`. -/
private theorem strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn {F g : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt F (g x) x)
    (hanti : StrictAntiOn g (Set.Ioi (0 : ℝ))) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) F := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici (0 : ℝ))
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(hd x (le_of_lt hx)).deriv, (hd y (le_of_lt hy)).deriv]
  exact hanti hx hy hxy

/-- If `f` is strictly antitone on `(0, ∞)`, `f x ≥ 0`, and `f y = 0` for `x, y > 0`, then
`x ≤ y`. -/
private theorem le_of_strictAntiOn_Ioi_of_root {f : ℝ → ℝ} {x y : ℝ}
    (hf : StrictAntiOn f (Set.Ioi (0 : ℝ))) (hx : 0 < x) (hy : 0 < y)
    (hfx : 0 ≤ f x) (hfy : f y = 0) :
    x ≤ y := by
  by_contra! hgt
  have hlt : f x < f y := hf hy hx hgt
  linarith

/-- If `f` is strictly antitone on `(0, ∞)`, `f x > 0`, and `f y = 0` for `x, y > 0`, then
`x < y`. -/
private theorem lt_of_strictAntiOn_Ioi_of_root {f : ℝ → ℝ} {x y : ℝ}
    (hf : StrictAntiOn f (Set.Ioi (0 : ℝ))) (hx : 0 < x) (hy : 0 < y)
    (hfx : 0 < f x) (hfy : f y = 0) :
    x < y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt
  · exfalso
    linarith
  · exfalso
    have hlt : f x < f y := hf hy hx hgt
    linarith

/-- Existence and uniqueness of a positive root for a strictly antitone function on `(0, ∞)`
that changes sign on `[a, b]` (`0 < a < b`). -/
private theorem existsUnique_root_Ioi_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0) (hanti : StrictAntiOn f (Set.Ioi (0 : ℝ))) :
    ∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ f x = 0 := by
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hfb, hfa⟩
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx_mem.1
  refine ⟨x, ⟨hx_pos, hx_eq⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exfalso
    have := hanti hy.1 hx_pos hlt
    linarith [hy.2]
  · rfl
  · exfalso
    have := hanti hx_pos hy.1 hgt
    linarith [hy.2]

end PrivateHelpers

section Period2Rule

/-- Under positive revenue $r > 0$, positive expansion cost $c_2 > 0$, and positive period-2
productivity $\eta(N) > 0$, the optimal period-2 capacity strictly exceeds $K_1$, so the
irreversibility constraint $K_2 \ge K_1$ is slack. -/
theorem period2OptCap_gt {r c₂ K₁ N : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hη : 0 < η N) :
    K₁ < period2OptCap r c₂ η K₁ N := by
  rw [period2OptCap_apply]
  have hpos : 0 < r * η N / c₂ := by positivity
  linarith

/-- Under positive revenue, expansion cost, and productivity, the optimal period-2 capacity belongs
to the feasible irreversibility set $[K_1, \infty)$. -/
theorem period2OptCap_mem_Ici {r c₂ K₁ N : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hη : 0 < η N) :
    period2OptCap r c₂ η K₁ N ∈ Set.Ici K₁ :=
  (period2OptCap_gt hr hc₂ hη).le

/-- Exact quadratic gap between `period2ExogenousProfit` at `period2OptCap` and at an arbitrary
period-2 capacity `K₂`. -/
private theorem period2ExogenousProfit_sub_eq {r c₂ K₁ N K₂ : ℝ} {η : ℝ → ℝ} (hc₂ : c₂ ≠ 0) :
    period2ExogenousProfit r c₂ η K₁ N (period2OptCap r c₂ η K₁ N) -
      period2ExogenousProfit r c₂ η K₁ N K₂ =
      (c₂ / 2) * (K₂ - period2OptCap r c₂ η K₁ N) ^ 2 := by
  simp only [period2ExogenousProfit_apply, period2OptCap_apply]
  field_simp
  ring

/-- For $c_2 > 0$, `period2OptCap r c₂ η K₁ N` maximizes `period2ExogenousProfit r c₂ η K₁ N` on
$[K_1, \infty)$. -/
theorem isMaxOn_period2ExogenousProfit_period2OptCap {r c₂ K₁ N : ℝ} {η : ℝ → ℝ}
    (hc₂ : 0 < c₂) :
    IsMaxOn (period2ExogenousProfit r c₂ η K₁ N) (Set.Ici K₁) (period2OptCap r c₂ η K₁ N) := by
  rw [isMaxOn_iff]
  intro K₂ _
  have hgap := period2ExogenousProfit_sub_eq (r := r) (K₁ := K₁) (N := N) (K₂ := K₂) (η := η)
    hc₂.ne'
  have hsq : 0 ≤ (c₂ / 2) * (K₂ - period2OptCap r c₂ η K₁ N) ^ 2 := by positivity
  linarith

/-- Joint feasibility and optimality of `period2OptCap` on $[K_1, \infty)$ when $r > 0$,
$c_2 > 0$, and $\eta(N) > 0$. -/
theorem period2OptCap_mem_and_isMaxOn {r c₂ K₁ N : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hη : 0 < η N) :
    period2OptCap r c₂ η K₁ N ∈ Set.Ici K₁ ∧
      IsMaxOn (period2ExogenousProfit r c₂ η K₁ N) (Set.Ici K₁) (period2OptCap r c₂ η K₁ N) :=
  ⟨period2OptCap_mem_Ici hr hc₂ hη, isMaxOn_period2ExogenousProfit_period2OptCap hc₂⟩

/-- Any period-2 capacity $K_2$ achieving at least the value of `period2OptCap` when $c_2 > 0$
must equal `period2OptCap`. -/
theorem eq_period2OptCap_of_le {r c₂ K₁ N K₂ : ℝ} {η : ℝ → ℝ}
    (hc₂ : 0 < c₂)
    (hle : period2ExogenousProfit r c₂ η K₁ N (period2OptCap r c₂ η K₁ N) ≤
      period2ExogenousProfit r c₂ η K₁ N K₂) :
    K₂ = period2OptCap r c₂ η K₁ N := by
  have hgap := period2ExogenousProfit_sub_eq (r := r) (K₁ := K₁) (N := N) (K₂ := K₂) (η := η)
    hc₂.ne'
  have hsq_nonpos : (c₂ / 2) * (K₂ - period2OptCap r c₂ η K₁ N) ^ 2 ≤ 0 := by linarith
  have hsq_zero : (K₂ - period2OptCap r c₂ η K₁ N) ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- Uniqueness of the optimal period-2 capacity on $[K_1, \infty)$ under $r > 0$, $c_2 > 0$,
and $\eta(N) > 0$. -/
theorem eq_period2OptCap_of_isMaxOn {r c₂ K₁ N K₂ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hη : 0 < η N)
    (hmax : IsMaxOn (period2ExogenousProfit r c₂ η K₁ N) (Set.Ici K₁) K₂) :
    K₂ = period2OptCap r c₂ η K₁ N :=
  eq_period2OptCap_of_le hc₂ (isMaxOn_iff.mp hmax _ (period2OptCap_mem_Ici hr hc₂ hη))

/-- Substituting the optimal period-2 capacity rule into `twoPeriodExogenousProfit` yields the
reduced-form objective written in terms of `contValue`. -/
theorem twoPeriodExogenousProfit_period2OptCap {r c₁ c₂ δ K₁ N : ℝ} {η : ℝ → ℝ}
    (hc₂ : c₂ ≠ 0) :
    twoPeriodExogenousProfit r c₁ c₂ δ η K₁ (period2OptCap r c₂ η K₁ N) N =
      r * η 0 * K₁ - (c₁ / 2) * K₁ ^ 2 + δ * contValue r c₂ η K₁ N := by
  simp only [twoPeriodExogenousProfit_apply, period2OptCap_apply, contValue_apply]
  field_simp
  ring

end Period2Rule

section ReducedFormAndNash

/-- Derivative of the optimized period-2 continuation value $\phi(K, N)$ with respect to the
learning state $N$. -/
theorem hasDerivAt_contValue {r c₂ K N η' : ℝ} {η : ℝ → ℝ}
    (hη : HasDerivAt η η' N) :
    HasDerivAt (fun N ↦ contValue r c₂ η K N) (η' * (r * K + r ^ 2 / c₂ * η N)) N := by
  have h1 : HasDerivAt (fun N ↦ r * K * η N) (r * K * η') N := hη.const_mul (r * K)
  have hpow : HasDerivAt (fun N ↦ (η N) ^ 2) (((2 : ℕ) : ℝ) * η N ^ (2 - 1) * η') N :=
    hη.fun_pow 2
  have h2 : HasDerivAt (fun N ↦ r ^ 2 / (2 * c₂) * (η N) ^ 2)
      (r ^ 2 / (2 * c₂) * (((2 : ℕ) : ℝ) * η N ^ (2 - 1) * η')) N :=
    hpow.const_mul (r ^ 2 / (2 * c₂))
  have hsum := h1.fun_add h2
  have heq : r * K * η' + r ^ 2 / (2 * c₂) * (((2 : ℕ) : ℝ) * η N ^ (2 - 1) * η') =
      η' * (r * K + r ^ 2 / c₂ * η N) := by
    norm_num
    rw [mul_assoc (2 : ℝ), sq_div_two_mul_twice]
    ring
  rw [contValue_def]
  exact heq ▸ hsum

/-- Difference factorization for `contValue` in the learning state $N$. -/
private theorem contValue_sub_eq {r c₂ K N₁ N₂ : ℝ} {η : ℝ → ℝ} :
    contValue r c₂ η K N₂ - contValue r c₂ η K N₁ =
      (η N₂ - η N₁) * (r * K + r ^ 2 / (2 * c₂) * (η N₂ + η N₁)) := by
  simp only [contValue_apply]
  ring

/-- For $r > 0$, $c_2 > 0$, $K \ge 0$, and $\eta \ge 0$ monotone on $[0, \infty)$, the continuation
value $N \mapsto \phi(K, N)$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_contValue {r c₂ K : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hK : 0 ≤ K)
    (hη_nonneg : ∀ N ∈ Set.Ici (0 : ℝ), 0 ≤ η N)
    (hη_mono : MonotoneOn η (Set.Ici (0 : ℝ))) :
    MonotoneOn (fun N ↦ contValue r c₂ η K N) (Set.Ici (0 : ℝ)) := by
  intro N₁ hN₁ N₂ hN₂ hle
  have hdiff : 0 ≤ η N₂ - η N₁ := sub_nonneg.mpr (hη_mono hN₁ hN₂ hle)
  have h1 : 0 ≤ r * K := mul_nonneg hr.le hK
  have h2 : 0 ≤ r ^ 2 / (2 * c₂) := div_nonneg (sq_nonneg r) (by positivity)
  have h3 : 0 ≤ η N₂ + η N₁ := add_nonneg (hη_nonneg N₂ hN₂) (hη_nonneg N₁ hN₁)
  have hfac : 0 ≤ r * K + r ^ 2 / (2 * c₂) * (η N₂ + η N₁) := add_nonneg h1 (mul_nonneg h2 h3)
  have hsub := contValue_sub_eq (r := r) (c₂ := c₂) (K := K) (N₁ := N₁) (N₂ := N₂) (η := η)
  linarith [mul_nonneg hdiff hfac]

/-- For $r > 0$, $c_2 > 0$, $K \ge 0$, and $\eta \ge 0$ strictly monotone on $[0, \infty)$, the
continuation value $N \mapsto \phi(K, N)$ is strictly monotone on $[0, \infty)$. -/
theorem strictMonoOn_contValue {r c₂ K : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hK : 0 ≤ K)
    (hη_nonneg : ∀ N ∈ Set.Ici (0 : ℝ), 0 ≤ η N)
    (hη_smono : StrictMonoOn η (Set.Ici (0 : ℝ))) :
    StrictMonoOn (fun N ↦ contValue r c₂ η K N) (Set.Ici (0 : ℝ)) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hdiff : 0 < η N₂ - η N₁ := sub_pos.mpr (hη_smono hN₁ hN₂ hlt)
  have h1 : 0 ≤ r * K := mul_nonneg hr.le hK
  have h2 : 0 < r ^ 2 / (2 * c₂) := div_pos (sq_pos_of_pos hr) (by positivity)
  have h3 : 0 < η N₂ + η N₁ := by
    have hN₁_nn : 0 ≤ η N₁ := hη_nonneg N₁ hN₁
    linarith [hη_smono hN₁ hN₂ hlt]
  have hfac : 0 < r * K + r ^ 2 / (2 * c₂) * (η N₂ + η N₁) :=
    add_pos_of_nonneg_of_pos h1 (mul_pos h2 h3)
  have hsub := contValue_sub_eq (r := r) (c₂ := c₂) (K := K) (N₁ := N₁) (N₂ := N₂) (η := η)
  linarith [mul_pos hdiff hfac]

/-- At symmetric play $(x, x)$, the per-firm Pooled Nash objective coincides with the per-firm
Pooled Social Planner objective: $V_i^{\mathrm{NP}}(x, x) = V_{\mathrm{SP}}(x)$. -/
theorem valNP_diag (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    valNP r c₁ c₂ δ η x x = valSP r c₁ c₂ δ η x := by
  simp only [valNP_apply, valSP_apply, two_mul]

/-- Derivative of the Fragmented Nash reduced objective $V_{\mathrm{NF}}$ at $x$. -/
theorem hasDerivAt_valNF {r c₁ c₂ δ x : ℝ} {η : ℝ → ℝ}
    (hη : DifferentiableAt ℝ η x) :
    HasDerivAt (valNF r c₁ c₂ δ η) (focNF r c₁ c₂ δ η x) x := by
  have hη1 : DifferentiableAt ℝ η (1 * x + 0) := by simpa using hη
  have hred := hasDerivAt_reducedObj (r := r) (c₁ := c₁) (c₂ := c₂) (δ := δ) (α := 1) (β := 0)
    (x := x) hη1.hasDerivAt
  have hfun : (fun z ↦ r * η 0 * z - (c₁ / 2) * z ^ 2 + δ * contValue r c₂ η z (1 * z + 0)) =
      valNF r c₁ c₂ δ η := by
    funext z
    simp [valNF_apply]
  have hval : r * η 0 - c₁ * x +
      δ * (r * (η (1 * x + 0) + 1 * x * deriv η (1 * x + 0)) +
        1 * r ^ 2 / c₂ * η (1 * x + 0) * deriv η (1 * x + 0)) =
      focNF r c₁ c₂ δ η x := by
    rw [focNF_apply]
    simp only [one_mul, add_zero]
  rw [← hfun, ← hval]
  exact hred

/-- Partial derivative of the Pooled Nash reduced objective $V_i^{\mathrm{NP}}(x_i, x)$ with
respect to own capacity $x_i$ evaluated at the symmetric point $x_i = x$. -/
theorem hasDerivAt_valNP_left {r c₁ c₂ δ x : ℝ} {η : ℝ → ℝ}
    (hη : DifferentiableAt ℝ η (2 * x)) :
    HasDerivAt (fun x_i ↦ valNP r c₁ c₂ δ η x_i x) (focNP r c₁ c₂ δ η x) x := by
  have hη1 : DifferentiableAt ℝ η (1 * x + x) := by simpa [two_mul] using hη
  have hred := hasDerivAt_reducedObj (r := r) (c₁ := c₁) (c₂ := c₂) (δ := δ) (α := 1) (β := x)
    (x := x) hη1.hasDerivAt
  have hfun : (fun z ↦ r * η 0 * z - (c₁ / 2) * z ^ 2 + δ * contValue r c₂ η z (1 * z + x)) =
      fun x_i ↦ valNP r c₁ c₂ δ η x_i x := by
    funext z
    simp [valNP_apply]
  have hval : r * η 0 - c₁ * x +
      δ * (r * (η (1 * x + x) + 1 * x * deriv η (1 * x + x)) +
        1 * r ^ 2 / c₂ * η (1 * x + x) * deriv η (1 * x + x)) =
      focNP r c₁ c₂ δ η x := by
    rw [focNP_apply]
    simp only [one_mul, ← two_mul]
  rw [← hfun, ← hval]
  exact hred

/-- Derivative of the Pooled Social Planner reduced objective $V_{\mathrm{SP}}$ at $x$. -/
theorem hasDerivAt_valSP {r c₁ c₂ δ x : ℝ} {η : ℝ → ℝ}
    (hη : DifferentiableAt ℝ η (2 * x)) :
    HasDerivAt (valSP r c₁ c₂ δ η) (focSP r c₁ c₂ δ η x) x := by
  have hη2 : DifferentiableAt ℝ η (2 * x + 0) := by simpa using hη
  have hred := hasDerivAt_reducedObj (r := r) (c₁ := c₁) (c₂ := c₂) (δ := δ) (α := 2) (β := 0)
    (x := x) hη2.hasDerivAt
  have hfun : (fun z ↦ r * η 0 * z - (c₁ / 2) * z ^ 2 + δ * contValue r c₂ η z (2 * z + 0)) =
      valSP r c₁ c₂ δ η := by
    funext z
    simp [valSP_apply]
  have hval : r * η 0 - c₁ * x +
      δ * (r * (η (2 * x + 0) + 2 * x * deriv η (2 * x + 0)) +
        2 * r ^ 2 / c₂ * η (2 * x + 0) * deriv η (2 * x + 0)) =
      focSP r c₁ c₂ δ η x := by
    rw [focSP_apply]
    simp only [add_zero]
  rw [← hfun, ← hval]
  exact hred

/-- Algebraic decomposition of the first-order condition wedge
$F_{\mathrm{SP}}(x) - F_{\mathrm{NP}}(x)$ capturing the uninternalized learning externality. -/
theorem focSP_sub_focNP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    focSP r c₁ c₂ δ η x - focNP r c₁ c₂ δ η x =
      δ * (r * x * deriv η (2 * x) + r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x)) := by
  simp only [focSP_apply, focNP_apply]
  ring

/-- Algebraic identity $F_{\mathrm{NP}}(x) - F_{\mathrm{NF}}(x) = \delta D(x)$ linking the
Pooled Nash vs. Fragmented Nash FOC difference to `reversalSignTest`. -/
theorem focNP_sub_focNF (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    focNP r c₁ c₂ δ η x - focNF r c₁ c₂ δ η x = δ * reversalSignTest r c₂ η x := by
  simp only [focNP_apply, focNF_apply, reversalSignTest_apply]
  ring

/-- Under regularity and differentiability on $(0, \infty)$, the symmetric capacity profile
$(x_{\mathrm{NP}}, x_{\mathrm{NP}})$ is a constrained pure Nash equilibrium of the two-firm
Pooled Nash period-1 game on $[0, \infty)^2$. -/
theorem isNashEquilibriumOn_valNP {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hReg : IsRegularExogenous r c₁ c₂ δ η)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ))) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
      (fun i x ↦ valNP r c₁ c₂ δ η (x i) (x (1 - i)))
      (fun _ : Fin 2 ↦ eqCapNP1 r c₁ c₂ δ η hReg) := by
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  have hxNP_pos : 0 < xNP := eqCapNP1_pos r c₁ c₂ δ η hReg
  have h2x_mem : 2 * xNP ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hη_diff : DifferentiableAt ℝ η (2 * xNP) :=
    (hdiff (2 * xNP) h2x_mem).differentiableAt (isOpen_Ioi.mem_nhds h2x_mem)
  have hd : HasDerivAt (fun z ↦ valNP r c₁ c₂ δ η z xNP) (focNP r c₁ c₂ δ η xNP) xNP :=
    hasDerivAt_valNP_left hη_diff
  rw [focNP_eqCapNP1 r c₁ c₂ δ η hReg] at hd
  obtain ⟨_, _, _, hconcNP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have hmax : IsMaxOn (fun z ↦ valNP r c₁ c₂ δ η z xNP) (Set.Ici (0 : ℝ)) xNP :=
    isMaxOn_Ici_of_strictConcaveOn_of_hasDerivAt_zero (hconcNP xNP hxNP_pos.le) hxNP_pos hd
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ hxNP_pos.le, fun i y hy ↦ ?_⟩
  have hle := isMaxOn_iff.mp hmax y hy
  fin_cases i <;> simpa [Function.update_self, Function.update_of_ne] using hle

end ReducedFormAndNash

section WelfareLadderAndComparatives

/-- Helper: best-response inequality $V_1^{\mathrm{NP}}(x_{\mathrm{NF}}, x_{\mathrm{NP}}) \le
V_{\mathrm{SP}}(x_{\mathrm{NP}})$ at the symmetric Pooled Nash equilibrium. -/
private theorem valNP_xNF_le_valSP_xNP {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    valNP r c₁ c₂ δ η (eqCapNF1 r c₁ c₂ δ η hReg) (eqCapNP1 r c₁ c₂ δ η hReg) ≤
      valSP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg) := by
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hne := isNashEquilibriumOn_valNP hReg hdiff
  have h0 := hne.le (i := (0 : Fin 2)) (y := eqCapNF1 r c₁ c₂ δ η hReg) hxNF_pos.le
  rw [← valNP_diag]
  simpa [Function.update_self, Function.update_of_ne] using h0

/-- Welfare-ladder lemma (weak form): under regularity, per-firm equilibrium value under Pooled
Nash weakly exceeds per-firm equilibrium value under Fragmented Nash. -/
theorem valNF_eqCapNF1_le_valSP_eqCapNP1 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hη_mono : MonotoneOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    valNF r c₁ c₂ δ η (eqCapNF1 r c₁ c₂ δ η hReg) ≤
      valSP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg) := by
  set xNF := eqCapNF1 r c₁ c₂ δ η hReg
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hxNP_pos := eqCapNP1_pos r c₁ c₂ δ η hReg
  obtain ⟨hη_pos, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have hphi_mono : contValue r c₂ η xNF xNF ≤ contValue r c₂ η xNF (xNF + xNP) :=
    monotoneOn_contValue hr hc₂ hxNF_pos.le (fun N hN ↦ (hη_pos N hN).le) hη_mono hxNF_pos.le
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hval_le : valNF r c₁ c₂ δ η xNF ≤ valNP r c₁ c₂ δ η xNF xNP := by
    rw [valNF_apply, valNP_apply]; linarith [mul_le_mul_of_nonneg_left hphi_mono hδ.le]
  exact hval_le.trans (valNP_xNF_le_valSP_xNP hdiff hReg)

/-- Welfare-ladder lemma (strict form): when $\eta$ is strictly increasing on $[0, \infty)$,
per-firm equilibrium value under Pooled Nash strictly exceeds per-firm equilibrium value under
Fragmented Nash. -/
theorem valNF_eqCapNF1_lt_valSP_eqCapNP1 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hη_smono : StrictMonoOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    valNF r c₁ c₂ δ η (eqCapNF1 r c₁ c₂ δ η hReg) <
      valSP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg) := by
  set xNF := eqCapNF1 r c₁ c₂ δ η hReg
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hxNP_pos := eqCapNP1_pos r c₁ c₂ δ η hReg
  obtain ⟨hη_pos, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have hphi_lt : contValue r c₂ η xNF xNF < contValue r c₂ η xNF (xNF + xNP) :=
    strictMonoOn_contValue hr hc₂ hxNF_pos.le (fun N hN ↦ (hη_pos N hN).le) hη_smono hxNF_pos.le
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hval_lt : valNF r c₁ c₂ δ η xNF < valNP r c₁ c₂ δ η xNF xNP := by
    rw [valNF_apply, valNP_apply]; linarith [mul_lt_mul_of_pos_left hphi_lt hδ]
  exact hval_lt.trans_le (valNP_xNF_le_valSP_xNP hdiff hReg)

/-- Dynamic welfare ladder (first inequality): $W^*_{\mathrm{NF}} \le W^*_{\mathrm{NP}}$. -/
theorem welfareNF_le_welfareNP {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hη_mono : MonotoneOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareNF r c₁ c₂ δ η hReg ≤ welfareNP r c₁ c₂ δ η hReg := by
  rw [welfareNF_def, welfareNP_def]
  linarith [valNF_eqCapNF1_le_valSP_eqCapNP1 hr hc₂ hδ hdiff hη_mono hReg]

/-- Dynamic welfare ladder (strict first inequality): $W^*_{\mathrm{NF}} < W^*_{\mathrm{NP}}$
whenever $\eta$ is strictly increasing on $[0, \infty)$. -/
theorem welfareNF_lt_welfareNP {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hη_smono : StrictMonoOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareNF r c₁ c₂ δ η hReg < welfareNP r c₁ c₂ δ η hReg := by
  rw [welfareNF_def, welfareNP_def]
  linarith [valNF_eqCapNF1_lt_valSP_eqCapNP1 hr hc₂ hδ hdiff hη_smono hReg]

/-- Helper: `eqCapSP1` globally maximizes `valSP` on $[0, \infty)$. -/
private theorem isMaxOn_valSP_eqCapSP1 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    IsMaxOn (valSP r c₁ c₂ δ η) (Set.Ici (0 : ℝ)) (eqCapSP1 r c₁ c₂ δ η hReg) := by
  set xSP := eqCapSP1 r c₁ c₂ δ η hReg
  have hxSP_pos : 0 < xSP := eqCapSP1_pos r c₁ c₂ δ η hReg
  have h2x_mem : 2 * xSP ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hη_diff : DifferentiableAt ℝ η (2 * xSP) :=
    (hdiff (2 * xSP) h2x_mem).differentiableAt (isOpen_Ioi.mem_nhds h2x_mem)
  have hd : HasDerivAt (valSP r c₁ c₂ δ η) (focSP r c₁ c₂ δ η xSP) xSP :=
    hasDerivAt_valSP hη_diff
  rw [focSP_eqCapSP1 r c₁ c₂ δ η hReg] at hd
  obtain ⟨_, _, hconcSP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  exact isMaxOn_Ici_of_strictConcaveOn_of_hasDerivAt_zero hconcSP hxSP_pos hd

/-- Dynamic welfare ladder (second inequality): $W^*_{\mathrm{NP}} \le W^*_{\mathrm{SP}}$. -/
theorem welfareNP_le_welfareSP {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareNP r c₁ c₂ δ η hReg ≤ welfareSP r c₁ c₂ δ η hReg := by
  rw [welfareNP_def, welfareSP_def]
  have hxNP_mem : eqCapNP1 r c₁ c₂ δ η hReg ∈ Set.Ici (0 : ℝ) :=
    (eqCapNP1_pos r c₁ c₂ δ η hReg).le
  have hle : valSP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg) ≤
      valSP r c₁ c₂ δ η (eqCapSP1 r c₁ c₂ δ η hReg) :=
    isMaxOn_iff.mp (isMaxOn_valSP_eqCapSP1 hdiff hReg) _ hxNP_mem
  linarith

/-- Dynamic welfare ladder (strict second inequality): $W^*_{\mathrm{NP}} < W^*_{\mathrm{SP}}$
whenever $x_{\mathrm{NP}} \neq x_{\mathrm{SP}}$. -/
theorem welfareNP_lt_welfareSP {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η)
    (hne : eqCapNP1 r c₁ c₂ δ η hReg ≠ eqCapSP1 r c₁ c₂ δ η hReg) :
    welfareNP r c₁ c₂ δ η hReg < welfareSP r c₁ c₂ δ η hReg := by
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  set xSP := eqCapSP1 r c₁ c₂ δ η hReg
  have hxNP_mem : xNP ∈ Set.Ici (0 : ℝ) := (eqCapNP1_pos r c₁ c₂ δ η hReg).le
  have hxSP_mem : xSP ∈ Set.Ici (0 : ℝ) := (eqCapSP1_pos r c₁ c₂ δ η hReg).le
  have hmaxSP := isMaxOn_valSP_eqCapSP1 hdiff hReg
  have hle : valSP r c₁ c₂ δ η xNP ≤ valSP r c₁ c₂ δ η xSP :=
    isMaxOn_iff.mp hmaxSP xNP hxNP_mem
  have hlt : valSP r c₁ c₂ δ η xNP < valSP r c₁ c₂ δ η xSP := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨_, _, hconcSP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
      have hmaxNP : IsMaxOn (valSP r c₁ c₂ δ η) (Set.Ici (0 : ℝ)) xNP := by
        rw [isMaxOn_iff]
        intro z hz
        linarith [isMaxOn_iff.mp hmaxSP z hz]
      exact hne (hconcSP.eq_of_isMaxOn hmaxNP hmaxSP hxNP_mem hxSP_mem)
  rw [welfareNP_def, welfareSP_def]
  linarith

/-- Any strictly increasing concave function on $[0, \infty)$ differentiable on $(0, \infty)$
has strictly positive derivative everywhere on $(0, \infty)$. -/
theorem deriv_pos_of_strictMonoOn_of_concaveOn {η : ℝ → ℝ} {N : ℝ}
    (hmono : StrictMonoOn η (Set.Ici (0 : ℝ)))
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) η)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hN : N ∈ Set.Ioi (0 : ℝ)) :
    0 < deriv η N := by
  have hN_pos : 0 < N := hN
  have hN_mem : N ∈ Set.Ici (0 : ℝ) := hN_pos.le
  have hN1_mem : N + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hd : DifferentiableAt ℝ η N :=
    (hdiff N hN).differentiableAt (isOpen_Ioi.mem_nhds hN)
  have hsl : slope η N (N + 1) ≤ deriv η N := hconc.slope_le_deriv hN_mem hN1_mem (by linarith) hd
  rw [slope_def_field] at hsl
  have hη_lt : η N < η (N + 1) := hmono hN_mem hN1_mem (by linarith)
  have hsl_pos : 0 < (η (N + 1) - η N) / (N + 1 - N) := div_pos (by linarith) (by linarith)
  linarith

/-- Strategic underinvestment in period 1 (weak form):
$K^*_{\mathrm{NP},1} \le K^*_{\mathrm{SP},1}$. -/
theorem eqCapNP1_le_eqCapSP1 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hη_mono : MonotoneOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP1 r c₁ c₂ δ η hReg ≤ eqCapSP1 r c₁ c₂ δ η hReg := by
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  set xSP := eqCapSP1 r c₁ c₂ δ η hReg
  have hxNP_pos : 0 < xNP := eqCapNP1_pos r c₁ c₂ δ η hReg
  have hxSP_pos : 0 < xSP := eqCapSP1_pos r c₁ c₂ δ η hReg
  obtain ⟨hη_pos, _, _, _, _, _, hantiSP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have hη_pos_2x : 0 < η (2 * xNP) := hη_pos (2 * xNP) (Set.mem_Ici.mpr (by linarith))
  have hderiv_nn : 0 ≤ deriv η (2 * xNP) := by
    have hnhds : Set.Ici (0 : ℝ) ∈ nhds (2 * xNP) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds (by linarith : (0 : ℝ) < 2 * xNP))
        Set.Ioi_subset_Ici_self
    rw [← derivWithin_of_mem_nhds hnhds]
    exact hη_mono.derivWithin_nonneg
  have hbracket : 0 ≤ r * xNP + r ^ 2 / c₂ * η (2 * xNP) := by positivity
  have hdiff_foc := focSP_sub_focNP r c₁ c₂ δ η xNP
  have hfocNP_zero : focNP r c₁ c₂ δ η xNP = 0 := focNP_eqCapNP1 r c₁ c₂ δ η hReg
  have hfocSP_nn : 0 ≤ focSP r c₁ c₂ δ η xNP := by
    have hprod : 0 ≤ δ * (r * xNP + r ^ 2 / c₂ * η (2 * xNP)) * deriv η (2 * xNP) :=
      mul_nonneg (mul_nonneg hδ.le hbracket) hderiv_nn
    linarith
  exact le_of_strictAntiOn_Ioi_of_root hantiSP hxNP_pos hxSP_pos hfocSP_nn
    (focSP_eqCapSP1 r c₁ c₂ δ η hReg)

/-- Strategic underinvestment in period 2 (weak form):
$K^*_{\mathrm{NP},2} \le K^*_{\mathrm{SP},2}$. -/
theorem eqCapNP2_le_eqCapSP2 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hη_mono : MonotoneOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP2 r c₁ c₂ δ η hReg ≤ eqCapSP2 r c₁ c₂ δ η hReg := by
  rw [eqCapNP2_def, eqCapSP2_def, period2OptCap_apply, period2OptCap_apply]
  have h1 : eqCapNP1 r c₁ c₂ δ η hReg ≤ eqCapSP1 r c₁ c₂ δ η hReg :=
    eqCapNP1_le_eqCapSP1 hr hc₂ hδ hη_mono hReg
  have hxNP_pos : 0 < eqCapNP1 r c₁ c₂ δ η hReg := eqCapNP1_pos r c₁ c₂ δ η hReg
  have hxSP_pos : 0 < eqCapSP1 r c₁ c₂ δ η hReg := eqCapSP1_pos r c₁ c₂ δ η hReg
  have hη_le : η (2 * eqCapNP1 r c₁ c₂ δ η hReg) ≤ η (2 * eqCapSP1 r c₁ c₂ δ η hReg) :=
    hη_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hdiv_le : r * η (2 * eqCapNP1 r c₁ c₂ δ η hReg) / c₂ ≤
      r * η (2 * eqCapSP1 r c₁ c₂ δ η hReg) / c₂ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hr.le) hc₂.le
  linarith

/-- Strategic underinvestment in period 1 (strict form): $K^*_{\mathrm{NP},1} < K^*_{\mathrm{SP},1}$
when $\eta'(N) > 0$ on $(0, \infty)$. -/
theorem eqCapNP1_lt_eqCapSP1 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hderiv_pos : ∀ N ∈ Set.Ioi (0 : ℝ), 0 < deriv η N)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP1 r c₁ c₂ δ η hReg < eqCapSP1 r c₁ c₂ δ η hReg := by
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  set xSP := eqCapSP1 r c₁ c₂ δ η hReg
  have hxNP_pos : 0 < xNP := eqCapNP1_pos r c₁ c₂ δ η hReg
  have hxSP_pos : 0 < xSP := eqCapSP1_pos r c₁ c₂ δ η hReg
  obtain ⟨hη_pos, _, _, _, _, _, hantiSP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have h2x_pos : 0 < 2 * xNP := by linarith
  have hη_pos_2x : 0 < η (2 * xNP) := hη_pos (2 * xNP) h2x_pos.le
  have hderiv_pos_2x : 0 < deriv η (2 * xNP) := hderiv_pos (2 * xNP) h2x_pos
  have hbracket : 0 < r * xNP + r ^ 2 / c₂ * η (2 * xNP) := by positivity
  have hdiff_foc := focSP_sub_focNP r c₁ c₂ δ η xNP
  have hfocNP_zero : focNP r c₁ c₂ δ η xNP = 0 := focNP_eqCapNP1 r c₁ c₂ δ η hReg
  have hfocSP_pos : 0 < focSP r c₁ c₂ δ η xNP := by
    have hprod : 0 < δ * (r * xNP + r ^ 2 / c₂ * η (2 * xNP)) * deriv η (2 * xNP) :=
      mul_pos (mul_pos hδ hbracket) hderiv_pos_2x
    linarith
  exact lt_of_strictAntiOn_Ioi_of_root hantiSP hxNP_pos hxSP_pos hfocSP_pos
    (focSP_eqCapSP1 r c₁ c₂ δ η hReg)

/-- Strategic underinvestment in period 2 (strict form): $K^*_{\mathrm{NP},2} < K^*_{\mathrm{SP},2}$
when $\eta'(N) > 0$ on $(0, \infty)$. -/
theorem eqCapNP2_lt_eqCapSP2 {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hderiv_pos : ∀ N ∈ Set.Ioi (0 : ℝ), 0 < deriv η N)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP2 r c₁ c₂ δ η hReg < eqCapSP2 r c₁ c₂ δ η hReg := by
  rw [eqCapNP2_def, eqCapSP2_def, period2OptCap_apply, period2OptCap_apply]
  have h1 : eqCapNP1 r c₁ c₂ δ η hReg < eqCapSP1 r c₁ c₂ δ η hReg :=
    eqCapNP1_lt_eqCapSP1 hr hc₂ hδ hderiv_pos hReg
  have hxNP_pos : 0 < eqCapNP1 r c₁ c₂ δ η hReg := eqCapNP1_pos r c₁ c₂ δ η hReg
  have hxSP_pos : 0 < eqCapSP1 r c₁ c₂ δ η hReg := eqCapSP1_pos r c₁ c₂ δ η hReg
  have hη_smono_Ioi : StrictMonoOn η (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · intro z hz
      exact (differentiableAt_of_deriv_ne_zero
        (hderiv_pos z hz).ne').differentiableWithinAt.continuousWithinAt
    · intro z hz
      rw [interior_Ioi] at hz
      exact hderiv_pos z hz
  have hη_lt : η (2 * eqCapNP1 r c₁ c₂ δ η hReg) < η (2 * eqCapSP1 r c₁ c₂ δ η hReg) :=
    hη_smono_Ioi (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  have hdiv_lt : r * η (2 * eqCapNP1 r c₁ c₂ δ η hReg) / c₂ <
      r * η (2 * eqCapSP1 r c₁ c₂ δ η hReg) / c₂ :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hη_lt hr) hc₂
  linarith

/-- Capacity-reversal sign test (positive case): $K^*_{\mathrm{NP},1} > K^*_{\mathrm{NF},1}$
if and only if $D(K^*_{\mathrm{NF},1}) > 0$. -/
theorem eqCapNP1_gt_eqCapNF1_iff {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNF1 r c₁ c₂ δ η hReg < eqCapNP1 r c₁ c₂ δ η hReg ↔
      0 < reversalSignTest r c₂ η (eqCapNF1 r c₁ c₂ δ η hReg) := by
  set xNF := eqCapNF1 r c₁ c₂ δ η hReg
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hxNP_pos := eqCapNP1_pos r c₁ c₂ δ η hReg
  obtain ⟨_, _, _, _, _, hantiNP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have hdiff := focNP_sub_focNF r c₁ c₂ δ η xNF
  have hfocNF_zero : focNF r c₁ c₂ δ η xNF = 0 := focNF_eqCapNF1 r c₁ c₂ δ η hReg
  have hfocNP_val : focNP r c₁ c₂ δ η xNF = δ * reversalSignTest r c₂ η xNF := by linarith
  constructor
  · intro hlt
    have hfoc_pos : 0 < focNP r c₁ c₂ δ η xNF := by
      have := hantiNP hxNF_pos hxNP_pos hlt
      linarith [focNP_eqCapNP1 r c₁ c₂ δ η hReg]
    rw [hfocNP_val] at hfoc_pos
    exact (mul_pos_iff_of_pos_left hδ).mp hfoc_pos
  · intro hD_pos
    have hfoc_pos : 0 < focNP r c₁ c₂ δ η xNF := by rw [hfocNP_val]; exact mul_pos hδ hD_pos
    exact lt_of_strictAntiOn_Ioi_of_root hantiNP hxNF_pos hxNP_pos hfoc_pos
      (focNP_eqCapNP1 r c₁ c₂ δ η hReg)

/-- Capacity-reversal sign test (equality case): $K^*_{\mathrm{NP},1} = K^*_{\mathrm{NF},1}$
if and only if $D(K^*_{\mathrm{NF},1}) = 0$. -/
theorem eqCapNP1_eq_eqCapNF1_iff {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP1 r c₁ c₂ δ η hReg = eqCapNF1 r c₁ c₂ δ η hReg ↔
      reversalSignTest r c₂ η (eqCapNF1 r c₁ c₂ δ η hReg) = 0 := by
  set xNF := eqCapNF1 r c₁ c₂ δ η hReg
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hdiff := focNP_sub_focNF r c₁ c₂ δ η xNF
  have hfocNF_zero : focNF r c₁ c₂ δ η xNF = 0 := focNF_eqCapNF1 r c₁ c₂ δ η hReg
  have hfocNP_zero : focNP r c₁ c₂ δ η xNP = 0 := focNP_eqCapNP1 r c₁ c₂ δ η hReg
  constructor
  · intro heq
    have h0 : focNP r c₁ c₂ δ η xNF = 0 := by
      change focNP r c₁ c₂ δ η xNP = 0 at hfocNP_zero; rwa [← heq]
    have hmul : δ * reversalSignTest r c₂ η xNF = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hδ.ne'
  · intro hD_zero
    have hfoc_zero : focNP r c₁ c₂ δ η xNF = 0 := by rw [hD_zero, mul_zero] at hdiff; linarith
    exact (eqCapNP1_eq_of_foc_eq_zero r c₁ c₂ δ η hReg hxNF_pos hfoc_zero).symm

/-- Capacity-reversal sign test (negative case): $K^*_{\mathrm{NP},1} < K^*_{\mathrm{NF},1}$
if and only if $D(K^*_{\mathrm{NF},1}) < 0$. -/
theorem eqCapNP1_lt_eqCapNF1_iff {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP1 r c₁ c₂ δ η hReg < eqCapNF1 r c₁ c₂ δ η hReg ↔
      reversalSignTest r c₂ η (eqCapNF1 r c₁ c₂ δ η hReg) < 0 := by
  set xNF := eqCapNF1 r c₁ c₂ δ η hReg
  set xNP := eqCapNP1 r c₁ c₂ δ η hReg
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hxNP_pos := eqCapNP1_pos r c₁ c₂ δ η hReg
  obtain ⟨_, _, _, _, _, hantiNP, _⟩ := (isRegularExogenous_iff r c₁ c₂ δ η).mp hReg
  have hdiff := focNP_sub_focNF r c₁ c₂ δ η xNF
  have hfocNF_zero : focNF r c₁ c₂ δ η xNF = 0 := focNF_eqCapNF1 r c₁ c₂ δ η hReg
  have hfocNP_zero : focNP r c₁ c₂ δ η xNP = 0 := focNP_eqCapNP1 r c₁ c₂ δ η hReg
  have hfocNP_val : focNP r c₁ c₂ δ η xNF = δ * reversalSignTest r c₂ η xNF := by linarith
  constructor
  · intro hlt
    have hfoc_neg : focNP r c₁ c₂ δ η xNF < 0 := by
      have := hantiNP hxNP_pos hxNF_pos hlt; linarith
    rw [hfocNP_val] at hfoc_neg
    by_contra! hnonneg
    have := mul_nonneg hδ.le hnonneg
    linarith
  · intro hD_neg
    have hfoc_neg : focNP r c₁ c₂ δ η xNF < 0 := by
      rw [hfocNP_val]; exact mul_neg_of_pos_of_neg hδ hD_neg
    rcases lt_trichotomy xNP xNF with hlt | heq | hgt
    · exact hlt
    · exfalso
      have h0 : focNP r c₁ c₂ δ η xNF = 0 := by
        change focNP r c₁ c₂ δ η xNP = 0 at hfocNP_zero; rwa [← heq]
      linarith
    · exfalso; have := hantiNP hxNF_pos hxNP_pos hgt; linarith

/-- Nonnegativity of the pooling welfare wedge
$\Delta_{\mathrm{pool}} = W^*_{\mathrm{NP}} - W^*_{\mathrm{NF}}$. -/
theorem welfareWedgePool_nonneg {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hη_mono : MonotoneOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 ≤ welfareWedgePool r c₁ c₂ δ η hReg := by
  rw [welfareWedgePool_def]
  exact sub_nonneg.mpr (welfareNF_le_welfareNP hr hc₂ hδ hdiff hη_mono hReg)

/-- Nonnegativity of the coordination welfare wedge
$\Delta_{\mathrm{coord}} = W^*_{\mathrm{SP}} - W^*_{\mathrm{NP}}$. -/
theorem welfareWedgeCoord_nonneg {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 ≤ welfareWedgeCoord r c₁ c₂ δ η hReg := by
  rw [welfareWedgeCoord_def]
  exact sub_nonneg.mpr (welfareNP_le_welfareSP hdiff hReg)

/-- Under constant learning $\eta(N) \equiv \eta(0)$ on $[0, \infty)$ with $c_1 > 0$, all three
symmetric equilibrium period-1 capacities collapse to $(1 + \delta) r \eta(0) / c_1$. -/
theorem eqCap_const_eq {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hc₁ : 0 < c₁)
    (hconst : ∀ N ∈ Set.Ici (0 : ℝ), η N = η 0)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNF1 r c₁ c₂ δ η hReg = (1 + δ) * r * η 0 / c₁ ∧
      eqCapNP1 r c₁ c₂ δ η hReg = (1 + δ) * r * η 0 / c₁ ∧
      eqCapSP1 r c₁ c₂ δ η hReg = (1 + δ) * r * η 0 / c₁ := by
  have hderiv_zero : ∀ z : ℝ, 0 < z → deriv η z = 0 := by
    intro z hz
    have heq : η =ᶠ[nhds z] fun _ ↦ η 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw; exact hconst w (le_of_lt hw)
    rw [heq.deriv_eq, deriv_const]
  have hsolve : ∀ x : ℝ, (1 + δ) * r * η 0 - c₁ * x = 0 → x = (1 + δ) * r * η 0 / c₁ :=
    fun x hx ↦ (eq_div_iff hc₁.ne').mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hx := eqCapNF1_pos r c₁ c₂ δ η hReg
    have hfoc := focNF_eqCapNF1 r c₁ c₂ δ η hReg
    rw [focNF_apply, hconst _ hx.le, hderiv_zero _ hx] at hfoc
    exact hsolve _ (by linarith)
  · have hx := eqCapNP1_pos r c₁ c₂ δ η hReg
    have hfoc := focNP_eqCapNP1 r c₁ c₂ δ η hReg
    have h2x : 0 < 2 * eqCapNP1 r c₁ c₂ δ η hReg := by linarith
    rw [focNP_apply, hconst _ h2x.le, hderiv_zero _ h2x] at hfoc
    exact hsolve _ (by linarith)
  · have hx := eqCapSP1_pos r c₁ c₂ δ η hReg
    have hfoc := focSP_eqCapSP1 r c₁ c₂ δ η hReg
    have h2x : 0 < 2 * eqCapSP1 r c₁ c₂ δ η hReg := by linarith
    rw [focSP_apply, hconst _ h2x.le, hderiv_zero _ h2x] at hfoc
    exact hsolve _ (by linarith)

/-- Vanishing of the pooling welfare wedge $\Delta_{\mathrm{pool}} = 0$ under constant learning. -/
theorem welfareWedgePool_eq_zero_of_const {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hc₁ : 0 < c₁)
    (hconst : ∀ N ∈ Set.Ici (0 : ℝ), η N = η 0)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareWedgePool r c₁ c₂ δ η hReg = 0 := by
  obtain ⟨hNF, hNP, _⟩ := eqCap_const_eq hc₁ hconst hReg
  have hxNF_pos := eqCapNF1_pos r c₁ c₂ δ η hReg
  have hxNP_pos := eqCapNP1_pos r c₁ c₂ δ η hReg
  have hηNF : η (eqCapNF1 r c₁ c₂ δ η hReg) = η 0 := hconst _ hxNF_pos.le
  have hηNP : η (2 * eqCapNP1 r c₁ c₂ δ η hReg) = η 0 :=
    hconst _ (Set.mem_Ici.mpr (by linarith))
  rw [welfareWedgePool_def, welfareNP_def, welfareNF_def, valSP_apply, valNF_apply,
    contValue_apply, contValue_apply, hηNF, hηNP, hNF, hNP]
  ring

/-- Vanishing of the coordination welfare wedge $\Delta_{\mathrm{coord}} = 0$ under constant
learning. -/
theorem welfareWedgeCoord_eq_zero_of_const {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hc₁ : 0 < c₁)
    (hconst : ∀ N ∈ Set.Ici (0 : ℝ), η N = η 0)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareWedgeCoord r c₁ c₂ δ η hReg = 0 := by
  obtain ⟨_, hNP, hSP⟩ := eqCap_const_eq hc₁ hconst hReg
  rw [welfareWedgeCoord_def, welfareSP_def, welfareNP_def, hNP, hSP]
  ring

/-- Strict positivity of the pooling welfare wedge $\Delta_{\mathrm{pool}} > 0$ under strictly
increasing learning. -/
theorem welfareWedgePool_pos {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hη_smono : StrictMonoOn η (Set.Ici (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 < welfareWedgePool r c₁ c₂ δ η hReg := by
  rw [welfareWedgePool_def]
  exact sub_pos.mpr (welfareNF_lt_welfareNP hr hc₂ hδ hdiff hη_smono hReg)

/-- Strict positivity of the coordination welfare wedge $\Delta_{\mathrm{coord}} > 0$ under
strictly increasing, concave, differentiable learning. -/
theorem welfareWedgeCoord_pos {r c₁ c₂ δ : ℝ} {η : ℝ → ℝ}
    (hr : 0 < r) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hη_smono : StrictMonoOn η (Set.Ici (0 : ℝ)))
    (hη_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) η)
    (hdiff : DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)))
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 < welfareWedgeCoord r c₁ c₂ δ η hReg := by
  have hderiv_pos : ∀ N ∈ Set.Ioi (0 : ℝ), 0 < deriv η N :=
    fun N hN ↦ deriv_pos_of_strictMonoOn_of_concaveOn hη_smono hη_conc hdiff hN
  have hne : eqCapNP1 r c₁ c₂ δ η hReg ≠ eqCapSP1 r c₁ c₂ δ η hReg :=
    (eqCapNP1_lt_eqCapSP1 hr hc₂ hδ hderiv_pos hReg).ne
  rw [welfareWedgeCoord_def]
  exact sub_pos.mpr (welfareNP_lt_welfareSP hdiff hReg hne)

end WelfareLadderAndComparatives

section InstantiationsAndWitnesses

/-- Derivative of the Michaelis–Menten curve $x \mapsto 1 + \frac{A x}{1 + k x}$ away from
$1 + k N = 0$. -/
private theorem hasDerivAt_mm {A k N : ℝ} (hden : 1 + k * N ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 + A * x / (1 + k * x)) (A / (1 + k * N) ^ 2) N := by
  have hnum : HasDerivAt (fun x : ℝ ↦ A * x) (A * 1) N := (hasDerivAt_id' N).const_mul A
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + k * x) (0 + k * 1) N :=
    (hasDerivAt_const N (1 : ℝ)).fun_add ((hasDerivAt_id' N).const_mul k)
  have hdiv : HasDerivAt (fun x : ℝ ↦ A * x / (1 + k * x))
      (((A * 1) * (1 + k * N) - (A * N) * (0 + k * 1)) / (1 + k * N) ^ 2) N :=
    hnum.fun_div hden_d hden
  have hsum := (hasDerivAt_const N (1 : ℝ)).fun_add hdiv
  have heq : 0 + ((A * 1) * (1 + k * N) - (A * N) * (0 + k * 1)) / (1 + k * N) ^ 2 =
      A / (1 + k * N) ^ 2 := by
    ring
  exact heq ▸ hsum

/-- Second derivative of the Michaelis–Menten curve $x \mapsto 1 + \frac{A x}{1 + k x}$ away from
$1 + k N = 0$. -/
private theorem hasDerivAt_mm_deriv {A k N : ℝ} (hden : 1 + k * N ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ A / (1 + k * x) ^ 2) (-2 * A * k / (1 + k * N) ^ 3) N := by
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + k * x) (0 + k * 1) N :=
    (hasDerivAt_const N (1 : ℝ)).fun_add ((hasDerivAt_id' N).const_mul k)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + k * x) ^ 2)
      (((2 : ℕ) : ℝ) * (1 + k * N) ^ (2 - 1) * (0 + k * 1)) N :=
    hden_d.fun_pow 2
  have hdiv := (hasDerivAt_const N A).fun_div hpow (pow_ne_zero 2 hden)
  have heq : (0 * (1 + k * N) ^ 2 -
      A * (((2 : ℕ) : ℝ) * (1 + k * N) ^ (2 - 1) * (0 + k * 1))) / ((1 + k * N) ^ 2) ^ 2 =
      -2 * A * k / (1 + k * N) ^ 3 := by
    norm_num
    field_simp
  exact heq ▸ hdiv

/-- $C^2$ differentiability of the Michaelis–Menten curve on $(0, \infty)$ for $k > 0$. -/
private theorem differentiableOn_mm_c2 {A k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℝ (fun x : ℝ ↦ 1 + A * x / (1 + k * x)) (Set.Ioi (0 : ℝ)) ∧
      DifferentiableOn ℝ (deriv (fun x : ℝ ↦ 1 + A * x / (1 + k * x))) (Set.Ioi (0 : ℝ)) := by
  have h1 : DifferentiableOn ℝ (fun x : ℝ ↦ 1 + A * x / (1 + k * x)) (Set.Ioi (0 : ℝ)) := by
    intro N hN
    have hN_pos : 0 < N := hN
    exact (hasDerivAt_mm (by positivity)).differentiableAt.differentiableWithinAt
  have heq : Set.EqOn (deriv (fun x : ℝ ↦ 1 + A * x / (1 + k * x)))
      (fun x : ℝ ↦ A / (1 + k * x) ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := hx
    exact (hasDerivAt_mm (by positivity)).deriv
  have h2 : DifferentiableOn ℝ (deriv (fun x : ℝ ↦ 1 + A * x / (1 + k * x))) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hd : DifferentiableAt ℝ (fun z : ℝ ↦ A / (1 + k * z) ^ 2) x :=
      (hasDerivAt_mm_deriv (by positivity)).differentiableAt
    exact (hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) heq)).differentiableWithinAt
  exact ⟨h1, h2⟩

/-- Strict monotonicity of $x \mapsto 1 + \frac{A x}{1 + k x}$ on $[0, \infty)$ for
$A > 0, k > 0$. -/
private theorem strictMonoOn_mm {A k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    StrictMonoOn (fun x : ℝ ↦ 1 + A * x / (1 + k * x)) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx_nn : 0 ≤ x := hx
  have hy_nn : 0 ≤ y := hy
  have h1 : 0 < 1 + k * x := by positivity
  have h2 : 0 < 1 + k * y := by positivity
  have hfrac : A * x / (1 + k * x) < A * y / (1 + k * y) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  linarith

/-- Strict concavity of $x \mapsto 1 + \frac{A x}{1 + k x}$ on $[0, \infty)$ for
$A > 0, k > 0$. -/
private theorem strictConcaveOn_mm {A k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 + A * x / (1 + k * x)) := by
  refine strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn
    (fun x hx ↦ hasDerivAt_mm (by positivity)) ?_
  intro x hx y hy hxy
  have hx_pos : 0 < x := hx
  have hy_pos : 0 < y := hy
  have h1 : 0 < 1 + k * x := by positivity
  have h2 : 0 < 1 + k * y := by positivity
  rw [div_lt_div_iff₀ (sq_pos_of_pos h2) (sq_pos_of_pos h1)]
  have hlt1 : 1 + k * x < 1 + k * y := by nlinarith
  have hsq : (1 + k * x) ^ 2 < (1 + k * y) ^ 2 := by nlinarith
  linarith [mul_lt_mul_of_pos_left hsq hA]

/-- Upper bound $1 + \frac{A x}{1 + k x} \le 1 + \frac{A}{k}$ on $[0, \infty)$ for
$A > 0, k > 0$. -/
private theorem mm_le_bound {A k x : ℝ} (hA : 0 < A) (hk : 0 < k) (hx : 0 ≤ x) :
    1 + A * x / (1 + k * x) ≤ 1 + A / k := by
  have h1 : 0 < 1 + k * x := by positivity
  have hfrac : A * x / (1 + k * x) ≤ A / k := by
    rw [div_le_div_iff₀ h1 hk]
    nlinarith
  linarith

/-- Transfer unique positive root along `Set.EqOn` on `(0, ∞)`. -/
private theorem existsUnique_root_Ioi_congr {f g : ℝ → ℝ}
    (hEq : Set.EqOn f g (Set.Ioi (0 : ℝ)))
    (hg : ∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ g x = 0) :
    ∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ f x = 0 := by
  obtain ⟨x, ⟨hx, hgx⟩, huniq⟩ := hg
  exact ⟨x, ⟨hx, (hEq hx).trans hgx⟩, fun y ⟨hy, hfy⟩ ↦ huniq y ⟨hy, (hEq hy).symm.trans hfy⟩⟩

/-- Unified continuity, strict anti-monotonicity, and unique positive root helper for
Michaelis–Menten FOC-type expressions on $(0, \infty)$. -/
private theorem mm_foc_template_props {A k c₁ α β γ μ : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hα : 1 ≤ α) (hβ : 0 ≤ β)
    (hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ α) (hμ_nn : 0 ≤ μ) (hμ_le : μ ≤ 2)
    (hc₁ : (α + γ) * A + (μ * α) * A ^ 2 < c₁) :
    let η : ℝ → ℝ := fun x ↦ 1 + A * x / (1 + k * x)
    let g : ℝ → ℝ := fun x ↦
      1 - c₁ * x + (η (α * x + β) + γ * x * (A / (1 + k * (α * x + β)) ^ 2) +
        μ * η (α * x + β) * (A / (1 + k * (α * x + β)) ^ 2))
    StrictAntiOn g (Set.Ioi (0 : ℝ)) ∧ ∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ g x = 0 := by
  intro η g
  have hα_pos : 0 < α := by linarith
  have hη_ge1 : ∀ N : ℝ, 0 ≤ N → 1 ≤ η N := by
    intro N hN
    have : 0 ≤ A * N / (1 + k * N) := by positivity
    change 1 ≤ 1 + A * N / (1 + k * N)
    linarith
  have hderiv_step : ∀ x : ℝ, 0 < x →
      HasDerivAt g
        (-c₁ + (α + γ) * (A / (1 + k * (α * x + β)) ^ 2) +
          (μ * α) * (A / (1 + k * (α * x + β)) ^ 2) ^ 2 +
          (γ * α * x + μ * α * η (α * x + β)) * (-2 * A * k / (1 + k * (α * x + β)) ^ 3)) x := by
    intro x hx
    have hN_nn : 0 ≤ α * x + β := by positivity
    have hden : 1 + k * (α * x + β) ≠ 0 := by positivity
    have haff : HasDerivAt (fun z : ℝ ↦ α * z + β) α x := by
      simpa using ((hasDerivAt_id' x).const_mul α).fun_add (hasDerivAt_const x β)
    have hmm : HasDerivAt (fun u : ℝ ↦ 1 + A * u / (1 + k * u))
        (A / (1 + k * (α * x + β)) ^ 2) (α * x + β) := hasDerivAt_mm hden
    have hmm' : HasDerivAt (fun u : ℝ ↦ A / (1 + k * u) ^ 2)
        (-2 * A * k / (1 + k * (α * x + β)) ^ 3) (α * x + β) := hasDerivAt_mm_deriv hden
    have hd₁_comp : HasDerivAt (η ∘ fun z : ℝ ↦ α * z + β)
        (A / (1 + k * (α * x + β)) ^ 2 * α) x := hmm.comp x haff
    have hd₁ : HasDerivAt (fun z ↦ η (α * z + β)) (A / (1 + k * (α * x + β)) ^ 2 * α) x :=
      hd₁_comp
    have hd₂_comp : HasDerivAt ((fun u : ℝ ↦ A / (1 + k * u) ^ 2) ∘ fun z : ℝ ↦ α * z + β)
        (-2 * A * k / (1 + k * (α * x + β)) ^ 3 * α) x := hmm'.comp x haff
    have hd₂ : HasDerivAt (fun z ↦ A / (1 + k * (α * z + β)) ^ 2)
        (-2 * A * k / (1 + k * (α * x + β)) ^ 3 * α) x := hd₂_comp
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 - c₁ * z) (0 - c₁ * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul c₁)
    have hγx : HasDerivAt (fun z : ℝ ↦ γ * z) γ x := by
      simpa using (hasDerivAt_id' x).const_mul γ
    have hμη : HasDerivAt (fun z ↦ μ * η (α * z + β))
        (μ * (A / (1 + k * (α * x + β)) ^ 2 * α)) x := hd₁.const_mul μ
    have htot := hlin.fun_add ((hd₁.fun_add (hγx.fun_mul hd₂)).fun_add (hμη.fun_mul hd₂))
    have heq : 0 - c₁ * 1 +
        (A / (1 + k * (α * x + β)) ^ 2 * α +
          (γ * (A / (1 + k * (α * x + β)) ^ 2) +
            γ * x * (-2 * A * k / (1 + k * (α * x + β)) ^ 3 * α)) +
          (μ * (A / (1 + k * (α * x + β)) ^ 2 * α) * (A / (1 + k * (α * x + β)) ^ 2) +
            μ * η (α * x + β) * (-2 * A * k / (1 + k * (α * x + β)) ^ 3 * α))) =
        -c₁ + (α + γ) * (A / (1 + k * (α * x + β)) ^ 2) +
          (μ * α) * (A / (1 + k * (α * x + β)) ^ 2) ^ 2 +
          (γ * α * x + μ * α * η (α * x + β)) * (-2 * A * k / (1 + k * (α * x + β)) ^ 3) := by
      ring
    exact heq ▸ htot
  have hcont : ContinuousOn g (Set.Ioi (0 : ℝ)) :=
    fun x hx ↦ (hderiv_step x hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Set.Ioi (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hcont ?_
    intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    rw [(hderiv_step x hx_pos).deriv]
    set N := α * x + β
    have hN_nn : 0 ≤ N := by positivity
    have hkN : 0 ≤ k * N := mul_nonneg hk.le hN_nn
    set d₁ := A / (1 + k * N) ^ 2
    set d₂ := -2 * A * k / (1 + k * N) ^ 3
    have hd₁_pos : 0 < d₁ := by positivity
    have hd₁_le : d₁ ≤ A := div_le_self hA.le (by nlinarith)
    have hd₂_neg : d₂ < 0 := div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have hη_ge : 1 ≤ η N := hη_ge1 N hN_nn
    have hlast_nonpos : (γ * α * x + μ * α * η N) * d₂ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hd₂_neg.le
    have h1 : (α + γ) * d₁ ≤ (α + γ) * A := mul_le_mul_of_nonneg_left hd₁_le (by positivity)
    have hsq : d₁ ^ 2 ≤ A ^ 2 := by nlinarith
    have h2 : (μ * α) * d₁ ^ 2 ≤ (μ * α) * A ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have h4A : 0 < (α + γ) * A + (μ * α) * A ^ 2 := by positivity
  have hc₁_pos : 0 < c₁ := lt_trans h4A hc₁
  let x_lo : ℝ := 1 / c₁
  let B : ℝ := (1 + A / k) + A / k + 2 * (1 + A / k) * A
  let x_hi : ℝ := (2 + B) / c₁
  have hx_lo_pos : 0 < x_lo := div_pos one_pos hc₁_pos
  have hx_lt : x_lo < x_hi := by
    have : 0 < A / k := div_pos hA hk
    have : 0 < 2 * (1 + A / k) * A := by positivity
    exact div_lt_div_of_pos_right (by linarith) hc₁_pos
  have hsub : Set.Icc x_lo x_hi ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le hx_lo_pos hx.1
  have hlo_ge : 0 ≤ g x_lo := by
    have hlin : 1 - c₁ * x_lo = 0 := by simp only [x_lo]; field_simp; ring
    have hN : 0 ≤ α * x_lo + β := by positivity
    have hη_nn : 0 ≤ η (α * x_lo + β) := by linarith [hη_ge1 (α * x_lo + β) hN]
    have hd_nn : 0 ≤ A / (1 + k * (α * x_lo + β)) ^ 2 := by positivity
    dsimp only [g]; rw [hlin, zero_add]; positivity
  have hhi_le : g x_hi ≤ 0 := by
    have hlin : 1 - c₁ * x_hi = -1 - B := by simp only [x_hi]; field_simp; ring
    have hx_hi_pos : 0 < x_hi := by linarith
    set N := α * x_hi + β
    have hN_pos : 0 < N := by positivity
    have hkN : 0 ≤ k * N := mul_nonneg hk.le hN_pos.le
    have h1 : η N ≤ 1 + A / k := mm_le_bound hA hk hN_pos.le
    have hd_pos : 0 < A / (1 + k * N) ^ 2 := by positivity
    have hd_le : A / (1 + k * N) ^ 2 ≤ A := div_le_self hA.le (by nlinarith)
    have hN_term : N * (A / (1 + k * N) ^ 2) ≤ A / k := by
      have hsq : k * N ≤ (1 + k * N) ^ 2 := by nlinarith
      have hdiv : A / (1 + k * N) ^ 2 ≤ A / (k * N) :=
        div_le_div_of_nonneg_left hA.le (mul_pos hk hN_pos) hsq
      calc
        N * (A / (1 + k * N) ^ 2) ≤ N * (A / (k * N)) := mul_le_mul_of_nonneg_left hdiv hN_pos.le
        _ = A / k := by field_simp
    have hγx_le : γ * x_hi ≤ N := by nlinarith
    have h2 : γ * x_hi * (A / (1 + k * N) ^ 2) ≤ A / k :=
      (mul_le_mul_of_nonneg_right hγx_le hd_pos.le).trans hN_term
    have hη_nn : 0 ≤ η N := by linarith [hη_ge1 N hN_pos.le]
    have hprod : η N * (A / (1 + k * N) ^ 2) ≤ (1 + A / k) * A :=
      mul_le_mul h1 hd_le hd_pos.le (by positivity)
    have h3 : μ * η N * (A / (1 + k * N) ^ 2) ≤ 2 * (1 + A / k) * A := by
      have := mul_le_mul hμ_le hprod (by positivity) (by norm_num)
      linarith [show μ * η N * (A / (1 + k * N) ^ 2) = μ * (η N * (A / (1 + k * N) ^ 2)) by ring]
    have hB_eq : B = (1 + A / k) + A / k + 2 * (1 + A / k) * A := rfl
    change 1 - c₁ * x_hi + (η N + γ * x_hi * (A / (1 + k * N) ^ 2) +
      μ * η N * (A / (1 + k * N) ^ 2)) ≤ 0
    rw [hlin]; linarith [hB_eq]
  exact ⟨hanti, existsUnique_root_Ioi_of_strictAntiOn hx_lo_pos hx_lt (hcont.mono hsub)
    hlo_ge hhi_le hanti⟩

/-- Regularity of `1 + A * x / (1 + k * x)` at `(r, c₁, c₂, δ) = (1, c₁, 1, 1)` whenever
$A > 0$, $k > 0$, and $4 A + 4 A^2 < c_1$. -/
private theorem isRegularExogenous_mm {A k c₁ : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hc₁ : 4 * A + 4 * A ^ 2 < c₁) :
    IsRegularExogenous 1 c₁ 1 1 (fun x : ℝ ↦ 1 + A * x / (1 + k * x)) := by
  let η : ℝ → ℝ := fun x ↦ 1 + A * x / (1 + k * x)
  have hη_pos : ∀ N ∈ Set.Ici (0 : ℝ), 0 < η N := by
    intro N hN
    have hN_nn : 0 ≤ N := hN
    have : 0 ≤ A * N / (1 + k * N) := by positivity
    change 0 < 1 + A * N / (1 + k * N); linarith
  have hη_deriv : ∀ N : ℝ, 0 ≤ N → HasDerivAt η (A / (1 + k * N) ^ 2) N :=
    fun N hN ↦ hasDerivAt_mm (by positivity)
  have hη_deriv_val : ∀ N : ℝ, 0 ≤ N → deriv η N = A / (1 + k * N) ^ 2 :=
    fun N hN ↦ (hη_deriv N hN).deriv
  have hη_zero : η 0 = 1 := by simp [η]
  have hc₁_NF : (1 + 1) * A + (1 * 1) * A ^ 2 < c₁ := by nlinarith
  have hc₁_NP : (2 + 1) * A + (1 * 2) * A ^ 2 < c₁ := by nlinarith
  have hc₁_SP : (2 + 2) * A + (2 * 2) * A ^ 2 < c₁ := by nlinarith
  obtain ⟨hgNF_anti, hroot_gNF⟩ := mm_foc_template_props hA hk le_rfl le_rfl
    zero_le_one le_rfl zero_le_one (by norm_num) hc₁_NF
  obtain ⟨hgNP_anti, hroot_gNP⟩ := mm_foc_template_props hA hk (by norm_num) le_rfl
    zero_le_one (by norm_num) zero_le_one (by norm_num) hc₁_NP
  obtain ⟨hgSP_anti, hroot_gSP⟩ := mm_foc_template_props hA hk (by norm_num) le_rfl
    (by norm_num) le_rfl (by norm_num) le_rfl hc₁_SP
  have hgNF_eq : Set.EqOn (focNF 1 c₁ 1 1 η)
      (fun x ↦ 1 - c₁ * x + (η (1 * x + 0) + 1 * x * (A / (1 + k * (1 * x + 0)) ^ 2) +
        1 * η (1 * x + 0) * (A / (1 + k * (1 * x + 0)) ^ 2))) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    simp only [focNF_apply, hη_zero, one_mul, add_zero, hη_deriv_val x (le_of_lt hx)]; ring
  have hgNP_eq : Set.EqOn (focNP 1 c₁ 1 1 η)
      (fun x ↦ 1 - c₁ * x + (η (2 * x + 0) + 1 * x * (A / (1 + k * (2 * x + 0)) ^ 2) +
        1 * η (2 * x + 0) * (A / (1 + k * (2 * x + 0)) ^ 2))) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := hx
    simp only [focNP_apply, hη_zero, one_mul, add_zero, hη_deriv_val (2 * x) (by linarith)]; ring
  have hgSP_eq : Set.EqOn (focSP 1 c₁ 1 1 η)
      (fun x ↦ 1 - c₁ * x + (η (2 * x + 0) + 2 * x * (A / (1 + k * (2 * x + 0)) ^ 2) +
        2 * η (2 * x + 0) * (A / (1 + k * (2 * x + 0)) ^ 2))) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := hx
    simp only [focSP_apply, hη_zero, one_mul, add_zero, hη_deriv_val (2 * x) (by linarith)]; ring
  have hanti_NF : StrictAntiOn (focNF 1 c₁ 1 1 η) (Set.Ioi (0 : ℝ)) :=
    hgNF_anti.congr hgNF_eq.symm
  have hanti_NP : StrictAntiOn (focNP 1 c₁ 1 1 η) (Set.Ioi (0 : ℝ)) :=
    hgNP_anti.congr hgNP_eq.symm
  have hanti_SP : StrictAntiOn (focSP 1 c₁ 1 1 η) (Set.Ioi (0 : ℝ)) :=
    hgSP_anti.congr hgSP_eq.symm
  have hconc_NF : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valNF 1 c₁ 1 1 η) :=
    strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn
      (fun x hx ↦ hasDerivAt_valNF (hη_deriv x hx).differentiableAt) hanti_NF
  have hconc_SP : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valSP 1 c₁ 1 1 η) :=
    strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn
      (fun x hx ↦ hasDerivAt_valSP (hη_deriv (2 * x) (by linarith)).differentiableAt) hanti_SP
  have hconc_NP : ∀ x_j ∈ Set.Ici (0 : ℝ),
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x_i ↦ valNP 1 c₁ 1 1 η x_i x_j) := by
    intro x_j hx_j
    have hxj_nn : 0 ≤ x_j := hx_j
    obtain ⟨hg_anti, _⟩ := mm_foc_template_props hA hk le_rfl hxj_nn
      zero_le_one le_rfl zero_le_one (by norm_num) hc₁_NF
    refine strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn (fun x_i hxi_nn ↦ ?_) hg_anti
    have hred := hasDerivAt_reducedObj (r := 1) (c₁ := c₁) (c₂ := 1) (δ := 1)
      (α := 1) (β := x_j) (x := x_i) (hη_deriv (1 * x_i + x_j) (by linarith))
    have hfun : (fun z ↦ 1 * η 0 * z - (c₁ / 2) * z ^ 2 +
        1 * contValue 1 1 η z (1 * z + x_j)) = fun z ↦ valNP 1 c₁ 1 1 η z x_j := by
      funext z; simp [valNP_apply]
    have hval : 1 * η 0 - c₁ * x_i +
        1 * (1 * (η (1 * x_i + x_j) + 1 * x_i * (A / (1 + k * (1 * x_i + x_j)) ^ 2)) +
          1 * 1 ^ 2 / 1 * η (1 * x_i + x_j) * (A / (1 + k * (1 * x_i + x_j)) ^ 2)) =
        1 - c₁ * x_i + (η (1 * x_i + x_j) + 1 * x_i * (A / (1 + k * (1 * x_i + x_j)) ^ 2) +
          1 * η (1 * x_i + x_j) * (A / (1 + k * (1 * x_i + x_j)) ^ 2)) := by
      rw [hη_zero]; ring
    rw [← hfun, ← hval]; exact hred
  rw [isRegularExogenous_iff]
  exact ⟨hη_pos, hconc_NF, hconc_SP, hconc_NP, hanti_NF, hanti_NP, hanti_SP,
    existsUnique_root_Ioi_congr hgNF_eq hroot_gNF,
    existsUnique_root_Ioi_congr hgNP_eq hroot_gNP,
    existsUnique_root_Ioi_congr hgSP_eq hroot_gSP⟩

/-- Helper identifying `saturatingLearningCurve` with the `(A, k) = (1, 1)` Michaelis–Menten
learning curve. -/
private theorem saturatingLearningCurve_eq_mm :
    saturatingLearningCurve = fun x : ℝ ↦ 1 + 1 * x / (1 + 1 * x) := by
  funext x; simp only [saturatingLearningCurve_apply, one_mul]

/-- The canonical saturating learning curve is bounded above by $2$ on $[0, \infty)$. -/
theorem saturatingLearningCurve_le_two :
    ∀ N ∈ Set.Ici (0 : ℝ), saturatingLearningCurve N ≤ 2 := by
  intro N hN
  rw [saturatingLearningCurve_eq_mm]
  linarith [mm_le_bound (A := 1) (k := 1) zero_lt_one zero_lt_one hN]

/-- The canonical saturating learning curve is differentiable on $(-1, \infty)$. -/
theorem differentiableOn_saturatingLearningCurve :
    DifferentiableOn ℝ saturatingLearningCurve (Set.Ioi (-1 : ℝ)) := by
  rw [saturatingLearningCurve_eq_mm]
  intro N hN
  have hN_gt : -1 < N := hN
  exact (hasDerivAt_mm (A := 1) (k := 1) (by linarith)).differentiableAt.differentiableWithinAt

/-- The derivative of `saturatingLearningCurve` is differentiable on $(-1, \infty)$ ($C^2$
regularity). -/
theorem differentiableOn_deriv_saturatingLearningCurve :
    DifferentiableOn ℝ (deriv saturatingLearningCurve) (Set.Ioi (-1 : ℝ)) := by
  have heq : Set.EqOn (deriv saturatingLearningCurve)
      (fun x : ℝ ↦ 1 / (1 + 1 * x) ^ 2) (Set.Ioi (-1 : ℝ)) := by
    intro x hx; have hx_gt : -1 < x := hx
    rw [saturatingLearningCurve_eq_mm]; exact (hasDerivAt_mm (A := 1) (k := 1) (by linarith)).deriv
  intro x hx; have hx_gt : -1 < x := hx
  have hd : DifferentiableAt ℝ (fun z : ℝ ↦ 1 / (1 + 1 * z) ^ 2) x :=
    (hasDerivAt_mm_deriv (A := 1) (k := 1) (by linarith)).differentiableAt
  exact (hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) heq)).differentiableWithinAt

/-- Joint intended-domain instantiation: `saturatingLearningCurve` satisfies `IsRegularExogenous`
at $(r, c_1, c_2, \delta) = (1, 10, 1, 1)$. -/
theorem isRegularExogenous_saturatingLearningCurve :
    IsRegularExogenous 1 10 1 1 saturatingLearningCurve := by
  rw [saturatingLearningCurve_eq_mm]
  exact isRegularExogenous_mm (A := 1) (k := 1) (c₁ := 10) zero_lt_one zero_lt_one (by norm_num)

/-- Constant learning $\eta(N) \equiv 1$ satisfies `IsRegularExogenous` at
$(r, c_1, c_2, \delta) = (1, 10, 1, 1)$. -/
theorem isRegularExogenous_const_one :
    IsRegularExogenous 1 10 1 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  let η : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hderiv_zero : ∀ z : ℝ, deriv η z = 0 := fun z ↦ deriv_const z (1 : ℝ)
  have hfoc_eq : ∀ f : ℝ → ℝ,
      (∀ x : ℝ, f x = 2 - 10 * x) → StrictAntiOn f (Set.Ioi (0 : ℝ)) := by
    intro f hf x _ y _ hxy; rw [hf x, hf y]; linarith
  have hroot_eq : ∀ f : ℝ → ℝ,
      (∀ x : ℝ, f x = 2 - 10 * x) → ∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ f x = 0 := by
    intro f hf
    refine ⟨1 / 5, ⟨by norm_num, by rw [hf]; norm_num⟩, fun y hy ↦ ?_⟩
    have hy0 := hy.2; rw [hf y] at hy0; linarith
  have hNF_form : ∀ x : ℝ, focNF 1 10 1 1 η x = 2 - 10 * x := by
    intro x; simp only [focNF_apply, η, hderiv_zero]; ring
  have hNP_form : ∀ x : ℝ, focNP 1 10 1 1 η x = 2 - 10 * x := by
    intro x; simp only [focNP_apply, η, hderiv_zero]; ring
  have hSP_form : ∀ x : ℝ, focSP 1 10 1 1 η x = 2 - 10 * x := by
    intro x; simp only [focSP_apply, η, hderiv_zero]; ring
  have hconc_NF : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valNF 1 10 1 1 η) :=
    strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn
      (fun x _ ↦ hasDerivAt_valNF (differentiableAt_const (1 : ℝ))) (hfoc_eq _ hNF_form)
  have hconc_SP : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valSP 1 10 1 1 η) :=
    strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn
      (fun x _ ↦ hasDerivAt_valSP (differentiableAt_const (1 : ℝ))) (hfoc_eq _ hSP_form)
  have hconc_NP : ∀ x_j ∈ Set.Ici (0 : ℝ),
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x_i ↦ valNP 1 10 1 1 η x_i x_j) := by
    intro x_j _
    have hanti_c : StrictAntiOn (fun x_i : ℝ ↦ 2 - 10 * x_i) (Set.Ioi (0 : ℝ)) :=
      fun x _ y _ hxy ↦ by linarith
    refine strictConcaveOn_Ici_of_hasDerivAt_strictAntiOn (fun x_i _ ↦ ?_) hanti_c
    have hred := hasDerivAt_reducedObj (r := 1) (c₁ := 10) (c₂ := 1) (δ := 1)
      (α := 1) (β := x_j) (x := x_i) (hasDerivAt_const (1 * x_i + x_j) (1 : ℝ))
    have hfun : (fun z ↦ 1 * η 0 * z - (10 / 2) * z ^ 2 +
        1 * contValue 1 1 η z (1 * z + x_j)) = fun z ↦ valNP 1 10 1 1 η z x_j := by
      funext z; simp [valNP_apply]
    have hval : 1 * η 0 - 10 * x_i +
        1 * (1 * (η (1 * x_i + x_j) + 1 * x_i * 0) +
          1 * 1 ^ 2 / 1 * η (1 * x_i + x_j) * 0) = 2 - 10 * x_i := by
      simp only [η]; ring
    rw [← hfun, ← hval]; exact hred
  rw [isRegularExogenous_iff]
  exact ⟨fun _ _ ↦ zero_lt_one, hconc_NF, hconc_SP, hconc_NP,
    hfoc_eq _ hNF_form, hfoc_eq _ hNP_form, hfoc_eq _ hSP_form,
    hroot_eq _ hNF_form, hroot_eq _ hNP_form, hroot_eq _ hSP_form⟩

/-- Positive sign witness for `reversalSignTest` on a persistent learning curve
$\eta(N) = 1 + \frac{4 N}{1 + N}$ at $x = 1/10$. -/
theorem exists_pos_reversalSignTest_pos_persistent :
    ∃ x > (0 : ℝ), 0 < reversalSignTest 1 1 (fun N : ℝ ↦ 1 + 4 * N / (1 + N)) x := by
  let η : ℝ → ℝ := fun N ↦ 1 + 4 * N / (1 + N)
  have hη_eq : η = fun N : ℝ ↦ 1 + 4 * N / (1 + 1 * N) := by
    funext N; simp only [η, one_mul]
  have hd1 : deriv η (1 / 10 : ℝ) = 4 / (1 + 1 * (1 / 10 : ℝ)) ^ 2 := by
    rw [hη_eq]; exact (hasDerivAt_mm (A := 4) (k := 1) (N := 1 / 10) (by norm_num)).deriv
  have hd2 : deriv η (2 * (1 / 10 : ℝ)) = 4 / (1 + 1 * (2 * (1 / 10 : ℝ))) ^ 2 := by
    rw [hη_eq]; exact (hasDerivAt_mm (A := 4) (k := 1) (N := 2 * (1 / 10)) (by norm_num)).deriv
  refine ⟨1 / 10, by norm_num, ?_⟩
  change 0 < reversalSignTest 1 1 η (1 / 10)
  rw [reversalSignTest_apply, hd1, hd2]; simp only [η]; norm_num

/-- Negative sign witness for `reversalSignTest` on `saturatingLearningCurve` at $x = 1$. -/
theorem exists_pos_reversalSignTest_neg_saturating :
    ∃ x > (0 : ℝ), reversalSignTest 1 1 saturatingLearningCurve x < 0 := by
  have hd1 : deriv saturatingLearningCurve 1 = 1 / (1 + 1 * (1 : ℝ)) ^ 2 := by
    rw [saturatingLearningCurve_eq_mm]
    exact (hasDerivAt_mm (A := 1) (k := 1) (N := 1) (by norm_num)).deriv
  have hd2 : deriv saturatingLearningCurve (2 * 1) = 1 / (1 + 1 * (2 * (1 : ℝ))) ^ 2 := by
    rw [saturatingLearningCurve_eq_mm]
    exact (hasDerivAt_mm (A := 1) (k := 1) (N := 2 * 1) (by norm_num)).deriv
  refine ⟨1, zero_lt_one, ?_⟩
  rw [reversalSignTest_apply, hd1, hd2,
    saturatingLearningCurve_apply, saturatingLearningCurve_apply]
  norm_num

/-- Negative sign witness for `reversalSignTest` on a rapidly saturating learning curve
$\eta(N) = 1 + \frac{10 N}{1 + 10 N}$ at $x = 1$. -/
theorem exists_pos_reversalSignTest_neg_rapid :
    ∃ x > (0 : ℝ), reversalSignTest 1 1 (fun N : ℝ ↦ 1 + 10 * N / (1 + 10 * N)) x < 0 := by
  let η : ℝ → ℝ := fun N ↦ 1 + 10 * N / (1 + 10 * N)
  have hd1 : deriv η 1 = 10 / (1 + 10 * (1 : ℝ)) ^ 2 :=
    (hasDerivAt_mm (A := 10) (k := 10) (N := 1) (by norm_num)).deriv
  have hd2 : deriv η (2 * 1) = 10 / (1 + 10 * (2 * (1 : ℝ))) ^ 2 :=
    (hasDerivAt_mm (A := 10) (k := 10) (N := 2 * 1) (by norm_num)).deriv
  refine ⟨1, zero_lt_one, ?_⟩
  change reversalSignTest 1 1 η 1 < 0
  rw [reversalSignTest_apply, hd1, hd2]; simp only [η]; norm_num

/-- Sign indeterminacy of `reversalSignTest` across strictly increasing, strictly concave, bounded
$C^2$ learning curves satisfying `IsRegularExogenous` with valid model parameters
$r > 0, c_1 > 0, c_2 > 0, \delta \in (0, 1]$. -/
theorem reversalSignTest_sign_indeterminacy :
    (∃ (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ),
      0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧ δ ≤ 1 ∧
      StrictMonoOn η (Set.Ici (0 : ℝ)) ∧
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) η ∧
      BddAbove (η '' Set.Ici (0 : ℝ)) ∧
      DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)) ∧
      DifferentiableOn ℝ (deriv η) (Set.Ioi (0 : ℝ)) ∧
      IsRegularExogenous r c₁ c₂ δ η ∧
      ∃ x > (0 : ℝ), 0 < reversalSignTest r c₂ η x) ∧
    (∃ (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ),
      0 < r ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧ δ ≤ 1 ∧
      StrictMonoOn η (Set.Ici (0 : ℝ)) ∧
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) η ∧
      BddAbove (η '' Set.Ici (0 : ℝ)) ∧
      DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)) ∧
      DifferentiableOn ℝ (deriv η) (Set.Ioi (0 : ℝ)) ∧
      IsRegularExogenous r c₁ c₂ δ η ∧
      ∃ x > (0 : ℝ), reversalSignTest r c₂ η x < 0) := by
  refine ⟨?_, ?_⟩
  · let η₁ : ℝ → ℝ := fun N ↦ 1 + 4 * N / (1 + N)
    have hη₁_eq : η₁ = fun N : ℝ ↦ 1 + 4 * N / (1 + 1 * N) := by
      funext N; simp only [η₁, one_mul]
    obtain ⟨hdiff₁, hdiff₁'⟩ := differentiableOn_mm_c2 (A := 4) (k := 1) zero_lt_one
    rw [← hη₁_eq] at hdiff₁ hdiff₁'
    refine ⟨1, 100, 1, 1, η₁, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one, le_rfl,
      ?_, ?_, ?_, hdiff₁, hdiff₁', ?_, exists_pos_reversalSignTest_pos_persistent⟩
    · rw [hη₁_eq]; exact strictMonoOn_mm (by norm_num) zero_lt_one
    · rw [hη₁_eq]; exact strictConcaveOn_mm (by norm_num) zero_lt_one
    · refine ⟨5, ?_⟩
      rintro _ ⟨N, hN, rfl⟩
      rw [hη₁_eq]; linarith [mm_le_bound (A := 4) (k := 1) (by norm_num) zero_lt_one hN]
    · rw [hη₁_eq]
      exact isRegularExogenous_mm (A := 4) (k := 1) (c₁ := 100) (by norm_num) zero_lt_one
        (by norm_num)
  · let η₂ : ℝ → ℝ := fun N ↦ 1 + 10 * N / (1 + 10 * N)
    obtain ⟨hdiff₂, hdiff₂'⟩ := differentiableOn_mm_c2 (A := 10) (k := 10) (by norm_num)
    refine ⟨1, 500, 1, 1, η₂, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one, le_rfl,
      strictMonoOn_mm (by norm_num) (by norm_num),
      strictConcaveOn_mm (by norm_num) (by norm_num), ?_, hdiff₂, hdiff₂',
      isRegularExogenous_mm (A := 10) (k := 10) (c₁ := 500) (by norm_num) (by norm_num)
        (by norm_num),
      exists_pos_reversalSignTest_neg_rapid⟩
    refine ⟨2, ?_⟩
    rintro _ ⟨N, hN, rfl⟩
    linarith [mm_le_bound (A := 10) (k := 10) (by norm_num) (by norm_num) hN]

end InstantiationsAndWitnesses

end Papers.arxiv_2607_00168
