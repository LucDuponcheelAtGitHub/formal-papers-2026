module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2602_18184.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Section 4 Bernstein Errata, Counterexamples, and Sharp Repairs

Formal verification of two proof/statement discrepancies in Section 4 of Doumas and Spektor
(`arXiv:2602.18184v2`) together with sharp repairs under standard Lean axioms:

1. **Shared rate and Bennett remainder inequalities**:
   `subGammaRate_ge_min_quad_linear`, `bennettPhi_neg_le_bennettPhi`, and
   `bennettPhi_le_bernstein`.
2. **Erratum 1 (conditional Bernstein bound & Jensen step)**:
   `strictConvexOn_exp_neg_div` shows the conditional Bernstein envelope
   `x ↦ exp (-A / (Θ * x + B))` is strictly convex on `0 ≤ x` with `Θ * x + B < A / 2`, so
   Jensen's inequality reverses direction there; `disproof_pcond_bound` and
   `not_eq_pcond_universal` refute the claimed unconditional bound at
   `n = 1, α = 1, β = 1, θ = 10, λ = 170`.
3. **Erratum 2 (Gamma sub-exponential tail claim)**:
   `disproof_gamma_subexp_claim_L513` and `not_gamma_subexp_claim_L513` refute the claimed
   `min (β^2 u^2 / (2α)) (β u / 2)` Gamma tail bound at `α = 40, β = 40, u = 1`.
4. **Sharp repairs**:
   `gamma_subexp_sharp_repair` (`β^2 u^2 / (8α)` quadratic constant) and
   `gamma_subexp_bernstein_repair` repair the Gamma concentration step;
   `poisson_sum_max_ge_le_mgf`, `pcond_mgf_repair`, and `pcond_truncation_repair` establish the
   Doob exponential maximal inequality for independent centered Poissons and the corresponding
   integrated-Gamma and truncated conditional Bernstein bounds.

## Source correspondence

* `paper_corrected_final_version.tex` §4.2 (`L476–515`, `eq:pcond`, `L506`, `L513`, `eq:pmix`).

## Formalization notes

* Conditional bound `eq:pcond` (`L478–480`, Jensen step at `L506`): refuted in
  `disproof_pcond_bound` and `not_eq_pcond_universal`, explained via `strictConvexOn_exp_neg_div`,
  repaired in `pcond_mgf_repair` and `pcond_truncation_repair`.
* Gamma sub-exponential claim at `L513`: refuted in `disproof_gamma_subexp_claim_L513` and
  `not_gamma_subexp_claim_L513`, repaired in `gamma_subexp_sharp_repair` and
  `gamma_subexp_bernstein_repair`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_18184

/-! ### 1. Shared Rate and Bennett Remainder Inequalities -/

/-- Lower bound `min (x ^ 2 / 8) (x / 2) ≤ subGammaRate x` for all `0 ≤ x`. -/
theorem subGammaRate_ge_min_quad_linear {x : ℝ} (hx : 0 ≤ x) :
    min (x ^ 2 / 8) (x / 2) ≤ ProbabilityTheory.subGammaRate x := by
  rw [ProbabilityTheory.subGammaRate_def]
  by_cases hx4 : x ≤ 4
  · rw [min_eq_left (by nlinarith)]
    have hsqrt : √(1 + 2 * x) ≤ 1 + x - x ^ 2 / 8 := by
      rw [Real.sqrt_le_iff]; refine ⟨by nlinarith, ?_⟩
      have hid : (1 + x - x ^ 2 / 8) ^ 2 - (1 + 2 * x) = x ^ 2 * (4 - x) * (12 - x) / 64 := by
        ring
      have h1 : 0 ≤ 4 - x := sub_nonneg.mpr hx4; have h2 : 0 ≤ 12 - x := by linarith
      linarith [show 0 ≤ x ^ 2 * (4 - x) * (12 - x) / 64 by positivity]
    linarith
  · push Not at hx4
    rw [min_eq_right (by nlinarith)]
    have hsqrt : √(1 + 2 * x) ≤ 1 + x / 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hid : (1 + x / 2) ^ 2 - (1 + 2 * x) = x * (x - 4) / 4 := by ring
      have h1 : 0 ≤ x - 4 := by linarith
      linarith [show 0 ≤ x * (x - 4) / 4 by positivity]
    linarith

/-- Symmetry comparison for Bennett's remainder: `bennettPhi (-s) ≤ bennettPhi s` for `0 ≤ s`. -/
theorem bennettPhi_neg_le_bennettPhi {s : ℝ} (hs : 0 ≤ s) :
    ProbabilityTheory.bennettPhi (-s) ≤ ProbabilityTheory.bennettPhi s := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact (((Real.hasDerivAt_exp t).sub h1).sub h2).congr_deriv (by ring)
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [show Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 by
      rw [sub_sq, mul_assoc (2 : ℝ), h3, h1, h2]; ring]
    exact sq_nonneg _
  have hfs : 0 ≤ f s := (by dsimp only [f]; norm_num : f 0 = 0) ▸ hmono hs
  rw [ProbabilityTheory.bennettPhi_def, ProbabilityTheory.bennettPhi_def]
  dsimp only [f] at hfs; linarith

/-- Rational Bernstein majorant for `bennettPhi`: for `0 ≤ s < 3`,
`bennettPhi s ≤ s ^ 2 / (2 * (1 - s / 3))`. -/
theorem bennettPhi_le_bernstein {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < 3) :
    ProbabilityTheory.bennettPhi s ≤ s ^ 2 / (2 * (1 - s / 3)) := by
  rw [ProbabilityTheory.bennettPhi_def]
  linarith [Real.exp_le_one_add_add_sq_div_of_le le_rfl hs0 hs3]

/-! ### 2. Erratum 1: Convexity of the Jensen Step and Disproof of `eq:pcond` -/

private lemma hasDerivAt_exp_neg_div {A B Θ x : ℝ} (hu : 0 < Θ * x + B) :
    HasDerivAt (fun y ↦ Real.exp (-A / (Θ * y + B)))
      (Real.exp (-A / (Θ * x + B)) * (A * Θ / (Θ * x + B) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Θ * y + B) Θ x := by
    simpa using ((hasDerivAt_id x).const_mul Θ).add_const B
  have hinv : HasDerivAt (fun y : ℝ ↦ (Θ * y + B)⁻¹) (-Θ / (Θ * x + B) ^ 2) x :=
    (hlin.inv hu.ne').congr_deriv (by ring)
  have harg : HasDerivAt (fun y : ℝ ↦ -A / (Θ * y + B)) (A * Θ / (Θ * x + B) ^ 2) x :=
    ((hinv.const_mul (-A)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_deriv (by ring)
  exact harg.exp

private lemma hasDerivAt_deriv_exp_neg_div {A B Θ x : ℝ} (hu : 0 < Θ * x + B) :
    HasDerivAt (fun y ↦ Real.exp (-A / (Θ * y + B)) * (A * Θ / (Θ * y + B) ^ 2))
      (Real.exp (-A / (Θ * x + B)) *
        (A * Θ ^ 2 * (A - 2 * (Θ * x + B)) / (Θ * x + B) ^ 4)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Θ * y + B) Θ x := by
    simpa using ((hasDerivAt_id x).const_mul Θ).add_const B
  have hsq : HasDerivAt (fun y : ℝ ↦ (Θ * y + B) ^ 2) (2 * (Θ * x + B) * Θ) x :=
    ((hlin.mul hlin).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [sq])).congr_deriv (by ring)
  have hinv2 : HasDerivAt (fun y : ℝ ↦ ((Θ * y + B) ^ 2)⁻¹) (-2 * Θ / (Θ * x + B) ^ 3) x :=
    (hsq.inv (pow_ne_zero 2 hu.ne')).congr_deriv (by field_simp [hu.ne'])
  have hfrac : HasDerivAt (fun y : ℝ ↦ A * Θ / (Θ * y + B) ^ 2)
      (-2 * A * Θ ^ 2 / (Θ * x + B) ^ 3) x :=
    ((hinv2.const_mul (A * Θ)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [div_eq_mul_inv])).congr_deriv (by ring)
  exact ((hasDerivAt_exp_neg_div hu).mul hfrac).congr_deriv (by field_simp [hu.ne']; ring)

/-- Strict convexity of `x ↦ exp (-A / (Θ * x + B))` on `{x : ℝ | 0 ≤ x ∧ Θ * x + B < A / 2}`
for `A > 0`, `B ≥ 0`, `Θ > 0`, showing that Jensen's inequality in the conditional Bernstein step
goes in the opposite direction on this sub-exponential interval. -/
theorem strictConvexOn_exp_neg_div {A B Θ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hΘ : 0 < Θ) :
    StrictConvexOn ℝ {x : ℝ | 0 ≤ x ∧ Θ * x + B < A / 2}
      (fun x ↦ Real.exp (-A / (Θ * x + B))) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-A / (Θ * x + B))
  let f' : ℝ → ℝ := fun x ↦ Real.exp (-A / (Θ * x + B)) * (A * Θ / (Θ * x + B) ^ 2)
  let s : Set ℝ := {x : ℝ | 0 ≤ x ∧ Θ * x + B < A / 2}
  let s₀ : Set ℝ := {x : ℝ | 0 < x ∧ Θ * x + B < A / 2}
  have hs_eq : s = Ici 0 ∩ Iio ((A / 2 - B) / Θ) := by
    ext x; simp only [s, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_Iio, lt_div_iff₀ hΘ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have hs_conv : Convex ℝ s := hs_eq ▸ (convex_Ici 0).inter (convex_Iio _)
  have hs₀_eq : s₀ = Ioo 0 ((A / 2 - B) / Θ) := by
    ext x; simp only [s₀, mem_ofPred_eq, mem_Ioo, lt_div_iff₀ hΘ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have hs₀_sc : StrictConvexOn ℝ s₀ f := by
    refine strictConvexOn_of_deriv2_pos' (hs₀_eq ▸ convex_Ioo _ _) (fun x hx ↦
      (hasDerivAt_exp_neg_div (by nlinarith [hx.1, hB, hΘ])).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    have hu : 0 < Θ * x + B := by nlinarith [hx.1, hB, hΘ]
    have h_eq : deriv f =ᶠ[𝓝 x] f' := by
      filter_upwards [(hs₀_eq ▸ isOpen_Ioo).mem_nhds hx] with y hy
      exact (hasDerivAt_exp_neg_div (by nlinarith [hy.1, hB, hΘ])).deriv
    change 0 < deriv (deriv f) x
    rw [h_eq.deriv_eq, (hasDerivAt_deriv_exp_neg_div hu).deriv]
    have hdiff : 0 < A - 2 * (Θ * x + B) := by linarith [hx.2]
    positivity
  rcases hB.eq_or_lt with rfl | hB_pos
  · refine ⟨hs_conv, ?_⟩
    suffices hlt : ∀ ⦃x y : ℝ⦄, x ∈ s → y ∈ s → x < y →
        ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 → f (a * x + b * y) < a * f x + b * f y by
      intro x hx y hy hxy a b ha hb hab
      rcases lt_or_gt_of_ne hxy with hlt_xy | hgt_xy
      · simpa only [smul_eq_mul] using hlt hx hy hlt_xy ha hb hab
      · simpa only [smul_eq_mul, add_comm] using hlt hy hx hgt_xy hb ha (by linarith)
    intro x y hx hy hxy a b ha hb hab
    have hy₀ : y ∈ s₀ := ⟨lt_of_le_of_lt hx.1 hxy, hy.2⟩
    rcases lt_or_eq_of_le hx.1 with hx_pos | rfl
    · exact hs₀_sc.2 ⟨hx_pos, hx.2⟩ hy₀ hxy.ne ha hb hab
    · have hby_pos := mul_pos hb hy₀.1; have hby_lt : b * y < y := by nlinarith [hy₀.1]
      have hf0 : f 0 = 1 := by dsimp only [f]; simp
      have htend_f : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun z : ℝ ↦ Θ * z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using ((continuous_const_mul Θ).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have hmul : Tendsto (fun z : ℝ ↦ Θ * z) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨hc, eventually_of_mem self_mem_nhdsWithin fun z hz ↦ mul_pos hΘ hz⟩
        have hbot : Tendsto (fun z : ℝ ↦ (-A) * (Θ * z)⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
          (tendsto_inv_nhdsGT_zero.comp hmul).const_mul_atTop_of_neg (neg_lt_zero.mpr hA)
        rw [show f = fun z : ℝ ↦ Real.exp ((-A) * (Θ * z)⁻¹) from
          funext fun z ↦ by simp [f, div_eq_mul_inv]]
        exact Real.tendsto_exp_atBot.comp hbot
      have htend_u : Tendsto (fun z : ℝ ↦ a * y / (y - z)) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
        have hc : ContinuousAt (fun z : ℝ ↦ a * y / (y - z)) 0 :=
          continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith [hy₀.1])
        simpa [hy₀.1.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have htend_v : Tendsto (fun z : ℝ ↦ (b * y - z) / (y - z)) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
        have hc : ContinuousAt (fun z : ℝ ↦ (b * y - z) / (y - z)) 0 :=
          (continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.sub continuousAt_id) (by linarith [hy₀.1])
        simpa [hy₀.1.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have htend_rhs : Tendsto (fun z : ℝ ↦ a * y / (y - z) * f z + (b * y - z) / (y - z) * f y)
          (𝓝[>] (0 : ℝ)) (𝓝 (b * f y)) := by
        simpa using (htend_u.mul htend_f).add (htend_v.mul_const (f y))
      have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ),
          f (a * 0 + b * y) ≤ a * y / (y - z) * f z + (b * y - z) / (y - z) * f y := by
        filter_upwards [Ioo_mem_nhdsGT hby_pos] with z hz
        have hzy : z < y := hz.2.trans hby_lt; have hyz_pos : 0 < y - z := sub_pos.mpr hzy
        have huv : a * y / (y - z) + (b * y - z) / (y - z) = 1 := by
          field_simp [hyz_pos.ne']; linear_combination y * hab
        have hcomb : a * y / (y - z) * z + (b * y - z) / (y - z) * y = a * 0 + b * y := by
          field_simp [hyz_pos.ne']; linear_combination y * z * hab
        have hsc := hs₀_sc.2 ⟨hz.1, by nlinarith [hy₀.2, hΘ]⟩ hy₀ hzy.ne
          (div_pos (mul_pos ha hy₀.1) hyz_pos) (div_pos (sub_pos.mpr hz.2) hyz_pos) huv
        simp only [smul_eq_mul] at hsc; rw [hcomb] at hsc; exact hsc.le
      rw [hf0, mul_one]; linarith [ge_of_tendsto htend_rhs hev]
  · refine strictConvexOn_of_deriv2_pos hs_conv (fun x hx ↦
      (hasDerivAt_exp_neg_div (by nlinarith [hx.1, hB_pos, hΘ])).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    have hx_s : x ∈ s := interior_subset hx
    have hu : 0 < Θ * x + B := by nlinarith [hx_s.1, hB_pos, hΘ]
    have h_eq : deriv f =ᶠ[𝓝 x] f' := by
      filter_upwards [(isOpen_lt continuous_const ((continuous_const_mul Θ).add continuous_const)
        ).mem_nhds hu] with y hy
      exact (hasDerivAt_exp_neg_div hy).deriv
    change 0 < deriv (deriv f) x
    rw [h_eq.deriv_eq, (hasDerivAt_deriv_exp_neg_div hu).deriv]
    have hdiff : 0 < A - 2 * (Θ * x + B) := by linarith [hx_s.2]
    positivity

/-- Explicit counterexample to the claimed conditional Bernstein inequality on the canonical
Poisson–Gamma mixture with `n = 1`, `α = 1`, `β = 1`, `θ = 10`, and `λ = 170`. -/
theorem disproof_pcond_bound :
    let P := poissonGammaJointMeasure 1 1 (fun _ : Fin 1 ↦ (10 : ℝ≥0))
    2 * Real.exp (-((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6)) <
      P.real {p | 170 / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin 1 ↦
        |∑ i ∈ Finset.Iic k,
          ((p.2 i : ℝ) - p.1 * ((fun _ : Fin 1 ↦ (10 : ℝ≥0)) i : ℝ))|} := by
  let θ : Fin 1 → ℝ≥0 := fun _ ↦ 10
  let P := poissonGammaJointMeasure 1 1 θ
  let S : Set (ℝ × (Fin 1 → ℕ)) :=
    {p | 170 / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin 1 ↦
      |∑ i ∈ Finset.Iic k, ((p.2 i : ℝ) - p.1 * (θ i : ℝ))|}
  let A : Set ℝ := Set.Ioo (67 / 4 : ℝ) 17
  let B : Set (Fin 1 → ℕ) := {y : Fin 1 → ℕ | y 0 = 255}
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_poissonGammaJointMeasure one_pos one_pos θ
  have hA_meas : MeasurableSet A := measurableSet_Ioo
  have hB_meas : MeasurableSet B := (measurableSet_singleton 255).preimage (measurable_pi_apply 0)
  have hAB_sub : A ×ˢ B ⊆ S := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    refine le_trans ?_ (Finset.le_sup' (fun k : Fin 1 ↦
      |∑ i ∈ Finset.Iic k, ((y i : ℝ) - u * (θ i : ℝ))|) (Finset.mem_univ (0 : Fin 1)))
    have hIic : Finset.Iic (0 : Fin 1) = {(0 : Fin 1)} := by ext i; simp [Fin.eq_zero i]
    have hy0 : (y 0 : ℝ) = 255 := by exact_mod_cast hy
    have hθ0 : (θ 0 : ℝ) = 10 := by norm_num [θ]
    rw [hIic, Finset.sum_singleton, hy0, hθ0]
    exact le_trans (by linarith [hu.2]) (le_abs_self _)
  have hB_eq : B = Set.univ.pi (fun _ : Fin 1 ↦ ({255} : Set ℕ)) := by
    ext y; simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
      forall_const]
    exact ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
  have hker_le : ∀ u ∈ A,
      ENNReal.ofReal (Real.exp (-170) * (335 / 2 : ℝ) ^ 255 / (Nat.factorial 255 : ℝ)) ≤
        poissonProdKernel θ u B := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hu1 : 335 / 2 ≤ 10 * u := by linarith [hu.1]
    have hu2 : -170 ≤ -(10 * u) := by linarith [hu.2]
    rw [poissonProdKernel_apply, hB_eq, Measure.pi_pi, Fin.prod_univ_one]
    simp only [poissonMeasure_singleton, θ]
    rw [show (((10 : ℝ≥0) * Real.toNNReal u : ℝ≥0) : ℝ) = 10 * u by
      simp [Real.coe_toNNReal u hu0]]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
  have hgamma_le : ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-17)) ≤ gammaMeasure 1 1 A := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hA_meas]
    have hpt : ∀ u ∈ A, ENNReal.ofReal (Real.exp (-17)) ≤
        ENNReal.ofReal (gammaPDFReal 1 1 u) := fun u hu ↦ by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg (by linarith [hu.1])]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
        mul_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hu.2]))
    calc ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-17))
        = ENNReal.ofReal (Real.exp (-17)) * volume A := by
          rw [Real.volume_Ioo, mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1; norm_num
      _ = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-17)) := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ u in A, ENNReal.ofReal (gammaPDFReal 1 1 u) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
  let c₀ : ℝ := Real.exp (-170) * (335 / 2 : ℝ) ^ 255 / (Nat.factorial 255 : ℝ)
  have hP_real : (1 / 4 : ℝ) * Real.exp (-187) * (335 / 2 : ℝ) ^ 255 /
      (Nat.factorial 255 : ℝ) ≤ P.real S := by
    have hP_AB : ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-187) * (335 / 2 : ℝ) ^ 255 /
        (Nat.factorial 255 : ℝ)) ≤ P (A ×ˢ B) := by
      change ENNReal.ofReal _ ≤ poissonGammaJointMeasure 1 1 θ (A ×ˢ B)
      rw [poissonGammaJointMeasure_def, Measure.compProd_apply_prod hA_meas hB_meas]
      calc ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-187) * (335 / 2 : ℝ) ^ 255 /
            (Nat.factorial 255 : ℝ))
          = ENNReal.ofReal c₀ * ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-17)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [c₀]
            rw [show (-187 : ℝ) = -170 + -17 by norm_num, Real.exp_add]; ring
        _ ≤ ENNReal.ofReal c₀ * gammaMeasure 1 1 A := by gcongr
        _ = ∫⁻ _ in A, ENNReal.ofReal c₀ ∂(gammaMeasure 1 1) := (setLIntegral_const A _).symm
        _ ≤ ∫⁻ u in A, poissonProdKernel θ u B ∂(gammaMeasure 1 1) :=
            setLIntegral_mono_ae ((Kernel.measurable_coe _ hB_meas).aemeasurable)
              (ae_of_all _ hker_le)
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P S)).mp
      (hP_AB.trans (measure_mono hAB_sub))
  have hexp_140 : Real.exp (187 - ((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6)) <
      (27183 / 10000 : ℝ) ^ 140 := by
    have hle140 : 187 - ((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6) ≤ (140 : ℕ) := by norm_num
    have hexp_e : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp (187 - ((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6))
        ≤ Real.exp ((140 : ℕ) : ℝ) := Real.exp_le_exp.mpr hle140
      _ = Real.exp 1 ^ 140 := by rw [← Real.exp_nat_mul, mul_one]
      _ < (27183 / 10000 : ℝ) ^ 140 := pow_lt_pow_left₀ hexp_e (Real.exp_pos 1).le (by norm_num)
  have hreal_nat : (8 : ℝ) * 2 ^ 255 * (Nat.factorial 255 : ℝ) * (27183 / 10000 : ℝ) ^ 140 <
      (335 : ℝ) ^ 255 := by
    have hnat : (8 : ℕ) * 2 ^ 255 * Nat.factorial 255 * 27183 ^ 140 < 335 ^ 255 * 10000 ^ 140 :=
      by norm_num
    have hcast : ((8 : ℕ) * 2 ^ 255 * Nat.factorial 255 * 27183 ^ 140 : ℝ) <
        ((335 ^ 255 * 10000 ^ 140 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; rw [div_pow]
    exact (lt_div_iff₀' (by positivity)).mp (by
      rw [div_eq_mul_inv, mul_assoc, mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 10000 ^ 140)]
      linarith)
  have hmul : (8 : ℝ) * 2 ^ 255 * (Nat.factorial 255 : ℝ) *
      Real.exp (187 - ((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6)) < (335 : ℝ) ^ 255 :=
    (mul_lt_mul_of_pos_left hexp_140 (by positivity)).trans hreal_nat
  have hid_exp : Real.exp (-187) *
      Real.exp (187 - ((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6)) =
      Real.exp (-((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcomb : 2 * Real.exp (-((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6)) <
      (1 / 4 : ℝ) * Real.exp (-187) * (335 / 2 : ℝ) ^ 255 / (Nat.factorial 255 : ℝ) := by
    have hstep := mul_lt_mul_of_pos_left hmul
      (by positivity : 0 < Real.exp (-187) / (4 * 2 ^ 255 * (Nat.factorial 255 : ℝ)))
    rw [div_pow]
    calc 2 * Real.exp (-((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6))
        = Real.exp (-187) / (4 * 2 ^ 255 * (Nat.factorial 255 : ℝ)) *
            ((8 : ℝ) * 2 ^ 255 * (Nat.factorial 255 : ℝ) *
              Real.exp (187 - ((170 : ℝ) ^ 2 / 16) / (1 * 10 / 1 + 170 / 6))) := by
            rw [← hid_exp]; field_simp; norm_num
      _ < Real.exp (-187) / (4 * 2 ^ 255 * (Nat.factorial 255 : ℝ)) * (335 : ℝ) ^ 255 := hstep
      _ = (1 / 4 : ℝ) * Real.exp (-187) * ((335 : ℝ) ^ 255 / 2 ^ 255) /
            (Nat.factorial 255 : ℝ) := by ring
  exact hcomb.trans_le hP_real

/-- Universal negation of the claimed conditional Bernstein inequality under all standing
hypotheses (`0 < α`, `0 < β`, `0 < lam`, `∀ i, 0 < θ i`, `HasPoissonGammaLaw`). -/
theorem not_eq_pcond_universal :
    ¬ (∀ (n : ℕ) [NeZero n] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (Λ : Ω → ℝ) (X : Fin n → Ω → ℕ) (α β lam : ℝ)
        (θ : Fin n → ℝ≥0), 0 < α → 0 < β → 0 < lam → (∀ i, 0 < θ i) →
        HasPoissonGammaLaw Λ X α β θ P →
        P.real {ω | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
          |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|} ≤
          2 * Real.exp (-(lam ^ 2 / 16) / (α * (∑ i : Fin n, (θ i : ℝ)) / β + lam / 6))) := by
  intro hall
  let θ : Fin 1 → ℝ≥0 := fun _ ↦ 10; let P := poissonGammaJointMeasure 1 1 θ
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_poissonGammaJointMeasure one_pos one_pos θ
  have hspec := hall 1 (ℝ × (Fin 1 → ℕ)) P Prod.fst (fun i p ↦ p.2 i) 1 1 170 θ
    one_pos one_pos (by norm_num) (fun _ ↦ by norm_num [θ])
    (hasPoissonGammaLaw_canonical one_pos one_pos θ)
  have hsum : ∑ i : Fin 1, (θ i : ℝ) = 10 := by simp [θ]
  rw [hsum] at hspec; exact (disproof_pcond_bound).not_ge hspec

/-! ### 3. Erratum 2: Disproof of the Claimed Gamma Sub-Exponential Tail Bound -/

/-- Explicit counterexample to the claimed Gamma sub-exponential tail bound at `α = 40`,
`β = 40`, and `u = 1`. -/
theorem disproof_gamma_subexp_claim_L513 :
    2 * Real.exp (-min ((40 : ℝ) ^ 2 * 1 ^ 2 / (2 * 40)) (40 * 1 / 2)) <
      (gammaMeasure 40 40).real {x : ℝ | 1 ≤ |x - 40 / 40|} := by
  let A : Set ℝ := Set.Ioo 2 (41 / 20 : ℝ); let S : Set ℝ := {x : ℝ | 1 ≤ |x - 40 / 40|}
  have hA_meas : MeasurableSet A := measurableSet_Ioo
  have hAS : A ⊆ S := fun x hx ↦
    (show (1 : ℝ) ≤ x - 40 / 40 by norm_num; linarith [hx.1]).trans (le_abs_self _)
  have _ : IsProbabilityMeasure (gammaMeasure 40 40) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  let d₀ : ℝ := (40 : ℝ) ^ 40 / (Nat.factorial 39 : ℝ) * (2 : ℝ) ^ 39 * Real.exp (-82)
  have hgamma_lb : ENNReal.ofReal ((1 / 20 : ℝ) * d₀) ≤ gammaMeasure 40 40 A := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hA_meas]
    have hpt : ∀ x ∈ A, ENNReal.ofReal d₀ ≤ ENNReal.ofReal (gammaPDFReal 40 40 x) := fun x hx ↦ by
      have hpdf := TauCeti.Probability.gammaPDFReal_nat_eq (k := 40) (by norm_num)
        (r := 40) (by linarith [hx.1])
      rw [show ((40 : ℕ) : ℝ) = 40 by norm_num, show (40 - 1 : ℕ) = 39 by rfl] at hpdf
      rw [hpdf]; refine ENNReal.ofReal_le_ofReal ?_
      have hxpow : (2 : ℝ) ^ 39 ≤ x ^ 39 := pow_le_pow_left₀ (by norm_num) hx.1.le 39
      have hxexp : Real.exp (-82) ≤ Real.exp (-(40 * x)) :=
        Real.exp_le_exp.mpr (by linarith [hx.2])
      have hcoef : 0 ≤ (40 : ℝ) ^ 40 / (Nat.factorial 39 : ℝ) := by positivity
      calc d₀ = (40 : ℝ) ^ 40 / (Nat.factorial 39 : ℝ) * (2 : ℝ) ^ 39 * Real.exp (-82) := rfl
        _ ≤ (40 : ℝ) ^ 40 / (Nat.factorial 39 : ℝ) * x ^ 39 * Real.exp (-82) := by gcongr
        _ ≤ (40 : ℝ) ^ 40 / (Nat.factorial 39 : ℝ) * x ^ 39 * Real.exp (-(40 * x)) := by gcongr
    calc ENNReal.ofReal ((1 / 20 : ℝ) * d₀)
        = ENNReal.ofReal d₀ * volume A := by
          rw [Real.volume_Ioo, mul_comm, ← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num
      _ = ∫⁻ _ in A, ENNReal.ofReal d₀ := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (gammaPDFReal 40 40 x) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
  have hreal_lb : (1 / 20 : ℝ) * d₀ ≤ (gammaMeasure 40 40).real S := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ S)).mp
      (hgamma_lb.trans (measure_mono hAS))
  have hexp_62 : Real.exp 62 < (27183 / 10000 : ℝ) ^ 62 := by
    have hexp_e : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (62 : ℝ) = (62 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp_e (Real.exp_pos 1).le (by norm_num)
  have hreal_nat : (40 : ℝ) * (Nat.factorial 39 : ℝ) * (27183 / 10000 : ℝ) ^ 62 <
      (40 : ℝ) ^ 40 * (2 : ℝ) ^ 39 := by
    have hnat : (40 : ℕ) * Nat.factorial 39 * 27183 ^ 62 < 40 ^ 40 * 2 ^ 39 * 10000 ^ 62 :=
      by norm_num
    have hcast : ((40 : ℕ) * Nat.factorial 39 * 27183 ^ 62 : ℝ) <
        ((40 ^ 40 * 2 ^ 39 * 10000 ^ 62 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; rw [div_pow]
    linarith [show (0 : ℝ) < 10000 ^ 62 by positivity,
      show (40 : ℝ) * (Nat.factorial 39 : ℝ) * (27183 ^ 62 / 10000 ^ 62) * 10000 ^ 62 =
        40 * (Nat.factorial 39 : ℝ) * 27183 ^ 62 by ring]
  have hmul : (40 : ℝ) * (Nat.factorial 39 : ℝ) * Real.exp 62 < (40 : ℝ) ^ 40 * (2 : ℝ) ^ 39 :=
    (mul_lt_mul_of_pos_left hexp_62 (by positivity)).trans hreal_nat
  have hid : Real.exp (-82) * Real.exp 62 = Real.exp (-20) := by rw [← Real.exp_add]; norm_num
  have hcomb : 2 * Real.exp (-20) < (1 / 20 : ℝ) * d₀ := by
    have hstep := mul_lt_mul_of_pos_left hmul
      (by positivity : 0 < Real.exp (-82) / (20 * (Nat.factorial 39 : ℝ)))
    calc 2 * Real.exp (-20)
        = Real.exp (-82) / (20 * (Nat.factorial 39 : ℝ)) *
            ((40 : ℝ) * (Nat.factorial 39 : ℝ) * Real.exp 62) := by
          rw [← hid]; field_simp; norm_num
      _ < Real.exp (-82) / (20 * (Nat.factorial 39 : ℝ)) * ((40 : ℝ) ^ 40 * (2 : ℝ) ^ 39) := hstep
      _ = (1 / 20 : ℝ) * d₀ := by dsimp only [d₀]; ring
  rw [show min ((40 : ℝ) ^ 2 * 1 ^ 2 / (2 * 40)) (40 * 1 / 2) = 20 by norm_num]
  exact hcomb.trans_le hreal_lb

/-- Universal negation of the claimed Gamma sub-exponential tail inequality across all positive
parameters `α, β, u > 0`. -/
theorem not_gamma_subexp_claim_L513 :
    ¬ (∀ α β u : ℝ, 0 < α → 0 < β → 0 < u →
        (gammaMeasure α β).real {x : ℝ | u ≤ |x - α / β|} ≤
          2 * Real.exp (-min (β ^ 2 * u ^ 2 / (2 * α)) (β * u / 2))) := by
  intro hall
  exact disproof_gamma_subexp_claim_L513.not_ge (hall 40 40 1 (by norm_num) (by norm_num) one_pos)

/-! ### 4. Sharp Gamma Sub-Gamma Repairs and Conditional Poisson Maximal Repairs -/

/-- Sharp two-regime sub-exponential repair for the Gamma tail bound (`β ^ 2 * u ^ 2 / (8 * α)`
instead of `β ^ 2 * u ^ 2 / (2 * α)`). -/
theorem gamma_subexp_sharp_repair {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 0 ≤ u) :
    (gammaMeasure α β).real {x : ℝ | u ≤ |x - α / β|} ≤
      2 * Real.exp (-min (β ^ 2 * u ^ 2 / (8 * α)) (β * u / 2)) := by
  let a : ℝ≥0 := ⟨α, hα.le⟩; let r : ℝ≥0 := ⟨β, hβ.le⟩
  have ha : 0 < a := hα; have hr : 0 < r := hβ
  have ha_coe : (a : ℝ) = α := rfl; have hr_coe : (r : ℝ) = β := rfl
  have _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hright_rate : min (β ^ 2 * u ^ 2 / (8 * α)) (β * u / 2) ≤
      ((a / r ^ 2 : ℝ≥0) : ℝ) / ((1 / r : ℝ≥0) : ℝ) ^ 2 *
        ProbabilityTheory.subGammaRate
          (((1 / r : ℝ≥0) : ℝ) * u / ((a / r ^ 2 : ℝ≥0) : ℝ)) := by
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_one, ha_coe, hr_coe]
    rw [show (α / β ^ 2) / (1 / β) ^ 2 = α by field_simp [hβ.ne'],
      show (1 / β) * u / (α / β ^ 2) = β * u / α by field_simp [hα.ne', hβ.ne']]
    have hsub := mul_le_mul_of_nonneg_left
      (subGammaRate_ge_min_quad_linear (by positivity : 0 ≤ β * u / α)) hα.le
    have hmin_eq : α * min ((β * u / α) ^ 2 / 8) (β * u / α / 2) =
        min (β ^ 2 * u ^ 2 / (8 * α)) (β * u / 2) := by
      rw [mul_min_of_nonneg _ _ hα.le]; congr 1 <;> field_simp [hα.ne']
    linarith [hmin_eq]
  have hright : (gammaMeasure α β).real {x : ℝ | u ≤ x - α / β} ≤
      Real.exp (-min (β ^ 2 * u ^ 2 / (8 * α)) (β * u / 2)) :=
    (ProbabilityTheory.HasSubGammaMGF.measureReal_ge_le_exp_subGammaRate
      (ProbabilityTheory.hasSubGammaMGF_sub_gammaMeasure ha hr)
      (by positivity) (by positivity) hu).trans (Real.exp_le_exp.mpr (by linarith))
  have hleft_rate : min (β ^ 2 * u ^ 2 / (8 * α)) (β * u / 2) ≤
      u ^ 2 / (2 * (((a / r ^ 2 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ) * u)) := by
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_zero, ha_coe, hr_coe]
    rw [show u ^ 2 / (2 * (α / β ^ 2 + 0 * u)) = β ^ 2 * u ^ 2 / (2 * α) by
      field_simp [hα.ne', hβ.ne']; ring]
    exact (min_le_left _ _).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hleft : (gammaMeasure α β).real {x : ℝ | u ≤ -(x - α / β)} ≤
      Real.exp (-min (β ^ 2 * u ^ 2 / (8 * α)) (β * u / 2)) := by
    rw [show {x : ℝ | u ≤ -(x - α / β)} = {x : ℝ | u ≤ α / β - x} by ext x; simp [neg_sub]]
    refine (ProbabilityTheory.HasSubGammaMGF.measureReal_ge_le
      (ProbabilityTheory.hasSubGammaMGF_const_sub_gammaMeasure ha hr) hu).trans ?_
    rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg_iff.mpr hleft_rate)
  exact (TauCeti.measureReal_le_abs_le_add).trans ((add_le_add hright hleft).trans_eq (by ring))

/-- Sharp Bernstein-form repair for the Gamma tail bound:
`(gammaMeasure α β).real {x | u ≤ |x - α / β|} ≤ 2 * exp (-β^2 u^2 / (2 * (α + β u)))`. -/
theorem gamma_subexp_bernstein_repair {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 0 ≤ u) :
    (gammaMeasure α β).real {x : ℝ | u ≤ |x - α / β|} ≤
      2 * Real.exp (-β ^ 2 * u ^ 2 / (2 * (α + β * u))) := by
  let a : ℝ≥0 := ⟨α, hα.le⟩; let r : ℝ≥0 := ⟨β, hβ.le⟩
  have ha_coe : (a : ℝ) = α := rfl; have hr_coe : (r : ℝ) = β := rfl
  refine ((ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_gammaMeasure
    (a := a) (r := r) hα hβ).measureReal_abs_ge_le hu).trans_eq ?_
  congr 2; simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_one, ha_coe, hr_coe]
  field_simp [hα.ne', hβ.ne']

private lemma iIndepFun_max_sum_ge_le_prod_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {Z : Fin n → Ω → ℝ} (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {t s : ℝ} (hs0 : 0 ≤ s)
    (hZ_int : ∀ i, Integrable (fun ω ↦ Real.exp (s * Z i ω)) μ)
    (hZ_mgf : ∀ i, 1 ≤ mgf (Z i) μ s) :
    μ.real {ω | ∃ k : Fin n, t ≤ ∑ i ∈ Finset.Iic k, Z i ω} ≤
      Real.exp (-s * t) * ∏ i : Fin n, mgf (Z i) μ s := by
  let S : Fin n → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Iic k, Z i ω
  let S_tot : Ω → ℝ := fun ω ↦ ∑ i : Fin n, Z i ω
  let T : Fin n → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.Ioi k, Z i ω
  have hS_meas : ∀ k, Measurable (S k) := fun k ↦ Finset.measurable_sum _ fun i _ ↦ hZ_meas i
  have hsplit : ∀ k ω, S k ω + T k ω = S_tot ω := fun k ω ↦ by
    dsimp only [S, T, S_tot]
    rw [← show (Finset.Iic k)ᶜ = Finset.Ioi k by ext i; simp [not_le]]
    exact Finset.sum_add_sum_compl (Finset.Iic k) (fun i ↦ Z i ω)
  let E : Fin n → Set Ω := fun k ↦ {ω | t ≤ S k ω ∧ ∀ j : Fin n, j < k → S j ω < t}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ by
    rw [show E k = {ω | t ≤ S k ω} ∩ ⋂ j ∈ Finset.Iio k, {ω | S j ω < t} by ext ω; simp [E]]
    exact (measurableSet_le measurable_const (hS_meas k)).inter
      (Finset.measurableSet_biInter (Finset.Iio k) fun j _ ↦
        measurableSet_lt (hS_meas j) measurable_const)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ (lt_or_gt_of_ne hne).elim
      (fun h ↦ (h2.2 k₁ h).not_ge h1.1) (fun h ↦ (h1.2 k₂ h).not_ge h2.1)
  have hU_eq : {ω | ∃ k : Fin n, t ≤ S k ω} = ⋃ k : Fin n, E k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨k, hk⟩
      let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ t ≤ S j ω)
      have hF : F.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      refine ⟨F.min' hF, (Finset.mem_filter.mp (Finset.min'_mem F hF)).2, fun j hj ↦ ?_⟩
      by_contra hge; push Not at hge
      exact (Finset.min'_le F j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)).not_gt hj
    · rintro ⟨k, hk, _⟩; exact ⟨k, hk⟩
  have hStot_int : Integrable (fun ω ↦ Real.exp (s * S_tot ω)) μ := by
    simpa only [Finset.sum_apply, S_tot] using
      hZ_indep.integrable_exp_mul_sum hZ_meas (fun i _ ↦ hZ_int i)
  have hStot_int_val : ∫ ω, Real.exp (s * S_tot ω) ∂μ = ∏ i : Fin n, mgf (Z i) μ s := by
    simpa only [mgf, Finset.sum_apply, S_tot] using hZ_indep.mgf_sum hZ_meas Finset.univ
  have hE_bound : ∀ k : Fin n, Real.exp (s * t) * μ.real (E k) ≤
      ∫ ω in E k, Real.exp (s * S_tot ω) ∂μ := fun k ↦ by
    have hTk_int : Integrable (fun ω ↦ Real.exp (s * T k ω)) μ := by
      simpa only [Finset.sum_apply, T] using
        hZ_indep.integrable_exp_mul_sum hZ_meas (fun i _ ↦ hZ_int i)
    have hTk_mgf : 1 ≤ ∫ ω, Real.exp (s * T k ω) ∂μ := by
      have hmgf := hZ_indep.mgf_sum (t := s) hZ_meas (Finset.Ioi k)
      simp only [mgf, Finset.sum_apply] at hmgf
      dsimp only [T]; rw [hmgf]
      exact Finset.one_le_prod₀ fun i _ ↦ hZ_mgf i
    have hind : IndepFun ((E k).indicator (fun _ ↦ (1 : ℝ)))
        (fun ω ↦ Real.exp (s * T k ω)) μ := by
      have hfin := hZ_indep.indepFun_finset (Finset.Iic k) (Finset.Ioi k)
        (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
          (Finset.mem_Ioi.mp hi2).not_ge (Finset.mem_Iic.mp hi1)) hZ_meas
      let Ak : Set (Finset.Iic k → ℝ) :=
        {x | t ≤ (∑ i : Finset.Iic k, x i) ∧ ∀ j : Finset.Iic k, (j : Fin n) < k →
          (∑ i : Finset.Iic k, if (i : Fin n) ≤ (j : Fin n) then x i else 0) < t}
      have hAk_meas : MeasurableSet Ak := by
        rw [show Ak = {x | t ≤ ∑ i : Finset.Iic k, x i} ∩ ⋂ j : Finset.Iic k,
            ⋂ (_ : (j : Fin n) < k),
              {x | (∑ i : Finset.Iic k, if (i : Fin n) ≤ (j : Fin n) then x i else 0) < t} by
          ext x; simp [Ak]]
        refine (measurableSet_le measurable_const
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).inter
          (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
            measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ ?_) measurable_const)
        by_cases hij : (i : Fin n) ≤ (j : Fin n)
        · simpa [hij] using measurable_pi_apply i
        · simp [hij]
      have hpre : (fun ω (i : Finset.Iic k) ↦ Z i ω) ⁻¹' Ak = E k := by
        ext ω; simp only [Ak, E, Set.mem_preimage, Set.mem_ofPred_eq, S]
        rw [Finset.sum_coe_sort (Finset.Iic k) (fun i ↦ Z i ω)]
        have hsub : ∀ j : Fin n, j < k →
            (∑ i : Finset.Iic k, if (i : Fin n) ≤ j then Z (i : Fin n) ω else 0) =
              ∑ i ∈ Finset.Iic j, Z i ω := fun j hjk ↦ by
          rw [Finset.sum_coe_sort (Finset.Iic k) (fun i ↦ if i ≤ j then Z i ω else 0),
            ← Finset.sum_filter]
          congr 1; ext i; simp only [Finset.mem_Iic, Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hjk.le, h⟩⟩
        exact ⟨fun ⟨hk, hj⟩ ↦ ⟨hk, fun j hjk ↦
            hsub j hjk ▸ hj ⟨j, Finset.mem_Iic.mpr hjk.le⟩ hjk⟩,
          fun ⟨hk, hj⟩ ↦ ⟨hk, fun j hjk ↦ (hsub j.1 hjk).symm ▸ hj j.1 hjk⟩⟩
      rw [show (E k).indicator (fun _ ↦ (1 : ℝ)) =
            (Ak.indicator (fun _ ↦ (1 : ℝ))) ∘ (fun ω (i : Finset.Iic k) ↦ Z i ω) by
          ext ω; rw [Function.comp_apply, ← hpre]
          by_cases hmem : (fun i : Finset.Iic k ↦ Z i ω) ∈ Ak <;> simp [hmem],
        show (fun ω ↦ Real.exp (s * T k ω)) =
            (fun y : Finset.Ioi k → ℝ ↦ Real.exp (s * ∑ i : Finset.Ioi k, y i)) ∘
              (fun ω (i : Finset.Ioi k) ↦ Z i ω) by
          ext ω; dsimp only [T, Function.comp_apply]
          rw [Finset.sum_coe_sort (Finset.Ioi k) (fun i ↦ Z i ω)]]
      exact hfin.comp (measurable_const.indicator hAk_meas) ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).measurable)
    have hpt_le : ∀ ω, Real.exp (s * t) * ((E k).indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp (s * T k ω)) ≤ (E k).indicator (fun ω' ↦ Real.exp (s * S_tot ω')) ω := fun ω ↦ by
      by_cases hω : ω ∈ E k
      · simp only [Set.indicator_of_mem hω, one_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_; rw [← hsplit k ω, mul_add]; gcongr; exact hω.1
      · simp [Set.indicator_of_notMem hω]
    have hint_lhs : Integrable (fun ω ↦ Real.exp (s * t) *
        ((E k).indicator (fun _ ↦ (1 : ℝ)) ω * Real.exp (s * T k ω))) μ :=
      (Integrable.bdd_mul (c := 1) hTk_int
        (measurable_const.indicator (hE_meas k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; by_cases hω : ω ∈ E k <;> simp [hω])).const_mul _
    have hmul_int := integral_mono hint_lhs (hStot_int.indicator (hE_meas k)) hpt_le
    rw [integral_indicator (hE_meas k), integral_const_mul,
      hind.integral_fun_mul_eq_mul_integral
        (measurable_const.indicator (hE_meas k)).aestronglyMeasurable
        hTk_int.aestronglyMeasurable,
      integral_indicator_const _ (hE_meas k), smul_eq_mul, mul_one] at hmul_int
    calc Real.exp (s * t) * μ.real (E k)
        = Real.exp (s * t) * (μ.real (E k) * 1) := by ring
      _ ≤ Real.exp (s * t) * (μ.real (E k) * ∫ ω, Real.exp (s * T k ω) ∂μ) := by gcongr
      _ ≤ ∫ ω in E k, Real.exp (s * S_tot ω) ∂μ := hmul_int
  have hbi : (⋃ k : Fin n, E k) = ⋃ k ∈ (Finset.univ : Finset (Fin n)), E k := by simp
  have hsum_meas : μ.real (⋃ k : Fin n, E k) = ∑ k : Fin n, μ.real (E k) := by
    rw [measureReal_def, hbi, measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hE_disj hne)
      (fun k _ ↦ hE_meas k), ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ (E k))]; rfl
  have hsum_int : ∫ ω in ⋃ k : Fin n, E k, Real.exp (s * S_tot ω) ∂μ =
      ∑ k : Fin n, ∫ ω in E k, Real.exp (s * S_tot ω) ∂μ :=
    hbi ▸ integral_biUnion_finset Finset.univ (fun k _ ↦ hE_meas k)
      (fun k₁ _ k₂ _ hne ↦ hE_disj hne) (fun k _ ↦ hStot_int.integrableOn)
  have htotal : Real.exp (s * t) * μ.real {ω | ∃ k : Fin n, t ≤ S k ω} ≤
      ∏ i : Fin n, mgf (Z i) μ s := calc
    Real.exp (s * t) * μ.real {ω | ∃ k : Fin n, t ≤ S k ω}
      = ∑ k : Fin n, Real.exp (s * t) * μ.real (E k) := by rw [hU_eq, hsum_meas, Finset.mul_sum]
    _ ≤ ∑ k : Fin n, ∫ ω in E k, Real.exp (s * S_tot ω) ∂μ :=
        Finset.sum_le_sum fun k _ ↦ hE_bound k
    _ = ∫ ω in ⋃ k : Fin n, E k, Real.exp (s * S_tot ω) ∂μ := hsum_int.symm
    _ ≤ ∫ ω, Real.exp (s * S_tot ω) ∂μ :=
        setIntegral_le_integral hStot_int (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    _ = ∏ i : Fin n, mgf (Z i) μ s := hStot_int_val
  rw [show -s * t = -(s * t) by ring, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr htotal

/-- Finite-exit Doob exponential maximal inequality for independent centered Poisson variables:
for any `r : Fin n → ℝ≥0`, `t : ℝ`, and `0 ≤ s`,
`(Measure.pi fun i ↦ poissonMeasure (r i)).real {y | t ≤ max_k |∑_{i ≤ k} (y i - r i)|} ≤
  2 * exp (-s * t + (∑ i, r i) * bennettPhi s)`. -/
theorem poisson_sum_max_ge_le_mgf {n : ℕ} [NeZero n] (r : Fin n → ℝ≥0) {t s : ℝ}
    (hs0 : 0 ≤ s) :
    (Measure.pi fun i ↦ poissonMeasure (r i)).real
      {y : Fin n → ℕ | t ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        |∑ i ∈ Finset.Iic k, ((y i : ℝ) - (r i : ℝ))|} ≤
      2 * Real.exp (-s * t + (∑ i : Fin n, (r i : ℝ)) * ProbabilityTheory.bennettPhi s) := by
  let μ : Measure (Fin n → ℕ) := Measure.pi fun i ↦ poissonMeasure (r i)
  let Zpos : Fin n → (Fin n → ℕ) → ℝ := fun i y ↦ (y i : ℝ) - (r i : ℝ)
  let Zneg : Fin n → (Fin n → ℕ) → ℝ := fun i y ↦ -((y i : ℝ) - (r i : ℝ))
  have hZpos_meas : ∀ i, Measurable (Zpos i) := fun i ↦
    (Measurable.of_discrete.sub measurable_const).comp (measurable_pi_apply i)
  have hZpos_indep : iIndepFun Zpos μ := iIndepFun_pi
    (fun i ↦ (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ) - (r i : ℝ))).aemeasurable)
  have hZneg_indep : iIndepFun Zneg μ := hZpos_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hmp : ∀ i : Fin n, MeasurePreserving (fun y : Fin n → ℕ ↦ y i) μ (poissonMeasure (r i)) :=
    fun i ↦ measurePreserving_eval (fun j ↦ poissonMeasure (r j)) i
  have hZpos_int : ∀ i, Integrable (fun y ↦ Real.exp (s * Zpos i y)) μ := fun i ↦
    ((hmp i).integrable_comp Measurable.of_discrete.aestronglyMeasurable).mpr
      (ProbabilityTheory.integrable_exp_mul_sub_poissonMeasure (r i) s)
  have hZneg_int : ∀ i, Integrable (fun y ↦ Real.exp (s * Zneg i y)) μ := fun i ↦ by
    have heq : (fun k : ℕ ↦ Real.exp (s * -((k : ℝ) - (r i : ℝ)))) =
        fun k : ℕ ↦ Real.exp ((-s) * ((k : ℝ) - (r i : ℝ))) := by ext k; congr 1; ring
    exact ((hmp i).integrable_comp Measurable.of_discrete.aestronglyMeasurable).mpr
      (heq ▸ ProbabilityTheory.integrable_exp_mul_sub_poissonMeasure (r i) (-s))
  have hZpos_mgf : ∀ i, mgf (Zpos i) μ s =
      Real.exp ((r i : ℝ) * ProbabilityTheory.bennettPhi s) := fun i ↦ by
    have hm := integral_map (μ := μ) (φ := fun y : Fin n → ℕ ↦ y i)
      (f := fun k : ℕ ↦ Real.exp (s * ((k : ℝ) - (r i : ℝ))))
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [(hmp i).map_eq] at hm; rw [mgf]
    exact hm.symm.trans (ProbabilityTheory.mgf_sub_poissonMeasure (r i) s)
  have hZneg_mgf : ∀ i, mgf (Zneg i) μ s =
      Real.exp ((r i : ℝ) * ProbabilityTheory.bennettPhi (-s)) := fun i ↦ by
    have hm := integral_map (μ := μ) (φ := fun y : Fin n → ℕ ↦ y i)
      (f := fun k : ℕ ↦ Real.exp ((-s) * ((k : ℝ) - (r i : ℝ))))
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [(hmp i).map_eq] at hm
    rw [mgf, show (fun y : Fin n → ℕ ↦ Real.exp (s * Zneg i y)) =
        fun y ↦ Real.exp ((-s) * ((y i : ℝ) - (r i : ℝ))) from
      funext fun y ↦ by dsimp [Zneg]; ring_nf]
    exact hm.symm.trans (ProbabilityTheory.mgf_sub_poissonMeasure (r i) (-s))
  have hpos_tail := iIndepFun_max_sum_ge_le_prod_mgf hZpos_indep hZpos_meas (t := t) hs0
    hZpos_int fun i ↦ by
      rw [hZpos_mgf i, Real.one_le_exp_iff]
      exact mul_nonneg (r i).coe_nonneg (ProbabilityTheory.bennettPhi_nonneg s)
  have hneg_tail := iIndepFun_max_sum_ge_le_prod_mgf hZneg_indep (fun i ↦ (hZpos_meas i).neg)
    (t := t) hs0 hZneg_int fun i ↦ by
      rw [hZneg_mgf i, Real.one_le_exp_iff]
      exact mul_nonneg (r i).coe_nonneg (ProbabilityTheory.bennettPhi_nonneg (-s))
  have hprod_pos : Real.exp (-s * t) * ∏ i : Fin n, mgf (Zpos i) μ s =
      Real.exp (-s * t + (∑ i : Fin n, (r i : ℝ)) * ProbabilityTheory.bennettPhi s) := by
    simp_rw [hZpos_mgf, ← Real.exp_sum, ← Finset.sum_mul, ← Real.exp_add]
  have hprod_neg : Real.exp (-s * t) * ∏ i : Fin n, mgf (Zneg i) μ s ≤
      Real.exp (-s * t + (∑ i : Fin n, (r i : ℝ)) * ProbabilityTheory.bennettPhi s) := by
    simp_rw [hZneg_mgf, ← Real.exp_sum, ← Finset.sum_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_; gcongr; exact bennettPhi_neg_le_bennettPhi hs0
  rw [hprod_pos] at hpos_tail
  have hsub : {y : Fin n → ℕ | t ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
      |∑ i ∈ Finset.Iic k, ((y i : ℝ) - (r i : ℝ))|} ⊆
      {y : Fin n → ℕ | ∃ k : Fin n, t ≤ ∑ i ∈ Finset.Iic k, Zpos i y} ∪
        {y : Fin n → ℕ | ∃ k : Fin n, t ≤ ∑ i ∈ Finset.Iic k, Zneg i y} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ, true_and] at hy
    obtain ⟨k, hk⟩ := hy
    rcases le_abs.mp hk with h1 | h2
    · exact Or.inl ⟨k, h1⟩
    · exact Or.inr ⟨k, by simpa only [Zneg, Finset.sum_neg_distrib] using h2⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hpos_tail (hneg_tail.trans hprod_neg)).trans_eq (by ring)))

private lemma measurableSet_cond_max_event {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) (lam : ℝ) :
    MeasurableSet {p : ℝ × (Fin n → ℕ) | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin n ↦ |∑ i ∈ Finset.Iic k, ((p.2 i : ℝ) - p.1 * (θ i : ℝ))|} := by
  have heq : (fun p : ℝ × (Fin n → ℕ) ↦ Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin n ↦ |∑ i ∈ Finset.Iic k, ((p.2 i : ℝ) - p.1 * (θ i : ℝ))|) =
      Finset.univ.sup' Finset.univ_nonempty fun k p ↦
        |∑ i ∈ Finset.Iic k, ((p.2 i : ℝ) - p.1 * (θ i : ℝ))| := by
    ext p; simp [Finset.sup'_apply]
  refine measurableSet_le measurable_const (heq ▸ Finset.measurable_sup' _ fun k _ ↦
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_))
  exact (Measurable.of_discrete.comp ((measurable_pi_apply i).comp measurable_snd)).sub
    (measurable_fst.mul measurable_const)

/-- Exact integrated Poisson–Gamma conditional maximal bound (MGF repair): for any `0 ≤ s` with
`(∑ i, θ i) * bennettPhi s < β`, integrating the conditional Poisson Doob bound against
`Gamma(α, β)` yields a finite-sample exponential tail inequality. -/
theorem pcond_mgf_repair {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β lam s : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hs0 : 0 ≤ s)
    (hsβ : (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s < β)
    (hPG : HasPoissonGammaLaw Λ X α β θ P) :
    P.real {ω | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|} ≤
      2 * Real.exp (-s * (lam / 2)) *
        (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) ^ (-α) := by
  let S : Set (ℝ × (Fin n → ℕ)) := {p | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
    fun k : Fin n ↦ |∑ i ∈ Finset.Iic k, ((p.2 i : ℝ) - p.1 * (θ i : ℝ))|}
  have hS_meas : MeasurableSet S := measurableSet_cond_max_event θ lam
  rw [hasPoissonGammaLaw_def] at hPG
  have _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hmap : P.real {ω | (Λ ω, fun i ↦ X i ω) ∈ S} = (poissonGammaJointMeasure α β θ).real S :=
    by simpa only [Set.ofPred_mem_eq] using
      hPG.measureReal_eq (p := fun p : ℝ × (Fin n → ℕ) ↦ p ∈ S) hS_meas
  rw [show {ω | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
        |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|} =
      {ω | (Λ ω, fun i ↦ X i ω) ∈ S} from rfl, hmap,
    poissonGammaJointMeasure_def, measureReal_def, Measure.compProd_apply hS_meas]
  have hkern_meas : Measurable (fun x : ℝ ↦ poissonProdKernel θ x (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS_meas
  rw [← integral_toReal hkern_meas.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  have hint_lhs : Integrable (fun x : ℝ ↦ (poissonProdKernel θ x (Prod.mk x ⁻¹' S)).toReal)
      (gammaMeasure α β) :=
    Integrable.of_bound hkern_meas.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
  have hint_rhs : Integrable (fun x : ℝ ↦ 2 * Real.exp (-s * (lam / 2)) *
      Real.exp (((∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s) * x))
      (gammaMeasure α β) :=
    (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα hβ hsβ).const_mul _
  have hae : ∀ᵐ x ∂gammaMeasure α β,
      (poissonProdKernel θ x (Prod.mk x ⁻¹' S)).toReal ≤ 2 * Real.exp (-s * (lam / 2)) *
        Real.exp (((∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s) * x) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α β] with x hx
    rw [poissonProdKernel_apply]
    have hpre : Prod.mk x ⁻¹' S =
        {y : Fin n → ℕ | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
          |∑ i ∈ Finset.Iic k, ((y i : ℝ) - ((θ i * Real.toNNReal x : ℝ≥0) : ℝ))|} := by
      ext y; simp [S, Real.coe_toNNReal x hx.le, mul_comm x (θ _ : ℝ)]
    rw [hpre, ← measureReal_def]
    refine (poisson_sum_max_ge_le_mgf (fun i ↦ θ i * Real.toNNReal x) hs0).trans_eq ?_
    have hsum_r : ∑ i : Fin n, ((θ i * Real.toNNReal x : ℝ≥0) : ℝ) =
        x * ∑ i : Fin n, (θ i : ℝ) := by
      simp only [NNReal.coe_mul, Real.coe_toNNReal x hx.le]; rw [← Finset.sum_mul, mul_comm]
    rw [hsum_r, Real.exp_add, ← mul_assoc (2 : ℝ)]; congr 2; ring
  calc ∫ x, (poissonProdKernel θ x (Prod.mk x ⁻¹' S)).toReal ∂gammaMeasure α β
      ≤ ∫ x, 2 * Real.exp (-s * (lam / 2)) *
          Real.exp (((∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s) * x)
          ∂gammaMeasure α β := integral_mono_ae hint_lhs hint_rhs hae
    _ = 2 * Real.exp (-s * (lam / 2)) *
          mgf id (gammaMeasure α β) ((∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s) :=
        by rw [integral_const_mul, mgf]; simp
    _ = 2 * Real.exp (-s * (lam / 2)) *
          (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) ^ (-α) := by
        rw [TauCeti.Probability.mgf_id_gammaMeasure hα hβ hsβ]

/-- Conditional Bernstein truncation repair: restricting to the bounded mixing event `Λ ≤ c`
(`0 < c`) yields the valid Bernstein maximal inequality with rate
`-(lam ^ 2 / 8) / (c * ∑ i, θ i + lam / 6)`. -/
theorem pcond_truncation_repair {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β lam c : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) (hc : 0 < c)
    (hPG : HasPoissonGammaLaw Λ X α β θ P) :
    P.real {ω | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|) ∧ Λ ω ≤ c} ≤
      2 * Real.exp (-(lam ^ 2 / 8) / (c * ∑ i : Fin n, (θ i : ℝ) + lam / 6)) := by
  let S : Set (ℝ × (Fin n → ℕ)) :=
    {p | (lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
      |∑ i ∈ Finset.Iic k, ((p.2 i : ℝ) - p.1 * (θ i : ℝ))|) ∧ p.1 ≤ c}
  have hS_meas : MeasurableSet S :=
    (measurableSet_cond_max_event θ lam).inter (measurableSet_le measurable_fst measurable_const)
  rw [hasPoissonGammaLaw_def] at hPG
  have _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hmap : P.real {ω | (Λ ω, fun i ↦ X i ω) ∈ S} = (poissonGammaJointMeasure α β θ).real S :=
    by simpa only [Set.ofPred_mem_eq] using
      hPG.measureReal_eq (p := fun p : ℝ × (Fin n → ℕ) ↦ p ∈ S) hS_meas
  rw [show {ω | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦
        |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|) ∧ Λ ω ≤ c} =
      {ω | (Λ ω, fun i ↦ X i ω) ∈ S} from rfl, hmap,
    poissonGammaJointMeasure_def, measureReal_def, Measure.compProd_apply hS_meas]
  let B : ℝ := 2 * Real.exp (-(lam ^ 2 / 8) / (c * ∑ i : Fin n, (θ i : ℝ) + lam / 6))
  have hB_nn : 0 ≤ B := by positivity
  have hae : ∀ᵐ x ∂gammaMeasure α β,
      poissonProdKernel θ x (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal B := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α β] with x hx
    by_cases hxc : x ≤ c
    · have hpre : Prod.mk x ⁻¹' S =
          {y : Fin n → ℕ | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
            |∑ i ∈ Finset.Iic k, ((y i : ℝ) - ((θ i * Real.toNNReal x : ℝ≥0) : ℝ))|} := by
        ext y; simp [S, hxc, Real.coe_toNNReal x hx.le, mul_comm x (θ _ : ℝ)]
      have hprob_le : (poissonProdKernel θ x (Prod.mk x ⁻¹' S)).toReal ≤ B := by
        rw [poissonProdKernel_apply, hpre, ← measureReal_def]
        rcases hlam.eq_or_lt with rfl | hlam_pos
        · exact measureReal_le_one.trans (by simp [B])
        · let Θ : ℝ := ∑ i : Fin n, (θ i : ℝ)
          have hΘ_nn : 0 ≤ Θ := Finset.sum_nonneg fun i _ ↦ (θ i).coe_nonneg
          rcases hΘ_nn.eq_or_lt with hΘ_zero | hΘ_pos
          · refine (poisson_sum_max_ge_le_mgf (fun i ↦ θ i * Real.toNNReal x)
              (t := lam / 2) (s := 3 / 2) (by norm_num)).trans ?_
            have hsum_zero : ∑ i : Fin n, ((θ i * Real.toNNReal x : ℝ≥0) : ℝ) = 0 := by
              simp only [NNReal.coe_mul, Real.coe_toNNReal x hx.le]
              rw [← Finset.sum_mul, show ∑ i : Fin n, (θ i : ℝ) = 0 from hΘ_zero.symm, zero_mul]
            rw [hsum_zero, zero_mul, add_zero]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            rw [show ∑ i : Fin n, (θ i : ℝ) = 0 from hΘ_zero.symm, mul_zero, zero_add]
            linarith [show -(lam ^ 2 / 8) / (lam / 6) = -(3 / 2) * (lam / 2) by
              field_simp [hlam_pos.ne']; ring]
          · let v : ℝ := c * Θ; have hv_pos : 0 < v := mul_pos hc hΘ_pos
            let D : ℝ := v + lam / 6; have hD_pos : 0 < D := by positivity
            let s : ℝ := (lam / 2) / D; have hs0 : 0 ≤ s := by positivity
            have hs3 : s < 3 := by
              dsimp only [s]; rw [div_lt_iff₀ hD_pos]; dsimp only [D]; linarith
            refine (poisson_sum_max_ge_le_mgf (fun i ↦ θ i * Real.toNNReal x)
              (t := lam / 2) hs0).trans ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hsum_le : ∑ i : Fin n, ((θ i * Real.toNNReal x : ℝ≥0) : ℝ) ≤ v := by
              simp only [NNReal.coe_mul, Real.coe_toNNReal x hx.le]
              rw [← Finset.sum_mul, mul_comm _ x]; exact mul_le_mul_of_nonneg_right hxc hΘ_nn
            have hphi := bennettPhi_le_bernstein hs0 hs3
            have h1s : 1 - s / 3 = v / D := by
              dsimp only [s, D]; field_simp [hD_pos.ne']; ring
            calc -s * (lam / 2) +
                  (∑ i : Fin n, ((θ i * Real.toNNReal x : ℝ≥0) : ℝ)) *
                    ProbabilityTheory.bennettPhi s
                ≤ -s * (lam / 2) + v * (s ^ 2 / (2 * (1 - s / 3))) := by
                  gcongr; exact ProbabilityTheory.bennettPhi_nonneg s
              _ = -(lam ^ 2 / 8) / D := by
                  rw [h1s]; dsimp only [s]; field_simp [hv_pos.ne', hD_pos.ne']; ring
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB_nn).mpr hprob_le
    · rw [show Prod.mk x ⁻¹' S = ∅ by ext y; simp [S, hxc], measure_empty]; exact zero_le
  exact ENNReal.toReal_le_of_le_ofReal hB_nn ((lintegral_mono_ae hae).trans_eq
    (by simp only [lintegral_const, measure_univ, mul_one]; rfl))

end Papers.arxiv_2602_18184
