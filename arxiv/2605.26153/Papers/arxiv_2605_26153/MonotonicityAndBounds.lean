module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_26153.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Monotonicity, Boundary Asymptotics, and Convergence Criteria for `q ≥ 2`

Formalization of Lemmas 2.3, 2.4, 2.6, Remark 2.5, Theorems 3.9–3.10, Lemma 6.3, and Theorem 6.4 of
Laoharenoo–Sujsuntinukul (`arXiv:2605.26153v2`).

## Formalization notes

- In Lemma 2.4 (`lem.dec`), `0 ≤ α ≤ 1` includes `α = 1`, where `f_{p, q}[1, 1](x) = 0` for
  `p ≥ 1` (`cosDiffIntegrand_alpha_one_eq_zero`). Strict positivity and strict antitonicity hold
  for `0 ≤ α < 1`, while nonnegativity and weak antitonicity hold on `0 ≤ α ≤ 1`.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Papers.arxiv_2605_26153

/-! ### Elementary trigonometric monotonicity and Lemma 2.3 (`basiclem`) -/

private lemma hasDerivAt_sin_sub_mul_cos (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u)
      (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t :=
    (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
  convert hd using 1; ring

/-- The function `t ↦ sin t - t cos t` is strictly increasing on `[-π / 2, π / 2]`. -/
theorem sin_sub_mul_cos_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ Real.sin t - t * Real.cos t)
      (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.sin t - t * Real.cos t) := by fun_prop
  have hpos : StrictMonoOn (fun t : ℝ ↦ Real.sin t - t * Real.cos t)
      (Icc (0 : ℝ) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      hcont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hasDerivAt_sin_sub_mul_cos t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have hneg : StrictMonoOn (fun t : ℝ ↦ Real.sin t - t * Real.cos t)
      (Icc (-(Real.pi / 2)) (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-(Real.pi / 2)) 0)
      hcont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hasDerivAt_sin_sub_mul_cos t).deriv]
    have hsp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 ht.2) (by linarith [ht.1, Real.pi_pos])
    rw [Real.sin_neg] at hsp; exact mul_pos_of_neg_of_neg ht.2 (by linarith)
  intro a ha b hb hab
  rcases le_total a 0 with ha0 | ha0
  · rcases le_total b 0 with hb0 | hb0
    · exact hneg ⟨ha.1, ha0⟩ ⟨hb.1, hb0⟩ hab
    · rcases eq_or_lt_of_le ha0 with rfl | ha_lt
      · exact hpos ⟨le_rfl, ha.2⟩ ⟨hb0, hb.2⟩ hab
      · exact (hneg ⟨ha.1, ha0⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ha_lt).trans_le
          (hpos.monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hb0, hb.2⟩ hb0)
  · exact hpos ⟨ha0, ha.2⟩ ⟨ha0.trans hab.le, hb.2⟩ hab

/-- For `t ∈ [0, π / 2]`, `t cos t ≤ sin t`. -/
theorem mul_cos_le_sin {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    t * Real.cos t ≤ Real.sin t := by
  have hle := sin_sub_mul_cos_strictMonoOn.monotoneOn (a := 0) (b := t)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], ht1⟩ ht0
  simp only [Real.sin_zero, zero_mul, sub_self, sub_nonneg] at hle; exact hle

/-- **Lemma 2.3 (`basiclem`)**: For `α ∈ [0, 1]` and `x ∈ [0, π / 2]`,
`x sin x + 2 cos x ≤ α x sin (α x) + 2 cos (α x)`. -/
theorem mul_sin_add_two_cos_le {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.sin x + 2 * Real.cos x ≤ α * x * Real.sin (α * x) + 2 * Real.cos (α * x) := by
  let g : ℝ → ℝ := fun u ↦ u * x * Real.sin (u * x) + 2 * Real.cos (u * x)
  have hd : ∀ u : ℝ, HasDerivAt g (x * (u * x * Real.cos (u * x) - Real.sin (u * x))) u := by
    intro u
    have hux : HasDerivAt (fun t : ℝ ↦ t * x) x u := by simpa using (hasDerivAt_id u).mul_const x
    have htot := (hux.mul (HasDerivAt.comp u (Real.hasDerivAt_sin (u * x)) hux)).add
      ((HasDerivAt.comp u (Real.hasDerivAt_cos (u * x)) hux).const_mul 2)
    change HasDerivAt g _ u at htot
    convert htot using 1; dsimp only [Function.comp_apply]; ring
  have hanti : AntitoneOn g (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu; rw [(hd u).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hx0 (sub_nonpos.2 (mul_cos_le_sin
      (mul_nonneg hu.1.le hx0) ((mul_le_of_le_one_left hx0 hu.2.le).trans hx1)))
  simpa [g] using hanti ⟨hα0, hα1⟩ ⟨zero_le_one, le_rfl⟩ hα1

/-! ### Monotonicity of `f_{p, q}[α, 1]` on `(0, π / 2]` — Lemma 2.4 (`lem.dec`) & Remark 2.5 -/

private noncomputable def cosDiffRatio (α x : ℝ) : ℝ :=
  (Real.cos (α * x) - Real.cos x) / x ^ 2

private lemma cosDiffRatio_pos_on {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < cosDiffRatio α x := by
  intro x hx
  have hlt : α * x < x := mul_lt_of_lt_one_left hx.1 hα1
  have hcos : Real.cos x < Real.cos (α * x) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hα0 hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
      ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩ hlt
  exact div_pos (sub_pos.2 hcos) (sq_pos_of_pos hx.1)

private lemma cosDiffRatio_num_pos {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : x ∈ Ioc (0 : ℝ) (Real.pi / 2)) : 0 < Real.cos (α * x) - Real.cos x := by
  simpa [cosDiffRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hx.1.ne')] using
    mul_pos (cosDiffRatio_pos_on hα0 hα1 x hx) (sq_pos_of_pos hx.1)

private lemma cosDiffRatio_antitoneOn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    AntitoneOn (cosDiffRatio α) (Ioc (0 : ℝ) (Real.pi / 2)) := by
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt (cosDiffRatio α)
      ((x * Real.sin x + 2 * Real.cos x -
        (α * x * Real.sin (α * x) + 2 * Real.cos (α * x))) / x ^ 3) x := by
    intro x hx
    have ha : HasDerivAt (fun t : ℝ ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
    have h1 := (HasDerivAt.comp x (Real.hasDerivAt_cos (α * x)) ha).sub (Real.hasDerivAt_cos x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hq : HasDerivAt (cosDiffRatio α)
        (((-Real.sin (α * x) * α - -Real.sin x) * x ^ 2 -
          (Real.cos (α * x) - Real.cos x) * (2 * x)) / (x ^ 2) ^ 2) x :=
      h1.div h2 (pow_ne_zero 2 hx)
    convert hq using 1; field_simp; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2))
    (by unfold cosDiffRatio; fun_prop (disch := intro x hx; exact pow_ne_zero 2 hx.1.ne'))
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; exact (hd x hx.1.ne').differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [(hd x hx.1.ne').deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (mul_sin_add_two_cos_le hα0 hα1 hx.1.le hx.2.le)) (pow_nonneg hx.1.le 3)

/-- At `α = 1`, `f_{p, q}[1, 1](x) = 0` for all `p ≥ 1` and `x ∈ ℝ`. -/
theorem cosDiffIntegrand_alpha_one_eq_zero {p q : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    cosDiffIntegrand p q 1 1 x = 0 := by
  rw [cosDiffIntegrand_def]; simp [zero_pow (Nat.one_le_iff_ne_zero.1 hp)]

/-- **Lemma 2.4 (`lem.dec`), Positivity**: For `0 ≤ α < 1`, `f_{p, q}[α, 1]` is strictly positive
on `(0, π / 2]`. -/
theorem cosDiffIntegrand_pos_on {p q : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < cosDiffIntegrand p q α 1 x := fun _ hx ↦ by
  rw [cosDiffIntegrand_def, one_mul]
  exact div_pos (pow_pos (cosDiffRatio_num_pos hα0 hα1 hx) p) (pow_pos hx.1 q)

/-- **Lemma 2.4 (`lem.dec`), Strict monotonicity**: For `0 ≤ α < 1` and `2 * p < q`,
`f_{p, q}[α, 1]` is strictly decreasing on `(0, π / 2]`. -/
theorem cosDiffIntegrand_strictAntiOn {p q : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hq : 2 * p < q) :
    StrictAntiOn (cosDiffIntegrand p q α 1) (Ioc (0 : ℝ) (Real.pi / 2)) := by
  have hfactor : ∀ x : ℝ,
      cosDiffIntegrand p q α 1 x = (cosDiffRatio α x) ^ p * (x ^ (q - 2 * p))⁻¹ := fun x ↦ by
    rw [cosDiffIntegrand_def, cosDiffRatio, one_mul, div_pow, ← pow_mul, div_eq_mul_inv,
      div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add, Nat.add_sub_of_le hq.le]
  intro x hx y hy hxy; rw [hfactor x, hfactor y]
  exact mul_lt_mul'
    (pow_le_pow_left₀ (cosDiffRatio_pos_on hα0 hα1 y hy).le
      (cosDiffRatio_antitoneOn hα0 hα1.le hx hy hxy.le) p)
    (inv_strictAnti₀ (pow_pos hx.1 _) (pow_lt_pow_left₀ hxy hx.1.le (by omega)))
    (inv_nonneg.2 (pow_nonneg hy.1.le _)) (pow_pos (cosDiffRatio_pos_on hα0 hα1 x hx) p)

/-- Weak nonnegativity of `f_{p, q}[α, 1]` on `(0, π / 2]` for `0 ≤ α ≤ 1` and `1 ≤ p`. -/
theorem cosDiffIntegrand_nonneg_on {p q : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : 1 ≤ p) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 ≤ cosDiffIntegrand p q α 1 x := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · intro x _; rw [cosDiffIntegrand_alpha_one_eq_zero hp]
  · exact fun x hx ↦ (cosDiffIntegrand_pos_on hα0 hlt x hx).le

/-- Weak antitonicity of `f_{p, q}[α, 1]` on `(0, π / 2]` for `0 ≤ α ≤ 1`, `1 ≤ p`, and
`2 * p < q`. -/
theorem cosDiffIntegrand_antitoneOn {p q : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : 1 ≤ p) (hq : 2 * p < q) :
    AntitoneOn (cosDiffIntegrand p q α 1) (Ioc (0 : ℝ) (Real.pi / 2)) := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · intro x _ y _ _; simp [cosDiffIntegrand_alpha_one_eq_zero hp]
  · exact (cosDiffIntegrand_strictAntiOn hα0 hlt hq).antitoneOn

/-- **Remark 2.5 (`rpow` positivity)**: For real exponents `p, q` and `0 ≤ α < 1`,
`(cos (α x) - cos x) ^ p / x ^ q` is strictly positive on `(0, π / 2]`. -/
theorem cosDiffIntegrand_rpow_pos_on (p q : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < (Real.cos (α * x) - Real.cos x) ^ p / x ^ q :=
  fun _ hx ↦ div_pos (Real.rpow_pos_of_pos (cosDiffRatio_num_pos hα0 hα1 hx) p)
    (Real.rpow_pos_of_pos hx.1 q)

/-- **Remark 2.5 (`rpow` strict monotonicity)**: For real exponents `0 < p`, `2 * p < q`, and
`0 ≤ α < 1`, `(cos (α x) - cos x) ^ p / x ^ q` is strictly decreasing on `(0, π / 2]`. -/
theorem cosDiffIntegrand_rpow_strictAntiOn (p q : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hp : 0 < p) (hq : 2 * p < q) :
    StrictAntiOn (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos x) ^ p / x ^ q)
      (Ioc (0 : ℝ) (Real.pi / 2)) := by
  have hfactor : ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2),
      (Real.cos (α * x) - Real.cos x) ^ p / x ^ q =
        (cosDiffRatio α x) ^ p * (x ^ (q - 2 * p))⁻¹ := fun x hx ↦ by
    simp only [cosDiffRatio, div_eq_mul_inv]
    rw [Real.mul_rpow (cosDiffRatio_num_pos hα0 hα1 hx).le (inv_nonneg.2 (sq_nonneg x)),
      Real.inv_rpow (sq_nonneg x),
      show (x ^ 2) ^ p = x ^ ((2 : ℝ) * p) by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.1.le]; norm_num,
      mul_assoc, ← mul_inv, ← Real.rpow_add hx.1, add_sub_cancel]
  intro x hx y hy hxy; dsimp only; rw [hfactor x hx, hfactor y hy]
  exact mul_lt_mul'
    (Real.rpow_le_rpow (cosDiffRatio_pos_on hα0 hα1 y hy).le
      (cosDiffRatio_antitoneOn hα0 hα1.le hx hy hxy.le) hp.le)
    (inv_strictAnti₀ (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_lt_rpow hx.1.le hxy (sub_pos.2 hq)))
    (inv_nonneg.2 (Real.rpow_nonneg hy.1.le _))
    (Real.rpow_pos_of_pos (cosDiffRatio_pos_on hα0 hα1 x hx) p)

/-- **Remark 2.5 (`rpow` weak nonnegativity)**: For `0 ≤ α ≤ 1` and `0 < p`,
`(cos (α x) - cos x) ^ p / x ^ q` is nonnegative on `(0, π / 2]`. -/
theorem cosDiffIntegrand_rpow_nonneg_on (p q : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : 0 < p) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 ≤ (Real.cos (α * x) - Real.cos x) ^ p / x ^ q := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · intro x _; simp [Real.zero_rpow hp.ne']
  · exact fun x hx ↦ (cosDiffIntegrand_rpow_pos_on p q hα0 hlt x hx).le

/-- **Remark 2.5 (`rpow` weak antitonicity)**: For `0 ≤ α ≤ 1`, `0 < p`, and `2 * p < q`,
`(cos (α x) - cos x) ^ p / x ^ q` is antitone on `(0, π / 2]`. -/
theorem cosDiffIntegrand_rpow_antitoneOn (p q : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : 0 < p) (hq : 2 * p < q) :
    AntitoneOn (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos x) ^ p / x ^ q)
      (Ioc (0 : ℝ) (Real.pi / 2)) := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · intro x _ y _ _; simp [Real.zero_rpow hp.ne']
  · exact (cosDiffIntegrand_rpow_strictAntiOn p q hα0 hlt hp hq).antitoneOn

/-! ### Boundary behavior at `0` and local integrability — Lemma 2.6 (`boundary0`) -/

private lemma cos_sub_cos_div_sq_eq (α β x : ℝ) (hx : x ≠ 0) :
    (Real.cos (α * x) - Real.cos (β * x)) / x ^ 2 =
      (β ^ 2 / 2) * Real.sinc (β * x / 2) ^ 2 - (α ^ 2 / 2) * Real.sinc (α * x / 2) ^ 2 := by
  have hcos_id : ∀ γ : ℝ, 1 - Real.cos (γ * x) =
      (γ ^ 2 / 2) * x ^ 2 * Real.sinc (γ * x / 2) ^ 2 := fun γ ↦ by
    have h2 : Real.cos (γ * x) = 1 - 2 * Real.sin (γ * x / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        Real.cos_two_mul_eq_one_sub (γ * x / 2)
    have hs : Real.sin (γ * x / 2) = (γ * x / 2) * Real.sinc (γ * x / 2) := by
      rcases eq_or_ne γ 0 with rfl | hγ
      · simp
      · rw [Real.sinc_of_ne_zero (by positivity [hγ, hx] : γ * x / 2 ≠ 0)]; field_simp
    rw [h2, hs]; ring
  rw [show Real.cos (α * x) - Real.cos (β * x) =
      (1 - Real.cos (β * x)) - (1 - Real.cos (α * x)) by ring, hcos_id β, hcos_id α]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp

/-- **Lemma 2.6 (`boundary0`), Landau `O(1)` bound**: For `q ≤ 2p`,
`f_{p, q}[α, β](x) = O(1)` as `x → 0`. -/
theorem cosDiffIntegrand_isBigO_zero {p q : ℕ} (α β : ℝ) (hq : q ≤ 2 * p) :
    cosDiffIntegrand p q α β =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦
    ((β ^ 2 / 2) * Real.sinc (β * x / 2) ^ 2 -
      (α ^ 2 / 2) * Real.sinc (α * x / 2) ^ 2) ^ p * x ^ (2 * p - q)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 ((hg_cont.tendsto 0).isBigO_one ℝ)
  refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  have hle : ‖cosDiffIntegrand p q α β x‖ ≤ ‖g x‖ := by
    by_cases hx0 : x = 0
    · subst hx0
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have hq0 : q = 0 := by omega
        subst hq0; simp [cosDiffIntegrand_def, g]
      · simp [cosDiffIntegrand_def, zero_pow hp.ne']
    · have heq : cosDiffIntegrand p q α β x = g x := by
        dsimp only [g]
        rw [cosDiffIntegrand_def, ← cos_sub_cos_div_sq_eq α β x hx0, div_pow, ← pow_mul]
        have hpow : x ^ (2 * p) = x ^ (2 * p - q) * x ^ q := by
          rw [← pow_add, Nat.sub_add_cancel hq]
        have hxq : x ^ q ≠ 0 := pow_ne_zero q hx0
        have hx2pq : x ^ (2 * p - q) ≠ 0 := pow_ne_zero _ hx0
        rw [hpow]; field_simp
      rw [heq]
  exact hle.trans hx

/-- As `x → 0⁺`, `(cos (α x) - cos (β x)) / x ^ 2 → (β ^ 2 - α ^ 2) / 2`. -/
theorem tendsto_cos_sub_cos_div_sq (α β : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.cos (α * x) - Real.cos (β * x)) / x ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((β ^ 2 - α ^ 2) / 2)) := by
  have hs_lim : ∀ γ : ℝ, Tendsto (fun x : ℝ ↦ Real.sinc (γ * x / 2) ^ 2) (𝓝 (0 : ℝ)) (𝓝 1) := by
    intro γ
    have h1 : Tendsto (fun x : ℝ ↦ γ * x / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := γ)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))).div_const 2
    simpa using ((Real.continuous_sinc.tendsto 0).comp h1).pow 2
  have hlim : Tendsto (fun x : ℝ ↦
      (β ^ 2 / 2) * Real.sinc (β * x / 2) ^ 2 - (α ^ 2 / 2) * Real.sinc (α * x / 2) ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 ((β ^ 2 - α ^ 2) / 2)) := by
    convert ((tendsto_const_nhds (x := β ^ 2 / 2)).mul (hs_lim β)).sub
      ((tendsto_const_nhds (x := α ^ 2 / 2)).mul (hs_lim α)) using 2; ring
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx; exact (cos_sub_cos_div_sq_eq α β x hx.ne').symm

/-- **Lemma 2.6 (`boundary0`), Critical exponent `q = 2p`**:
`f_{p, 2p}[α, β](x) → ((β ^ 2 - α ^ 2) / 2) ^ p` as `x → 0⁺`. -/
theorem tendsto_cosDiffIntegrand_zero_of_eq {p : ℕ} (α β : ℝ) :
    Tendsto (cosDiffIntegrand p (2 * p) α β) (𝓝[>] (0 : ℝ)) (𝓝 (((β ^ 2 - α ^ 2) / 2) ^ p)) := by
  refine ((tendsto_cos_sub_cos_div_sq α β).pow p).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _; simp [cosDiffIntegrand_def, div_pow, ← pow_mul]

private lemma tendsto_div_pow_zero_of_lt {num : ℝ → ℝ} {m q : ℕ} {L : ℝ}
    (hlim : Tendsto (fun x : ℝ ↦ num x / x ^ m) (𝓝[>] (0 : ℝ)) (𝓝 L)) (hq : q < m) :
    Tendsto (fun x : ℝ ↦ num x / x ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (m - q)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : m - q ≠ 0)] using (continuous_pow (m - q)).tendsto (0 : ℝ)
  simpa only [mul_zero] using (hlim.mul (h1.mono_left nhdsWithin_le_nhds)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [div_eq_mul_inv, mul_assoc]; congr 1
    rw [show x ^ m = x ^ (m - q) * x ^ q by rw [← pow_add, Nat.sub_add_cancel hq.le],
      mul_inv, mul_comm ((x ^ (m - q))⁻¹), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx.ne'), mul_one])

/-- **Lemma 2.6 (`boundary0`), Subcritical exponent `q < 2p`**:
`f_{p, q}[α, β](x) → 0` as `x → 0⁺`. -/
theorem tendsto_cosDiffIntegrand_zero_of_lt {p q : ℕ} (α β : ℝ) (hq : q < 2 * p) :
    Tendsto (cosDiffIntegrand p q α β) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_div_pow_zero_of_lt (tendsto_cosDiffIntegrand_zero_of_eq α β) hq

private lemma integrableOn_of_continuousOn_Ioi_tendsto_zero {g : ℝ → ℝ} {L : ℝ}
    (hcont : ContinuousOn g (Ioi (0 : ℝ))) (hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    IntegrableOn g (Ioc (0 : ℝ) 1) := by
  let g₀ : ℝ → ℝ := Function.update g 0 L
  have hg₀_cont : ContinuousOn g₀ (Icc (0 : ℝ) 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [ContinuousWithinAt]; dsimp only [g₀]; rw [Function.update_self]
      have h0 : Tendsto g₀ (𝓝[{0}] (0 : ℝ)) (𝓝 L) := by
        rw [nhdsWithin_singleton]; simpa [g₀] using tendsto_pure_nhds g₀ 0
      have hpos : Tendsto g₀ (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)) (𝓝 L) :=
        (hlim.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy; simp [g₀, hy.ne'])).mono_left
          (nhdsWithin_mono 0 Ioc_subset_Ioi_self)
      have hsup := h0.sup hpos; rw [← nhdsWithin_union] at hsup
      convert hsup using 2; ext y; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp Eq.symm fun hlt ↦ ⟨hlt, h2⟩,
        fun h ↦ h.elim (fun h0 ↦ h0.symm ▸ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1))
          fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
    · have heq : g₀ =ᶠ[𝓝 x] g := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy; simp [g₀, hy.ne']
      exact (((hcont x hx_pos).continuousAt (Ioi_mem_nhds hx_pos)).congr_of_eventuallyEq
        heq).continuousWithinAt
  exact (hg₀_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun x hx ↦ Function.update_of_ne hx.1.ne' L g) measurableSet_Ioc

/-- **Lemma 2.6 (`boundary0`), Local integrability**: For `q ≤ 2p`, `f_{p, q}[α, β]` is
integrable on `(0, 1]`. -/
theorem integrableOn_cosDiffIntegrand_Ioc {p q : ℕ} (α β : ℝ) (hq : q ≤ 2 * p) :
    IntegrableOn (cosDiffIntegrand p q α β) (Ioc (0 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hq0 : q = 0 := by omega
    subst hq0
    exact (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).congr_fun
      (fun _ _ ↦ by simp only [cosDiffIntegrand_def, pow_zero, div_one]) measurableSet_Ioc
  · rcases eq_or_lt_of_le hq with rfl | hlt
    · exact integrableOn_of_continuousOn_Ioi_tendsto_zero
        (continuousOn_cosDiffIntegrand p (2 * p) α β) (tendsto_cosDiffIntegrand_zero_of_eq α β)
    · exact integrableOn_of_continuousOn_Ioi_tendsto_zero
        (continuousOn_cosDiffIntegrand p q α β) (tendsto_cosDiffIntegrand_zero_of_lt α β hlt)

/-! ### Convergence and divergence for `q ≥ 2` — Theorems 3.9 (`divq>=2`) & 3.10 (`compar`) -/

private lemma integrableOn_Ioi_one_of_norm_le_two_pow {g : ℝ → ℝ} (p : ℕ) {q : ℕ}
    (hq : 2 ≤ q) (hcont : ContinuousOn g (Ioi (0 : ℝ)))
    (hbd : ∀ x : ℝ, 1 < x → |g x| ≤ (2 : ℝ) ^ p / x ^ q) :
    IntegrableOn g (Ioi (1 : ℝ)) := by
  have h1q : (1 : ℝ) < q := Nat.one_lt_cast.2 (by omega)
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) ^ p * x ^ (-(q : ℝ))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul ((2 : ℝ) ^ p)
  refine hdom.mono'
    ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_eq_abs, Real.rpow_neg hxpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact hbd x hx

/-- Tail integrability on `(1, ∞)` for `q ≥ 2`. -/
theorem integrableOn_cosDiffIntegrand_Ioi_one {p q : ℕ} (α β : ℝ) (hq : 2 ≤ q) :
    IntegrableOn (cosDiffIntegrand p q α β) (Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_one_of_norm_le_two_pow p hq (continuousOn_cosDiffIntegrand p q α β) ?_
  intro x hx; have hxpos : 0 < x := zero_lt_one.trans hx
  rw [cosDiffIntegrand_def, abs_div, abs_pow, abs_of_pos (pow_pos hxpos q)]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ p) (pow_nonneg hxpos.le q)
  exact (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (α * x), Real.abs_cos_le_one (β * x)])

/-- **Theorem 3.10 (`compar`), `L¹(0, ∞)` integrability**: For `2 ≤ q ≤ 2p`,
`f_{p, q}[α, β]` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_cosDiffIntegrand_Ioi_of_two_le {p q : ℕ} (α β : ℝ)
    (hq2 : 2 ≤ q) (hq2p : q ≤ 2 * p) :
    IntegrableOn (cosDiffIntegrand p q α β) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (integrableOn_cosDiffIntegrand_Ioc α β hq2p).union
    (integrableOn_cosDiffIntegrand_Ioi_one α β hq2)

/-- **Theorem 3.10 (`compar`)**: For `2 ≤ q ≤ 2p`, `𝓘_{p, q}(α, β)` converges. -/
theorem cosDiffConverges_of_two_le {p q : ℕ} (α β : ℝ) (hq2 : 2 ≤ q) (hq2p : q ≤ 2 * p) :
    CosDiffConverges p q α β :=
  (Papers.arxiv_2605_26153.IntegrableOn.hasImproperIntegralIoi
    (integrableOn_cosDiffIntegrand_Ioi_of_two_le α β hq2 hq2p)).improperIntegrableIoi

private lemma tendsto_inv_nat_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun n : ℕ ↦ (n : ℝ)⁻¹) (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (eventually_atTop.2 ⟨1, fun _ hn ↦ inv_pos.2 (Nat.cast_pos.2 hn)⟩)

private lemma antitoneOn_one_div_pow (q : ℕ) :
    AntitoneOn (fun x : ℝ ↦ (1 : ℝ) / x ^ q) (Ioc (0 : ℝ) 1) := by
  intro x hx _ _ hxy; simp only [one_div]
  exact inv_anti₀ (pow_pos hx.1 q) (pow_le_pow_left₀ hx.1.le hxy q)

private lemma integral_inv_step_le_of_antitoneOn {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ioi (0 : ℝ))) (hanti : AntitoneOn g (Ioc (0 : ℝ) 1))
    {n : ℕ} (hn : 1 ≤ n) :
    g (1 / (n : ℝ)) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) ≤
      ∫ x in (1 / (n + 1 : ℝ))..(1 / (n : ℝ)), g x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hb : 1 / (n + 1 : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
  have hb1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le
  have hint_g : IntervalIntegrable g volume (1 / (n + 1 : ℝ)) (1 / (n : ℝ)) :=
    ContinuousOn.intervalIntegrable (hcont.mono fun x hx ↦ by
      rw [uIcc_of_le hb] at hx; exact lt_of_lt_of_le ha hx.1)
  rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hb intervalIntegrable_const hint_g fun x hx ↦ ?_
  by_cases hxeq : x = 1 / (n : ℝ)
  · subst hxeq; exact le_rfl
  · have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    exact hanti ⟨hx_pos, hx.2.trans hb1⟩ ⟨hx_pos.trans (lt_of_le_of_ne hx.2 hxeq), hb1⟩ hx.2

private lemma sum_integral_inv_steps {g : ℝ → ℝ} (hcont : ContinuousOn g (Ioi (0 : ℝ))) :
    ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 k, ∫ x in (1 / (n + 1 : ℝ))..(1 / (n : ℝ)), g x) =
      ∫ x in (1 / (k + 1 : ℝ))..1, g x
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), sum_integral_inv_steps hcont k]
      have hint : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab ↦
        ContinuousOn.intervalIntegrable (hcont.mono fun x hx ↦ by
          rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1)
      have hk_pos : (0 : ℝ) < k + 1 := by positivity
      have hint1 := hint (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ)) (by positivity)
        (one_div_le_one_div_of_le hk_pos (by linarith))
      have hint2 := hint (1 / (k + 1 : ℝ)) 1 (by positivity)
        (div_le_one_of_le₀ (by linarith) hk_pos.le)
      push_cast at hint1 ⊢
      rw [add_comm (∫ x in (1 / (k + 1 : ℝ))..1, g x),
        show (1 / ((k : ℝ) + 1 + 1)) = 1 / ((k : ℝ) + 2) by ring,
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2]

private lemma not_tendsto_integral_inv_of_asymp_pow {g : ℝ → ℝ} (u : ℕ → ℝ) (p q r : ℕ)
    {L I : ℝ} (hL : 0 < L) (hr : r * p + 1 ≤ q)
    (hcont : ContinuousOn g (Ioi (0 : ℝ))) (hanti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hu_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ u n)
    (hstep : ∀ n : ℕ, 1 ≤ n →
      g (1 / (n : ℝ)) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) =
        (u n) ^ p * (n : ℝ) ^ (q - 1) / (n + 1 : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * u n) atTop (𝓝 L)) :
    ¬ Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, g x) (𝓝[>] (0 : ℝ)) (𝓝 I) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 (L / 2) (by linarith))
  let N := max N₀ 1
  have hc : 0 < (1 / 2 : ℝ) * (L / 2) ^ p := by positivity
  intro hlim_int
  obtain ⟨M, hM⟩ := (hlim_int.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun k : ℕ ↦ mem_Ioi.2 (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))))
    ).isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hM; obtain ⟨K₀, hK₀⟩ := hM
  have hnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ g (1 / (n : ℝ)) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) :=
    fun n hn ↦ by rw [hstep n hn]; have := hu_nonneg n hn; positivity
  have hlb : ∀ n : ℕ, N ≤ n →
      ((1 / 2 : ℝ) * (L / 2) ^ p) * (n : ℝ)⁻¹ ≤
        g (1 / (n : ℝ)) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    rw [hstep n hn1]
    have hup : 0 ≤ (u n) ^ p := pow_nonneg (hu_nonneg n hn1) p
    have hs1 : (L / 2) ^ p ≤ (u n) ^ p * (n : ℝ) ^ (r * p) := by
      have := pow_le_pow_left₀ (by positivity) (hN₀ n (le_trans (le_max_left N₀ 1) hn)).le p
      rwa [mul_pow, ← pow_mul, mul_comm] at this
    have hs2 : (n : ℝ) ^ (r * p) ≤ (n : ℝ) ^ (q - 1) :=
      pow_le_pow_right₀ ((Nat.one_le_cast (α := ℝ)).2 hn1) (by omega)
    have hs3 : (1 / 2 : ℝ) * (n : ℝ)⁻¹ ≤ 1 / (n + 1 : ℝ) := by
      have hn_pos : (0 : ℝ) < n := (Nat.cast_pos (α := ℝ)).2 hn1
      rw [← one_div, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(Nat.one_le_cast (α := ℝ)).2 hn1]
    calc ((1 / 2 : ℝ) * (L / 2) ^ p) * (n : ℝ)⁻¹
      _ = (L / 2) ^ p * ((1 / 2 : ℝ) * (n : ℝ)⁻¹) := by ring
      _ ≤ ((u n) ^ p * (n : ℝ) ^ (q - 1)) * (1 / (n + 1 : ℝ)) :=
          mul_le_mul (hs1.trans (mul_le_mul_of_nonneg_left hs2 hup)) hs3
            (mul_nonneg (by norm_num) (inv_nonneg.2 (Nat.cast_nonneg n)))
            (mul_nonneg hup (pow_nonneg (Nat.cast_nonneg n) _))
      _ = (u n) ^ p * (n : ℝ) ^ (q - 1) / (n + 1 : ℝ) := by ring
  have hsum_bd : ∀ m : ℕ, ∑ n ∈ Finset.range m, (n : ℝ)⁻¹ ≤
      (∑ n ∈ Finset.range N, (n : ℝ)⁻¹) + max M 0 / ((1 / 2 : ℝ) * (L / 2) ^ p) := fun m ↦ by
    let k := max (m + N) (max K₀ N)
    have hle_int : (∑ n ∈ Finset.Icc N k, ((1 / 2 : ℝ) * (L / 2) ^ p) * (n : ℝ)⁻¹) ≤
        ∫ x in (1 / (k + 1 : ℝ))..1, g x := by
      calc ∑ n ∈ Finset.Icc N k, ((1 / 2 : ℝ) * (L / 2) ^ p) * (n : ℝ)⁻¹
        _ ≤ ∑ n ∈ Finset.Icc N k, g (1 / (n : ℝ)) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) :=
            Finset.sum_le_sum fun n hn ↦ hlb n (Finset.mem_Icc.1 hn).1
        _ ≤ ∑ n ∈ Finset.Icc 1 k, g (1 / (n : ℝ)) * (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (le_max_right N₀ 1))
              fun n hn _ ↦ hnonneg n (Finset.mem_Icc.1 hn).1
        _ ≤ ∑ n ∈ Finset.Icc 1 k, ∫ x in (1 / (n + 1 : ℝ))..(1 / (n : ℝ)), g x :=
            Finset.sum_le_sum fun n hn ↦
              integral_inv_step_le_of_antitoneOn hcont hanti (Finset.mem_Icc.1 hn).1
        _ = ∫ x in (1 / (k + 1 : ℝ))..1, g x := sum_integral_inv_steps hcont k
    have htail : ∑ n ∈ Finset.Icc N k, (n : ℝ)⁻¹ ≤ max M 0 / ((1 / 2 : ℝ) * (L / 2) ^ p) := by
      rw [le_div_iff₀ hc, mul_comm, Finset.mul_sum]
      exact hle_int.trans
        ((hK₀ k (le_trans (le_max_left K₀ N) (le_max_right _ _))).trans (le_max_left M 0))
    have hsplit : Finset.range m ⊆ Finset.range N ∪ Finset.Icc N k := fun n hn ↦ by
      rw [Finset.mem_range] at hn; rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      exact if hltN : n < N then Or.inl hltN else Or.inr ⟨not_lt.1 hltN, by omega⟩
    calc ∑ n ∈ Finset.range m, (n : ℝ)⁻¹
      _ ≤ ∑ n ∈ Finset.range N ∪ Finset.Icc N k, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ by positivity
      _ = (∑ n ∈ Finset.range N, (n : ℝ)⁻¹) + ∑ n ∈ Finset.Icc N k, (n : ℝ)⁻¹ :=
          Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 ↦
            not_lt.2 (Finset.mem_Icc.1 h2).1 (Finset.mem_range.1 h1))
      _ ≤ (∑ n ∈ Finset.range N, (n : ℝ)⁻¹) + max M 0 / ((1 / 2 : ℝ) * (L / 2) ^ p) := by linarith
  exact Real.not_summable_natCast_inv (summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bd)

private lemma cosDiffConverges_reduce_unit {p q : ℕ} {α β : ℝ}
    (hne : |α| ≠ |β|) (hconv : CosDiffConverges p q α β) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ CosDiffConverges p q γ 1 := by
  have hswap : ∀ a b : ℝ, CosDiffConverges p q a b → CosDiffConverges p q b a :=
    fun a b ⟨I, hI⟩ ↦ ⟨(-1 : ℝ) ^ p * I,
      (hI.const_mul ((-1 : ℝ) ^ p)).congr fun x _ ↦ (cosDiffIntegrand_swap p q a b x).symm⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · have hα : α ≠ 0 := by intro h0; subst h0; exact hne rfl
    have h1 := (cosDiffConverges_iff_div_abs hα).1 (hswap α 0 hconv)
    rw [zero_div, abs_zero] at h1; exact ⟨0, le_rfl, zero_lt_one, h1⟩
  · have h1 := (cosDiffConverges_iff_div_abs hβ).1 hconv
    set γ := |α / β|
    have hγ_ne1 : γ ≠ 1 := fun h1_eq ↦ hne (by
      dsimp [γ] at h1_eq; rwa [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 hβ)] at h1_eq)
    rcases lt_or_gt_of_ne hγ_ne1 with hlt | hgt
    · exact ⟨γ, abs_nonneg _, hlt, h1⟩
    · have hγpos : 0 < γ := zero_lt_one.trans hgt
      have h2 := (cosDiffConverges_iff_div_abs hγpos.ne').1 (hswap γ 1 h1)
      rw [one_div, abs_inv, abs_of_pos hγpos] at h2
      exact ⟨γ⁻¹, inv_nonneg.2 hγpos.le, inv_lt_one_of_one_lt₀ hgt, h2⟩

private lemma not_cosDiffConverges_zero_one : ¬ CosDiffConverges 0 1 0 1 := by
  rintro ⟨I, hI⟩
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero : Tendsto Inv.inv (𝓝[>] (0 : ℝ)) atTop)
  have hcomp : Tendsto (fun ε : ℝ ↦ ∫ x in ε..(1 / ε), cosDiffIntegrand 0 1 0 1 x)
      (𝓝[>] (0 : ℝ)) (𝓝 I) := hI.comp (tendsto_id.prodMk hinv)
  have hlog : Tendsto (fun ε : ℝ ↦ -2 * Real.log ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [neg_mul] using Filter.Tendsto.const_mul_atTop zero_lt_two
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have heq : (fun ε : ℝ ↦ ∫ x in ε..(1 / ε), cosDiffIntegrand 0 1 0 1 x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ -2 * Real.log ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    have hint : ∫ x in ε..(1 / ε), cosDiffIntegrand 0 1 0 1 x = ∫ x in ε..(1 / ε), x⁻¹ :=
      intervalIntegral.integral_congr fun x _ ↦ by simp [cosDiffIntegrand_def]
    rw [hint, integral_inv_of_pos hε0 (div_pos zero_lt_one hε0),
      Real.log_div (div_ne_zero one_ne_zero hε0.ne') hε0.ne',
      Real.log_div one_ne_zero hε0.ne', Real.log_one]; ring
  rw [tendsto_congr' heq] at hcomp; exact not_tendsto_atTop_of_tendsto_nhds hcomp hlog

private lemma not_cosDiffConverges_unit_of_ge {p q : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hq : 2 * p + 1 ≤ q) :
    ¬ CosDiffConverges p q γ 1 := by
  by_cases hp0_q1 : p = 0 ∧ q = 1
  · rcases hp0_q1 with ⟨rfl, rfl⟩; rintro ⟨I, hI⟩
    exact not_cosDiffConverges_zero_one ⟨I, hI.congr fun x _ ↦ by simp [cosDiffIntegrand_def]⟩
  · have hq2 : 2 ≤ q := by omega
    intro ⟨I, hI⟩
    have h0lim := (hasImproperIntegralIoi_iff_tendsto_nhdsWithin
      (locallyIntegrableOn_cosDiffIntegrand p q γ 1)
      (integrableOn_cosDiffIntegrand_Ioi_one γ 1 hq2)).1 hI
    have hanti : AntitoneOn (cosDiffIntegrand p q γ 1) (Ioc (0 : ℝ) 1) := by
      have hsub : Ioc (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) (Real.pi / 2) :=
        Ioc_subset_Ioc_right (by linarith [Real.two_le_pi])
      by_cases hp0 : p = 0
      · subst hp0; intro x hx y hy hxy
        simpa only [cosDiffIntegrand_def, pow_zero] using antitoneOn_one_div_pow q hx hy hxy
      · exact (cosDiffIntegrand_antitoneOn hγ0 hγ1.le (Nat.one_le_iff_ne_zero.2 hp0)
          (by omega)).mono hsub
    refine not_tendsto_integral_inv_of_asymp_pow (L := (1 ^ 2 - γ ^ 2) / 2)
      (fun n : ℕ ↦ Real.cos (γ / n) - Real.cos (1 / n)) p q 2 (by nlinarith) hq
      (continuousOn_cosDiffIntegrand p q γ 1) hanti ?_ ?_ ?_ h0lim
    · intro n hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h1_le_pi : 1 / (n : ℝ) ≤ Real.pi := by
        have := div_le_one_of_le₀ ((Nat.one_le_cast (α := ℝ)).2 hn) hn_pos.le
        linarith [Real.two_le_pi]
      have hle : γ / n ≤ 1 / n := div_le_div_of_nonneg_right hγ1.le hn_pos.le
      exact sub_nonneg.2 (Real.strictAntiOn_cos.antitoneOn
        ⟨div_nonneg hγ0 hn_pos.le, hle.trans h1_le_pi⟩ ⟨div_nonneg zero_le_one hn_pos.le, h1_le_pi⟩
        hle)
    · intro n hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hn1_pos : (0 : ℝ) < n + 1 := by linarith
      simp only [cosDiffIntegrand_def, mul_one_div, one_div_pow]; simp only [one_div]
      rw [show (n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ = ((n : ℝ) * (n + 1 : ℝ))⁻¹ by field_simp; ring,
        div_inv_eq_mul, show (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * (n : ℝ) by
          conv_lhs => rw [show q = q - 1 + 1 by omega, pow_succ]]
      field_simp
    · refine ((tendsto_cos_sub_cos_div_sq γ 1).comp tendsto_inv_nat_nhdsGT_zero).congr' ?_
      filter_upwards [eventually_atTop.2 ⟨1, fun n hn ↦ hn⟩] with n _
      simp only [Function.comp_apply, one_mul, one_div, inv_pow, div_inv_eq_mul, ← div_eq_mul_inv]
      ring

/-- **Theorem 3.9 (`divq>=2`)**: For `|α| ≠ |β|` and `q ≥ 2p + 1`, `𝓘_{p, q}(α, β)` diverges. -/
theorem not_cosDiffConverges_of_ge_two_mul_add_one {p q : ℕ} {α β : ℝ}
    (hne : |α| ≠ |β|) (hq : 2 * p + 1 ≤ q) : ¬ CosDiffConverges p q α β := by
  intro hconv
  obtain ⟨γ, hγ0, hγ1, hconv'⟩ := cosDiffConverges_reduce_unit hne hconv
  exact not_cosDiffConverges_unit_of_ge hγ0 hγ1 hq hconv'

/-! ### Sine-difference monotonicity and convergence criterion — Lemma 6.3 & Theorem 6.4 -/

private noncomputable def sinDiffRatio (α x : ℝ) : ℝ :=
  (Real.sin (α * x) - Real.sin x) / x

private lemma sinDiffRatio_ge_neg_half_pi {α : ℝ} (hα0 : -1 ≤ α)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (Real.pi / 2)) : -(Real.pi / 2) ≤ α * x := by
  have : -x ≤ α * x := by nlinarith [hx.1]
  linarith [hx.2]

private lemma sinDiffRatio_neg_on {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), sinDiffRatio α x < 0 := by
  intro x hx
  have hlt : α * x < x := mul_lt_of_lt_one_left hx.1 hα1
  have hsin : Real.sin (α * x) < Real.sin x :=
    Real.strictMonoOn_sin ⟨sinDiffRatio_ge_neg_half_pi hα0 hx, hlt.le.trans hx.2⟩
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ hlt
  exact div_neg_of_neg_of_pos (sub_neg.2 hsin) hx.1

private lemma sinDiffRatio_strictMonoOn {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1) :
    StrictMonoOn (sinDiffRatio α) (Ioc (0 : ℝ) (Real.pi / 2)) := by
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt (sinDiffRatio α)
      (((Real.sin x - x * Real.cos x) -
        (Real.sin (α * x) - (α * x) * Real.cos (α * x))) / x ^ 2) x := by
    intro x hx
    have ha : HasDerivAt (fun t : ℝ ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
    have h1 := (HasDerivAt.comp x (Real.hasDerivAt_sin (α * x)) ha).sub (Real.hasDerivAt_sin x)
    have hq : HasDerivAt (sinDiffRatio α)
        (((Real.cos (α * x) * α - Real.cos x) * x -
          (Real.sin (α * x) - Real.sin x) * 1) / x ^ 2) x :=
      h1.div (hasDerivAt_id x) hx
    convert hq using 1; field_simp; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.pi / 2))
    (by unfold sinDiffRatio; fun_prop (disch := intro x hx; exact hx.1.ne')) fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [(hd x hx.1.ne').deriv]
  have hlt : α * x < x := mul_lt_of_lt_one_left hx.1 hα1
  have hdiff := sin_sub_mul_cos_strictMonoOn (a := α * x) (b := x)
    ⟨sinDiffRatio_ge_neg_half_pi hα0 ⟨hx.1, hx.2.le⟩, (hlt.trans hx.2).le⟩
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩ hlt
  exact div_pos (sub_pos.2 hdiff) (sq_pos_of_pos hx.1)

private lemma sinDiffIntegrand_eq_ratio_mul {p q : ℕ} (hq : p ≤ q) (α x : ℝ) :
    sinDiffIntegrand p q α 1 x = (sinDiffRatio α x) ^ p * (x ^ (q - p))⁻¹ := by
  rw [sinDiffIntegrand_def, sinDiffRatio, one_mul, div_pow, div_eq_mul_inv,
    div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add, Nat.add_sub_of_le hq]

/-- **Lemma 6.3 (`lem6.3`), Even `p` positivity**: For `-1 ≤ α < 1` and even `p`,
`h_{p, q}[α, 1]` is strictly positive on `(0, π / 2]`. -/
theorem sinDiffIntegrand_even_pos_on {p q : ℕ} {α : ℝ}
    (hα0 : -1 ≤ α) (hα1 : α < 1) (heven : Even p) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < sinDiffIntegrand p q α 1 x := fun x hx ↦ by
  rw [sinDiffIntegrand_def, one_mul]
  have hneg : Real.sin (α * x) - Real.sin x < 0 := by
    have hr := sinDiffRatio_neg_on hα0 hα1 x hx
    rw [sinDiffRatio] at hr
    exact ((div_neg_iff.mp hr).resolve_left (fun ⟨_, h⟩ ↦ not_lt.mpr h.le hx.1)).1
  exact div_pos (heven.pow_pos hneg.ne) (pow_pos hx.1 q)

/-- **Lemma 6.3 (`lem6.3`), Odd `p` negativity**: For `-1 ≤ α < 1` and `p` odd,
`h_{p, q}[α, 1]` is strictly negative on `(0, π / 2]`. -/
theorem sinDiffIntegrand_odd_neg_on {p q : ℕ} {α : ℝ}
    (hα0 : -1 ≤ α) (hα1 : α < 1) (hodd : Odd p) :
    ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), sinDiffIntegrand p q α 1 x < 0 := fun x hx ↦ by
  rw [sinDiffIntegrand_def, one_mul]
  have hneg : Real.sin (α * x) - Real.sin x < 0 := by
    have hr := sinDiffRatio_neg_on hα0 hα1 x hx
    rw [sinDiffRatio] at hr
    exact ((div_neg_iff.mp hr).resolve_left (fun ⟨_, h⟩ ↦ not_lt.mpr h.le hx.1)).1
  have hp_neg : (Real.sin (α * x) - Real.sin x) ^ p < 0 := by
    simpa [zero_pow hodd.pos.ne'] using hodd.strictMono_pow hneg
  exact div_neg_of_neg_of_pos hp_neg (pow_pos hx.1 q)

/-- **Lemma 6.3 (`lem6.3`), Even `p` strict monotonicity**: For `-1 ≤ α < 1`, even `p`, and
`p < q`, `h_{p, q}[α, 1]` is strictly decreasing on `(0, π / 2]`. -/
theorem sinDiffIntegrand_even_pos_strictAntiOn {p q : ℕ} {α : ℝ}
    (hα0 : -1 ≤ α) (hα1 : α < 1) (heven : Even p) (hq : p < q) :
    StrictAntiOn (sinDiffIntegrand p q α 1) (Ioc (0 : ℝ) (Real.pi / 2)) := by
  intro x hx y hy hxy
  rw [sinDiffIntegrand_eq_ratio_mul hq.le, sinDiffIntegrand_eq_ratio_mul hq.le]
  have hgx_neg := sinDiffRatio_neg_on hα0 hα1 x hx
  have hgy_neg := sinDiffRatio_neg_on hα0 hα1 y hy
  have hg_lt := sinDiffRatio_strictMonoOn hα0 hα1 hx hy hxy
  have hpow_le : (sinDiffRatio α y) ^ p ≤ (sinDiffRatio α x) ^ p := by
    rw [← heven.neg_pow (sinDiffRatio α y), ← heven.neg_pow (sinDiffRatio α x)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) p
  exact mul_lt_mul' hpow_le
    (inv_strictAnti₀ (pow_pos hx.1 _) (pow_lt_pow_left₀ hxy hx.1.le (by omega)))
    (inv_nonneg.2 (pow_nonneg hy.1.le _)) (heven.pow_pos hgx_neg.ne)

/-- **Lemma 6.3 (`lem6.3`), Odd `p`**: For `-1 ≤ α < 1`, `p` odd, and `p < q`,
`h_{p, q}[α, 1]` is strictly increasing on `(0, π / 2]`. -/
theorem sinDiffIntegrand_odd_neg_strictMonoOn {p q : ℕ} {α : ℝ}
    (hα0 : -1 ≤ α) (hα1 : α < 1) (hodd : Odd p) (hq : p < q) :
    StrictMonoOn (sinDiffIntegrand p q α 1) (Ioc (0 : ℝ) (Real.pi / 2)) := by
  intro x hx y hy hxy
  rw [sinDiffIntegrand_eq_ratio_mul hq.le, sinDiffIntegrand_eq_ratio_mul hq.le]
  have hpow_lt := hodd.strictMono_pow (sinDiffRatio_strictMonoOn hα0 hα1 hx hy hxy)
  have hinv_lt : (y ^ (q - p))⁻¹ < (x ^ (q - p))⁻¹ :=
    inv_strictAnti₀ (pow_pos hx.1 _) (pow_lt_pow_left₀ hxy hx.1.le (by omega))
  calc (sinDiffRatio α x) ^ p * (x ^ (q - p))⁻¹
    _ < (sinDiffRatio α y) ^ p * (x ^ (q - p))⁻¹ :=
        mul_lt_mul_of_pos_right hpow_lt (inv_pos.2 (pow_pos hx.1 _))
    _ < (sinDiffRatio α y) ^ p * (y ^ (q - p))⁻¹ :=
        mul_lt_mul_of_neg_left hinv_lt (hodd.pow_neg (sinDiffRatio_neg_on hα0 hα1 y hy))

private lemma tendsto_sin_sub_sin_div (α β : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.sin (α * x) - Real.sin (β * x)) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (α - β)) := by
  have hs_lim : ∀ γ : ℝ, Tendsto (fun x : ℝ ↦ γ * Real.sinc (γ * x)) (𝓝 (0 : ℝ)) (𝓝 γ) := by
    intro γ
    have h1 : Tendsto (fun x : ℝ ↦ γ * x) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := γ)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    simpa using (tendsto_const_nhds (x := γ)).mul ((Real.continuous_sinc.tendsto 0).comp h1)
  refine (((hs_lim α).sub (hs_lim β)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have heq : ∀ γ : ℝ, Real.sin (γ * x) / x = γ * Real.sinc (γ * x) := by
    intro γ; rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hγ hx.ne')]; field_simp
  simp only [sub_div, heq]

private lemma integrableOn_sinDiffIntegrand_Ioc {p q : ℕ} (α β : ℝ) (hq : q ≤ p) :
    IntegrableOn (sinDiffIntegrand p q α β) (Ioc (0 : ℝ) 1) := by
  have hlim_eq : Tendsto (sinDiffIntegrand p p α β) (𝓝[>] (0 : ℝ)) (𝓝 ((α - β) ^ p)) := by
    refine ((tendsto_sin_sub_sin_div α β).pow p).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [sinDiffIntegrand_def, div_pow]
  rcases eq_or_lt_of_le hq with hqp | hlt
  · subst hqp
    exact integrableOn_of_continuousOn_Ioi_tendsto_zero
      (continuousOn_sinDiffIntegrand q q α β) hlim_eq
  · exact integrableOn_of_continuousOn_Ioi_tendsto_zero
      (continuousOn_sinDiffIntegrand p q α β) (tendsto_div_pow_zero_of_lt hlim_eq hlt)

private lemma integrableOn_sinDiffIntegrand_Ioi_one {p q : ℕ} (α β : ℝ) (hq : 2 ≤ q) :
    IntegrableOn (sinDiffIntegrand p q α β) (Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_one_of_norm_le_two_pow p hq (continuousOn_sinDiffIntegrand p q α β) ?_
  intro x hx; have hxpos : 0 < x := zero_lt_one.trans hx
  rw [sinDiffIntegrand_def, abs_div, abs_pow, abs_of_pos (pow_pos hxpos q)]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ p) (pow_nonneg hxpos.le q)
  exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (α * x), Real.abs_sin_le_one (β * x)])

private lemma sinDiffConverges_reduce_unit {p q : ℕ} {α β : ℝ}
    (hne : |α| ≠ |β|) (hconv : SinDiffConverges p q α β) :
    ∃ γ : ℝ, -1 ≤ γ ∧ γ < 1 ∧ SinDiffConverges p q γ 1 := by
  have hswap : ∀ a b : ℝ, SinDiffConverges p q a b → SinDiffConverges p q b a :=
    fun a b ⟨I, hI⟩ ↦ ⟨(-1 : ℝ) ^ p * I,
      (hI.const_mul ((-1 : ℝ) ^ p)).congr fun x _ ↦ (sinDiffIntegrand_swap p q a b x).symm⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · have hα : α ≠ 0 := by intro h0; subst h0; exact hne rfl
    have h1 := (sinDiffConverges_iff_div hα).1 (hswap α 0 hconv)
    rw [zero_div] at h1; exact ⟨0, by norm_num, zero_lt_one, h1⟩
  · have h1 := (sinDiffConverges_iff_div hβ).1 hconv
    set γ := α / β
    have habs_ne1 : |γ| ≠ 1 := fun h1_eq ↦ hne (by
      dsimp [γ] at h1_eq; rwa [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 hβ)] at h1_eq)
    rcases lt_or_gt_of_ne habs_ne1 with hlt | hgt
    · rw [abs_lt] at hlt; exact ⟨γ, hlt.1.le, hlt.2, h1⟩
    · have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
      have h2 := (sinDiffConverges_iff_div hγ_ne).1 (hswap γ 1 h1)
      rw [one_div] at h2
      have hinv_lt : |γ⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hgt
      rw [abs_lt] at hinv_lt; exact ⟨γ⁻¹, hinv_lt.1.le, hinv_lt.2, h2⟩

private lemma not_sinDiffConverges_unit_of_lt {p q : ℕ} {γ : ℝ}
    (hγ0 : -1 ≤ γ) (hγ1 : γ < 1) (hq2 : 2 ≤ q) (hpq : p < q) :
    ¬ SinDiffConverges p q γ 1 := by
  intro ⟨I, hI⟩
  have h0lim := (hasImproperIntegralIoi_iff_tendsto_nhdsWithin
    (locallyIntegrableOn_sinDiffIntegrand p q γ 1)
    (integrableOn_sinDiffIntegrand_Ioi_one γ 1 hq2)).1 hI
  let s : ℝ := if Even p then 1 else -1
  let g : ℝ → ℝ := fun x ↦ s * sinDiffIntegrand p q γ 1 x
  have h0lim_g : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, g x) (𝓝[>] (0 : ℝ))
      (𝓝 (s * (I - ∫ x in Ioi (1 : ℝ), sinDiffIntegrand p q γ 1 x))) := by
    simpa only [g, intervalIntegral.integral_const_mul] using h0lim.const_mul s
  have hanti_g : AntitoneOn g (Ioc (0 : ℝ) 1) := by
    have hsub : Ioc (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) (Real.pi / 2) :=
      Ioc_subset_Ioc_right (by linarith [Real.two_le_pi])
    by_cases hp0 : p = 0
    · subst hp0; intro x hx y hy hxy
      have hs : s = 1 := ite_eq_left_iff.2 fun h ↦ absurd (Even.zero (α := ℕ)) h
      simpa only [g, hs, one_mul, sinDiffIntegrand_def, pow_zero] using
        antitoneOn_one_div_pow q hx hy hxy
    · rcases Nat.even_or_odd p with heven | hodd
      · have hs : s = 1 := ite_eq_left_iff.2 fun h ↦ absurd heven h
        intro x hx y hy hxy
        simpa [g, hs] using (sinDiffIntegrand_even_pos_strictAntiOn hγ0 hγ1
          heven hpq).antitoneOn (hsub hx) (hsub hy) hxy
      · have hs : s = -1 := ite_eq_right_iff.2 fun h ↦ absurd h (Nat.not_even_iff_odd.2 hodd)
        intro x hx y hy hxy
        have hle := (sinDiffIntegrand_odd_neg_strictMonoOn hγ0 hγ1 hodd hpq).monotoneOn
          (hsub hx) (hsub hy) hxy
        simp only [g, hs, neg_one_mul, neg_le_neg_iff]; exact hle
  refine not_tendsto_integral_inv_of_asymp_pow (L := 1 - γ)
    (fun n : ℕ ↦ Real.sin (1 / n) - Real.sin (γ / n)) p q 1 (sub_pos.2 hγ1) (by omega)
    (continuousOn_const.mul (continuousOn_sinDiffIntegrand p q γ 1)) hanti_g ?_ ?_ ?_ h0lim_g
  · intro n hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
    have h1_le_pi : 1 / (n : ℝ) ≤ Real.pi / 2 := by
      have := div_le_one_of_le₀ ((Nat.one_le_cast (α := ℝ)).2 hn) hn_pos.le
      linarith [Real.two_le_pi]
    have hge_pi : -(Real.pi / 2) ≤ γ / n := by
      have h1 : -1 ≤ γ / n := by
        rw [le_div_iff₀ hn_pos]; linarith [(Nat.one_le_cast (α := ℝ)).2 hn]
      linarith [Real.two_le_pi]
    exact sub_nonneg.2 (Real.strictMonoOn_sin.monotoneOn (a := γ / n) (b := 1 / n)
      ⟨hge_pi, by linarith [div_le_div_of_nonneg_right hγ1.le hn_pos.le]⟩
      ⟨by linarith [Real.pi_pos], h1_le_pi⟩ (div_le_div_of_nonneg_right hγ1.le hn_pos.le))
  · intro n hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hn1_pos : (0 : ℝ) < n + 1 := by linarith
    have hspow : s * (Real.sin (γ / n) - Real.sin (1 / n)) ^ p =
        (Real.sin (1 / n) - Real.sin (γ / n)) ^ p := by
      dsimp [s]; rw [← neg_sub (Real.sin (1 / n)) (Real.sin (γ / n))]
      rcases Nat.even_or_odd p with heven | hodd
      · rw [ite_eq_left_iff.2 fun h ↦ absurd heven h, one_mul, heven.neg_pow]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h (Nat.not_even_iff_odd.2 hodd),
          neg_one_mul, hodd.neg_pow, neg_neg]
    dsimp [g]; rw [sinDiffIntegrand_def, mul_one_div, one_mul, one_div_pow]
    simp only [one_div] at hspow ⊢
    rw [show (n : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ = ((n : ℝ) * (n + 1 : ℝ))⁻¹ by field_simp; ring,
      div_inv_eq_mul, ← mul_assoc, hspow, show (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * (n : ℝ) by
        conv_lhs => rw [show q = q - 1 + 1 by omega, pow_succ]]
    field_simp
  · refine ((tendsto_sin_sub_sin_div 1 γ).comp tendsto_inv_nat_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_atTop.2 ⟨1, fun n hn ↦ hn⟩] with n _
    simp only [Function.comp_apply, one_mul, ← one_div, pow_one]
    rw [one_div, div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]

/-- **Theorem 6.4**: For `q ≥ 2` and `|α| ≠ |β|`, `𝓚_{p, q}(α, β)` converges if and only if
`q ≤ p`. -/
theorem sinDiffConverges_iff_le_of_two_le {p q : ℕ} {α β : ℝ}
    (hq2 : 2 ≤ q) (hne : |α| ≠ |β|) :
    SinDiffConverges p q α β ↔ q ≤ p := by
  constructor
  · intro hconv
    by_contra hnot; push Not at hnot
    obtain ⟨γ, hγ0, hγ1, hconv'⟩ := sinDiffConverges_reduce_unit hne hconv
    exact not_sinDiffConverges_unit_of_lt hγ0 hγ1 hq2 hnot hconv'
  · intro hqp
    have hint : IntegrableOn (sinDiffIntegrand p q α β) (Ioi (0 : ℝ)) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact (integrableOn_sinDiffIntegrand_Ioc α β hqp).union
        (integrableOn_sinDiffIntegrand_Ioi_one α β hq2)
    exact (Papers.arxiv_2605_26153.IntegrableOn.hasImproperIntegralIoi
      hint).improperIntegrableIoi

end Papers.arxiv_2605_26153
