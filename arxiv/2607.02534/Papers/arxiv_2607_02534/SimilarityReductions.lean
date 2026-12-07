module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.SimilarityReductionsExp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-Law, Shifted Power-Law, and Constant-Elasticity Similarity Reductions

This module completes the formalization of Section 4 of Manjit Singh and Radhika
(`arXiv:2607.02534` (`v1`)), re-exporting `SimilarityReductionsExp` (characteristic invariance and
Reductions 1–2) and proving exact bidirectional (`↔`) equivalences between the governing coupled
thermoelastic PDEs (in both divergence and expanded forms) and the remaining four reduced ordinary
differential systems:

1. **Reduction 3 (Eq. (80)–(81))**: scaling
   reduction under `vecX2` in the power-law constitutive class (`RedOdeX2`, `ansatzX2_invariant`,
   `solvesThermoelasticDiv_iff_redOdeX2`, `solvesThermoelastic_iff_redOdeX2`).
2. **Reduction 4 (Eq. (84)–(85))**: travelling-wave reduction under
   `∂_t + ε ∂_w` in the power-law constitutive class (`RedOdeTwPower`,
   `solvesThermoelasticDiv_iff_redOdeTwPower`, `solvesThermoelastic_iff_redOdeTwPower`,
   `solvesThermoelastic_iff_redOdeTwPower_nu_zero`).
3. **Reduction 5 (Eq. (86)–(87))**: scaling
   reduction under `vecX3` in the unified shifted power-law constitutive class (`RedOdeX3`,
   `ansatzX3_invariant`, `solvesThermoelasticDiv_iff_redOdeX3`,
   `solvesThermoelastic_iff_redOdeX3`).
4. **Reduction 6 (Eq. (88)–(90))**:
   reduction under `∂_t + (ε₁ + ε₂ z) ∂_w` in the constant-elasticity branch and `K = K₀ C²`
   subclass (`RedOdeTwZW`, `RedOdeTwZWExp`, `ansatzTwZW_invariant`,
   `solvesThermoelasticDiv_iff_redOdeTwZW`, `solvesThermoelastic_iff_redOdeTwZW`,
   `solvesThermoelasticDiv_iff_redOdeTwZWExp`, `solvesThermoelastic_iff_redOdeTwZWExp`).

## Main declarations

* `Papers.arxiv_2607_02534.RedOdeX2`, `ansatzX2_invariant`,
  `solvesThermoelasticDiv_iff_redOdeX2`, `solvesThermoelastic_iff_redOdeX2`:
  scaling reduction for `vecX2` in the power-law constitutive class.
* `Papers.arxiv_2607_02534.RedOdeTwPower`,
  `solvesThermoelasticDiv_iff_redOdeTwPower`, `solvesThermoelastic_iff_redOdeTwPower`,
  `solvesThermoelastic_iff_redOdeTwPower_nu_zero`:
  travelling-wave reduction for `∂_t + ε ∂_w` in the power-law constitutive class.
* `Papers.arxiv_2607_02534.RedOdeX3`, `ansatzX3_invariant`,
  `solvesThermoelasticDiv_iff_redOdeX3`, `solvesThermoelastic_iff_redOdeX3`:
  scaling reduction for `vecX3` in the unified shifted power-law constitutive class.
* `Papers.arxiv_2607_02534.RedOdeTwZW`, `RedOdeTwZWExp`, `ansatzTwZW_invariant`,
  `solvesThermoelasticDiv_iff_redOdeTwZW`, `solvesThermoelastic_iff_redOdeTwZW`,
  `solvesThermoelastic_iff_redOdeTwZW_nu_zero`, `solvesThermoelasticDiv_iff_redOdeTwZWExp`,
  `solvesThermoelastic_iff_redOdeTwZWExp`, `solvesThermoelastic_iff_redOdeTwZWExp_nu_zero`:
  reduction for `∂_t + (ε₁ + ε₂ z) ∂_w` in the constant-elasticity branch and `K = K₀ C²`
  subclass.

## Source correspondence

* `main.tex` (`arXiv:2607.02534` (`v1`), Section 4):
  - Eq. (80)–(81): `RedOdeX2`,
    `solvesThermoelasticDiv_iff_redOdeX2`, `solvesThermoelastic_iff_redOdeX2`.
  - Eq. (84)–(85):
    `RedOdeTwPower`, `solvesThermoelasticDiv_iff_redOdeTwPower`,
    `solvesThermoelastic_iff_redOdeTwPower`.
  - Eq. (86)–(87): `RedOdeX3`,
    `solvesThermoelasticDiv_iff_redOdeX3`, `solvesThermoelastic_iff_redOdeX3`.
  - Eq. (88)–(90): `RedOdeTwZW`,
    `RedOdeTwZWExp`, `solvesThermoelasticDiv_iff_redOdeTwZW`,
    `solvesThermoelasticDiv_iff_redOdeTwZWExp`.

## Formalization Notes

None in Section 4; the second-order derivatives of `w` in the scaling reductions (`X^(2)`, `X^(3)`)
and the affine-shift reduction (`∂_t + (ε₁ + ε₂ z) ∂_w`) naturally assume that the profile `G` is
differentiable in a neighborhood of the evaluation point (as holds on any `C^2` interval of
definition).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Reduction 3: Generator `X^(2)` in the Power-Law Class -/
section Reduction3

private lemma deriv_const_add_uncond' (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ c + f y) x = deriv f x :=
  deriv_const_add c

private lemma deriv_const_mul_uncond' (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x :=
  deriv_const_mul_field c

private lemma deriv_comp_div_const_uncond (f : ℝ → ℝ) (c x : ℝ) (_hc : c ≠ 0) :
    deriv (fun y ↦ f (y / c)) x = c⁻¹ * deriv f (x / c) := by
  simp_rw [div_eq_inv_mul]
  exact deriv_comp_mul_left c⁻¹ f x

private lemma mul_rpow_of_pos_left {a : ℝ} (ha : 0 < a) (x p : ℝ) :
    (a * x) ^ p = a ^ p * x ^ p := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.mul_rpow ha.le hx
  · have hax : a * x < 0 := mul_neg_of_pos_of_neg ha hx
    rw [Real.rpow_def_of_neg hax, Real.rpow_def_of_neg hx, Real.rpow_def_of_pos ha,
      Real.log_mul ha.ne' hx.ne, add_mul, Real.exp_add]; ring

private lemma z_div_t_rpow {z' t ν : ℝ} (hz' : 0 < z') (ht : 0 < t) :
    (z' / t) ^ ν = z' ^ ν * t ^ (-ν) := by
  rw [div_eq_mul_inv z' t, Real.mul_rpow hz'.le (inv_pos.mpr ht).le,
    ← Real.rpow_neg_one t, ← Real.rpow_mul ht.le]; simp [mul_comm]

private lemma deriv_flux_div_t_core (A a b e ν z t : ℝ) (F : ℝ → ℝ)
    (hz : 0 < z) (ht : 0 < t) (hb : a - 1 = b) :
    (z ^ ν)⁻¹ * deriv (fun z' ↦ (A * t ^ a * t ^ ν) *
        ((z' / t) ^ ν * F (z' / t) ^ e * deriv F (z' / t))) z =
      t ^ b * (A * (z / t) ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ e * deriv F y) (z / t)) := by
  rw [deriv_const_mul_uncond',
    deriv_comp_div_const_uncond (fun y ↦ y ^ ν * F y ^ e * deriv F y) t z ht.ne']
  have hs_pos : 0 < z / t := div_pos hz ht
  have hz_split : z ^ ν = (z / t) ^ ν * t ^ ν := by
    have hm : z = (z / t) * t := by field_simp [ht.ne']
    conv_lhs => rw [hm]
    rw [Real.mul_rpow hs_pos.le ht.le]
  have ht_inv : (t ^ ν)⁻¹ * t ^ ν = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos ht ν).ne'
  have ht_step : t ^ a * t⁻¹ = t ^ b := by
    rw [← hb, Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv (t ^ a) t]
  rw [hz_split, mul_inv, ← Real.rpow_neg hs_pos.le ν]
  calc (z / t) ^ (-ν) * (t ^ ν)⁻¹ * (A * t ^ a * t ^ ν *
          (t⁻¹ * deriv (fun y ↦ y ^ ν * F y ^ e * deriv F y) (z / t)))
      = (t ^ a * t⁻¹) * ((t ^ ν)⁻¹ * t ^ ν) *
          (A * (z / t) ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ e * deriv F y) (z / t)) := by ring
    _ = t ^ b * (A * (z / t) ^ (-ν) *
          deriv (fun y ↦ y ^ ν * F y ^ e * deriv F y) (z / t)) := by rw [ht_step, ht_inv, mul_one]

private lemma hasDerivAt_div_right {z t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t' : ℝ ↦ z / t') (-(z / t) / t) t := by
  refine ((hasDerivAt_const t z).div (hasDerivAt_id t) ht.ne').congr_deriv ?_
  simp only [id_eq]; field_simp [ht.ne']; ring

private lemma hasDerivAt_rpow_mul_div {G : ℝ → ℝ} {z t σ : ℝ} (ht : 0 < t)
    (hG : DifferentiableAt ℝ G (z / t)) :
    HasDerivAt (fun t' ↦ t' ^ σ * G (z / t'))
      (t ^ (σ - 1) * (σ * G (z / t) - (z / t) * deriv G (z / t))) t := by
  have htσ := Real.hasDerivAt_rpow_const (x := t) (p := σ) (Or.inl ht.ne')
  have hGs : HasDerivAt (fun t' ↦ G (z / t')) (deriv G (z / t) * (-(z / t) / t)) t :=
    hG.hasDerivAt.comp t (hasDerivAt_div_right ht)
  refine (htσ.mul hGs).congr_deriv ?_
  have hsub : t ^ σ / t = t ^ (σ - 1) := by rw [Real.rpow_sub ht, Real.rpow_one]
  calc σ * t ^ (σ - 1) * G (z / t) + t ^ σ * (deriv G (z / t) * (-(z / t) / t))
      = t ^ (σ - 1) * (σ * G (z / t)) - (t ^ σ / t) * ((z / t) * deriv G (z / t)) := by ring
    _ = _ := by rw [hsub]; ring

private lemma deriv_deriv_rpow_mul_div {G : ℝ → ℝ} {z t σ : ℝ} (ht : 0 < t)
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t)) :
    deriv (fun t' ↦ deriv (fun t'' ↦ t'' ^ σ * G (z / t'')) t') t =
      t ^ (σ - 2) * ((σ * (σ - 1) * G (z / t) - (z / t) * (2 * σ - 2) * deriv G (z / t)) +
        (z / t) ^ 2 * deriv (deriv G) (z / t)) := by
  let s : ℝ := z / t
  let H : ℝ → ℝ := fun y ↦ σ * G y - y * deriv G y
  have hcont : ContinuousAt (fun t' : ℝ ↦ z / t') t :=
    continuousAt_const.div continuousAt_id ht.ne'
  have hev_eq : (fun t' ↦ deriv (fun t'' ↦ t'' ^ σ * G (z / t'')) t') =ᶠ[nhds t]
      fun t' ↦ t' ^ (σ - 1) * H (z / t') := by
    filter_upwards [Ioi_mem_nhds ht, hcont.eventually hG_near] with t' ht' hGt'
    exact (hasDerivAt_rpow_mul_div ht' hGt').deriv
  have hH_has : HasDerivAt H ((σ - 1) * deriv G s - s * deriv (deriv G) s) s := by
    have h1 := hG_near.self_of_nhds.hasDerivAt.const_mul σ
    have h2 : HasDerivAt (fun y ↦ y * deriv G y) (deriv G s + s * deriv (deriv G) s) s :=
      ((hasDerivAt_id s).mul hG2.hasDerivAt).congr_deriv
        (by dsimp only [s]; simp only [id_eq]; ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hwt2 := hasDerivAt_rpow_mul_div (σ := σ - 1) ht hH_has.differentiableAt
  rw [hev_eq.deriv_eq, hwt2.deriv, hH_has.deriv, show t ^ (σ - 1 - 1) = t ^ (σ - 2) by ring_nf]
  dsimp only [H, s]; ring

/-- Reduced ODE system for the `X^(2)` similarity reduction in the power-law constitutive class.
-/
def RedOdeX2 (C₀ K₀ E₀ ν γ ρ β p : ℝ) (F G : ℝ → ℝ) (s : ℝ) : Prop :=
  C₀ * F s ^ p * ((1 / p) * F s - s * deriv F s) =
    K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ (2 * p) * deriv F y) s +
      γ * (((p + 1) / p) * G s - s * deriv G s) ∧
  ρ * (((p + 1) / p ^ 2) * G s - (2 / p) * s * deriv G s + s ^ 2 * deriv (deriv G) s) =
    E₀ * deriv (deriv G) s + β * deriv F s

theorem redOdeX2_def (C₀ K₀ E₀ ν γ ρ β p : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    RedOdeX2 C₀ K₀ E₀ ν γ ρ β p F G s ↔
      (C₀ * F s ^ p * ((1 / p) * F s - s * deriv F s) =
        K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ (2 * p) * deriv F y) s +
          γ * (((p + 1) / p) * G s - s * deriv G s) ∧
      ρ * (((p + 1) / p ^ 2) * G s - (2 / p) * s * deriv G s + s ^ 2 * deriv (deriv G) s) =
        E₀ * deriv (deriv G) s + β * deriv F s) := Iff.rfl

theorem redOdeX2_iff (C₀ K₀ E₀ ν γ ρ β p : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    RedOdeX2 C₀ K₀ E₀ ν γ ρ β p F G s ↔
      (C₀ * F s ^ p * ((1 / p) * F s - s * deriv F s) =
        K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ (2 * p) * deriv F y) s +
          γ * (((p + 1) / p) * G s - s * deriv G s) ∧
      ρ * (((p + 1) / p ^ 2) * G s - (2 / p) * s * deriv G s + s ^ 2 * deriv (deriv G) s) =
        E₀ * deriv (deriv G) s + β * deriv F s) := Iff.rfl

/-- The `X^(2)` similarity ansatz is invariant under the symmetry generator `vecX2 p`. -/
theorem ansatzX2_invariant (p z t : ℝ) (F G : ℝ → ℝ) (hp : p ≠ 0) (ht : 0 < t)
    (hF : DifferentiableAt ℝ F (z / t)) (hG : DifferentiableAt ℝ G (z / t)) :
    IsInvariantUnder (vecX2 p)
      (fun z' t' ↦ t' ^ (1 / p) * F (z' / t'))
      (fun z' t' ↦ t' ^ ((p + 1) / p) * G (z' / t')) z t := by
  rw [isInvariantUnder_iff]; dsimp only [vecX2_apply]
  have huz : deriv (fun z' ↦ t ^ (1 / p) * F (z' / t)) z = t ^ (1 / p) * (t⁻¹ * deriv F (z / t)) :=
    by rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond F t z ht.ne']
  have hut := (hasDerivAt_rpow_mul_div (σ := 1 / p) ht hF).deriv
  have hwz : deriv (fun z' ↦ t ^ ((p + 1) / p) * G (z' / t)) z =
      t ^ ((p + 1) / p) * (t⁻¹ * deriv G (z / t)) := by
    rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond G t z ht.ne']
  have hwt := (hasDerivAt_rpow_mul_div (σ := (p + 1) / p) ht hG).deriv
  have hsub1 : t ^ (1 / p - 1) * t = t ^ (1 / p) := by
    rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
  have hsub2 : t ^ ((p + 1) / p - 1) * t = t ^ ((p + 1) / p) := by
    rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rw [huz, hut]
    have h1 : p * (z * t⁻¹) * t ^ (1 / p) * deriv F (z / t) +
          p * (t ^ (1 / p - 1) * t) * ((1 / p) * F (z / t) - (z / t) * deriv F (z / t)) =
        t ^ (1 / p) * F (z / t) := by
      rw [hsub1, ← div_eq_mul_inv z t]; field_simp [hp]; ring
    linarith [h1]
  · rw [hwz, hwt]
    have h2 : p * (z * t⁻¹) * t ^ ((p + 1) / p) * deriv G (z / t) +
          p * (t ^ ((p + 1) / p - 1) * t) *
            (((p + 1) / p) * G (z / t) - (z / t) * deriv G (z / t)) =
        (p + 1) * (t ^ ((p + 1) / p) * G (z / t)) := by
      rw [hsub2, ← div_eq_mul_inv z t]; field_simp [hp]; ring
    linarith [h2]

/-- Exact equivalence between `SolvesThermoelasticDiv` for the `X^(2)` similarity ansatz and the
reduced ODE system `RedOdeX2` on `0 < z`, `0 < t` (Eq. (80)–(81)). -/
theorem solvesThermoelasticDiv_iff_redOdeX2
    {C₀ K₀ E₀ ν γ ρ β p : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t)
    (hF1 : DifferentiableAt ℝ F (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t)) :
    let u := fun z' t' ↦ t' ^ (1 / p) * F (z' / t')
    let w := fun z' t' ↦ t' ^ ((p + 1) / p) * G (z' / t')
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β u w z t ↔
      RedOdeX2 C₀ K₀ E₀ ν γ ρ β p F G (z / t) := by
  intro u w
  let s : ℝ := z / t
  have hG1 : DifferentiableAt ℝ G s := hG_near.self_of_nhds
  rw [solvesThermoelasticDiv_iff, redOdeX2_iff]
  have huz : ∀ z', deriv (fun z'' ↦ u z'' t) z' = t ^ (1 / p - 1) * deriv F (z' / t) := by
    intro z'; dsimp only [u]
    rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond F t z' ht.ne', ← mul_assoc]
    congr 1; rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv (t ^ (1 / p)) t]
  have hwz : ∀ z', deriv (fun z'' ↦ w z'' t) z' = t ^ (1 / p) * deriv G (z' / t) := by
    intro z'; dsimp only [w]
    rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond G t z' ht.ne', ← mul_assoc]
    congr 1; rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; field_simp [hp]; ring
  have hut := (hasDerivAt_rpow_mul_div (σ := 1 / p) ht hF1).deriv
  have hwt : deriv (fun t' ↦ w z t') t = t ^ (1 / p) * (((p + 1) / p) * G s - s * deriv G s) := by
    have h1 := (hasDerivAt_rpow_mul_div (σ := (p + 1) / p) ht hG1).deriv
    have hexp : (p + 1) / p - 1 = 1 / p := by field_simp [hp]; ring
    rwa [hexp] at h1
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
      t ^ (1 / p - 1) *
        (((p + 1) / p ^ 2) * G s - (2 / p) * s * deriv G s + s ^ 2 * deriv (deriv G) s) := by
    have h1 := deriv_deriv_rpow_mul_div (σ := (p + 1) / p) ht hG_near hG2
    have hexp1 : (p + 1) / p - 2 = 1 / p - 1 := by field_simp [hp]; ring
    have hexp2 : (p + 1) / p * ((p + 1) / p - 1) = (p + 1) / p ^ 2 := by field_simp [hp]; ring
    have hexp3 : 2 * ((p + 1) / p) - 2 = 2 / p := by field_simp [hp]; ring
    rw [hexp1, hexp2, hexp3] at h1; rw [h1]; ring
  have htp1 : (t ^ (1 / p)) ^ p = t := by
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hp, Real.rpow_one]
  have htp2 : (t ^ (1 / p)) ^ (2 * p) = t ^ 2 := by
    rw [← Real.rpow_mul ht.le]; have hexp : 1 / p * (2 * p) = 2 := by field_simp [hp]
    rw [hexp, Real.rpow_two]
  have hflux1 :
      (z ^ ν)⁻¹ *
          deriv (fun z' ↦ powerConstitutive K₀ (2 * p) (u z' t) * z' ^ ν *
            deriv (fun z'' ↦ u z'' t) z') z =
        t ^ (1 / p) *
          (K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ (2 * p) * deriv F y) s) := by
    have hev_eq :
        (fun z' ↦ powerConstitutive K₀ (2 * p) (u z' t) * z' ^ ν *
            deriv (fun z'' ↦ u z'' t) z') =ᶠ[nhds z]
          fun z' ↦ (K₀ * t ^ (1 / p + 1) * t ^ ν) *
            ((z' / t) ^ ν * F (z' / t) ^ (2 * p) * deriv F (z' / t)) := by
      filter_upwards [Ioi_mem_nhds hz] with z' hz'
      rw [huz z', powerConstitutive_apply]; dsimp only [u]
      rw [mul_rpow_of_pos_left (Real.rpow_pos_of_pos ht (1 / p)), htp2, z_div_t_rpow hz' ht]
      have htnu : t ^ ν * t ^ (-ν) = 1 := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      have ht_comb : t ^ 2 * t ^ (1 / p - 1) = t ^ (1 / p + 1) := by
        rw [← Real.rpow_two t, ← Real.rpow_add ht]; congr 1; ring
      calc K₀ * (t ^ 2 * F (z' / t) ^ (2 * p)) * z' ^ ν * (t ^ (1 / p - 1) * deriv F (z' / t))
          = K₀ * (t ^ 2 * t ^ (1 / p - 1)) * (t ^ ν * t ^ (-ν)) *
              (z' ^ ν * F (z' / t) ^ (2 * p) * deriv F (z' / t)) := by rw [htnu]; ring
        _ = _ := by rw [ht_comb]; ring
    rw [hev_eq.deriv_eq]
    exact deriv_flux_div_t_core K₀ (1 / p + 1) (1 / p) (2 * p) ν z t F hz ht (by ring)
  have hflux2 : deriv (fun z' ↦ E₀ * deriv (fun z'' ↦ w z'' t) z') z =
      t ^ (1 / p - 1) * (E₀ * deriv (deriv G) s) := by
    have hev_eq : (fun z' ↦ E₀ * deriv (fun z'' ↦ w z'' t) z') =
        fun z' ↦ (E₀ * t ^ (1 / p)) * deriv G (z' / t) := by ext z'; rw [hwz z']; ring
    rw [hev_eq, deriv_const_mul_uncond', deriv_comp_div_const_uncond (deriv G) t z ht.ne']
    have hts : t ^ (1 / p) * t⁻¹ = t ^ (1 / p - 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv (t ^ (1 / p)) t]
    rw [← hts]; ring
  refine and_congr ?_ ?_
  · rw [powerConstitutive_apply, hut, hwt, hflux1]; dsimp only [u]
    rw [mul_rpow_of_pos_left (Real.rpow_pos_of_pos ht (1 / p)), htp1]
    have hts : t * t ^ (1 / p - 1) = t ^ (1 / p) := by
      rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
    have hlhs : C₀ * (t * F s ^ p) * (t ^ (1 / p - 1) * ((1 / p) * F s - s * deriv F s)) =
        t ^ (1 / p) * (C₀ * F s ^ p * ((1 / p) * F s - s * deriv F s)) := by
      rw [← hts]; ring
    have hrhs : t ^ (1 / p) *
          (K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ (2 * p) * deriv F y) s) +
        γ * (t ^ (1 / p) * (((p + 1) / p) * G s - s * deriv G s)) =
        t ^ (1 / p) * (K₀ * s ^ (-ν) * deriv (fun y ↦ y ^ ν * F y ^ (2 * p) * deriv F y) s +
          γ * (((p + 1) / p) * G s - s * deriv G s)) := by ring
    rw [hlhs, hrhs]
    exact ⟨mul_left_cancel₀ (Real.rpow_pos_of_pos ht (1 / p)).ne', congrArg _⟩
  · rw [hwtt, hflux2, huz z]
    have hlhs : ρ * (t ^ (1 / p - 1) *
        (((p + 1) / p ^ 2) * G s - (2 / p) * s * deriv G s + s ^ 2 * deriv (deriv G) s)) =
        t ^ (1 / p - 1) * (ρ *
          (((p + 1) / p ^ 2) * G s - (2 / p) * s * deriv G s + s ^ 2 * deriv (deriv G) s)) := by
      ring
    have hrhs : t ^ (1 / p - 1) * (E₀ * deriv (deriv G) s) +
        β * (t ^ (1 / p - 1) * deriv F s) =
        t ^ (1 / p - 1) * (E₀ * deriv (deriv G) s + β * deriv F s) := by ring
    rw [hlhs, hrhs]
    exact ⟨mul_left_cancel₀ (Real.rpow_pos_of_pos ht (1 / p - 1)).ne', congrArg _⟩

/-- Exact equivalence between `SolvesThermoelastic` for the `X^(2)` similarity ansatz and the
reduced ODE system `RedOdeX2` on `0 < z`, `0 < t`, and `F (z / t) ≠ 0`. -/
theorem solvesThermoelastic_iff_redOdeX2 {C₀ K₀ E₀ ν γ ρ β p : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t) (hFs : F (z / t) ≠ 0)
    (hF1 : DifferentiableAt ℝ F (z / t)) (hF2 : DifferentiableAt ℝ (deriv F) (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t)) :
    let u := fun z' t' ↦ t' ^ (1 / p) * F (z' / t')
    let w := fun z' t' ↦ t' ^ ((p + 1) / p) * G (z' / t')
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β u w z t ↔ RedOdeX2 C₀ K₀ E₀ ν γ ρ β p F G (z / t) := by
  intro u w
  have hlin : DifferentiableAt ℝ (fun z' ↦ z' / t) z := differentiableAt_id.div_const t
  have hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z := (hF1.comp z hlin).const_mul (t ^ (1 / p))
  have hu_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') =
        fun z' ↦ t ^ (1 / p) * (t⁻¹ * deriv F (z' / t)) := by
      ext z'; dsimp only [u]
      rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond F t z' ht.ne']
    rw [heq]; exact ((hF2.comp z hlin).const_mul t⁻¹).const_mul (t ^ (1 / p))
  have hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') =
        fun z' ↦ t ^ ((p + 1) / p) * (t⁻¹ * deriv G (z' / t)) := by
      ext z'; dsimp only [w]
      rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond G t z' ht.ne']
    rw [heq]; exact ((hG2.comp z hlin).const_mul t⁻¹).const_mul (t ^ ((p + 1) / p))
  have hu_ne : u z t ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos ht (1 / p)).ne' hFs
  exact (solvesThermoelasticDiv_iff_solvesThermoelastic hz
    (differentiableAt_powerConstitutive K₀ (2 * p) hu_ne) (differentiableAt_const E₀)
    hu_z hu_zz hw_zz).symm.trans (solvesThermoelasticDiv_iff_redOdeX2 hp hz ht hF1 hG_near hG2)

/-- Solutions `(F, G)` of `RedOdeX2` reconstruct exact solutions of `SolvesThermoelasticDiv`
on `0 < z`, `0 < t`. -/
theorem redOdeX2_implies_solvesThermoelasticDiv {C₀ K₀ E₀ ν γ ρ β p : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t) (hF1 : DifferentiableAt ℝ F (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t))
    (hode : RedOdeX2 C₀ K₀ E₀ ν γ ρ β p F G (z / t)) :
    let u := fun z' t' ↦ t' ^ (1 / p) * F (z' / t')
    let w := fun z' t' ↦ t' ^ ((p + 1) / p) * G (z' / t')
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β u w z t :=
  (solvesThermoelasticDiv_iff_redOdeX2 hp hz ht hF1 hG_near hG2).mpr hode

/-- Solutions `(F, G)` of `RedOdeX2` reconstruct exact solutions of `SolvesThermoelastic`
on `0 < z`, `0 < t`, and `F (z / t) ≠ 0`. -/
theorem redOdeX2_implies_solvesThermoelastic {C₀ K₀ E₀ ν γ ρ β p : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hz : 0 < z) (ht : 0 < t) (hFs : F (z / t) ≠ 0)
    (hF1 : DifferentiableAt ℝ F (z / t)) (hF2 : DifferentiableAt ℝ (deriv F) (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t))
    (hode : RedOdeX2 C₀ K₀ E₀ ν γ ρ β p F G (z / t)) :
    let u := fun z' t' ↦ t' ^ (1 / p) * F (z' / t')
    let w := fun z' t' ↦ t' ^ ((p + 1) / p) * G (z' / t')
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β u w z t :=
  (solvesThermoelastic_iff_redOdeX2 hp hz ht hFs hF1 hF2 hG_near hG2).mpr hode

end Reduction3

/-! ### 2. Reduction 4: Generator `∂_t + ε ∂_w` in the Power-Law Class -/
section Reduction4

/-- Reduced ODE system for the `∂_t + ε ∂_w` reduction in the power-law constitutive class. -/
@[expose] def RedOdeTwPower (K₀ E₀ ν γ β p ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) : Prop :=
  (z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * F z' ^ (2 * p) * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
  E₀ * deriv (deriv G) z + β * deriv F z = 0

theorem redOdeTwPower_def (K₀ E₀ ν γ β p ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwPower K₀ E₀ ν γ β p ε F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * F z' ^ (2 * p) * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
      E₀ * deriv (deriv G) z + β * deriv F z = 0) := Iff.rfl

theorem redOdeTwPower_iff (K₀ E₀ ν γ β p ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwPower K₀ E₀ ν γ β p ε F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * F z' ^ (2 * p) * z' ^ ν * deriv F z') z + γ * ε = 0 ∧
      E₀ * deriv (deriv G) z + β * deriv F z = 0) := Iff.rfl

theorem redOdeTwPower_iff_redOdeTw (K₀ E₀ ν γ β p ε : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwPower K₀ E₀ ν γ β p ε F G z ↔
      RedOdeTw (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀) ν γ β ε F G z := by
  simp only [redOdeTwPower_iff, redOdeTw_iff, powerConstitutive_apply, deriv_const_mul_uncond']

/-- Power-law specialization of `solvesThermoelasticDiv_iff_redOdeTw`
(Eq. (84)–(85)). -/
theorem solvesThermoelasticDiv_iff_redOdeTwPower {C₀ K₀ E₀ ν γ ρ β p ε z t : ℝ} {F G : ℝ → ℝ} :
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTwPower K₀ E₀ ν γ β p ε F G z :=
  solvesThermoelasticDiv_iff_redOdeTw.trans (redOdeTwPower_iff_redOdeTw K₀ E₀ ν γ β p ε F G z).symm

/-- Power-law specialization of `solvesThermoelastic_iff_redOdeTw` on `0 < z` with `F z ≠ 0`. -/
theorem solvesThermoelastic_iff_redOdeTwPower {C₀ K₀ E₀ ν γ ρ β p ε z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hFz : F z ≠ 0) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z) (hG2 : DifferentiableAt ℝ (deriv G) z) :
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTwPower K₀ E₀ ν γ β p ε F G z :=
  (solvesThermoelastic_iff_redOdeTw hz (differentiableAt_powerConstitutive K₀ (2 * p) hFz)
    (differentiableAt_const E₀) hF1 hF2 hG2).trans
    (redOdeTwPower_iff_redOdeTw K₀ E₀ ν γ β p ε F G z).symm

/-- Planar (`ν = 0`) power-law specialization of `solvesThermoelastic_iff_redOdeTw` for arbitrary
`z : ℝ` with `F z ≠ 0`. -/
theorem solvesThermoelastic_iff_redOdeTwPower_nu_zero {C₀ K₀ E₀ γ ρ β p ε z t : ℝ} {F G : ℝ → ℝ}
    (hFz : F z ≠ 0) (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z) :
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) 0 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t ↔
      RedOdeTwPower K₀ E₀ 0 γ β p ε F G z :=
  (solvesThermoelastic_iff_redOdeTw_nu_zero (differentiableAt_powerConstitutive K₀ (2 * p) hFz)
    (differentiableAt_const E₀) hF1 hF2 hG2).trans
    (redOdeTwPower_iff_redOdeTw K₀ E₀ 0 γ β p ε F G z).symm

/-- Power-law specialization of `redOdeTw_implies_solvesThermoelasticDiv`. -/
theorem redOdeTwPower_implies_solvesThermoelasticDiv {C₀ K₀ E₀ ν γ ρ β p ε z t : ℝ} {F G : ℝ → ℝ}
    (hode : RedOdeTwPower K₀ E₀ ν γ β p ε F G z) :
    SolvesThermoelasticDiv (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  solvesThermoelasticDiv_iff_redOdeTwPower.mpr hode

/-- Power-law specialization of `redOdeTw_implies_solvesThermoelastic` on `0 < z` with `F z ≠ 0`. -/
theorem redOdeTwPower_implies_solvesThermoelastic {C₀ K₀ E₀ ν γ ρ β p ε z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hFz : F z ≠ 0) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z) (hG2 : DifferentiableAt ℝ (deriv G) z)
    (hode : RedOdeTwPower K₀ E₀ ν γ β p ε F G z) :
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) ν γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwPower hz hFz hF1 hF2 hG2).mpr hode

/-- Planar (`ν = 0`) power-law specialization of `redOdeTw_implies_solvesThermoelastic` for
arbitrary `z : ℝ` with `F z ≠ 0`. -/
theorem redOdeTwPower_implies_solvesThermoelastic_nu_zero {C₀ K₀ E₀ γ ρ β p ε z t : ℝ} {F G : ℝ → ℝ}
    (hFz : F z ≠ 0) (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG2 : DifferentiableAt ℝ (deriv G) z) (hode : RedOdeTwPower K₀ E₀ 0 γ β p ε F G z) :
    SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p))
      (fun _ ↦ E₀) 0 γ ρ β (fun z' _ ↦ F z') (fun z' t' ↦ ε * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwPower_nu_zero hFz hF1 hF2 hG2).mpr hode

end Reduction4

/-! ### 3. Reduction 5: Generator `X^(3)` in the Unified Shifted Power-Law Class -/
section Reduction5

/-- Reduced ODE system for the `X^(3)` similarity reduction in the unified shifted power-law
constitutive class. -/
def RedOdeX3 (C₀ K₀ E₀ ν γ ρ β p q : ℝ) (F G : ℝ → ℝ) (s : ℝ) : Prop :=
  let lam := q / p
  let σ := (p + q) / p
  (C₀ / q) * F s ^ (1 / lam) * (lam * F s - s * deriv F s) =
    (K₀ * C₀ ^ 2 / q) * s ^ (-ν) *
        deriv (fun y ↦ y ^ ν * F y ^ (2 / lam) * deriv F y) s +
      γ * (σ * G s - s * deriv G s) ∧
  ρ * (σ * (σ - 1) * G s - 2 * (σ - 1) * s * deriv G s + s ^ 2 * deriv (deriv G) s) =
    E₀ * deriv (deriv G) s + (β / q) * deriv F s

theorem redOdeX3_def (C₀ K₀ E₀ ν γ ρ β p q : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    RedOdeX3 C₀ K₀ E₀ ν γ ρ β p q F G s ↔
      (let lam := q / p
      let σ := (p + q) / p
      (C₀ / q) * F s ^ (1 / lam) * (lam * F s - s * deriv F s) =
        (K₀ * C₀ ^ 2 / q) * s ^ (-ν) *
            deriv (fun y ↦ y ^ ν * F y ^ (2 / lam) * deriv F y) s +
          γ * (σ * G s - s * deriv G s) ∧
      ρ * (σ * (σ - 1) * G s - 2 * (σ - 1) * s * deriv G s + s ^ 2 * deriv (deriv G) s) =
        E₀ * deriv (deriv G) s + (β / q) * deriv F s) :=
  Iff.rfl

theorem redOdeX3_iff (C₀ K₀ E₀ ν γ ρ β p q : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    RedOdeX3 C₀ K₀ E₀ ν γ ρ β p q F G s ↔
      (let lam := q / p
      let σ := (p + q) / p
      (C₀ / q) * F s ^ (1 / lam) * (lam * F s - s * deriv F s) =
        (K₀ * C₀ ^ 2 / q) * s ^ (-ν) *
            deriv (fun y ↦ y ^ ν * F y ^ (2 / lam) * deriv F y) s +
          γ * (σ * G s - s * deriv G s) ∧
      ρ * (σ * (σ - 1) * G s - 2 * (σ - 1) * s * deriv G s + s ^ 2 * deriv (deriv G) s) =
        E₀ * deriv (deriv G) s + (β / q) * deriv F s) :=
  Iff.rfl

/-- The `X^(3)` similarity ansatz is invariant under the symmetry generator `vecX3 p q n`. -/
theorem ansatzX3_invariant (p q n z t : ℝ) (F G : ℝ → ℝ)
    (hp : p ≠ 0) (hq : q ≠ 0) (ht : 0 < t)
    (hF : DifferentiableAt ℝ F (z / t)) (hG : DifferentiableAt ℝ G (z / t)) :
    let lam := q / p
    let σ := (p + q) / p
    IsInvariantUnder (vecX3 p q n)
      (fun z' t' ↦ (t' ^ lam * F (z' / t') - n) / q)
      (fun z' t' ↦ t' ^ σ * G (z' / t')) z t := by
  intro lam σ
  rw [isInvariantUnder_iff]
  dsimp only [vecX3_apply]
  have hu_eq : ∀ z' t',
      (t' ^ lam * F (z' / t') - n) / q = (-n / q) + q⁻¹ * (t' ^ lam * F (z' / t')) :=
    fun z' t' ↦ by ring
  have huz : deriv (fun z' ↦ (t ^ lam * F (z' / t) - n) / q) z =
      q⁻¹ * (t ^ lam * (t⁻¹ * deriv F (z / t))) := by
    simp_rw [hu_eq]
    rw [deriv_const_add_uncond', deriv_const_mul_uncond', deriv_const_mul_uncond',
      deriv_comp_div_const_uncond F t z ht.ne']
  have hut : deriv (fun t' ↦ (t' ^ lam * F (z / t') - n) / q) t =
      q⁻¹ * (t ^ (lam - 1) * (lam * F (z / t) - (z / t) * deriv F (z / t))) := by
    simp_rw [hu_eq]
    rw [deriv_const_add_uncond', deriv_const_mul_uncond',
      (hasDerivAt_rpow_mul_div (σ := lam) ht hF).deriv]
  have hwz : deriv (fun z' ↦ t ^ σ * G (z' / t)) z = t ^ σ * (t⁻¹ * deriv G (z / t)) := by
    rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond G t z ht.ne']
  have hwt := (hasDerivAt_rpow_mul_div (σ := σ) ht hG).deriv
  have hsub1 : t ^ (lam - 1) * t = t ^ lam := by
    rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
  have hsub2 : t ^ (σ - 1) * t = t ^ σ := by
    rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rw [huz, hut]
    have h1 : p * (z * t⁻¹) * q⁻¹ * t ^ lam * deriv F (z / t) +
          p * q⁻¹ * (t ^ (lam - 1) * t) * (lam * F (z / t) - (z / t) * deriv F (z / t)) =
        q * ((t ^ lam * F (z / t) - n) / q) + n := by
      rw [hsub1, ← div_eq_mul_inv z t]; dsimp only [lam]; field_simp [hp, hq]; ring
    linarith [h1]
  · rw [hwz, hwt]
    have h2 : p * (z * t⁻¹) * t ^ σ * deriv G (z / t) +
          p * (t ^ (σ - 1) * t) * (σ * G (z / t) - (z / t) * deriv G (z / t)) =
        (p + q) * (t ^ σ * G (z / t)) := by
      rw [hsub2, ← div_eq_mul_inv z t]; dsimp only [σ]; field_simp [hp]; ring
    linarith [h2]

/-- Exact equivalence between `SolvesThermoelasticDiv` for the `X^(3)` similarity ansatz and the
reduced ODE system `RedOdeX3` on `0 < z`, `0 < t`, and `0 < F (z / t)`
(Eq. (86)–(87)). -/
theorem solvesThermoelasticDiv_iff_redOdeX3
    {C₀ K₀ E₀ ν γ ρ β p q n : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hz : 0 < z) (ht : 0 < t) (hFs : 0 < F (z / t))
    (hF1 : DifferentiableAt ℝ F (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t)) :
    let lam := q / p
    let σ := (p + q) / p
    let u := fun z' t' ↦ (t' ^ lam * F (z' / t') - n) / q
    let w := fun z' t' ↦ t' ^ σ * G (z' / t')
    let C := shiftedPowerConstitutive C₀ p q n
    SolvesThermoelasticDiv C (fun u' ↦ K₀ * C u' ^ 2) (fun _ ↦ E₀) ν γ ρ β u w z t ↔
      RedOdeX3 C₀ K₀ E₀ ν γ ρ β p q F G (z / t) := by
  intro lam σ u w C
  let s : ℝ := z / t
  have hG1 : DifferentiableAt ℝ G s := hG_near.self_of_nhds
  rw [solvesThermoelasticDiv_iff, redOdeX3_iff]
  dsimp only
  have hu_eq : ∀ z' t', u z' t' = (-n / q) + q⁻¹ * (t' ^ lam * F (z' / t')) :=
    fun z' t' ↦ by dsimp only [u]; ring
  have huz : ∀ z', deriv (fun z'' ↦ u z'' t) z' = q⁻¹ * t ^ (lam - 1) * deriv F (z' / t) := by
    intro z'; simp_rw [hu_eq]
    rw [deriv_const_add_uncond', deriv_const_mul_uncond', deriv_const_mul_uncond',
      deriv_comp_div_const_uncond F t z' ht.ne']
    have hts : t ^ lam * t⁻¹ = t ^ (lam - 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv (t ^ lam) t]
    rw [← hts]; ring
  have hwz : ∀ z', deriv (fun z'' ↦ w z'' t) z' = t ^ lam * deriv G (z' / t) := by
    intro z'; dsimp only [w]
    rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond G t z' ht.ne', ← mul_assoc]
    congr 1; rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; dsimp only [lam, σ]; field_simp [hp]; ring
  have hut : deriv (fun t' ↦ u z t') t = q⁻¹ * t ^ (lam - 1) * (lam * F s - s * deriv F s) := by
    simp_rw [hu_eq]; rw [deriv_const_add_uncond', deriv_const_mul_uncond',
      (hasDerivAt_rpow_mul_div (σ := lam) ht hF1).deriv]; ring
  have hwt : deriv (fun t' ↦ w z t') t = t ^ lam * (σ * G s - s * deriv G s) := by
    have h1 := (hasDerivAt_rpow_mul_div (σ := σ) ht hG1).deriv
    have hexp : σ - 1 = lam := by dsimp only [lam, σ]; field_simp [hp]; ring
    rwa [hexp] at h1
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ w z t'') t') t =
      t ^ (lam - 1) *
        (σ * (σ - 1) * G s - 2 * (σ - 1) * s * deriv G s + s ^ 2 * deriv (deriv G) s) := by
    have h1 := deriv_deriv_rpow_mul_div (σ := σ) ht hG_near hG2
    have hexp1 : σ - 2 = lam - 1 := by dsimp only [lam, σ]; field_simp [hp]; ring
    have hexp2 : 2 * σ - 2 = 2 * (σ - 1) := by ring
    rw [hexp1, hexp2] at h1; rw [h1]; ring
  have hC_eval : ∀ {z' : ℝ}, 0 < F (z' / t) → C (u z' t) = C₀ * t * F (z' / t) ^ (1 / lam) := by
    intro z' hzF; dsimp only [C, u]; rw [shiftedPowerConstitutive_apply]
    have hqun : q * ((t ^ lam * F (z' / t) - n) / q) + n = t ^ lam * F (z' / t) := by
      field_simp [hq]; ring
    have htp : (t ^ lam) ^ (p / q) = t := by
      have hexp : lam * (p / q) = 1 := by dsimp only [lam]; field_simp [hp, hq]
      rw [← Real.rpow_mul ht.le, hexp, Real.rpow_one]
    have h1l : p / q = 1 / lam := by dsimp only [lam]; field_simp [hp, hq]
    rw [hqun, Real.mul_rpow (Real.rpow_pos_of_pos ht lam).le hzF.le, htp, h1l]; ring
  have hcomp : ContinuousAt (fun x ↦ F (x / t)) z :=
    ContinuousAt.comp hF1.continuousAt (continuousAt_id.div_const t)
  have hev_pos : ∀ᶠ z' in nhds z, 0 < F (z' / t) := hcomp.eventually (Ioi_mem_nhds hFs)
  have hflux1 :
      (z ^ ν)⁻¹ *
          deriv (fun z' ↦ K₀ * C (u z' t) ^ 2 * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') z =
        t ^ lam * ((K₀ * C₀ ^ 2 / q) * s ^ (-ν) *
            deriv (fun y ↦ y ^ ν * F y ^ (2 / lam) * deriv F y) s) := by
    have hev_eq :
        (fun z' ↦ K₀ * C (u z' t) ^ 2 * z' ^ ν * deriv (fun z'' ↦ u z'' t) z') =ᶠ[nhds z]
          fun z' ↦ ((K₀ * C₀ ^ 2 / q) * t ^ (lam + 1) * t ^ ν) *
            ((z' / t) ^ ν * F (z' / t) ^ (2 / lam) * deriv F (z' / t)) := by
      filter_upwards [Ioi_mem_nhds hz, hev_pos] with z' hz' hzF
      rw [huz z', hC_eval hzF, mul_pow, mul_pow]
      have hfpow : (F (z' / t) ^ (1 / lam)) ^ 2 = F (z' / t) ^ (2 / lam) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hzF.le]; congr 1; ring
      have htnu : t ^ ν * t ^ (-ν) = 1 := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      have ht_comb : t ^ 2 * t ^ (lam - 1) = t ^ (lam + 1) := by
        rw [← Real.rpow_two t, ← Real.rpow_add ht]; congr 1; ring
      rw [hfpow, z_div_t_rpow hz' ht]
      calc K₀ * (C₀ ^ 2 * t ^ 2 * F (z' / t) ^ (2 / lam)) * z' ^ ν *
            (q⁻¹ * t ^ (lam - 1) * deriv F (z' / t))
          = (K₀ * C₀ ^ 2 / q) * (t ^ 2 * t ^ (lam - 1)) * (t ^ ν * t ^ (-ν)) *
              (z' ^ ν * F (z' / t) ^ (2 / lam) * deriv F (z' / t)) := by rw [htnu]; ring
        _ = _ := by rw [ht_comb]; ring
    rw [hev_eq.deriv_eq]
    exact deriv_flux_div_t_core (K₀ * C₀ ^ 2 / q) (lam + 1) lam (2 / lam) ν z t F hz ht (by ring)
  have hflux2 : deriv (fun z' ↦ E₀ * deriv (fun z'' ↦ w z'' t) z') z =
      t ^ (lam - 1) * (E₀ * deriv (deriv G) s) := by
    have hev_eq : (fun z' ↦ E₀ * deriv (fun z'' ↦ w z'' t) z') =
        fun z' ↦ (E₀ * t ^ lam) * deriv G (z' / t) := by ext z'; rw [hwz z']; ring
    rw [hev_eq, deriv_const_mul_uncond', deriv_comp_div_const_uncond (deriv G) t z ht.ne']
    have hts : t ^ lam * t⁻¹ = t ^ (lam - 1) := by
      rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv (t ^ lam) t]
    rw [← hts]; ring
  refine and_congr ?_ ?_
  · rw [hC_eval hFs, hut, hwt, hflux1]
    have hts : t * t ^ (lam - 1) = t ^ lam := by
      rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']
    have hlhs : C₀ * t * F s ^ (1 / lam) * (q⁻¹ * t ^ (lam - 1) * (lam * F s - s * deriv F s)) =
        t ^ lam * ((C₀ / q) * F s ^ (1 / lam) * (lam * F s - s * deriv F s)) := by
      rw [← hts]; ring
    have hrhs : t ^ lam * ((K₀ * C₀ ^ 2 / q) * s ^ (-ν) *
          deriv (fun y ↦ y ^ ν * F y ^ (2 / lam) * deriv F y) s) +
        γ * (t ^ lam * (σ * G s - s * deriv G s)) =
        t ^ lam * ((K₀ * C₀ ^ 2 / q) * s ^ (-ν) *
          deriv (fun y ↦ y ^ ν * F y ^ (2 / lam) * deriv F y) s +
            γ * (σ * G s - s * deriv G s)) := by ring
    rw [hlhs, hrhs]
    exact ⟨mul_left_cancel₀ (Real.rpow_pos_of_pos ht lam).ne', congrArg _⟩
  · rw [hwtt, hflux2, huz z]
    have hlhs : ρ * (t ^ (lam - 1) *
        (σ * (σ - 1) * G s - 2 * (σ - 1) * s * deriv G s + s ^ 2 * deriv (deriv G) s)) =
        t ^ (lam - 1) * (ρ *
          (σ * (σ - 1) * G s - 2 * (σ - 1) * s * deriv G s + s ^ 2 * deriv (deriv G) s)) := by
      ring
    have hrhs : t ^ (lam - 1) * (E₀ * deriv (deriv G) s) +
        β * (q⁻¹ * t ^ (lam - 1) * deriv F s) =
        t ^ (lam - 1) * (E₀ * deriv (deriv G) s + (β / q) * deriv F s) := by ring
    rw [hlhs, hrhs]
    exact ⟨mul_left_cancel₀ (Real.rpow_pos_of_pos ht (lam - 1)).ne', congrArg _⟩

/-- Exact equivalence between `SolvesThermoelastic` for the `X^(3)` similarity ansatz and the
reduced ODE system `RedOdeX3` on `0 < z`, `0 < t`, and `0 < F (z / t)`. -/
theorem solvesThermoelastic_iff_redOdeX3 {C₀ K₀ E₀ ν γ ρ β p q n : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hz : 0 < z) (ht : 0 < t) (hFs : 0 < F (z / t))
    (hF1 : DifferentiableAt ℝ F (z / t)) (hF2 : DifferentiableAt ℝ (deriv F) (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t)) :
    let lam := q / p; let σ := (p + q) / p
    let u := fun z' t' ↦ (t' ^ lam * F (z' / t') - n) / q
    let w := fun z' t' ↦ t' ^ σ * G (z' / t')
    let C := shiftedPowerConstitutive C₀ p q n
    SolvesThermoelastic C (fun u' ↦ K₀ * C u' ^ 2) (fun _ ↦ E₀) ν γ ρ β u w z t ↔
      RedOdeX3 C₀ K₀ E₀ ν γ ρ β p q F G (z / t) := by
  intro lam σ u w C
  have hlin : DifferentiableAt ℝ (fun z' ↦ z' / t) z := differentiableAt_id.div_const t
  have hu_eq : ∀ z' t', u z' t' = (-n / q) + q⁻¹ * (t' ^ lam * F (z' / t')) :=
    fun z' t' ↦ by dsimp only [u]; ring
  have hu_z : DifferentiableAt ℝ (fun z' ↦ u z' t) z := by
    simp_rw [hu_eq]
    exact (differentiableAt_const _).add (((hF1.comp z hlin).const_mul (t ^ lam)).const_mul q⁻¹)
  have hu_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ u z'' t) z') =
        fun z' ↦ q⁻¹ * (t ^ lam * (t⁻¹ * deriv F (z' / t))) := by
      ext z'; simp_rw [hu_eq]
      rw [deriv_const_add_uncond', deriv_const_mul_uncond', deriv_const_mul_uncond',
        deriv_comp_div_const_uncond F t z' ht.ne']
    rw [heq]; exact (((hF2.comp z hlin).const_mul t⁻¹).const_mul (t ^ lam)).const_mul q⁻¹
  have hw_zz : DifferentiableAt ℝ (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') z := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ w z'' t) z') =
        fun z' ↦ t ^ σ * (t⁻¹ * deriv G (z' / t)) := by
      ext z'; dsimp only [w]
      rw [deriv_const_mul_uncond', deriv_comp_div_const_uncond G t z' ht.ne']
    rw [heq]; exact ((hG2.comp z hlin).const_mul t⁻¹).const_mul (t ^ σ)
  have hqun : q * u z t + n ≠ 0 := by
    have : q * u z t + n = t ^ lam * F (z / t) := by dsimp only [u]; field_simp [hq]; ring
    exact (this ▸ mul_pos (Real.rpow_pos_of_pos ht lam) hFs).ne'
  have hK_diff : DifferentiableAt ℝ (fun u' ↦ K₀ * C u' ^ 2) (u z t) :=
    ((hasDerivAt_shiftedPowerConstitutive C₀ p hq n hqun).differentiableAt.pow 2).const_mul K₀
  exact (solvesThermoelasticDiv_iff_solvesThermoelastic hz hK_diff (differentiableAt_const E₀)
    hu_z hu_zz hw_zz).symm.trans
    (solvesThermoelasticDiv_iff_redOdeX3 (n := n) hp hq hz ht hFs hF1 hG_near hG2)

/-- Solutions `(F, G)` of `RedOdeX3` reconstruct exact solutions of `SolvesThermoelasticDiv`
on `0 < z`, `0 < t`, and `0 < F (z / t)`. -/
theorem redOdeX3_implies_solvesThermoelasticDiv {C₀ K₀ E₀ ν γ ρ β p q n : ℝ} {F G : ℝ → ℝ}
    {z t : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hz : 0 < z) (ht : 0 < t) (hFs : 0 < F (z / t))
    (hF1 : DifferentiableAt ℝ F (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t))
    (hode : RedOdeX3 C₀ K₀ E₀ ν γ ρ β p q F G (z / t)) :
    let lam := q / p; let σ := (p + q) / p
    let u := fun z' t' ↦ (t' ^ lam * F (z' / t') - n) / q
    let w := fun z' t' ↦ t' ^ σ * G (z' / t')
    let C := shiftedPowerConstitutive C₀ p q n
    SolvesThermoelasticDiv C (fun u' ↦ K₀ * C u' ^ 2) (fun _ ↦ E₀) ν γ ρ β u w z t :=
  (solvesThermoelasticDiv_iff_redOdeX3 (n := n) hp hq hz ht hFs hF1 hG_near hG2).mpr hode

/-- Solutions `(F, G)` of `RedOdeX3` reconstruct exact solutions of `SolvesThermoelastic`
on `0 < z`, `0 < t`, and `0 < F (z / t)`. -/
theorem redOdeX3_implies_solvesThermoelastic {C₀ K₀ E₀ ν γ ρ β p q n : ℝ} {F G : ℝ → ℝ} {z t : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hz : 0 < z) (ht : 0 < t) (hFs : 0 < F (z / t))
    (hF1 : DifferentiableAt ℝ F (z / t)) (hF2 : DifferentiableAt ℝ (deriv F) (z / t))
    (hG_near : ∀ᶠ y in nhds (z / t), DifferentiableAt ℝ G y)
    (hG2 : DifferentiableAt ℝ (deriv G) (z / t))
    (hode : RedOdeX3 C₀ K₀ E₀ ν γ ρ β p q F G (z / t)) :
    let lam := q / p; let σ := (p + q) / p
    let u := fun z' t' ↦ (t' ^ lam * F (z' / t') - n) / q
    let w := fun z' t' ↦ t' ^ σ * G (z' / t')
    let C := shiftedPowerConstitutive C₀ p q n
    SolvesThermoelastic C (fun u' ↦ K₀ * C u' ^ 2) (fun _ ↦ E₀) ν γ ρ β u w z t :=
  (solvesThermoelastic_iff_redOdeX3 (n := n) hp hq hz ht hFs hF1 hF2 hG_near hG2).mpr hode

end Reduction5

/-! ### 4. Reduction 6: Generator `∂_t + (ε₁ + ε₂ z) ∂_w` -/
section Reduction6

/-- Reduced ODE system for the `∂_t + (ε₁ + ε₂ z) ∂_w` reduction in the constant-elasticity
branch. -/
def RedOdeTwZW (K : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ) (F G : ℝ → ℝ) (z : ℝ) : Prop :=
  (z ^ ν)⁻¹ * deriv (fun z' ↦ K (F z') * z' ^ ν * deriv F z') z + γ * (ε₁ + ε₂ * z) = 0 ∧
  E₀ * deriv (deriv G) z + β * deriv F z = 0

theorem redOdeTwZW_def (K : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwZW K E₀ ν γ β ε₁ ε₂ F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K (F z') * z' ^ ν * deriv F z') z +
        γ * (ε₁ + ε₂ * z) = 0 ∧ E₀ * deriv (deriv G) z + β * deriv F z = 0) := Iff.rfl

theorem redOdeTwZW_iff (K : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwZW K E₀ ν γ β ε₁ ε₂ F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K (F z') * z' ^ ν * deriv F z') z +
        γ * (ε₁ + ε₂ * z) = 0 ∧ E₀ * deriv (deriv G) z + β * deriv F z = 0) := Iff.rfl

/-- Explicit `K = K₀ C²` constitutive subclass specialization of `RedOdeTwZW`. -/
def RedOdeTwZWExp (K₀ : ℝ) (C : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ) (F G : ℝ → ℝ) (z : ℝ) : Prop :=
  (z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * C (F z') ^ 2 * z' ^ ν * deriv F z') z +
      γ * (ε₁ + ε₂ * z) = 0 ∧ E₀ * deriv (deriv G) z + β * deriv F z = 0

theorem redOdeTwZWExp_def (K₀ : ℝ) (C : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * C (F z') ^ 2 * z' ^ ν * deriv F z') z +
        γ * (ε₁ + ε₂ * z) = 0 ∧ E₀ * deriv (deriv G) z + β * deriv F z = 0) := Iff.rfl

theorem redOdeTwZWExp_iff (K₀ : ℝ) (C : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ) (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z ↔
      ((z ^ ν)⁻¹ * deriv (fun z' ↦ K₀ * C (F z') ^ 2 * z' ^ ν * deriv F z') z +
        γ * (ε₁ + ε₂ * z) = 0 ∧ E₀ * deriv (deriv G) z + β * deriv F z = 0) := Iff.rfl

theorem redOdeTwZWExp_iff_redOdeTwZW (K₀ : ℝ) (C : ℝ → ℝ) (E₀ ν γ β ε₁ ε₂ : ℝ)
    (F G : ℝ → ℝ) (z : ℝ) :
    RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z ↔
      RedOdeTwZW (fun u ↦ K₀ * C u ^ 2) E₀ ν γ β ε₁ ε₂ F G z := Iff.rfl

/-- The `∂_t + (ε₁ + ε₂ z) ∂_w` similarity ansatz is invariant under
`vecT + ε₁ • vecW + ε₂ • vecZW`. -/
theorem ansatzTwZW_invariant (ε₁ ε₂ z t : ℝ) (F G : ℝ → ℝ) :
    IsInvariantUnder (fun x ↦ vecT x + ε₁ • vecW x + ε₂ • vecZW x)
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t := by
  rw [isInvariantUnder_iff]
  dsimp only [vecT_apply, vecW_apply, vecZW_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hwt : HasDerivAt (fun t' ↦ (ε₁ + ε₂ * z) * t' + G z) (ε₁ + ε₂ * z) t :=
    (((hasDerivAt_id t).const_mul (ε₁ + ε₂ * z)).add (hasDerivAt_const t (G z))).congr_deriv
      (by ring)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, deriv_const', hwt.deriv]
  constructor <;> ring

private lemma deriv_mul_deriv_twzw {E₀ ε₁ ε₂ t z : ℝ} {G : ℝ → ℝ}
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    deriv (fun z' ↦ E₀ * deriv (fun z'' ↦ (ε₁ + ε₂ * z'') * t + G z'') z') z =
      E₀ * deriv (deriv G) z := by
  have hev : (fun z' ↦ E₀ * deriv (fun z'' ↦ (ε₁ + ε₂ * z'') * t + G z'') z') =ᶠ[nhds z]
      fun z' ↦ E₀ * (ε₂ * t) + E₀ * deriv G z' := by
    filter_upwards [hG_near] with z' hz'
    have hlin : HasDerivAt (fun z'' ↦ (ε₁ + ε₂ * z'') * t) (ε₂ * t) z' :=
      (((hasDerivAt_id z').const_mul ε₂).const_add ε₁).mul_const t |>.congr_deriv (by ring)
    rw [(hlin.fun_add hz'.hasDerivAt).deriv]; ring
  rw [hev.deriv_eq, deriv_const_add_uncond', deriv_const_mul_uncond']

/-- Exact equivalence between `SolvesThermoelasticDiv` for the `∂_t + (ε₁ + ε₂ z) ∂_w` ansatz
and `RedOdeTwZW` for all `(z, t)` (Eq. (88)–(89)). -/
theorem solvesThermoelasticDiv_iff_redOdeTwZW {C K : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    SolvesThermoelasticDiv C K (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      RedOdeTwZW K E₀ ν γ β ε₁ ε₂ F G z := by
  rw [solvesThermoelasticDiv_iff, redOdeTwZW_iff]
  have hwt : deriv (fun t' ↦ (ε₁ + ε₂ * z) * t' + G z) t = ε₁ + ε₂ * z :=
    (((hasDerivAt_id t).const_mul (ε₁ + ε₂ * z)).add (hasDerivAt_const t (G z))).congr_deriv
      (by ring) |>.deriv
  have hwtt : deriv (fun t' ↦ deriv (fun t'' ↦ (ε₁ + ε₂ * z) * t'' + G z) t') t = 0 := by
    have heq : (fun t' ↦ deriv (fun t'' ↦ (ε₁ + ε₂ * z) * t'' + G z) t') = fun _ ↦ ε₁ + ε₂ * z := by
      ext t'; exact (((hasDerivAt_id t').const_mul (ε₁ + ε₂ * z)).add
        (hasDerivAt_const t' (G z))).congr_deriv (by ring) |>.deriv
    rw [heq, deriv_const']
  refine and_congr ?_ ?_
  · rw [deriv_const', mul_zero, hwt, eq_comm]
  · rw [hwtt, mul_zero, deriv_mul_deriv_twzw hG_near, eq_comm]

private lemma solvesThermoelasticDiv_iff_solvesThermoelastic_twzw_core
    {C K : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ} {F G : ℝ → ℝ}
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hdum : SolvesThermoelasticDiv C K (fun _ ↦ 0) ν γ 0 0
        (fun z' _ ↦ F z') (fun _ t' ↦ (ε₁ + ε₂ * z) * t') z t ↔
      SolvesThermoelastic C K (fun _ ↦ 0) ν γ 0 0
        (fun z' _ ↦ F z') (fun _ t' ↦ (ε₁ + ε₂ * z) * t') z t) :
    SolvesThermoelasticDiv C K (fun _ ↦ E₀) ν γ ρ β
        (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β
        (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t := by
  rw [solvesThermoelasticDiv_iff, solvesThermoelastic_iff] at hdum ⊢
  have hwt1 : deriv (fun t' ↦ (ε₁ + ε₂ * z) * t' + G z) t =
      deriv (fun t' ↦ (ε₁ + ε₂ * z) * t') t := by
    have h1 : HasDerivAt (fun t' ↦ (ε₁ + ε₂ * z) * t' + G z) (ε₁ + ε₂ * z) t :=
      (((hasDerivAt_id t).const_mul (ε₁ + ε₂ * z)).fun_add (hasDerivAt_const t (G z))).congr_deriv
        (by ring)
    rw [h1.deriv]; simp
  have hdum2_div : (0 : ℝ) * deriv (fun t' ↦ deriv (fun t'' ↦ (ε₁ + ε₂ * z) * t'') t') t =
      deriv (fun z' ↦ (0 : ℝ) * deriv (fun _ ↦ (ε₁ + ε₂ * z) * t) z') z +
        0 * deriv (fun z' ↦ F z') z := by simp
  have hdum2_exp : (0 : ℝ) * deriv (fun t' ↦ deriv (fun t'' ↦ (ε₁ + ε₂ * z) * t'') t') t =
      0 * deriv (fun z' ↦ deriv (fun _ ↦ (ε₁ + ε₂ * z) * t) z') z +
        deriv (fun _ : ℝ ↦ (0 : ℝ)) (F z) * deriv (fun z' ↦ F z') z *
          deriv (fun _ ↦ (ε₁ + ε₂ * z) * t) z + 0 * deriv (fun z' ↦ F z') z := by simp
  refine and_congr ?_ ?_
  · rw [hwt1]
    exact ⟨fun h ↦ (hdum.mp ⟨h, hdum2_div⟩).1, fun h ↦ (hdum.mpr ⟨h, hdum2_exp⟩).1⟩
  · have hd2 : deriv (fun z' ↦ deriv (fun z'' ↦ (ε₁ + ε₂ * z'') * t + G z'') z') z =
        deriv (deriv G) z := by
      simpa using deriv_mul_deriv_twzw (E₀ := 1) (ε₁ := ε₁) (ε₂ := ε₂) (t := t) hG_near
    rw [deriv_mul_deriv_twzw hG_near]
    simp only [deriv_const', zero_mul, add_zero, hd2]

/-- Exact equivalence between `SolvesThermoelastic` for the `∂_t + (ε₁ + ε₂ z) ∂_w` ansatz and
`RedOdeTwZW` on `0 < z`. -/
theorem solvesThermoelastic_iff_redOdeTwZW {C K : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ} {F G : ℝ → ℝ}
    (hz : 0 < z) (hK : DifferentiableAt ℝ K (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      RedOdeTwZW K E₀ ν γ β ε₁ ε₂ F G z :=
  (solvesThermoelasticDiv_iff_solvesThermoelastic_twzw_core hG_near
    (solvesThermoelasticDiv_iff_solvesThermoelastic hz hK (differentiableAt_const 0)
      hF1 hF2 (by simp))).symm.trans (solvesThermoelasticDiv_iff_redOdeTwZW hG_near)

/-- Planar (`ν = 0`) equivalence between `SolvesThermoelastic` for the `∂_t + (ε₁ + ε₂ z) ∂_w`
ansatz and `RedOdeTwZW` for arbitrary `z : ℝ`. -/
theorem solvesThermoelastic_iff_redOdeTwZW_nu_zero {C K : ℝ → ℝ} {E₀ γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hK : DifferentiableAt ℝ K (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    SolvesThermoelastic C K (fun _ ↦ E₀) 0 γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      RedOdeTwZW K E₀ 0 γ β ε₁ ε₂ F G z :=
  (solvesThermoelasticDiv_iff_solvesThermoelastic_twzw_core hG_near
    (solvesThermoelasticDiv_iff_solvesThermoelastic_nu_zero hK (differentiableAt_const 0)
      hF1 hF2 (by simp))).symm.trans (solvesThermoelasticDiv_iff_redOdeTwZW hG_near)

/-- Subclass `K = K₀ C²` specialization of `solvesThermoelasticDiv_iff_redOdeTwZW`
(Eq. (90)). -/
theorem solvesThermoelasticDiv_iff_redOdeTwZWExp {K₀ : ℝ} {C : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    SolvesThermoelasticDiv C (fun u ↦ K₀ * C u ^ 2) (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z :=
  (solvesThermoelasticDiv_iff_redOdeTwZW hG_near).trans
    (redOdeTwZWExp_iff_redOdeTwZW K₀ C E₀ ν γ β ε₁ ε₂ F G z).symm

/-- Subclass `K = K₀ C²` specialization of `solvesThermoelastic_iff_redOdeTwZW` on `0 < z`. -/
theorem solvesThermoelastic_iff_redOdeTwZWExp {K₀ : ℝ} {C : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hz : 0 < z) (hC : DifferentiableAt ℝ C (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    SolvesThermoelastic C (fun u ↦ K₀ * C u ^ 2) (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z :=
  (solvesThermoelastic_iff_redOdeTwZW hz ((hC.pow 2).const_mul K₀) hF1 hF2 hG_near).trans
    (redOdeTwZWExp_iff_redOdeTwZW K₀ C E₀ ν γ β ε₁ ε₂ F G z).symm

/-- Planar (`ν = 0`) subclass `K = K₀ C²` specialization of `solvesThermoelastic_iff_redOdeTwZW`
for arbitrary `z : ℝ`. -/
theorem solvesThermoelastic_iff_redOdeTwZWExp_nu_zero {K₀ : ℝ} {C : ℝ → ℝ} {E₀ γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hC : DifferentiableAt ℝ C (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z') :
    SolvesThermoelastic C (fun u ↦ K₀ * C u ^ 2) (fun _ ↦ E₀) 0 γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t ↔
      RedOdeTwZWExp K₀ C E₀ 0 γ β ε₁ ε₂ F G z :=
  (solvesThermoelastic_iff_redOdeTwZW_nu_zero ((hC.pow 2).const_mul K₀) hF1 hF2 hG_near).trans
    (redOdeTwZWExp_iff_redOdeTwZW K₀ C E₀ 0 γ β ε₁ ε₂ F G z).symm

/-- Solutions `(F, G)` of `RedOdeTwZW` reconstruct solutions of `SolvesThermoelasticDiv` for
all `(z, t)`. -/
theorem redOdeTwZW_implies_solvesThermoelasticDiv {C K : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hode : RedOdeTwZW K E₀ ν γ β ε₁ ε₂ F G z) :
    SolvesThermoelasticDiv C K (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t :=
  (solvesThermoelasticDiv_iff_redOdeTwZW hG_near).mpr hode

/-- Solutions `(F, G)` of `RedOdeTwZW` reconstruct solutions of `SolvesThermoelastic` on
`0 < z`. -/
theorem redOdeTwZW_implies_solvesThermoelastic {C K : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hz : 0 < z) (hK : DifferentiableAt ℝ K (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hode : RedOdeTwZW K E₀ ν γ β ε₁ ε₂ F G z) :
    SolvesThermoelastic C K (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwZW hz hK hF1 hF2 hG_near).mpr hode

/-- Planar (`ν = 0`) version of `redOdeTwZW_implies_solvesThermoelastic` for arbitrary `z : ℝ`. -/
theorem redOdeTwZW_implies_solvesThermoelastic_nu_zero {C K : ℝ → ℝ} {E₀ γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hK : DifferentiableAt ℝ K (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hode : RedOdeTwZW K E₀ 0 γ β ε₁ ε₂ F G z) :
    SolvesThermoelastic C K (fun _ ↦ E₀) 0 γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwZW_nu_zero hK hF1 hF2 hG_near).mpr hode

/-- Subclass `K = K₀ C²` specialization of `redOdeTwZW_implies_solvesThermoelasticDiv`. -/
theorem redOdeTwZWExp_implies_solvesThermoelasticDiv {K₀ : ℝ} {C : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hode : RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z) :
    SolvesThermoelasticDiv C (fun u ↦ K₀ * C u ^ 2) (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t :=
  (solvesThermoelasticDiv_iff_redOdeTwZWExp hG_near).mpr hode

/-- Subclass `K = K₀ C²` specialization of `redOdeTwZW_implies_solvesThermoelastic` on `0 < z`. -/
theorem redOdeTwZWExp_implies_solvesThermoelastic {K₀ : ℝ} {C : ℝ → ℝ} {E₀ ν γ ρ β ε₁ ε₂ z t : ℝ}
    {F G : ℝ → ℝ} (hz : 0 < z) (hC : DifferentiableAt ℝ C (F z)) (hF1 : DifferentiableAt ℝ F z)
    (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hode : RedOdeTwZWExp K₀ C E₀ ν γ β ε₁ ε₂ F G z) :
    SolvesThermoelastic C (fun u ↦ K₀ * C u ^ 2) (fun _ ↦ E₀) ν γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwZWExp hz hC hF1 hF2 hG_near).mpr hode

/-- Planar (`ν = 0`) subclass `K = K₀ C²` specialization of `redOdeTwZW_implies_solvesThermoelastic`
for arbitrary `z : ℝ`. -/
theorem redOdeTwZWExp_implies_solvesThermoelastic_nu_zero {K₀ : ℝ} {C : ℝ → ℝ}
    {E₀ γ ρ β ε₁ ε₂ z t : ℝ} {F G : ℝ → ℝ} (hC : DifferentiableAt ℝ C (F z))
    (hF1 : DifferentiableAt ℝ F z) (hF2 : DifferentiableAt ℝ (deriv F) z)
    (hG_near : ∀ᶠ z' in nhds z, DifferentiableAt ℝ G z')
    (hode : RedOdeTwZWExp K₀ C E₀ 0 γ β ε₁ ε₂ F G z) :
    SolvesThermoelastic C (fun u ↦ K₀ * C u ^ 2) (fun _ ↦ E₀) 0 γ ρ β
      (fun z' _ ↦ F z') (fun z' t' ↦ (ε₁ + ε₂ * z') * t' + G z') z t :=
  (solvesThermoelastic_iff_redOdeTwZWExp_nu_zero hC hF1 hF2 hG_near).mpr hode

end Reduction6

end Papers.arxiv_2607_02534
