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

public import Papers.arxiv_2607_02534.SymmetryClassification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constitutive Lie Symmetry Cases: Exponential, Power-Law, and Shifted Power-Law

This module formalizes Cases 1–3 of the Lie symmetry classification in Section 2 of Manjit Singh
and Radhika (`arXiv:2607.02534`), proving determining-equation satisfaction and exact finite
one-parameter Lie group invariance for the exponential, power-law, and unified shifted power-law
constitutive classes, together with the concrete counterexample demonstrating the `-η_u E_u` vs
`-η_z E_u` discrepancy in Eq. (5k).

## Main declarations

* `Papers.arxiv_2607_02534.vecX1_solvesDeterminingEqs`,
  `Papers.arxiv_2607_02534.vecX1_flow_deriv`,
  `Papers.arxiv_2607_02534.expGroup_preserves_solvesThermoelastic`: Case 1 (exponential class).
* `Papers.arxiv_2607_02534.vecX2Gen`,
  `Papers.arxiv_2607_02534.vecX2Gen_solvesDeterminingEqs`,
  `Papers.arxiv_2607_02534.vecX2_solvesDeterminingEqs`,
  `Papers.arxiv_2607_02534.powerGenGroup_preserves_solvesThermoelastic`,
  `Papers.arxiv_2607_02534.powerGroup_preserves_solvesThermoelastic`: Case 2 (power-law class
  and the repaired two-parameter power-law family `r = (2q - 4p)/3`).
* `Papers.arxiv_2607_02534.de8_counterexample_solvesThermoelastic`: explicit counterexample
  (`p = 1, q = 5, r = 2`) satisfying the corrected determining equations while violating
  `de8Printed` at `u = 1`.
* `Papers.arxiv_2607_02534.vecX3_solvesDeterminingEqs`,
  `Papers.arxiv_2607_02534.shiftedPowerGroup_preserves_solvesThermoelastic`,
  `Papers.arxiv_2607_02534.vecX3_exp_limit_solvesDeterminingEqs`: Case 3 (unified shifted
  power-law class and its `q = 0` exponential limit).

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 2):
  - Case 1 (Eq. (37)–(46)):
    `vecX1_solvesDeterminingEqs`, `vecX1_flow_deriv`, `expGroup_preserves_solvesThermoelastic`.
  - Case 2 (Eq. (47)–(56)):
    `vecX2_solvesDeterminingEqs`, `powerGroup_preserves_solvesThermoelastic`,
    `vecX2Gen_solvesDeterminingEqs`, `powerGenGroup_preserves_solvesThermoelastic`.
  - Case 3 (Eq. (62)–(68)):
    `vecX3_solvesDeterminingEqs`, `shiftedPowerGroup_preserves_solvesThermoelastic`,
    `vecX3_exp_limit_solvesDeterminingEqs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

/-! ### 1. Case 1: Exponential Constitutive Class -/
section ExponentialClass

/-- Exponential-class generator `vecX1 p q` satisfies the corrected determining equations
`SolvesDeterminingEqs` for `C = C₀ e^{p u}`, `K = K₀ e^{q u}`, `E = E₀ e^{(2q - 4p)/3 · u}`
with `C₀ ≠ 0` and `z ≠ 0`. -/
theorem vecX1_solvesDeterminingEqs (C₀ K₀ E₀ ν γ ρ β p q z t u w : ℝ)
    (hC₀ : C₀ ≠ 0) (hz : z ≠ 0) :
    SolvesDeterminingEqs
      (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ ((2 * q - 4 * p) / 3))
      ν γ ρ β
      (fun z' t' u' w' ↦ vecX1 p q ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX1 p q ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecX1 p q ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX1 p q ![z', t', u', w'] 3) z t u w := by
  let A := (2 * q - p) / 3
  let B := (p + q) / 3
  let r := (2 * q - 4 * p) / 3
  have hK'' : deriv (deriv (expConstitutive K₀ q)) u = K₀ * q * q * Real.exp (q * u) := by
    have heq : deriv (expConstitutive K₀ q) = expConstitutive (K₀ * q) q := by
      ext x; rw [deriv_expConstitutive, expConstitutive_apply]
    rw [heq, deriv_expConstitutive]
  have hE'' : deriv (deriv (expConstitutive E₀ ((2 * q - 4 * p) / 3))) u =
      E₀ * ((2 * q - 4 * p) / 3) * ((2 * q - 4 * p) / 3) *
        Real.exp ((2 * q - 4 * p) / 3 * u) := by
    have heq : deriv (expConstitutive E₀ ((2 * q - 4 * p) / 3)) =
        expConstitutive (E₀ * ((2 * q - 4 * p) / 3)) ((2 * q - 4 * p) / 3) := by
      ext x; rw [deriv_expConstitutive, expConstitutive_apply]
    rw [heq, deriv_expConstitutive]
  rw [solvesDeterminingEqs_iff]
  simp only [vecX1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change
    (pdT (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 ∧
      pdU (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 ∧
      pdW (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0) ∧
    (pdU (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 ∧
      pdW (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 ∧
      pdZ (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0) ∧
    (pdW (fun _ _ _ _ ↦ (1 : ℝ)) z t u w = 0 ∧ pdU (fun _ _ _ w' ↦ p * w') z t u w = 0) ∧
    _
  simp only [pdZ_linear_z, pdZZ_linear_z, pdT_linear_t, pdTT_linear_t,
    pdW_linear_w, pdWW_linear_w, pdWT_linear_w, pdZW_linear_w,
    pdTT_const_w, pdZZ_const_w, pdZU_const_u,
    expConstitutive_apply, deriv_expConstitutive, hK'', hE'']
  have hc1 : pdT (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 := by simp [pdT_apply]
  have hc2 : pdU (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 := by simp [pdU_apply]
  have hc3 : pdW (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 := by simp [pdW_apply]
  have ht1 : pdU (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 := by simp [pdU_apply]
  have ht2 : pdW (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 := by simp [pdW_apply]
  have ht3 : pdZ (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 := by simp [pdZ_apply]
  have hu1 : pdW (fun _ _ _ _ ↦ (1 : ℝ)) z t u w = 0 := by simp [pdW_apply]
  have hw1 : pdU (fun _ _ _ w' ↦ p * w') z t u w = 0 := by simp [pdU_apply]
  have hze : pdZ (fun _ _ _ _ ↦ (1 : ℝ)) z t u w = 0 := by simp [pdZ_apply]
  have hue : pdU (fun _ _ _ _ ↦ (1 : ℝ)) z t u w = 0 := by simp [pdU_apply]
  have hte : pdT (fun _ _ _ _ ↦ (1 : ℝ)) z t u w = 0 := by simp [pdT_apply]
  have hzt : pdT (fun _ _ _ w' ↦ p * w') z t u w = 0 := by simp [pdT_apply]
  have hzw : pdZ (fun _ _ _ w' ↦ p * w') z t u w = 0 := by simp [pdZ_apply]
  have huu : pdU (pdU (fun _ _ _ _ ↦ (1 : ℝ))) z t u w = 0 := by
    rw [pdU_apply]
    have : (fun u' ↦ pdU (fun _ _ _ _ ↦ (1 : ℝ)) z t u' w) = fun _ ↦ 0 := by
      ext; simp [pdU_apply]
    rw [this, deriv_const']
  rw [hc1, hc2, hc3, ht1, ht2, ht3, hu1, hw1, hze, hue, hte, hzt, hzw, huu]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · field_simp [hC₀, Real.exp_ne_zero]; ring
  · field_simp [hC₀, Real.exp_ne_zero]; ring
  · ring
  · field_simp [hC₀, Real.exp_ne_zero]; ring
  · field_simp [hz, hC₀, Real.exp_ne_zero]; ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- Infinitesimal flow check for `vecX1`: differentiating `(e^{A ε} z, e^{B ε} t, u + ε, e^{p ε} w)`
at `ε = 0` yields `vecX1 p q ![z, t, u, w]`. -/
theorem vecX1_flow_deriv (p q z t u w : ℝ) :
    deriv (fun ε ↦ Real.exp ((2 * q - p) / 3 * ε) * z) 0 = vecX1 p q ![z, t, u, w] 0 ∧
    deriv (fun ε ↦ Real.exp ((p + q) / 3 * ε) * t) 0 = vecX1 p q ![z, t, u, w] 1 ∧
    deriv (fun ε ↦ u + ε) 0 = vecX1 p q ![z, t, u, w] 2 ∧
    deriv (fun ε ↦ Real.exp (p * ε) * w) 0 = vecX1 p q ![z, t, u, w] 3 := by
  have hexp_mul : ∀ a c : ℝ, deriv (fun ε ↦ Real.exp (a * ε) * c) 0 = a * c := by
    intro a c
    have hlin : HasDerivAt (fun ε : ℝ ↦ a * ε) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have hexp : HasDerivAt (fun ε ↦ Real.exp (a * ε)) (Real.exp (a * 0) * a) 0 :=
      (Real.hasDerivAt_exp (a * 0)).comp 0 hlin
    rw [(hexp.mul_const c).deriv]
    simp [mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [vecX1_apply] using hexp_mul ((2 * q - p) / 3) z
  · simpa [vecX1_apply] using hexp_mul ((p + q) / 3) t
  · have hadd : HasDerivAt (fun ε : ℝ ↦ u + ε) 1 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) u).add (hasDerivAt_id (0 : ℝ))
      refine h1.congr_deriv ?_; ring
    simp [vecX1_apply]
  · simpa [vecX1_apply] using hexp_mul p w

/-- Exact finite 1-parameter Lie group invariance of the exponential thermoelastic system:
for every `ε : ℝ`, transforming `(u, w)` via `u_ε(z, t) = u(e^{-A ε} z, e^{-B ε} t) + ε` and
`w_ε(z, t) = e^{p ε} w(e^{-A ε} z, e^{-B ε} t)` (with `A = (2q - p)/3`, `B = (p + q)/3`,
`r = (2q - 4p)/3`) maps a solution at `(e^{-A ε} z, e^{-B ε} t)` to a solution at `(z, t)`. -/
theorem expGroup_preserves_solvesThermoelastic
    (C₀ K₀ E₀ ν γ ρ β p q ε z t : ℝ) (u w : ℝ → ℝ → ℝ)
    (hsol : SolvesThermoelastic
      (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ ((2 * q - 4 * p) / 3))
      ν γ ρ β u w
      (Real.exp (-((2 * q - p) / 3) * ε) * z) (Real.exp (-((p + q) / 3) * ε) * t)) :
    SolvesThermoelastic
      (expConstitutive C₀ p) (expConstitutive K₀ q) (expConstitutive E₀ ((2 * q - 4 * p) / 3))
      ν γ ρ β
      (fun z' t' ↦ u (Real.exp (-((2 * q - p) / 3) * ε) * z')
        (Real.exp (-((p + q) / 3) * ε) * t') + ε)
      (fun z' t' ↦ Real.exp (p * ε) * w (Real.exp (-((2 * q - p) / 3) * ε) * z')
        (Real.exp (-((p + q) / 3) * ε) * t'))
      z t := by
  let A := (2 * q - p) / 3
  let B := (p + q) / 3
  let r := (2 * q - 4 * p) / 3
  let az := Real.exp (-A * ε)
  let bt := Real.exp (-B * ε)
  rw [solvesThermoelastic_iff] at hsol ⊢
  rcases hsol with ⟨h1, h2⟩
  have hut : deriv (fun t' ↦ u (az * z) (bt * t') + ε) t =
      bt * deriv (fun s ↦ u (az * z) s) (bt * t) := by
    rw [deriv_add_const_uncond, deriv_comp_mul_left bt (fun s ↦ u (az * z) s) t]; ring
  have huz : deriv (fun z' ↦ u (az * z') (bt * t) + ε) z =
      az * deriv (fun s ↦ u s (bt * t)) (az * z) := by
    rw [deriv_add_const_uncond, deriv_comp_mul_left az (fun s ↦ u s (bt * t)) z]; ring
  have huzz : deriv (fun z' ↦ deriv (fun z'' ↦ u (az * z'') (bt * t) + ε) z') z =
      az ^ 2 * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (bt * t)) z') (az * z) := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ u (az * z'') (bt * t) + ε) z') =
        fun z' ↦ deriv (fun z'' ↦ u (az * z'') (bt * t)) z' := by
      ext z'; exact deriv_add_const_uncond ε _ z'
    rw [heq, deriv_second_comp_const_mul_uncond az (fun z'' ↦ u z'' (bt * t)) z]
  have hwt := deriv_scaled_t (Real.exp (p * ε)) az bt z t w
  have hwtt := deriv_scaled_tt (Real.exp (p * ε)) az bt z t w
  have hwz := deriv_scaled_z (Real.exp (p * ε)) az bt z t w
  have hwzz := deriv_scaled_zz (Real.exp (p * ε)) az bt z t w
  have hexp_mul_eq : ∀ a y : ℝ, Real.exp (a * (y + ε)) = Real.exp (a * ε) * Real.exp (a * y) := by
    intro a y; rw [← Real.exp_add]; congr 1; ring
  have hp_eq : Real.exp (p * ε) * bt = Real.exp ((2 * p - q) / 3 * ε) := by
    dsimp only [bt, B]; rw [← Real.exp_add]; congr 1; ring
  have hq_eq : Real.exp (q * ε) * az ^ 2 = Real.exp ((2 * p - q) / 3 * ε) := by
    dsimp only [az, A]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp_bt2 : Real.exp (p * ε) * bt ^ 2 = Real.exp ((p - 2 * q) / 3 * ε) := by
    dsimp only [bt, B]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hr_az2 : Real.exp (r * ε) * Real.exp (p * ε) * az ^ 2 =
      Real.exp ((p - 2 * q) / 3 * ε) := by
    dsimp only [az, A, r]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hraz : Real.exp (r * ε) * Real.exp (p * ε) * az * az =
      Real.exp ((p - 2 * q) / 3 * ε) := by
    dsimp only [az, A, r]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have haz_sym : az = Real.exp ((p - 2 * q) / 3 * ε) := by
    dsimp only [az, A]; congr 1; ring
  refine ⟨?_, ?_⟩
  · change
      expConstitutive C₀ p (u (az * z) (bt * t) + ε) * deriv (fun t' ↦ u (az * z) (bt * t') + ε) t =
      expConstitutive K₀ q (u (az * z) (bt * t) + ε) *
        deriv (fun z' ↦ deriv (fun z'' ↦ u (az * z'') (bt * t) + ε) z') z +
        deriv (expConstitutive K₀ q) (u (az * z) (bt * t) + ε) *
          (deriv (fun z' ↦ u (az * z') (bt * t) + ε) z) ^ 2 +
        (ν / z) * expConstitutive K₀ q (u (az * z) (bt * t) + ε) *
          deriv (fun z' ↦ u (az * z') (bt * t) + ε) z +
        γ * deriv (fun t' ↦ Real.exp (p * ε) * w (az * z) (bt * t')) t
    rw [hut, huz, huzz, hwt]
    simp only [expConstitutive_apply, deriv_expConstitutive] at h1 ⊢
    rw [hexp_mul_eq p (u (az * z) (bt * t)), hexp_mul_eq q (u (az * z) (bt * t))]
    have hL : C₀ * (Real.exp (p * ε) * Real.exp (p * u (az * z) (bt * t))) *
        (bt * deriv (fun s ↦ u (az * z) s) (bt * t)) =
        Real.exp ((2 * p - q) / 3 * ε) *
          (C₀ * Real.exp (p * u (az * z) (bt * t)) * deriv (fun s ↦ u (az * z) s) (bt * t)) := by
      calc C₀ * (Real.exp (p * ε) * Real.exp (p * u (az * z) (bt * t))) *
            (bt * deriv (fun s ↦ u (az * z) s) (bt * t))
        _ = (Real.exp (p * ε) * bt) *
            (C₀ * Real.exp (p * u (az * z) (bt * t)) * deriv (fun s ↦ u (az * z) s) (bt * t)) := by
          ring
        _ = _ := by rw [hp_eq]
    rw [hL, h1]
    have hnu : ν / (az * z) * (K₀ * Real.exp (q * u (az * z) (bt * t))) *
        deriv (fun z' ↦ u z' (bt * t)) (az * z) * Real.exp ((2 * p - q) / 3 * ε) =
        ν / z * (K₀ * (Real.exp (q * ε) * Real.exp (q * u (az * z) (bt * t)))) *
          (az * deriv (fun s ↦ u s (bt * t)) (az * z)) := by
      have haz_ne : az ≠ 0 := Real.exp_ne_zero _
      calc ν / (az * z) * (K₀ * Real.exp (q * u (az * z) (bt * t))) *
            deriv (fun z' ↦ u z' (bt * t)) (az * z) * Real.exp ((2 * p - q) / 3 * ε)
        _ = (Real.exp ((2 * p - q) / 3 * ε) / az) *
            (ν / z * (K₀ * Real.exp (q * u (az * z) (bt * t))) *
              deriv (fun s ↦ u s (bt * t)) (az * z)) := by
          field_simp [haz_ne]
        _ = (Real.exp (q * ε) * az) *
            (ν / z * (K₀ * Real.exp (q * u (az * z) (bt * t))) *
              deriv (fun s ↦ u s (bt * t)) (az * z)) := by
          congr 1
          have hq_az : Real.exp (q * ε) * az ^ 2 / az = Real.exp ((2 * p - q) / 3 * ε) / az := by
            rw [hq_eq]
          rw [← hq_az, sq]; field_simp [haz_ne]
        _ = _ := by ring
    calc Real.exp ((2 * p - q) / 3 * ε) *
          (K₀ * Real.exp (q * u (az * z) (bt * t)) *
            deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (bt * t)) z') (az * z) +
          K₀ * q * Real.exp (q * u (az * z) (bt * t)) *
            (deriv (fun z' ↦ u z' (bt * t)) (az * z)) ^ 2 +
          ν / (az * z) * (K₀ * Real.exp (q * u (az * z) (bt * t))) *
            deriv (fun z' ↦ u z' (bt * t)) (az * z) +
          γ * deriv (fun t' ↦ w (az * z) t') (bt * t))
      _ = (Real.exp (q * ε) * az ^ 2) *
          (K₀ * Real.exp (q * u (az * z) (bt * t)) *
            deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (bt * t)) z') (az * z) +
          K₀ * q * Real.exp (q * u (az * z) (bt * t)) *
            (deriv (fun s ↦ u s (bt * t)) (az * z)) ^ 2) +
          ν / (az * z) * (K₀ * Real.exp (q * u (az * z) (bt * t))) *
            deriv (fun z' ↦ u z' (bt * t)) (az * z) * Real.exp ((2 * p - q) / 3 * ε) +
          γ * ((Real.exp (p * ε) * bt) * deriv (fun s ↦ w (az * z) s) (bt * t)) := by
        rw [hp_eq, hq_eq]; ring
      _ = _ := by rw [hnu]; ring
  · change
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ Real.exp (p * ε) * w (az * z) (bt * t'')) t') t =
      expConstitutive E₀ r (u (az * z) (bt * t) + ε) *
        deriv (fun z' ↦ deriv (fun z'' ↦ Real.exp (p * ε) * w (az * z'') (bt * t)) z') z +
        deriv (expConstitutive E₀ r) (u (az * z) (bt * t) + ε) *
          deriv (fun z' ↦ u (az * z') (bt * t) + ε) z *
          deriv (fun z' ↦ Real.exp (p * ε) * w (az * z') (bt * t)) z +
        β * deriv (fun z' ↦ u (az * z') (bt * t) + ε) z
    rw [hwtt, hwzz, huz, hwz]
    simp only [expConstitutive_apply, deriv_expConstitutive] at h2 ⊢
    rw [hexp_mul_eq r (u (az * z) (bt * t))]
    have hL : ρ * (Real.exp (p * ε) * bt ^ 2 *
          deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t)) =
        Real.exp ((p - 2 * q) / 3 * ε) *
          (ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t)) := by
      calc ρ * (Real.exp (p * ε) * bt ^ 2 *
            deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t))
        _ = (Real.exp (p * ε) * bt ^ 2) *
            (ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t)) := by ring
        _ = _ := by rw [hp_bt2]
    rw [hL, h2]
    have hR : Real.exp ((p - 2 * q) / 3 * ε) *
          (E₀ * Real.exp (r * u (az * z) (bt * t)) *
            deriv (fun z' ↦ deriv (fun z'' ↦ w z'' (bt * t)) z') (az * z) +
          E₀ * r * Real.exp (r * u (az * z) (bt * t)) *
            deriv (fun z' ↦ u z' (bt * t)) (az * z) *
            deriv (fun z' ↦ w z' (bt * t)) (az * z) +
          β * deriv (fun z' ↦ u z' (bt * t)) (az * z)) =
        (Real.exp (r * ε) * Real.exp (p * ε) * az ^ 2) *
          (E₀ * Real.exp (r * u (az * z) (bt * t)) *
            deriv (fun z' ↦ deriv (fun z'' ↦ w z'' (bt * t)) z') (az * z)) +
          (Real.exp (r * ε) * Real.exp (p * ε) * az * az) *
          (E₀ * r * Real.exp (r * u (az * z) (bt * t)) *
            deriv (fun z' ↦ u z' (bt * t)) (az * z) *
            deriv (fun z' ↦ w z' (bt * t)) (az * z)) +
          az * (β * deriv (fun z' ↦ u z' (bt * t)) (az * z)) := by
      rw [hr_az2, hraz, ← haz_sym]; ring
    rw [hR]; ring

end ExponentialClass

/-! ### 2. Case 2: Power-Law Class and Repaired 2-Parameter Family -/
section PowerLawClass

/-- Generalized power-law generator `A z ∂_z + B t ∂_t + u ∂_u + (p + 1) w ∂_w` covering both
the printed `r = 0` family (`A = B = p`) and the repaired 2-parameter family
(`A = (2q - p)/3`, `B = (p + q)/3`, `r = (2q - 4p)/3`). -/
@[expose] def vecX2Gen (A B p : ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun x ↦ ![A * x 0, B * x 1, x 2, (p + 1) * x 3]

@[simp] theorem vecX2Gen_apply (A B p : ℝ) (x : Fin 4 → ℝ) :
    vecX2Gen A B p x = ![A * x 0, B * x 1, x 2, (p + 1) * x 3] := rfl

@[simp] theorem vecX2Gen_eq_vecX2 (p : ℝ) : vecX2Gen p p p = vecX2 p := by
  ext x i; fin_cases i <;> simp [vecX2Gen_apply, vecX2_apply]

/-- Repaired full 2-parameter power-law determining equations theorem: for arbitrary `(p, q)` and
`r = (2q - 4p)/3`, `A = (2q - p)/3`, `B = (p + q)/3`, the generator `vecX2Gen A B p` satisfies the
true `SolvesDeterminingEqs` on `u > 0` (`z ≠ 0`, `C₀ ≠ 0`) for
`C = C₀ u^p`, `K = K₀ u^q`, `E = E₀ u^r`. -/
theorem vecX2Gen_solvesDeterminingEqs (C₀ K₀ E₀ ν γ ρ β p q z t u w : ℝ)
    (hC₀ : C₀ ≠ 0) (hz : z ≠ 0) (hu : 0 < u) :
    SolvesDeterminingEqs
      (powerConstitutive C₀ p) (powerConstitutive K₀ q) (powerConstitutive E₀ ((2 * q - 4 * p) / 3))
      ν γ ρ β
      (fun z' t' u' w' ↦ vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX2Gen ((2 * q - p) / 3) ((p + q) / 3) p ![z', t', u', w'] 3)
      z t u w := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hu_nhds : ∀ᶠ x in nhds u, x ≠ 0 := isOpen_ne.mem_nhds hu_ne
  have hK'' : deriv (deriv (powerConstitutive K₀ q)) u = K₀ * q * (q - 1) * u ^ (q - 2) := by
    have hev : deriv (powerConstitutive K₀ q) =ᶠ[nhds u]
        fun x ↦ K₀ * q * x ^ (q - 1) := by
      filter_upwards [hu_nhds] with x hx; exact deriv_powerConstitutive K₀ q hx
    rw [hev.deriv_eq,
      show (fun x : ℝ ↦ K₀ * q * x ^ (q - 1)) = powerConstitutive (K₀ * q) (q - 1) from rfl,
      deriv_powerConstitutive (K₀ * q) (q - 1) hu_ne]
    ring_nf
  have hE'' : deriv (deriv (powerConstitutive E₀ ((2 * q - 4 * p) / 3))) u =
      E₀ * ((2 * q - 4 * p) / 3) * (((2 * q - 4 * p) / 3) - 1) *
        u ^ (((2 * q - 4 * p) / 3) - 2) := by
    have hev : deriv (powerConstitutive E₀ ((2 * q - 4 * p) / 3)) =ᶠ[nhds u]
        fun x ↦ E₀ * ((2 * q - 4 * p) / 3) * x ^ (((2 * q - 4 * p) / 3) - 1) := by
      filter_upwards [hu_nhds] with x hx
      exact deriv_powerConstitutive E₀ ((2 * q - 4 * p) / 3) hx
    rw [hev.deriv_eq,
      show (fun x : ℝ ↦ E₀ * ((2 * q - 4 * p) / 3) * x ^ (((2 * q - 4 * p) / 3) - 1)) =
        powerConstitutive (E₀ * ((2 * q - 4 * p) / 3)) (((2 * q - 4 * p) / 3) - 1) from rfl,
      deriv_powerConstitutive _ _ hu_ne]
    ring_nf
  have hupow_ne : u ^ p ≠ 0 := (Real.rpow_pos_of_pos hu p).ne'
  have hup_sub : u * u ^ (p - 1) = u ^ p := by
    rw [Real.rpow_sub hu, Real.rpow_one]; field_simp [hu_ne]
  have huq_sub : u * u ^ (q - 1) = u ^ q := by
    rw [Real.rpow_sub hu, Real.rpow_one]; field_simp [hu_ne]
  have huq_sub2 : u * u ^ (q - 2) = u ^ (q - 1) := by
    rw [Real.rpow_sub hu, Real.rpow_sub hu, Real.rpow_two, Real.rpow_one]; field_simp [hu_ne]
  have hur_sub : u * u ^ (((2 * q - 4 * p) / 3) - 1) = u ^ ((2 * q - 4 * p) / 3) := by
    rw [Real.rpow_sub hu, Real.rpow_one]; field_simp [hu_ne]
  have hur_sub2 : u * u ^ (((2 * q - 4 * p) / 3) - 2) = u ^ (((2 * q - 4 * p) / 3) - 1) := by
    rw [Real.rpow_sub hu, Real.rpow_sub hu, Real.rpow_two, Real.rpow_one]; field_simp [hu_ne]
  rw [solvesDeterminingEqs_iff]
  simp only [vecX2Gen_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change
    (pdT (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 ∧
      pdU (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 ∧
      pdW (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0) ∧
    (pdU (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 ∧
      pdW (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 ∧
      pdZ (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0) ∧
    (pdW (fun _ _ u' _ ↦ u') z t u w = 0 ∧ pdU (fun _ _ _ w' ↦ (p + 1) * w') z t u w = 0) ∧
    _
  simp only [pdZ_linear_z, pdZZ_linear_z, pdT_linear_t, pdTT_linear_t,
    pdW_linear_w, pdWW_linear_w, pdWT_linear_w, pdZW_linear_w,
    pdTT_const_w, pdZZ_const_w, pdZU_const_u,
    powerConstitutive_apply, deriv_powerConstitutive _ _ hu_ne, hK'', hE'']
  have hc1 : pdT (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 := by simp [pdT_apply]
  have hc2 : pdU (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 := by simp [pdU_apply]
  have hc3 : pdW (fun z' _ _ _ ↦ ((2 * q - p) / 3) * z') z t u w = 0 := by simp [pdW_apply]
  have ht1 : pdU (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 := by simp [pdU_apply]
  have ht2 : pdW (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 := by simp [pdW_apply]
  have ht3 : pdZ (fun _ t' _ _ ↦ ((p + q) / 3) * t') z t u w = 0 := by simp [pdZ_apply]
  have hu1 : pdW (fun _ _ u' _ ↦ u') z t u w = 0 := by simp [pdW_apply]
  have hw1 : pdU (fun _ _ _ w' ↦ (p + 1) * w') z t u w = 0 := by simp [pdU_apply]
  have hze : pdZ (fun _ _ u' _ ↦ u') z t u w = 0 := by simp [pdZ_apply]
  have hue : pdU (fun _ _ u' _ ↦ u') z t u w = 1 := by simp [pdU_apply]
  have hte : pdT (fun _ _ u' _ ↦ u') z t u w = 0 := by simp [pdT_apply]
  have hzt : pdT (fun _ _ _ w' ↦ (p + 1) * w') z t u w = 0 := by simp [pdT_apply]
  have hzw : pdZ (fun _ _ _ w' ↦ (p + 1) * w') z t u w = 0 := by simp [pdZ_apply]
  have huu : pdU (pdU (fun _ _ u' _ ↦ u')) z t u w = 0 := by
    rw [pdU_apply]
    have : (fun u' : ℝ ↦ pdU (fun _ _ x _ ↦ x) z t u' w) = fun _ ↦ 1 := by
      ext; simp [pdU_apply]
    rw [this, deriv_const']
  have hzz_u : pdZ (pdZ (fun _ _ u' _ ↦ u')) z t u w = 0 := by
    rw [pdZ_apply]
    have : (fun z' : ℝ ↦ pdZ (fun _ _ x _ ↦ x) z' t u w) = fun _ ↦ 0 := by
      ext; simp [pdZ_apply]
    rw [this, deriv_const']
  rw [hc1, hc2, hc3, ht1, ht2, ht3, hu1, hw1, hze, hue, hte, hzt, hzw, huu, hzz_u]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · calc u * (C₀ * p * u ^ (p - 1)) / (C₀ * u ^ p) - (p + 1) + 1
      _ = (C₀ * p * (u * u ^ (p - 1))) / (C₀ * u ^ p) - p := by ring
      _ = (C₀ * p * u ^ p) / (C₀ * u ^ p) - p := by rw [hup_sub]
      _ = 0 := by field_simp [hC₀, hupow_ne]; ring
  · calc K₀ * u ^ q * u * (C₀ * p * u ^ (p - 1)) / (C₀ * u ^ p) +
          2 * (K₀ * u ^ q) * ((2 * q - p) / 3) - ((p + q) / 3) * (K₀ * u ^ q) -
          u * (K₀ * q * u ^ (q - 1))
      _ = K₀ * u ^ q * (C₀ * p * (u * u ^ (p - 1))) / (C₀ * u ^ p) +
          (2 * ((2 * q - p) / 3) - (p + q) / 3) * K₀ * u ^ q - K₀ * q * (u * u ^ (q - 1)) := by
        ring
      _ = K₀ * u ^ q * (C₀ * p * u ^ p) / (C₀ * u ^ p) +
          (2 * ((2 * q - p) / 3) - (p + q) / 3 - q) * K₀ * u ^ q := by
        rw [hup_sub, huq_sub]; ring
      _ = 0 := by field_simp [hC₀, hupow_ne]; ring
  · ring
  · calc u * (C₀ * p * u ^ (p - 1)) * (K₀ * q * u ^ (q - 1)) / (C₀ * u ^ p) -
          K₀ * q * u ^ (q - 1) * 1 + 2 * (K₀ * q * u ^ (q - 1)) * ((2 * q - p) / 3) -
          ((p + q) / 3) * (K₀ * q * u ^ (q - 1)) - 0 * (K₀ * u ^ q) -
          u * (K₀ * q * (q - 1) * u ^ (q - 2))
      _ = K₀ * q * u ^ (q - 1) * (C₀ * p * (u * u ^ (p - 1))) / (C₀ * u ^ p) +
          (2 * ((2 * q - p) / 3) - (p + q) / 3 - 1) * K₀ * q * u ^ (q - 1) -
          K₀ * q * (q - 1) * (u * u ^ (q - 2)) := by ring
      _ = K₀ * q * u ^ (q - 1) * (C₀ * p * u ^ p) / (C₀ * u ^ p) +
          (2 * ((2 * q - p) / 3) - (p + q) / 3 - 1 - (q - 1)) * K₀ * q * u ^ (q - 1) := by
        rw [hup_sub, huq_sub2]; ring
      _ = 0 := by field_simp [hC₀, hupow_ne]; ring
  · calc K₀ * u ^ q * ((2 * q - p) / 3) * ν / z +
          ((2 * q - p) / 3) * z * ν * (K₀ * u ^ q) / z ^ 2 -
          K₀ * u ^ q * ((p + q) / 3) * ν / z - u * (K₀ * q * u ^ (q - 1)) * ν / z -
          2 * (K₀ * u ^ q) * 0 + K₀ * u ^ q * 0 - 2 * 0 * (K₀ * q * u ^ (q - 1)) +
          K₀ * u ^ q * u * (C₀ * p * u ^ (p - 1)) * ν / (z * (C₀ * u ^ p))
      _ = (2 * ((2 * q - p) / 3) - (p + q) / 3) * (K₀ * u ^ q * ν / z) -
          (K₀ * q * (u * u ^ (q - 1)) * ν / z) +
          K₀ * u ^ q * (C₀ * p * (u * u ^ (p - 1))) * ν / (z * (C₀ * u ^ p)) := by
        field_simp [hz]; ring
      _ = ((2 * ((2 * q - p) / 3) - (p + q) / 3 - q) * K₀ * u ^ q * ν / z) +
          K₀ * u ^ q * (C₀ * p * u ^ p) * ν / (z * (C₀ * u ^ p)) := by
        rw [hup_sub, huq_sub]; field_simp [hz]
      _ = 0 := by field_simp [hz, hC₀, hupow_ne]; ring
  · ring
  · ring
  · calc 2 * (E₀ * u ^ ((2 * q - 4 * p) / 3)) * ((2 * q - p) / 3) -
          2 * (E₀ * u ^ ((2 * q - 4 * p) / 3)) * ((p + q) / 3) -
          u * (E₀ * ((2 * q - 4 * p) / 3) * u ^ ((2 * q - 4 * p) / 3 - 1))
      _ = (2 * ((2 * q - p) / 3) - 2 * ((p + q) / 3)) * E₀ * u ^ ((2 * q - 4 * p) / 3) -
          E₀ * ((2 * q - 4 * p) / 3) * (u * u ^ (((2 * q - 4 * p) / 3) - 1)) := by ring
      _ = (2 * ((2 * q - p) / 3) - 2 * ((p + q) / 3) - (2 * q - 4 * p) / 3) * E₀ *
          u ^ ((2 * q - 4 * p) / 3) := by rw [hur_sub]; ring
      _ = 0 := by ring
  · ring
  · calc 2 * (E₀ * ((2 * q - 4 * p) / 3) * u ^ ((2 * q - 4 * p) / 3 - 1)) * ((2 * q - p) / 3) -
          u * (E₀ * ((2 * q - 4 * p) / 3) * ((2 * q - 4 * p) / 3 - 1) *
            u ^ ((2 * q - 4 * p) / 3 - 2)) -
          1 * (E₀ * ((2 * q - 4 * p) / 3) * u ^ ((2 * q - 4 * p) / 3 - 1)) -
          2 * (E₀ * ((2 * q - 4 * p) / 3) * u ^ ((2 * q - 4 * p) / 3 - 1)) * ((p + q) / 3)
      _ = (2 * ((2 * q - p) / 3) - 2 * ((p + q) / 3) - 1) * E₀ * ((2 * q - 4 * p) / 3) *
            u ^ ((2 * q - 4 * p) / 3 - 1) -
          E₀ * ((2 * q - 4 * p) / 3) * ((2 * q - 4 * p) / 3 - 1) *
            (u * u ^ (((2 * q - 4 * p) / 3) - 2)) := by ring
      _ = (2 * ((2 * q - p) / 3) - 2 * ((p + q) / 3) - (2 * q - 4 * p) / 3) *
            E₀ * ((2 * q - 4 * p) / 3) * u ^ ((2 * q - 4 * p) / 3 - 1) := by
        rw [hur_sub2]; ring
      _ = 0 := by ring
  · ring

/-- Case 2 (`r = 0`, `q = 2p`) specialization: `vecX2 p` satisfies `SolvesDeterminingEqs` for
`C = C₀ u^p`, `K = K₀ u^{2p}`, `E = E₀` on `u > 0` (`z ≠ 0`, `C₀ ≠ 0`). -/
theorem vecX2_solvesDeterminingEqs (C₀ K₀ E₀ ν γ ρ β p z t u w : ℝ)
    (hC₀ : C₀ ≠ 0) (hz : z ≠ 0) (hu : 0 < u) :
    SolvesDeterminingEqs
      (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀)
      ν γ ρ β
      (fun z' t' u' w' ↦ vecX2 p ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX2 p ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecX2 p ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX2 p ![z', t', u', w'] 3)
      z t u w := by
  have hgen := vecX2Gen_solvesDeterminingEqs C₀ K₀ E₀ ν γ ρ β p (2 * p) z t u w hC₀ hz hu
  have hArith1 : (2 * (2 * p) - p) / 3 = p := by ring
  have hArith2 : (p + 2 * p) / 3 = p := by ring
  have hArith3 : (2 * (2 * p) - 4 * p) / 3 = 0 := by ring
  have hE : powerConstitutive E₀ 0 = fun _ ↦ E₀ := by
    ext x; simp [powerConstitutive_apply]
  rw [hArith1, hArith2, hArith3, vecX2Gen_eq_vecX2, hE] at hgen
  exact hgen

/-- Concrete compiling counterexample to printed Eq. (5k) and Case 2 `r = 0`:
taking `p = 1`, `q = 5`, `r = 2` (`C(u) = C₀ u`, `K(u) = K₀ u^5`, `E(u) = E₀ u^2`, with
`C₀, E₀ ≠ 0`), the scaling symmetry `(z, t, u, w) ↦ (e^{3ε} z, e^{2ε} t, e^ε u, e^{2ε} w)`
satisfies the corrected determining equations `SolvesDeterminingEqs` everywhere on `u > 0`, `z ≠ 0`,
yet violates the printed Eq. (5k) (`de8Printed`) at `u = 1`. -/
theorem de8_counterexample_solvesThermoelastic (C₀ K₀ E₀ ν γ ρ β z t w : ℝ)
    (hC₀ : C₀ ≠ 0) (hE₀ : E₀ ≠ 0) (hz : z ≠ 0) :
    SolvesDeterminingEqs
      (powerConstitutive C₀ 1) (powerConstitutive K₀ 5) (powerConstitutive E₀ 2)
      ν γ ρ β
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 3)
      z t 1 w ∧
    ¬ de8Printed (powerConstitutive E₀ 2)
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX2Gen 3 2 1 ![z', t', u', w'] 3)
      z t 1 w := by
  have hgen := vecX2Gen_solvesDeterminingEqs C₀ K₀ E₀ ν γ ρ β 1 5 z t 1 w hC₀ hz zero_lt_one
  have h1 : (2 * (5 : ℝ) - 1) / 3 = 3 := by norm_num
  have h2 : ((1 : ℝ) + 5) / 3 = 2 := by norm_num
  have h3 : (2 * (5 : ℝ) - 4 * 1) / 3 = 2 := by norm_num
  rw [h1, h2, h3] at hgen
  refine ⟨hgen, ?_⟩
  rw [de8Printed_iff]
  simp only [vecX2Gen_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hzz : pdZ (pdZ (fun z' _ _ _ ↦ 3 * z')) z t 1 w = 0 := pdZZ_linear_z 3 z t 1 w
  have hzw : pdZ (pdW (fun _ _ _ w' ↦ (1 + 1) * w')) z t 1 w = 0 := pdZW_linear_w (1 + 1) z t 1 w
  have hηu : pdU (fun _ _ u' _ ↦ u') z t 1 w = 1 := by simp [pdU_apply]
  have hEu : deriv (powerConstitutive E₀ 2) 1 = 2 * E₀ := by
    rw [deriv_powerConstitutive E₀ 2 one_ne_zero]; norm_num; ring
  rw [hzz, hzw, hηu, hEu]
  intro hzero
  have hE₀' : 2 * E₀ = 0 := by linarith
  exact hE₀ (by linarith)

/-- Exact finite 1-parameter Lie group invariance of the generalized 2-parameter power-law system:
for any `(p, q)` with `r = (2q - 4p)/3`, `A = (2q - p)/3`, `B = (p + q)/3`, transforming `(u, w)`
via `u_ε(z, t) = e^ε u(e^{-A ε} z, e^{-B ε} t)` and
`w_ε(z, t) = e^{(p + 1) ε} w(e^{-A ε} z, e^{-B ε} t)` preserves `SolvesThermoelastic` whenever
`u(e^{-A ε} z, e^{-B ε} t) > 0`. -/
theorem powerGenGroup_preserves_solvesThermoelastic
    (C₀ K₀ E₀ ν γ ρ β p q ε z t : ℝ) (u w : ℝ → ℝ → ℝ)
    (hu_pos : 0 < u (Real.exp (-((2 * q - p) / 3) * ε) * z)
      (Real.exp (-((p + q) / 3) * ε) * t))
    (hsol : SolvesThermoelastic
      (powerConstitutive C₀ p) (powerConstitutive K₀ q) (powerConstitutive E₀ ((2 * q - 4 * p) / 3))
      ν γ ρ β u w
      (Real.exp (-((2 * q - p) / 3) * ε) * z) (Real.exp (-((p + q) / 3) * ε) * t)) :
    SolvesThermoelastic
      (powerConstitutive C₀ p) (powerConstitutive K₀ q) (powerConstitutive E₀ ((2 * q - 4 * p) / 3))
      ν γ ρ β
      (fun z' t' ↦ Real.exp ε * u (Real.exp (-((2 * q - p) / 3) * ε) * z')
        (Real.exp (-((p + q) / 3) * ε) * t'))
      (fun z' t' ↦ Real.exp ((p + 1) * ε) * w (Real.exp (-((2 * q - p) / 3) * ε) * z')
        (Real.exp (-((p + q) / 3) * ε) * t'))
      z t := by
  let A := (2 * q - p) / 3
  let B := (p + q) / 3
  let r := (2 * q - 4 * p) / 3
  let az := Real.exp (-A * ε)
  let bt := Real.exp (-B * ε)
  let u₀ := u (az * z) (bt * t)
  have hu₀_pos : 0 < u₀ := hu_pos
  have hu₀_ne : u₀ ≠ 0 := hu₀_pos.ne'
  have hscaled_pos : 0 < Real.exp ε * u₀ := mul_pos (Real.exp_pos ε) hu₀_pos
  have hscaled_ne : Real.exp ε * u₀ ≠ 0 := hscaled_pos.ne'
  have hrpow_mul : ∀ a : ℝ, (Real.exp ε * u₀) ^ a = Real.exp (a * ε) * u₀ ^ a := by
    intro a; rw [Real.mul_rpow (Real.exp_pos ε).le hu₀_pos.le, ← Real.exp_mul, mul_comm ε a]
  rw [solvesThermoelastic_iff] at hsol ⊢
  rcases hsol with ⟨h1, h2⟩
  have hut := deriv_scaled_t (Real.exp ε) az bt z t u
  have huz := deriv_scaled_z (Real.exp ε) az bt z t u
  have huzz := deriv_scaled_zz (Real.exp ε) az bt z t u
  have hwt := deriv_scaled_t (Real.exp ((p + 1) * ε)) az bt z t w
  have hwtt := deriv_scaled_tt (Real.exp ((p + 1) * ε)) az bt z t w
  have hwz := deriv_scaled_z (Real.exp ((p + 1) * ε)) az bt z t w
  have hwzz := deriv_scaled_zz (Real.exp ((p + 1) * ε)) az bt z t w
  have hp_bt : Real.exp (p * ε) * Real.exp ε * bt = Real.exp ((2 * p + 3 - q) / 3 * ε) := by
    dsimp only [bt, B]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hq_az2 : Real.exp (q * ε) * Real.exp ε * az ^ 2 =
      Real.exp ((2 * p + 3 - q) / 3 * ε) := by
    dsimp only [az, A]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hqm1_az2 : Real.exp ((q - 1) * ε) * (Real.exp ε * az) ^ 2 =
      Real.exp ((2 * p + 3 - q) / 3 * ε) := by
    dsimp only [az, A]
    rw [mul_pow, ← Real.exp_nat_mul, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hwt_scale : Real.exp ((p + 1) * ε) * bt = Real.exp ((2 * p + 3 - q) / 3 * ε) := by
    dsimp only [bt, B]; rw [← Real.exp_add]; congr 1; ring
  have hp1_bt2 : Real.exp ((p + 1) * ε) * bt ^ 2 = Real.exp ((p + 3 - 2 * q) / 3 * ε) := by
    dsimp only [bt, B]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hr_az2 : Real.exp (r * ε) * Real.exp ((p + 1) * ε) * az ^ 2 =
      Real.exp ((p + 3 - 2 * q) / 3 * ε) := by
    dsimp only [az, A, r]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hrm1_az2 : Real.exp ((r - 1) * ε) * (Real.exp ε * az) * (Real.exp ((p + 1) * ε) * az) =
      Real.exp ((p + 3 - 2 * q) / 3 * ε) := by
    dsimp only [az, A, r]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hβ_az : Real.exp ε * az = Real.exp ((p + 3 - 2 * q) / 3 * ε) := by
    dsimp only [az, A]; rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · change
      powerConstitutive C₀ p (Real.exp ε * u₀) *
        deriv (fun t' ↦ Real.exp ε * u (az * z) (bt * t')) t =
      powerConstitutive K₀ q (Real.exp ε * u₀) *
        deriv (fun z' ↦ deriv (fun z'' ↦ Real.exp ε * u (az * z'') (bt * t)) z') z +
        deriv (powerConstitutive K₀ q) (Real.exp ε * u₀) *
          (deriv (fun z' ↦ Real.exp ε * u (az * z') (bt * t)) z) ^ 2 +
        (ν / z) * powerConstitutive K₀ q (Real.exp ε * u₀) *
          deriv (fun z' ↦ Real.exp ε * u (az * z') (bt * t)) z +
        γ * deriv (fun t' ↦ Real.exp ((p + 1) * ε) * w (az * z) (bt * t')) t
    rw [hut, huz, huzz, hwt]
    simp only [powerConstitutive_apply, deriv_powerConstitutive _ _ hscaled_ne]
    simp only [powerConstitutive_apply] at h1
    rw [deriv_powerConstitutive _ _ hu₀_ne] at h1
    rw [hrpow_mul p, hrpow_mul q, hrpow_mul (q - 1)]
    have hL : C₀ * (Real.exp (p * ε) * u₀ ^ p) *
        (Real.exp ε * bt * deriv (fun s ↦ u (az * z) s) (bt * t)) =
        Real.exp ((2 * p + 3 - q) / 3 * ε) *
          (C₀ * u₀ ^ p * deriv (fun s ↦ u (az * z) s) (bt * t)) := by
      calc C₀ * (Real.exp (p * ε) * u₀ ^ p) *
            (Real.exp ε * bt * deriv (fun s ↦ u (az * z) s) (bt * t))
        _ = (Real.exp (p * ε) * Real.exp ε * bt) *
            (C₀ * u₀ ^ p * deriv (fun s ↦ u (az * z) s) (bt * t)) := by ring
        _ = _ := by rw [hp_bt]
    rw [hL, h1]
    have hnu : Real.exp ((2 * p + 3 - q) / 3 * ε) *
        (ν / (az * z) * (K₀ * u₀ ^ q) * deriv (fun z' ↦ u z' (bt * t)) (az * z)) =
        ν / z * (K₀ * (Real.exp (q * ε) * u₀ ^ q)) *
          (Real.exp ε * az * deriv (fun s ↦ u s (bt * t)) (az * z)) := by
      have haz_ne : az ≠ 0 := Real.exp_ne_zero _
      calc Real.exp ((2 * p + 3 - q) / 3 * ε) *
            (ν / (az * z) * (K₀ * u₀ ^ q) * deriv (fun z' ↦ u z' (bt * t)) (az * z))
        _ = (Real.exp ((2 * p + 3 - q) / 3 * ε) / az) *
            (ν / z * (K₀ * u₀ ^ q) * deriv (fun s ↦ u s (bt * t)) (az * z)) := by
          field_simp [haz_ne]
        _ = (Real.exp (q * ε) * Real.exp ε * az) *
            (ν / z * (K₀ * u₀ ^ q) * deriv (fun s ↦ u s (bt * t)) (az * z)) := by
          congr 1
          have hq_az : Real.exp (q * ε) * Real.exp ε * az ^ 2 / az =
              Real.exp ((2 * p + 3 - q) / 3 * ε) / az := by rw [hq_az2]
          rw [← hq_az, sq]; field_simp [haz_ne]
        _ = _ := by ring
    have hR : Real.exp ((2 * p + 3 - q) / 3 * ε) *
          (K₀ * u₀ ^ q * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (bt * t)) z') (az * z) +
          K₀ * q * u₀ ^ (q - 1) * (deriv (fun z' ↦ u z' (bt * t)) (az * z)) ^ 2 +
          ν / (az * z) * (K₀ * u₀ ^ q) * deriv (fun z' ↦ u z' (bt * t)) (az * z) +
          γ * deriv (fun t' ↦ w (az * z) t') (bt * t)) =
        (Real.exp (q * ε) * Real.exp ε * az ^ 2) *
          (K₀ * u₀ ^ q * deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (bt * t)) z') (az * z)) +
          (Real.exp ((q - 1) * ε) * (Real.exp ε * az) ^ 2) *
          (K₀ * q * u₀ ^ (q - 1) * (deriv (fun s ↦ u s (bt * t)) (az * z)) ^ 2) +
          Real.exp ((2 * p + 3 - q) / 3 * ε) *
            (ν / (az * z) * (K₀ * u₀ ^ q) * deriv (fun z' ↦ u z' (bt * t)) (az * z)) +
          γ * ((Real.exp ((p + 1) * ε) * bt) * deriv (fun s ↦ w (az * z) s) (bt * t)) := by
      rw [hq_az2, hqm1_az2, hwt_scale]; ring
    rw [hR, hnu]; ring
  · change
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ Real.exp ((p + 1) * ε) * w (az * z) (bt * t'')) t') t =
      powerConstitutive E₀ r (Real.exp ε * u₀) *
        deriv (fun z' ↦ deriv (fun z'' ↦ Real.exp ((p + 1) * ε) * w (az * z'') (bt * t)) z') z +
        deriv (powerConstitutive E₀ r) (Real.exp ε * u₀) *
          deriv (fun z' ↦ Real.exp ε * u (az * z') (bt * t)) z *
          deriv (fun z' ↦ Real.exp ((p + 1) * ε) * w (az * z') (bt * t)) z +
        β * deriv (fun z' ↦ Real.exp ε * u (az * z') (bt * t)) z
    rw [hwtt, hwzz, huz, hwz]
    simp only [powerConstitutive_apply, deriv_powerConstitutive _ _ hscaled_ne]
    simp only [powerConstitutive_apply] at h2
    rw [deriv_powerConstitutive _ _ hu₀_ne] at h2
    rw [hrpow_mul r, hrpow_mul (r - 1)]
    have hL : ρ * (Real.exp ((p + 1) * ε) * bt ^ 2 *
          deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t)) =
        Real.exp ((p + 3 - 2 * q) / 3 * ε) *
          (ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t)) := by
      calc ρ * (Real.exp ((p + 1) * ε) * bt ^ 2 *
            deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t))
        _ = (Real.exp ((p + 1) * ε) * bt ^ 2) *
            (ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (bt * t)) := by ring
        _ = _ := by rw [hp1_bt2]
    rw [hL, h2]
    have hR : Real.exp ((p + 3 - 2 * q) / 3 * ε) *
          (E₀ * u₀ ^ r * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' (bt * t)) z') (az * z) +
          E₀ * r * u₀ ^ (r - 1) * deriv (fun z' ↦ u z' (bt * t)) (az * z) *
            deriv (fun z' ↦ w z' (bt * t)) (az * z) +
          β * deriv (fun z' ↦ u z' (bt * t)) (az * z)) =
        (Real.exp (r * ε) * Real.exp ((p + 1) * ε) * az ^ 2) *
          (E₀ * u₀ ^ r * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' (bt * t)) z') (az * z)) +
          (Real.exp ((r - 1) * ε) * (Real.exp ε * az) * (Real.exp ((p + 1) * ε) * az)) *
          (E₀ * r * u₀ ^ (r - 1) * deriv (fun z' ↦ u z' (bt * t)) (az * z) *
            deriv (fun z' ↦ w z' (bt * t)) (az * z)) +
          (Real.exp ε * az) * (β * deriv (fun z' ↦ u z' (bt * t)) (az * z)) := by
      rw [hr_az2, hrm1_az2, hβ_az]; ring
    rw [hR]; ring

/-- Exact finite 1-parameter Lie group invariance for Case 2 (`vecX2 p`, `q = 2p`, `E(u) = E₀`):
`u_ε(z, t) = e^ε u(e^{-p ε} z, e^{-p ε} t)`, `w_ε(z, t) = e^{(p + 1) ε} w(e^{-p ε} z, e^{-p ε} t)`
preserves `SolvesThermoelastic (powerConstitutive C₀ p) (powerConstitutive K₀ (2*p)) (fun _ ↦ E₀)`
on `u > 0`. -/
theorem powerGroup_preserves_solvesThermoelastic
    (C₀ K₀ E₀ ν γ ρ β p ε z t : ℝ) (u w : ℝ → ℝ → ℝ)
    (hu_pos : 0 < u (Real.exp (-p * ε) * z) (Real.exp (-p * ε) * t))
    (hsol : SolvesThermoelastic
      (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀)
      ν γ ρ β u w (Real.exp (-p * ε) * z) (Real.exp (-p * ε) * t)) :
    SolvesThermoelastic
      (powerConstitutive C₀ p) (powerConstitutive K₀ (2 * p)) (fun _ ↦ E₀)
      ν γ ρ β
      (fun z' t' ↦ Real.exp ε * u (Real.exp (-p * ε) * z') (Real.exp (-p * ε) * t'))
      (fun z' t' ↦ Real.exp ((p + 1) * ε) * w (Real.exp (-p * ε) * z') (Real.exp (-p * ε) * t'))
      z t := by
  have hA : (2 * (2 * p) - p) / 3 = p := by ring
  have hB : (p + 2 * p) / 3 = p := by ring
  have hr : (2 * (2 * p) - 4 * p) / 3 = 0 := by ring
  have hE : powerConstitutive E₀ 0 = fun _ ↦ E₀ := by
    ext x; simp [powerConstitutive_apply]
  have hgen := powerGenGroup_preserves_solvesThermoelastic C₀ K₀ E₀ ν γ ρ β p (2 * p) ε z t u w
  rw [hA, hB, hr, hE] at hgen
  exact hgen hu_pos hsol

end PowerLawClass

/-! ### 3. Case 3: Unified Shifted Power-Law Class and Exponential Limit -/
section ShiftedPowerLawClass

private lemma deriv_shiftedPower_sq {C₀ K₀ p q n : ℝ} (hq : q ≠ 0)
    {x : ℝ} (hx : 0 < q * x + n) :
    deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2) x =
      2 * K₀ * C₀ ^ 2 * p * (q * x + n) ^ (2 * p / q - 1) := by
  have hC_hd := hasDerivAt_shiftedPowerConstitutive C₀ p hq n hx.ne'
  have hsq : HasDerivAt (fun u' ↦ (shiftedPowerConstitutive C₀ p q n u') ^ 2)
      ((2 : ℕ) * shiftedPowerConstitutive C₀ p q n x ^ (2 - 1) *
        (C₀ * p * (q * x + n) ^ (p / q - 1))) x :=
    hC_hd.pow 2
  have hK_hd := hsq.const_mul K₀
  rw [hK_hd.deriv, shiftedPowerConstitutive_apply]
  have hexp_add : (q * x + n) ^ (p / q) * (q * x + n) ^ (p / q - 1) =
      (q * x + n) ^ (2 * p / q - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  norm_num
  calc K₀ * (2 * (C₀ * (q * x + n) ^ (p / q)) * (C₀ * p * (q * x + n) ^ (p / q - 1)))
    _ = 2 * K₀ * C₀ ^ 2 * p * ((q * x + n) ^ (p / q) * (q * x + n) ^ (p / q - 1)) := by ring
    _ = _ := by rw [hexp_add]

/-- Unified shifted power-law generator `vecX3 p q n` satisfies `SolvesDeterminingEqs` for
`C = C₀ (q u + n)^{p/q}`, `K = K₀ C(u)²`, `E = E₀` on `q u + n > 0` (`q ≠ 0`, `C₀ ≠ 0`,
`z ≠ 0`). -/
theorem vecX3_solvesDeterminingEqs (C₀ K₀ E₀ ν γ ρ β p q n z t u w : ℝ)
    (hC₀ : C₀ ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) (hqun : 0 < q * u + n) :
    SolvesDeterminingEqs
      (shiftedPowerConstitutive C₀ p q n)
      (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2)
      (fun _ ↦ E₀)
      ν γ ρ β
      (fun z' t' u' w' ↦ vecX3 p q n ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX3 p q n ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecX3 p q n ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX3 p q n ![z', t', u', w'] 3)
      z t u w := by
  have hs_ne : q * u + n ≠ 0 := hqun.ne'
  have hs_nhds : ∀ᶠ x in nhds u, 0 < q * x + n := by
    have hcont : Continuous (fun x : ℝ ↦ q * x + n) :=
      (continuous_const.mul continuous_id).add continuous_const
    exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hqun)
  have hC_pow_ne : (q * u + n) ^ (p / q) ≠ 0 := (Real.rpow_pos_of_pos hqun _).ne'
  have hK' : deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2) u =
      2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1) :=
    deriv_shiftedPower_sq hq hqun
  have hK'' : deriv (deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2)) u =
      2 * K₀ * C₀ ^ 2 * p * (2 * p - q) * (q * u + n) ^ (2 * p / q - 2) := by
    have hev : deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2) =ᶠ[nhds u]
        fun x ↦ 2 * K₀ * C₀ ^ 2 * p * (q * x + n) ^ (2 * p / q - 1) := by
      filter_upwards [hs_nhds] with x hx; exact deriv_shiftedPower_sq hq hx
    have hlin : HasDerivAt (fun x : ℝ ↦ q * x + n) q u := by
      have h1 := ((hasDerivAt_id u).const_mul q).add (hasDerivAt_const u n)
      refine h1.congr_deriv ?_; ring
    have hrp : HasDerivAt (fun x ↦ (q * x + n) ^ (2 * p / q - 1))
        ((2 * p / q - 1) * (q * u + n) ^ (2 * p / q - 1 - 1) * q) u :=
      HasDerivAt.comp u (Real.hasDerivAt_rpow_const (p := 2 * p / q - 1) (Or.inl hs_ne)) hlin
    rw [hev.deriv_eq, (hrp.const_mul (2 * K₀ * C₀ ^ 2 * p)).deriv]
    have hexp : (q * u + n) ^ (2 * p / q - 1 - 1) = (q * u + n) ^ (2 * p / q - 2) := by
      congr 1; ring
    rw [hexp]; field_simp [hq]
  have hsq_rpow : ((q * u + n) ^ (p / q)) ^ 2 = (q * u + n) ^ (2 * p / q) := by
    rw [sq, ← Real.rpow_add hqun]; congr 1; ring
  have hs_p : (q * u + n) * (q * u + n) ^ (p / q - 1) = (q * u + n) ^ (p / q) := by
    rw [Real.rpow_sub hqun, Real.rpow_one]; field_simp [hs_ne]
  have hs_2p : (q * u + n) * (q * u + n) ^ (2 * p / q - 1) = (q * u + n) ^ (2 * p / q) := by
    rw [Real.rpow_sub hqun, Real.rpow_one]; field_simp [hs_ne]
  have hs_2p2 :
      (q * u + n) * (q * u + n) ^ (2 * p / q - 2) = (q * u + n) ^ (2 * p / q - 1) := by
    rw [Real.rpow_sub hqun, Real.rpow_sub hqun, Real.rpow_two, Real.rpow_one]; field_simp [hs_ne]
  have hηu : ∀ z' t' u' w', pdU (fun _ _ x _ ↦ q * x + n) z' t' u' w' = q := fun _ _ u' _ ↦ by
    rw [pdU_apply]; exact deriv_u_mul_const_shift q n u'
  rw [solvesDeterminingEqs_iff]
  simp only [vecX3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change
    (pdT (fun z' _ _ _ ↦ p * z') z t u w = 0 ∧ pdU (fun z' _ _ _ ↦ p * z') z t u w = 0 ∧
      pdW (fun z' _ _ _ ↦ p * z') z t u w = 0) ∧
    (pdU (fun _ t' _ _ ↦ p * t') z t u w = 0 ∧ pdW (fun _ t' _ _ ↦ p * t') z t u w = 0 ∧
      pdZ (fun _ t' _ _ ↦ p * t') z t u w = 0) ∧
    (pdW (fun _ _ u' _ ↦ q * u' + n) z t u w = 0 ∧
      pdU (fun _ _ _ w' ↦ (p + q) * w') z t u w = 0) ∧
    _
  simp only [pdZ_linear_z, pdZZ_linear_z, pdT_linear_t, pdTT_linear_t,
    pdW_linear_w, pdWW_linear_w, pdWT_linear_w, pdZW_linear_w,
    pdTT_const_w, pdZZ_const_w, pdZU_const_u, hηu]
  have hc1 : pdT (fun z' _ _ _ ↦ p * z') z t u w = 0 := by simp [pdT_apply]
  have hc2 : pdU (fun z' _ _ _ ↦ p * z') z t u w = 0 := by simp [pdU_apply]
  have hc3 : pdW (fun z' _ _ _ ↦ p * z') z t u w = 0 := by simp [pdW_apply]
  have ht1 : pdU (fun _ t' _ _ ↦ p * t') z t u w = 0 := by simp [pdU_apply]
  have ht2 : pdW (fun _ t' _ _ ↦ p * t') z t u w = 0 := by simp [pdW_apply]
  have ht3 : pdZ (fun _ t' _ _ ↦ p * t') z t u w = 0 := by simp [pdZ_apply]
  have hu1 : pdW (fun _ _ x _ ↦ q * x + n) z t u w = 0 := by simp [pdW_apply]
  have hw1 : pdU (fun _ _ _ w' ↦ (p + q) * w') z t u w = 0 := by simp [pdU_apply]
  have hze : pdZ (fun _ _ x _ ↦ q * x + n) z t u w = 0 := by simp [pdZ_apply]
  have hte : pdT (fun _ _ x _ ↦ q * x + n) z t u w = 0 := by simp [pdT_apply]
  have hzt : pdT (fun _ _ _ w' ↦ (p + q) * w') z t u w = 0 := by simp [pdT_apply]
  have hzw : pdZ (fun _ _ _ w' ↦ (p + q) * w') z t u w = 0 := by simp [pdZ_apply]
  have hE1 : deriv (fun _ : ℝ ↦ E₀) u = 0 := by simp
  have hE2 : deriv (deriv (fun _ : ℝ ↦ E₀)) u = 0 := by simp
  have huu := pdUU_linear_u q n z t u w
  have hzz_u : pdZ (pdZ (fun _ _ x _ ↦ q * x + n)) z t u w = 0 := by
    rw [pdZ_apply]
    have : (fun z' ↦ pdZ (fun _ _ x _ ↦ q * x + n) z' t u w) = fun _ ↦ 0 := by
      ext; simp [pdZ_apply]
    rw [this, deriv_const']
  rw [hc1, hc2, hc3, ht1, ht2, ht3, hu1, hw1, hze, hte, hzt, hzw, huu, hzz_u, hE1, hE2]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [shiftedPowerConstitutive_apply, deriv_shiftedPowerConstitutive _ _ hq _ hs_ne]
    calc (q * u + n) * (C₀ * p * (q * u + n) ^ (p / q - 1)) / (C₀ * (q * u + n) ^ (p / q)) -
          (p + q) + q
      _ = C₀ * p * ((q * u + n) * (q * u + n) ^ (p / q - 1)) / (C₀ * (q * u + n) ^ (p / q)) -
          p := by ring
      _ = C₀ * p * (q * u + n) ^ (p / q) / (C₀ * (q * u + n) ^ (p / q)) - p := by rw [hs_p]
      _ = 0 := by field_simp [hC₀, hC_pow_ne]; ring
  · rw [hK', shiftedPowerConstitutive_apply, deriv_shiftedPowerConstitutive _ _ hq _ hs_ne]
    calc K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2 * (q * u + n) *
            (C₀ * p * (q * u + n) ^ (p / q - 1)) / (C₀ * (q * u + n) ^ (p / q)) +
          2 * (K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2) * p -
          p * (K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2) -
          (q * u + n) * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1))
      _ = K₀ * C₀ ^ 2 * (q * u + n) ^ (2 * p / q) *
            (C₀ * p * ((q * u + n) * (q * u + n) ^ (p / q - 1))) /
            (C₀ * (q * u + n) ^ (p / q)) +
          K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q) -
          2 * K₀ * C₀ ^ 2 * p * ((q * u + n) * (q * u + n) ^ (2 * p / q - 1)) := by
        rw [mul_pow, hsq_rpow]; ring
      _ = K₀ * C₀ ^ 2 * (q * u + n) ^ (2 * p / q) * (C₀ * p * (q * u + n) ^ (p / q)) /
            (C₀ * (q * u + n) ^ (p / q)) -
          K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q) := by
        rw [hs_p, hs_2p]; ring
      _ = 0 := by field_simp [hC₀, hC_pow_ne]; ring
  · ring
  · rw [hK', hK'', shiftedPowerConstitutive_apply,
      deriv_shiftedPowerConstitutive _ _ hq _ hs_ne]
    calc (q * u + n) * (C₀ * p * (q * u + n) ^ (p / q - 1)) *
            (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) / (C₀ * (q * u + n) ^ (p / q)) -
          (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) * q +
          2 * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) * p -
          p * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) -
          0 * (K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2) -
          (q * u + n) * (2 * K₀ * C₀ ^ 2 * p * (2 * p - q) * (q * u + n) ^ (2 * p / q - 2))
      _ = (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) *
            (C₀ * p * ((q * u + n) * (q * u + n) ^ (p / q - 1))) /
            (C₀ * (q * u + n) ^ (p / q)) +
          (p - q) * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) -
          2 * K₀ * C₀ ^ 2 * p * (2 * p - q) * ((q * u + n) * (q * u + n) ^ (2 * p / q - 2)) := by
        ring
      _ = (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) *
            (C₀ * p * (q * u + n) ^ (p / q)) / (C₀ * (q * u + n) ^ (p / q)) +
          (p - q - (2 * p - q)) * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) := by
        rw [hs_p, hs_2p2]; ring
      _ = 0 := by field_simp [hC₀, hC_pow_ne]; ring
  · rw [hK', shiftedPowerConstitutive_apply, deriv_shiftedPowerConstitutive _ _ hq _ hs_ne]
    calc K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2 * p * ν / z +
          p * z * ν * (K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2) / z ^ 2 -
          K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2 * p * ν / z -
          (q * u + n) * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) * ν / z -
          2 * (K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2) * 0 +
          K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2 * 0 -
          2 * 0 * (2 * K₀ * C₀ ^ 2 * p * (q * u + n) ^ (2 * p / q - 1)) +
          K₀ * (C₀ * (q * u + n) ^ (p / q)) ^ 2 * (q * u + n) *
            (C₀ * p * (q * u + n) ^ (p / q - 1)) * ν / (z * (C₀ * (q * u + n) ^ (p / q)))
      _ = p * K₀ * C₀ ^ 2 * (q * u + n) ^ (2 * p / q) * ν / z -
          2 * K₀ * C₀ ^ 2 * p * ((q * u + n) * (q * u + n) ^ (2 * p / q - 1)) * ν / z +
          K₀ * C₀ ^ 2 * (q * u + n) ^ (2 * p / q) *
            (C₀ * p * ((q * u + n) * (q * u + n) ^ (p / q - 1))) * ν /
            (z * (C₀ * (q * u + n) ^ (p / q))) := by
        rw [mul_pow, hsq_rpow]; field_simp [hz]; ring
      _ = (-p * K₀ * C₀ ^ 2 * (q * u + n) ^ (2 * p / q) * ν / z) +
          K₀ * C₀ ^ 2 * (q * u + n) ^ (2 * p / q) * (C₀ * p * (q * u + n) ^ (p / q)) * ν /
            (z * (C₀ * (q * u + n) ^ (p / q))) := by
        rw [hs_p, hs_2p]; field_simp [hz]; ring
      _ = 0 := by field_simp [hz, hC₀, hC_pow_ne]; ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- Exact finite 1-parameter Lie group invariance for Case 3 (`vecX3 p q n`, `q ≠ 0`):
`u_ε(z, t) = e^{q ε} u(e^{-p ε} z, e^{-p ε} t) + (n / q) * (e^{q ε} - 1)` and
`w_ε(z, t) = e^{(p + q) ε} w(e^{-p ε} z, e^{-p ε} t)` preserves `SolvesThermoelastic` for
`C = C₀ (q u + n)^{p/q}`, `K = K₀ C(u)²`, `E = E₀` whenever `q * u(e^{-p ε} z, e^{-p ε} t) + n > 0`.
-/
theorem shiftedPowerGroup_preserves_solvesThermoelastic
    (C₀ K₀ E₀ ν γ ρ β p q n ε z t : ℝ) (hq : q ≠ 0) (u w : ℝ → ℝ → ℝ)
    (hqun : 0 < q * u (Real.exp (-p * ε) * z) (Real.exp (-p * ε) * t) + n)
    (hsol : SolvesThermoelastic
      (shiftedPowerConstitutive C₀ p q n)
      (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2)
      (fun _ ↦ E₀)
      ν γ ρ β u w (Real.exp (-p * ε) * z) (Real.exp (-p * ε) * t)) :
    SolvesThermoelastic
      (shiftedPowerConstitutive C₀ p q n)
      (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2)
      (fun _ ↦ E₀)
      ν γ ρ β
      (fun z' t' ↦ Real.exp (q * ε) * u (Real.exp (-p * ε) * z') (Real.exp (-p * ε) * t') +
        (n / q) * (Real.exp (q * ε) - 1))
      (fun z' t' ↦ Real.exp ((p + q) * ε) * w (Real.exp (-p * ε) * z') (Real.exp (-p * ε) * t'))
      z t := by
  let az := Real.exp (-p * ε)
  let s₀ := q * u (az * z) (az * t) + n
  have hs₀_pos : 0 < s₀ := hqun
  let u_new := fun z' t' ↦
    Real.exp (q * ε) * u (az * z') (az * t') + (n / q) * (Real.exp (q * ε) - 1)
  have hs_new : q * u_new z t + n = Real.exp (q * ε) * s₀ := by
    dsimp only [u_new, s₀]; field_simp [hq]; ring
  have hs_new_pos : 0 < q * u_new z t + n := by
    rw [hs_new]; exact mul_pos (Real.exp_pos _) hs₀_pos
  have hC_scaled : shiftedPowerConstitutive C₀ p q n (u_new z t) =
      Real.exp (p * ε) * shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t)) := by
    rw [shiftedPowerConstitutive_apply, shiftedPowerConstitutive_apply, hs_new]
    rw [Real.mul_rpow (Real.exp_pos _).le hs₀_pos.le, ← Real.exp_mul]
    have hqp : q * ε * (p / q) = p * ε := by field_simp [hq]
    rw [hqp]; ring
  have hK_deriv_scaled :
      deriv (fun x ↦ K₀ * (shiftedPowerConstitutive C₀ p q n x) ^ 2) (u_new z t) =
        Real.exp ((2 * p - q) * ε) *
          deriv (fun x ↦ K₀ * (shiftedPowerConstitutive C₀ p q n x) ^ 2) (u (az * z) (az * t)) := by
    rw [deriv_shiftedPower_sq hq hs_new_pos, deriv_shiftedPower_sq hq hs₀_pos, hs_new]
    rw [Real.mul_rpow (Real.exp_pos _).le hs₀_pos.le, ← Real.exp_mul]
    have hpow : q * ε * (2 * p / q - 1) = (2 * p - q) * ε := by field_simp [hq]
    rw [hpow]; ring
  rw [solvesThermoelastic_iff] at hsol ⊢
  rcases hsol with ⟨h1, h2⟩
  have hut : deriv (fun t' ↦ u_new z t') t =
      Real.exp (q * ε) * az * deriv (fun s ↦ u (az * z) s) (az * t) := by
    dsimp only [u_new]
    rw [deriv_add_const_uncond, deriv_const_mul_uncond, deriv_comp_mul_left]; ring
  have huz : deriv (fun z' ↦ u_new z' t) z =
      Real.exp (q * ε) * az * deriv (fun s ↦ u s (az * t)) (az * z) := by
    dsimp only [u_new]
    rw [deriv_add_const_uncond, deriv_const_mul_uncond,
      deriv_comp_mul_left az (fun s ↦ u s (az * t)) z]; ring
  have huzz : deriv (fun z' ↦ deriv (fun z'' ↦ u_new z'' t) z') z =
      Real.exp (q * ε) * az ^ 2 *
        deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (az * t)) z') (az * z) := by
    have heq : (fun z' ↦ deriv (fun z'' ↦ u_new z'' t) z') =
        fun z' ↦ Real.exp (q * ε) * deriv (fun z'' ↦ u (az * z'') (az * t)) z' := by
      ext z'; dsimp only [u_new]; rw [deriv_add_const_uncond, deriv_const_mul_uncond]
    rw [heq, deriv_const_mul_uncond,
      deriv_second_comp_const_mul_uncond az (fun z'' ↦ u z'' (az * t)) z]; ring
  have hwt := deriv_scaled_t (Real.exp ((p + q) * ε)) az az z t w
  have hwtt := deriv_scaled_tt (Real.exp ((p + q) * ε)) az az z t w
  have hwzz := deriv_scaled_zz (Real.exp ((p + q) * ε)) az az z t w
  have hp_scale : Real.exp (p * ε) * Real.exp (q * ε) * az = Real.exp (q * ε) := by
    dsimp only [az]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2p_az2 : Real.exp (2 * p * ε) * Real.exp (q * ε) * az ^ 2 = Real.exp (q * ε) := by
    dsimp only [az]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2pq_az2 : Real.exp ((2 * p - q) * ε) * (Real.exp (q * ε) * az) ^ 2 = Real.exp (q * ε) := by
    dsimp only [az]
    rw [mul_pow, ← Real.exp_nat_mul, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpq_az : Real.exp ((p + q) * ε) * az = Real.exp (q * ε) := by
    dsimp only [az]; rw [← Real.exp_add]; congr 1; ring
  have hE1 : deriv (fun _ : ℝ ↦ E₀) (u_new z t) = 0 := by simp
  have hE2 : deriv (fun _ : ℝ ↦ E₀) (u (az * z) (az * t)) = 0 := by simp
  refine ⟨?_, ?_⟩
  · change
      shiftedPowerConstitutive C₀ p q n (u_new z t) * deriv (fun t' ↦ u_new z t') t =
      K₀ * (shiftedPowerConstitutive C₀ p q n (u_new z t)) ^ 2 *
        deriv (fun z' ↦ deriv (fun z'' ↦ u_new z'' t) z') z +
        deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2) (u_new z t) *
          (deriv (fun z' ↦ u_new z' t) z) ^ 2 +
        (ν / z) * (K₀ * (shiftedPowerConstitutive C₀ p q n (u_new z t)) ^ 2) *
          deriv (fun z' ↦ u_new z' t) z +
        γ * deriv (fun t' ↦ Real.exp ((p + q) * ε) * w (az * z) (az * t')) t
    rw [hut, huz, huzz, hwt, hC_scaled, hK_deriv_scaled]
    have hL : (Real.exp (p * ε) * shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) *
        (Real.exp (q * ε) * az * deriv (fun s ↦ u (az * z) s) (az * t)) =
        Real.exp (q * ε) *
          (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t)) *
            deriv (fun s ↦ u (az * z) s) (az * t)) := by
      calc (Real.exp (p * ε) * shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) *
            (Real.exp (q * ε) * az * deriv (fun s ↦ u (az * z) s) (az * t))
        _ = (Real.exp (p * ε) * Real.exp (q * ε) * az) *
            (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t)) *
              deriv (fun s ↦ u (az * z) s) (az * t)) := by ring
        _ = _ := by rw [hp_scale]
    rw [hL, h1]
    have hsq_exp :
        (Real.exp (p * ε) * shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2 =
        Real.exp (2 * p * ε) * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hnu : Real.exp (q * ε) *
        (ν / (az * z) * (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2) *
          deriv (fun z' ↦ u z' (az * t)) (az * z)) =
        ν / z * (K₀ * (Real.exp (2 * p * ε) *
          (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2)) *
          (Real.exp (q * ε) * az * deriv (fun s ↦ u s (az * t)) (az * z)) := by
      have haz_ne : az ≠ 0 := Real.exp_ne_zero _
      calc Real.exp (q * ε) *
            (ν / (az * z) * (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2) *
              deriv (fun z' ↦ u z' (az * t)) (az * z))
        _ = (Real.exp (q * ε) / az) *
            (ν / z * (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2) *
              deriv (fun s ↦ u s (az * t)) (az * z)) := by
          field_simp [haz_ne]
        _ = (Real.exp (2 * p * ε) * Real.exp (q * ε) * az) *
            (ν / z * (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2) *
              deriv (fun s ↦ u s (az * t)) (az * z)) := by
          congr 1
          have h2p_az : Real.exp (2 * p * ε) * Real.exp (q * ε) * az ^ 2 / az =
              Real.exp (q * ε) / az := by rw [h2p_az2]
          rw [← h2p_az, sq]; field_simp [haz_ne]
        _ = _ := by ring
    have hR : Real.exp (q * ε) *
          (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2 *
            deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (az * t)) z') (az * z) +
          deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2) (u (az * z) (az * t)) *
            (deriv (fun z' ↦ u z' (az * t)) (az * z)) ^ 2 +
          ν / (az * z) * (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2) *
            deriv (fun z' ↦ u z' (az * t)) (az * z) +
          γ * deriv (fun t' ↦ w (az * z) t') (az * t)) =
        (Real.exp (2 * p * ε) * Real.exp (q * ε) * az ^ 2) *
          (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2 *
            deriv (fun z' ↦ deriv (fun z'' ↦ u z'' (az * t)) z') (az * z)) +
          (Real.exp ((2 * p - q) * ε) * (Real.exp (q * ε) * az) ^ 2) *
          (deriv (fun u' ↦ K₀ * (shiftedPowerConstitutive C₀ p q n u') ^ 2) (u (az * z) (az * t)) *
            (deriv (fun s ↦ u s (az * t)) (az * z)) ^ 2) +
          Real.exp (q * ε) *
            (ν / (az * z) * (K₀ * (shiftedPowerConstitutive C₀ p q n (u (az * z) (az * t))) ^ 2) *
              deriv (fun z' ↦ u z' (az * t)) (az * z)) +
          γ * ((Real.exp ((p + q) * ε) * az) * deriv (fun s ↦ w (az * z) s) (az * t)) := by
      rw [h2p_az2, h2pq_az2, hpq_az]; ring
    rw [hR, hnu, hsq_exp]; ring
  · change
      ρ * deriv (fun t' ↦ deriv (fun t'' ↦ Real.exp ((p + q) * ε) * w (az * z) (az * t'')) t') t =
      E₀ * deriv (fun z' ↦ deriv (fun z'' ↦ Real.exp ((p + q) * ε) * w (az * z'') (az * t)) z') z +
        deriv (fun _ : ℝ ↦ E₀) (u_new z t) * deriv (fun z' ↦ u_new z' t) z *
          deriv (fun z' ↦ Real.exp ((p + q) * ε) * w (az * z') (az * t)) z +
        β * deriv (fun z' ↦ u_new z' t) z
    rw [hwtt, hwzz, huz, hE1]
    rw [hE2] at h2
    have hL : ρ * (Real.exp ((p + q) * ε) * az ^ 2 *
          deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (az * t)) =
        (Real.exp ((p + q) * ε) * az ^ 2) *
          (ρ * deriv (fun t' ↦ deriv (fun t'' ↦ w (az * z) t'') t') (az * t)) := by ring
    rw [hL, h2]
    have hcoeff : Real.exp ((p + q) * ε) * az ^ 2 = Real.exp (q * ε) * az := by
      dsimp only [az]; rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp ((p + q) * ε) * az ^ 2 * β * deriv (fun z' ↦ u z' (az * t)) (az * z) =
        β * (Real.exp (q * ε) * az * deriv (fun s ↦ u s (az * t)) (az * z)) := by
      rw [hcoeff]; ring
    have hRHS : Real.exp ((p + q) * ε) * az ^ 2 *
          (E₀ * deriv (fun z' ↦ deriv (fun z'' ↦ w z'' (az * t)) z') (az * z) +
            0 * deriv (fun z' ↦ u z' (az * t)) (az * z) *
              deriv (fun z' ↦ w z' (az * t)) (az * z) +
            β * deriv (fun z' ↦ u z' (az * t)) (az * z)) =
        E₀ * (Real.exp ((p + q) * ε) * az ^ 2 *
            deriv (fun z' ↦ deriv (fun z'' ↦ w z'' (az * t)) z') (az * z)) +
          0 * (Real.exp (q * ε) * az * deriv (fun s ↦ u s (az * t)) (az * z)) *
            deriv (fun z' ↦ Real.exp ((p + q) * ε) * w (az * z') (az * t)) z +
          β * (Real.exp (q * ε) * az * deriv (fun s ↦ u s (az * t)) (az * z)) := by
      linear_combination hb
    exact hRHS

/-- Exponential specialization `q = 0` of Case 3 (Eq. (63)):
for `C = C₀ e^{(p / n) u}`, `K = K₀ C(u)²`, `E = E₀` (`n ≠ 0`, `C₀ ≠ 0`, `z ≠ 0`),
`vecX3 p 0 n` satisfies `SolvesDeterminingEqs`. -/
theorem vecX3_exp_limit_solvesDeterminingEqs (C₀ K₀ E₀ ν γ ρ β p n z t u w : ℝ)
    (hC₀ : C₀ ≠ 0) (hn : n ≠ 0) (hz : z ≠ 0) :
    SolvesDeterminingEqs
      (expConstitutive C₀ (p / n))
      (fun u' ↦ K₀ * (expConstitutive C₀ (p / n) u') ^ 2)
      (fun _ ↦ E₀)
      ν γ ρ β
      (fun z' t' u' w' ↦ vecX3 p 0 n ![z', t', u', w'] 0)
      (fun z' t' u' w' ↦ vecX3 p 0 n ![z', t', u', w'] 1)
      (fun z' t' u' w' ↦ vecX3 p 0 n ![z', t', u', w'] 2)
      (fun z' t' u' w' ↦ vecX3 p 0 n ![z', t', u', w'] 3)
      z t u w := by
  have hK_eq : (fun x ↦ K₀ * (expConstitutive C₀ (p / n) x) ^ 2) =
      expConstitutive (K₀ * C₀ ^ 2) (2 * (p / n)) := by
    ext x; rw [expConstitutive_apply, expConstitutive_apply, mul_pow, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hK1 : deriv (fun x ↦ K₀ * (expConstitutive C₀ (p / n) x) ^ 2) u =
      (K₀ * C₀ ^ 2) * (2 * (p / n)) * Real.exp (2 * (p / n) * u) := by
    rw [hK_eq, deriv_expConstitutive]
  have hK2 : deriv (deriv (fun x ↦ K₀ * (expConstitutive C₀ (p / n) x) ^ 2)) u =
      (K₀ * C₀ ^ 2 * (2 * (p / n))) * (2 * (p / n)) * Real.exp (2 * (p / n) * u) := by
    have heq : deriv (fun x ↦ K₀ * (expConstitutive C₀ (p / n) x) ^ 2) =
        expConstitutive (K₀ * C₀ ^ 2 * (2 * (p / n))) (2 * (p / n)) := by
      ext x; rw [hK_eq, deriv_expConstitutive, expConstitutive_apply]
    rw [heq, deriv_expConstitutive]
  have hexp2 : Real.exp (p / n * u) ^ 2 = Real.exp (2 * (p / n) * u) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [solvesDeterminingEqs_iff]
  simp only [vecX3_apply, zero_mul, zero_add, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  change
    (pdT (fun z' _ _ _ ↦ p * z') z t u w = 0 ∧ pdU (fun z' _ _ _ ↦ p * z') z t u w = 0 ∧
      pdW (fun z' _ _ _ ↦ p * z') z t u w = 0) ∧
    (pdU (fun _ t' _ _ ↦ p * t') z t u w = 0 ∧ pdW (fun _ t' _ _ ↦ p * t') z t u w = 0 ∧
      pdZ (fun _ t' _ _ ↦ p * t') z t u w = 0) ∧
    (pdW (fun _ _ _ _ ↦ n) z t u w = 0 ∧ pdU (fun _ _ _ w' ↦ p * w') z t u w = 0) ∧
    _
  simp only [pdZ_linear_z, pdZZ_linear_z, pdT_linear_t, pdTT_linear_t,
    pdW_linear_w, pdWW_linear_w, pdWT_linear_w, pdZW_linear_w,
    pdTT_const_w, pdZZ_const_w, pdZU_const_u,
    expConstitutive_apply, deriv_expConstitutive]
  have hc1 : pdT (fun z' _ _ _ ↦ p * z') z t u w = 0 := by simp [pdT_apply]
  have hc2 : pdU (fun z' _ _ _ ↦ p * z') z t u w = 0 := by simp [pdU_apply]
  have hc3 : pdW (fun z' _ _ _ ↦ p * z') z t u w = 0 := by simp [pdW_apply]
  have ht1 : pdU (fun _ t' _ _ ↦ p * t') z t u w = 0 := by simp [pdU_apply]
  have ht2 : pdW (fun _ t' _ _ ↦ p * t') z t u w = 0 := by simp [pdW_apply]
  have ht3 : pdZ (fun _ t' _ _ ↦ p * t') z t u w = 0 := by simp [pdZ_apply]
  have hu1 : pdW (fun _ _ _ _ ↦ n) z t u w = 0 := by simp [pdW_apply]
  have hw1 : pdU (fun _ _ _ w' ↦ p * w') z t u w = 0 := by simp [pdU_apply]
  have hze : pdZ (fun _ _ _ _ ↦ n) z t u w = 0 := by simp [pdZ_apply]
  have hue : pdU (fun _ _ _ _ ↦ n) z t u w = 0 := by simp [pdU_apply]
  have hte : pdT (fun _ _ _ _ ↦ n) z t u w = 0 := by simp [pdT_apply]
  have hzt : pdT (fun _ _ _ w' ↦ p * w') z t u w = 0 := by simp [pdT_apply]
  have hzw : pdZ (fun _ _ _ w' ↦ p * w') z t u w = 0 := by simp [pdZ_apply]
  have huu : pdU (pdU (fun _ _ _ _ ↦ n)) z t u w = 0 := by
    rw [pdU_apply]
    have : (fun u' ↦ pdU (fun _ _ _ _ ↦ n) z t u' w) = fun _ ↦ 0 := by
      ext; simp [pdU_apply]
    rw [this, deriv_const']
  have hE1 : deriv (fun _ : ℝ ↦ E₀) u = 0 := by simp
  have hE2 : deriv (deriv (fun _ : ℝ ↦ E₀)) u = 0 := by simp
  have hK1' : deriv (fun u' ↦ K₀ * (C₀ * Real.exp (p / n * u')) ^ 2) u =
      K₀ * C₀ ^ 2 * (2 * (p / n)) * Real.exp (2 * (p / n) * u) := hK1
  have hK2' : deriv (deriv (fun u' ↦ K₀ * (C₀ * Real.exp (p / n * u')) ^ 2)) u =
      K₀ * C₀ ^ 2 * (2 * (p / n)) * (2 * (p / n)) * Real.exp (2 * (p / n) * u) := hK2
  rw [hc1, hc2, hc3, ht1, ht2, ht3, hu1, hw1, hze, hue, hte, hzt, hzw, huu, hE1, hE2,
    hK1', hK2']
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · field_simp [hC₀, hn, Real.exp_ne_zero]; ring
  · rw [mul_pow, hexp2]; field_simp [hC₀, hn, Real.exp_ne_zero]; ring
  · ring
  · field_simp [hC₀, hn, Real.exp_ne_zero]; ring
  · rw [mul_pow, hexp2]; field_simp [hz, hC₀, hn, Real.exp_ne_zero]; ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- Exact finite 1-parameter Lie group invariance for the `q = 0` exponential limit of Case 3
(Eq. (63)): for `C = C₀ e^{(p / n) u}`, `K = K₀ C(u)²`,
`E = E₀` (`n ≠ 0`), transforming `(u, w)` via
`u_ε(z, t) = u(e^{-p ε} z, e^{-p ε} t) + n ε` and `w_ε(z, t) = e^{p ε} w(e^{-p ε} z, e^{-p ε} t)`
preserves `SolvesThermoelastic`. -/
theorem vecX3_exp_limit_preserves_solvesThermoelastic
    (C₀ K₀ E₀ ν γ ρ β p n ε z t : ℝ) (hn : n ≠ 0) (u w : ℝ → ℝ → ℝ)
    (hsol : SolvesThermoelastic
      (expConstitutive C₀ (p / n))
      (fun u' ↦ K₀ * (expConstitutive C₀ (p / n) u') ^ 2)
      (fun _ ↦ E₀)
      ν γ ρ β u w (Real.exp (-p * ε) * z) (Real.exp (-p * ε) * t)) :
    SolvesThermoelastic
      (expConstitutive C₀ (p / n))
      (fun u' ↦ K₀ * (expConstitutive C₀ (p / n) u') ^ 2)
      (fun _ ↦ E₀)
      ν γ ρ β
      (fun z' t' ↦ u (Real.exp (-p * ε) * z') (Real.exp (-p * ε) * t') + n * ε)
      (fun z' t' ↦ Real.exp (p * ε) * w (Real.exp (-p * ε) * z') (Real.exp (-p * ε) * t'))
      z t := by
  have hK_eq : (fun x ↦ K₀ * (expConstitutive C₀ (p / n) x) ^ 2) =
      expConstitutive (K₀ * C₀ ^ 2) (2 * (p / n)) := by
    ext x; rw [expConstitutive_apply, expConstitutive_apply, mul_pow, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hE_eq : (fun _ : ℝ ↦ E₀) =
      expConstitutive E₀ ((2 * (2 * (p / n)) - 4 * (p / n)) / 3) := by
    ext x; rw [show (2 * (2 * (p / n)) - 4 * (p / n)) / 3 = (0 : ℝ) by ring, expConstitutive_apply,
      zero_mul, Real.exp_zero, mul_one]
  have hA : -((2 * (2 * (p / n)) - p / n) / 3) * (n * ε) = -p * ε := by field_simp [hn]; ring
  have hB : -((p / n + 2 * (p / n)) / 3) * (n * ε) = -p * ε := by field_simp [hn]; ring
  have hP : (p / n) * (n * ε) = p * ε := by field_simp [hn]
  rw [hK_eq, hE_eq] at hsol ⊢
  have hexp := expGroup_preserves_solvesThermoelastic
    C₀ (K₀ * C₀ ^ 2) E₀ ν γ ρ β (p / n) (2 * (p / n)) (n * ε) z t u w
  rw [hA, hB, hP] at hexp
  exact hexp hsol

end ShiftedPowerLawClass

end Papers.arxiv_2607_02534

