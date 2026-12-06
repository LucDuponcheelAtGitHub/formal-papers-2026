module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.HarmonicPotential
public import Papers.arxiv_2608_13105.PerturbationInversion
public import PaperLib.Analysis.Complex.HilbertTransform.ChebyshevWeight

import Papers.arxiv_2608_13105.Perturbation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbative Harmonic Potential Inversion and Filtered Backprojection (§4.3)

Formalizes Section 4.3 of `arXiv:2608.13105v1`
(`Tomography.tex:771, 779–829`) for $\mathbf{F}(\mathbf{x}) = -2\mathbf{x}$ on the unit disk:
Chebyshev cube bridge, `pinnedGreenOp` evaluations, perturbative check ($\mathbf{Q} = \mathbf{0}$,
$\mathbf{G}_1 = \mathbf{0}$, $\mathbf{P} = \frac{1}{8}\mathbf{J}_\infty^3$), exact FBP of
$\mathbf{J}_\infty^3$ and $\mathbf{G}_2[\mathbf{F}]$, and $O(v^{-8})$ recovery.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2608_13105
open Filter InnerProductSpace MeasureTheory Real Set Topology

section GreenAndChebyshevBridge

/-- Exact bridge $s(\rho)^3 = 8\,\rho^3 (1 - \rho^2)^{3/2}$ between `harmonicChordS ρ ^ 3` and
`Complex.cubicChebyshevPotential ρ` on all of $\mathbb{R}$ (`Tomography.tex:781`). -/
theorem harmonicChordS_cube_eq_cubicChebyshevPotential (ρ : ℝ) :
    harmonicChordS ρ ^ 3 = 8 * Complex.cubicChebyshevPotential ρ := by
  rw [harmonicChordS_apply, Complex.cubicChebyshevPotential_apply]; split_ifs with hρ
  · have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
    have hr : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) = Real.sqrt (1 - ρ ^ 2) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - ρ ^ 2) ^ _), ← Real.rpow_mul h1]; norm_num
    rw [mul_pow, mul_pow, ← hr]; ring
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs ρ, abs_nonneg ρ, not_le.mp hρ]),
      mul_zero, zero_pow (by norm_num), mul_zero]

private lemma integral_poly5 (a b c d e f x : ℝ) :
    ∫ t in (0 : ℝ)..x, (a * t ^ 5 + b * t ^ 4 + c * t ^ 3 + d * t ^ 2 + e * t + f) =
      a * x ^ 6 / 6 + b * x ^ 5 / 5 + c * x ^ 4 / 4 + d * x ^ 3 / 3 + e * x ^ 2 / 2 + f * x := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t ↦ a * t ^ 6 / 6 + b * t ^ 5 / 5 +
      c * t ^ 4 / 4 + d * t ^ 3 / 3 + e * t ^ 2 / 2 + f * t)
      (a * t ^ 5 + b * t ^ 4 + c * t ^ 3 + d * t ^ 2 + e * t + f) t := fun t _ ↦ by
    have q (n : ℕ) := hasDerivAt_pow n t
    refine ((((((((q 6).const_mul _).div_const 6).add (((q 5).const_mul _).div_const 5)).add
      (((q 4).const_mul _).div_const 4)).add (((q 3).const_mul _).div_const 3)).add
      (((q 2).const_mul _).div_const 2)).add ((hasDerivAt_id' t).const_mul f)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]; ring

private lemma cubic_poly_green_aux (a b d e χ : ℝ) :
    (∫ η in (0 : ℝ)..χ, (χ - η) * (a * η ^ 3 + b * η ^ 2 + d * η + e)) =
      a * χ ^ 5 / 20 + b * χ ^ 4 / 12 + d * χ ^ 3 / 6 + e * χ ^ 2 / 2 := by
  rw [show (fun η : ℝ ↦ (χ - η) * (a * η ^ 3 + b * η ^ 2 + d * η + e)) = fun η ↦ 0 * η ^ 5 +
      (-a) * η ^ 4 + (a * χ - b) * η ^ 3 + (b * χ - d) * η ^ 2 + (d * χ - e) * η + e * χ from
      funext fun _ ↦ by ring, integral_poly5]; ring

private lemma pinnedGreenOp_poly_eq (a b d e : ℝ) {p : ℝ → ℝ}
    (hp : ∀ η, p η = a * η ^ 3 + b * η ^ 2 + d * η + e) (c : EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp (fun η ↦ p η • c) χ = (a / 20 * (χ ^ 5 - χ) + b / 12 * (χ ^ 4 - χ) +
      d / 6 * (χ ^ 3 - χ) + e / 2 * (χ ^ 2 - χ)) • c := by
  simp_rw [hp, pinnedGreenOp_apply, smul_smul, intervalIntegral.integral_smul_const,
    cubic_poly_green_aux, one_pow]; rw [smul_smul, ← sub_smul]; congr 1; ring

private lemma pinnedGreenOpDerivZero_poly_eq (a b d e : ℝ) {p : ℝ → ℝ}
    (hp : ∀ η, p η = a * η ^ 3 + b * η ^ 2 + d * η + e) (c : EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOpDerivZero (fun η ↦ p η • c) = (-(a / 20 + b / 12 + d / 6 + e / 2)) • c := by
  simp_rw [hp, pinnedGreenOpDerivZero_apply, smul_smul, intervalIntegral.integral_smul_const,
    cubic_poly_green_aux, one_pow]; rw [← neg_smul]; congr 1; ring

private lemma pinnedGreenOp_add {S₁ S₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : Continuous S₁) (h₂ : Continuous S₂) (χ : ℝ) :
    pinnedGreenOp (fun η ↦ S₁ η + S₂ η) χ = pinnedGreenOp S₁ χ + pinnedGreenOp S₂ χ := by
  have hi {S : ℝ → EuclideanSpace ℝ (Fin 2)} (hS : Continuous S) (b : ℝ) :
      IntervalIntegrable (fun η ↦ (b - η) • S η) volume 0 b :=
    ((continuous_const.sub continuous_id').smul hS).intervalIntegrable 0 b
  simp only [pinnedGreenOp_apply, smul_add]; rw [intervalIntegral.integral_add (hi h₁ χ)
    (hi h₂ χ), intervalIntegral.integral_add (hi h₁ 1) (hi h₂ 1)]; module

/-- Exact evaluation of `pinnedGreenOp` on centered linear profile $(\eta - 1/2)\,\mathbf{c}$. -/
theorem pinnedGreenOp_linear_centered (c : EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp (fun η ↦ (η - 1 / 2) • c) χ = ((2 * χ ^ 3 - 3 * χ ^ 2 + χ) / 12) • c :=
  (pinnedGreenOp_poly_eq 0 0 1 (-(1 / 2)) (fun _ ↦ by ring) c χ).trans (by congr 1; ring)

/-- Exact initial derivative of `pinnedGreenOp` on $(\eta - 1/2)\,\mathbf{c}$. -/
theorem pinnedGreenOpDerivZero_linear_centered (c : EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOpDerivZero (fun η ↦ (η - 1 / 2) • c) = (1 / 12 : ℝ) • c :=
  (pinnedGreenOpDerivZero_poly_eq 0 0 1 (-1 / 2) (fun _ ↦ by ring) c).trans (by congr 1; norm_num)

/-- Exact evaluation of `pinnedGreenOp` on $(\eta^2 - \eta + 1/3)\,\mathbf{c}$. -/
theorem pinnedGreenOp_quad_y2 (c : EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp (fun η ↦ (η ^ 2 - η + 1 / 3) • c) χ =
      (χ ^ 4 / 12 - χ ^ 3 / 6 + χ ^ 2 / 6 - χ / 12) • c :=
  (pinnedGreenOp_poly_eq 0 1 (-1) (1 / 3) (fun _ ↦ by ring) c χ).trans (by congr 1; ring)

/-- Exact evaluation of `pinnedGreenOp` on the tangential order-$\epsilon^2$ profile
$(\eta^3 - \frac{3}{2}\eta^2 + \frac{3}{2}\eta - \frac{1}{2})\,\mathbf{c}$. -/
theorem pinnedGreenOp_cubic_y2 (c : EuclideanSpace ℝ (Fin 2)) (χ : ℝ) :
    pinnedGreenOp (fun η ↦ (η ^ 3 - 3 / 2 * η ^ 2 + 3 / 2 * η - 1 / 2) • c) χ =
      (χ ^ 5 / 20 - χ ^ 4 / 8 + χ ^ 3 / 4 - χ ^ 2 / 4 + (3 / 40 : ℝ) * χ) • c :=
  (pinnedGreenOp_poly_eq 1 (-3/2) (3/2) (-1/2) (fun _ ↦ by ring) c χ).trans (by congr 1; ring)

/-- Exact initial derivative of `pinnedGreenOp` on the tangential order-$\epsilon^2$ profile. -/
theorem pinnedGreenOpDerivZero_cubic_y2 (c : EuclideanSpace ℝ (Fin 2)) :
    pinnedGreenOpDerivZero (fun η ↦ (η ^ 3 - 3 / 2 * η ^ 2 + 3 / 2 * η - 1 / 2) • c) =
      (3 / 40 : ℝ) • c :=
  (pinnedGreenOpDerivZero_poly_eq 1 (-3 / 2) (3 / 2) (-1 / 2) (fun _ ↦ by ring) c).trans
    (by congr 1; norm_num)

/-- Fréchet derivative of `harmonicForce`: $D\mathbf{F}(\mathbf{z}) = -2\,\mathrm{id}$. -/
theorem fderiv_harmonicForce (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ harmonicForce z = (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let T := (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  (show harmonicForce = ⇑T from funext fun _ ↦ by rw [harmonicForce_apply]; rfl) ▸
    T.hasFDerivAt.fderiv

private lemma fderiv_harmonicForce_apply (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ harmonicForce z v = (-2 : ℝ) • v := by rw [fderiv_harmonicForce]; rfl

/-- Second Fréchet derivative of `harmonicForce` vanishes identically. -/
theorem fderiv_fderiv_harmonicForce (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ harmonicForce) z = 0 := by
  rw [funext fderiv_harmonicForce, fderiv_const_apply]

end GreenAndChebyshevBridge

section HarmonicPerturbativeCheck

private lemma harmonic_int_poly5_vec {u v : EuclideanSpace ℝ (Fin 2)} {p q : ℝ → ℝ}
    (a b c d e f a' b' c' d' e' f' : ℝ)
    (hp : ∀ χ, p χ = a * χ ^ 5 + b * χ ^ 4 + c * χ ^ 3 + d * χ ^ 2 + e * χ + f)
    (hq : ∀ χ, q χ = a' * χ ^ 5 + b' * χ ^ 4 + c' * χ ^ 3 + d' * χ ^ 2 + e' * χ + f')
    (hq0 : a' / 6 + b' / 5 + c' / 4 + d' / 3 + e' / 2 + f' = 0) :
    ∫ χ in (0 : ℝ)..(1 : ℝ), (p χ • u + q χ • v) =
      (a / 6 + b / 5 + c / 4 + d / 3 + e / 2 + f) • u := by
  simp_rw [hp, hq]; rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop)
    0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1), intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_poly5, integral_poly5]; simp [hq0]

private lemma harmonic_pertY1Source_split (θ ρ : ℝ) :
    pertY1Source harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) 1 =
      fun η ↦ (-2 * chordLength ρ ^ 2 * ρ) • unitNormal θ +
        (η - 1 / 2) • ((-2 * chordLength ρ ^ 3) • unitTangent θ) := by
  ext1 η; rw [pertY1Source_apply, unperturbedChord_apply, chordEntry_apply, harmonicForce_apply,
    div_one]; module

/-- Exact first-order deflection $\mathbf{y}_1(\chi)$ for `harmonicForce` along the unit-disk
chord of length $L(\rho) = 2\sqrt{1 - \rho^2}$. -/
theorem harmonic_pertY1 (θ ρ χ : ℝ) :
    let L := chordLength ρ
    pertY1 harmonicForce (chordEntry θ ρ) (unitTangent θ) L 1 χ =
      (-L ^ 2 * ρ * (χ ^ 2 - χ)) • unitNormal θ -
        (L ^ 3 / 6 * (2 * χ ^ 3 - 3 * χ ^ 2 + χ)) • unitTangent θ := by
  intro L; rw [pertY1_apply, harmonic_pertY1Source_split, pinnedGreenOp_add (by fun_prop)
    (by fun_prop), pinnedGreenOp_const, pinnedGreenOp_linear_centered, smul_smul, smul_smul,
    sub_eq_add_neg (_ • unitNormal θ), ← neg_smul]; congr 1 <;> congr 1 <;> ring

/-- Exact first-order traversal-time correction $T_1 = -L^3 / 6$ (`Tomography.tex:771`). -/
theorem harmonic_pertT1 (θ ρ : ℝ) :
    let L := chordLength ρ
    pertT1 harmonicForce (chordEntry θ ρ) (unitTangent θ) L 1 1 = -(L ^ 3 / 6) := by
  intro L; rw [pertT1_apply, pertZeroOrderTime_apply, harmonic_pertY1Source_split,
    pinnedGreenOpDerivZero_add_on (by fun_prop) (by fun_prop), pinnedGreenOpDerivZero_const,
    pinnedGreenOpDerivZero_linear_centered, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_unitTangent_unitNormal, real_inner_self_eq_norm_sq,
    norm_unitTangent]
  by_cases hL : L = 0 <;> [simp [hL]; (rw [div_one, Real.sqrt_one, mul_one, div_self hL]; ring)]

private lemma harmonic_int_fderiv_rescale (x₀ τ : EuclideanSpace ℝ (Fin 2))
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : L ≠ 0) :
    (∫ s in (0 : ℝ)..L, fderiv ℝ harmonicForce (x₀ + s • τ) (y (s / L))) =
      (-2 * L) • ∫ χ in (0 : ℝ)..(1 : ℝ), y χ := by
  simp_rw [fderiv_harmonicForce_apply, intervalIntegral.integral_smul,
    intervalIntegral_comp_const_mul' _ hL, mul_div_cancel_left₀ _ hL, smul_smul]

private lemma harmonic_int_fderiv_pertY1 (θ ρ : ℝ) :
    let L := chordLength ρ; let x₀ := chordEntry θ ρ; let τ := unitTangent θ
    (∫ s in (0 : ℝ)..L, fderiv ℝ harmonicForce (x₀ + s • τ) (pertY1 harmonicForce x₀ τ L 1
      (s / L))) = (-(L ^ 3 * ρ / 3)) • unitNormal θ := by
  intro L x₀ τ; by_cases hL : L = 0 <;> [(rw [hL]; simp);
    (rw [harmonic_int_fderiv_rescale x₀ τ _ hL]; dsimp only [L, x₀, τ]
     simp_rw [harmonic_pertY1, sub_eq_add_neg, ← neg_smul]
     rw [harmonic_int_poly5_vec 0 0 0 (-L ^ 2 * ρ) (L ^ 2 * ρ) 0 0 0 (-(L ^ 3 / 3)) (L ^ 3 / 2)
       (-(L ^ 3 / 6)) 0 (fun _ ↦ by ring) (fun _ ↦ by ring) (by ring), smul_smul]; congr 1; ring)]

/-- Vanishing of $\mathbf{Q}[\mathbf{F}] = \mathbf{0}$ (`Tomography.tex:771, 807`). -/
theorem harmonic_pertQ_eq_zero (θ ρ : ℝ) :
    pertQ harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) 1 1 = 0 := by
  by_cases hL : chordLength ρ = 0 <;> [(rw [pertQ_apply, hL]; simp);
    (set L := chordLength ρ; rw [pertQ_apply, harmonic_int_fderiv_pertY1,
       harmonic_infVectorRayIntegral, harmonicChordS_eq_mul_chordLength, harmonic_pertT1, div_one,
       Real.sqrt_one, one_mul, smul_smul, ← add_smul,
       show -(L ^ 3 * ρ / 3) + -(L ^ 3 / 6) / L * (-2 * (ρ * L)) = 0 by field_simp [hL]; ring,
       zero_smul])]

/-- Vanishing of $\mathbf{G}_1[\mathbf{F}](\mathbf{x}) = \mathbf{0}$ (`Tomography.tex:807`). -/
theorem harmonic_pertG1_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    pertG1 harmonicForce 1 1 x = 0 := by
  rw [pertG1_apply, show (fun θ ρ ↦ pertQ harmonicForce (chordEntry θ ρ) (unitTangent θ)
    (chordLength ρ) 1 1) = 0 from funext₂ harmonic_pertQ_eq_zero, vecFilteredBackprojection_zero]

private lemma harmonic_pertY2Source_split (θ ρ : ℝ) :
    pertY2Source harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) 1 1 =
      fun η ↦ (η ^ 2 - η + 1 / 3) • ((2 * chordLength ρ ^ 4 * ρ) • unitNormal θ) +
        (η ^ 3 - 3 / 2 * η ^ 2 + 3 / 2 * η - 1 / 2) •
          ((2 * chordLength ρ ^ 5 / 3) • unitTangent θ) := by
  set L := chordLength ρ; ext1 η; by_cases hL : L = 0 <;> [(rw [hL]; simp [pertY2Source_apply]);
    (rw [pertY2Source_apply, fderiv_harmonicForce_apply, div_one, pertZeroOrderTime_apply, div_one,
       Real.sqrt_one, mul_one, harmonic_pertT1, harmonic_pertY1, unperturbedChord_apply,
       chordEntry_apply, harmonicForce_apply]; simp only [smul_add, smul_smul, sub_eq_add_neg,
       neg_smul]; rw [show 2 * -(L ^ 3 / 6) / L = -(L ^ 2 / 3) by field_simp [hL]; ring]; module)]

/-- Exact second-order deflection $\mathbf{y}_2(\chi)$ for `harmonicForce` along the unit-disk
chord of length $L(\rho) = 2\sqrt{1 - \rho^2}$. -/
theorem harmonic_pertY2 (θ ρ χ : ℝ) :
    let L := chordLength ρ
    pertY2 harmonicForce (chordEntry θ ρ) (unitTangent θ) L 1 1 χ =
      (L ^ 4 * ρ * (χ ^ 4 / 6 - χ ^ 3 / 3 + χ ^ 2 / 3 - χ / 6)) • unitNormal θ +
        (L ^ 5 * (χ ^ 5 / 30 - χ ^ 4 / 12 + χ ^ 3 / 6 - χ ^ 2 / 6 + χ / 20)) •
          unitTangent θ := by
  intro L; rw [pertY2_apply, harmonic_pertY2Source_split, pinnedGreenOp_add (by fun_prop)
    (by fun_prop), pinnedGreenOp_quad_y2, pinnedGreenOp_cubic_y2, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Exact second-order time correction $T_2 = L^5 / 20 + L^3 \rho^2 / 2$ for `harmonicForce`. -/
theorem harmonic_pertT2 (θ ρ : ℝ) :
    let L := chordLength ρ
    pertT2 harmonicForce (chordEntry θ ρ) (unitTangent θ) (unitNormal θ) L 1 1 =
      L ^ 5 / 20 + L ^ 3 * ρ ^ 2 / 2 := by
  intro L; by_cases hL : L = 0 <;> [(rw [hL]; simp [pertT2_apply]);
    (rw [pertT2_apply, pertZeroOrderTime_apply, div_one, Real.sqrt_one, mul_one,
       harmonic_pertY2Source_split, harmonic_pertY1Source_split, pinnedGreenOpDerivZero_add_on
         (by fun_prop) (by fun_prop), pinnedGreenOpDerivZero_add_on (by fun_prop) (by fun_prop),
       pinnedGreenOpDerivZero_poly_eq 0 1 (-1) (1 / 3) (fun _ ↦ by ring),
       pinnedGreenOpDerivZero_cubic_y2, pinnedGreenOpDerivZero_const,
       pinnedGreenOpDerivZero_linear_centered]; simp only [smul_smul, inner_add_right,
       inner_add_left, inner_smul_right, real_inner_smul_left, inner_unitTangent_unitNormal,
       real_inner_self_eq_norm_sq, norm_unitTangent, norm_unitNormal]; field_simp [hL]; ring)]

private lemma harmonic_int_fderiv_pertY2 (θ ρ : ℝ) :
    let L := chordLength ρ; let x₀ := chordEntry θ ρ; let τ := unitTangent θ
    (∫ s in (0 : ℝ)..L, fderiv ℝ harmonicForce (x₀ + s • τ) (pertY2 harmonicForce x₀ τ L 1 1
        (s / L)) + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ harmonicForce) (x₀ + s • τ)
          (pertY1 harmonicForce x₀ τ L 1 (s / L)) (pertY1 harmonicForce x₀ τ L 1 (s / L))) =
      ((2 / 45 : ℝ) * L ^ 5 * ρ) • unitNormal θ := by
  intro L x₀ τ; by_cases hL : L = 0 <;> [(rw [hL]; simp);
    (simp_rw [fderiv_fderiv_harmonicForce, zero_apply, smul_zero, add_zero]
     rw [harmonic_int_fderiv_rescale x₀ τ _ hL]; dsimp only [L, x₀, τ]; simp_rw [harmonic_pertY2]
     rw [harmonic_int_poly5_vec 0 (L ^ 4 * ρ / 6) (-(L ^ 4 * ρ / 3)) (L ^ 4 * ρ / 3)
       (-(L ^ 4 * ρ / 6)) 0 (L ^ 5 / 30) (-(L ^ 5 / 12)) (L ^ 5 / 6) (-(L ^ 5 / 6))
       (L ^ 5 / 20) 0 (fun _ ↦ by ring) (fun _ ↦ by ring) (by ring), smul_smul]; congr 1; ring)]

/-- Exact identity $\mathbf{P}[\mathbf{F}] = \frac{1}{8}\,\mathbf{J}_\infty^3$ for
`harmonicForce` across all $(\theta, \rho) \in \mathbb{R}^2$ (`Tomography.tex:771, 807–809`). -/
theorem harmonic_pertP_eq (θ ρ : ℝ) :
    pertP harmonicForce (chordEntry θ ρ) (unitTangent θ) (unitNormal θ) (chordLength ρ) 1 1 =
      (1 / 8 : ℝ) • ((-8 * harmonicChordS ρ ^ 3) • unitNormal θ) := by
  by_cases hL : chordLength ρ = 0 <;>
    [(rw [pertP_apply, harmonicChordS_eq_mul_chordLength, hL]; simp);
     (set L := chordLength ρ
      rw [pertP_apply, harmonic_int_fderiv_pertY2, harmonic_int_fderiv_pertY1,
        harmonic_infVectorRayIntegral, harmonic_pertT1, harmonic_pertT2, div_one, Real.sqrt_one,
        one_mul, smul_smul, smul_smul, smul_smul, harmonicChordS_eq_mul_chordLength, ← add_smul,
        ← add_smul]; congr 1; field_simp [hL]; ring)]

end HarmonicPerturbativeCheck

section HarmonicFBPInversion

private lemma continuous_unitNormal : Continuous unitNormal := by
  rw [unitNormal_def]; exact continuous_subtype_val.comp MeasureTheory.continuous_unitCircleMap

private lemma inner_unitNormal_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) (θ : ℝ) :
    ⟪x, unitNormal θ⟫_ℝ ∈ Set.Ioo (-1 : ℝ) 1 :=
  abs_lt.mp <| (abs_real_inner_le_norm x _).trans_lt (by simpa [norm_unitNormal] using hx)

private lemma deriv_cubicChebyshevPotential_mul_const (c : ℝ) :
    deriv (fun ρ' : ℝ ↦ Complex.cubicChebyshevPotential ρ' * c) =
      Complex.chebyshevPolyWeight (c • (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4)) := by
  ext ρ; rw [((Complex.hasDerivAt_cubicChebyshevPotential ρ).mul_const c).deriv,
    Complex.chebyshevPolyWeight_smul, mul_comm]

private lemma hilbertTransformPV_cubicChebyshev_mul_const (a c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (Complex.hilbertTransformPV (fun ρ : ℝ ↦
        ((deriv (fun ρ' ↦ a * Complex.cubicChebyshevPotential ρ' * c) ρ : ℝ) : ℂ)) t).re =
      a * c * (-6 * t ^ 5 + 6 * t ^ 3 - (3 / 4 : ℝ) * t) := by
  have hev := Complex.hilbertTransformPV_chebyshevPolyWeight_smul (a * c)
    (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4) ht
  rw [← Complex.deriv_cubicChebyshevPotential,
    Complex.hilbertTransformPV_deriv_cubicChebyshevPotential ht, ← Complex.ofReal_mul] at hev
  rw [show (fun ρ' : ℝ ↦ a * Complex.cubicChebyshevPotential ρ' * c) = fun ρ' ↦
      Complex.cubicChebyshevPotential ρ' * (a * c) from funext fun _ ↦ by ring,
    deriv_cubicChebyshevPotential_mul_const, hev, Complex.ofReal_re]

private lemma unitNormal_add_eq (α φ : ℝ) :
    unitNormal (α + φ) = Real.cos φ • unitNormal α + Real.sin φ • unitTangent α := by
  ext i; fin_cases i <;>
    [change (unitNormal (α + φ)).ofLp 0 = _; change (unitNormal (α + φ)).ofLp 1 = _] <;>
    [simp [Real.cos_add]; simp [Real.sin_add]] <;> ring

private lemma exists_polar_unitNormal {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∃ α : ℝ, x = ‖x‖ • unitNormal α := by
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; let u := ‖x‖⁻¹ • x
  have husq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) (show ‖u‖ = 1 by simp [u, norm_smul, inv_mul_cancel₀ hxn])
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
  have hu0 : |u.ofLp 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (u.ofLp 1)]
  let α := if 0 ≤ u.ofLp 1 then Real.arccos (u.ofLp 0) else -Real.arccos (u.ofLp 0)
  suffices hua : unitNormal α = u from ⟨α, by rw [hua]; simp [u, smul_inv_smul₀ hxn]⟩
  ext i; fin_cases i
  · dsimp [α]; split_ifs <;> simp [Real.cos_arccos (abs_le.mp hu0).1 (abs_le.mp hu0).2]
  · have hsq : Real.sqrt (1 - u.ofLp 0 ^ 2) = |u.ofLp 1| := by
      rw [show 1 - u.ofLp 0 ^ 2 = u.ofLp 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    dsimp [α]; split_ifs with h1 <;> [simp [Real.sin_arccos, hsq, abs_of_nonneg h1];
      simp [Real.sin_arccos, hsq, abs_of_neg (not_le.mp h1)]]

private lemma intervalIntegral_cos_poly_sin_zero (r : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi, (-6 * (r * Real.cos φ) ^ 5 + 6 * (r * Real.cos φ) ^ 3 -
      (3 / 4 : ℝ) * (r * Real.cos φ)) * Real.sin φ = 0 := by
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun φ ↦ r ^ 5 * Real.cos φ ^ 6 -
      (3 / 2 : ℝ) * r ^ 3 * Real.cos φ ^ 4 + (3 / 8 : ℝ) * r * Real.cos φ ^ 2) ((-6 *
      (r * Real.cos φ) ^ 5 + 6 * (r * Real.cos φ) ^ 3 - (3 / 4 : ℝ) * (r * Real.cos φ)) *
      Real.sin φ) φ := fun φ _ ↦ (((((Real.hasDerivAt_cos φ).pow 6).const_mul _).sub
        (((Real.hasDerivAt_cos φ).pow 4).const_mul _)).add
        (((Real.hasDerivAt_cos φ).pow 2).const_mul _)).congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]; simp; ring

private lemma intervalIntegral_periodic_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hg : Continuous g) (hper : ∀ θ : ℝ, g (θ + Real.pi) = g θ) (α : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, g θ = ∫ φ in (0 : ℝ)..Real.pi, g (α + φ) := by
  have hi (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  have hsh : ∫ θ in Real.pi..(α + Real.pi), g θ = ∫ θ in (0 : ℝ)..α, g θ := by
    have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := α)
    rw [zero_add] at hc; rw [← hc]; exact intervalIntegral.integral_congr fun θ _ ↦ hper θ
  have heq : ∫ θ in (0 : ℝ)..Real.pi, g θ = ∫ θ in α..(α + Real.pi), g θ :=
    add_left_cancel (a := ∫ θ in (0 : ℝ)..α, g θ) <| by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 α) (hi α (α + Real.pi)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi)
          (hi Real.pi (α + Real.pi)), ← hsh, add_comm]
  rw [heq, intervalIntegral.integral_comp_add_left g α (a := 0) (b := Real.pi), add_zero]

private lemma vecFilteredBackprojection_scale_cubicChebyshevPotential (a : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    vecFilteredBackprojection (fun θ ρ ↦ (a * Complex.cubicChebyshevPotential ρ) • unitNormal θ)
        x = (-(3 * a / 16 : ℝ) * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4)) • x := by
  let p : ℝ → ℝ := fun t ↦ -6 * t ^ 5 + 6 * t ^ 3 - (3 / 4 : ℝ) * t
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ p ⟪x, unitNormal θ⟫_ℝ • unitNormal θ
  have hnu := continuous_unitNormal; have hcont_g : Continuous g := by dsimp [g, p]; fun_prop
  have hfbp_eq : vecFilteredBackprojection (fun θ ρ ↦ (a * Complex.cubicChebyshevPotential ρ) •
      unitNormal θ) x = (a * (2 * Real.pi)⁻¹) • ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    ext i; simp only [vecFilteredBackprojection_apply, scalarFilteredBackprojection_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [show (∫ θ in (0 : ℝ)..Real.pi, g θ).ofLp i = ∫ θ in (0 : ℝ)..Real.pi, (g θ).ofLp i from
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).intervalIntegral_comp_comm
          (μ := volume) (hcont_g.intervalIntegrable 0 Real.pi)).symm,
      mul_comm a, mul_assoc, ← intervalIntegral.integral_const_mul a]
    congr 2; ext θ; rw [hilbertTransformPV_cubicChebyshev_mul_const a ((unitNormal θ).ofLp i)
      (inner_unitNormal_mem_Ioo hx θ)]; dsimp [g, p]; simp; ring
  rw [hfbp_eq]; by_cases hx0 : x = 0
  · subst hx0; simp [g, p]
  · obtain ⟨α, hα⟩ := exists_polar_unitNormal hx0
    have hper (θ : ℝ) : g (θ + Real.pi) = g θ := by
      dsimp [g, p]; rw [unitNormal_add_pi, inner_neg_right, smul_neg, ← neg_smul]; congr 1; ring
    have hga (φ : ℝ) : g (α + φ) = (p (‖x‖ * Real.cos φ) * Real.cos φ) • unitNormal α +
        (p (‖x‖ * Real.cos φ) * Real.sin φ) • unitTangent α := by
      have hin : ⟪x, unitNormal (α + φ)⟫_ℝ = ‖x‖ * Real.cos φ := by
        (conv_lhs => rw [hα]); rw [unitNormal_add_eq, real_inner_smul_left, inner_add_right,
          inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitNormal,
          inner_unitNormal_unitTangent]; ring
      dsimp [g]; rw [hin, unitNormal_add_eq, smul_add, smul_smul, smul_smul]
    have hnorm_val : ∫ φ in (0 : ℝ)..Real.pi, (p (‖x‖ * Real.cos φ) * Real.cos φ) =
        Real.pi * (-(3 / 8 : ℝ) * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4)) * ‖x‖ := by
      have hi (k : ℕ) (c : ℝ) :
          IntervalIntegrable (fun φ ↦ c * Real.cos φ ^ k) volume 0 Real.pi :=
        (continuous_const.mul (Real.continuous_cos.pow k)).intervalIntegrable 0 Real.pi
      rw [show (fun φ : ℝ ↦ p (‖x‖ * Real.cos φ) * Real.cos φ) = fun φ ↦ (-6 * ‖x‖ ^ 5) *
            Real.cos φ ^ 6 + (6 * ‖x‖ ^ 3) * Real.cos φ ^ 4 + (-(3 / 4 : ℝ) * ‖x‖) *
              Real.cos φ ^ 2 from funext fun _ ↦ by dsimp [p]; ring,
        intervalIntegral.integral_add ((hi 6 _).add (hi 4 _)) (hi 2 _),
        intervalIntegral.integral_add (hi 6 _) (hi 4 _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_pow (n := 4), integral_cos_pow (n := 2), integral_cos_pow (n := 0)]; simp; ring
    have hiw (w : ℝ → ℝ) (hw : Continuous w) (v : EuclideanSpace ℝ (Fin 2)) :
        IntervalIntegrable (fun φ ↦ (p (‖x‖ * Real.cos φ) * w φ) • v) volume 0 Real.pi :=
      (((by dsimp [p]; fun_prop : Continuous fun φ ↦ p (‖x‖ * Real.cos φ)).mul hw).smul
        continuous_const).intervalIntegrable 0 Real.pi
    rw [intervalIntegral_periodic_shift g hcont_g hper α, intervalIntegral.integral_congr
        fun φ _ ↦ hga φ, intervalIntegral.integral_add (hiw Real.cos Real.continuous_cos _)
        (hiw Real.sin Real.continuous_sin _), intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, intervalIntegral_cos_poly_sin_zero ‖x‖, zero_smul,
      add_zero, hnorm_val, smul_smul, ← mul_assoc, mul_smul, ← hα]
    congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Exact filtered backprojection of $\rho^3 (1 - \rho^2)^{3/2}\,\mathbf{n}(\theta)$ inside the
unit disk, in expanded polynomial form (`Tomography.tex:789`). -/
theorem vecFilteredBackprojection_cubicChebyshevPotential_expanded {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ < 1) :
    vecFilteredBackprojection (fun θ ρ ↦ Complex.cubicChebyshevPotential ρ • unitNormal θ) x =
      (-(3 / 16 : ℝ) * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4)) • x := by
  simpa using vecFilteredBackprojection_scale_cubicChebyshevPotential 1 hx

/-- Exact filtered backprojection of $\rho^3 (1 - \rho^2)^{3/2}\,\mathbf{n}(\theta)$ inside the
unit disk, in factored form (`Tomography.tex:789`). -/
theorem vecFilteredBackprojection_cubicChebyshevPotential {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ < 1) :
    vecFilteredBackprojection (fun θ ρ ↦ Complex.cubicChebyshevPotential ρ • unitNormal θ) x =
      ((3 / 16 : ℝ) * (1 - ‖x‖ ^ 2) * (5 * ‖x‖ ^ 2 - 1)) • x := by
  rw [vecFilteredBackprojection_cubicChebyshevPotential_expanded hx]; congr 1; ring

/-- Exact filtered backprojection $\mathcal{R}^{-1}[\mathbf{J}_\infty^3](\mathbf{x}) =
12(1 - 6 r^2 + 5 r^4)\,\mathbf{x}$ inside the unit disk (`Tomography.tex:793`). -/
theorem vecFilteredBackprojection_harmonicJInf_cube {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ < 1) :
    vecFilteredBackprojection (fun θ ρ ↦ (-8 * harmonicChordS ρ ^ 3) • unitNormal θ) x =
      (12 * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4)) • x := by
  rw [show (fun θ ρ : ℝ ↦ (-8 * harmonicChordS ρ ^ 3) • unitNormal θ) = fun θ ρ ↦ ((-64 : ℝ) *
      Complex.cubicChebyshevPotential ρ) • unitNormal θ from funext₂ fun _ _ ↦ by
        rw [harmonicChordS_cube_eq_cubicChebyshevPotential]; congr 1; ring,
    vecFilteredBackprojection_scale_cubicChebyshevPotential (-64) hx]; congr 1; norm_num

/-- Exact second-order perturbative correction field $\mathbf{G}_2[\mathbf{F}](\mathbf{x}) =
\frac{3}{2}(1 - 6 r^2 + 5 r^4)\,\mathbf{x}$ inside the unit disk (`Tomography.tex:809–810`). -/
theorem harmonic_pertG2_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    pertG2 harmonicForce 1 1 x = ((3 / 2 : ℝ) * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4)) • x := by
  rw [pertG2_apply, show (fun θ ρ : ℝ ↦ pertP harmonicForce (chordEntry θ ρ) (unitTangent θ)
      (unitNormal θ) (chordLength ρ) 1 1) = fun θ ρ ↦ ((-8 : ℝ) *
      Complex.cubicChebyshevPotential ρ) • unitNormal θ from funext₂ fun _ _ ↦ by
        rw [harmonic_pertP_eq, harmonicChordS_cube_eq_cubicChebyshevPotential, smul_smul]
        congr 1; ring, vecFilteredBackprojection_scale_cubicChebyshevPotential (-8) hx]
  congr 1; norm_num

end HarmonicFBPInversion

section HarmonicInversionAndCancellation

/-- Harmonic inversion bound on `‖x‖ ≤ 1` (`Tomography.tex:816–821`): for $v > 1$, if
$\|\mathbf{F}_v - (\mathbf{F} + v^{-4}\mathbf{G}_2[\mathbf{F}])\| \le C v^{-8}$, rescaling
$\mathbf{F}_v$ by $(1 - \frac{3}{4 v^4}(1 - 6 r^2 + 5 r^4))^{-1}$ errors by $\le 4 C v^{-8}$. -/
theorem harmonic_effectiveField_inversion_bound {x F_v : EuclideanSpace ℝ (Fin 2)} {v C : ℝ}
    (hx : ‖x‖ ≤ 1) (hv : 1 < v)
    (hFv : ‖F_v - (harmonicForce x +
        (1 / v ^ 4) • (((3 / 2 : ℝ) * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4)) • x))‖ ≤ C / v ^ 8) :
    ‖(1 - 3 / (4 * v ^ 4) * (1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4))⁻¹ • F_v -
        harmonicForce x‖ ≤ 4 * C / v ^ 8 := by
  let q := 1 - 6 * ‖x‖ ^ 2 + 5 * ‖x‖ ^ 4; let d := 1 - 3 / (4 * v ^ 4) * q
  have hq : q ≤ 1 := by nlinarith [norm_nonneg x, show ‖x‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg x]]
  have hterm : 3 / (4 * v ^ 4) * q ≤ 3 / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [one_lt_pow₀ hv (by norm_num : 4 ≠ 0)]
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_inv : d⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ hd_pos).mpr (by dsimp [d]; linarith)
  have htarget : harmonicForce x + (1 / v ^ 4) • (((3 / 2 : ℝ) * q) • x) = d • harmonicForce x := by
    rw [harmonicForce_apply, smul_smul, smul_smul, ← add_smul]; congr 1; dsimp [d]; ring
  rw [show d⁻¹ • F_v - harmonicForce x = d⁻¹ • (F_v - d • harmonicForce x) by
      rw [smul_sub, inv_smul_smul₀ hd_pos.ne'], norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd_pos), ← htarget]
  exact (mul_le_mul hd_inv hFv (norm_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma measurableSet_abs_sub_ge (t δ : ℝ) : MeasurableSet {ρ : ℝ | δ ≤ |t - ρ|} :=
  measurableSet_le measurable_const
    (continuous_abs.comp (continuous_const.sub continuous_id)).measurable

private lemma tendsto_hilbertTransformPV_chebyshevPolyWeight (p : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ ρ in {ρ : ℝ | δ ≤ |t - ρ|},
        (Complex.chebyshevPolyWeight p ρ : ℂ) / ((t - ρ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.hilbertTransformPV (fun ρ ↦ (Complex.chebyshevPolyWeight p ρ : ℂ)) t)) := by
  have hp := Complex.tendsto_pv_chebyshevPolyWeight p ht
  rw [show Complex.hilbertTransformPV (fun ρ ↦ (Complex.chebyshevPolyWeight p ρ : ℂ)) t =
      ((Complex.hilbertTransformPV (fun ρ ↦ (Complex.chebyshevPolyWeight p ρ : ℂ)) t).re : ℂ)
    from Complex.ext rfl (by rw [Complex.ofReal_im, hp.2])]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hp.1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))] with δ hδ
  let f : ℝ → ℂ := fun ρ ↦ (Complex.chebyshevPolyWeight p ρ : ℂ) / ((t - ρ : ℝ) : ℂ)
  have hint (a b : ℝ) (htn : t ∉ Set.Icc a b) : IntegrableOn f (Set.Icc a b) :=
    ((Complex.continuous_ofReal.comp (Complex.continuous_chebyshevPolyWeight p)).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      fun ρ hρ ↦ Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr
        (ne_of_mem_of_not_mem hρ htn).symm)).integrableOn_Icc
  have hsub : Set.Icc (-1) (t - δ) ∪ Set.Icc (t + δ) 1 ⊆ {ρ : ℝ | δ ≤ |t - ρ|} :=
    fun _ h ↦ Set.mem_ofPred.mpr <| le_abs.mpr <|
      h.elim (fun h1 ↦ .inl (by linarith [h1.2])) (fun h2 ↦ .inr (by linarith [h2.1]))
  have hdiff : ∀ ρ ∈ {ρ : ℝ | δ ≤ |t - ρ|} \ (Set.Icc (-1) (t - δ) ∪ Set.Icc (t + δ) 1),
      f ρ = 0 := fun ρ ⟨(hρT : δ ≤ |t - ρ|), hρn⟩ ↦ by
    have h1 : 1 < |ρ| := not_le.mp fun hle ↦ hρn <| by
      rcases le_abs.mp hρT with h | h <;> [left; right] <;> constructor <;> linarith [abs_le.mp hle]
    dsimp [f]; rw [Complex.chebyshevPolyWeight_of_one_lt_abs p h1, Complex.ofReal_zero, zero_div]
  change _ = (Real.pi : ℂ)⁻¹ * ∫ ρ in {ρ : ℝ | δ ≤ |t - ρ|}, f ρ
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_abs_sub_ge t δ) hsub hdiff,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1, hδ.1])
      measurableSet_Icc (hint (-1) (t - δ) fun h ↦ by linarith [h.2, hδ.1])
      (hint (t + δ) 1 fun h ↦ by linarith [h.1, hδ.1]),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [(lt_min_iff.mp hδ.2).1]),
    ← intervalIntegral.integral_of_le (by linarith [(lt_min_iff.mp hδ.2).2])]
  simp only [f, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add,
    ← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.chebyshevPolyWeight_eq_mul_sqrt]

private lemma integrableOn_cauchy_trunc_of_compact {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : Continuous u) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun ρ : ℝ ↦ u ρ / ((t - ρ : ℝ) : ℂ)) {ρ : ℝ | δ ≤ |t - ρ|} := by
  refine ((hu.integrable_of_hasCompactSupport (μ := volume) hsupp).norm.const_mul
    δ⁻¹).integrableOn.mono' ((hu.continuousOn.div (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_id)).continuousOn fun ρ hρ ↦ Complex.ofReal_ne_zero.mpr
        (abs_pos.mp (hδ.trans_le hρ))).aestronglyMeasurable (measurableSet_abs_sub_ge t δ))
    ((ae_restrict_mem (measurableSet_abs_sub_ge t δ)).mono fun ρ hρ ↦ ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hρ) (norm_nonneg _)

/-- Linearity of `vecFilteredBackprojection` when perturbing $\mathbf{J}_\infty^3$ by a sinogram
remainder `D` with compactly supported $C^1$ radial derivative inside the unit disk. -/
theorem vecFilteredBackprojection_harmonicJInf_cube_add
    {D : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1)
    (hd : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      DifferentiableAt ℝ (fun ρ' ↦ D θ ρ' i) ρ)
    (hs : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasCompactSupport (deriv fun ρ' ↦ D θ ρ' i))
    (hc : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv fun ρ' ↦ D θ ρ' i))
    (hi : ∀ i : Fin 2, IntervalIntegrable (fun θ ↦ (Complex.hilbertTransformPV (fun ρ ↦
      ((deriv (fun ρ' ↦ D θ ρ' i) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re) volume 0 Real.pi) :
    vecFilteredBackprojection (fun θ ρ ↦ (-8 * harmonicChordS ρ ^ 3) • unitNormal θ + D θ ρ) x =
      vecFilteredBackprojection (fun θ ρ ↦ (-8 * harmonicChordS ρ ^ 3) • unitNormal θ) x +
        vecFilteredBackprojection D x := by
  ext i; simp only [PiLp.add_apply, vecFilteredBackprojection_apply]
  let fJ : ℝ → ℝ → ℝ := fun θ ρ ↦ ((-8 * harmonicChordS ρ ^ 3) • unitNormal θ).ofLp i
  change scalarFilteredBackprojection (fun θ ρ ↦ fJ θ ρ + D θ ρ i) x =
    scalarFilteredBackprojection fJ x + scalarFilteredBackprojection (fun θ ρ ↦ D θ ρ i) x
  have hnu := continuous_unitNormal
  have hnu_i := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp hnu
  have hJ_eq (θ : ℝ) : fJ θ = fun ρ' ↦ Complex.cubicChebyshevPotential ρ' *
      (-64 * (unitNormal θ).ofLp i) := funext fun _ ↦ by
    dsimp [fJ]; rw [harmonicChordS_cube_eq_cubicChebyshevPotential]; ring
  have hi₁ : IntervalIntegrable (fun θ ↦ (Complex.hilbertTransformPV (fun ρ ↦
      ((deriv (fJ θ) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re) volume 0 Real.pi := by
    simp_rw [fun θ ↦ show (Complex.hilbertTransformPV (fun ρ ↦ ((deriv (fJ θ) ρ : ℝ) : ℂ))
        ⟪x, unitNormal θ⟫_ℝ).re = -64 * (unitNormal θ).ofLp i * (-6 * ⟪x, unitNormal θ⟫_ℝ ^ 5 +
          6 * ⟪x, unitNormal θ⟫_ℝ ^ 3 - (3 / 4 : ℝ) * ⟪x, unitNormal θ⟫_ℝ) from by
      simpa [hJ_eq θ] using hilbertTransformPV_cubicChebyshev_mul_const 1
        (-64 * (unitNormal θ).ofLp i) (inner_unitNormal_mem_Ioo hx θ)]
    exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [scalarFilteredBackprojection_apply, scalarFilteredBackprojection_apply,
    scalarFilteredBackprojection_apply, ← mul_add, ← intervalIntegral.integral_add hi₁ (hi i)]
  congr 1; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  let p : Polynomial ℝ := (-64 * (unitNormal θ).ofLp i) •
    (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4)
  let u₁ : ℝ → ℂ := fun ρ ↦ (Complex.chebyshevPolyWeight p ρ : ℂ)
  let u₂ : ℝ → ℂ := fun ρ ↦ ((deriv (fun ρ' ↦ D θ ρ' i) ρ : ℝ) : ℂ)
  have hJ_deriv : (fun ρ : ℝ ↦ ((deriv (fJ θ) ρ : ℝ) : ℂ)) = u₁ :=
    funext fun ρ ↦ by rw [hJ_eq θ, deriv_cubicChebyshevPotential_mul_const]
  have hsum : (fun ρ : ℝ ↦ ((deriv (fun ρ' ↦ fJ θ ρ' + D θ ρ' i) ρ : ℝ) : ℂ)) =
      fun ρ ↦ u₁ ρ + u₂ ρ := funext fun ρ ↦ by
    rw [show (fun ρ' ↦ fJ θ ρ' + D θ ρ' i) = fJ θ + fun ρ' ↦ D θ ρ' i from rfl,
      deriv_add (hJ_eq θ ▸ ((Complex.hasDerivAt_cubicChebyshevPotential ρ).mul_const
        _).differentiableAt) (hd i θ hθ ρ), Complex.ofReal_add, congrFun hJ_deriv ρ]
  have hu2_s := (hs i θ hθ).comp_left Complex.ofReal_zero
  have hu2_c := Complex.ofRealCLM.contDiff.comp (hc i θ hθ)
  have hPV : Complex.hilbertTransformPV (fun ρ ↦ u₁ ρ + u₂ ρ) ⟪x, unitNormal θ⟫_ℝ =
      Complex.hilbertTransformPV u₁ ⟪x, unitNormal θ⟫_ℝ +
        Complex.hilbertTransformPV u₂ ⟪x, unitNormal θ⟫_ℝ := by
    have ht2 := Complex.tendsto_hilbertTransformPV_trunc hu2_s hu2_c ⟪x, unitNormal θ⟫_ℝ
    rw [← Complex.hilbertTransformPV_eq_folded_integral hu2_s hu2_c] at ht2
    rw [Complex.hilbertTransformPV_def]
    refine (((tendsto_hilbertTransformPV_chebyshevPolyWeight p
      (inner_unitNormal_mem_Ioo hx θ)).add ht2).congr'
      (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)).limUnder_eq
    rw [← mul_add]
    change (Real.pi : ℂ)⁻¹ * ((∫ ρ in _, u₁ ρ / ((⟪x, unitNormal θ⟫_ℝ - ρ : ℝ) : ℂ)) +
      ∫ ρ in _, u₂ ρ / ((⟪x, unitNormal θ⟫_ℝ - ρ : ℝ) : ℂ)) = _
    rw [← integral_add (integrableOn_cauchy_trunc_of_compact (u := u₁)
      ((Complex.hasCompactSupport_chebyshevPolyWeight p).comp_left Complex.ofReal_zero)
      (Complex.continuous_ofReal.comp (Complex.continuous_chebyshevPolyWeight p)) _ hδ)
      (integrableOn_cauchy_trunc_of_compact (u := u₂) hu2_s hu2_c.continuous _ hδ)]
    congr 2; ext ρ; exact (add_div _ _ _).symm
  rw [hsum, hJ_deriv, hPV, Complex.add_re]

private lemma hasCompactSupport_of_abs_gt {α : Type*} [Zero α] {f : ℝ → α} {R : ℝ}
    (hf : ∀ ρ : ℝ, R < |ρ| → f ρ = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun ρ hρ ↦
    by_contra fun hm ↦ Function.mem_support.mp hρ (hf ρ (not_le.mp (hm ∘ abs_le.mp)))

private lemma norm_hilbertTransformPV_le {u : ℝ → ℂ} {R B₁ B₂ : ℝ} (hR : 0 ≤ R) (hB₁ : 0 ≤ B₁)
    (hsupp : ∀ ρ : ℝ, R < |ρ| → u ρ = 0) (hu : ContDiff ℝ 1 u)
    (hu_bd : ∀ ρ : ℝ, ‖u ρ‖ ≤ B₁) (hdu_bd : ∀ ρ : ℝ, ‖deriv u ρ‖ ≤ B₂) (t : ℝ) :
    ‖Complex.hilbertTransformPV u t‖ ≤ Real.pi⁻¹ * (2 * B₂ + 2 * B₁ * (|t| + R)) := by
  rw [Complex.hilbertTransformPV_eq_folded_integral (hasCompactSupport_of_abs_gt hsupp) hu t,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  let g : ℝ → ℂ := fun s ↦ (u (t - s) - u (t + s)) / (s : ℂ); let M : ℝ := |t| + R
  have hind (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      Integrable ((Set.Ioc a b).indicator fun _ ↦ c) ∧
        ∫ s in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator (fun _ ↦ c) s = c * (b - a) :=
    ⟨(integrableOn_const (C := c) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc, by rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right fun _ hs ↦ ha.trans_lt (Set.mem_Ioc.mp hs).1,
        ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm]⟩
  obtain ⟨hi1, he1⟩ := hind 0 1 (2 * B₂) le_rfl zero_le_one
  obtain ⟨hi2, he2⟩ := hind 1 (1 + M) (2 * B₁) zero_le_one (by dsimp [M]; linarith [abs_nonneg t])
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    ((hu.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu.continuous.comp (continuous_const.add continuous_id))).continuousOn.div
      Complex.continuous_ofReal.continuousOn fun _ hs ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), ‖g s‖ ≤ (Set.Ioc 0 1).indicator (fun _ ↦ 2 * B₂) s +
      (Set.Ioc 1 (1 + M)).indicator (fun _ ↦ 2 * B₁) s := fun s (hs : 0 < s) ↦ by
    dsimp [g]; simp only [Set.indicator_apply, Set.mem_Ioc]; by_cases hs1 : s ≤ 1
    · simp only [hs, hs1, and_self, ↓reduceIte, hs1.not_gt, false_and, add_zero, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
      have hl := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦
        hu.differentiable one_ne_zero z) (fun z _ ↦ hdu_bd z) convex_univ
        (mem_univ (t + s)) (mem_univ (t - s))
      rw [Real.norm_eq_abs, show t - s - (t + s) = -(2 * s) by ring, abs_neg,
        abs_of_pos (by positivity)] at hl; linarith
    · have h1s : ¬ (0 < s ∧ s ≤ 1) := fun h ↦ hs1 h.2
      by_cases hs2 : s ≤ 1 + M
      · simp only [h1s, ↓reduceIte, not_le.mp hs1, hs2, and_self, zero_add, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
        nlinarith [norm_sub_le (u (t - s)) (u (t + s)), hu_bd (t - s), hu_bd (t + s)]
      · simp only [h1s, ↓reduceIte, not_le.mp hs1, hs2, and_false, add_zero]; dsimp [M] at hs2
        rw [hsupp _ (by linarith [neg_le_abs (t - s), le_abs_self t]),
          hsupp _ (by linarith [le_abs_self (t + s), neg_le_abs t]), sub_self, zero_div, norm_zero]
  have hg_int : IntegrableOn g (Set.Ioi 0) := (hi1.add hi2).integrableOn.mono'
    (hg_cont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  exact (norm_integral_le_integral_norm g).trans ((setIntegral_mono_on hg_int.norm
    (hi1.add hi2).integrableOn measurableSet_Ioi hpt).trans_eq (by
    simp only [Pi.add_apply]; rw [integral_add hi1.integrableOn hi2.integrableOn, he1, he2]; ring))

/-- Explicit uniform bound on `vecFilteredBackprojection D x` in terms of uniform $C^0$ and $C^1$
bounds on $\partial_\rho D$ supported in $[-R, R]$. -/
theorem norm_vecFilteredBackprojection_le
    {D : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {R B₁ B₂ : ℝ} (hR : 0 ≤ R) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hsupp : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      R < |ρ| → deriv (fun ρ' ↦ D θ ρ' i) ρ = 0)
    (hc : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv fun ρ' ↦ D θ ρ' i))
    (hb₁ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      |deriv (fun ρ' ↦ D θ ρ' i) ρ| ≤ B₁)
    (hb₂ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ,
      |deriv (deriv fun ρ' ↦ D θ ρ' i) ρ| ≤ B₂) :
    ‖vecFilteredBackprojection D x‖ ≤ B₂ + B₁ * (‖x‖ + R) := by
  let K := B₂ + B₁ * (‖x‖ + R); let M := K / Real.pi
  have hcomp (i : Fin 2) : |scalarFilteredBackprojection (fun θ ρ ↦ D θ ρ i) x| ≤ M := by
    rw [scalarFilteredBackprojection_apply, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (C := Real.pi⁻¹ * (2 * K)) (f := fun θ ↦ (Complex.hilbertTransformPV
        (fun ρ ↦ ((deriv (fun ρ' ↦ D θ ρ' i) ρ : ℝ) : ℂ)) ⟪x, unitNormal θ⟫_ℝ).re) fun θ hθ ↦ by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        have hθc : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ.1.le, hθ.2⟩
        have hH := norm_hilbertTransformPV_le hR hB₁ (fun ρ hρ ↦ by simp [hsupp i θ hθc ρ hρ])
          (Complex.ofRealCLM.contDiff.comp (hc i θ hθc))
          (fun ρ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hb₁ i θ hθc ρ)
          (fun ρ ↦ by
            change ‖deriv (Complex.ofRealCLM ∘ deriv fun ρ' ↦ D θ ρ' i) ρ‖ ≤ B₂
            rw [(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ (((hc i θ hθc).differentiable
              one_ne_zero) ρ).hasDerivAt).deriv, Complex.ofRealCLM_apply, Complex.norm_real,
              Real.norm_eq_abs]; exact hb₂ i θ hθc ρ) ⟪x, unitNormal θ⟫_ℝ
        exact (Complex.abs_re_le_norm _).trans <| hH.trans <| by
          dsimp [K]; rw [mul_assoc 2 B₁, ← mul_add 2]; gcongr
          simpa [norm_unitNormal] using abs_real_inner_le_norm x (unitNormal θ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hint
    exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (by dsimp [M]; field_simp [Real.pi_ne_zero])
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [vecFilteredBackprojection_apply,
    Real.norm_eq_abs]
  have hM : K ^ 2 = Real.pi ^ 2 * M ^ 2 := by dsimp [M]; field_simp [Real.pi_ne_zero]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hcomp 0) 2, pow_le_pow_left₀ (abs_nonneg _)
    (hcomp 1) 2, show (2 : ℝ) ≤ Real.pi ^ 2 by nlinarith [Real.pi_gt_three], sq_nonneg M]

/-- Single-iteration cancellation for `harmonicForce` (`Tomography.tex:825–828`): subtracting
$\frac{1}{8 v^4}\mathcal{R}^{-1}[\|\mathbf{J}_v\|^2 \mathbf{J}_v]$ from $\mathbf{F}_v$ cancels
the $O(v^{-4})$ bias to $O(v^{-8})$ when $\|\mathbf{J}_v\|^2\mathbf{J}_v - \mathbf{J}_\infty^3$
has $O(v^{-4})$ $C^1$-controlled radial derivative supported in $[-1, 1]$. -/
theorem harmonic_single_iteration_cancel
    {x F_v : EuclideanSpace ℝ (Fin 2)} {J_v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {v C_F M₁ M₂ : ℝ} (hx : ‖x‖ < 1) (hv : 0 < v)
    (hFv : ‖F_v - (harmonicForce x + (1 / v ^ 4) • pertG2 harmonicForce 1 1 x)‖ ≤ C_F / v ^ 8)
    (hd : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, DifferentiableAt ℝ (fun ρ' ↦
      (‖J_v θ ρ'‖ ^ 2 • J_v θ ρ' - (-8 * harmonicChordS ρ' ^ 3) • unitNormal θ).ofLp i) ρ)
    (hsupp : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, 1 < |ρ| → deriv (fun ρ' ↦
      (‖J_v θ ρ'‖ ^ 2 • J_v θ ρ' - (-8 * harmonicChordS ρ' ^ 3) • unitNormal θ).ofLp i) ρ = 0)
    (hc : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ContDiff ℝ 1 (deriv fun ρ' ↦
      (‖J_v θ ρ'‖ ^ 2 • J_v θ ρ' - (-8 * harmonicChordS ρ' ^ 3) • unitNormal θ).ofLp i))
    (hb₁ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, |deriv (fun ρ' ↦
      (‖J_v θ ρ'‖ ^ 2 • J_v θ ρ' - (-8 * harmonicChordS ρ' ^ 3) • unitNormal θ).ofLp i) ρ| ≤
      M₁ / v ^ 4)
    (hb₂ : ∀ i : Fin 2, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ ρ : ℝ, |deriv (deriv fun ρ' ↦
      (‖J_v θ ρ'‖ ^ 2 • J_v θ ρ' - (-8 * harmonicChordS ρ' ^ 3) • unitNormal θ).ofLp i) ρ| ≤
      M₂ / v ^ 4)
    (hi : ∀ i : Fin 2, IntervalIntegrable (fun θ ↦ (Complex.hilbertTransformPV (fun ρ ↦
      ((deriv (fun ρ' ↦ (‖J_v θ ρ'‖ ^ 2 • J_v θ ρ' -
        (-8 * harmonicChordS ρ' ^ 3) • unitNormal θ).ofLp i) ρ : ℝ) : ℂ))
      ⟪x, unitNormal θ⟫_ℝ).re) volume 0 Real.pi) :
    ‖(F_v - (1 / (8 * v ^ 4)) •
        vecFilteredBackprojection (fun θ ρ ↦ ‖J_v θ ρ‖ ^ 2 • J_v θ ρ) x) -
      harmonicForce x‖ ≤ (C_F + (M₂ + 2 * M₁) / 8) / v ^ 8 := by
  let D : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ρ ↦
    ‖J_v θ ρ‖ ^ 2 • J_v θ ρ - (-8 * harmonicChordS ρ ^ 3) • unitNormal θ
  have hM1 : 0 ≤ M₁ / v ^ 4 := (abs_nonneg _).trans (hb₁ 0 0 ⟨le_rfl, Real.pi_pos.le⟩ 0)
  have hM2 : 0 ≤ M₂ / v ^ 4 := (abs_nonneg _).trans (hb₂ 0 0 ⟨le_rfl, Real.pi_pos.le⟩ 0)
  have hD_term : ‖(1 / (8 * v ^ 4)) • vecFilteredBackprojection D x‖ ≤
      ((M₂ + 2 * M₁) / 8) / v ^ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_vecFilteredBackprojection_le zero_le_one hM1 hM2 hsupp
      hc hb₁ hb₂).trans (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith : ‖x‖ + 1 ≤ 2)
        hM1) (M₂ / v ^ 4))) (by positivity)).trans_eq (by field_simp [hv.ne'])
  rw [show (F_v - (1 / (8 * v ^ 4)) •
        vecFilteredBackprojection (fun θ ρ ↦ ‖J_v θ ρ‖ ^ 2 • J_v θ ρ) x) - harmonicForce x =
      (F_v - (harmonicForce x + (1 / v ^ 4) • pertG2 harmonicForce 1 1 x)) -
        (1 / (8 * v ^ 4)) • vecFilteredBackprojection D x by
    rw [show (fun θ ρ ↦ ‖J_v θ ρ‖ ^ 2 • J_v θ ρ) = fun θ ρ ↦ (-8 * harmonicChordS ρ ^ 3) •
        unitNormal θ + D θ ρ from funext₂ fun θ ρ ↦ by dsimp [D]; module,
      vecFilteredBackprojection_harmonicJInf_cube_add hx hd
        (fun i θ hθ ↦ hasCompactSupport_of_abs_gt (hsupp i θ hθ)) hc hi,
      vecFilteredBackprojection_harmonicJInf_cube hx, harmonic_pertG2_eq hx, smul_add, smul_smul,
      smul_smul, ← mul_assoc,
      show 1 / (8 * v ^ 4) * 12 = 1 / v ^ 4 * (3 / 2) by field_simp [hv.ne']; ring]; module]
  exact (norm_sub_le _ _).trans ((add_le_add hFv hD_term).trans_eq (by ring))

end HarmonicInversionAndCancellation
end Papers.arxiv_2608_13105
