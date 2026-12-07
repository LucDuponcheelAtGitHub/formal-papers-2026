module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2601_02540.ContinuousSGN

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Solitary-Wave Solution of the Classical 2D SGN System

Analytical solitary-wave benchmark of Section 5 and Section 6.1.1
(`Hyp_SGN_2D__arXiv.tex:937-948, 1072-1096`, Eq. (5.1)--Eq. (5.2)) of `arXiv:2601.02540v2`,
verified under standard Lean axioms:

1. **Solitary-wave profile** (`solitonWaveNumber`, `solitonSpeed`, `solitonHeight`,
   `solitonVelocityX`): wave number $\kappa$, propagation speed $C$, strictly positive $C^\infty$
   water height $h_{\mathrm{sol}}(t, x, y)$, and horizontal velocity $u_{\mathrm{sol}}(t, x, y)$.
2. **Exact classical 2D SGN solution and energy conservation**
   (`soliton_satisfiesClassical2DSGNAt`, `soliton_energy_conservation`): exact satisfaction of
   the classical 2D SGN equations over flat bathymetry $b = 0$ and continuous energy conservation.
-/

public section

namespace Papers.arxiv_2601_02540

/-- Wave number $\kappa = \sqrt{\frac{3\varepsilon}{4 h_\infty^2 (1 + \varepsilon)}}$ of the SGN
solitary wave. -/
noncomputable def solitonWaveNumber (h_inf ε : ℝ) : ℝ :=
  Real.sqrt (3 * ε / (4 * h_inf ^ 2 * (1 + ε)))

theorem solitonWaveNumber_def (h_inf ε : ℝ) :
    solitonWaveNumber h_inf ε = Real.sqrt (3 * ε / (4 * h_inf ^ 2 * (1 + ε))) := by rfl

/-- Propagation speed $C = \sqrt{g h_\infty (1 + \varepsilon)}$ of the SGN solitary wave. -/
noncomputable def solitonSpeed (g h_inf ε : ℝ) : ℝ := Real.sqrt (g * h_inf * (1 + ε))

theorem solitonSpeed_def (g h_inf ε : ℝ) :
    solitonSpeed g h_inf ε = Real.sqrt (g * h_inf * (1 + ε)) := by rfl

/-- Solitary-wave water height
$h_{\mathrm{sol}}(t, x, y) = h_\infty (1 + \varepsilon / \cosh^2(\kappa (x - C t)))$. -/
noncomputable def solitonHeight (g h_inf ε : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ h_inf * (1 + ε /
    (Real.cosh (solitonWaveNumber h_inf ε * (p.2.1 - solitonSpeed g h_inf ε * p.1))) ^ 2)

theorem solitonHeight_def (g h_inf ε : ℝ) :
    solitonHeight g h_inf ε = fun p ↦ h_inf * (1 + ε /
      (Real.cosh (solitonWaveNumber h_inf ε * (p.2.1 - solitonSpeed g h_inf ε * p.1))) ^ 2) := by
  rfl

@[simp, grind =]
theorem solitonHeight_apply (g h_inf ε t x y : ℝ) :
    solitonHeight g h_inf ε (t, x, y) = h_inf * (1 + ε /
      (Real.cosh (solitonWaveNumber h_inf ε * (x - solitonSpeed g h_inf ε * t))) ^ 2) := by rfl

/-- Solitary-wave horizontal velocity
$u_{\mathrm{sol}}(t, x, y) = C (1 - h_\infty / h_{\mathrm{sol}}(t, x, y))$. -/
noncomputable def solitonVelocityX (g h_inf ε : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ solitonSpeed g h_inf ε * (1 - h_inf / solitonHeight g h_inf ε p)

theorem solitonVelocityX_def (g h_inf ε : ℝ) :
    solitonVelocityX g h_inf ε =
      fun p ↦ solitonSpeed g h_inf ε * (1 - h_inf / solitonHeight g h_inf ε p) := by rfl

@[simp, grind =]
theorem solitonVelocityX_apply (g h_inf ε t x y : ℝ) :
    solitonVelocityX g h_inf ε (t, x, y) =
      solitonSpeed g h_inf ε * (1 - h_inf / solitonHeight g h_inf ε (t, x, y)) := by rfl

/-- Strict positivity $0 < h_{\mathrm{sol}}(p)$ everywhere on spacetime. -/
theorem solitonHeight_pos (g : ℝ) {h_inf ε : ℝ} (hh_inf : 0 < h_inf) (hε : 0 < ε)
    (p : ℝ × ℝ × ℝ) : 0 < solitonHeight g h_inf ε p := by
  rcases p with ⟨t, x, y⟩; rw [solitonHeight_apply]
  have hdiv : 0 < ε / (Real.cosh (solitonWaveNumber h_inf ε *
      (x - solitonSpeed g h_inf ε * t))) ^ 2 := div_pos hε (pow_pos (Real.cosh_pos _) 2)
  nlinarith

/-- Smoothness ($C^\infty$) of the solitary-wave height and velocity fields. -/
theorem contDiff_solitonFields (g : ℝ) {h_inf ε : ℝ} (hh_inf : 0 < h_inf) (hε : 0 < ε)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (solitonHeight g h_inf ε) ∧ ContDiff ℝ n (solitonVelocityX g h_inf ε) := by
  have harg : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦
      solitonWaveNumber h_inf ε * (p.2.1 - solitonSpeed g h_inf ε * p.1)) :=
    contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst))
  have hh_cd : ContDiff ℝ n (solitonHeight g h_inf ε) := by
    rw [solitonHeight_def]
    exact contDiff_const.mul (contDiff_const.add
      (contDiff_const.div ((Real.contDiff_cosh.comp harg).pow 2)
        (fun _ ↦ (pow_pos (Real.cosh_pos _) 2).ne')))
  refine ⟨hh_cd, ?_⟩; rw [solitonVelocityX_def]
  exact contDiff_const.mul (contDiff_const.sub
    (contDiff_const.div hh_cd (fun p ↦ (solitonHeight_pos g hh_inf hε p).ne')))

/-- Non-constancy of the solitary-wave profile in space. -/
theorem solitonHeight_nonconstant (g : ℝ) {h_inf ε : ℝ} (hh_inf : 0 < h_inf) (hε : 0 < ε) :
    solitonHeight g h_inf ε (0, 0, 0) ≠
      solitonHeight g h_inf ε (0, (solitonWaveNumber h_inf ε)⁻¹, 0) := by
  have hκ_pos : 0 < solitonWaveNumber h_inf ε := by
    rw [solitonWaveNumber_def]; exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))
  simp only [solitonHeight_apply, mul_zero, sub_zero, mul_inv_cancel₀ hκ_pos.ne',
    Real.cosh_zero, one_pow, div_one]
  intro heq
  have h1 : 1 + ε = 1 + ε / (Real.cosh 1) ^ 2 := mul_left_cancel₀ hh_inf.ne' heq
  have hcosh1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hlt : ε / (Real.cosh 1) ^ 2 < ε := div_lt_self hε (by nlinarith)
  linarith

private theorem hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f x * f') x := by
  convert hf.mul hf using 1
  · ext s; simp only [Pi.mul_apply]; ring
  · ring

private theorem hasDerivAt_cube_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s) ^ 3) (3 * (f x) ^ 2 * f') x := by
  convert (hasDerivAt_sq_fun hf).mul hf using 1
  · ext s; simp only [Pi.mul_apply]; ring
  · ring

private theorem hasDerivAt_sechSq (θ : ℝ) :
    HasDerivAt (fun s ↦ 1 / (Real.cosh s) ^ 2) (-2 * Real.sinh θ / (Real.cosh θ) ^ 3) θ := by
  have hc_ne : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hd := (hasDerivAt_const θ (1 : ℝ)).div (hasDerivAt_sq_fun (Real.hasDerivAt_cosh θ))
    (pow_ne_zero 2 hc_ne)
  convert hd using 1; field_simp [hc_ne]; ring

private theorem hasDerivAt_traveling {φ : ℝ → ℝ} {φ' : ℝ} (κ C t x : ℝ)
    (hφ : HasDerivAt φ φ' (κ * (x - C * t))) :
    HasDerivAt (fun τ ↦ φ (κ * (x - C * τ))) (φ' * (-κ * C)) t ∧
      HasDerivAt (fun ξ ↦ φ (κ * (ξ - C * t))) (φ' * κ) x := by
  have hdt : HasDerivAt (fun τ ↦ κ * (x - C * τ)) (-κ * C) t := by
    have h1 := ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul C)).const_mul κ
    convert h1 using 1
    · ext τ; simp only [Pi.sub_apply, id_eq]
    · ring
  have hdx : HasDerivAt (fun ξ ↦ κ * (ξ - C * t)) κ x := by
    have h1 := ((hasDerivAt_id x).sub (hasDerivAt_const x (C * t))).const_mul κ
    convert h1 using 1
    · ext ξ; simp only [Pi.sub_apply, id_eq]
    · ring
  exact ⟨hφ.comp t hdt, hφ.comp x hdx⟩

private theorem soliton_secondMaterialDeriv_h (g : ℝ) {h_inf ε : ℝ}
    (hh_inf : 0 < h_inf) (hε : 0 < ε) (t x y : ℝ) :
    secondMaterialDeriv (solitonVelocityX g h_inf ε) 0 (solitonHeight g h_inf ε) (t, x, y) =
      (solitonSpeed g h_inf ε) ^ 2 * h_inf ^ 4 * ε * (solitonWaveNumber h_inf ε) ^ 2 *
        (4 * (1 / (Real.cosh (solitonWaveNumber h_inf ε * (x - solitonSpeed g h_inf ε * t))) ^ 2) -
          6 * (1 / (Real.cosh (solitonWaveNumber h_inf ε *
            (x - solitonSpeed g h_inf ε * t))) ^ 2) ^ 2 -
          2 * ε * (1 / (Real.cosh (solitonWaveNumber h_inf ε *
            (x - solitonSpeed g h_inf ε * t))) ^ 2) ^ 3) /
        (solitonHeight g h_inf ε (t, x, y)) ^ 3 := by
  set κ := solitonWaveNumber h_inf ε; set C := solitonSpeed g h_inf ε
  let H : ℝ → ℝ := fun s ↦ h_inf * (1 + ε * (1 / (Real.cosh s) ^ 2))
  let φ : ℝ → ℝ := fun s ↦ -C * h_inf ^ 2 * ε * κ * (-2 * Real.sinh s / (Real.cosh s) ^ 3) / H s
  have hdh_eq : materialDeriv (solitonVelocityX g h_inf ε) 0 (solitonHeight g h_inf ε) =
      fun p ↦ φ (κ * (p.2.1 - C * p.1)) := by
    ext ⟨τ, ξ, ζ⟩; set s := κ * (ξ - C * τ)
    have hdH : HasDerivAt H (h_inf * (0 + ε * (-2 * Real.sinh s / (Real.cosh s) ^ 3))) s :=
      ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_sechSq s).const_mul ε)).const_mul h_inf
    rcases hasDerivAt_traveling κ C τ ξ hdH with ⟨hdt, hdx⟩
    have hH_t : (fun r ↦ solitonHeight g h_inf ε (r, ξ, ζ)) = fun r ↦ H (κ * (ξ - C * r)) := by
      ext r; simp [H, solitonHeight_apply, div_eq_mul_inv, κ, C]
    have hH_x : (fun r ↦ solitonHeight g h_inf ε (τ, r, ζ)) = fun r ↦ H (κ * (r - C * τ)) := by
      ext r; simp [H, solitonHeight_apply, div_eq_mul_inv, κ, C]
    have hh0 := (solitonHeight_pos g hh_inf hε (τ, ξ, ζ)).ne'
    have hHs : H s = solitonHeight g h_inf ε (τ, ξ, ζ) := by
      simp [H, s, solitonHeight_apply, div_eq_mul_inv, κ, C]
    rw [materialDeriv_apply, hH_t, hH_x, hdt.deriv, hdx.deriv]
    simp only [solitonHeight_apply, deriv_const, Pi.zero_apply, zero_mul, add_zero,
      solitonVelocityX_apply, φ]
    rw [hHs, ← solitonHeight_apply]; field_simp [hh0]; ring
  set θ := κ * (x - C * t); set S := 1 / (Real.cosh θ) ^ 2
  have hc_ne : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hHθ : H θ = solitonHeight g h_inf ε (t, x, y) := by
    simp [H, θ, solitonHeight_apply, div_eq_mul_inv, κ, C]
  have hh0 := (solitonHeight_pos g hh_inf hε (t, x, y)).ne'
  have hd_num : HasDerivAt (fun s ↦ -2 * Real.sinh s / (Real.cosh s) ^ 3)
      (4 * S - 6 * S ^ 2) θ := by
    have hd1 := ((Real.hasDerivAt_sinh θ).const_mul (-2)).div
      (hasDerivAt_cube_fun (Real.hasDerivAt_cosh θ)) (pow_ne_zero 3 hc_ne)
    convert hd1 using 1; simp only [S]
    have hcs := Real.cosh_sq_sub_sinh_sq θ
    field_simp [hc_ne]; linear_combination 6 * hcs
  have hd_H : HasDerivAt H (h_inf * (0 + ε * (-2 * Real.sinh θ / (Real.cosh θ) ^ 3))) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_sechSq θ).const_mul ε)).const_mul h_inf
  have hd_φ : HasDerivAt φ (-C * h_inf ^ 2 * ε * κ *
      (((4 * S - 6 * S ^ 2) * H θ - (-2 * Real.sinh θ / (Real.cosh θ) ^ 3) *
        (h_inf * (0 + ε * (-2 * Real.sinh θ / (Real.cosh θ) ^ 3)))) / (H θ) ^ 2)) θ := by
    convert (hd_num.div hd_H (hHθ.symm ▸ hh0)).const_mul (-C * h_inf ^ 2 * ε * κ) using 1
    ext s; simp only [φ, Pi.div_apply]; ring
  have hdS_sq : (-2 * Real.sinh θ / (Real.cosh θ) ^ 3) ^ 2 = 4 * S ^ 2 * (1 - S) := by
    simp only [S]; have hcs := Real.cosh_sq_sub_sinh_sq θ
    field_simp [hc_ne]; linear_combination -4 * hcs
  have hh_S : solitonHeight g h_inf ε (t, x, y) = h_inf * (1 + ε * S) := hHθ.symm
  have hvel : solitonVelocityX g h_inf ε (t, x, y) =
      C * (1 - h_inf / solitonHeight g h_inf ε (t, x, y)) := by rw [solitonVelocityX_apply]
  rcases hasDerivAt_traveling κ C t x hd_φ with ⟨hdt, hdx⟩
  rw [secondMaterialDeriv_apply, hdh_eq, materialDeriv_apply]
  change deriv (fun τ ↦ φ (κ * (x - C * τ))) t +
      solitonVelocityX g h_inf ε (t, x, y) * deriv (fun ξ ↦ φ (κ * (ξ - C * t))) x +
      (0 : ℝ) * deriv (fun _ : ℝ ↦ φ (κ * (x - C * t))) y =
    C ^ 2 * h_inf ^ 4 * ε * κ ^ 2 * (4 * S - 6 * S ^ 2 - 2 * ε * S ^ 3) /
      (solitonHeight g h_inf ε (t, x, y)) ^ 3
  rw [hdt.deriv, hdx.deriv, zero_mul, add_zero, hvel, hHθ]
  generalize -2 * Real.sinh θ / (Real.cosh θ) ^ 3 = d_val at hdS_sq ⊢
  generalize (S : ℝ) = s_val at hdS_sq hh_S ⊢
  field_simp [hh0]
  rw [hh_S]
  linear_combination -C ^ 2 * h_inf ^ 2 * ε * κ ^ 2 * hdS_sq

/-- The solitary wave $(h_{\mathrm{sol}}, u_{\mathrm{sol}}, 0)$ over flat bathymetry $b = 0$ is an
exact smooth solution of the classical 2D SGN equations everywhere on $\mathbb{R}^3$. -/
theorem soliton_satisfiesClassical2DSGNAt {g h_inf ε : ℝ}
    (hg : 0 < g) (hh_inf : 0 < h_inf) (hε : 0 < ε) (t x y : ℝ) :
    SatisfiesClassical2DSGNAt g 0 (solitonHeight g h_inf ε)
      (solitonVelocityX g h_inf ε) 0 t x y := by
  set κ := solitonWaveNumber h_inf ε; set C := solitonSpeed g h_inf ε
  have hκ_sq : (solitonWaveNumber h_inf ε) ^ 2 = 3 * ε / (4 * h_inf ^ 2 * (1 + ε)) := by
    rw [solitonWaveNumber_def, Real.sq_sqrt (by positivity)]
  have hC_sq : (solitonSpeed g h_inf ε) ^ 2 = g * h_inf * (1 + ε) := by
    rw [solitonSpeed_def, Real.sq_sqrt (by positivity)]
  have hdb0 : ∀ τ ξ ζ, secondMaterialDeriv (solitonVelocityX g h_inf ε) 0 0 (τ, ξ, ζ) = 0 := by
    intro τ ξ ζ
    have h1 : materialDeriv (solitonVelocityX g h_inf ε) 0 0 = 0 := by
      ext ⟨_, _, _⟩; simp [materialDeriv_apply]
    rw [secondMaterialDeriv_apply, h1]; simp [materialDeriv_apply]
  have hflux : ∀ ξ, solitonHeight g h_inf ε (t, ξ, y) *
        (solitonVelocityX g h_inf ε (t, ξ, y)) ^ 2 +
      classicalSGNPressure g (solitonVelocityX g h_inf ε) 0 0
        (solitonHeight g h_inf ε) (t, ξ, y) =
      (solitonSpeed g h_inf ε) ^ 2 * (solitonHeight g h_inf ε (t, ξ, y) - 2 * h_inf) +
        (1 / 2 : ℝ) * g * h_inf ^ 2 * (3 + 2 * ε) := by
    intro ξ
    set S := 1 / (Real.cosh (solitonWaveNumber h_inf ε * (ξ - solitonSpeed g h_inf ε * t))) ^ 2
    have hh_eq : solitonHeight g h_inf ε (t, ξ, y) = h_inf * (1 + ε * S) := by
      simp [solitonHeight_apply, S, div_eq_mul_inv]
    have hh0 := (solitonHeight_pos g hh_inf hε (t, ξ, y)).ne'
    have h1eS : 1 + ε * S ≠ 0 := fun h0 ↦ hh0 (by rw [hh_eq, h0, mul_zero])
    have h1e : 1 + ε ≠ 0 := by linarith
    have hh_ne : h_inf ≠ 0 := hh_inf.ne'
    rw [classicalSGNPressure_apply, hdb0, mul_zero, add_zero,
      soliton_secondMaterialDeriv_h g hh_inf hε t ξ y, solitonVelocityX_apply]
    change solitonHeight g h_inf ε (t, ξ, y) *
        (solitonSpeed g h_inf ε * (1 - h_inf / solitonHeight g h_inf ε (t, ξ, y))) ^ 2 +
        (g * (solitonHeight g h_inf ε (t, ξ, y)) ^ 2 / 2 +
          (solitonHeight g h_inf ε (t, ξ, y)) ^ 2 / 3 *
            ((solitonSpeed g h_inf ε) ^ 2 * h_inf ^ 4 * ε * (solitonWaveNumber h_inf ε) ^ 2 *
              (4 * S - 6 * S ^ 2 - 2 * ε * S ^ 3) / (solitonHeight g h_inf ε (t, ξ, y)) ^ 3)) = _
    rw [hh_eq]
    have hsq1 : (solitonSpeed g h_inf ε * (1 - h_inf / (h_inf * (1 + ε * S)))) ^ 2 =
        (solitonSpeed g h_inf ε) ^ 2 * (1 - h_inf / (h_inf * (1 + ε * S))) ^ 2 := mul_pow _ _ 2
    rw [hsq1, hκ_sq, hC_sq]; field_simp [hh_ne, h1e, h1eS]; ring
  have hhu_eq : ∀ p, solitonHeight g h_inf ε p * solitonVelocityX g h_inf ε p =
      C * (solitonHeight g h_inf ε p - h_inf) := by
    intro ⟨τ, ξ, ζ⟩; have hh0 := (solitonHeight_pos g hh_inf hε (τ, ξ, ζ)).ne'
    rw [solitonVelocityX_apply]; change _ * (C * _) = _; field_simp [hh0]
  let H : ℝ → ℝ := fun s ↦ h_inf * (1 + ε * (1 / (Real.cosh s) ^ 2))
  set θ := κ * (x - C * t)
  have hdH : HasDerivAt H (h_inf * (0 + ε * (-2 * Real.sinh θ / (Real.cosh θ) ^ 3))) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_sechSq θ).const_mul ε)).const_mul h_inf
  rcases hasDerivAt_traveling κ C t x hdH with ⟨hdt_H, hdx_H⟩
  have hH_t : (fun τ ↦ solitonHeight g h_inf ε (τ, x, y)) = fun τ ↦ H (κ * (x - C * τ)) := by
    ext τ; simp [H, solitonHeight_apply, div_eq_mul_inv, κ, C]
  have hH_x : (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y)) = fun ξ ↦ H (κ * (ξ - C * t)) := by
    ext ξ; simp [H, solitonHeight_apply, div_eq_mul_inv, κ, C]
  have hdt_h : deriv (fun τ ↦ solitonHeight g h_inf ε (τ, x, y)) t =
      -C * deriv (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y)) x := by
    rw [hH_t, hH_x, hdt_H.deriv, hdx_H.deriv]; ring
  have hdx_hu : deriv (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y) *
      solitonVelocityX g h_inf ε (t, ξ, y)) x =
      C * deriv (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y)) x := by
    have heq : (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y) *
        solitonVelocityX g h_inf ε (t, ξ, y)) =
        fun ξ ↦ C * (solitonHeight g h_inf ε (t, ξ, y) - h_inf) := funext fun _ ↦ hhu_eq _
    rw [heq, deriv_const_mul_field, deriv_sub_const]
  have hdt_hu : deriv (fun τ ↦ solitonHeight g h_inf ε (τ, x, y) *
      solitonVelocityX g h_inf ε (τ, x, y)) t =
      -C ^ 2 * deriv (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y)) x := by
    have heq : (fun τ ↦ solitonHeight g h_inf ε (τ, x, y) *
        solitonVelocityX g h_inf ε (τ, x, y)) =
        fun τ ↦ C * (solitonHeight g h_inf ε (τ, x, y) - h_inf) := funext fun _ ↦ hhu_eq _
    rw [heq, deriv_const_mul_field, deriv_sub_const, hdt_h]; ring
  have hdx_flux : deriv (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y) *
        (solitonVelocityX g h_inf ε (t, ξ, y)) ^ 2 +
      classicalSGNPressure g (solitonVelocityX g h_inf ε) 0 0
        (solitonHeight g h_inf ε) (t, ξ, y)) x =
      C ^ 2 * deriv (fun ξ ↦ solitonHeight g h_inf ε (t, ξ, y)) x := by
    rw [funext hflux, deriv_add_const, deriv_const_mul_field, deriv_sub_const]
  have hdy_P : deriv (fun ζ ↦ classicalSGNPressure g (solitonVelocityX g h_inf ε) 0 0
      (solitonHeight g h_inf ε) (t, x, ζ)) y = 0 := by
    have heq : (fun ζ ↦ classicalSGNPressure g (solitonVelocityX g h_inf ε) 0 0
        (solitonHeight g h_inf ε) (t, x, ζ)) =
        fun _ ↦ classicalSGNPressure g (solitonVelocityX g h_inf ε) 0 0
          (solitonHeight g h_inf ε) (t, x, 0) := by
      ext ζ
      rw [classicalSGNPressure_apply, classicalSGNPressure_apply, hdb0, hdb0,
        soliton_secondMaterialDeriv_h g hh_inf hε t x ζ,
        soliton_secondMaterialDeriv_h g hh_inf hε t x 0]
      simp [solitonHeight_apply]
    rw [heq, deriv_const]
  rw [satisfiesClassical2DSGNAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.zero_apply, mul_zero, deriv_const, add_zero, hdt_h, hdx_hu]; ring
  · simp only [Pi.zero_apply, mul_zero, deriv_const, add_zero, hdt_hu, hdx_flux]; ring
  · simp only [Pi.zero_apply, zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      deriv_const, add_zero]
    exact hdy_P

/-- Exact continuous energy conservation law for the solitary-wave solution
$(h_{\mathrm{sol}}, u_{\mathrm{sol}}, 0)$ of the classical 2D SGN equations over flat bathymetry
$b = 0$. -/
theorem soliton_energy_conservation {g h_inf ε : ℝ}
    (hg : 0 < g) (hh_inf : 0 < h_inf) (hε : 0 < ε) (t x y : ℝ) :
    deriv (fun τ ↦ solitonHeight g h_inf ε (τ, x, y) *
        classicalSGNEnergy g (solitonVelocityX g h_inf ε) 0 0
          (solitonHeight g h_inf ε) (τ, x, y)) t +
      deriv (fun ξ ↦ (solitonHeight g h_inf ε (t, ξ, y) *
          classicalSGNEnergy g (solitonVelocityX g h_inf ε) 0 0
            (solitonHeight g h_inf ε) (t, ξ, y) +
        classicalSGNPressure g (solitonVelocityX g h_inf ε) 0 0
          (solitonHeight g h_inf ε) (t, ξ, y)) *
        solitonVelocityX g h_inf ε (t, ξ, y)) x = 0 := by
  rcases contDiff_solitonFields g hh_inf hε 3 with ⟨hh_cd, hu_cd⟩
  have hcons := classical2DSGN_energy_conservation g 0 (solitonHeight g h_inf ε)
    (solitonVelocityX g h_inf ε) 0 t x y contDiff_const hh_cd hu_cd contDiff_const
    (deriv_const t (0 : ℝ)) (soliton_satisfiesClassical2DSGNAt hg hh_inf hε t x y)
  simpa only [Pi.zero_apply, mul_zero, deriv_const, add_zero] using hcons

end Papers.arxiv_2601_02540
