module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "A family of Hurwitz polynomial vector fields in $\mathbb{R}^3$ having non-constant periodic
   orbits", arXiv:2610.09176, https://arxiv.org/abs/2610.09176. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda and Salomón Rebollo-Perdomo,
"A family of Hurwitz polynomial vector fields in R^3 having non-constant periodic orbits",
arXiv:2610.09176 (v2, 2026), https://arxiv.org/abs/2610.09176.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import Papers.arxiv_2610_09176.FamilySymmetry
public import Papers.arxiv_2610_09176.OrbitStability
public import Papers.arxiv_2610_09176.PeriodicOrbit

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical Reduction, Bendixson Exclusion, and Uniqueness of Periodic Orbits

This module completes Lemma 1 of Castañeda and
Rebollo-Perdomo (`arXiv:2610.09176v1`) by proving that for `0 < μ ≤ 588 / 6575`,
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` has **no** non-constant periodic orbits other
than `Papers.arxiv_2610_09176.innerPeriodicCircle` (`γ₁`) and
`Papers.arxiv_2610_09176.outerPeriodicCircle` (`γ₂`).

Following Section 3 (, pp. 8–9) of the source preprint:
1. The `z`-axis `{x = y = 0}` is invariant under the flow of `hurwitzFamilyField μ e` with
   explicit exponential solutions `(0, 0, z₀ e^{-(t - t₀)})`, so any non-constant periodic
   solution remains strictly off the `z`-axis (`x(t)² + y(t)² > 0`).
2. Projecting off the `z`-axis via `(x, y, z) ↦ (√(x² + y²), z)` maps trajectories of
   `hurwitzFamilyField μ e` to trajectories of the reduced planar vector field
   `Papers.arxiv_2610_09176.reducedPlanarField μ` in `{r > 0}`.
3. On `{r > 0}`, the equilibria of `reducedPlanarField μ` are exclusively `(1, -1/10)` and
   `(2, -2/5)`, which correspond to the invariant circles `γ₁` and `γ₂`.
4. For `0 < μ ≤ 588 / 6575`, the divergence of `reducedPlanarField μ` satisfies
   `div X_μ(r, z) = -1 - μ (5 (r² - 25/14)² + 400 z² / 21 - 6575 / 588) ≤ 0` and is strictly
   negative off two points, so Green's theorem / Bendixson's criterion excludes any non-constant
   periodic orbit of `reducedPlanarField μ`.

## Main declarations

* `Papers.arxiv_2610_09176.hurwitzFamilyField_zAxis`,
  `Papers.arxiv_2610_09176.eq_zAxis_exp_of_hasDerivAt_of_xy_zero`,
  `Papers.arxiv_2610_09176.IsPeriodicODESol.radius_sq_pos`: `z`-axis invariance and non-vanishing
  radius along any non-constant periodic trajectory.
* `Papers.arxiv_2610_09176.cylindricalRZProj`,
  `Papers.arxiv_2610_09176.hasDerivAt_cylindricalRZProj_comp`,
  `Papers.arxiv_2610_09176.reducedPlanarField_eq_zero_of_pos`,
  `Papers.arxiv_2610_09176.div_reducedPlanarField_eq`,
  `Papers.arxiv_2610_09176.not_isPeriodicODESol_reducedPlanarField`: cylindrical radial-axial
  reduction, equilibrium classification in `{r > 0}`, and Bendixson exclusion of planar periodic
  orbits for `0 < μ ≤ 588 / 6575`.
* `Papers.arxiv_2610_09176.eq_inner_or_outer_of_isNonconstPeriodicOrbit`,
  `Papers.arxiv_2610_09176.lemma_propiedades_dinamicas`: uniqueness of `γ₁` and `γ₂` and full
  statement of Lemma 1.

## Source correspondence

- Source file: `version-final-v2.tex` (`arXiv:2610.09176v1`).
- Lemma 1 (, lines 333–342) and Section 3 (,
  lines 659–691): `eq_inner_or_outer_of_isNonconstPeriodicOrbit` and `lemma_propiedades_dinamicas`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TauCeti Topology ODE

namespace Papers.arxiv_2610_09176

/-! ### 1. `z`-Axis Invariance and Non-Intersection with Non-Constant Periodic Orbits -/

section ZAxisInvariance

/-- On the `z`-axis `(0, 0, z)`, `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` evaluates to
`(0, 0, -z)`. -/
@[simp, grind =]
theorem hurwitzFamilyField_zAxis (μ e z : ℝ) :
    hurwitzFamilyField μ e (WithLp.toLp 2 ![0, 0, z]) = WithLp.toLp 2 ![0, 0, -z] := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_euclidean3_of_coord {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ c s 0) (v 0) t)
    (h1 : HasDerivAt (fun s ↦ c s 1) (v 1) t)
    (h2 : HasDerivAt (fun s ↦ c s 2) (v 2) t) :
    HasDerivAt c v t := by
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hc_eq : c = fun s ↦ c s 0 • e0 + (c s 1 • e1 + c s 2 • e2) :=
    funext fun s ↦ by ext i; fin_cases i <;> simp [e0, e1, e2]
  have hv_eq : v = v 0 • e0 + (v 1 • e1 + v 2 • e2) := by
    ext i; fin_cases i <;> simp [e0, e1, e2]
  rw [hc_eq, hv_eq]
  exact (h0.smul_const e0).add ((h1.smul_const e1).add (h2.smul_const e2))

/-- Any global solution `c : ℝ → ℝ³` of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` that
meets the `z`-axis at some time `t₀` stays on the `z`-axis for all `t : ℝ` via
`c t = (0, 0, c t₀ 2 * Real.exp (-(t - t₀)))`. -/
theorem eq_zAxis_exp_of_hasDerivAt_of_xy_zero {μ e t₀ : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ t : ℝ, HasDerivAt c (hurwitzFamilyField μ e (c t)) t)
    (hx₀ : c t₀ 0 = 0) (hy₀ : c t₀ 1 = 0) :
    ∀ t : ℝ, c t = WithLp.toLp 2 ![0, 0, c t₀ 2 * Real.exp (-(t - t₀))] := by
  let w : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ WithLp.toLp 2 ![0, 0, c t₀ 2 * Real.exp (-(t - t₀))]
  have hw_t₀ : w t₀ = c t₀ := by
    ext i; fin_cases i
    · exact hx₀.symm
    · exact hy₀.symm
    · simp [w]
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (hurwitzFamilyField μ e (w t)) t := fun t ↦ by
    rw [hurwitzFamilyField_zAxis]
    refine hasDerivAt_euclidean3_of_coord (hasDerivAt_const t 0) (hasDerivAt_const t 0) ?_
    have hexp : HasDerivAt (fun s ↦ c t₀ 2 * Real.exp (-(s - t₀)))
        (c t₀ 2 * (Real.exp (-(t - t₀)) * (-1))) t :=
      (((hasDerivAt_id t).sub_const t₀).neg.exp).const_mul (c t₀ 2)
    convert hexp using 1
    · funext s; dsimp [w]
    · dsimp; ring
  have hF_c1 : ContDiffOn ℝ 1 (hurwitzFamilyField μ e) univ :=
    (contDiff_hurwitzFamilyField μ e (k := 1)).contDiffOn
  have hfwd : ∀ s : ℝ, 0 ≤ s → c (s + t₀) = w (s + t₀) := fun s hs ↦
    eqOn_Ici_of_contDiffOn_open isOpen_univ hF_c1
      (fun u _ ↦ ⟨mem_univ _, ((hc (u + t₀)).comp_add_const u t₀).hasDerivWithinAt⟩)
      (fun u _ ↦ ⟨mem_univ _, ((hw_deriv (u + t₀)).comp_add_const u t₀).hasDerivWithinAt⟩)
      (by simpa only [zero_add] using hw_t₀.symm) hs
  have hbwd : ∀ s : ℝ, 0 ≤ s → c (t₀ - s) = w (t₀ - s) :=
    eqOn_Ici_of_contDiffOn_open isOpen_univ hF_c1.neg
      (fun u _ ↦ ⟨mem_univ _, by
        have hsub : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) u := (hasDerivAt_id u).const_sub t₀
        have hcomp := (hc (t₀ - u)).scomp u hsub
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
          hcomp.hasDerivWithinAt⟩)
      (fun u _ ↦ ⟨mem_univ _, by
        have hsub : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) u := (hasDerivAt_id u).const_sub t₀
        have hcomp := (hw_deriv (t₀ - u)).scomp u hsub
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
          hcomp.hasDerivWithinAt⟩)
      (by simpa only [sub_zero] using hw_t₀.symm)
  intro t
  by_cases ht : t₀ ≤ t
  · simpa only [sub_add_cancel] using hfwd (t - t₀) (sub_nonneg.mpr ht)
  · push Not at ht
    simpa only [sub_sub_cancel] using hbwd (t₀ - t) (sub_nonneg.mpr ht.le)

/-- Every non-constant periodic ODE solution `c` of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` stays strictly outside the `z`-axis at every
time `t : ℝ`. -/
theorem IsPeriodicODESol.radius_sq_pos {μ e T : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsPeriodicODESol (hurwitzFamilyField μ e) T c) (t : ℝ) :
    0 < c t 0 ^ 2 + c t 1 ^ 2 := by
  by_contra hnot
  have hle : c t 0 ^ 2 + c t 1 ^ 2 ≤ 0 := not_lt.mp hnot
  have hx0 : c t 0 = 0 := by nlinarith [sq_nonneg (c t 0), sq_nonneg (c t 1)]
  have hy0 : c t 1 = 0 := by nlinarith [sq_nonneg (c t 0), sq_nonneg (c t 1)]
  have hform := eq_zAxis_exp_of_hasDerivAt_of_xy_zero hc.2.2.2 hx0 hy0
  have hper2 : c (t + T) 2 = c t 2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) (hc.2.1 t)
  rw [hform (t + T), hform t] at hper2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_sub_cancel_left,
    sub_self, neg_zero, Real.exp_zero, mul_one] at hper2
  have hexp_ne : Real.exp (-T) ≠ 1 := ne_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc.1))
  have hz0 : c t 2 = 0 := by
    have hmul : c t 2 * (Real.exp (-T) - 1) = 0 := by linear_combination hper2
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hexp_ne)
  have hc_zero : ∀ s : ℝ, c s = 0 := fun s ↦ by
    rw [hform s, hz0, zero_mul]
    ext i; fin_cases i <;> simp
  obtain ⟨t₁, t₂, hne⟩ := hc.2.2.1
  exact hne ((hc_zero t₁).trans (hc_zero t₂).symm)

end ZAxisInvariance

/-! ### 2. Cylindrical Radial-Axial Reduction and Divergence of `reducedPlanarField` -/

section CylindricalReduction

/-- Cylindrical radial-axial projection `(x, y, z) ↦ (√(x² + y²), z)` from
`EuclideanSpace ℝ (Fin 3)` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cylindricalRZProj
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (q 0 ^ 2 + q 1 ^ 2), q 2]

/-- Defining equation for `Papers.arxiv_2610_09176.cylindricalRZProj`. -/
theorem cylindricalRZProj_def (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalRZProj q = WithLp.toLp 2 ![Real.sqrt (q 0 ^ 2 + q 1 ^ 2), q 2] := rfl

@[simp, grind =]
theorem cylindricalRZProj_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalRZProj q 0 = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := rfl

@[simp, grind =]
theorem cylindricalRZProj_apply_one (q : EuclideanSpace ℝ (Fin 3)) :
    cylindricalRZProj q 1 = q 2 := rfl

private lemma hasDerivAt_euclidean2_of_coord {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ u s 0) (v 0) t)
    (h1 : HasDerivAt (fun s ↦ u s 1) (v 1) t) :
    HasDerivAt u v t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu_eq : u = fun s ↦ u s 0 • e0 + u s 1 • e1 :=
    funext fun s ↦ by ext i; fin_cases i <;> simp [e0, e1]
  have hv_eq : v = v 0 • e0 + v 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [hu_eq, hv_eq]
  exact (h0.smul_const e0).add (h1.smul_const e1)

private noncomputable def coord3CLM (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))

/-- Along any differentiable trajectory `c` of `Papers.arxiv_2610_09176.hurwitzFamilyField μ e`
with `c t 0 ^ 2 + c t 1 ^ 2 > 0`, the cylindrical projection `s ↦ cylindricalRZProj (c s)` is
differentiable at `t` with derivative `reducedPlanarField μ (cylindricalRZProj (c t))`. -/
theorem hasDerivAt_cylindricalRZProj_comp {μ e t : ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : HasDerivAt c (hurwitzFamilyField μ e (c t)) t)
    (hr2 : 0 < c t 0 ^ 2 + c t 1 ^ 2) :
    HasDerivAt (fun s ↦ cylindricalRZProj (c s))
      (reducedPlanarField μ (cylindricalRZProj (c t))) t := by
  have hc0 : HasDerivAt (fun s ↦ c s 0) (hurwitzFamilyField μ e (c t) 0) t :=
    (coord3CLM 0).hasFDerivAt.comp_hasDerivAt t hc
  have hc1 : HasDerivAt (fun s ↦ c s 1) (hurwitzFamilyField μ e (c t) 1) t :=
    (coord3CLM 1).hasFDerivAt.comp_hasDerivAt t hc
  have hc2 : HasDerivAt (fun s ↦ c s 2) (hurwitzFamilyField μ e (c t) 2) t :=
    (coord3CLM 2).hasFDerivAt.comp_hasDerivAt t hc
  set r2 : ℝ := c t 0 ^ 2 + c t 1 ^ 2
  set r : ℝ := Real.sqrt r2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2.le
  set rad : ℝ := (r2 - 5) * (20 / 21 - r2) - 400 * c t 2 ^ 2 / 21
  have hu : HasDerivAt (fun s ↦ c s 0 ^ 2 + c s 1 ^ 2) (2 * μ * r2 * rad) t := by
    convert (hc0.pow 2).add (hc1.pow 2) using 1
    simp only [Nat.cast_ofNat, hurwitzFamilyField_apply_zero, hurwitzFamilyField_apply_one,
      r2, rad]
    ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (c s 0 ^ 2 + c s 1 ^ 2))
      (reducedPlanarField μ (cylindricalRZProj (c t)) 0) t := by
    convert hu.sqrt hr2.ne' using 1
    simp only [reducedPlanarField_apply_zero, cylindricalRZProj_apply_zero,
      cylindricalRZProj_apply_one, r2, rad]
    have h4 : r ^ 4 = r2 ^ 2 := by linear_combination (r ^ 2 + r2) * hr_sq
    rw [h4, hr_sq]
    change -(μ * r / 21) * (21 * r2 ^ 2 - 125 * r2 + 400 * c t 2 ^ 2 + 100) =
      2 * μ * r2 * rad / (2 * r)
    have hr_ne : r ≠ 0 := hr_pos.ne'
    calc -(μ * r / 21) * (21 * r2 ^ 2 - 125 * r2 + 400 * c t 2 ^ 2 + 100)
        = (2 * μ * r ^ 2 * rad) / (2 * r) := by dsimp [rad]; field_simp [hr_ne]; ring
      _ = 2 * μ * r2 * rad / (2 * r) := by rw [hr_sq]
  have hz : HasDerivAt (fun s ↦ c s 2)
      (reducedPlanarField μ (cylindricalRZProj (c t)) 1) t := by
    convert hc2 using 1
    simp only [hurwitzFamilyField_apply_two, reducedPlanarField_apply_one,
      cylindricalRZProj_apply_zero, cylindricalRZProj_apply_one]
    rw [hr_sq]
  exact hasDerivAt_euclidean2_of_coord hsqrt hz

/-- In the open right half-plane `{r > 0}`, the equilibria of
`Papers.arxiv_2610_09176.reducedPlanarField μ` (`0 < μ`) are exclusively `(1, -1/10)` and
`(2, -2/5)`. -/
theorem reducedPlanarField_eq_zero_of_pos {μ r z : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    reducedPlanarField μ (WithLp.toLp 2 ![r, z]) = 0 ↔
      (r = 1 ∧ z = -1 / 10) ∨ (r = 2 ∧ z = -2 / 5) := by
  constructor
  · intro hzero
    have h0 : reducedPlanarField μ (WithLp.toLp 2 ![r, z]) 0 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hzero
    have h1 : reducedPlanarField μ (WithLp.toLp 2 ![r, z]) 1 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hzero
    simp only [reducedPlanarField_apply_zero, reducedPlanarField_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hz : z = -r ^ 2 / 10 := by linarith
    have hpoly : (r - 1) * (r + 1) * (r - 2) * (r + 2) = 0 := by
      have hfac : -(μ * r / 21) * (21 * r ^ 4 - 125 * r ^ 2 + 400 * z ^ 2 + 100) =
          -(25 * μ * r / 21) * ((r - 1) * (r + 1) * (r - 2) * (r + 2)) := by
        rw [hz]; ring
      rw [hfac] at h0
      have hcoeff : -(25 * μ * r / 21) ≠ 0 := neg_ne_zero.mpr (by positivity)
      exact (mul_eq_zero.mp h0).resolve_left hcoeff
    rcases mul_eq_zero.mp hpoly with h123 | hrp2
    · rcases mul_eq_zero.mp h123 with h12 | hrm2
      · rcases mul_eq_zero.mp h12 with hrm1 | hrp1
        · have hr1 : r = 1 := sub_eq_zero.mp hrm1
          exact Or.inl ⟨hr1, by rw [hz, hr1]; norm_num⟩
        · linarith
      · have hr2 : r = 2 := sub_eq_zero.mp hrm2
        exact Or.inr ⟨hr2, by rw [hz, hr2]; norm_num⟩
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      · ext i; fin_cases i <;> norm_num

private noncomputable def reducedFieldCompX (μ : ℝ) (w : ℂ) : ℝ :=
  reducedPlanarField μ (WithLp.toLp 2 ![w.re, w.im]) 0

private noncomputable def reducedFieldCompY (μ : ℝ) (w : ℂ) : ℝ :=
  reducedPlanarField μ (WithLp.toLp 2 ![w.re, w.im]) 1

private lemma hasFDerivAt_reducedFieldCompX (μ : ℝ) (w : ℂ) :
    HasFDerivAt (reducedFieldCompX μ)
      ((-(μ / 21) * (105 * w.re ^ 4 - 375 * w.re ^ 2 + 400 * w.im ^ 2 + 100)) •
          Complex.reCLM +
        (-(800 * μ * w.re * w.im / 21)) • Complex.imCLM) w := by
  unfold reducedFieldCompX
  have hre : HasFDerivAt (fun z : ℂ ↦ z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ ↦ z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have h1 := ((hre.const_mul μ).mul_const (21 : ℝ)⁻¹).neg
  have h2 := ((((hre.pow 4).const_mul 21).sub ((hre.pow 2).const_mul 125)).add
    ((him.pow 2).const_mul 400)).add_const 100
  convert h1.mul h2 using 1
  · funext v
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      reducedPlanarField_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · ext v
    simp only [add_apply, sub_apply, neg_apply, smul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring

private lemma hasFDerivAt_reducedFieldCompY (μ : ℝ) (w : ℂ) :
    HasFDerivAt (reducedFieldCompY μ)
      ((-(w.re / 5)) • Complex.reCLM + (-1 : ℝ) • Complex.imCLM) w := by
  unfold reducedFieldCompY
  have hre : HasFDerivAt (fun z : ℂ ↦ z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ ↦ z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hp2 := (hre.pow 2).mul_const (10 : ℝ)⁻¹
  convert him.neg.sub hp2 using 1
  · funext v
    simp only [Pi.sub_apply, Pi.neg_apply,
      reducedPlanarField_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · ext v
    simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    ring

private lemma contDiff_reducedFieldCompX (μ : ℝ) :
    ContDiff ℝ 1 (reducedFieldCompX μ) := by
  have hre : ContDiff ℝ 1 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  change ContDiff ℝ 1 (fun z : ℂ ↦
    -(μ * z.re / 21) * (21 * z.re ^ 4 - 125 * z.re ^ 2 + 400 * z.im ^ 2 + 100))
  exact (((contDiff_const.mul hre).div_const 21).neg).mul
    ((((contDiff_const.mul (hre.pow 4)).sub (contDiff_const.mul (hre.pow 2))).add
      (contDiff_const.mul (him.pow 2))).add contDiff_const)

private lemma contDiff_reducedFieldCompY (μ : ℝ) :
    ContDiff ℝ 1 (reducedFieldCompY μ) := by
  have hre : ContDiff ℝ 1 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff
  change ContDiff ℝ 1 (fun z : ℂ ↦ -z.im - z.re ^ 2 / 10)
  exact him.neg.sub ((hre.pow 2).div_const 10)

/-- **Exact divergence of the reduced cylindrical planar vector field `X_μ`**:
`div X_μ(r, z) = -1 - μ (5 (r² - 25/14)² + 400 z² / 21 - 6575 / 588)`. -/
theorem div_reducedPlanarField_eq (μ : ℝ) (w : ℂ) :
    fderiv ℝ (fun z : ℂ ↦ reducedPlanarField μ (WithLp.toLp 2 ![z.re, z.im]) 0) w 1 +
      fderiv ℝ (fun z : ℂ ↦ reducedPlanarField μ (WithLp.toLp 2 ![z.re, z.im]) 1) w Complex.I =
      -1 - μ * (5 * (w.re ^ 2 - 25 / 14) ^ 2 + 400 / 21 * w.im ^ 2 - 6575 / 588) := by
  change fderiv ℝ (reducedFieldCompX μ) w 1 + fderiv ℝ (reducedFieldCompY μ) w Complex.I = _
  rw [(hasFDerivAt_reducedFieldCompX μ w).fderiv, (hasFDerivAt_reducedFieldCompY μ w).fderiv]
  simp [Complex.reCLM, Complex.imCLM]
  ring

/-- For `0 < μ ≤ 588 / 6575`, the divergence of `Papers.arxiv_2610_09176.reducedPlanarField μ`
is everywhere non-positive on `ℂ`, and vanishes only at `(±√(25/14), 0)`. -/
theorem div_reducedPlanarField_nonpos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 588 / 6575) (w : ℂ) :
    fderiv ℝ (fun z : ℂ ↦ reducedPlanarField μ (WithLp.toLp 2 ![z.re, z.im]) 0) w 1 +
      fderiv ℝ (fun z : ℂ ↦ reducedPlanarField μ (WithLp.toLp 2 ![z.re, z.im]) 1) w Complex.I ≤
      0 ∧
    (fderiv ℝ (fun z : ℂ ↦ reducedPlanarField μ (WithLp.toLp 2 ![z.re, z.im]) 0) w 1 +
      fderiv ℝ (fun z : ℂ ↦ reducedPlanarField μ (WithLp.toLp 2 ![z.re, z.im]) 1) w Complex.I =
      0 → w.re ^ 2 = 25 / 14 ∧ w.im = 0) := by
  rw [div_reducedPlanarField_eq]
  have hsq1 : 0 ≤ 5 * (w.re ^ 2 - 25 / 14) ^ 2 := by positivity
  have hsq2 : 0 ≤ 400 / 21 * w.im ^ 2 := by positivity
  refine ⟨by nlinarith, fun h0 ↦ ?_⟩
  have hpos1 : (w.re ^ 2 - 25 / 14) ^ 2 = 0 := by nlinarith
  have hpos2 : w.im ^ 2 = 0 := by nlinarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hpos1), sq_eq_zero_iff.mp hpos2⟩

private noncomputable def coord2CLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))

/-- **Bendixson non-existence of non-constant periodic orbits for `X_μ`**: for every
`0 < μ ≤ 588 / 6575`, the reduced planar vector field
`Papers.arxiv_2610_09176.reducedPlanarField μ` has no non-constant periodic ODE solution. -/
theorem not_isPeriodicODESol_reducedPlanarField {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 588 / 6575)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)} :
    ¬ IsPeriodicODESol (reducedPlanarField μ) T u := by
  intro hu
  obtain ⟨τ, hτ_mem, hmin, hinj_u⟩ :=
    exists_isMinimalPeriodicODESol_and_injOn_Ico (contDiff_reducedPlanarField μ (k := 1)) hu
  have hτ : 0 < τ := hτ_mem.1
  let γ : ℝ → ℂ := fun t ↦ ⟨u t 0, u t 1⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
      ⟨reducedFieldCompX μ (γ t), reducedFieldCompY μ (γ t)⟩ t := fun t ↦ by
    have h0 : HasDerivAt (fun s ↦ u s 0) (reducedFieldCompX μ (γ t)) t :=
      (coord2CLM 0).hasFDerivAt.comp_hasDerivAt t (hmin.2.2.2 t)
    have h1 : HasDerivAt (fun s ↦ u s 1) (reducedFieldCompY μ (γ t)) t :=
      (coord2CLM 1).hasFDerivAt.comp_hasDerivAt t (hmin.2.2.2 t)
    have hsum : HasDerivAt (fun s ↦ (u s 0 : ℂ) + (u s 1 : ℂ) * Complex.I)
        ((reducedFieldCompX μ (γ t) : ℂ) + (reducedFieldCompY μ (γ t) : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h0).add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).mul_const Complex.I)
    convert hsum using 1
    · funext s; apply Complex.ext <;> simp [γ]
    · apply Complex.ext <;> simp
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 τ :=
    absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hτ.le
      (fun t _ ↦ ⟨(coord2CLM 0).hasFDerivAt.comp_hasDerivAt t (hmin.2.2.2 t),
        (coord2CLM 1).hasFDerivAt.comp_hasDerivAt t (hmin.2.2.2 t)⟩)
      ((contDiff_reducedFieldCompX μ).continuous.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt)).continuousOn
      ((contDiff_reducedFieldCompY μ).continuous.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt)).continuousOn
  have hclosed : γ 0 = γ τ := by
    have h0τ : u 0 = u τ := by simpa only [zero_add] using (hmin.2.1 0).symm
    apply Complex.ext
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0τ
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0τ
  have hinj_γ : InjOn γ (Ico 0 τ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    refine hinj_u ht₁ ht₂ ?_
    ext i; fin_cases i
    · exact congrArg Complex.re heq
    · exact congrArg Complex.im heq
  let D : Set ℂ := filledHull (γ '' uIcc 0 τ) \ (γ '' uIcc 0 τ)
  let divF : ℂ → ℝ := fun z ↦
    fderiv ℝ (reducedFieldCompX μ) z 1 + fderiv ℝ (reducedFieldCompY μ) z Complex.I
  obtain ⟨_, hint_div, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hτ hγ_ac hclosed hinj_γ isOpen_univ (subset_univ _)
      (contDiff_reducedFieldCompX μ).contDiffOn (contDiff_reducedFieldCompY μ).contDiffOn
  have hflux_zero :
      (∫ t in (0 : ℝ)..τ, reducedFieldCompX μ (γ t) * (deriv γ t).im -
        reducedFieldCompY μ (γ t) * (deriv γ t).re) = 0 := by
    have hall : ∀ t : ℝ, reducedFieldCompX μ (γ t) * (deriv γ t).im -
        reducedFieldCompY μ (γ t) * (deriv γ t).re = 0 := fun t ↦ by
      rw [(hγ_deriv t).deriv]
      simp only
      ring
    simp only [hall, intervalIntegral.integral_zero]
  have hσ_ne : (TauCeti.Contour.jordanSign γ 0 τ : ℝ) ≠ 0 := by
    rcases hγ_ac.jordanSign_eq_one_or_neg_one hτ hclosed hinj_γ with h | h <;> simp [h]
  have hint_zero : ∫ z in D, divF z = 0 :=
    (mul_eq_zero.mp (by simpa [D, divF, hflux_zero] using hgreen.symm)).resolve_left hσ_ne
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hγ_ac.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hnonpos : divF ≤ᵐ[volume.restrict D] 0 := by
    change ∀ᵐ z ∂volume.restrict D, divF z ≤ 0
    rw [ae_restrict_iff' hD_meas]
    exact Eventually.of_forall fun z _ ↦ (div_reducedPlanarField_nonpos hμ0 hμ1 z).1
  have hneg_int : ∫ z in D, divF z < 0 := by
    have hpos_neg : 0 < ∫ z in D, -divF z := by
      have hnonneg : ∀ᵐ z ∂volume.restrict D, 0 ≤ -divF z :=
        hnonpos.mono fun _ hz ↦ neg_nonneg.mpr hz
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint_div.neg,
        Measure.restrict_apply' hD_meas]
      let E_bad : Set ℂ := {⟨Real.sqrt (25 / 14), 0⟩, ⟨-Real.sqrt (25 / 14), 0⟩}
      have hE_closed : IsClosed E_bad :=
        (isClosed_singleton.union isClosed_singleton)
      have hDE_open : IsOpen (D \ E_bad) := hD_open.sdiff hE_closed
      have hDE_ne : (D \ E_bad).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hsub : D ⊆ E_bad := sdiff_eq_empty.mp hempty
        have hD_ne : D.Nonempty := by
          rcases hγ_ac.jordanSign_eq_one_or_neg_one hτ hclosed hinj_γ with h1 | hneg
          · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
          · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hneg).1
        obtain ⟨z₀, hz₀⟩ := hD_ne
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD_open z₀ hz₀
        have hz₁ : z₀ + ⟨r / 2, 0⟩ ∈ D := hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa only [add_sub_cancel_left, Complex.norm_def, Complex.normSq_mk, mul_zero,
            add_zero, Real.sqrt_mul_self (half_pos hr).le] using half_lt_self hr)
        have hz₂ : z₀ + ⟨r / 3, 0⟩ ∈ D := hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          have hr3 : 0 < r / 3 := by linarith
          simpa only [add_sub_cancel_left, Complex.norm_def, Complex.normSq_mk, mul_zero,
            add_zero, Real.sqrt_mul_self hr3.le] using (by linarith : r / 3 < r))
        have hmem0 := hsub hz₀
        have hmem1 := hsub hz₁
        have hmem2 := hsub hz₂
        simp only [E_bad, mem_insert_iff, mem_singleton_iff, Complex.ext_iff, Complex.add_re,
          Complex.add_im] at hmem0 hmem1 hmem2
        rcases hmem0 with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          rcases hmem1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases hmem2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
          linarith
      refine (hDE_open.measure_pos volume hDE_ne).trans_le (measure_mono fun z hz ↦ ⟨?_, hz.1⟩)
      simp only [Function.mem_support, neg_ne_zero]
      intro hdiv0
      obtain ⟨hre_sq, him0⟩ := (div_reducedPlanarField_nonpos hμ0 hμ1 z).2 hdiv0
      apply hz.2
      simp only [E_bad, mem_insert_iff, mem_singleton_iff]
      have hre_cases : z.re = Real.sqrt (25 / 14) ∨ z.re = -Real.sqrt (25 / 14) := by
        have hsq : z.re ^ 2 = Real.sqrt (25 / 14) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; exact hre_sq
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases hre_cases with hre_pos | hre_neg
      · left; exact Complex.ext hre_pos him0
      · right; exact Complex.ext hre_neg him0
    rw [MeasureTheory.integral_neg] at hpos_neg
    linarith
  linarith

end CylindricalReduction

/-! ### 3. Uniqueness of `γ₁` and `γ₂` and Lemma 1 -/

section PeriodicOrbitClassification

private lemma exists_rot_eq (x₀ y₀ x y r : ℝ) (hr : 0 < r)
    (h0 : x₀ ^ 2 + y₀ ^ 2 = r ^ 2) (h1 : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ t : ℝ, x₀ * Real.cos t - y₀ * Real.sin t = x ∧ x₀ * Real.sin t + y₀ * Real.cos t = y := by
  let a : ℝ := (x₀ * x + y₀ * y) / r
  let b : ℝ := (x₀ * y - y₀ * x) / r
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := by
    have hr_ne : r ≠ 0 := hr.ne'
    dsimp [a, b]
    calc ((x₀ * x + y₀ * y) / r) ^ 2 + ((x₀ * y - y₀ * x) / r) ^ 2
        = ((x₀ ^ 2 + y₀ ^ 2) * (x ^ 2 + y ^ 2)) / r ^ 2 := by field_simp [hr_ne]; ring
      _ = (r ^ 2 * r ^ 2) / r ^ 2 := by rw [h0, h1]
      _ = r ^ 2 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hr_ne)
  let w : ℂ := ⟨a, b⟩
  have hw_norm : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hab, Real.sqrt_sq hr.le]
  have hw_ne : w ≠ 0 := by
    intro hw0; rw [hw0, norm_zero] at hw_norm; linarith
  refine ⟨Complex.arg w, ?_, ?_⟩
  · have hcos : Real.cos (Complex.arg w) = a / r := by rw [Complex.cos_arg hw_ne, hw_norm]
    have hsin : Real.sin (Complex.arg w) = b / r := by rw [Complex.sin_arg, hw_norm]
    rw [hcos, hsin]
    dsimp [a, b]
    have hr_ne : r ≠ 0 := hr.ne'
    calc x₀ * ((x₀ * x + y₀ * y) / r / r) - y₀ * ((x₀ * y - y₀ * x) / r / r)
        = (x₀ ^ 2 + y₀ ^ 2) * x / r ^ 2 := by field_simp [hr_ne]; ring
      _ = r ^ 2 * x / r ^ 2 := by rw [h0]
      _ = x := mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_ne)
  · have hcos : Real.cos (Complex.arg w) = a / r := by rw [Complex.cos_arg hw_ne, hw_norm]
    have hsin : Real.sin (Complex.arg w) = b / r := by rw [Complex.sin_arg, hw_norm]
    rw [hcos, hsin]
    dsimp [a, b]
    have hr_ne : r ≠ 0 := hr.ne'
    calc x₀ * ((x₀ * y - y₀ * x) / r / r) + y₀ * ((x₀ * x + y₀ * y) / r / r)
        = (x₀ ^ 2 + y₀ ^ 2) * y / r ^ 2 := by field_simp [hr_ne]; ring
      _ = r ^ 2 * y / r ^ 2 := by rw [h0]
      _ = y := mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_ne)

private lemma eq_rot_circle_of_hasDerivAt {μ e R z₀ : ℝ}
    (hR : (R - 5) * (20 / 21 - R) - 400 * z₀ ^ 2 / 21 = 0)
    (hz₀ : -z₀ - R / 10 = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ t : ℝ, HasDerivAt c (hurwitzFamilyField μ e (c t)) t)
    (hcirc : ∀ t : ℝ, c t 0 ^ 2 + c t 1 ^ 2 = R ∧ c t 2 = z₀) (t : ℝ) :
    c t = WithLp.toLp 2 ![c 0 0 * Real.cos t - c 0 1 * Real.sin t,
      c 0 0 * Real.sin t + c 0 1 * Real.cos t, z₀] := by
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    WithLp.toLp 2 ![c 0 0 * Real.cos s - c 0 1 * Real.sin s,
      c 0 0 * Real.sin s + c 0 1 * Real.cos s, z₀]
  have hw0 : w 0 = c 0 := by
    ext i; fin_cases i
    · simp [w]
    · simp [w]
    · exact (hcirc 0).2.symm
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (hurwitzFamilyField μ e (w s)) s := fun s ↦ by
    have hw_r2 : w s 0 ^ 2 + w s 1 ^ 2 = R := by
      dsimp only [w]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (c 0 0 * Real.cos s - c 0 1 * Real.sin s) ^ 2 +
            (c 0 0 * Real.sin s + c 0 1 * Real.cos s) ^ 2
          = (c 0 0 ^ 2 + c 0 1 ^ 2) * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
        _ = R * 1 := by rw [(hcirc 0).1, Real.cos_sq_add_sin_sq]
        _ = R := mul_one R
    have hw_z : w s 2 = z₀ := rfl
    have hrad_zero :
        (w s 0 ^ 2 + w s 1 ^ 2 - 5) * (20 / 21 - w s 0 ^ 2 - w s 1 ^ 2) -
          400 * w s 2 ^ 2 / 21 = 0 := by
      rw [hw_z]
      calc (w s 0 ^ 2 + w s 1 ^ 2 - 5) * (20 / 21 - w s 0 ^ 2 - w s 1 ^ 2) - 400 * z₀ ^ 2 / 21
          = (w s 0 ^ 2 + w s 1 ^ 2 - 5) * (20 / 21 - (w s 0 ^ 2 + w s 1 ^ 2)) -
              400 * z₀ ^ 2 / 21 := by ring
        _ = (R - 5) * (20 / 21 - R) - 400 * z₀ ^ 2 / 21 := by rw [hw_r2]
        _ = 0 := hR
    have hang : 1 + e * (w s 2 + (w s 0 ^ 2 + w s 1 ^ 2) / 10) = 1 := by
      rw [hw_r2, hw_z]
      linear_combination -e * hz₀
    refine hasDerivAt_euclidean3_of_coord ?_ ?_ ?_
    · rw [hurwitzFamilyField_apply_zero, hrad_zero, hang]
      have hd0 : HasDerivAt (fun r ↦ c 0 0 * Real.cos r - c 0 1 * Real.sin r)
          (c 0 0 * (-Real.sin s) - c 0 1 * Real.cos s) s :=
        ((Real.hasDerivAt_cos s).const_mul (c 0 0)).sub ((Real.hasDerivAt_sin s).const_mul (c 0 1))
      convert hd0 using 1
      · rfl
      · dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hurwitzFamilyField_apply_one, hrad_zero, hang]
      have hd1 : HasDerivAt (fun r ↦ c 0 0 * Real.sin r + c 0 1 * Real.cos r)
          (c 0 0 * Real.cos s + c 0 1 * (-Real.sin s)) s :=
        ((Real.hasDerivAt_sin s).const_mul (c 0 0)).add ((Real.hasDerivAt_cos s).const_mul (c 0 1))
      convert hd1 using 1
      · rfl
      · dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [hurwitzFamilyField_apply_two, hw_r2, hw_z]
      convert hasDerivAt_const s z₀ using 1
      rfl
  have hF_c1 : ContDiffOn ℝ 1 (hurwitzFamilyField μ e) univ :=
    (contDiff_hurwitzFamilyField μ e (k := 1)).contDiffOn
  have hfwd : ∀ s : ℝ, 0 ≤ s → c s = w s :=
    eqOn_Ici_of_contDiffOn_open isOpen_univ hF_c1
      (fun s _ ↦ ⟨mem_univ _, (hc s).hasDerivWithinAt⟩)
      (fun s _ ↦ ⟨mem_univ _, (hw_deriv s).hasDerivWithinAt⟩) hw0.symm
  have hbwd : ∀ s : ℝ, 0 ≤ s → c (-s) = w (-s) :=
    eqOn_Ici_of_contDiffOn_open isOpen_univ hF_c1.neg
      (fun s _ ↦ ⟨mem_univ _, by
        have hcomp := (hc (-s)).scomp s (hasDerivAt_neg s)
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
          hcomp.hasDerivWithinAt⟩)
      (fun s _ ↦ ⟨mem_univ _, by
        have hcomp := (hw_deriv (-s)).scomp s (hasDerivAt_neg s)
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
          hcomp.hasDerivWithinAt⟩) (by simpa only [neg_zero] using hw0.symm)
  by_cases ht : 0 ≤ t
  · exact hfwd t ht
  · push Not at ht
    simpa only [neg_neg] using hbwd (-t) (neg_nonneg.mpr ht.le)

/-- **Uniqueness of the two periodic orbits `γ₁` and `γ₂`**: for every `0 < μ ≤ 588 / 6575` and
`e : ℝ`, every non-constant periodic orbit `Γ` of
`Papers.arxiv_2610_09176.hurwitzFamilyField μ e` equals either
`Papers.arxiv_2610_09176.innerPeriodicCircle` or
`Papers.arxiv_2610_09176.outerPeriodicCircle`. -/
theorem eq_inner_or_outer_of_isNonconstPeriodicOrbit {μ e : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 588 / 6575)
    (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (hΓ : IsNonconstPeriodicOrbit (hurwitzFamilyField μ e) Γ) :
    Γ = innerPeriodicCircle ∨ Γ = outerPeriodicCircle := by
  obtain ⟨T, c, hc, rfl⟩ := hΓ
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ cylindricalRZProj (c t)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (reducedPlanarField μ (u t)) t := fun t ↦
    hasDerivAt_cylindricalRZProj_comp (hc.2.2.2 t) (hc.radius_sq_pos t)
  have hu_per : Function.Periodic u T := fun t ↦ by
    dsimp [u]; rw [hc.2.1 t]
  have hu_const : ∀ t : ℝ, u t = u 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁⟩ := hnot
    exact not_isPeriodicODESol_reducedPlanarField hμ0 hμ1
      ⟨hc.1, hu_per, ⟨t₁, 0, ht₁⟩, hu_deriv⟩
  have hr_pos : 0 < u 0 0 := Real.sqrt_pos.mpr (hc.radius_sq_pos 0)
  have hu0_eq : reducedPlanarField μ (u 0) = 0 := by
    have hd := hu_deriv 0
    have hconst_d : HasDerivAt u 0 0 := by
      convert hasDerivAt_const (0 : ℝ) (u 0) using 1
      funext t; exact hu_const t
    exact hd.unique hconst_d
  have hu0_pair : u 0 = WithLp.toLp 2 ![u 0 0, u 0 1] := by
    ext i; fin_cases i <;> rfl
  rw [hu0_pair] at hu0_eq
  rcases (reducedPlanarField_eq_zero_of_pos hμ0 hr_pos).mp hu0_eq with ⟨hr1, hz1⟩ | ⟨hr2, hz2⟩
  · left
    have hcirc : ∀ t : ℝ, c t 0 ^ 2 + c t 1 ^ 2 = 1 ∧ c t 2 = -1 / 10 := fun t ↦ by
      have ht_eq := hu_const t
      have hrt : Real.sqrt (c t 0 ^ 2 + c t 1 ^ 2) = 1 :=
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ht_eq).trans hr1
      have hzt : c t 2 = -1 / 10 :=
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ht_eq).trans hz1
      have hsq : Real.sqrt (c t 0 ^ 2 + c t 1 ^ 2) ^ 2 = 1 ^ 2 := by rw [hrt]
      rw [Real.sq_sqrt (by positivity), one_pow] at hsq
      exact ⟨hsq, hzt⟩
    ext q
    simp only [mem_range, mem_innerPeriodicCircle_iff]
    constructor
    · rintro ⟨t, rfl⟩; exact hcirc t
    · rintro ⟨hq_r, hq_z⟩
      obtain ⟨t, hxt, hyt⟩ :=
        exists_rot_eq (c 0 0) (c 0 1) (q 0) (q 1) 1 zero_lt_one
          (by simpa only [one_pow] using (hcirc 0).1)
          (by simpa only [one_pow] using hq_r)
      refine ⟨t, ?_⟩
      rw [eq_rot_circle_of_hasDerivAt (by norm_num) (by norm_num) hc.2.2.2 hcirc t]
      ext i; fin_cases i
      · exact hxt
      · exact hyt
      · exact hq_z.symm
  · right
    have hcirc : ∀ t : ℝ, c t 0 ^ 2 + c t 1 ^ 2 = 4 ∧ c t 2 = -2 / 5 := fun t ↦ by
      have ht_eq := hu_const t
      have hrt : Real.sqrt (c t 0 ^ 2 + c t 1 ^ 2) = 2 :=
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ht_eq).trans hr2
      have hzt : c t 2 = -2 / 5 :=
        (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ht_eq).trans hz2
      have hsq : Real.sqrt (c t 0 ^ 2 + c t 1 ^ 2) ^ 2 = 2 ^ 2 := by rw [hrt]
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact ⟨by linarith, hzt⟩
    ext q
    simp only [mem_range, mem_outerPeriodicCircle_iff]
    constructor
    · rintro ⟨t, rfl⟩; exact hcirc t
    · rintro ⟨hq_r, hq_z⟩
      obtain ⟨t, hxt, hyt⟩ :=
        exists_rot_eq (c 0 0) (c 0 1) (q 0) (q 1) 2 two_pos
          (by linarith [(hcirc 0).1, show (2 : ℝ) ^ 2 = 4 by norm_num])
          (by linarith [hq_r, show (2 : ℝ) ^ 2 = 4 by norm_num])
      refine ⟨t, ?_⟩
      rw [eq_rot_circle_of_hasDerivAt (by norm_num) (by norm_num) hc.2.2.2 hcirc t]
      ext i; fin_cases i
      · exact hxt
      · exact hyt
      · exact hq_z.symm

/-- **Lemma 1**: for every `0 < μ ≤ 588 / 6575` and `e : ℝ`, the
polynomial vector field `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` has `0` as its unique
equilibrium, `0` is locally asymptotically stable, and
`Papers.arxiv_2610_09176.innerPeriodicCircle` (`γ₁`) and
`Papers.arxiv_2610_09176.outerPeriodicCircle` (`γ₂`) are its **exact** two non-constant periodic
orbits, both minimal-period `2π`-periodic and hyperbolic, with `γ₁` of saddle type and `γ₂`
locally asymptotically stable. -/
theorem lemma_propiedades_dinamicas {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 588 / 6575) (e : ℝ) :
    (∀ q : EuclideanSpace ℝ (Fin 3), hurwitzFamilyField μ e q = 0 ↔ q = 0) ∧
    IsLocallyAsymptoticallyStable (hurwitzFamilyField μ e) 0 ∧
    IsHyperbolicPeriodicOrbit (hurwitzFamilyField μ e) (2 * Real.pi) innerPeriodicCircle ∧
    IsSaddlePeriodicOrbit (hurwitzFamilyField μ e) (2 * Real.pi) innerPeriodicCircle ∧
    IsMinimalPeriodicODESol (hurwitzFamilyField μ e) (2 * Real.pi) innerPeriodicTrajectory ∧
    range innerPeriodicTrajectory = innerPeriodicCircle ∧
    IsHyperbolicPeriodicOrbit (hurwitzFamilyField μ e) (2 * Real.pi) outerPeriodicCircle ∧
    IsLocallyAsymptoticallyStableOrbit (hurwitzFamilyField μ e) outerPeriodicCircle ∧
    IsMinimalPeriodicODESol (hurwitzFamilyField μ e) (2 * Real.pi) outerPeriodicTrajectory ∧
    range outerPeriodicTrajectory = outerPeriodicCircle ∧
    innerPeriodicCircle ≠ outerPeriodicCircle ∧
    ∀ Γ : Set (EuclideanSpace ℝ (Fin 3)),
      IsNonconstPeriodicOrbit (hurwitzFamilyField μ e) Γ →
        Γ = innerPeriodicCircle ∨ Γ = outerPeriodicCircle :=
  ⟨hurwitzFamilyField_eq_zero_iff hμ0 e,
   isLocallyAsymptoticallyStable_hurwitzFamilyField_zero hμ0 e,
   isHyperbolicPeriodicOrbit_innerPeriodicCircle hμ0 e,
   isSaddlePeriodicOrbit_innerPeriodicCircle hμ0 e,
   isMinimalPeriodicODESol_innerPeriodicTrajectory μ e,
   range_innerPeriodicTrajectory,
   isHyperbolicPeriodicOrbit_outerPeriodicCircle hμ0 e,
   isLocallyAsymptoticallyStableOrbit_outerPeriodicCircle hμ0 e,
   isMinimalPeriodicODESol_outerPeriodicTrajectory μ e,
   range_outerPeriodicTrajectory,
   innerPeriodicCircle_ne_outerPeriodicCircle,
   eq_inner_or_outer_of_isNonconstPeriodicOrbit hμ0 hμ1⟩

end PeriodicOrbitClassification

end Papers.arxiv_2610_09176

end
