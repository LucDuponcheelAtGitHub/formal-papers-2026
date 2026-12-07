module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18221.ConservationLaw

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor

/-!
# One-Dimensional Shallow-Water Benchmark, Riemann Invariants, and Scaling Symmetry

Mathematical formalization (under standard Lean axioms) of Section 4.3, Remark 3.3, and Appendix
B.3.3 of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic
Conservation Laws* (`arXiv:2606.18221v2`):

1. **1D shallow-water system**: `sweGravity` ($g = 9.80665$), `SWEPrim1D`, `SWECons1D`, `IsWet`
   ($h > 0$), `swePrimConsEquiv`, `sweFlux`, `sweFluxPrim`, and `IsClassicalSWE1D` bridged to
   `IsClassicalConservationSolution`.
2. **Riemann invariants and characteristic diagonalization**: `sweCelerity` ($\sqrt{g h}$),
   `sweRiemannPlus`, `sweRiemannMinus`, `sweHeightFromRiemann`, `sweVelFromRiemann`,
   `sweRiemannEquiv`, and `swe_riemann_characteristic_transport`.
3. **Benchmark initial-condition families**: perturbed Riemann invariants
   (`swePerturbedRiemannPlus`, `swePerturbedRiemannMinus`, `isWet_sweFromRiemann_perturbed`),
   coupled smooth perturbations (`sweCoupledSmoothPrim`, `isWet_sweCoupledSmoothPrim`), and
   `1`-periodic smoothed Riemann profiles (`periodicDist1D`, `smoothedRiemannPeriodic`,
   `sweSmoothedRiemannPrim`, `isWet_sweSmoothedRiemannPrim`).
4. **Shallow-water scaling symmetry**: `scaleSWEPrim`, `sweFroude_scaleSWEPrim`, `rescaleSWEPrim`,
   and `isClassicalSWE1D_rescale_iff`.

## Main declarations

- `Papers.arxiv_2606_18221.sweGravity`, `Papers.arxiv_2606_18221.SWEPrim1D`,
  `Papers.arxiv_2606_18221.SWECons1D`, `Papers.arxiv_2606_18221.swePrimConsEquiv`,
  `Papers.arxiv_2606_18221.sweFlux`, `Papers.arxiv_2606_18221.sweFluxPrim`,
  `Papers.arxiv_2606_18221.IsClassicalSWE1D`,
  `Papers.arxiv_2606_18221.isClassicalConservationSolution_of_isClassicalSWE1D`.
- `Papers.arxiv_2606_18221.sweCelerity`, `Papers.arxiv_2606_18221.sweRiemannPlus`,
  `Papers.arxiv_2606_18221.sweRiemannMinus`, `Papers.arxiv_2606_18221.sweHeightFromRiemann`,
  `Papers.arxiv_2606_18221.sweVelFromRiemann`, `Papers.arxiv_2606_18221.sweRiemannEquiv`,
  `Papers.arxiv_2606_18221.swe_riemann_characteristic_transport`.
- `Papers.arxiv_2606_18221.swePerturbedRiemannPlus`,
  `Papers.arxiv_2606_18221.swePerturbedRiemannMinus`,
  `Papers.arxiv_2606_18221.isWet_sweFromRiemann_perturbed`,
  `Papers.arxiv_2606_18221.sweCoupledSmoothPrim`,
  `Papers.arxiv_2606_18221.isWet_sweCoupledSmoothPrim`,
  `Papers.arxiv_2606_18221.periodicDist1D`, `Papers.arxiv_2606_18221.smoothedRiemannPeriodic`,
  `Papers.arxiv_2606_18221.sweSmoothedRiemannPrim`,
  `Papers.arxiv_2606_18221.isWet_sweSmoothedRiemannPrim`.
- `Papers.arxiv_2606_18221.scaleSWEPrim`, `Papers.arxiv_2606_18221.sweFroude`,
  `Papers.arxiv_2606_18221.sweFroude_scaleSWEPrim`, `Papers.arxiv_2606_18221.rescaleSWEPrim`,
  `Papers.arxiv_2606_18221.isClassicalSWE1D_rescale_iff`.

## Source correspondence

- `secs/results.tex`: Section 4.3 (`\label{subsec:results_swe1d}`,
  `\eqref{eq:swe_pde}`, lines 217–250).
- `secs/methods.tex`: Remark 3.3 (lines 355–357).
- `secs/appendix.tex`: Appendix B.3.3 (lines 397–440).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open Set

/-! ### 1. 1D Shallow-Water Carriers, Wet Bijection, Fluxes, and Classical PDE -/

section ShallowWaterCarriers

/-- Standard gravitational acceleration $g = 9.80665$. -/
noncomputable def sweGravity : ℝ := 9.80665
theorem sweGravity_def : sweGravity = 9.80665 := by rfl
/-- Strict positivity of `sweGravity`. -/
theorem sweGravity_pos : 0 < sweGravity := by rw [sweGravity_def]; norm_num

/-- Primitive variable pair $(h, u)$ for the 1D shallow-water equations. -/
@[ext] structure SWEPrim1D where
  /-- Fluid height $h$. -/
  h : ℝ
  /-- Fluid velocity $u$. -/
  u : ℝ

/-- Strictly wet admissibility ($h > 0$) of a primitive shallow-water pair. -/
def SWEPrim1D.IsWet (w : SWEPrim1D) : Prop := 0 < w.h
@[simp, grind =] theorem SWEPrim1D.isWet_iff (w : SWEPrim1D) : w.IsWet ↔ 0 < w.h := by rfl

/-- Coordinate equivalence between `SWEPrim1D` and `Fin 2 → ℝ`. -/
def SWEPrim1D.toVec : SWEPrim1D ≃ (Fin 2 → ℝ) where
  toFun w := ![w.h, w.u]
  invFun v := ⟨v 0, v 1⟩
  left_inv w := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem SWEPrim1D.toVec_zero (w : SWEPrim1D) : w.toVec 0 = w.h := by rfl
@[simp, grind =] theorem SWEPrim1D.toVec_one (w : SWEPrim1D) : w.toVec 1 = w.u := by rfl
@[simp, grind =] theorem SWEPrim1D.toVec_symm_h (v : Fin 2 → ℝ) :
    (SWEPrim1D.toVec.symm v).h = v 0 := by rfl
@[simp, grind =] theorem SWEPrim1D.toVec_symm_u (v : Fin 2 → ℝ) :
    (SWEPrim1D.toVec.symm v).u = v 1 := by rfl

/-- Conserved variable pair $\mathbf{U} = (h, m)$ ($m = h u$) for the 1D shallow-water system. -/
@[ext] structure SWECons1D where
  /-- Fluid height $h$. -/
  h : ℝ
  /-- Momentum / discharge density $m = h u$. -/
  m : ℝ

/-- Strictly wet admissibility ($h > 0$) of a conserved shallow-water pair. -/
def SWECons1D.IsWet (U : SWECons1D) : Prop := 0 < U.h
@[simp, grind =] theorem SWECons1D.isWet_iff (U : SWECons1D) : U.IsWet ↔ 0 < U.h := by rfl

/-- Coordinate equivalence between `SWECons1D` and `Fin 2 → ℝ`. -/
def SWECons1D.toVec : SWECons1D ≃ (Fin 2 → ℝ) where
  toFun U := ![U.h, U.m]
  invFun v := ⟨v 0, v 1⟩
  left_inv U := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem SWECons1D.toVec_zero (U : SWECons1D) : U.toVec 0 = U.h := by rfl
@[simp, grind =] theorem SWECons1D.toVec_one (U : SWECons1D) : U.toVec 1 = U.m := by rfl
@[simp, grind =] theorem SWECons1D.toVec_symm_h (v : Fin 2 → ℝ) :
    (SWECons1D.toVec.symm v).h = v 0 := by rfl
@[simp, grind =] theorem SWECons1D.toVec_symm_m (v : Fin 2 → ℝ) :
    (SWECons1D.toVec.symm v).m = v 1 := by rfl

/-- Primitive-to-conserved map $(h, u) \mapsto (h, h u)$. -/
def swePrimToCons (w : SWEPrim1D) : SWECons1D := ⟨w.h, w.h * w.u⟩
@[simp, grind =] theorem swePrimToCons_h (w : SWEPrim1D) : (swePrimToCons w).h = w.h := by rfl
@[simp, grind =] theorem swePrimToCons_m (w : SWEPrim1D) : (swePrimToCons w).m = w.h * w.u := by rfl
/-- Wet-state equivalence for `swePrimToCons`. -/
theorem isWet_swePrimToCons_iff (w : SWEPrim1D) : (swePrimToCons w).IsWet ↔ w.IsWet := by rfl

/-- Conserved-to-primitive map $(h, m) \mapsto (h, m / h)$. -/
noncomputable def sweConsToPrim (U : SWECons1D) : SWEPrim1D := ⟨U.h, U.m / U.h⟩
@[simp, grind =] theorem sweConsToPrim_h (U : SWECons1D) : (sweConsToPrim U).h = U.h := by rfl
@[simp, grind =] theorem sweConsToPrim_u (U : SWECons1D) : (sweConsToPrim U).u = U.m / U.h := by rfl
/-- Wet-state equivalence for `sweConsToPrim`. -/
theorem isWet_sweConsToPrim_iff (U : SWECons1D) : (sweConsToPrim U).IsWet ↔ U.IsWet := by rfl

/-- Left inverse `sweConsToPrim (swePrimToCons w) = w` when `w.h ≠ 0`. -/
theorem sweConsToPrim_swePrimToCons {w : SWEPrim1D} (hh : w.h ≠ 0) :
    sweConsToPrim (swePrimToCons w) = w := by ext <;> simp [mul_div_cancel_left₀ _ hh]
/-- Right inverse `swePrimToCons (sweConsToPrim U) = U` when `U.h ≠ 0`. -/
theorem swePrimToCons_sweConsToPrim {U : SWECons1D} (hh : U.h ≠ 0) :
    swePrimToCons (sweConsToPrim U) = U := by ext <;> simp [mul_div_cancel₀ _ hh]

/-- Bijection between strictly wet primitive `SWEPrim1D` and conserved `SWECons1D` states. -/
noncomputable def swePrimConsEquiv :
    {w : SWEPrim1D // w.IsWet} ≃ {U : SWECons1D // U.IsWet} where
  toFun w := ⟨swePrimToCons w.1, w.2⟩
  invFun U := ⟨sweConsToPrim U.1, U.2⟩
  left_inv w := Subtype.ext (sweConsToPrim_swePrimToCons w.2.ne')
  right_inv U := Subtype.ext (swePrimToCons_sweConsToPrim U.2.ne')
@[simp, grind =] theorem swePrimConsEquiv_coe (w : {w : SWEPrim1D // w.IsWet}) :
    (swePrimConsEquiv w : SWECons1D) = swePrimToCons w.1 := by rfl
@[simp, grind =] theorem swePrimConsEquiv_symm_coe (U : {U : SWECons1D // U.IsWet}) :
    (swePrimConsEquiv.symm U : SWEPrim1D) = sweConsToPrim U.1 := by rfl

/-- Conserved shallow-water physical flux $\mathbf{F}(h, m) = (m,\, m^2 / h + \frac{1}{2} g h^2)$.
-/
noncomputable def sweFlux (g : ℝ) (U : SWECons1D) : Fin 2 → ℝ :=
  ![U.m, U.m ^ 2 / U.h + (1 / 2) * g * U.h ^ 2]
theorem sweFlux_def (g : ℝ) (U : SWECons1D) :
    sweFlux g U = ![U.m, U.m ^ 2 / U.h + (1 / 2) * g * U.h ^ 2] := by rfl
@[simp, grind =] theorem sweFlux_zero (g : ℝ) (U : SWECons1D) : sweFlux g U 0 = U.m := by rfl
@[simp, grind =] theorem sweFlux_one (g : ℝ) (U : SWECons1D) :
    sweFlux g U 1 = U.m ^ 2 / U.h + (1 / 2) * g * U.h ^ 2 := by rfl

/-- Primitive shallow-water physical flux $\mathbf{F}(h, u) = (h u,\, h u^2 + \frac{1}{2} g h^2)$.
-/
noncomputable def sweFluxPrim (g : ℝ) (w : SWEPrim1D) : Fin 2 → ℝ :=
  ![w.h * w.u, w.h * w.u ^ 2 + (1 / 2) * g * w.h ^ 2]
theorem sweFluxPrim_def (g : ℝ) (w : SWEPrim1D) :
    sweFluxPrim g w = ![w.h * w.u, w.h * w.u ^ 2 + (1 / 2) * g * w.h ^ 2] := by rfl
@[simp, grind =] theorem sweFluxPrim_zero (g : ℝ) (w : SWEPrim1D) :
    sweFluxPrim g w 0 = w.h * w.u := by rfl
@[simp, grind =] theorem sweFluxPrim_one (g : ℝ) (w : SWEPrim1D) :
    sweFluxPrim g w 1 = w.h * w.u ^ 2 + (1 / 2) * g * w.h ^ 2 := by rfl

/-- Consistency of conserved and primitive shallow-water fluxes whenever `w.h ≠ 0`. -/
theorem sweFlux_swePrimToCons (g : ℝ) {w : SWEPrim1D} (hh : w.h ≠ 0) :
    sweFlux g (swePrimToCons w) = sweFluxPrim g w := by
  ext i; fin_cases i; · rfl
  · dsimp [sweFlux, swePrimToCons, sweFluxPrim]; field_simp [hh]

/-- Classical strictly wet solution predicate for the 1D shallow-water conservation laws. -/
def IsClassicalSWE1D (g : ℝ) (w : ℝ → ℝ → SWEPrim1D) : Prop :=
  ∀ t x : ℝ, (w t x).IsWet ∧
    DifferentiableAt ℝ (fun s ↦ (w s x).h) t ∧ DifferentiableAt ℝ (fun y ↦ (w t y).h) x ∧
    DifferentiableAt ℝ (fun s ↦ (w s x).u) t ∧ DifferentiableAt ℝ (fun y ↦ (w t y).u) x ∧
    deriv (fun s ↦ (w s x).h) t + deriv (fun y ↦ (w t y).h * (w t y).u) x = 0 ∧
    deriv (fun s ↦ (w s x).h * (w s x).u) t +
      deriv (fun y ↦ (w t y).h * (w t y).u ^ 2 + (1 / 2) * g * (w t y).h ^ 2) x = 0

theorem isClassicalSWE1D_def (g : ℝ) (w : ℝ → ℝ → SWEPrim1D) :
    IsClassicalSWE1D g w = (∀ t x : ℝ, (w t x).IsWet ∧
      DifferentiableAt ℝ (fun s ↦ (w s x).h) t ∧ DifferentiableAt ℝ (fun y ↦ (w t y).h) x ∧
      DifferentiableAt ℝ (fun s ↦ (w s x).u) t ∧ DifferentiableAt ℝ (fun y ↦ (w t y).u) x ∧
      deriv (fun s ↦ (w s x).h) t + deriv (fun y ↦ (w t y).h * (w t y).u) x = 0 ∧
      deriv (fun s ↦ (w s x).h * (w s x).u) t +
        deriv (fun y ↦ (w t y).h * (w t y).u ^ 2 + (1 / 2) * g * (w t y).h ^ 2) x = 0) := by rfl

@[simp, grind =] theorem isClassicalSWE1D_iff {g : ℝ} {w : ℝ → ℝ → SWEPrim1D} :
    IsClassicalSWE1D g w ↔ ∀ t x : ℝ, (w t x).IsWet ∧
      DifferentiableAt ℝ (fun s ↦ (w s x).h) t ∧ DifferentiableAt ℝ (fun y ↦ (w t y).h) x ∧
      DifferentiableAt ℝ (fun s ↦ (w s x).u) t ∧ DifferentiableAt ℝ (fun y ↦ (w t y).u) x ∧
      deriv (fun s ↦ (w s x).h) t + deriv (fun y ↦ (w t y).h * (w t y).u) x = 0 ∧
      deriv (fun s ↦ (w s x).h * (w s x).u) t +
        deriv (fun y ↦ (w t y).h * (w t y).u ^ 2 + (1 / 2) * g * (w t y).h ^ 2) x = 0 := by rfl

/-- Every strictly wet uniform state `w₀` satisfies `IsClassicalSWE1D g`. -/
theorem isClassicalSWE1D_const (g : ℝ) {w₀ : SWEPrim1D} (hw₀ : w₀.IsWet) :
    IsClassicalSWE1D g (fun _ _ ↦ w₀) :=
  fun _ _ ↦ ⟨hw₀, differentiableAt_const w₀.h, differentiableAt_const w₀.h,
    differentiableAt_const w₀.u, differentiableAt_const w₀.u, by simp, by simp⟩

/-- Non-vacuity witness: `h(t, x) = t^2 + 1`, `u = 0` violates `IsClassicalSWE1D g`. -/
theorem not_isClassicalSWE1D_growing_height (g : ℝ) :
    ¬ IsClassicalSWE1D g (fun t _ ↦ ⟨t ^ 2 + 1, 0⟩) := by
  intro h; have hmass := (h 1 0).2.2.2.2.2.1
  have hdt : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).add_const (1 : ℝ)
  rw [hdt.deriv] at hmass; simp at hmass

/-- Bridge from `IsClassicalSWE1D` to `IsClassicalConservationSolution` (`d = 1`, `m = 2`) on any
spatial domain $\Omega$ in conserved coordinates. -/
theorem isClassicalConservationSolution_of_isClassicalSWE1D (Ω : Set (Fin 1 → ℝ)) {g : ℝ}
    {w : ℝ → ℝ → SWEPrim1D} (hSWE : IsClassicalSWE1D g w) :
    IsClassicalConservationSolution
      (fun _ : Fin 1 ↦ fun v : Fin 2 → ℝ ↦ sweFlux g (SWECons1D.toVec.symm v)) Ω
      (fun x : Fin 1 → ℝ ↦ (swePrimToCons (w 0 (x 0))).toVec)
      (fun (x : Fin 1 → ℝ) (t : ℝ) ↦ (swePrimToCons (w t (x 0))).toVec) := by
  rw [isClassicalConservationSolution_iff]
  have hflux_eq : ∀ (t : ℝ) (y : Fin 1 → ℝ),
      sweFlux g (SWECons1D.toVec.symm ((swePrimToCons (w t (y 0))).toVec)) =
        sweFluxPrim g (w t (y 0)) := fun t y ↦ by
    rw [Equiv.symm_apply_apply]; exact sweFlux_swePrimToCons g (hSWE t (y 0)).1.ne'
  refine ⟨fun _ _ ↦ rfl, fun x _ t _ ↦ ⟨?_, fun _ ↦ ?_⟩, fun x _ t _ c ↦ ?_⟩
  · obtain ⟨_, hht, _, hut, _, _, _⟩ := hSWE t (x 0)
    rw [differentiableAt_pi]; intro c; fin_cases c; · exact hht
    · exact hht.mul hut
  · obtain ⟨_, _, hhx, _, hux, _, _⟩ := hSWE t (x 0); simp_rw [hflux_eq t]
    have hproj : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) x := differentiableAt_apply 0 x
    have hhx' := hhx.comp x hproj; have hux' := hux.comp x hproj
    rw [differentiableAt_pi]; intro c; fin_cases c; · exact hhx'.mul hux'
    · exact (hhx'.mul (hux'.pow 2)).add ((hhx'.pow 2).const_mul ((1 / 2) * g))
  · obtain ⟨_, _, hhx, _, hux, hmass, hmom⟩ := hSWE t (x 0)
    let proj0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    simp only [Fin.sum_univ_one]; simp_rw [hflux_eq t]
    fin_cases c
    · have hcomp := ((hhx.mul hux).hasDerivAt.comp_hasFDerivAt x proj0.hasFDerivAt).fderiv
      have hfd : fderiv ℝ (fun y : Fin 1 → ℝ ↦ (w t (y 0)).h * (w t (y 0)).u) x =
          deriv (fun z ↦ (w t z).h * (w t z).u) (x 0) • proj0 := hcomp
      simp only [Fin.zero_eta, SWECons1D.toVec_zero, swePrimToCons_h, sweFluxPrim_zero]
      rw [hfd]; simpa [proj0, Pi.single_eq_same] using hmass
    · have hd_f1 : DifferentiableAt ℝ
          (fun z : ℝ ↦ (w t z).h * (w t z).u ^ 2 + (1 / 2) * g * (w t z).h ^ 2) (x 0) :=
        (hhx.mul (hux.pow 2)).add ((hhx.pow 2).const_mul ((1 / 2) * g))
      have hcomp := (hd_f1.hasDerivAt.comp_hasFDerivAt x proj0.hasFDerivAt).fderiv
      have hfd : fderiv ℝ (fun y : Fin 1 → ℝ ↦
          (w t (y 0)).h * (w t (y 0)).u ^ 2 + (1 / 2) * g * (w t (y 0)).h ^ 2) x =
          deriv (fun z ↦ (w t z).h * (w t z).u ^ 2 + (1 / 2) * g * (w t z).h ^ 2) (x 0) • proj0 :=
        hcomp
      simp only [Fin.mk_one, SWECons1D.toVec_one, swePrimToCons_m, sweFluxPrim_one]
      rw [hfd]; simpa [proj0, Pi.single_eq_same] using hmom

end ShallowWaterCarriers

/-! ### 2. Riemann Invariants, Inverse Recovery, and Characteristic Diagonalization -/

section RiemannInvariants

/-- Shallow-water wave celerity $c(g, h) = \sqrt{g h}$. -/
noncomputable def sweCelerity (g h : ℝ) : ℝ := Real.sqrt (g * h)
theorem sweCelerity_def (g h : ℝ) : sweCelerity g h = Real.sqrt (g * h) := by rfl
@[simp, grind =] theorem sweCelerity_apply (g h : ℝ) : sweCelerity g h = Real.sqrt (g * h) := by rfl
/-- Strict positivity of `sweCelerity g h` when `g > 0` and `h > 0`. -/
theorem sweCelerity_pos {g h : ℝ} (hg : 0 < g) (hh : 0 < h) : 0 < sweCelerity g h :=
  Real.sqrt_pos.mpr (mul_pos hg hh)

/-- Forward Riemann invariant $R_+(w) = u + 2\sqrt{g h}$. -/
noncomputable def sweRiemannPlus (g : ℝ) (w : SWEPrim1D) : ℝ := w.u + 2 * sweCelerity g w.h
theorem sweRiemannPlus_def (g : ℝ) (w : SWEPrim1D) :
    sweRiemannPlus g w = w.u + 2 * sweCelerity g w.h := by rfl
@[simp, grind =] theorem sweRiemannPlus_apply (g : ℝ) (w : SWEPrim1D) :
    sweRiemannPlus g w = w.u + 2 * Real.sqrt (g * w.h) := by rfl

/-- Backward Riemann invariant $R_-(w) = u - 2\sqrt{g h}$. -/
noncomputable def sweRiemannMinus (g : ℝ) (w : SWEPrim1D) : ℝ := w.u - 2 * sweCelerity g w.h
theorem sweRiemannMinus_def (g : ℝ) (w : SWEPrim1D) :
    sweRiemannMinus g w = w.u - 2 * sweCelerity g w.h := by rfl
@[simp, grind =] theorem sweRiemannMinus_apply (g : ℝ) (w : SWEPrim1D) :
    sweRiemannMinus g w = w.u - 2 * Real.sqrt (g * w.h) := by rfl

/-- Explicit height recovery $h = (R_+ - R_-)^2 / (16 g)$ from shallow-water Riemann invariants. -/
noncomputable def sweHeightFromRiemann (g rPlus rMinus : ℝ) : ℝ := (rPlus - rMinus) ^ 2 / (16 * g)
theorem sweHeightFromRiemann_def (g rPlus rMinus : ℝ) :
    sweHeightFromRiemann g rPlus rMinus = (rPlus - rMinus) ^ 2 / (16 * g) := by rfl
@[simp, grind =] theorem sweHeightFromRiemann_apply (g rPlus rMinus : ℝ) :
    sweHeightFromRiemann g rPlus rMinus = (rPlus - rMinus) ^ 2 / (16 * g) := by rfl
/-- Equivalent factored form $h = g^{-1} ((R_+ - R_-) / 4)^2$ of `sweHeightFromRiemann`. -/
theorem sweHeightFromRiemann_eq_inv_mul_sq (g rPlus rMinus : ℝ) :
    sweHeightFromRiemann g rPlus rMinus = g⁻¹ * ((rPlus - rMinus) / 4) ^ 2 := by
  rw [sweHeightFromRiemann_apply]; ring

/-- Explicit velocity recovery $u = \frac{1}{2}(R_+ + R_-)$ from Riemann invariants. -/
noncomputable def sweVelFromRiemann (rPlus rMinus : ℝ) : ℝ := (rPlus + rMinus) / 2
theorem sweVelFromRiemann_def (rPlus rMinus : ℝ) :
    sweVelFromRiemann rPlus rMinus = (rPlus + rMinus) / 2 := by rfl
@[simp, grind =] theorem sweVelFromRiemann_apply (rPlus rMinus : ℝ) :
    sweVelFromRiemann rPlus rMinus = (rPlus + rMinus) / 2 := by rfl

/-- Bundled primitive state recovered from `(rPlus, rMinus)`. -/
noncomputable def sweFromRiemann (g rPlus rMinus : ℝ) : SWEPrim1D :=
  ⟨sweHeightFromRiemann g rPlus rMinus, sweVelFromRiemann rPlus rMinus⟩
@[simp, grind =] theorem sweFromRiemann_h (g rPlus rMinus : ℝ) :
    (sweFromRiemann g rPlus rMinus).h = sweHeightFromRiemann g rPlus rMinus := by rfl
@[simp, grind =] theorem sweFromRiemann_u (g rPlus rMinus : ℝ) :
    (sweFromRiemann g rPlus rMinus).u = sweVelFromRiemann rPlus rMinus := by rfl

/-- Left-inverse height recovery for `g > 0`, `w.h ≥ 0`. -/
theorem sweHeightFromRiemann_riemann {g : ℝ} (hg : 0 < g) {w : SWEPrim1D} (hh : 0 ≤ w.h) :
    sweHeightFromRiemann g (sweRiemannPlus g w) (sweRiemannMinus g w) = w.h := by
  rw [sweHeightFromRiemann_eq_inv_mul_sq, sweRiemannPlus_apply, sweRiemannMinus_apply]
  have hdiff : (w.u + 2 * Real.sqrt (g * w.h) - (w.u - 2 * Real.sqrt (g * w.h))) / 4 =
      Real.sqrt (g * w.h) := by ring
  rw [hdiff, Real.sq_sqrt (mul_nonneg hg.le hh), inv_mul_cancel_left₀ hg.ne' w.h]

/-- Left-inverse velocity recovery. -/
theorem sweVelFromRiemann_riemann (g : ℝ) (w : SWEPrim1D) :
    sweVelFromRiemann (sweRiemannPlus g w) (sweRiemannMinus g w) = w.u := by
  simp only [sweVelFromRiemann_apply, sweRiemannPlus_apply, sweRiemannMinus_apply]; ring

/-- Left-inverse identity `sweFromRiemann g (R_+ w) (R_- w) = w` for `g > 0`, `w.h ≥ 0`. -/
theorem sweFromRiemann_riemann {g : ℝ} (hg : 0 < g) {w : SWEPrim1D} (hh : 0 ≤ w.h) :
    sweFromRiemann g (sweRiemannPlus g w) (sweRiemannMinus g w) = w := by
  ext; · exact sweHeightFromRiemann_riemann hg hh
  · exact sweVelFromRiemann_riemann g w

/-- Right-inverse identity for `sweRiemannPlus` when `g > 0` and `rMinus ≤ rPlus`. -/
theorem sweRiemannPlus_sweFromRiemann {g rPlus rMinus : ℝ} (hg : 0 < g) (hr : rMinus ≤ rPlus) :
    sweRiemannPlus g (sweFromRiemann g rPlus rMinus) = rPlus := by
  rw [sweRiemannPlus_apply, sweFromRiemann_h, sweFromRiemann_u,
    sweHeightFromRiemann_eq_inv_mul_sq, sweVelFromRiemann_apply,
    mul_inv_cancel_left₀ hg.ne', Real.sqrt_sq (by linarith)]; ring

/-- Right-inverse identity for `sweRiemannMinus` when `g > 0` and `rMinus ≤ rPlus`. -/
theorem sweRiemannMinus_sweFromRiemann {g rPlus rMinus : ℝ} (hg : 0 < g) (hr : rMinus ≤ rPlus) :
    sweRiemannMinus g (sweFromRiemann g rPlus rMinus) = rMinus := by
  rw [sweRiemannMinus_apply, sweFromRiemann_h, sweFromRiemann_u,
    sweHeightFromRiemann_eq_inv_mul_sq, sweVelFromRiemann_apply,
    mul_inv_cancel_left₀ hg.ne', Real.sqrt_sq (by linarith)]; ring

/-- Right-inverse pair identity on `rMinus ≤ rPlus`. -/
theorem sweRiemann_right_inv {g rPlus rMinus : ℝ} (hg : 0 < g) (hr : rMinus ≤ rPlus) :
    (sweRiemannPlus g (sweFromRiemann g rPlus rMinus),
      sweRiemannMinus g (sweFromRiemann g rPlus rMinus)) = (rPlus, rMinus) :=
  Prod.ext (sweRiemannPlus_sweFromRiemann hg hr) (sweRiemannMinus_sweFromRiemann hg hr)

/-- Bijection for `g > 0` between strictly wet states `{w : SWEPrim1D // w.IsWet}` and strictly
ordered Riemann-invariant pairs `{r : ℝ × ℝ // r.2 < r.1}`. -/
noncomputable def sweRiemannEquiv {g : ℝ} (hg : 0 < g) :
    {w : SWEPrim1D // w.IsWet} ≃ {r : ℝ × ℝ // r.2 < r.1} where
  toFun w := ⟨(sweRiemannPlus g w.1, sweRiemannMinus g w.1), by
    have hc := sweCelerity_pos hg w.2
    simp only [sweRiemannPlus_def, sweRiemannMinus_def]; linarith⟩
  invFun r := ⟨sweFromRiemann g r.1.1 r.1.2, by
    rw [SWEPrim1D.isWet_iff, sweFromRiemann_h, sweHeightFromRiemann_apply]
    exact div_pos (pow_pos (sub_pos.mpr r.2) 2) (by linarith)⟩
  left_inv w := Subtype.ext (sweFromRiemann_riemann hg w.2.le)
  right_inv r := Subtype.ext (sweRiemann_right_inv hg r.2.le)
@[simp, grind =] theorem sweRiemannEquiv_coe {g : ℝ} (hg : 0 < g) (w : {w : SWEPrim1D // w.IsWet}) :
    (sweRiemannEquiv hg w : ℝ × ℝ) = (sweRiemannPlus g w.1, sweRiemannMinus g w.1) := by rfl
@[simp, grind =] theorem sweRiemannEquiv_symm_coe {g : ℝ} (hg : 0 < g)
    (r : {r : ℝ × ℝ // r.2 < r.1}) :
    ((sweRiemannEquiv hg).symm r : SWEPrim1D) = sweFromRiemann g r.1.1 r.1.2 := by rfl

/-- Exact smooth characteristic transport diagonalization of the 1D shallow-water system:
$\partial_t R_\pm + (u \pm \sqrt{g h})\,\partial_x R_\pm = 0$. -/
theorem swe_riemann_characteristic_transport {g : ℝ} (hg : 0 < g) {w : ℝ → ℝ → SWEPrim1D}
    (hSWE : IsClassicalSWE1D g w) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ sweRiemannPlus g (w s x)) t ∧
    DifferentiableAt ℝ (fun y ↦ sweRiemannPlus g (w t y)) x ∧
    DifferentiableAt ℝ (fun s ↦ sweRiemannMinus g (w s x)) t ∧
    DifferentiableAt ℝ (fun y ↦ sweRiemannMinus g (w t y)) x ∧
    deriv (fun s ↦ sweRiemannPlus g (w s x)) t +
      ((w t x).u + sweCelerity g (w t x).h) * deriv (fun y ↦ sweRiemannPlus g (w t y)) x = 0 ∧
    deriv (fun s ↦ sweRiemannMinus g (w s x)) t +
      ((w t x).u - sweCelerity g (w t x).h) * deriv (fun y ↦ sweRiemannMinus g (w t y)) x = 0 := by
  obtain ⟨hh_pos, hh_t, hh_x, hu_t, hu_x, hmass, hmom⟩ := hSWE t x
  let h₀ := (w t x).h; let u₀ := (w t x).u
  let ht_val := deriv (fun s ↦ (w s x).h) t; let hx_val := deriv (fun y ↦ (w t y).h) x
  let ut_val := deriv (fun s ↦ (w s x).u) t; let ux_val := deriv (fun y ↦ (w t y).u) x
  let c := Real.sqrt (g * h₀)
  have hgh_pos : 0 < g * h₀ := mul_pos hg hh_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hgh_pos
  have hc_sq : c ^ 2 = g * h₀ := Real.sq_sqrt hgh_pos.le
  have hmass_exp : ht_val + (hx_val * u₀ + h₀ * ux_val) = 0 := by
    have hprod_x : deriv (fun y ↦ (w t y).h * (w t y).u) x = hx_val * u₀ + h₀ * ux_val :=
      (hh_x.hasDerivAt.mul hu_x.hasDerivAt).deriv
    simpa [ht_val, hprod_x] using hmass
  have hmom_prim : ut_val + u₀ * ux_val + g * hx_val = 0 := by
    have hprod_t : deriv (fun s ↦ (w s x).h * (w s x).u) t = ht_val * u₀ + h₀ * ut_val :=
      (hh_t.hasDerivAt.mul hu_t.hasDerivAt).deriv
    have hflux_x : deriv (fun y ↦ (w t y).h * (w t y).u ^ 2 + (1 / 2) * g * (w t y).h ^ 2) x =
        hx_val * u₀ ^ 2 + h₀ * ((2 : ℝ) * u₀ ^ (2 - 1) * ux_val) +
          (1 / 2) * g * ((2 : ℝ) * h₀ ^ (2 - 1) * hx_val) :=
      ((hh_x.hasDerivAt.mul (hu_x.hasDerivAt.pow 2)).add
        ((hh_x.hasDerivAt.pow 2).const_mul ((1 / 2) * g))).deriv
    have hmom_exp : (ht_val * u₀ + h₀ * ut_val) +
        (hx_val * u₀ ^ 2 + 2 * h₀ * u₀ * ux_val + g * h₀ * hx_val) = 0 := by
      rw [hprod_t, hflux_x] at hmom; linarith
    have hmul_eq : h₀ * (ut_val + u₀ * ux_val + g * hx_val) = 0 := by
      linear_combination hmom_exp - u₀ * hmass_exp
    exact (mul_eq_zero.mp hmul_eq).resolve_left hh_pos.ne'
  have hsqrt_t : HasDerivAt (fun s ↦ 2 * Real.sqrt (g * (w s x).h)) ((g * ht_val) / c) t := by
    refine (((hh_t.hasDerivAt.const_mul g).sqrt hgh_pos.ne').const_mul 2).congr_deriv ?_
    change 2 * (g * ht_val / (2 * c)) = g * ht_val / c; field_simp [hc_pos.ne']
  have hsqrt_x : HasDerivAt (fun y ↦ 2 * Real.sqrt (g * (w t y).h)) ((g * hx_val) / c) x := by
    refine (((hh_x.hasDerivAt.const_mul g).sqrt hgh_pos.ne').const_mul 2).congr_deriv ?_
    change 2 * (g * hx_val / (2 * c)) = g * hx_val / c; field_simp [hc_pos.ne']
  have hwPlus_t : HasDerivAt (fun s ↦ sweRiemannPlus g (w s x)) (ut_val + g * ht_val / c) t :=
    hu_t.hasDerivAt.add hsqrt_t
  have hwPlus_x : HasDerivAt (fun y ↦ sweRiemannPlus g (w t y)) (ux_val + g * hx_val / c) x :=
    hu_x.hasDerivAt.add hsqrt_x
  have hwMinus_t : HasDerivAt (fun s ↦ sweRiemannMinus g (w s x)) (ut_val - g * ht_val / c) t :=
    hu_t.hasDerivAt.sub hsqrt_t
  have hwMinus_x : HasDerivAt (fun y ↦ sweRiemannMinus g (w t y)) (ux_val - g * hx_val / c) x :=
    hu_x.hasDerivAt.sub hsqrt_x
  refine ⟨hwPlus_t.differentiableAt, hwPlus_x.differentiableAt,
    hwMinus_t.differentiableAt, hwMinus_x.differentiableAt, ?_, ?_⟩
  · rw [hwPlus_t.deriv, hwPlus_x.deriv, sweCelerity_apply]
    change ut_val + g * ht_val / c + (u₀ + c) * (ux_val + g * hx_val / c) = 0
    have hnum : c * ut_val + g * ht_val + (u₀ + c) * (c * ux_val + g * hx_val) = 0 := by
      linear_combination c * hmom_prim + g * hmass_exp + ux_val * hc_sq
    field_simp [hc_pos.ne']; linarith
  · rw [hwMinus_t.deriv, hwMinus_x.deriv, sweCelerity_apply]
    change ut_val - g * ht_val / c + (u₀ - c) * (ux_val - g * hx_val / c) = 0
    have hnum : c * ut_val - g * ht_val + (u₀ - c) * (c * ux_val - g * hx_val) = 0 := by
      linear_combination c * hmom_prim - g * hmass_exp - ux_val * hc_sq
    field_simp [hc_pos.ne']; linarith

end RiemannInvariants

/-! ### 3. Three-Component Shallow-Water Initial-Condition Families -/

section BenchmarkInitialData

/-- Forward perturbed Riemann invariant
$R_+ = (u_0 + 2\sqrt{g h_0}) + \varepsilon_R \sqrt{g h_0}\,s_+$. -/
noncomputable def swePerturbedRiemannPlus (h₀ u₀ g εR sPlus : ℝ) : ℝ :=
  sweRiemannPlus g ⟨h₀, u₀⟩ + εR * sweCelerity g h₀ * sPlus
theorem swePerturbedRiemannPlus_def (h₀ u₀ g εR sPlus : ℝ) :
    swePerturbedRiemannPlus h₀ u₀ g εR sPlus =
      sweRiemannPlus g ⟨h₀, u₀⟩ + εR * sweCelerity g h₀ * sPlus := by rfl
@[simp, grind =] theorem swePerturbedRiemannPlus_apply (h₀ u₀ g εR sPlus : ℝ) :
    swePerturbedRiemannPlus h₀ u₀ g εR sPlus =
      u₀ + 2 * Real.sqrt (g * h₀) + εR * Real.sqrt (g * h₀) * sPlus := by rfl

/-- Backward perturbed Riemann invariant
$R_- = (u_0 - 2\sqrt{g h_0}) + \varepsilon_R A \sqrt{g h_0}\,s_-$ with asymmetry factor `A`. -/
noncomputable def swePerturbedRiemannMinus (h₀ u₀ g εR A sMinus : ℝ) : ℝ :=
  sweRiemannMinus g ⟨h₀, u₀⟩ + εR * A * sweCelerity g h₀ * sMinus
theorem swePerturbedRiemannMinus_def (h₀ u₀ g εR A sMinus : ℝ) :
    swePerturbedRiemannMinus h₀ u₀ g εR A sMinus =
      sweRiemannMinus g ⟨h₀, u₀⟩ + εR * A * sweCelerity g h₀ * sMinus := by rfl
@[simp, grind =] theorem swePerturbedRiemannMinus_apply (h₀ u₀ g εR A sMinus : ℝ) :
    swePerturbedRiemannMinus h₀ u₀ g εR A sMinus =
      u₀ - 2 * Real.sqrt (g * h₀) + εR * A * Real.sqrt (g * h₀) * sMinus := by rfl

/-- Quantitative gap bound $R_+ - R_- \ge (4 - \varepsilon_R(1 + |A|))\sqrt{g h_0}$ for
$|s_\pm| \le 1$ and $\varepsilon_R \ge 0$. -/
theorem swePerturbedRiemann_sub_ge {h₀ g εR A sPlus sMinus : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hε : 0 ≤ εR) (hsPlus : |sPlus| ≤ 1) (hsMinus : |sMinus| ≤ 1)
    (u₀ : ℝ) :
    (4 - εR * (1 + |A|)) * sweCelerity g h₀ ≤
      swePerturbedRiemannPlus h₀ u₀ g εR sPlus - swePerturbedRiemannMinus h₀ u₀ g εR A sMinus := by
  have hc₀ : 0 ≤ Real.sqrt (g * h₀) := (sweCelerity_pos hg hh₀).le
  have hp : -(εR * Real.sqrt (g * h₀)) ≤ εR * Real.sqrt (g * h₀) * sPlus := by
    nlinarith [neg_le_of_abs_le hsPlus, mul_nonneg hε hc₀]
  have hm : εR * A * Real.sqrt (g * h₀) * sMinus ≤ εR * |A| * Real.sqrt (g * h₀) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hc₀]
    exact (mul_le_mul_of_nonneg_left hsMinus (by positivity)).trans_eq (mul_one _)
  simp only [swePerturbedRiemannPlus_apply, swePerturbedRiemannMinus_apply, sweCelerity_apply]
  linarith

/-- Strict ordering $R_- < R_+$ and wet positivity $h > 0$ when $\varepsilon_R (1 + |A|) < 4$. -/
theorem isWet_sweFromRiemann_perturbed {h₀ g εR A sPlus sMinus : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hε : 0 ≤ εR) (hbound : εR * (1 + |A|) < 4)
    (hsPlus : |sPlus| ≤ 1) (hsMinus : |sMinus| ≤ 1) (u₀ : ℝ) :
    swePerturbedRiemannMinus h₀ u₀ g εR A sMinus < swePerturbedRiemannPlus h₀ u₀ g εR sPlus ∧
    (sweFromRiemann g (swePerturbedRiemannPlus h₀ u₀ g εR sPlus)
      (swePerturbedRiemannMinus h₀ u₀ g εR A sMinus)).IsWet := by
  have hpos : 0 < (4 - εR * (1 + |A|)) * sweCelerity g h₀ :=
    mul_pos (by linarith) (sweCelerity_pos hg hh₀)
  have hgap := swePerturbedRiemann_sub_ge (A := A) hg hh₀ hε hsPlus hsMinus u₀
  have hlt : swePerturbedRiemannMinus h₀ u₀ g εR A sMinus <
      swePerturbedRiemannPlus h₀ u₀ g εR sPlus := by linarith
  refine ⟨hlt, ?_⟩
  rw [SWEPrim1D.isWet_iff, sweFromRiemann_h, sweHeightFromRiemann_apply]
  exact div_pos (pow_pos (sub_pos.mpr hlt) 2) (by linarith)

/-- Wet-positivity specialization for symmetric perturbations `A = 1`,
$\varepsilon_R \in [0.08, 0.22]$, and $(h_0, u_0) = (1, 0)$. -/
theorem isWet_swePerturbedRiemann_benchmark {g εR sPlus sMinus : ℝ}
    (hg : 0 < g) (hε : εR ∈ Icc (0.08 : ℝ) 0.22) (hsPlus : |sPlus| ≤ 1) (hsMinus : |sMinus| ≤ 1) :
    (sweFromRiemann g (swePerturbedRiemannPlus 1 0 g εR sPlus)
      (swePerturbedRiemannMinus 1 0 g εR 1 sMinus)).IsWet :=
  (isWet_sweFromRiemann_perturbed hg zero_lt_one (by linarith [hε.1])
    (by rw [abs_one]; linarith [hε.2]) hsPlus hsMinus 0).2

/-- Coupled smooth primitive perturbation $(h_0 + \varepsilon_h s_h,\, u_0 + A_u s_u)$. -/
def sweCoupledSmoothPrim (h₀ u₀ εh Au sh su : ℝ) : SWEPrim1D := ⟨h₀ + εh * sh, u₀ + Au * su⟩
theorem sweCoupledSmoothPrim_def (h₀ u₀ εh Au sh su : ℝ) :
    sweCoupledSmoothPrim h₀ u₀ εh Au sh su = ⟨h₀ + εh * sh, u₀ + Au * su⟩ := by rfl
@[simp, grind =] theorem sweCoupledSmoothPrim_h (h₀ u₀ εh Au sh su : ℝ) :
    (sweCoupledSmoothPrim h₀ u₀ εh Au sh su).h = h₀ + εh * sh := by rfl
@[simp, grind =] theorem sweCoupledSmoothPrim_u (h₀ u₀ εh Au sh su : ℝ) :
    (sweCoupledSmoothPrim h₀ u₀ εh Au sh su).u = u₀ + Au * su := by rfl

/-- Strict wet positivity of `sweCoupledSmoothPrim` whenever $|s_h| \le 1$ and $|\varepsilon_h| <
h_0$. -/
theorem isWet_sweCoupledSmoothPrim {h₀ εh sh : ℝ}
    (hε : |εh| < h₀) (hsh : |sh| ≤ 1) (u₀ Au su : ℝ) :
    (sweCoupledSmoothPrim h₀ u₀ εh Au sh su).IsWet := by
  rw [SWEPrim1D.isWet_iff, sweCoupledSmoothPrim_h]
  have hprod : |εh * sh| ≤ |εh| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hsh (abs_nonneg εh)).trans_eq (mul_one _)
  linarith [neg_le_of_abs_le hprod]

/-- Height bounds and wet admissibility for $h_0 = 1$, $\varepsilon_h \in [0.10, 0.22]$, and
$|s_h| \le 1$. -/
theorem sweCoupledSmoothPrim_benchmark_bounds {εh sh : ℝ}
    (hε : εh ∈ Icc (0.10 : ℝ) 0.22) (hsh : |sh| ≤ 1) (u₀ Au su : ℝ) :
    0.78 ≤ (sweCoupledSmoothPrim 1 u₀ εh Au sh su).h ∧
    (sweCoupledSmoothPrim 1 u₀ εh Au sh su).h ≤ 1.22 ∧
    (sweCoupledSmoothPrim 1 u₀ εh Au sh su).IsWet := by
  have hsh' := abs_le.mp hsh; have hε0 : 0 ≤ εh := by linarith [hε.1]
  refine ⟨by simp; nlinarith [hsh'.1, hε.2], by simp; nlinarith [hsh'.2, hε.2], ?_⟩
  exact isWet_sweCoupledSmoothPrim (by rw [abs_of_nonneg hε0]; linarith [hε.2]) hsh u₀ Au su

/-- `1`-periodic circle distance $d(x, x_c) = \min(\{x - x_c\},\, 1 - \{x - x_c\})$. -/
noncomputable def periodicDist1D (x xc : ℝ) : ℝ :=
  min (Int.fract (x - xc)) (1 - Int.fract (x - xc))
theorem periodicDist1D_def (x xc : ℝ) :
    periodicDist1D x xc = min (Int.fract (x - xc)) (1 - Int.fract (x - xc)) := by rfl
@[simp, grind =] theorem periodicDist1D_apply (x xc : ℝ) :
    periodicDist1D x xc = min (Int.fract (x - xc)) (1 - Int.fract (x - xc)) := by rfl

/-- Bounds $0 \le d(x, x_c) \le 1 / 2$ of `periodicDist1D`. -/
theorem periodicDist1D_bounds (x xc : ℝ) :
    0 ≤ periodicDist1D x xc ∧ periodicDist1D x xc ≤ 1 / 2 :=
  ⟨le_min (Int.fract_nonneg (x - xc)) (sub_nonneg.mpr (Int.fract_lt_one (x - xc)).le), by
    rw [periodicDist1D_apply]
    linarith [min_le_left (Int.fract (x - xc)) (1 - Int.fract (x - xc)),
      min_le_right (Int.fract (x - xc)) (1 - Int.fract (x - xc))]⟩

/-- Exact `1`-periodicity of `x ↦ periodicDist1D x xc`. -/
theorem periodic_periodicDist1D (xc : ℝ) : Function.Periodic (fun x ↦ periodicDist1D x xc) 1 := by
  intro x; simp only [periodicDist1D_apply, show x + 1 - xc = x - xc + 1 by ring, Int.fract_add_one]

/-- Hyperbolic-tangent smoothing window $\chi = \frac{1}{2}(1 + \tanh((w - |d|) / \delta))$. -/
noncomputable def smoothedWindow (w δ dist : ℝ) : ℝ := (1 / 2) * (1 + Real.tanh ((w - |dist|) / δ))
theorem smoothedWindow_def (w δ dist : ℝ) :
    smoothedWindow w δ dist = (1 / 2) * (1 + Real.tanh ((w - |dist|) / δ)) := by rfl
@[simp, grind =] theorem smoothedWindow_apply (w δ dist : ℝ) :
    smoothedWindow w δ dist = (1 / 2) * (1 + Real.tanh ((w - |dist|) / δ)) := by rfl
/-- Strict unit-interval bounds $0 < \chi < 1$ for `smoothedWindow`. -/
theorem smoothedWindow_mem_Ioo (w δ dist : ℝ) : smoothedWindow w δ dist ∈ Ioo (0 : ℝ) 1 :=
  ⟨by rw [smoothedWindow_apply]; linarith [Real.neg_one_lt_tanh ((w - |dist|) / δ)],
   by rw [smoothedWindow_apply]; linarith [Real.tanh_lt_one ((w - |dist|) / δ)]⟩

/-- `1`-periodic smoothed Riemann scalar profile
$f(x) = f_{\mathrm{out}} + (f_{\mathrm{in}} - f_{\mathrm{out}})\,\chi(x)$. -/
noncomputable def smoothedRiemannPeriodic (fOut fIn w δ xc x : ℝ) : ℝ :=
  fOut + (fIn - fOut) * smoothedWindow w δ (periodicDist1D x xc)
theorem smoothedRiemannPeriodic_def (fOut fIn w δ xc x : ℝ) :
    smoothedRiemannPeriodic fOut fIn w δ xc x =
      fOut + (fIn - fOut) * smoothedWindow w δ (periodicDist1D x xc) := by rfl
@[simp, grind =] theorem smoothedRiemannPeriodic_apply (fOut fIn w δ xc x : ℝ) :
    smoothedRiemannPeriodic fOut fIn w δ xc x =
      fOut + (fIn - fOut) * smoothedWindow w δ (periodicDist1D x xc) := by rfl
/-- Exact `1`-periodicity of `smoothedRiemannPeriodic fOut fIn w δ xc`. -/
theorem periodic_smoothedRiemannPeriodic (fOut fIn w δ xc : ℝ) :
    Function.Periodic (smoothedRiemannPeriodic fOut fIn w δ xc) 1 :=
  fun x ↦ by simp only [smoothedRiemannPeriodic_apply, periodic_periodicDist1D xc x]

/-- Extremum bounds $\min(f_{\mathrm{out}}, f_{\mathrm{in}}) \le f(x) \le
\max(f_{\mathrm{out}}, f_{\mathrm{in}})$. -/
theorem smoothedRiemannPeriodic_mem_Icc (fOut fIn w δ xc x : ℝ) :
    smoothedRiemannPeriodic fOut fIn w δ xc x ∈ Icc (min fOut fIn) (max fOut fIn) := by
  obtain ⟨h0, h1⟩ := smoothedWindow_mem_Ioo w δ (periodicDist1D x xc)
  have hconv : smoothedRiemannPeriodic fOut fIn w δ xc x =
      (1 - smoothedWindow w δ (periodicDist1D x xc)) * fOut +
        smoothedWindow w δ (periodicDist1D x xc) * fIn := by
    rw [smoothedRiemannPeriodic_apply]; ring
  rw [hconv]
  exact ⟨by nlinarith [min_le_left fOut fIn, min_le_right fOut fIn],
    by nlinarith [le_max_left fOut fIn, le_max_right fOut fIn]⟩

/-- Strict positivity of `smoothedRiemannPeriodic hOut hIn w δ xc x` when $h_{\mathrm{out}} > 0$
and $h_{\mathrm{in}} > 0$. -/
theorem smoothedRiemannPeriodic_pos {hOut hIn : ℝ} (hhOut : 0 < hOut) (hhIn : 0 < hIn)
    (w δ xc x : ℝ) : 0 < smoothedRiemannPeriodic hOut hIn w δ xc x :=
  lt_of_lt_of_le (lt_min hhOut hhIn) (smoothedRiemannPeriodic_mem_Icc hOut hIn w δ xc x).1

/-- Full primitive periodic smoothed Riemann state $(h(x), u(x))$. -/
noncomputable def sweSmoothedRiemannPrim (hOut hIn uOut uIn w δ xc x : ℝ) : SWEPrim1D :=
  ⟨smoothedRiemannPeriodic hOut hIn w δ xc x, smoothedRiemannPeriodic uOut uIn w δ xc x⟩
@[simp, grind =] theorem sweSmoothedRiemannPrim_h (hOut hIn uOut uIn w δ xc x : ℝ) :
    (sweSmoothedRiemannPrim hOut hIn uOut uIn w δ xc x).h =
      smoothedRiemannPeriodic hOut hIn w δ xc x := by rfl
@[simp, grind =] theorem sweSmoothedRiemannPrim_u (hOut hIn uOut uIn w δ xc x : ℝ) :
    (sweSmoothedRiemannPrim hOut hIn uOut uIn w δ xc x).u =
      smoothedRiemannPeriodic uOut uIn w δ xc x := by rfl

/-- Exact `1`-periodicity of `sweSmoothedRiemannPrim`. -/
theorem periodic_sweSmoothedRiemannPrim (hOut hIn uOut uIn w δ xc : ℝ) :
    Function.Periodic (sweSmoothedRiemannPrim hOut hIn uOut uIn w δ xc) 1 := by
  intro x; ext; · exact periodic_smoothedRiemannPeriodic hOut hIn w δ xc x
  · exact periodic_smoothedRiemannPeriodic uOut uIn w δ xc x

/-- Strict wet admissibility of `sweSmoothedRiemannPrim` whenever $h_{\mathrm{out}} > 0$ and
$h_{\mathrm{in}} > 0$ (in particular for $h_{\mathrm{out}} \in [0.2, 0.9]$ and
$h_{\mathrm{in}} \in [1.2, 2.0]$). -/
theorem isWet_sweSmoothedRiemannPrim {hOut hIn : ℝ} (hhOut : 0 < hOut) (hhIn : 0 < hIn)
    (uOut uIn w δ xc x : ℝ) : (sweSmoothedRiemannPrim hOut hIn uOut uIn w δ xc x).IsWet :=
  smoothedRiemannPeriodic_pos hhOut hhIn w δ xc x

end BenchmarkInitialData

/-! ### 4. Shallow-Water Scaling Symmetry and Froude Invariance -/

section ScalingSymmetry

/-- Homogeneous shallow-water state scaling
`scaleSWEPrim α β w = ⟨(α / β)^2 * w.h, (α / β) * w.u⟩`. -/
noncomputable def scaleSWEPrim (α β : ℝ) (w : SWEPrim1D) : SWEPrim1D :=
  ⟨(α / β) ^ 2 * w.h, (α / β) * w.u⟩
theorem scaleSWEPrim_def (α β : ℝ) (w : SWEPrim1D) :
    scaleSWEPrim α β w = ⟨(α / β) ^ 2 * w.h, (α / β) * w.u⟩ := by rfl
@[simp, grind =] theorem scaleSWEPrim_h (α β : ℝ) (w : SWEPrim1D) :
    (scaleSWEPrim α β w).h = (α / β) ^ 2 * w.h := by rfl
@[simp, grind =] theorem scaleSWEPrim_u (α β : ℝ) (w : SWEPrim1D) :
    (scaleSWEPrim α β w).u = (α / β) * w.u := by rfl

/-- Multiplicative composition law for `scaleSWEPrim`. -/
theorem scaleSWEPrim_comp (α₁ β₁ α₂ β₂ : ℝ) (w : SWEPrim1D) :
    scaleSWEPrim α₁ β₁ (scaleSWEPrim α₂ β₂ w) = scaleSWEPrim (α₁ * α₂) (β₁ * β₂) w := by
  ext <;> simp <;> ring

/-- Inverse recovery for `scaleSWEPrim` when `α ≠ 0` and `β ≠ 0`. -/
theorem scaleSWEPrim_inv_comp {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (w : SWEPrim1D) :
    scaleSWEPrim α⁻¹ β⁻¹ (scaleSWEPrim α β w) = w := by
  rw [scaleSWEPrim_comp, inv_mul_cancel₀ hα, inv_mul_cancel₀ hβ]; ext <;> simp

/-- Wet-state invariance under `scaleSWEPrim α β` for `α ≠ 0` and `β ≠ 0`. -/
theorem isWet_scaleSWEPrim_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (w : SWEPrim1D) :
    (scaleSWEPrim α β w).IsWet ↔ w.IsWet := by
  simp only [SWEPrim1D.isWet_iff, scaleSWEPrim_h]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (div_ne_zero hα hβ))

/-- Local Froude number $\mathrm{Fr}(g, w) = |u| / \sqrt{g h}$. -/
noncomputable def sweFroude (g : ℝ) (w : SWEPrim1D) : ℝ := |w.u| / sweCelerity g w.h
theorem sweFroude_def (g : ℝ) (w : SWEPrim1D) : sweFroude g w = |w.u| / sweCelerity g w.h := by rfl
@[simp, grind =] theorem sweFroude_apply (g : ℝ) (w : SWEPrim1D) :
    sweFroude g w = |w.u| / Real.sqrt (g * w.h) := by rfl

/-- Exact Froude-number invariance under `scaleSWEPrim α β` (`α ≠ 0`, `β ≠ 0`). -/
theorem sweFroude_scaleSWEPrim {g α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (w : SWEPrim1D) :
    sweFroude g (scaleSWEPrim α β w) = sweFroude g w := by
  have hab : |α / β| ≠ 0 := abs_ne_zero.mpr (div_ne_zero hα hβ)
  simp only [sweFroude_apply, scaleSWEPrim_h, scaleSWEPrim_u]
  rw [abs_mul, show g * ((α / β) ^ 2 * w.h) = (α / β) ^ 2 * (g * w.h) by ring,
    Real.sqrt_mul (sq_nonneg (α / β)), Real.sqrt_sq_eq_abs,
    mul_div_mul_left |w.u| (Real.sqrt (g * w.h)) hab]

/-- Space-time shallow-water symmetry transformation
$\tilde{w}(t, x) = \mathrm{scaleSWEPrim}\,\alpha\,\beta\,(w(t / \beta, x / \alpha))$. -/
noncomputable def rescaleSWEPrim (α β : ℝ) (w : ℝ → ℝ → SWEPrim1D) (t x : ℝ) : SWEPrim1D :=
  scaleSWEPrim α β (w (t / β) (x / α))
theorem rescaleSWEPrim_def (α β : ℝ) (w : ℝ → ℝ → SWEPrim1D) (t x : ℝ) :
    rescaleSWEPrim α β w t x = scaleSWEPrim α β (w (t / β) (x / α)) := by rfl
@[simp, grind =] theorem rescaleSWEPrim_apply (α β : ℝ) (w : ℝ → ℝ → SWEPrim1D) (t x : ℝ) :
    rescaleSWEPrim α β w t x = scaleSWEPrim α β (w (t / β) (x / α)) := by rfl

/-- Inverse space-time recovery for `rescaleSWEPrim` when `α ≠ 0` and `β ≠ 0`. -/
theorem rescaleSWEPrim_inv_comp {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (w : ℝ → ℝ → SWEPrim1D) :
    rescaleSWEPrim α⁻¹ β⁻¹ (rescaleSWEPrim α β w) = w := by
  funext t x
  simp only [rescaleSWEPrim_apply, div_inv_eq_mul, mul_div_cancel_right₀ t hβ,
    mul_div_cancel_right₀ x hα, scaleSWEPrim_inv_comp hα hβ]

private lemma hasDerivAt_const_mul_div_arg {f : ℝ → ℝ} {c β z : ℝ}
    (hf : DifferentiableAt ℝ f (z / β)) :
    HasDerivAt (fun s ↦ c * f (s / β)) (c * (β⁻¹ * deriv f (z / β))) z := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / β) β⁻¹ z :=
    ((hasDerivAt_id' z).div_const β).congr_deriv (one_div β)
  exact ((hf.hasDerivAt.scomp z hdiv).const_mul c).congr_deriv (by simp)

private lemma isClassicalSWE1D_rescale {g α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : ℝ → ℝ → SWEPrim1D} (hSWE : IsClassicalSWE1D g w) :
    IsClassicalSWE1D g (rescaleSWEPrim α β w) := by
  intro t x
  obtain ⟨hwet, hh_t, hh_x, hu_t, hu_x, hmass, hmom⟩ := hSWE (t / β) (x / α)
  have hh_t_res := hasDerivAt_const_mul_div_arg (f := fun s ↦ (w s (x / α)).h)
    (c := (α / β) ^ 2) hh_t
  have hh_x_res := hasDerivAt_const_mul_div_arg (f := fun y ↦ (w (t / β) y).h)
    (c := (α / β) ^ 2) hh_x
  have hu_t_res := hasDerivAt_const_mul_div_arg (f := fun s ↦ (w s (x / α)).u) (c := α / β) hu_t
  have hu_x_res := hasDerivAt_const_mul_div_arg (f := fun y ↦ (w (t / β) y).u) (c := α / β) hu_x
  let M : ℝ → ℝ := fun y ↦ (w (t / β) y).h * (w (t / β) y).u
  let F1 : ℝ → ℝ := fun y ↦
    (w (t / β) y).h * (w (t / β) y).u ^ 2 + (1 / 2) * g * (w (t / β) y).h ^ 2
  have hmom_x_eq : (fun y ↦ (rescaleSWEPrim α β w t y).h * (rescaleSWEPrim α β w t y).u) =
      fun y ↦ (α / β) ^ 3 * M (y / α) := by ext y; simp [M, rescaleSWEPrim_apply]; ring
  have hmom_t_eq : (fun s ↦ (rescaleSWEPrim α β w s x).h * (rescaleSWEPrim α β w s x).u) =
      fun s ↦ (α / β) ^ 3 * ((w (s / β) (x / α)).h * (w (s / β) (x / α)).u) := by
    ext s; simp [rescaleSWEPrim_apply]; ring
  have hflux_x_eq :
      (fun y ↦ (rescaleSWEPrim α β w t y).h * (rescaleSWEPrim α β w t y).u ^ 2 +
          (1 / 2) * g * (rescaleSWEPrim α β w t y).h ^ 2) =
      fun y ↦ (α / β) ^ 4 * F1 (y / α) := by ext y; simp [F1, rescaleSWEPrim_apply]; ring
  have hmom_x_d := (hasDerivAt_const_mul_div_arg (f := M) (c := (α / β) ^ 3)
    (hh_x.mul hu_x)).deriv
  have hmom_t_d := (hasDerivAt_const_mul_div_arg
    (f := fun s ↦ (w s (x / α)).h * (w s (x / α)).u) (c := (α / β) ^ 3) (hh_t.mul hu_t)).deriv
  have hflux_in : DifferentiableAt ℝ F1 (x / α) :=
    (hh_x.mul (hu_x.pow 2)).add ((hh_x.pow 2).const_mul ((1 / 2) * g))
  have hflux_x_d := (hasDerivAt_const_mul_div_arg (f := F1) (c := (α / β) ^ 4) hflux_in).deriv
  refine ⟨(isWet_scaleSWEPrim_iff hα hβ _).mpr hwet,
    hh_t_res.differentiableAt, hh_x_res.differentiableAt,
    hu_t_res.differentiableAt, hu_x_res.differentiableAt, ?_, ?_⟩
  · have hht_eq : (fun s ↦ (rescaleSWEPrim α β w s x).h) =
        fun s ↦ (α / β) ^ 2 * (w (s / β) (x / α)).h := rfl
    rw [hht_eq, hh_t_res.deriv, hmom_x_eq, hmom_x_d]
    let dM := deriv M (x / α)
    have hc1 : (α / β) ^ 3 * (α⁻¹ * dM) = (α / β) ^ 2 * β⁻¹ * dM := by field_simp [hα, hβ]
    change (α / β) ^ 2 * (β⁻¹ * deriv (fun s ↦ (w s (x / α)).h) (t / β)) +
      (α / β) ^ 3 * (α⁻¹ * dM) = 0
    rw [hc1]; linear_combination (α / β) ^ 2 * β⁻¹ * hmass
  · rw [hmom_t_eq, hmom_t_d, hflux_x_eq, hflux_x_d]
    let dF := deriv F1 (x / α)
    have hc2 : (α / β) ^ 4 * (α⁻¹ * dF) = (α / β) ^ 3 * β⁻¹ * dF := by field_simp [hα, hβ]
    change (α / β) ^ 3 * (β⁻¹ * deriv (fun s ↦ (w s (x / α)).h * (w s (x / α)).u) (t / β)) +
      (α / β) ^ 4 * (α⁻¹ * dF) = 0
    rw [hc2]; linear_combination (α / β) ^ 3 * β⁻¹ * hmom

/-- Exact space-time scaling invariance for classical solutions of the 1D shallow-water system
(`α ≠ 0`, `β ≠ 0`). -/
theorem isClassicalSWE1D_rescale_iff {g α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {w : ℝ → ℝ → SWEPrim1D} :
    IsClassicalSWE1D g (rescaleSWEPrim α β w) ↔ IsClassicalSWE1D g w := by
  refine ⟨fun hres ↦ ?_, isClassicalSWE1D_rescale hα hβ⟩
  have hback := isClassicalSWE1D_rescale (inv_ne_zero hα) (inv_ne_zero hβ) hres
  rwa [rescaleSWEPrim_inv_comp hα hβ w] at hback

end ScalingSymmetry

end Papers.arxiv_2606_18221
