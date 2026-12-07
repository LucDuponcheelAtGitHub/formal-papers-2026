module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Lyapunov
   Unstable Motion Bifurcating from a Circular Vortex Filament", arXiv:2604.15655,
   https://arxiv.org/abs/2604.15655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Masashi Aiki and Mitsuo Higaki.
Title: "Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament",
arXiv:2604.15655 (v2), https://arxiv.org/abs/2604.15655.
Copyright © 2026 Masashi Aiki and Mitsuo Higaki, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2604_15655.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Properties of Axial Screw Motions and the Frenet–Serret Perturbation System

This module formalizes Section 2 and Section 3.1
of Masashi Aiki and Mitsuo Higaki, *Lyapunov Unstable Motion Bifurcating from a Circular Vortex
Filament* (`arXiv:2604.15655v2`), including the orbital distance invariance of axial screw motions,
the reduction of the Localized Induction Equation to the stationary screw profile equation and the
unified second-order equation, and the equivalence of the Frenet–Serret perturbation system
$\mathcal{N} = \mathcal{B} = \mathcal{C} = 0$ (under positive tangential stretch) with genuine
unit-speed axial screw motions.

## Main declarations

- **Orbital distance invariance (Lemma 2.1)**: `VortexFilament.distToOrbit_screwMotion`,
  `VortexFilament.distToOrbit_of_eq_screwMotion`,
  `VortexFilament.IsAxialScrewMotion.distToOrbit_eq`.
- **Screw profile reduction (Lemma 2.2)**: `VortexFilament.IsScrewProfile`,
  `VortexFilament.isScrewProfile_iff_pointwise`, `VortexFilament.isLIESolution_screwMotion_iff`,
  `VortexFilament.isLIESolution_of_eq_screwMotion_iff`.
- **Unified profile equation (Proposition 2.3)**: `VortexFilament.IsUnifiedProfile`,
  `VortexFilament.isUnifiedProfile_iff_pointwise`,
  `VortexFilament.isUnifiedProfile_of_isScrewProfile`, `VortexFilament.screwSlipFn`,
  `VortexFilament.screwSlipFn_circleProfile`,
  `VortexFilament.screwSlipFn_eq_and_isScrewProfile_of_isUnifiedProfile`,
  `VortexFilament.isAxialScrewMotion_screwMotion_of_isUnifiedProfile`.
- **Frenet–Serret perturbation system and NBC recovery (Section 3.1 & Section 3.5)**:
  `VortexFilament.filamentDeriv_frenetPertProfile`,
  `VortexFilament.filamentDeriv2_frenetPertProfile`,
  `VortexFilament.isUnitSpeedProfile_frenetPertProfile_iff`,
  `VortexFilament.isUnifiedProfile_frenetPertProfile_iff`,
  `VortexFilament.pertTangential_normal_binormal_arc_sobolev_id`,
  `VortexFilament.pertTangentialSobolev_eq_zero_of_nbc`,
  `VortexFilament.isAxialScrewMotion_frenetPertProfile_of_nbc`.

## Source correspondence

Read against `arXiv_Manuscript.tex` (`arXiv:2604.15655v2`):
- Lemma 2.1: `VortexFilament.distToOrbit_screwMotion`,
  `VortexFilament.distToOrbit_of_eq_screwMotion`,
  `VortexFilament.IsAxialScrewMotion.distToOrbit_eq`.
- Lemma 2.2:
  `VortexFilament.IsScrewProfile`, `VortexFilament.isScrewProfile_iff_pointwise`,
  `VortexFilament.isLIESolution_screwMotion_iff`,
  `VortexFilament.isLIESolution_of_eq_screwMotion_iff`.
- Proposition 2.3:
  `VortexFilament.IsUnifiedProfile`, `VortexFilament.isUnifiedProfile_of_isScrewProfile`,
  `VortexFilament.screwSlipFn`,
  `VortexFilament.screwSlipFn_eq_and_isScrewProfile_of_isUnifiedProfile`,
  `VortexFilament.isAxialScrewMotion_screwMotion_of_isUnifiedProfile`.
- Section 3.1 & Section 3.5: `VortexFilament.filamentDeriv_frenetPertProfile`,
  `VortexFilament.filamentDeriv2_frenetPertProfile`,
  `VortexFilament.isUnitSpeedProfile_frenetPertProfile_iff`,
  `VortexFilament.isUnifiedProfile_frenetPertProfile_iff`,
  `VortexFilament.pertTangential_normal_binormal_arc_sobolev_id`,
  `VortexFilament.pertTangentialSobolev_eq_zero_of_nbc`,
  `VortexFilament.isAxialScrewMotion_frenetPertProfile_of_nbc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_15655

namespace VortexFilament

open AddCircle Filter Real Topology WithLp
open scoped InnerProductSpace

/-! ### 1. Orbital Distance Invariance of Axial Screw Motions (Lemma 2.1) -/

section ScrewDistance

/-- **Lemma 2.1 (Ansatz form)**: for any profile `y : FilamentSobolev R 4`, parameters `Ω, c, V`,
and time `t : ℝ`, the orbital distance `distToOrbit R (screwMotion R Ω y c V t)` equals
`distToOrbit R (filamentInclusion _ y)`. -/
@[simp]
theorem distToOrbit_screwMotion (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4)
    (c V t : ℝ) :
    distToOrbit R (screwMotion R Ω y c V t) =
      distToOrbit R (filamentInclusion (by decide : 2 ≤ 4) y) := by
  rw [screwMotion_def, distToOrbit_add_filamentConst, distToOrbit_axialRotSobolev,
    distToOrbit_filamentShift]

/-- Orbital distance invariance for any curve `x : ℝ → FilamentSobolev R 2` agreeing with
`screwMotion R Ω y c V` on `[0, ∞)`. -/
theorem distToOrbit_of_eq_screwMotion {R : ℝ} [Fact (0 < R)] {x : ℝ → FilamentSobolev R 2}
    {Ω : ℝ} {y : FilamentSobolev R 4} {c V : ℝ}
    (hx : ∀ t ≥ (0 : ℝ), x t = screwMotion R Ω y c V t) {t : ℝ} (ht : 0 ≤ t) :
    distToOrbit R (x t) = distToOrbit R (filamentInclusion (by decide : 2 ≤ 4) y) := by
  rw [hx t ht, distToOrbit_screwMotion]

/-- **Lemma 2.1**: if `x` is an axial screw motion, then
`distToOrbit R (x t) = distToOrbit R (x 0)` for all `t ≥ 0`. -/
theorem IsAxialScrewMotion.distToOrbit_eq {R : ℝ} [Fact (0 < R)] {x : ℝ → FilamentSobolev R 2}
    (hx : IsAxialScrewMotion R x) {t : ℝ} (ht : 0 ≤ t) :
    distToOrbit R (x t) = distToOrbit R (x 0) := by
  rcases (isAxialScrewMotion_def R x).1 hx with ⟨_, Ω, y, c, V, _, hxt⟩
  rw [hxt t ht, hxt 0 le_rfl, screwMotion_zero, distToOrbit_screwMotion]

end ScrewDistance

/-! ### 2. Screw Profile Equation and Reduction of the LIE (Lemma 2.2) -/

section ScrewProfile

/-- Stationary screw profile equation `\eqref{eq.screw.profile}` in `FilamentSobolev R 2`:
$\bm{y}_s \times \bm{y}_{ss} = c\bm{y}_s + \Omega\bm{e}_3 \times \bm{y} + V\bm{e}_3$. -/
def IsScrewProfile (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (c V : ℝ) : Prop :=
  filamentCross R (by decide : 1 ≤ 2)
      (filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y)) (filamentDeriv2 R y) =
    c • filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y) +
      Ω • filamentCrossConstLeft R 2 basisVec3 (filamentInclusion (by decide : 2 ≤ 4) y) +
      filamentConst R 2 (V • basisVec3)

/-- Definitional unfolding of `IsScrewProfile`. -/
theorem isScrewProfile_def (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (c V : ℝ) :
    IsScrewProfile R Ω y c V ↔
      filamentCross R (by decide : 1 ≤ 2)
          (filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y)) (filamentDeriv2 R y) =
        c • filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y) +
          Ω • filamentCrossConstLeft R 2 basisVec3 (filamentInclusion (by decide : 2 ≤ 4) y) +
          filamentConst R 2 (V • basisVec3) := by rfl

/-- Pointwise characterization of `IsScrewProfile` on `AddCircle (filamentPeriod R)`. -/
theorem isScrewProfile_iff_pointwise (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4)
    (c V : ℝ) :
    IsScrewProfile R Ω y c V ↔
      ∀ s : AddCircle (filamentPeriod R),
        euclidCross (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s)
            (filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y) s) =
          c • filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s +
            Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 4) y s) +
            V • basisVec3 := by
  rw [isScrewProfile_def, ← (filamentEval_injective R (by decide : 1 ≤ 2)).eq_iff,
    ContinuousMap.ext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [filamentEval_filamentCross, filamentEval_filamentInclusion, map_add, map_smul,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, filamentEval_filamentCrossConstLeft,
    filamentEval_filamentConst]

/-- Exact time derivative in `FilamentSobolev R 0` of `screwMotion R Ω y c V` at any `t : ℝ`. -/
theorem hasDerivAt_screwMotion (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4)
    (c V t : ℝ) :
    HasDerivAt (fun τ ↦ filamentInclusion (Nat.zero_le 2) (screwMotion R Ω y c V τ))
      (axialRotSobolev R 0 (Ω * t)
        (filamentShift R 0 (c * t : ℝ)
          (filamentInclusion (Nat.zero_le 2)
            (c • filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y) +
              Ω • filamentCrossConstLeft R 2 basisVec3 (filamentInclusion (by decide : 2 ≤ 4) y) +
              filamentConst R 2 (V • basisVec3))))) t := by
  have hshift := hasDerivAt_filamentShift_line R
    (filamentInclusion (by decide : 1 ≤ 4) y) c t
  simp only [filamentInclusion_filamentInclusion] at hshift
  have hrot := hasDerivAt_axialRotSobolev_line R 0 Ω t hshift
  have hlin : HasDerivAt (fun τ : ℝ ↦ (V * τ) • basisVec3) (V • basisVec3) t := by
    have hv : HasDerivAt (fun τ : ℝ ↦ V * τ) V t := by simpa using (hasDerivAt_id t).const_mul V
    exact hv.smul_const basisVec3
  have hconst := (filamentConst R 0).hasFDerivAt.comp_hasDerivAt t hlin
  have hcurve : (fun τ ↦ filamentInclusion (Nat.zero_le 2) (screwMotion R Ω y c V τ)) =
      fun τ ↦ axialRotSobolev R 0 (Ω * τ)
          (filamentShift R 0 (c * τ : ℝ) (filamentInclusion (Nat.zero_le 4) y)) +
        filamentConst R 0 ((V * τ) • basisVec3) := by
    ext τ i; simp [screwMotion_def]
  rw [hcurve]
  refine (hrot.add hconst).congr_deriv ?_
  have hcross_eq :
      filamentCrossConstLeft R 0 basisVec3
          (axialRotSobolev R 0 (Ω * t)
            (filamentShift R 0 (c * t : ℝ) (filamentInclusion (Nat.zero_le 4) y))) =
        axialRotSobolev R 0 (Ω * t)
          (filamentShift R 0 (c * t : ℝ)
            (filamentCrossConstLeft R 0 basisVec3 (filamentInclusion (Nat.zero_le 4) y))) := by
    rw [← axialRotSobolev_filamentCrossConstLeft_basisVec3, filamentShift_filamentCrossConstLeft]
  have hconst_inv :
      V • filamentConst R 0 basisVec3 =
        axialRotSobolev R 0 (Ω * t)
          (filamentShift R 0 (c * t : ℝ) (V • filamentConst R 0 basisVec3)) := by
    rw [map_smul, map_smul, filamentShift_filamentConst, axialRotSobolev_filamentConst,
      axialRot_basisVec3]
  have hd_inc :
      filamentDeriv R (filamentInclusion (by decide : 1 ≤ 4) y) =
        filamentInclusion (by decide : 0 ≤ 3) (filamentDeriv R y) :=
    (filamentInclusion_filamentDeriv (by decide : 0 ≤ 3) y).symm
  simp only [map_add, map_smul, filamentInclusion_filamentInclusion,
    filamentInclusion_filamentCrossConstLeft, filamentInclusion_filamentConst]
  rw [hcross_eq, hd_inc]
  conv_lhs => rhs; rw [hconst_inv]
  simp only [map_smul]
  abel

private theorem filamentCrossL2_screwMotion (R : ℝ) [Fact (0 < R)] (Ω : ℝ)
    (y : FilamentSobolev R 4) (c V t : ℝ) :
    filamentCrossL2 R (filamentDeriv R (screwMotion R Ω y c V t))
        (filamentDeriv2 R (screwMotion R Ω y c V t)) =
      axialRotSobolev R 0 (Ω * t)
        (filamentShift R 0 (c * t : ℝ)
          (filamentInclusion (Nat.zero_le 2)
            (filamentCross R (by decide : 1 ≤ 2)
              (filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y))
              (filamentDeriv2 R y)))) := by
  rw [filamentDeriv_screwMotion, filamentDeriv2_screwMotion, ← axialRotSobolev_filamentCrossL2,
    ← filamentShift_filamentCrossL2]
  congr 2
  have h1 : filamentInclusion (by decide : 0 ≤ 2) (filamentDeriv2 R y) =
      filamentInclusion (Nat.zero_le 1)
        (filamentInclusion (by decide : 1 ≤ 2) (filamentDeriv2 R y)) := by simp
  have hcomm : filamentInclusion (by decide : 1 ≤ 2)
      (filamentCross R (by decide : 1 ≤ 2)
        (filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y)) (filamentDeriv2 R y)) =
      filamentCross R le_rfl (filamentInclusion (by decide : 1 ≤ 3) (filamentDeriv R y))
        (filamentInclusion (by decide : 1 ≤ 2) (filamentDeriv2 R y)) := by
    apply filamentEval_injective R le_rfl
    ext s i
    have hys : filamentEval R le_rfl (filamentInclusion (by decide : 1 ≤ 3) (filamentDeriv R y)) =
        filamentEval R (by decide : 1 ≤ 2)
          (filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y)) := by
      rw [filamentEval_filamentInclusion, filamentEval_filamentInclusion]
    have hyss :
        filamentEval R le_rfl (filamentInclusion (by decide : 1 ≤ 2) (filamentDeriv2 R y)) =
          filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y) :=
      filamentEval_filamentInclusion R le_rfl (by decide : 1 ≤ 2) (filamentDeriv2 R y)
    rw [filamentEval_filamentInclusion, filamentEval_filamentCross, filamentEval_filamentCross,
      hys, hyss]
  rw [h1, filamentCrossL2_filamentInclusion_right, ← hcomm, filamentInclusion_filamentInclusion]

private theorem filamentInclusion_injective_zero {R : ℝ} [Fact (0 < R)] (m : ℕ) :
    Function.Injective (filamentInclusion (R := R) (Nat.zero_le m)) := by
  intro f g hfg
  refine filamentSobolev_ext fun i ↦ Sobolev.inclusion_injective (Nat.zero_le m) ?_
  simpa using congrArg (fun w : FilamentSobolev R 0 ↦ w.ofLp i) hfg

/-- **Lemma 2.2**: `screwMotion R Ω y c V` solves the Localized
Induction Equation on `(0, ∞)` if and only if `y` satisfies `IsScrewProfile R Ω y c V`. -/
theorem isLIESolution_screwMotion_iff (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4)
    (c V : ℝ) :
    IsLIESolution R (screwMotion R Ω y c V) ↔ IsScrewProfile R Ω y c V := by
  rw [isLIESolution_def, isScrewProfile_def]
  constructor
  · intro hlie
    have heq := (hasDerivAt_screwMotion R Ω y c V 1).unique (hlie 1 zero_lt_one)
    rw [filamentCrossL2_screwMotion] at heq
    have hrot := (axialRotSobolev R 0 (Ω * 1)).injective heq
    have hsh := (filamentShift R 0 (c * 1 : ℝ)).injective hrot
    exact (filamentInclusion_injective_zero 2 hsh).symm
  · intro hprof t _
    have hd := hasDerivAt_screwMotion R Ω y c V t
    rw [← hprof, ← filamentCrossL2_screwMotion] at hd
    exact hd

/-- Equivalence between `IsLIESolution R x` and `IsScrewProfile R Ω y c V` for any curve `x`
agreeing with `screwMotion R Ω y c V` on `[0, ∞)`. -/
theorem isLIESolution_of_eq_screwMotion_iff {R : ℝ} [Fact (0 < R)] {x : ℝ → FilamentSobolev R 2}
    {Ω : ℝ} {y : FilamentSobolev R 4} {c V : ℝ}
    (hx : ∀ t ≥ (0 : ℝ), x t = screwMotion R Ω y c V t) :
    IsLIESolution R x ↔ IsScrewProfile R Ω y c V := by
  rw [← isLIESolution_screwMotion_iff R Ω y c V, isLIESolution_def, isLIESolution_def]
  refine forall₂_congr fun t ht ↦ ?_
  have hev : (fun τ ↦ filamentInclusion (Nat.zero_le 2) (x τ)) =ᶠ[𝓝 t]
      fun τ ↦ filamentInclusion (Nat.zero_le 2) (screwMotion R Ω y c V τ) := by
    filter_upwards [lt_mem_nhds ht] with τ hτ
    rw [hx τ hτ.le]
  rw [hx t ht.le]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

end ScrewProfile

/-! ### 3. Unified Profile Equation and Slip Constant (Proposition 2.3) -/

section UnifiedProfile

/-- Unified second-order profile equation `\eqref{eq.unified}` in `FilamentSobolev R 2`:
$\bm{y}_{ss} = -\Omega(\bm{y}_s \cdot \bm{y})\bm{e}_3 + \Omega(\bm{y}_s \cdot \bm{e}_3)\bm{y}
- V\bm{y}_s \times \bm{e}_3$. -/
def IsUnifiedProfile (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (V : ℝ) : Prop :=
  let ys₂ := filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y)
  let y₂ := filamentInclusion (by decide : 2 ≤ 4) y
  let e₃ := filamentConst R 2 basisVec3
  filamentDeriv2 R y =
    -(Ω • filamentSMul R (by decide : 1 ≤ 2) (filamentDot R (by decide : 1 ≤ 2) ys₂ y₂) e₃) +
      Ω • filamentSMul R (by decide : 1 ≤ 2) (filamentDot R (by decide : 1 ≤ 2) ys₂ e₃) y₂ +
      V • filamentCrossConstLeft R 2 basisVec3 ys₂

/-- Definitional unfolding of `IsUnifiedProfile`. -/
theorem isUnifiedProfile_def (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (V : ℝ) :
    IsUnifiedProfile R Ω y V ↔
      let ys₂ := filamentInclusion (by decide : 2 ≤ 3) (filamentDeriv R y)
      let y₂ := filamentInclusion (by decide : 2 ≤ 4) y
      let e₃ := filamentConst R 2 basisVec3
      filamentDeriv2 R y =
        -(Ω • filamentSMul R (by decide : 1 ≤ 2) (filamentDot R (by decide : 1 ≤ 2) ys₂ y₂) e₃) +
          Ω • filamentSMul R (by decide : 1 ≤ 2) (filamentDot R (by decide : 1 ≤ 2) ys₂ e₃) y₂ +
          V • filamentCrossConstLeft R 2 basisVec3 ys₂ := by rfl

/-- Pointwise characterization of `IsUnifiedProfile` on `AddCircle (filamentPeriod R)`. -/
theorem isUnifiedProfile_iff_pointwise (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4)
    (V : ℝ) :
    IsUnifiedProfile R Ω y V ↔
      ∀ s : AddCircle (filamentPeriod R),
        filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y) s =
          -(Ω * ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s,
              filamentEval R (by decide : 1 ≤ 4) y s⟫_ℝ) • basisVec3 +
            (Ω * ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s, basisVec3⟫_ℝ) •
              filamentEval R (by decide : 1 ≤ 4) y s -
            V • euclidCross (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s)
              basisVec3 := by
  rw [isUnifiedProfile_def, ← (filamentEval_injective R (by decide : 1 ≤ 2)).eq_iff,
    ContinuousMap.ext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [map_add, map_neg, map_smul, ContinuousMap.add_apply, ContinuousMap.neg_apply,
    ContinuousMap.smul_apply, filamentEval_filamentSMul, toContinuousMap_filamentDot,
    filamentEval_filamentInclusion, filamentEval_filamentConst,
    filamentEval_filamentCrossConstLeft]
  have hcr : V • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s) =
      -(V • euclidCross (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s) basisVec3) := by
    rw [euclidCross_anticomm _ basisVec3, smul_neg]
  rw [hcr, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]

/-- **Proposition 2.3(1)**: any unit-speed screw profile solves
the unified equation `IsUnifiedProfile R Ω y V`. -/
theorem isUnifiedProfile_of_isScrewProfile {R : ℝ} [Fact (0 < R)] {Ω c V : ℝ}
    {y : FilamentSobolev R 4} (hprof : IsScrewProfile R Ω y c V)
    (hunit : IsUnitSpeedProfile R y) :
    IsUnifiedProfile R Ω y V := by
  rw [isUnifiedProfile_iff_pointwise]
  rw [isScrewProfile_iff_pointwise] at hprof
  have hunit' := (isUnitSpeedProfile_def R y).1 hunit
  intro x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hnorm_sq : ∀ τ : ℝ,
      ‖filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
        (τ : AddCircle (filamentPeriod R))‖ ^ 2 = 1 := by
    intro τ; rw [hunit' (τ : AddCircle (filamentPeriod R)), one_pow]
  have hd_ys := hasDerivAt_filamentEval R (by decide : 1 ≤ 2) (filamentDeriv R y) s
  have hd_inner : HasDerivAt
      (fun τ : ℝ ↦ ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (τ : AddCircle (filamentPeriod R)),
        filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (τ : AddCircle (filamentPeriod R))⟫_ℝ)
      (⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) (s : AddCircle (filamentPeriod R)),
          filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y)
            (s : AddCircle (filamentPeriod R))⟫_ℝ +
        ⟪filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y)
            (s : AddCircle (filamentPeriod R)),
          filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
            (s : AddCircle (filamentPeriod R))⟫_ℝ) s := by
    simpa [filamentDeriv2_apply] using HasDerivAt.inner ℝ hd_ys hd_ys
  have hconst_fn :
      (fun τ : ℝ ↦ ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (τ : AddCircle (filamentPeriod R)),
        filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (τ : AddCircle (filamentPeriod R))⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
    ext τ; rw [real_inner_self_eq_norm_sq, hnorm_sq τ]
  rw [hconst_fn] at hd_inner
  have hzero := hd_inner.unique (hasDerivAt_const s (1 : ℝ))
  have hcomm := real_inner_comm
    (filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y) (s : AddCircle (filamentPeriod R)))
    (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) (s : AddCircle (filamentPeriod R)))
  have horth : ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
      (s : AddCircle (filamentPeriod R)),
      filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y)
        (s : AddCircle (filamentPeriod R))⟫_ℝ = 0 := by linarith
  exact unified_eq_of_screw_profile (hunit' (s : AddCircle (filamentPeriod R))) horth
    (hprof (s : AddCircle (filamentPeriod R)))

/-- Tangential slip function $g(s) = -\bm{y}_s(s) \cdot (\Omega\bm{e}_3 \times \bm{y}(s) +
V\bm{e}_3)$ on `AddCircle (filamentPeriod R)`. -/
def screwSlipFn (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (V : ℝ)
    (s : AddCircle (filamentPeriod R)) : ℝ :=
  -⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s,
    Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 4) y s) + V • basisVec3⟫_ℝ

/-- Definitional unfolding of `screwSlipFn`. -/
theorem screwSlipFn_def (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (V : ℝ)
    (s : AddCircle (filamentPeriod R)) :
    screwSlipFn R Ω y V s =
      -⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s,
        Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 4) y s) + V • basisVec3⟫_ℝ := by
  rfl

/-- Evaluation of `screwSlipFn` on the unperturbed circular profile `circleProfile R 4`:
`screwSlipFn R Ω (circleProfile R 4) V s = -R * Ω` for every axial speed `V`. -/
@[simp]
theorem screwSlipFn_circleProfile (R : ℝ) [Fact (0 < R)] (Ω V : ℝ)
    (s : AddCircle (filamentPeriod R)) :
    screwSlipFn R Ω (circleProfile R 4) V s = -R * Ω := by
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [screwSlipFn_def, filamentDeriv_circleProfile, filamentEval_frenetTangent,
    filamentEval_circleProfile]
  have hbn : euclidCross frenetBinormal (frenetNormalCurve R τ) = -frenetTangentCurve R τ := by
    rw [euclidCross_anticomm, euclidCross_frenetNormal_frenetBinormal]
  have hcross : euclidCross basisVec3 (circleProfileCurve R τ) = R • frenetTangentCurve R τ := by
    rw [circleProfileCurve_eq_neg_smul_frenetNormalCurve, neg_smul, map_neg, map_smul,
      ← frenetBinormal_def, hbn, smul_neg, neg_neg]
  rw [hcross, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_frenetTangent_self, ← frenetBinormal_def, inner_frenetTangent_frenetBinormal]
  ring

private def screwSlipSobolev (R : ℝ) [Fact (0 < R)] (Ω : ℝ) (y : FilamentSobolev R 4) (V : ℝ) :
    Sobolev (filamentPeriod R) 3 :=
  -filamentDot R (by decide : 1 ≤ 3) (filamentDeriv R y)
    (Ω • filamentCrossConstLeft R 3 basisVec3 (filamentInclusion (by decide : 3 ≤ 4) y) +
      filamentConst R 3 (V • basisVec3))

private theorem toContinuousMap_screwSlipSobolev (R : ℝ) [Fact (0 < R)] (Ω : ℝ)
    (y : FilamentSobolev R 4) (V : ℝ) (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) (screwSlipSobolev R Ω y V) s =
      screwSlipFn R Ω y V s := by
  rw [screwSlipSobolev, screwSlipFn_def, map_neg, ContinuousMap.neg_apply,
    toContinuousMap_filamentDot]
  simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    filamentEval_filamentCrossConstLeft, filamentEval_filamentInclusion,
    filamentEval_filamentConst]

private theorem eq_constCLM_of_derivCLM_eq_zero {T : ℝ} [hT : Fact (0 < T)] {m : ℕ}
    {u : Sobolev T (m + 1)} (hu : Sobolev.derivCLM T u = 0) :
    u = Sobolev.constCLM T (m + 1) (Sobolev.meanCLM T (m + 1) u) := by
  apply Sobolev.ext_coeff; intro n
  by_cases hn : n = 0
  · subst hn
    simp [Sobolev.meanCLM_def, Sobolev.ofReal_re_coeff_zero]
  · have hc := congrArg (fun w : Sobolev T m ↦ w.coeff n) hu
    rw [Sobolev.coeff_derivCLM, Sobolev.coeff_zero, mul_eq_zero] at hc
    have hfac : (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ≠ 0 := by
      rw [div_ne_zero_iff]
      refine ⟨mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (Int.cast_ne_zero.2 hn), ?_⟩
      · exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      · exact Complex.ofReal_ne_zero.2 hT.out.ne'
    simp [hn, hc.resolve_left hfac]

/-- **Proposition 2.3(2)**: if `y` solves `IsUnifiedProfile`
and is unit-speed (`IsUnitSpeedProfile R y`), then `screwSlipFn R Ω y V` is constant on
`AddCircle (filamentPeriod R)` and `y` satisfies `IsScrewProfile R Ω y (screwSlipFn R Ω y V s) V`.
-/
theorem screwSlipFn_eq_and_isScrewProfile_of_isUnifiedProfile {R : ℝ} [Fact (0 < R)] {Ω V : ℝ}
    {y : FilamentSobolev R 4} (hunif : IsUnifiedProfile R Ω y V) (hunit : IsUnitSpeedProfile R y) :
    (∀ s₁ s₂ : AddCircle (filamentPeriod R), screwSlipFn R Ω y V s₁ = screwSlipFn R Ω y V s₂) ∧
      ∀ s : AddCircle (filamentPeriod R), IsScrewProfile R Ω y (screwSlipFn R Ω y V s) V := by
  have hunif_pt := (isUnifiedProfile_iff_pointwise R Ω y V).1 hunif
  have hunit' := (isUnitSpeedProfile_def R y).1 hunit
  have hder0 : Sobolev.derivCLM (filamentPeriod R) (screwSlipSobolev R Ω y V) = 0 := by
    apply Sobolev.toContinuousMap_injective (filamentPeriod R) (by decide : 1 ≤ 2)
    ext x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hLHS := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
      (screwSlipSobolev R Ω y V) s
    have hfun : (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
        (screwSlipSobolev R Ω y V) (τ : AddCircle (filamentPeriod R))) =
        fun τ : ℝ ↦ -⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
            (τ : AddCircle (filamentPeriod R)),
          Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 4) y
            (τ : AddCircle (filamentPeriod R))) + V • basisVec3⟫_ℝ := by
      ext τ; exact toContinuousMap_screwSlipSobolev R Ω y V (τ : AddCircle (filamentPeriod R))
    rw [hfun] at hLHS
    have hd_y := hasDerivAt_filamentEval R (by decide : 1 ≤ 3) y s
    have hd_ys : HasDerivAt
        (fun τ : ℝ ↦ filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (τ : AddCircle (filamentPeriod R)))
        (filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R y)
          (s : AddCircle (filamentPeriod R))) s := by
      simpa [filamentDeriv2_apply] using hasDerivAt_filamentEval R (by decide : 1 ≤ 2)
        (filamentDeriv R y) s
    have hd_w : HasDerivAt
        (fun τ : ℝ ↦ Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 4) y
            (τ : AddCircle (filamentPeriod R))) + V • basisVec3)
        (Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
            (s : AddCircle (filamentPeriod R)))) s := by
      simpa using (((euclidCross basisVec3).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        hd_y).const_smul Ω).add_const (V • basisVec3)
    have hRHS := (HasDerivAt.inner ℝ hd_ys hd_w).neg
    rw [hLHS.unique hRHS, map_zero, ContinuousMap.zero_apply]
    have hself : ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (s : AddCircle (filamentPeriod R)),
        Ω • euclidCross basisVec3 (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y)
          (s : AddCircle (filamentPeriod R)))⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_euclidCross_self, mul_zero]
    have horth := (screw_profile_of_unified_eq (hunit' (s : AddCircle (filamentPeriod R)))
      (hunif_pt (s : AddCircle (filamentPeriod R)))).1
    rw [hself, horth, zero_add, neg_zero]
  have hconst_sob := eq_constCLM_of_derivCLM_eq_zero hder0
  have hconst_fn : ∀ s₁ s₂ : AddCircle (filamentPeriod R),
      screwSlipFn R Ω y V s₁ = screwSlipFn R Ω y V s₂ := by
    intro s₁ s₂
    rw [← toContinuousMap_screwSlipSobolev, ← toContinuousMap_screwSlipSobolev, hconst_sob,
      Sobolev.toContinuousMap_constCLM_apply, Sobolev.toContinuousMap_constCLM_apply]
  refine ⟨hconst_fn, fun s₀ ↦ (isScrewProfile_iff_pointwise R Ω y _ V).2 fun s ↦ ?_⟩
  rw [hconst_fn s₀ s]
  exact (screw_profile_of_unified_eq (hunit' s) (hunif_pt s)).2

/-- Any unit-speed solution `y` of `IsUnifiedProfile R Ω y V` generates an axial screw motion
with tangential slip velocity `c = screwSlipFn R Ω y V 0`. -/
theorem isAxialScrewMotion_screwMotion_of_isUnifiedProfile {R : ℝ} [Fact (0 < R)] {Ω V : ℝ}
    {y : FilamentSobolev R 4} (hunif : IsUnifiedProfile R Ω y V) (hunit : IsUnitSpeedProfile R y) :
    IsAxialScrewMotion R (screwMotion R Ω y (screwSlipFn R Ω y V 0) V) := by
  rw [isAxialScrewMotion_def]
  have hsp := (screwSlipFn_eq_and_isScrewProfile_of_isUnifiedProfile hunif hunit).2 0
  exact ⟨(isLIESolution_screwMotion_iff R Ω y _ V).2 hsp, Ω, y, screwSlipFn R Ω y V 0, V, hunit,
    fun _ _ ↦ rfl⟩

end UnifiedProfile

/-! ### 4. Frenet–Serret Perturbation System and NBC Recovery (Section 3.1) -/

section PerturbationBridge

/-- First spatial derivative of `frenetPertProfile R u v w` expanded in `frenetTangent`,
`frenetNormal`, and `frenetBinormalSobolev` in `FilamentSobolev R 3`. -/
theorem filamentDeriv_frenetPertProfile (R : ℝ) [Fact (0 < R)]
    (u v w : Sobolev (filamentPeriod R) 4) :
    filamentDeriv R (frenetPertProfile R u v w) =
      filamentSMul R (by decide : 1 ≤ 3)
          (Sobolev.constCLM (filamentPeriod R) 3 1 + Sobolev.derivCLM (filamentPeriod R) u -
            (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) v)
          (frenetTangent R 3) +
        filamentSMul R (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v +
            (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) u)
          (frenetNormal R 3) +
        filamentSMul R (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) w) (frenetBinormalSobolev R 3) := by
  apply filamentEval_injective R (by decide : 1 ≤ 3)
  ext x : 1
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hLHS := hasDerivAt_filamentEval R (by decide : 1 ≤ 3) (frenetPertProfile R u v w) s
  have hfun : (fun τ : ℝ ↦ filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
      (τ : AddCircle (filamentPeriod R))) =
      fun τ : ℝ ↦ circleProfileCurve R τ +
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
            (τ : AddCircle (filamentPeriod R)) • frenetTangentCurve R τ +
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
            (τ : AddCircle (filamentPeriod R)) • frenetNormalCurve R τ +
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) w
            (τ : AddCircle (filamentPeriod R)) • frenetBinormal) := by
    ext τ j
    rw [filamentEval_frenetPertProfile R (hm := by decide) u v w τ]
    abel_nf
  rw [hfun] at hLHS
  have hu := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) u s
  have hv := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) v s
  have hw := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) w s
  have hRHS := (hasDerivAt_circleProfileCurve (Fact.out : 0 < R).ne' s).add
    (hasDerivAt_frenetExpansion R s hu hv hw)
  rw [hLHS.unique hRHS]
  rw [map_add, map_add, ContinuousMap.add_apply, ContinuousMap.add_apply,
    filamentEval_filamentSMul, filamentEval_filamentSMul, filamentEval_filamentSMul,
    filamentEval_frenetTangent, filamentEval_frenetNormal, filamentEval_frenetBinormalSobolev]
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion, smul_eq_mul, one_div, inv_mul_eq_div]
  simp only [add_smul, sub_smul, one_smul]
  abel

/-- Pointwise evaluation of `filamentDeriv R (frenetPertProfile R u v w)` at `(s : ℝ)`. -/
theorem filamentEval_filamentDeriv_frenetPertProfile (R : ℝ) [Fact (0 < R)]
    (u v w : Sobolev (filamentPeriod R) 4) (s : ℝ) :
    filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
        (s : AddCircle (filamentPeriod R)) =
      (1 + Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) -
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
            (s : AddCircle (filamentPeriod R)) / R) • frenetTangentCurve R s +
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) +
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
            (s : AddCircle (filamentPeriod R)) / R) • frenetNormalCurve R s +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) w)
            (s : AddCircle (filamentPeriod R)) • frenetBinormal := by
  rw [filamentDeriv_frenetPertProfile, map_add, map_add, ContinuousMap.add_apply,
    ContinuousMap.add_apply, filamentEval_filamentSMul, filamentEval_filamentSMul,
    filamentEval_filamentSMul, filamentEval_frenetTangent, filamentEval_frenetNormal,
    filamentEval_frenetBinormalSobolev]
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion, smul_eq_mul, one_div, inv_mul_eq_div]

/-- Second spatial derivative of `frenetPertProfile R u v w` expanded in `frenetTangent`,
`frenetNormal`, and `frenetBinormalSobolev` in `FilamentSobolev R 2`. -/
theorem filamentDeriv2_frenetPertProfile (R : ℝ) [Fact (0 < R)]
    (u v w : Sobolev (filamentPeriod R) 4) :
    let T := filamentPeriod R
    filamentDeriv2 R (frenetPertProfile R u v w) =
      filamentSMul R (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM T u -
            (2 / R) • Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T v) -
            (1 / R ^ 2) • Sobolev.inclusion (by decide : 2 ≤ 4) u)
          (frenetTangent R 2) +
        filamentSMul R (by decide : 1 ≤ 2)
          (Sobolev.constCLM T 2 (1 / R) + Sobolev.deriv2CLM T v +
            (2 / R) • Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T u) -
            (1 / R ^ 2) • Sobolev.inclusion (by decide : 2 ≤ 4) v)
          (frenetNormal R 2) +
        filamentSMul R (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM T w) (frenetBinormalSobolev R 2) := by
  dsimp only; apply filamentEval_injective R (by decide : 1 ≤ 2); ext x : 1
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hLHS : HasDerivAt
      (fun τ : ℝ ↦ filamentEval R (by decide : 1 ≤ 3)
        (filamentDeriv R (frenetPertProfile R u v w)) (τ : AddCircle (filamentPeriod R)))
      (filamentEval R (by decide : 1 ≤ 2)
        (filamentDeriv2 R (frenetPertProfile R u v w)) (s : AddCircle (filamentPeriod R))) s := by
    simpa [filamentDeriv2_apply] using hasDerivAt_filamentEval R (by decide : 1 ≤ 2)
      (filamentDeriv R (frenetPertProfile R u v w)) s
  rw [funext (filamentEval_filamentDeriv_frenetPertProfile R u v w)] at hLHS
  have hd2 (z : Sobolev (filamentPeriod R) 4) : HasDerivAt
      (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
        (Sobolev.derivCLM (filamentPeriod R) z) (τ : AddCircle (filamentPeriod R)))
      (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
        (Sobolev.deriv2CLM (filamentPeriod R) z) (s : AddCircle (filamentPeriod R))) s := by
    simpa [Sobolev.deriv2CLM_apply] using Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R)
      (by decide : 1 ≤ 2) (Sobolev.derivCLM (filamentPeriod R) z) s
  have hu := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) u s
  have hv := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) v s
  have ha : HasDerivAt
      (fun τ : ℝ ↦ 1 + Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) (τ : AddCircle (filamentPeriod R)) -
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
          (τ : AddCircle (filamentPeriod R)) / R)
      (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) -
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) / R) s :=
    (((hd2 u).const_add 1).sub (hv.div_const R)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hb : HasDerivAt
      (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) (τ : AddCircle (filamentPeriod R)) +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
          (τ : AddCircle (filamentPeriod R)) / R)
      (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) / R) s :=
    ((hd2 v).add (hu.div_const R)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hRHS := hasDerivAt_frenetExpansion R s ha hb (hd2 w)
  rw [hLHS.unique hRHS, map_add, map_add, ContinuousMap.add_apply, ContinuousMap.add_apply,
    filamentEval_filamentSMul, filamentEval_filamentSMul, filamentEval_filamentSMul,
    filamentEval_frenetTangent, filamentEval_frenetNormal, filamentEval_frenetBinormalSobolev]
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion, smul_eq_mul]
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  have hc1 :
      Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) -
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) / R -
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) +
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
            (s : AddCircle (filamentPeriod R)) / R) / R =
      Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) -
        2 / R * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) -
        1 / R ^ 2 * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
          (s : AddCircle (filamentPeriod R)) := by field_simp; ring
  have hc2 :
      Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) / R +
        (1 + Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
            (Sobolev.derivCLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) -
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
            (s : AddCircle (filamentPeriod R)) / R) / R =
      1 / R + Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R)) +
        2 / R * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R)) -
        1 / R ^ 2 * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
          (s : AddCircle (filamentPeriod R)) := by field_simp; ring
  rw [hc1, hc2]

/-- Pointwise evaluation of `filamentDeriv2 R (frenetPertProfile R u v w)` at `(s : ℝ)`. -/
theorem filamentEval_filamentDeriv2_frenetPertProfile (R : ℝ) [Fact (0 < R)]
    (u v w : Sobolev (filamentPeriod R) 4) (s : ℝ) :
    let T := filamentPeriod R
    filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R (frenetPertProfile R u v w))
        (s : AddCircle T) =
      (Sobolev.toContinuousMap T (by decide : 1 ≤ 2) (Sobolev.deriv2CLM T u) (s : AddCircle T) -
          (2 / R) * Sobolev.toContinuousMap T (by decide : 1 ≤ 3) (Sobolev.derivCLM T v)
            (s : AddCircle T) -
          (1 / R ^ 2) * Sobolev.toContinuousMap T (by decide : 1 ≤ 4) u (s : AddCircle T)) •
        frenetTangentCurve R s +
      (1 / R + Sobolev.toContinuousMap T (by decide : 1 ≤ 2) (Sobolev.deriv2CLM T v)
            (s : AddCircle T) +
          (2 / R) * Sobolev.toContinuousMap T (by decide : 1 ≤ 3) (Sobolev.derivCLM T u)
            (s : AddCircle T) -
          (1 / R ^ 2) * Sobolev.toContinuousMap T (by decide : 1 ≤ 4) v (s : AddCircle T)) •
        frenetNormalCurve R s +
      Sobolev.toContinuousMap T (by decide : 1 ≤ 2) (Sobolev.deriv2CLM T w) (s : AddCircle T) •
        frenetBinormal := by
  dsimp only
  rw [filamentDeriv2_frenetPertProfile, map_add, map_add, ContinuousMap.add_apply,
    ContinuousMap.add_apply, filamentEval_filamentSMul, filamentEval_filamentSMul,
    filamentEval_filamentSMul, filamentEval_frenetTangent, filamentEval_frenetNormal,
    filamentEval_frenetBinormalSobolev]
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion, smul_eq_mul]

/-- Unit-speed equivalence: `frenetPertProfile R u v w` has unit speed on
`AddCircle (filamentPeriod R)` if and only if `pertArcDefectSobolev R u v w = 0`. -/
theorem isUnitSpeedProfile_frenetPertProfile_iff (R : ℝ) [Fact (0 < R)]
    (u v w : Sobolev (filamentPeriod R) 4) :
    IsUnitSpeedProfile R (frenetPertProfile R u v w) ↔ pertArcDefectSobolev R u v w = 0 := by
  rw [isUnitSpeedProfile_def]
  have hnorm_sq : ∀ x : AddCircle (filamentPeriod R),
      ‖filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w)) x‖ ^ 2 =
        1 + 2 * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (pertArcDefectSobolev R u v w) x := by
    intro x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [toContinuousMap_pertArcDefectSobolev]
    exact norm_sq_frenetPertDeriv_eq (filamentEval_filamentDeriv_frenetPertProfile R u v w s)
  constructor
  · intro hunit
    apply Sobolev.toContinuousMap_injective (filamentPeriod R) (by decide : 1 ≤ 3)
    ext x
    have hx : ‖filamentEval R (by decide : 1 ≤ 3)
        (filamentDeriv R (frenetPertProfile R u v w)) x‖ ^ 2 = 1 := by
      rw [hunit x, one_pow]
    have hlin := (hnorm_sq x).symm.trans hx
    rw [map_zero, ContinuousMap.zero_apply]
    linarith
  · intro hC x
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hnorm_sq x, hC, map_zero, ContinuousMap.zero_apply, mul_zero, add_zero, one_pow]

/-- Unified profile equivalence: `frenetPertProfile R u v w` solves
`IsUnifiedProfile R Ω (frenetPertProfile R u v w) (1 / R + δV)` if and only if all three
Frenet–Serret perturbation residuals `pertTangentialSobolev`, `pertNormalSobolev`, and
`pertBinormalSobolev` vanish. -/
theorem isUnifiedProfile_frenetPertProfile_iff (R : ℝ) [Fact (0 < R)] (Ω δV : ℝ)
    (u v w : Sobolev (filamentPeriod R) 4) :
    IsUnifiedProfile R Ω (frenetPertProfile R u v w) (1 / R + δV) ↔
      pertTangentialSobolev R Ω δV u v w = 0 ∧
        pertNormalSobolev R Ω δV u v w = 0 ∧
        pertBinormalSobolev R Ω u v w = 0 := by
  rw [isUnifiedProfile_iff_pointwise]
  have hpt : ∀ s : ℝ,
      (filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R (frenetPertProfile R u v w))
          (s : AddCircle (filamentPeriod R)) =
        -(Ω * ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
            (s : AddCircle (filamentPeriod R)),
            filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
              (s : AddCircle (filamentPeriod R))⟫_ℝ) • basisVec3 +
          (Ω * ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
              (s : AddCircle (filamentPeriod R)), basisVec3⟫_ℝ) •
            filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
              (s : AddCircle (filamentPeriod R)) -
          (1 / R + δV) • euclidCross
            (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
              (s : AddCircle (filamentPeriod R))) basisVec3) ↔
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
            (pertTangentialSobolev R Ω δV u v w) (s : AddCircle (filamentPeriod R)) = 0 ∧
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
            (pertNormalSobolev R Ω δV u v w) (s : AddCircle (filamentPeriod R)) = 0 ∧
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
            (pertBinormalSobolev R Ω u v w) (s : AddCircle (filamentPeriod R)) = 0 := by
    intro s
    have hcomb := unified_pert_eq_frenet_comb (Ω := Ω) (δV := δV) (Fact.out : 0 < R).ne'
      (filamentEval_frenetPertProfile R (hm := by decide) u v w s)
      (filamentEval_filamentDeriv_frenetPertProfile R u v w s)
      (filamentEval_filamentDeriv2_frenetPertProfile R u v w s)
    rw [← toContinuousMap_pertTangentialSobolev R (hm := by decide),
      ← toContinuousMap_pertNormalSobolev R (hm := by decide),
      ← toContinuousMap_pertBinormalSobolev R (hm := by decide), frenetBinormal_def] at hcomb
    constructor
    · intro heq
      have hzero :
          -filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R (frenetPertProfile R u v w))
              (s : AddCircle (filamentPeriod R)) -
            (Ω * ⟪filamentEval R (by decide : 1 ≤ 3)
                (filamentDeriv R (frenetPertProfile R u v w))
                (s : AddCircle (filamentPeriod R)),
              filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
                (s : AddCircle (filamentPeriod R))⟫_ℝ) • basisVec3 +
            (Ω * ⟪filamentEval R (by decide : 1 ≤ 3)
                (filamentDeriv R (frenetPertProfile R u v w))
                (s : AddCircle (filamentPeriod R)), basisVec3⟫_ℝ) •
              filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
                (s : AddCircle (filamentPeriod R)) -
            (1 / R + δV) • euclidCross
              (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
                (s : AddCircle (filamentPeriod R))) basisVec3 = 0 := by
        rw [heq, neg_smul]; abel
      rw [hcomb, ← frenetBinormal_def] at hzero
      exact eq_zero_of_frenetFrame_sum R s hzero
    · rintro ⟨hT, hN, hB⟩
      have hzero :
          -filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R (frenetPertProfile R u v w))
              (s : AddCircle (filamentPeriod R)) -
            (Ω * ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
                (s : AddCircle (filamentPeriod R)),
              filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
                (s : AddCircle (filamentPeriod R))⟫_ℝ) • basisVec3 +
            (Ω * ⟪filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
                (s : AddCircle (filamentPeriod R)), basisVec3⟫_ℝ) •
              filamentEval R (by decide : 1 ≤ 4) (frenetPertProfile R u v w)
                (s : AddCircle (filamentPeriod R)) -
            (1 / R + δV) • euclidCross
              (filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R (frenetPertProfile R u v w))
                (s : AddCircle (filamentPeriod R))) basisVec3 = 0 := by
        rw [hcomb, hT, hN, hB, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
      have hadd := congrArg
        (· + filamentEval R (by decide : 1 ≤ 2) (filamentDeriv2 R (frenetPertProfile R u v w))
          (s : AddCircle (filamentPeriod R))) hzero
      rw [zero_add] at hadd; rw [neg_smul]; exact (by abel_nf at hadd ⊢; exact hadd.symm)
  constructor
  · intro hunif
    have hall : ∀ x : AddCircle (filamentPeriod R),
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
            (pertTangentialSobolev R Ω δV u v w) x = 0 ∧
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
            (pertNormalSobolev R Ω δV u v w) x = 0 ∧
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
            (pertBinormalSobolev R Ω u v w) x = 0 := by
      intro x; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (hpt s).1 (hunif (s : AddCircle (filamentPeriod R)))
    refine ⟨?_, ?_, ?_⟩ <;>
      apply Sobolev.toContinuousMap_injective (filamentPeriod R) (by decide : 1 ≤ 2) <;>
      ext x <;> rw [map_zero, ContinuousMap.zero_apply]
    · exact (hall x).1
    · exact (hall x).2.1
    · exact (hall x).2.2
  · rintro ⟨hT, hN, hB⟩ x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hpt s).2 ⟨by simp [hT], by simp [hN], by simp [hB]⟩

/-- Sobolev differential coupling identity:
$(1 + u_s - \frac{1}{R}v)\mathcal{T} + (v_s + \frac{1}{R}u)\mathcal{N} + w_s\mathcal{B}
= -\partial_s\mathcal{C}$ in `Sobolev (filamentPeriod R) 2`. -/
theorem pertTangential_normal_binormal_arc_sobolev_id (R : ℝ) [hR : Fact (0 < R)]
    (Ω δV : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    let T := filamentPeriod R
    let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
    M (Sobolev.constCLM T 2 1 +
          Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T u) -
          (1 / R) • Sobolev.inclusion (by decide : 2 ≤ 4) v)
        (pertTangentialSobolev R Ω δV u v w) +
      M (Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T v) +
          (1 / R) • Sobolev.inclusion (by decide : 2 ≤ 4) u)
        (pertNormalSobolev R Ω δV u v w) +
      M (Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T w))
        (pertBinormalSobolev R Ω u v w) =
      -Sobolev.derivCLM T (pertArcDefectSobolev R u v w) := by
  dsimp only
  apply Sobolev.toContinuousMap_injective (filamentPeriod R) (by decide : 1 ≤ 2)
  ext x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hC := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
    (pertArcDefectSobolev R u v w) s
  have hfun : (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
      (pertArcDefectSobolev R u v w) (τ : AddCircle (filamentPeriod R))) =
      fun τ : ℝ ↦ pertArcDefect R
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
          (τ : AddCircle (filamentPeriod R)))
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) (τ : AddCircle (filamentPeriod R)))
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
          (τ : AddCircle (filamentPeriod R)))
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) (τ : AddCircle (filamentPeriod R)))
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) w) (τ : AddCircle (filamentPeriod R))) := by
    ext τ; exact toContinuousMap_pertArcDefectSobolev R u v w (τ : AddCircle (filamentPeriod R))
  rw [hfun] at hC
  have hu := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) u s
  have hu₁ : HasDerivAt
      (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
        (Sobolev.derivCLM (filamentPeriod R) u) (τ : AddCircle (filamentPeriod R)))
      (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
        (Sobolev.deriv2CLM (filamentPeriod R) u) (s : AddCircle (filamentPeriod R))) s := by
    simpa [Sobolev.deriv2CLM_apply] using Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R)
      (by decide : 1 ≤ 2) (Sobolev.derivCLM (filamentPeriod R) u) s
  have hv := Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3) v s
  have hv₁ : HasDerivAt
      (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
        (Sobolev.derivCLM (filamentPeriod R) v) (τ : AddCircle (filamentPeriod R)))
      (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
        (Sobolev.deriv2CLM (filamentPeriod R) v) (s : AddCircle (filamentPeriod R))) s := by
    simpa [Sobolev.deriv2CLM_apply] using Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R)
      (by decide : 1 ≤ 2) (Sobolev.derivCLM (filamentPeriod R) v) s
  have hw₁ : HasDerivAt
      (fun τ : ℝ ↦ Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
        (Sobolev.derivCLM (filamentPeriod R) w) (τ : AddCircle (filamentPeriod R)))
      (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
        (Sobolev.deriv2CLM (filamentPeriod R) w) (s : AddCircle (filamentPeriod R))) s := by
    simpa [Sobolev.deriv2CLM_apply] using Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R)
      (by decide : 1 ≤ 2) (Sobolev.derivCLM (filamentPeriod R) w) s
  have hC' := hasDerivAt_pertArcDefect R s hu hu₁ hv hv₁ hw₁ rfl rfl
  have hder_eq : Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
      (Sobolev.derivCLM (filamentPeriod R) (pertArcDefectSobolev R u v w))
      (s : AddCircle (filamentPeriod R)) = _ := hC.unique hC'
  rw [map_add, map_add, map_neg, ContinuousMap.add_apply, ContinuousMap.add_apply,
    ContinuousMap.neg_apply, Sobolev.toContinuousMap_mulCLM_apply,
    Sobolev.toContinuousMap_mulCLM_apply, Sobolev.toContinuousMap_mulCLM_apply, hder_eq]
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion, toContinuousMap_pertTangentialSobolev,
    toContinuousMap_pertNormalSobolev, toContinuousMap_pertBinormalSobolev, one_div_mul_eq_div]
  exact pertTangential_normal_binormal_arc_id hR.out.ne' Ω δV
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
      (Sobolev.derivCLM (filamentPeriod R) u) (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
      (Sobolev.deriv2CLM (filamentPeriod R) u) (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
      (Sobolev.derivCLM (filamentPeriod R) v) (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
      (Sobolev.deriv2CLM (filamentPeriod R) v) (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
      (Sobolev.derivCLM (filamentPeriod R) w) (s : AddCircle _))
    (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
      (Sobolev.deriv2CLM (filamentPeriod R) w) (s : AddCircle _))

/-- **A posteriori tangential recovery from `\eqref{eq.NBC}`**: if $\mathcal{N} = \mathcal{B} =
\mathcal{C} = 0$ and the tangential stretch $1 + u_s - \frac{1}{R}v$ is strictly positive on
`AddCircle (filamentPeriod R)`, then $\mathcal{T} = 0$ in `Sobolev (filamentPeriod R) 2`. -/
theorem pertTangentialSobolev_eq_zero_of_nbc {R : ℝ} [Fact (0 < R)] {Ω δV : ℝ}
    {u v w : Sobolev (filamentPeriod R) 4}
    (hN : pertNormalSobolev R Ω δV u v w = 0)
    (hB : pertBinormalSobolev R Ω u v w = 0)
    (hC : pertArcDefectSobolev R u v w = 0)
    (hpos : ∀ s : AddCircle (filamentPeriod R),
      0 < 1 + Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) s -
        (1 / R) * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v s) :
    pertTangentialSobolev R Ω δV u v w = 0 := by
  have hid := pertTangential_normal_binormal_arc_sobolev_id R Ω δV u v w
  dsimp only at hid
  rw [hN, hB, hC, map_zero, map_zero, map_zero, neg_zero, add_zero, add_zero] at hid
  apply Sobolev.toContinuousMap_injective (filamentPeriod R) (by decide : 1 ≤ 2)
  ext s
  rw [map_zero, ContinuousMap.zero_apply]
  have hs := congrArg (fun F : C(AddCircle (filamentPeriod R), ℝ) ↦ F s)
    (congrArg (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)) hid)
  rw [Sobolev.toContinuousMap_mulCLM_apply, map_zero, ContinuousMap.zero_apply] at hs
  simp only [map_add, map_sub, map_smul, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion, mul_eq_zero] at hs
  exact hs.resolve_left (by have hp := hpos s; linarith)

/-- **Full axial screw motion synthesis from `\eqref{eq.NBC}`**: any solution `(u, v, w)` of
$\mathcal{N} = \mathcal{B} = \mathcal{C} = 0$ with positive tangential stretch
$1 + u_s - \frac{1}{R}v > 0$ yields $\mathcal{T} = 0$, a unit-speed unified profile
`frenetPertProfile R u v w`, and a genuine axial screw motion solving the Localized Induction
Equation. -/
theorem isAxialScrewMotion_frenetPertProfile_of_nbc {R : ℝ} [Fact (0 < R)] {Ω δV : ℝ}
    {u v w : Sobolev (filamentPeriod R) 4}
    (hN : pertNormalSobolev R Ω δV u v w = 0)
    (hB : pertBinormalSobolev R Ω u v w = 0)
    (hC : pertArcDefectSobolev R u v w = 0)
    (hpos : ∀ s : AddCircle (filamentPeriod R),
      0 < 1 + Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) s -
        (1 / R) * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v s) :
    pertTangentialSobolev R Ω δV u v w = 0 ∧
      IsUnitSpeedProfile R (frenetPertProfile R u v w) ∧
      IsUnifiedProfile R Ω (frenetPertProfile R u v w) (1 / R + δV) ∧
      IsAxialScrewMotion R
        (screwMotion R Ω (frenetPertProfile R u v w)
          (screwSlipFn R Ω (frenetPertProfile R u v w) (1 / R + δV) 0) (1 / R + δV)) := by
  have hT := pertTangentialSobolev_eq_zero_of_nbc hN hB hC hpos
  have hunit := (isUnitSpeedProfile_frenetPertProfile_iff R u v w).2 hC
  have hunif := (isUnifiedProfile_frenetPertProfile_iff R Ω δV u v w).2 ⟨hT, hN, hB⟩
  exact ⟨hT, hunit, hunif, isAxialScrewMotion_screwMotion_of_isUnifiedProfile hunif hunit⟩

end PerturbationBridge

end VortexFilament

end Papers.arxiv_2604_15655

end
