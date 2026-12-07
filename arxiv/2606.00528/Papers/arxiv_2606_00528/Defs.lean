module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markjoe O. Uba, "Perturbation-resilient
   inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive mappings",
   arXiv:2606.00528, https://arxiv.org/abs/2606.00528. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.NormedSpace.BregmanDistance
public import PaperLib.Optimization.Convex.FenchelRockafellar

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Core Definitions for Inertial Hybrid Retractions and Bregman-Fejér Schemes

This module introduces the paper-level definitions and basic API lemmas for Markjoe O. Uba's
*Perturbation-resilient inertial Krasnosel'skii-type hybrid retractions for generalized nonexpansive
mappings* (`arXiv:2606.00528v3`).

## Main declarations

- Section 2 (`\section{Preliminaries}`):
  - `phi`: Alber's Lyapunov functional $\phi(x, y) = \|x\|^2 - 2\langle x, Jy\rangle + \|y\|^2$,
    linked directly to `NormedSpace.bregmanDist 2 x y` (`phi_eq_two_mul_bregmanDist_two`).
  - `IsRetractionOnto`, `IsSunnyRetractionOnto`, `IsSunnyGenNonexpRetractionOnto`,
    `IsSunnyGenNonexpRetract`: sunny generalized nonexpansive retractions (using the standard
    Kohsaka–Takahashi condition $\phi(R_D x, z) \le \phi(x, z)$ for $z \in D$), together with
    `IsPaperLiteralSunnyGenNonexpRetraction` / `IsPaperLiteralSunnyGenNonexpRetract` recording the
    stronger condition $\phi(R_D x, R_D y) \le \phi(x, y)$ written in the source text.
  - `IsGenNonexpansive`, `commonFixedPoints`, `SatisfiesNSTCondition`, `HasClosedGraph`,
    `phiProj`.
- Section 3 (`\section{Inertial hybrid retraction theorem}`):
  - `HasVanishingPhiFejerError`.
- Section 4 (`\section{A Bregman-projection analogue}`):
  - `fenchelConjReal`, `IsStronglyCoercive`, `IsUniformlyFDerivOnBounded`,
    `IsUniformlyConvexOnBounded`, `IsLegendreBanach`, `IsAdmissibleBregmanGenerator`.
  - `bregmanProj`, `bregmanV`, `HasVanishingBregmanFejerError`.

## Source correspondence

- `Inertial_Bregman-Fejer__Arxiv_v2.tex` (`arXiv:2606.00528v3`):
  Section 2,
  Section 3,
  Section 4.

## Formalization Notes

- In line 172 of `Inertial_Bregman-Fejer__Arxiv_v2.tex`, a retraction $R_D : \mathfrak{E} \to D$
  is called generalized nonexpansive if $\phi(R_D x, R_D y) \le \phi(x, y)$ for all
  $x, y \in \mathfrak{E}$. `IsSunnyGenNonexpRetractionOnto` captures the standard Kohsaka–Takahashi
  definition $\phi(R_D x, z) \le \phi(x, z)$ for $z \in D$ (matching line 189), while
  `IsPaperLiteralSunnyGenNonexpRetraction` preserves the literal source condition for
  `RetractionErrata.lean`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_00528

/-! ### Alber's Lyapunov Functional `phi` -/

section Phi

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.IsSmoothNorm E]

/-- Alber's Lyapunov functional `phi x y = ‖x‖ ^ 2 - 2 * dualityMap ℝ y x + ‖y‖ ^ 2` on a
smooth real seminormed space. -/
noncomputable def phi (x y : E) : ℝ :=
  ‖x‖ ^ 2 - 2 * NormedSpace.dualityMap ℝ y x + ‖y‖ ^ 2

/-- Definitional unfolding of `phi`. -/
theorem phi_def (x y : E) :
    phi x y = ‖x‖ ^ 2 - 2 * NormedSpace.dualityMap ℝ y x + ‖y‖ ^ 2 := by
  rfl

/-- Bridge to `NormedSpace.bregmanDist`: `phi x y = 2 * bregmanDist 2 x y`. -/
theorem phi_eq_two_mul_bregmanDist_two (x y : E) :
    phi x y = 2 * NormedSpace.bregmanDist 2 x y := by
  rw [phi_def, NormedSpace.bregmanDist_eq_add_sub (p := 2) (by norm_num),
    NormedSpace.dualityMapP_two, Real.rpow_two, Real.rpow_two]
  norm_num
  ring

/-- `phi` vanishes on the diagonal. -/
@[simp, grind =]
theorem phi_self (x : E) : phi x x = 0 := by
  rw [phi_eq_two_mul_bregmanDist_two, NormedSpace.bregmanDist_self, mul_zero]

/-- `phi` is everywhere nonnegative. -/
theorem phi_nonneg (x y : E) : 0 ≤ phi x y := by
  rw [phi_eq_two_mul_bregmanDist_two]
  exact mul_nonneg (by norm_num) (NormedSpace.bregmanDist_nonneg (by norm_num) x y)

/-- Two-sided norm bounds (`eq:phi-lower`):
`(‖x‖ - ‖y‖) ^ 2 ≤ phi x y ≤ (‖x‖ + ‖y‖) ^ 2`. -/
theorem phi_bounds (x y : E) :
    (‖x‖ - ‖y‖) ^ 2 ≤ phi x y ∧ phi x y ≤ (‖x‖ + ‖y‖) ^ 2 := by
  rw [phi_def]
  have hle : NormedSpace.dualityMap ℝ y x ≤ ‖x‖ * ‖y‖ := by
    calc
      NormedSpace.dualityMap ℝ y x ≤ |NormedSpace.dualityMap ℝ y x| := le_abs_self _
      _ = ‖NormedSpace.dualityMap ℝ y x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖NormedSpace.dualityMap ℝ y‖ * ‖x‖ := (NormedSpace.dualityMap ℝ y).le_opNorm x
      _ = ‖x‖ * ‖y‖ := by rw [NormedSpace.norm_dualityMap, mul_comm]
  have hge : -(‖x‖ * ‖y‖) ≤ NormedSpace.dualityMap ℝ y x := by
    have habs : |NormedSpace.dualityMap ℝ y x| ≤ ‖x‖ * ‖y‖ := by
      calc
        |NormedSpace.dualityMap ℝ y x| = ‖NormedSpace.dualityMap ℝ y x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖NormedSpace.dualityMap ℝ y‖ * ‖x‖ := (NormedSpace.dualityMap ℝ y).le_opNorm x
        _ = ‖x‖ * ‖y‖ := by rw [NormedSpace.norm_dualityMap, mul_comm]
    linarith [(abs_le.mp habs).1]
  constructor <;> nlinarith

/-- Three-point identity for `phi`. -/
theorem phi_three_point (x y z : E) :
    phi x z = phi x y + phi y z +
      2 * (NormedSpace.dualityMap ℝ y - NormedSpace.dualityMap ℝ z) (x - y) := by
  simp only [phi_eq_two_mul_bregmanDist_two]
  have h := NormedSpace.bregmanDist_three_point 2 x y z
  have hneg : (NormedSpace.dualityMapP 2 y - NormedSpace.dualityMapP 2 z) (y - x) =
      -((NormedSpace.dualityMap ℝ y - NormedSpace.dualityMap ℝ z) (x - y)) := by
    rw [NormedSpace.dualityMapP_two, NormedSpace.dualityMapP_two, ← map_neg, neg_sub]
  linarith

/-- Convexity of `x ↦ phi x y` on `Set.univ`. -/
theorem convexOn_phi_left (y : E) : ConvexOn ℝ Set.univ (fun x : E ↦ phi x y) := by
  have hfun : (fun x : E ↦ phi x y) = fun x : E ↦ (2 : ℝ) • NormedSpace.bregmanDist 2 x y := by
    ext x
    rw [phi_eq_two_mul_bregmanDist_two, smul_eq_mul]
  rw [hfun]
  exact (NormedSpace.convexOn_bregmanDist_left (by norm_num) y).smul (by norm_num)

/-- Directional derivative of `t ↦ phi (x + t • h) y` at `t = 0`. -/
theorem hasDerivAt_phi_left_add_smul (x y h : E) :
    HasDerivAt (fun t : ℝ ↦ phi (x + t • h) y)
      (2 * (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) h) 0 := by
  have hfun : (fun t : ℝ ↦ phi (x + t • h) y) =
      fun t : ℝ ↦ 2 * NormedSpace.bregmanDist 2 (x + t • h) y := by
    ext t
    exact phi_eq_two_mul_bregmanDist_two (x + t • h) y
  rw [hfun]
  simpa only [NormedSpace.dualityMapP_two] using
    (NormedSpace.hasDerivAt_bregmanDist_left_add_smul (p := 2) (by norm_num) x y h).const_mul 2

/-- Continuity of `x ↦ phi x y`. -/
theorem continuous_phi_left (y : E) : Continuous (fun x : E ↦ phi x y) := by
  have hfun : (fun x : E ↦ phi x y) = fun x : E ↦ 2 * NormedSpace.bregmanDist 2 x y := by
    ext x
    exact phi_eq_two_mul_bregmanDist_two x y
  rw [hfun]
  exact continuous_const.mul (NormedSpace.continuous_bregmanDist_left (by norm_num) y)

/-- Continuity of `y ↦ phi x y`. -/
theorem continuous_phi_right (x : E) : Continuous (fun y : E ↦ phi x y) := by
  have hfun : (fun y : E ↦ phi x y) = fun y : E ↦ 2 * NormedSpace.bregmanDist 2 x y := by
    ext y
    exact phi_eq_two_mul_bregmanDist_two x y
  rw [hfun]
  exact continuous_const.mul (NormedSpace.continuous_bregmanDist_right (by norm_num) x)

end Phi

section PhiStrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.IsSmoothNorm E] [StrictConvexSpace ℝ E]

/-- On a smooth strictly convex real normed space, `phi x y = 0` iff `x = y`. -/
theorem phi_eq_zero_iff {x y : E} : phi x y = 0 ↔ x = y := by
  rw [phi_eq_two_mul_bregmanDist_two, mul_eq_zero, or_iff_right (by norm_num),
    NormedSpace.bregmanDist_eq_zero_iff (by norm_num)]

/-- On a smooth strictly convex real normed space, `0 < phi x y` iff `x ≠ y`. -/
theorem phi_pos_iff {x y : E} : 0 < phi x y ↔ x ≠ y := by
  rw [phi_eq_two_mul_bregmanDist_two, mul_pos_iff_of_pos_left (by norm_num),
    NormedSpace.bregmanDist_pos_iff (by norm_num)]

end PhiStrict

/-! ### Retractions, Generalized Nonexpansive Mappings, and NST Condition -/

section RetractionsBasic

/-- A map `R : E → E` is a retraction onto `D : Set E` if `R` maps into `D` and fixes every
point of `D`. -/
def IsRetractionOnto {E : Type*} (R : E → E) (D : Set E) : Prop :=
  (∀ x : E, R x ∈ D) ∧ ∀ z ∈ D, R z = z

/-- Defining unfolding of `IsRetractionOnto`. -/
theorem isRetractionOnto_def {E : Type*} (R : E → E) (D : Set E) :
    IsRetractionOnto R D = ((∀ x : E, R x ∈ D) ∧ ∀ z ∈ D, R z = z) := by
  rfl

/-- Logical equivalence unfolding `IsRetractionOnto`. -/
@[simp, grind =]
theorem isRetractionOnto_iff {E : Type*} {R : E → E} {D : Set E} :
    IsRetractionOnto R D ↔ (∀ x : E, R x ∈ D) ∧ ∀ z ∈ D, R z = z :=
  Iff.rfl

/-- Every retraction `R` onto `D` has `Function.fixedPoints R = D`. -/
theorem fixedPoints_eq_of_isRetractionOnto {E : Type*} {R : E → E} {D : Set E}
    (hR : IsRetractionOnto R D) : Function.fixedPoints R = D := by
  ext x
  exact ⟨fun hx ↦ hx ▸ hR.1 x, fun hx ↦ hR.2 x hx⟩

/-- Common fixed-point set `F(Γ) = ⋂ T ∈ Γ, Function.fixedPoints T` of a family `Γ`. -/
def commonFixedPoints {E : Type*} (Γ : Set (E → E)) : Set E :=
  ⋂ T ∈ Γ, Function.fixedPoints T

/-- Definitional unfolding of `commonFixedPoints`. -/
theorem commonFixedPoints_def {E : Type*} (Γ : Set (E → E)) :
    commonFixedPoints Γ = ⋂ T ∈ Γ, Function.fixedPoints T := by
  rfl

/-- Membership characterization for `commonFixedPoints`. -/
@[simp, grind =]
theorem mem_commonFixedPoints_iff {E : Type*} {Γ : Set (E → E)} {p : E} :
    p ∈ commonFixedPoints Γ ↔ ∀ T ∈ Γ, T p = p := by
  simp [commonFixedPoints_def, Function.IsFixedPt]

end RetractionsBasic

section SunnyRetractions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A retraction `R : E → E` onto `D` is sunny if `R (R x + t • (x - R x)) = R x` for all
`x : E` and `t ≥ 0`. -/
def IsSunnyRetractionOnto (R : E → E) (D : Set E) : Prop :=
  IsRetractionOnto R D ∧ ∀ x : E, ∀ t : ℝ, 0 ≤ t → R (R x + t • (x - R x)) = R x

/-- Defining unfolding of `IsSunnyRetractionOnto`. -/
theorem isSunnyRetractionOnto_def (R : E → E) (D : Set E) :
    IsSunnyRetractionOnto R D =
      (IsRetractionOnto R D ∧ ∀ x : E, ∀ t : ℝ, 0 ≤ t → R (R x + t • (x - R x)) = R x) := by
  rfl

/-- Logical equivalence unfolding `IsSunnyRetractionOnto`. -/
@[simp, grind =]
theorem isSunnyRetractionOnto_iff {R : E → E} {D : Set E} :
    IsSunnyRetractionOnto R D ↔
      IsRetractionOnto R D ∧ ∀ x : E, ∀ t : ℝ, 0 ≤ t → R (R x + t • (x - R x)) = R x :=
  Iff.rfl

end SunnyRetractions

section GenNonexpRetractions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace.IsSmoothNorm E]

/-- Standard Kohsaka–Takahashi sunny generalized nonexpansive retraction onto `D`: `R` is a
sunny retraction onto `D` satisfying `phi (R x) z ≤ phi x z` for all `x : E` and `z ∈ D`. -/
def IsSunnyGenNonexpRetractionOnto (R : E → E) (D : Set E) : Prop :=
  IsSunnyRetractionOnto R D ∧ ∀ x : E, ∀ z ∈ D, phi (R x) z ≤ phi x z

/-- Defining unfolding of `IsSunnyGenNonexpRetractionOnto`. -/
theorem isSunnyGenNonexpRetractionOnto_def (R : E → E) (D : Set E) :
    IsSunnyGenNonexpRetractionOnto R D =
      (IsSunnyRetractionOnto R D ∧ ∀ x : E, ∀ z ∈ D, phi (R x) z ≤ phi x z) := by
  rfl

/-- Logical equivalence unfolding `IsSunnyGenNonexpRetractionOnto`. -/
@[simp, grind =]
theorem isSunnyGenNonexpRetractionOnto_iff {R : E → E} {D : Set E} :
    IsSunnyGenNonexpRetractionOnto R D ↔
      IsSunnyRetractionOnto R D ∧ ∀ x : E, ∀ z ∈ D, phi (R x) z ≤ phi x z :=
  Iff.rfl

/-- A set `D : Set E` is a sunny generalized nonexpansive retract if there exists a sunny
generalized nonexpansive retraction onto `D`. -/
def IsSunnyGenNonexpRetract (D : Set E) : Prop :=
  ∃ R : E → E, IsSunnyGenNonexpRetractionOnto R D

/-- Defining unfolding of `IsSunnyGenNonexpRetract`. -/
theorem isSunnyGenNonexpRetract_def (D : Set E) :
    IsSunnyGenNonexpRetract D = ∃ R : E → E, IsSunnyGenNonexpRetractionOnto R D := by
  rfl

/-- Logical equivalence unfolding `IsSunnyGenNonexpRetract`. -/
@[simp, grind =]
theorem isSunnyGenNonexpRetract_iff {D : Set E} :
    IsSunnyGenNonexpRetract D ↔ ∃ R : E → E, IsSunnyGenNonexpRetractionOnto R D :=
  Iff.rfl

/-- Literal source condition from line 172 of `Inertial_Bregman-Fejer__Arxiv_v2.tex`: `R` is a
sunny retraction onto `D` satisfying `phi (R x) (R y) ≤ phi x y` for all `x, y : E`. -/
def IsPaperLiteralSunnyGenNonexpRetraction (R : E → E) (D : Set E) : Prop :=
  IsSunnyRetractionOnto R D ∧ ∀ x y : E, phi (R x) (R y) ≤ phi x y

/-- Defining unfolding of `IsPaperLiteralSunnyGenNonexpRetraction`. -/
theorem isPaperLiteralSunnyGenNonexpRetraction_def (R : E → E) (D : Set E) :
    IsPaperLiteralSunnyGenNonexpRetraction R D =
      (IsSunnyRetractionOnto R D ∧ ∀ x y : E, phi (R x) (R y) ≤ phi x y) := by
  rfl

/-- Logical equivalence unfolding `IsPaperLiteralSunnyGenNonexpRetraction`. -/
@[simp, grind =]
theorem isPaperLiteralSunnyGenNonexpRetraction_iff {R : E → E} {D : Set E} :
    IsPaperLiteralSunnyGenNonexpRetraction R D ↔
      IsSunnyRetractionOnto R D ∧ ∀ x y : E, phi (R x) (R y) ≤ phi x y :=
  Iff.rfl

/-- Any retraction satisfying the literal line-172 inequality also satisfies the standard
Kohsaka–Takahashi condition `phi (R x) z ≤ phi x z` for `z ∈ D`. -/
theorem IsPaperLiteralSunnyGenNonexpRetraction.toIsSunnyGenNonexpRetractionOnto
    {R : E → E} {D : Set E} (hR : IsPaperLiteralSunnyGenNonexpRetraction R D) :
    IsSunnyGenNonexpRetractionOnto R D :=
  ⟨hR.1, fun x z hz ↦ by simpa only [hR.1.1.2 z hz] using hR.2 x z⟩

/-- Existence of a sunny retraction onto `D` satisfying the literal line-172 inequality. -/
def IsPaperLiteralSunnyGenNonexpRetract (D : Set E) : Prop :=
  ∃ R : E → E, IsPaperLiteralSunnyGenNonexpRetraction R D

/-- Defining unfolding of `IsPaperLiteralSunnyGenNonexpRetract`. -/
theorem isPaperLiteralSunnyGenNonexpRetract_def (D : Set E) :
    IsPaperLiteralSunnyGenNonexpRetract D =
      ∃ R : E → E, IsPaperLiteralSunnyGenNonexpRetraction R D := by
  rfl

/-- Logical equivalence unfolding `IsPaperLiteralSunnyGenNonexpRetract`. -/
@[simp, grind =]
theorem isPaperLiteralSunnyGenNonexpRetract_iff {D : Set E} :
    IsPaperLiteralSunnyGenNonexpRetract D ↔
      ∃ R : E → E, IsPaperLiteralSunnyGenNonexpRetraction R D :=
  Iff.rfl

/-- Canonical `phi`-projection onto `D : Set E`: returns a minimizer in `D` of `z ↦ phi x z`
whenever one exists, and defaults to `x` otherwise. -/
noncomputable def phiProj (D : Set E) (x : E) : E := by
  classical
  exact if h : ∃ z ∈ D, IsMinOn (fun w ↦ phi x w) D z then h.choose else x

/-- Definitional unfolding of `phiProj`. -/
theorem phiProj_def (D : Set E) (x : E) :
    phiProj D x =
      (by classical exact if h : ∃ z ∈ D, IsMinOn (fun w ↦ phi x w) D z then h.choose else x) := by
  rfl

/-- Whenever a `phi`-minimizer on `D` exists, `phiProj D x` belongs to `D`. -/
theorem phiProj_mem_of_exists {D : Set E} {x : E}
    (h : ∃ z ∈ D, IsMinOn (fun w ↦ phi x w) D z) : phiProj D x ∈ D := by
  classical
  rw [phiProj_def, dite_eq_left h]
  exact h.choose_spec.1

/-- Whenever a `phi`-minimizer on `D` exists, `phiProj D x` minimizes `z ↦ phi x z` over `D`. -/
theorem isMinOn_phiProj_of_exists {D : Set E} {x : E}
    (h : ∃ z ∈ D, IsMinOn (fun w ↦ phi x w) D z) :
    IsMinOn (fun w ↦ phi x w) D (phiProj D x) := by
  classical
  rw [phiProj_def, dite_eq_left h]
  exact h.choose_spec.2

/-- A mapping `T : E → E` is generalized nonexpansive if `Function.fixedPoints T` is nonempty
and `phi (T x) p ≤ phi x p` for all `x : E` and `p ∈ Function.fixedPoints T`. -/
def IsGenNonexpansive (T : E → E) : Prop :=
  (Function.fixedPoints T).Nonempty ∧
    ∀ x : E, ∀ p ∈ Function.fixedPoints T, phi (T x) p ≤ phi x p

/-- Defining unfolding of `IsGenNonexpansive`. -/
theorem isGenNonexpansive_def (T : E → E) :
    IsGenNonexpansive T =
      ((Function.fixedPoints T).Nonempty ∧
        ∀ x : E, ∀ p ∈ Function.fixedPoints T, phi (T x) p ≤ phi x p) := by
  rfl

/-- Logical equivalence unfolding `IsGenNonexpansive`. -/
@[simp, grind =]
theorem isGenNonexpansive_iff {T : E → E} :
    IsGenNonexpansive T ↔
      (Function.fixedPoints T).Nonempty ∧
        ∀ x : E, ∀ p ∈ Function.fixedPoints T, phi (T x) p ≤ phi x p :=
  Iff.rfl

/-- Any sunny generalized nonexpansive retraction onto a nonempty set `D` is a generalized
nonexpansive mapping. -/
theorem IsSunnyGenNonexpRetractionOnto.isGenNonexpansive {R : E → E} {D : Set E}
    (hD : D.Nonempty) (hR : IsSunnyGenNonexpRetractionOnto R D) : IsGenNonexpansive R := by
  rw [isGenNonexpansive_iff, fixedPoints_eq_of_isRetractionOnto hR.1.1]
  exact ⟨hD, hR.2⟩

end GenNonexpRetractions

section NST

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A 1-indexed sequence `{T_k}_{k ≥ 1}` satisfies the NST-condition with a family `Γ` if
`⋂ k ≥ 1, Fix(T_k) = F(Γ) ≠ ∅` and, for every bounded sequence `{x_k}`,
`‖x_k - T_k x_k‖ → 0` implies `‖x_k - T x_k‖ → 0` for every `T ∈ Γ`. -/
def SatisfiesNSTCondition (T : ℕ → E → E) (Γ : Set (E → E)) : Prop :=
  (⋂ (k : ℕ) (_ : 1 ≤ k), Function.fixedPoints (T k)) = commonFixedPoints Γ ∧
    (commonFixedPoints Γ).Nonempty ∧
    ∀ ⦃x : ℕ → E⦄, Bornology.IsBounded (Set.range x) →
      Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) →
      ∀ T₀ ∈ Γ, Tendsto (fun k ↦ ‖x k - T₀ (x k)‖) atTop (𝓝 0)

/-- Defining unfolding of `SatisfiesNSTCondition`. -/
theorem satisfiesNSTCondition_def (T : ℕ → E → E) (Γ : Set (E → E)) :
    SatisfiesNSTCondition T Γ =
      ((⋂ (k : ℕ) (_ : 1 ≤ k), Function.fixedPoints (T k)) = commonFixedPoints Γ ∧
        (commonFixedPoints Γ).Nonempty ∧
        ∀ ⦃x : ℕ → E⦄, Bornology.IsBounded (Set.range x) →
          Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) →
          ∀ T₀ ∈ Γ, Tendsto (fun k ↦ ‖x k - T₀ (x k)‖) atTop (𝓝 0)) := by
  rfl

/-- Logical equivalence unfolding `SatisfiesNSTCondition`. -/
@[simp, grind =]
theorem satisfiesNSTCondition_iff {T : ℕ → E → E} {Γ : Set (E → E)} :
    SatisfiesNSTCondition T Γ ↔
      (⋂ (k : ℕ) (_ : 1 ≤ k), Function.fixedPoints (T k)) = commonFixedPoints Γ ∧
        (commonFixedPoints Γ).Nonempty ∧
        ∀ ⦃x : ℕ → E⦄, Bornology.IsBounded (Set.range x) →
          Tendsto (fun k ↦ ‖x k - T k (x k)‖) atTop (𝓝 0) →
          ∀ T₀ ∈ Γ, Tendsto (fun k ↦ ‖x k - T₀ (x k)‖) atTop (𝓝 0) :=
  Iff.rfl

end NST

section ClosedGraphAndPhiError

/-- A mapping `T : X → X` has closed graph if `{p : X × X | T p.1 = p.2}` is closed in `X × X`.
-/
def HasClosedGraph {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  IsClosed {p : X × X | T p.1 = p.2}

/-- Defining unfolding of `HasClosedGraph`. -/
theorem hasClosedGraph_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    HasClosedGraph T = IsClosed {p : X × X | T p.1 = p.2} := by
  rfl

/-- Logical equivalence unfolding `HasClosedGraph`. -/
@[simp, grind =]
theorem hasClosedGraph_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    HasClosedGraph T ↔ IsClosed {p : X × X | T p.1 = p.2} :=
  Iff.rfl

/-- Every continuous self-map on a `T2Space` has closed graph. -/
theorem HasClosedGraph.of_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : X → X} (hT : Continuous T) : HasClosedGraph T :=
  isClosed_eq (hT.comp continuous_fst) continuous_snd

/-- Closed-graph fixed-point extraction: if `T` has closed graph, `w_k → q`, and
`T (w_k) → q`, then `T q = q`. -/
theorem HasClosedGraph.fixedPt_of_tendsto {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : HasClosedGraph T) {w : ℕ → X} {q : X}
    (hw : Tendsto w atTop (𝓝 q)) (hTw : Tendsto (fun k ↦ T (w k)) atTop (𝓝 q)) :
    T q = q := by
  have hpair : Tendsto (fun k ↦ (w k, T (w k))) atTop (𝓝 (q, q)) := by
    rw [nhds_prod_eq]
    exact hw.prodMk hTw
  exact hT.mem_of_tendsto hpair (Eventually.of_forall fun _ ↦ rfl)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]

/-- Vanishing-error `phi`-Fejér property: `F` is nonempty, `ε_k ≥ 0`
for `k ≥ 1`, `ε_k → 0`, and `phi (T_k x) p ≤ phi x p + ε_k` for all `k ≥ 1`, `x : E`, `p ∈ F`.
-/
def HasVanishingPhiFejerError (T : ℕ → E → E) (F : Set E) (ε : ℕ → ℝ) : Prop :=
  F.Nonempty ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F, phi (T k x) p ≤ phi x p + ε k

/-- Defining unfolding of `HasVanishingPhiFejerError`. -/
theorem hasVanishingPhiFejerError_def (T : ℕ → E → E) (F : Set E) (ε : ℕ → ℝ) :
    HasVanishingPhiFejerError T F ε =
      (F.Nonempty ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F, phi (T k x) p ≤ phi x p + ε k) := by
  rfl

/-- Logical equivalence unfolding `HasVanishingPhiFejerError`. -/
@[simp, grind =]
theorem hasVanishingPhiFejerError_iff {T : ℕ → E → E} {F : Set E} {ε : ℕ → ℝ} :
    HasVanishingPhiFejerError T F ε ↔
      F.Nonempty ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F, phi (T k x) p ≤ phi x p + ε k :=
  Iff.rfl

/-- Every summable nonnegative `phi`-Fejér error sequence satisfies `HasVanishingPhiFejerError`. -/
theorem HasVanishingPhiFejerError.of_summable {T : ℕ → E → E} {F : Set E} {ε : ℕ → ℝ}
    (hF : F.Nonempty) (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) (hsumm : Summable ε)
    (hfejer : ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F, phi (T k x) p ≤ phi x p + ε k) :
    HasVanishingPhiFejerError T F ε :=
  ⟨hF, hnonneg, hsumm.tendsto_atTop_zero, hfejer⟩

end ClosedGraphAndPhiError

/-! ### Section 4 Definitions: Admissible Bregman Generators and Bregman-Fejér Error -/

section StronglyCoercive

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Strong coercivity of a scalar function `f : E → ℝ`: `f x / ‖x‖ → +∞` as `‖x‖ → ∞`,
equivalently `∀ M, ∃ R, ∀ x, R ≤ ‖x‖ → M * ‖x‖ ≤ f x`. -/
def IsStronglyCoercive (f : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M * ‖x‖ ≤ f x

/-- Defining unfolding of `IsStronglyCoercive`. -/
theorem isStronglyCoercive_def (f : E → ℝ) :
    IsStronglyCoercive f = ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M * ‖x‖ ≤ f x := by
  rfl

/-- Logical equivalence unfolding `IsStronglyCoercive`. -/
@[simp, grind =]
theorem isStronglyCoercive_iff {f : E → ℝ} :
    IsStronglyCoercive f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M * ‖x‖ ≤ f x :=
  Iff.rfl

end StronglyCoercive

section BregmanDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real representative of the Fenchel conjugate of `f : E → ℝ` paired via
`TauCeti.strongDualPairing`. -/
noncomputable def fenchelConjReal (f : E → ℝ) (xStar : StrongDual ℝ E) : ℝ :=
  (TauCeti.fenchelConjugate TauCeti.strongDualPairing (fun x : E ↦ (f x : EReal)) xStar).toReal

/-- Defining formula for `fenchelConjReal`. -/
theorem fenchelConjReal_def (f : E → ℝ) (xStar : StrongDual ℝ E) :
    fenchelConjReal f xStar =
      (TauCeti.fenchelConjugate TauCeti.strongDualPairing
        (fun x : E ↦ (f x : EReal)) xStar).toReal := by
  rfl

/-- Uniform Fréchet differentiability of `f : E → ℝ` on bounded subsets of `E`. -/
def IsUniformlyFDerivOnBounded (f : E → ℝ) : Prop :=
  (∀ x : E, DifferentiableAt ℝ f x) ∧
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E, ‖h‖ ≤ δ →
        |f (x + h) - f x - fderiv ℝ f x h| ≤ ε * ‖h‖

/-- Defining unfolding of `IsUniformlyFDerivOnBounded`. -/
theorem isUniformlyFDerivOnBounded_def (f : E → ℝ) :
    IsUniformlyFDerivOnBounded f =
      ((∀ x : E, DifferentiableAt ℝ f x) ∧
        ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E, ‖h‖ ≤ δ →
            |f (x + h) - f x - fderiv ℝ f x h| ≤ ε * ‖h‖) := by
  rfl

/-- Logical equivalence unfolding `IsUniformlyFDerivOnBounded`. -/
@[simp, grind =]
theorem isUniformlyFDerivOnBounded_iff {f : E → ℝ} :
    IsUniformlyFDerivOnBounded f ↔
      (∀ x : E, DifferentiableAt ℝ f x) ∧
        ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ Metric.closedBall (0 : E) R, ∀ h : E, ‖h‖ ≤ δ →
            |f (x + h) - f x - fderiv ℝ f x h| ≤ ε * ‖h‖ :=
  Iff.rfl

/-- Uniform convexity of `f : E → ℝ` on bounded subsets of `E`. -/
def IsUniformlyConvexOnBounded (f : E → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
      ε ≤ ‖x - y‖ →
        f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - δ

/-- Defining unfolding of `IsUniformlyConvexOnBounded`. -/
theorem isUniformlyConvexOnBounded_def (f : E → ℝ) :
    IsUniformlyConvexOnBounded f =
      (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          ε ≤ ‖x - y‖ →
            f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - δ) := by
  rfl

/-- Logical equivalence unfolding `IsUniformlyConvexOnBounded`. -/
@[simp, grind =]
theorem isUniformlyConvexOnBounded_iff {f : E → ℝ} :
    IsUniformlyConvexOnBounded f ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          ε ≤ ‖x - y‖ →
            f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y - δ :=
  Iff.rfl

/-- Bauschke–Borwein–Combettes Legendre condition for a real-valued function `f : E → ℝ` on a
real normed space: `∂f` is single-valued and locally bounded on its effective domain (essential
smoothness), `(∂f)⁻¹` is locally bounded on its range, and `f` is strictly convex on every convex
subset of `dom ∂f` (essential strict convexity). -/
def IsLegendreBanach (f : E → ℝ) : Prop :=
  let df : E → Set (StrongDual ℝ E) :=
    TauCeti.subdifferential TauCeti.strongDualPairing (fun x : E ↦ (f x : EReal))
  (∀ x : E, (df x).Subsingleton) ∧
    (∀ x : E, (df x).Nonempty → ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ z ∈ U, df z)) ∧
    (∀ xStar : StrongDual ℝ E, (∃ x : E, xStar ∈ df x) →
      ∃ V ∈ 𝓝 xStar, Bornology.IsBounded {x : E | ∃ yStar ∈ V, yStar ∈ df x}) ∧
    (∀ C : Set E, Convex ℝ C → C ⊆ {x : E | (df x).Nonempty} → StrictConvexOn ℝ C f)

/-- Defining unfolding of `IsLegendreBanach`. -/
theorem isLegendreBanach_def (f : E → ℝ) :
    IsLegendreBanach f =
      let df : E → Set (StrongDual ℝ E) :=
        TauCeti.subdifferential TauCeti.strongDualPairing (fun x : E ↦ (f x : EReal))
      ((∀ x : E, (df x).Subsingleton) ∧
        (∀ x : E, (df x).Nonempty → ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ z ∈ U, df z)) ∧
        (∀ xStar : StrongDual ℝ E, (∃ x : E, xStar ∈ df x) →
          ∃ V ∈ 𝓝 xStar, Bornology.IsBounded {x : E | ∃ yStar ∈ V, yStar ∈ df x}) ∧
        (∀ C : Set E, Convex ℝ C → C ⊆ {x : E | (df x).Nonempty} → StrictConvexOn ℝ C f)) := by
  rfl

/-- Logical equivalence unfolding `IsLegendreBanach`. -/
@[simp, grind =]
theorem isLegendreBanach_iff {f : E → ℝ} :
    IsLegendreBanach f ↔
      let df : E → Set (StrongDual ℝ E) :=
        TauCeti.subdifferential TauCeti.strongDualPairing (fun x : E ↦ (f x : EReal))
      (∀ x : E, (df x).Subsingleton) ∧
        (∀ x : E, (df x).Nonempty → ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ z ∈ U, df z)) ∧
        (∀ xStar : StrongDual ℝ E, (∃ x : E, xStar ∈ df x) →
          ∃ V ∈ 𝓝 xStar, Bornology.IsBounded {x : E | ∃ yStar ∈ V, yStar ∈ df x}) ∧
        (∀ C : Set E, Convex ℝ C → C ⊆ {x : E | (df x).Nonempty} → StrictConvexOn ℝ C f) :=
  Iff.rfl

/-- An admissible Bregman generator: a convex real-valued
function `f : E → ℝ` that is Legendre and strongly coercive, bounded and uniformly Fréchet
differentiable on bounded subsets, uniformly convex on bounded subsets, and has bounded right
Bregman sublevel sets `{y : E | bregmanDivergence f x y ≤ r}` for every `x : E` and `r > 0`. -/
def IsAdmissibleBregmanGenerator (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧
    IsLegendreBanach f ∧
    IsStronglyCoercive f ∧
    (∀ R : ℝ, Bornology.IsBounded (f '' Metric.closedBall 0 R)) ∧
    IsUniformlyFDerivOnBounded f ∧
    IsUniformlyConvexOnBounded f ∧
    (∀ x : E, ∀ r : ℝ, 0 < r → Bornology.IsBounded {y : E | bregmanDivergence f x y ≤ r})

/-- Defining unfolding of `IsAdmissibleBregmanGenerator`. -/
theorem isAdmissibleBregmanGenerator_def (f : E → ℝ) :
    IsAdmissibleBregmanGenerator f =
      (ConvexOn ℝ Set.univ f ∧
        IsLegendreBanach f ∧
        IsStronglyCoercive f ∧
        (∀ R : ℝ, Bornology.IsBounded (f '' Metric.closedBall 0 R)) ∧
        IsUniformlyFDerivOnBounded f ∧
        IsUniformlyConvexOnBounded f ∧
        (∀ x : E, ∀ r : ℝ, 0 < r → Bornology.IsBounded {y : E | bregmanDivergence f x y ≤ r})) := by
  rfl

/-- Logical equivalence unfolding `IsAdmissibleBregmanGenerator`. -/
@[simp, grind =]
theorem isAdmissibleBregmanGenerator_iff {f : E → ℝ} :
    IsAdmissibleBregmanGenerator f ↔
      ConvexOn ℝ Set.univ f ∧
        IsLegendreBanach f ∧
        IsStronglyCoercive f ∧
        (∀ R : ℝ, Bornology.IsBounded (f '' Metric.closedBall 0 R)) ∧
        IsUniformlyFDerivOnBounded f ∧
        IsUniformlyConvexOnBounded f ∧
        (∀ x : E, ∀ r : ℝ, 0 < r → Bornology.IsBounded {y : E | bregmanDivergence f x y ≤ r}) :=
  Iff.rfl

/-- Convexity of an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.convexOn {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) : ConvexOn ℝ Set.univ f :=
  hf.1

/-- Legendre property of an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.legendre {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) : IsLegendreBanach f :=
  hf.2.1

/-- Strong coercivity of an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.stronglyCoercive {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) : IsStronglyCoercive f :=
  hf.2.2.1

/-- Boundedness on closed balls of an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.isBounded_image {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) (R : ℝ) :
    Bornology.IsBounded (f '' Metric.closedBall 0 R) :=
  hf.2.2.2.1 R

/-- Uniform Fréchet differentiability on bounded sets of an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.uniformlyFDeriv {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) : IsUniformlyFDerivOnBounded f :=
  hf.2.2.2.2.1

/-- Uniform convexity on bounded sets of an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.uniformlyConvex {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) : IsUniformlyConvexOnBounded f :=
  hf.2.2.2.2.2.1

/-- Boundedness of right Bregman sublevel sets for an admissible Bregman generator. -/
theorem IsAdmissibleBregmanGenerator.isBounded_rightSublevel {f : E → ℝ}
    (hf : IsAdmissibleBregmanGenerator f) (x : E) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded {y : E | bregmanDivergence f x y ≤ r} :=
  hf.2.2.2.2.2.2 x r hr

/-- Canonical Bregman projection `P_D^f x` returning a minimizer in `D` of
`z ↦ bregmanDivergence f z x` whenever one exists, and defaulting to `x` otherwise. -/
noncomputable def bregmanProj (f : E → ℝ) (D : Set E) (x : E) : E := by
  classical
  exact if h : ∃ z ∈ D, IsMinOn (fun w ↦ bregmanDivergence f w x) D z then h.choose else x

/-- Definitional unfolding of `bregmanProj`. -/
theorem bregmanProj_def (f : E → ℝ) (D : Set E) (x : E) :
    bregmanProj f D x =
      (by classical
        exact if h : ∃ z ∈ D, IsMinOn (fun w ↦ bregmanDivergence f w x) D z then h.choose
          else x) := by
  rfl

/-- Whenever a Bregman projection minimizer on `D` exists, `bregmanProj f D x ∈ D`. -/
theorem bregmanProj_mem_of_exists {f : E → ℝ} {D : Set E} {x : E}
    (h : ∃ z ∈ D, IsMinOn (fun w ↦ bregmanDivergence f w x) D z) :
    bregmanProj f D x ∈ D := by
  classical
  rw [bregmanProj_def, dite_eq_left h]
  exact h.choose_spec.1

/-- Whenever a Bregman projection minimizer on `D` exists, `bregmanProj f D x` minimizes
`w ↦ bregmanDivergence f w x` on `D`. -/
theorem isMinOn_bregmanProj_of_exists {f : E → ℝ} {D : Set E} {x : E}
    (h : ∃ z ∈ D, IsMinOn (fun w ↦ bregmanDivergence f w x) D z) :
    IsMinOn (fun w ↦ bregmanDivergence f w x) D (bregmanProj f D x) := by
  classical
  rw [bregmanProj_def, dite_eq_left h]
  exact h.choose_spec.2

/-- Bregman primal-dual coupling functional `V_f(x, x*) = f x - x* x + f* x*`. -/
noncomputable def bregmanV (f : E → ℝ) (x : E) (xStar : StrongDual ℝ E) : ℝ :=
  f x - xStar x + fenchelConjReal f xStar

/-- Defining formula for `bregmanV`. -/
theorem bregmanV_def (f : E → ℝ) (x : E) (xStar : StrongDual ℝ E) :
    bregmanV f x xStar = f x - xStar x + fenchelConjReal f xStar := by
  rfl

/-- Vanishing-error `D_f`-Fejér property: `F` is nonempty, `ε_k ≥ 0`
for `k ≥ 1`, `ε_k → 0`, and `D_f(p, T_k x) ≤ D_f(p, x) + ε_k` for all `k ≥ 1`, `x : E`, `p ∈ F`.
-/
def HasVanishingBregmanFejerError (f : E → ℝ) (T : ℕ → E → E) (F : Set E) (ε : ℕ → ℝ) : Prop :=
  F.Nonempty ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F,
      bregmanDivergence f p (T k x) ≤ bregmanDivergence f p x + ε k

/-- Defining unfolding of `HasVanishingBregmanFejerError`. -/
theorem hasVanishingBregmanFejerError_def (f : E → ℝ) (T : ℕ → E → E)
    (F : Set E) (ε : ℕ → ℝ) :
    HasVanishingBregmanFejerError f T F ε =
      (F.Nonempty ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F,
          bregmanDivergence f p (T k x) ≤ bregmanDivergence f p x + ε k) := by
  rfl

/-- Logical equivalence unfolding `HasVanishingBregmanFejerError`. -/
@[simp, grind =]
theorem hasVanishingBregmanFejerError_iff {f : E → ℝ} {T : ℕ → E → E}
    {F : Set E} {ε : ℕ → ℝ} :
    HasVanishingBregmanFejerError f T F ε ↔
      F.Nonempty ∧ (∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F,
          bregmanDivergence f p (T k x) ≤ bregmanDivergence f p x + ε k :=
  Iff.rfl

/-- Every summable nonnegative `D_f`-Fejér error sequence satisfies
`HasVanishingBregmanFejerError`. -/
theorem HasVanishingBregmanFejerError.of_summable {f : E → ℝ} {T : ℕ → E → E}
    {F : Set E} {ε : ℕ → ℝ} (hF : F.Nonempty)
    (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ε k) (hsumm : Summable ε)
    (hfejer : ∀ k : ℕ, 1 ≤ k → ∀ x : E, ∀ p ∈ F,
      bregmanDivergence f p (T k x) ≤ bregmanDivergence f p x + ε k) :
    HasVanishingBregmanFejerError f T F ε :=
  ⟨hF, hnonneg, hsumm.tendsto_atTop_zero, hfejer⟩

end BregmanDefs

end Papers.arxiv_2606_00528
