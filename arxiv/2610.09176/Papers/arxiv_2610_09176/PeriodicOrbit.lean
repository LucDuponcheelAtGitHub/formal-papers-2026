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

public import PaperLib.Analysis.MarkusYamabe.Basic
public import PaperLib.Analysis.ODE.Floquet

import PaperLib.Analysis.ODE.AutonomousFlow
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Periodic Orbits, Floquet Monodromy, and Hurwitz Vector Fields

Foundational definitions and general theorems for polynomial and Hurwitz vector fields,
the Markus–Yamabe global stability problem, minimal-period closed trajectories, Floquet monodromy
and hyperbolicity, orbital asymptotic stability, rotating-frame Dyson monodromy reduction, and
`2 × 2` matrix exponential eigenvalue bounds, supporting the formalization of `arXiv:2610.09176v1`.

## Main declarations

* **Polynomial and Hurwitz vector fields & open-problem predicates**:
  `Papers.arxiv_2610_09176.IsPolynomialVectorField`,
  `Papers.arxiv_2610_09176.IsPolynomialVectorField.contDiff`,
  `Papers.arxiv_2610_09176.IsHurwitzVectorField`, `Papers.arxiv_2610_09176.IsPeriodicODESol`,
  `Papers.arxiv_2610_09176.IsPeriodicODESol.continuous`,
  `Papers.arxiv_2610_09176.IsPeriodicODESol.isGlobalForwardODESol`,
  `Papers.arxiv_2610_09176.IsNonconstPeriodicOrbit`,
  `Papers.arxiv_2610_09176.IsNonconstPeriodicOrbit.nonempty`,
  `Papers.arxiv_2610_09176.MarkusYamabeProperty`,
  `Papers.arxiv_2610_09176.markusYamabeProperty_one`, `Papers.arxiv_2610_09176.GasullProblem19`,
  `Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D`,
  `Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D.gasullProblem19`,
  `Papers.arxiv_2610_09176.not_isGloballyAsymptoticallyStableIn_univ_of_isNonconstPeriodicOrbit`.
* **Minimal-period trajectories, Floquet monodromy, hyperbolicity, and orbital stability**:
  `Papers.arxiv_2610_09176.IsPeriodicODESol.apply_ne_zero`,
  `Papers.arxiv_2610_09176.IsMinimalPeriodicODESol`,
  `Papers.arxiv_2610_09176.IsMinimalPeriodicODESol.isPeriodicODESol`,
  `Papers.arxiv_2610_09176.exists_isMinimalPeriodicODESol_and_injOn_Ico`,
  `Papers.arxiv_2610_09176.monodromyCLM`,
  `Papers.arxiv_2610_09176.monodromyCLM_eq_dysonSeriesLeft`,
  `Papers.arxiv_2610_09176.IsPeriodicODESol.monodromyCLM_apply_zero`,
  `Papers.arxiv_2610_09176.IsHyperbolicPeriodicOrbit`,
  `Papers.arxiv_2610_09176.IsHyperbolicPeriodicOrbit.isNonconstPeriodicOrbit`,
  `Papers.arxiv_2610_09176.IsSaddlePeriodicOrbit`,
  `Papers.arxiv_2610_09176.IsSaddlePeriodicOrbit.isHyperbolicPeriodicOrbit`,
  `Papers.arxiv_2610_09176.IsOrbitallyLyapunovStable`,
  `Papers.arxiv_2610_09176.IsLocallyAsymptoticallyStableOrbit`,
  `Papers.arxiv_2610_09176.IsLocallyAsymptoticallyStableOrbit.isOrbitallyLyapunovStable`,
  `Papers.arxiv_2610_09176.IsIsolatedPeriodicOrbit`.
* **Rotating-frame Dyson reduction and `2 × 2` matrix exponential spectra**:
  `Papers.arxiv_2610_09176.dysonSeriesLeft_conj_of_hasDerivAt`,
  `Papers.arxiv_2610_09176.isFloquetRepresentation_conj_of_hasDerivAt`,
  `Papers.arxiv_2610_09176.dysonSeriesLeft_conj_eq_exp_of_apply_eq_one`,
  `Papers.arxiv_2610_09176.charpoly_map_exp_smul_fin_two`,
  `Papers.arxiv_2610_09176.exists_pos_lt_one_and_one_lt_of_det_neg`,
  `Papers.arxiv_2610_09176.norm_lt_one_of_isHurwitzStable_exp`.

## Source correspondence

- `arXiv:2610.09176v1`, Section 1: Hurwitz and polynomial vector fields, the
  Markus–Yamabe global stability property, Gasull's smooth 3D periodic-orbit question
  (`Papers.arxiv_2610_09176.GasullProblem19`), Meisters's polynomial 3D periodic-orbit question
  (`Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D`), and destruction of global
  asymptotic stability by a non-constant periodic orbit
  (`not_isGloballyAsymptoticallyStableIn_univ_of_isNonconstPeriodicOrbit`).
- `arXiv:2610.09176v1`, Sections 2–3: minimal-period simple closed trajectories, Floquet
  monodromy, hyperbolic
  saddle and attracting periodic orbits, isolated periodic orbits (limit cycles), rotating-frame
  monodromy factorization, and planar normal-block exponential Floquet multipliers.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology ODE

namespace Papers.arxiv_2610_09176

/-! ### 1. Polynomial & Hurwitz Vector Fields, Markus–Yamabe, and Periodic-Orbit Problems -/

section VectorFieldPredicates

/-- A vector field `F` on `EuclideanSpace ℝ (Fin n)` is a **polynomial vector field** if each of
its `n` coordinate components is given by evaluating a real `n`-variate polynomial. -/
def IsPolynomialVectorField {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
    ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin n,
      F x i = MvPolynomial.eval (fun j ↦ x j) (P i)

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsPolynomialVectorField`. -/
theorem isPolynomialVectorField_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPolynomialVectorField F =
      (∃ P : Fin n → MvPolynomial (Fin n) ℝ,
        ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin n,
          F x i = MvPolynomial.eval (fun j ↦ x j) (P i)) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsPolynomialVectorField` by componentwise
polynomial evaluation. -/
@[simp, grind =]
theorem isPolynomialVectorField_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPolynomialVectorField F ↔
      ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
        ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin n,
          F x i = MvPolynomial.eval (fun j ↦ x j) (P i) := Iff.rfl

private lemma contDiff_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun j ↦ x j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hproj

/-- Every polynomial vector field on `EuclideanSpace ℝ (Fin n)` is of class `C^k` for any
smoothness order `k`. -/
theorem IsPolynomialVectorField.contDiff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {k : WithTop ℕ∞}
    (hF : IsPolynomialVectorField F) : ContDiff ℝ k F := by
  obtain ⟨P, hP⟩ := hF
  have hcoord : ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦ F x i) :=
    contDiff_pi.mpr fun i ↦ by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ F x i) =
          fun x ↦ MvPolynomial.eval (fun j ↦ x j) (P i) := funext fun x ↦ hP x i
      rw [heq]
      exact contDiff_eval_euclidean (P i)
  have hF_eq : F = fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ F x i) :=
    funext fun x ↦ ((EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply (F x)).symm
  rw [hF_eq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hcoord

/-- A vector field `F : E → E` on a finite-dimensional real normed space is **Hurwitz** if its
Fréchet derivative `fderiv ℝ F x` is Hurwitz stable at every point `x : E`. -/
def IsHurwitzVectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) : Prop :=
  ∀ x : E, (fderiv ℝ F x).IsHurwitzStable

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsHurwitzVectorField`. -/
theorem isHurwitzVectorField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) :
    IsHurwitzVectorField F = (∀ x : E, (fderiv ℝ F x).IsHurwitzStable) := rfl

/-- Pointwise Hurwitz characterization of `Papers.arxiv_2610_09176.IsHurwitzVectorField`. -/
@[simp, grind =]
theorem isHurwitzVectorField_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} :
    IsHurwitzVectorField F ↔ ∀ x : E, (fderiv ℝ F x).IsHurwitzStable := Iff.rfl

/-- A curve `c : ℝ → E` is a **non-constant `T`-periodic ODE solution** of `F : E → E` if `0 < T`,
`c` has period `T`, `c` takes at least two distinct values, and `c'(t) = F (c t)` for all `t : ℝ`.
-/
def IsPeriodicODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (T : ℝ) (c : ℝ → E) : Prop :=
  0 < T ∧ Function.Periodic c T ∧ (∃ t₁ t₂ : ℝ, c t₁ ≠ c t₂) ∧
    ∀ t : ℝ, HasDerivAt c (F (c t)) t

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsPeriodicODESol`. -/
theorem isPeriodicODESol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (T : ℝ) (c : ℝ → E) :
    IsPeriodicODESol F T c =
      (0 < T ∧ Function.Periodic c T ∧ (∃ t₁ t₂ : ℝ, c t₁ ≠ c t₂) ∧
        ∀ t : ℝ, HasDerivAt c (F (c t)) t) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsPeriodicODESol`. -/
@[simp, grind =]
theorem isPeriodicODESol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E} :
    IsPeriodicODESol F T c ↔
      0 < T ∧ Function.Periodic c T ∧ (∃ t₁ t₂ : ℝ, c t₁ ≠ c t₂) ∧
        ∀ t : ℝ, HasDerivAt c (F (c t)) t := Iff.rfl

/-- Every periodic ODE solution is continuous on `ℝ`. -/
theorem IsPeriodicODESol.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E} (hc : IsPeriodicODESol F T c) : Continuous c :=
  continuous_iff_continuousAt.mpr fun t ↦ (hc.2.2.2 t).continuousAt

/-- Every periodic ODE solution restricts to a global forward ODE solution on `[0, ∞)` in
`Set.univ` starting at `c 0`. -/
theorem IsPeriodicODESol.isGlobalForwardODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E} (hc : IsPeriodicODESol F T c) :
    IsGlobalForwardODESol F univ (c 0) c :=
  isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ (hc.2.2.2 t).hasDerivWithinAt⟩

/-- A subset `γ : Set E` is a **non-constant periodic orbit** of `F : E → E` if `γ` is the range of
a non-constant `T`-periodic ODE solution `c` of `F` for some `T > 0`. -/
def IsNonconstPeriodicOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) : Prop :=
  ∃ T : ℝ, ∃ c : ℝ → E, IsPeriodicODESol F T c ∧ range c = γ

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsNonconstPeriodicOrbit`. -/
theorem isNonconstPeriodicOrbit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) :
    IsNonconstPeriodicOrbit F γ =
      (∃ T : ℝ, ∃ c : ℝ → E, IsPeriodicODESol F T c ∧ range c = γ) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsNonconstPeriodicOrbit`. -/
@[simp, grind =]
theorem isNonconstPeriodicOrbit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : Set E} :
    IsNonconstPeriodicOrbit F γ ↔
      ∃ T : ℝ, ∃ c : ℝ → E, IsPeriodicODESol F T c ∧ range c = γ := Iff.rfl

/-- Every non-constant periodic orbit is nonempty. -/
theorem IsNonconstPeriodicOrbit.nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : Set E} (hγ : IsNonconstPeriodicOrbit F γ) : γ.Nonempty := by
  obtain ⟨_, c, _, rfl⟩ := hγ
  exact range_nonempty c

/-- The **Markus–Yamabe global stability property** in dimension `n`: every `C¹` Hurwitz vector
field `F` on `EuclideanSpace ℝ (Fin n)` with `F 0 = 0` has global forward solutions from every
initial condition and `0` is globally asymptotically stable in `Set.univ`. -/
def MarkusYamabeProperty (n : ℕ) : Prop :=
  ∀ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 F → F 0 = 0 → IsHurwitzVectorField F →
      (∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol F univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn F univ 0

/-- Definitional unfolding of `Papers.arxiv_2610_09176.MarkusYamabeProperty`. -/
theorem markusYamabeProperty_def (n : ℕ) :
    MarkusYamabeProperty n =
      (∀ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ 1 F → F 0 = 0 → IsHurwitzVectorField F →
          (∀ x₀ : EuclideanSpace ℝ (Fin n),
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol F univ x₀ x) ∧
          IsGloballyAsymptoticallyStableIn F univ 0) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.MarkusYamabeProperty`. -/
@[simp, grind =]
theorem markusYamabeProperty_iff {n : ℕ} :
    MarkusYamabeProperty n ↔
      ∀ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiff ℝ 1 F → F 0 = 0 → IsHurwitzVectorField F →
          (∀ x₀ : EuclideanSpace ℝ (Fin n),
            ∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsGlobalForwardODESol F univ x₀ x) ∧
          IsGloballyAsymptoticallyStableIn F univ 0 := Iff.rfl

/-- The Markus–Yamabe global stability property holds unconditionally in dimension `1`. -/
theorem markusYamabeProperty_one : MarkusYamabeProperty 1 := by
  intro F hF h0 hhurw
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  exact markus_yamabe_finrank_one hdim hF h0 (isHurwitzVectorField_iff.mp hhurw)

/-- **Gasull's three-dimensional smooth Hurwitz periodic-orbit problem**: existence of a `C^∞`
Hurwitz vector field `F` on `EuclideanSpace ℝ (Fin 3)` fixing the origin and admitting a
non-constant periodic orbit. -/
def GasullProblem19 : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContDiff ℝ ⊤ F ∧ F 0 = 0 ∧ IsHurwitzVectorField F ∧
      ∃ γ : Set (EuclideanSpace ℝ (Fin 3)), IsNonconstPeriodicOrbit F γ

/-- Definitional unfolding of `Papers.arxiv_2610_09176.GasullProblem19`. -/
theorem gasullProblem19_def :
    GasullProblem19 =
      (∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ⊤ F ∧ F 0 = 0 ∧ IsHurwitzVectorField F ∧
          ∃ γ : Set (EuclideanSpace ℝ (Fin 3)), IsNonconstPeriodicOrbit F γ) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.GasullProblem19`. -/
@[simp, grind =]
theorem gasullProblem19_iff :
    GasullProblem19 ↔
      ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContDiff ℝ ⊤ F ∧ F 0 = 0 ∧ IsHurwitzVectorField F ∧
          ∃ γ : Set (EuclideanSpace ℝ (Fin 3)), IsNonconstPeriodicOrbit F γ := Iff.rfl

/-- **Meisters's three-dimensional polynomial Hurwitz periodic-orbit problem**: existence of a
polynomial Hurwitz vector field `F` on `EuclideanSpace ℝ (Fin 3)` fixing the origin and admitting a
non-constant periodic orbit. -/
def MeistersPolynomialPeriodicProblem3D : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    IsPolynomialVectorField F ∧ F 0 = 0 ∧ IsHurwitzVectorField F ∧
      ∃ γ : Set (EuclideanSpace ℝ (Fin 3)), IsNonconstPeriodicOrbit F γ

/-- Definitional unfolding of `Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D`. -/
theorem meistersPolynomialPeriodicProblem3D_def :
    MeistersPolynomialPeriodicProblem3D =
      (∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPolynomialVectorField F ∧ F 0 = 0 ∧ IsHurwitzVectorField F ∧
          ∃ γ : Set (EuclideanSpace ℝ (Fin 3)), IsNonconstPeriodicOrbit F γ) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D`. -/
@[simp, grind =]
theorem meistersPolynomialPeriodicProblem3D_iff :
    MeistersPolynomialPeriodicProblem3D ↔
      ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPolynomialVectorField F ∧ F 0 = 0 ∧ IsHurwitzVectorField F ∧
          ∃ γ : Set (EuclideanSpace ℝ (Fin 3)), IsNonconstPeriodicOrbit F γ := Iff.rfl

/-- An affirmative solution to `Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D`
immediately resolves
`Papers.arxiv_2610_09176.GasullProblem19`, since every polynomial vector field is `C^∞`. -/
theorem MeistersPolynomialPeriodicProblem3D.gasullProblem19
    (h : MeistersPolynomialPeriodicProblem3D) : GasullProblem19 := by
  obtain ⟨F, hpoly, h0, hhurw, hper⟩ := h
  exact ⟨F, hpoly.contDiff, h0, hhurw, hper⟩

/-- Any autonomous vector field `F : E → E` on a real normed space that admits a non-constant
periodic orbit has no globally asymptotically stable equilibrium in `Set.univ`. -/
theorem not_isGloballyAsymptoticallyStableIn_univ_of_isNonconstPeriodicOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {γ : Set E}
    (hγ : IsNonconstPeriodicOrbit F γ) (x_star : E) :
    ¬ IsGloballyAsymptoticallyStableIn F univ x_star := by
  obtain ⟨T, c, hc, _⟩ := hγ
  intro hgas
  have hc_tend : Tendsto c atTop (𝓝 x_star) :=
    (isGloballyAsymptoticallyStableIn_iff.mp hgas).2.2 c hc.isGlobalForwardODESol (mem_univ _)
  have hc_const : ∀ s : ℝ, c s = x_star := fun s ↦ by
    have hseq : Tendsto (fun n : ℕ ↦ s + (n : ℝ) * T) atTop atTop :=
      tendsto_atTop_add_const_left atTop s (tendsto_natCast_atTop_atTop.atTop_mul_const hc.1)
    have hlim : Tendsto (fun _ : ℕ ↦ c s) atTop (𝓝 x_star) :=
      (hc_tend.comp hseq).congr fun n ↦ hc.2.1.nat_mul n s
    exact tendsto_const_nhds_iff.mp hlim
  obtain ⟨t₁, t₂, hne⟩ := hc.2.2.1
  exact hne ((hc_const t₁).trans (hc_const t₂).symm)

end VectorFieldPredicates

/-! ### 2. Minimal-Period Trajectories, Floquet Monodromy, Hyperbolicity, and Orbital Stability -/

section PeriodicOrbitsAndMonodromy

private theorem forall_eq_of_periodic_of_nonneg
    {α : Type*} {c : ℝ → α} {T : ℝ} {x₀ : α}
    (hT : 0 < T) (hper : Function.Periodic c T) (hnonneg : ∀ u : ℝ, 0 ≤ u → c u = x₀)
    (t : ℝ) : c t = x₀ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-t / T)
  have hu : 0 ≤ t + (k : ℝ) * T := by
    have hmul : -t < (k : ℝ) * T := (div_lt_iff₀ hT).mp hk
    linarith
  exact (hper.nat_mul k t).symm.trans (hnonneg (t + (k : ℝ) * T) hu)

/-- Along any non-constant periodic ODE solution `c` of a `C¹` autonomous vector field `F : E → E`,
the velocity `F (c t)` is nonzero at every time `t : ℝ`. -/
theorem IsPeriodicODESol.apply_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E} (hF : ContDiff ℝ 1 F) (hc : IsPeriodicODESol F T c)
    (t₀ : ℝ) : F (c t₀) ≠ 0 := by
  intro hFt₀
  let d : ℝ → E := fun s ↦ c (s + t₀)
  have hd_per : Function.Periodic d T := fun s ↦ by
    dsimp only [d]
    rw [show s + T + t₀ = (s + t₀) + T by ring, hc.2.1 (s + t₀)]
  have hd_eq_nonneg : EqOn d (fun _ ↦ d 0) (Ici 0) :=
    eqOn_Ici_of_contDiffOn_open isOpen_univ hF.contDiffOn
      (fun s _ ↦ ⟨mem_univ _, ((hc.2.2.2 (s + t₀)).comp_add_const s t₀).hasDerivWithinAt⟩)
      (fun s _ ↦ ⟨mem_univ _, by
        have hd0 : F (d 0) = 0 := by simpa only [d, zero_add] using hFt₀
        rw [hd0]
        exact (hasDerivAt_const s (d 0)).hasDerivWithinAt⟩)
      rfl
  have hd_const : ∀ s : ℝ, d s = d 0 :=
    forall_eq_of_periodic_of_nonneg hc.1 hd_per (fun u hu ↦ hd_eq_nonneg hu)
  have hc_const : ∀ t : ℝ, c t = d 0 := fun t ↦ by
    simpa only [d, sub_add_cancel] using hd_const (t - t₀)
  obtain ⟨t₁, t₂, hne⟩ := hc.2.2.1
  exact hne ((hc_const t₁).trans (hc_const t₂).symm)

/-- A curve `c : ℝ → E` is a **minimal-period `T`-periodic ODE solution** of `F : E → E` if
`0 < T`, `c` has period `T`, `c` has no strictly smaller positive period `S ∈ (0, T)`, and
`c'(t) = F (c t)` for all `t : ℝ`. -/
def IsMinimalPeriodicODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (T : ℝ) (c : ℝ → E) : Prop :=
  0 < T ∧ Function.Periodic c T ∧ (∀ S ∈ Ioo 0 T, ¬ Function.Periodic c S) ∧
    ∀ t : ℝ, HasDerivAt c (F (c t)) t

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsMinimalPeriodicODESol`. -/
theorem isMinimalPeriodicODESol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (T : ℝ) (c : ℝ → E) :
    IsMinimalPeriodicODESol F T c =
      (0 < T ∧ Function.Periodic c T ∧ (∀ S ∈ Ioo 0 T, ¬ Function.Periodic c S) ∧
        ∀ t : ℝ, HasDerivAt c (F (c t)) t) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsMinimalPeriodicODESol`. -/
@[simp, grind =]
theorem isMinimalPeriodicODESol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E} :
    IsMinimalPeriodicODESol F T c ↔
      0 < T ∧ Function.Periodic c T ∧ (∀ S ∈ Ioo 0 T, ¬ Function.Periodic c S) ∧
        ∀ t : ℝ, HasDerivAt c (F (c t)) t := Iff.rfl

/-- Every minimal-period periodic ODE solution is a non-constant periodic ODE solution. -/
theorem IsMinimalPeriodicODESol.isPeriodicODESol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E} (hc : IsMinimalPeriodicODESol F T c) :
    IsPeriodicODESol F T c := by
  refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2⟩
  by_contra hconst
  push Not at hconst
  exact hc.2.2.1 (T / 2) ⟨half_pos hc.1, half_lt_self hc.1⟩ fun t ↦ hconst (t + T / 2) t

/-- **Minimal-period extraction and simple-closedness**: on any real normed space `E`, every
non-constant `T`-periodic ODE solution `c` of a `C¹` autonomous vector field `F : E → E` admits a
minimal positive period `τ ∈ (0, T]` such that `IsMinimalPeriodicODESol F τ c` and `c` is injective
on `[0, τ)`. -/
theorem exists_isMinimalPeriodicODESol_and_injOn_Ico
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {c : ℝ → E}
    (hF : ContDiff ℝ 1 F) (hc : IsPeriodicODESol F T c) :
    ∃ τ ∈ Ioc 0 T, IsMinimalPeriodicODESol F τ c ∧ InjOn c (Ico 0 τ) := by
  let P : Set ℝ := {S : ℝ | 0 < S ∧ Function.Periodic c S}
  have hP_ne : P.Nonempty := ⟨T, hc.1, hc.2.1⟩
  have hP_bdd : BddBelow P := ⟨0, fun _ hS ↦ hS.1.le⟩
  let τ : ℝ := sInf P
  have hτ_le : τ ≤ T := csInf_le hP_bdd ⟨hc.1, hc.2.1⟩
  have hτ_nonneg : 0 ≤ τ := le_csInf hP_ne fun _ hS ↦ hS.1.le
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne hτ_nonneg fun h0 ↦ ?_
    have hFc0 : F (c 0) ≠ 0 := hc.apply_ne_zero hF 0
    have hhalf : 0 < ‖F (c 0)‖ / 2 := half_pos (norm_pos_iff.mpr hFc0)
    have hlittle := (hasDerivAt_iff_isLittleO.mp (hc.2.2.2 0)).bound hhalf
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlittle
    obtain ⟨s, hsP, hs_lt⟩ := (csInf_lt_iff hP_bdd hP_ne).mp (by simpa only [τ, ← h0] using hδ)
    have hs_mem : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsP.1]
      exact hs_lt
    have hbound := hball s hs_mem
    have hcs : c s = c 0 := by simpa only [zero_add] using hsP.2 0
    rw [hcs, sub_self, sub_zero, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hsP.1.le] at hbound
    have hnorm_pos : 0 < ‖F (c 0)‖ := norm_pos_iff.mpr hFc0
    nlinarith [hsP.1]
  have hper_τ : Function.Periodic c τ := fun t ↦ by
    have hclosed : IsClosed {s : ℝ | c (t + s) = c t} :=
      isClosed_eq (hc.continuous.comp (continuous_const.add continuous_id)) continuous_const
    exact closure_minimal (s := P) (fun s hs ↦ hs.2 t) hclosed (csInf_mem_closure hP_ne hP_bdd)
  have hmin : ∀ S ∈ Ioo 0 τ, ¬ Function.Periodic c S := fun S hS hperS ↦
    hS.2.not_ge (csInf_le hP_bdd ⟨hS.1, hperS⟩)
  have hshift_per : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Ico 0 τ → t₂ ∈ Ico 0 τ → t₁ < t₂ → c t₁ = c t₂ → False := by
    intro t₁ t₂ ht₁ ht₂ hlt hc_eq
    let S : ℝ := t₂ - t₁
    have hS : S ∈ Ioo 0 τ := ⟨sub_pos.mpr hlt, by linarith [ht₁.1, ht₂.2]⟩
    have heq_Ici : EqOn (fun u ↦ c (u + t₂)) (fun u ↦ c (u + t₁)) (Ici 0) :=
      eqOn_Ici_of_contDiffOn_open isOpen_univ hF.contDiffOn
        (fun u _ ↦ ⟨mem_univ _, ((hc.2.2.2 (u + t₂)).comp_add_const u t₂).hasDerivWithinAt⟩)
        (fun u _ ↦ ⟨mem_univ _, ((hc.2.2.2 (u + t₁)).comp_add_const u t₁).hasDerivWithinAt⟩)
        (by simpa only [zero_add] using hc_eq.symm)
    refine hmin S hS fun t ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((t₁ - t) / τ)
    have hu : 0 ≤ t + (k : ℝ) * τ - t₁ := by
      have hmul : t₁ - t < (k : ℝ) * τ := (div_lt_iff₀ hτ_pos).mp hk
      linarith
    have heq_u : c (t + (k : ℝ) * τ - t₁ + t₂) = c (t + (k : ℝ) * τ - t₁ + t₁) := heq_Ici hu
    have harg₂ : t + (k : ℝ) * τ - t₁ + t₂ = (t + S) + (k : ℝ) * τ := by dsimp [S]; ring
    have harg₁ : t + (k : ℝ) * τ - t₁ + t₁ = t + (k : ℝ) * τ := by ring
    rw [harg₂, harg₁, hper_τ.nat_mul k (t + S), hper_τ.nat_mul k t] at heq_u
    exact heq_u
  refine ⟨τ, ⟨hτ_pos, hτ_le⟩, ⟨hτ_pos, hper_τ, hmin, hc.2.2.2⟩, fun t₁ ht₁ t₂ ht₂ hc_eq ↦ ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim (hshift_per ht₁ ht₂ hlt hc_eq)
  · rfl
  · exact False.elim (hshift_per ht₂ ht₁ hgt hc_eq.symm)

/-- The **Floquet monodromy operator** of the linearized variational equation
`w'(t) = fderiv ℝ F (c t) (w t)` along a curve `c : ℝ → E` over period `T`, anchored at `t₀ = 0`.
-/
noncomputable def monodromyCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (c : ℝ → E) (T : ℝ) : E →L[ℝ] E :=
  TauCeti.monodromyOp (fun t ↦ fderiv ℝ F (c t)) T 0

/-- Definitional unfolding of `Papers.arxiv_2610_09176.monodromyCLM` in terms of
`TauCeti.monodromyOp`. -/
theorem monodromyCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (c : ℝ → E) (T : ℝ) :
    monodromyCLM F c T = TauCeti.monodromyOp (fun t ↦ fderiv ℝ F (c t)) T 0 := rfl

/-- Reduction of `Papers.arxiv_2610_09176.monodromyCLM` to the left Dyson propagator
`TauCeti.dysonSeriesLeft`. -/
@[simp, grind =]
theorem monodromyCLM_eq_dysonSeriesLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (c : ℝ → E) (T : ℝ) :
    monodromyCLM F c T = TauCeti.dysonSeriesLeft (fun t ↦ fderiv ℝ F (c t)) T := by
  rw [monodromyCLM_def, TauCeti.monodromyOp_zero_right]

/-- Along any `T`-periodic ODE solution `c` of a `C¹` autonomous vector field `F : E → E` on a real
Banach space, the initial velocity `F (c 0)` is fixed by `Papers.arxiv_2610_09176.monodromyCLM F c
T` (trivial Floquet
multiplier `1`). -/
theorem IsPeriodicODESol.monodromyCLM_apply_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {T : ℝ} {c : ℝ → E} (hF : ContDiff ℝ 1 F) (hc : IsPeriodicODESol F T c) :
    monodromyCLM F c T (F (c 0)) = F (c 0) := by
  have hM_cont : Continuous fun t ↦ fderiv ℝ F (c t) :=
    (hF.continuous_fderiv one_ne_zero).comp hc.continuous
  have hv_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ F (c s))
      (fderiv ℝ F (c t) (F (c t))) t := fun t ↦
    ((hF.differentiable one_ne_zero (c t)).hasFDerivAt.comp_hasDerivAt t (hc.2.2.2 t))
  have hvT := TauCeti.eq_dysonSeriesLeft_apply hM_cont hv_deriv T
  have hcT : c T = c 0 := by simpa only [zero_add] using hc.2.1 0
  rw [monodromyCLM_eq_dysonSeriesLeft, ← hvT, hcT]

/-- A subset `γ : Set E` is a **hyperbolic `T`-periodic orbit** of `F : E → E` on a
finite-dimensional real normed space if `F` is `C¹` and `γ` is parametrized by a minimal-period
`T`-periodic solution `c` whose Floquet monodromy operator has `1` as an algebraic-multiplicity-one
characteristic root and no other complex characteristic root on the unit circle. -/
def IsHyperbolicPeriodicOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (T : ℝ) (γ : Set E) : Prop :=
  ContDiff ℝ 1 F ∧ ∃ c : ℝ → E, IsMinimalPeriodicODESol F T c ∧ range c = γ ∧
    ((monodromyCLM F c T : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1 ∧
    ∀ μ : ℂ, Polynomial.aeval μ (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 →
      μ ≠ 1 → ‖μ‖ ≠ 1

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsHyperbolicPeriodicOrbit`. -/
theorem isHyperbolicPeriodicOrbit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (T : ℝ) (γ : Set E) :
    IsHyperbolicPeriodicOrbit F T γ =
      (ContDiff ℝ 1 F ∧ ∃ c : ℝ → E, IsMinimalPeriodicODESol F T c ∧ range c = γ ∧
        ((monodromyCLM F c T : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1 ∧
        ∀ μ : ℂ, Polynomial.aeval μ (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 →
          μ ≠ 1 → ‖μ‖ ≠ 1) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsHyperbolicPeriodicOrbit`. -/
@[simp, grind =]
theorem isHyperbolicPeriodicOrbit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {T : ℝ} {γ : Set E} :
    IsHyperbolicPeriodicOrbit F T γ ↔
      ContDiff ℝ 1 F ∧ ∃ c : ℝ → E, IsMinimalPeriodicODESol F T c ∧ range c = γ ∧
        ((monodromyCLM F c T : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1 ∧
        ∀ μ : ℂ, Polynomial.aeval μ (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 →
          μ ≠ 1 → ‖μ‖ ≠ 1 := Iff.rfl

/-- Every hyperbolic periodic orbit is a non-constant periodic orbit. -/
theorem IsHyperbolicPeriodicOrbit.isNonconstPeriodicOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {T : ℝ} {γ : Set E} (h : IsHyperbolicPeriodicOrbit F T γ) :
    IsNonconstPeriodicOrbit F γ := by
  obtain ⟨_, c, hc, hrange, _, _⟩ := h
  exact ⟨T, c, hc.isPeriodicODESol, hrange⟩

/-- A subset `γ : Set E` is a **saddle `T`-periodic orbit** of `F : E → E` on a finite-dimensional
real normed space if it is a hyperbolic `T`-periodic orbit admitting both a strictly contracting
Floquet multiplier (`‖μs‖ < 1`) and a strictly expanding Floquet multiplier (`1 < ‖μu‖`). -/
def IsSaddlePeriodicOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (T : ℝ) (γ : Set E) : Prop :=
  IsHyperbolicPeriodicOrbit F T γ ∧ ∃ c : ℝ → E,
    IsMinimalPeriodicODESol F T c ∧ range c = γ ∧
      (∃ μs : ℂ, Polynomial.aeval μs (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 ∧
        ‖μs‖ < 1) ∧
      (∃ μu : ℂ, Polynomial.aeval μu (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 ∧
        1 < ‖μu‖)

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsSaddlePeriodicOrbit`. -/
theorem isSaddlePeriodicOrbit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (T : ℝ) (γ : Set E) :
    IsSaddlePeriodicOrbit F T γ =
      (IsHyperbolicPeriodicOrbit F T γ ∧ ∃ c : ℝ → E,
        IsMinimalPeriodicODESol F T c ∧ range c = γ ∧
          (∃ μs : ℂ, Polynomial.aeval μs (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 ∧
            ‖μs‖ < 1) ∧
          (∃ μu : ℂ, Polynomial.aeval μu (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 ∧
            1 < ‖μu‖)) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsSaddlePeriodicOrbit`. -/
@[simp, grind =]
theorem isSaddlePeriodicOrbit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {T : ℝ} {γ : Set E} :
    IsSaddlePeriodicOrbit F T γ ↔
      IsHyperbolicPeriodicOrbit F T γ ∧ ∃ c : ℝ → E,
        IsMinimalPeriodicODESol F T c ∧ range c = γ ∧
          (∃ μs : ℂ, Polynomial.aeval μs (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 ∧
            ‖μs‖ < 1) ∧
          (∃ μu : ℂ, Polynomial.aeval μu (monodromyCLM F c T : E →ₗ[ℝ] E).charpoly = 0 ∧
            1 < ‖μu‖) := Iff.rfl

/-- Every saddle periodic orbit is hyperbolic. -/
theorem IsSaddlePeriodicOrbit.isHyperbolicPeriodicOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {T : ℝ} {γ : Set E} (h : IsSaddlePeriodicOrbit F T γ) :
    IsHyperbolicPeriodicOrbit F T γ := h.1

/-- A non-constant periodic orbit `γ` of `F : E → E` is **orbitally Lyapunov stable** if for every
`ε > 0` there exists `δ > 0` such that every local forward ODE solution starting within infimum
distance `δ` of `γ` remains within infimum distance `ε` of `γ` on `[0, τ]`. -/
def IsOrbitallyLyapunovStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) : Prop :=
  IsNonconstPeriodicOrbit F γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ τ ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol F univ (x 0) τ x → infDist (x 0) γ < δ →
      ∀ t ∈ Icc 0 τ, infDist (x t) γ < ε

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsOrbitallyLyapunovStable`. -/
theorem isOrbitallyLyapunovStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) :
    IsOrbitallyLyapunovStable F γ =
      (IsNonconstPeriodicOrbit F γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ τ ≥ 0, ∀ x : ℝ → E,
        IsLocalForwardODESol F univ (x 0) τ x → infDist (x 0) γ < δ →
          ∀ t ∈ Icc 0 τ, infDist (x t) γ < ε) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsOrbitallyLyapunovStable`. -/
@[simp, grind =]
theorem isOrbitallyLyapunovStable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : Set E} :
    IsOrbitallyLyapunovStable F γ ↔
      IsNonconstPeriodicOrbit F γ ∧ ∀ ε > 0, ∃ δ > 0, ∀ τ ≥ 0, ∀ x : ℝ → E,
        IsLocalForwardODESol F univ (x 0) τ x → infDist (x 0) γ < δ →
          ∀ t ∈ Icc 0 τ, infDist (x t) γ < ε := Iff.rfl

/-- A non-constant periodic orbit `γ` of `F : E → E` is **locally asymptotically stable**
(orbitally attracting) if it is orbitally Lyapunov stable and there exists a tubular neighborhood
`{x₀ | infDist x₀ γ < δ}` (`δ > 0`) on which global forward ODE solutions exist and satisfy
`infDist (x t) γ → 0` as `t → +∞`. -/
def IsLocallyAsymptoticallyStableOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) : Prop :=
  IsOrbitallyLyapunovStable F γ ∧ ∃ δ > 0,
    (∀ x₀ : E, infDist x₀ γ < δ → ∃ x : ℝ → E, IsGlobalForwardODESol F univ x₀ x) ∧
    ∀ x : ℝ → E, IsGlobalForwardODESol F univ (x 0) x → infDist (x 0) γ < δ →
      Tendsto (fun t ↦ infDist (x t) γ) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsLocallyAsymptoticallyStableOrbit`. -/
theorem isLocallyAsymptoticallyStableOrbit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) :
    IsLocallyAsymptoticallyStableOrbit F γ =
      (IsOrbitallyLyapunovStable F γ ∧ ∃ δ > 0,
        (∀ x₀ : E, infDist x₀ γ < δ → ∃ x : ℝ → E, IsGlobalForwardODESol F univ x₀ x) ∧
        ∀ x : ℝ → E, IsGlobalForwardODESol F univ (x 0) x → infDist (x 0) γ < δ →
          Tendsto (fun t ↦ infDist (x t) γ) atTop (𝓝 0)) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsLocallyAsymptoticallyStableOrbit`. -/
@[simp, grind =]
theorem isLocallyAsymptoticallyStableOrbit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : Set E} :
    IsLocallyAsymptoticallyStableOrbit F γ ↔
      IsOrbitallyLyapunovStable F γ ∧ ∃ δ > 0,
        (∀ x₀ : E, infDist x₀ γ < δ → ∃ x : ℝ → E, IsGlobalForwardODESol F univ x₀ x) ∧
        ∀ x : ℝ → E, IsGlobalForwardODESol F univ (x 0) x → infDist (x 0) γ < δ →
          Tendsto (fun t ↦ infDist (x t) γ) atTop (𝓝 0) := Iff.rfl

/-- Every locally asymptotically stable periodic orbit is orbitally Lyapunov stable. -/
theorem IsLocallyAsymptoticallyStableOrbit.isOrbitallyLyapunovStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : Set E} (h : IsLocallyAsymptoticallyStableOrbit F γ) :
    IsOrbitallyLyapunovStable F γ := h.1

/-- A non-constant periodic orbit `γ` of `F : E → E` is an **isolated periodic orbit** (limit cycle)
if there exists `δ > 0` such that no other non-constant periodic orbit `Γ` of `F` contains a point
within infimum distance `δ` of `γ`. -/
def IsIsolatedPeriodicOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) : Prop :=
  IsNonconstPeriodicOrbit F γ ∧ ∃ δ > 0, ∀ Γ : Set E,
    IsNonconstPeriodicOrbit F Γ → (∃ p ∈ Γ, infDist p γ < δ) → Γ = γ

/-- Definitional unfolding of `Papers.arxiv_2610_09176.IsIsolatedPeriodicOrbit`. -/
theorem isIsolatedPeriodicOrbit_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (γ : Set E) :
    IsIsolatedPeriodicOrbit F γ =
      (IsNonconstPeriodicOrbit F γ ∧ ∃ δ > 0, ∀ Γ : Set E,
        IsNonconstPeriodicOrbit F Γ → (∃ p ∈ Γ, infDist p γ < δ) → Γ = γ) := rfl

/-- Characterization of `Papers.arxiv_2610_09176.IsIsolatedPeriodicOrbit`. -/
@[simp, grind =]
theorem isIsolatedPeriodicOrbit_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : Set E} :
    IsIsolatedPeriodicOrbit F γ ↔
      IsNonconstPeriodicOrbit F γ ∧ ∃ δ > 0, ∀ Γ : Set E,
        IsNonconstPeriodicOrbit F Γ → (∃ p ∈ Γ, infDist p γ < δ) → Γ = γ := Iff.rfl

end PeriodicOrbitsAndMonodromy

/-! ### 3. Rotating-Frame Dyson Monodromy & `2 × 2` Matrix Exponential Eigenvalue Theorems -/

section RotatingFrameDyson

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Rotating-frame left Dyson propagator formula**: in any complete real normed algebra `B`, if a
path `R : ℝ → B` with continuous left inverse `Rinv : ℝ → B` satisfies `R 0 = 1`,
`Rinv t * R t = 1`, `Commute J (R t)`, and `R'(t) = J * R t` for all `t : ℝ`, then the left Dyson
propagator of `s ↦ R s * A * Rinv s` equals `R t * exp (t • (A - J))` at every `t : ℝ`. -/
theorem dysonSeriesLeft_conj_of_hasDerivAt
    {R Rinv : ℝ → B} {A J : B}
    (hRinv_cont : Continuous Rinv) (hR0 : R 0 = 1)
    (hRinv_mul : ∀ t : ℝ, Rinv t * R t = 1)
    (hcomm : ∀ t : ℝ, Commute J (R t))
    (hR_deriv : ∀ t : ℝ, HasDerivAt R (J * R t) t) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ R s * A * Rinv s) t =
      R t * NormedSpace.exp (t • (A - J)) := by
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun s ↦ (hR_deriv s).continuousAt
  have hp_cont : Continuous fun s ↦ R s * A * Rinv s :=
    (hR_cont.mul continuous_const).mul hRinv_cont
  have hf_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ R u * NormedSpace.exp (u • (A - J)))
      ((R s * A * Rinv s) * (R s * NormedSpace.exp (s • (A - J)))) s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (A - J)))
        ((A - J) * NormedSpace.exp (s • (A - J))) s :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A - J) s
    refine ((hR_deriv s).mul hexp).congr_deriv ?_
    rw [(hcomm s).eq]
    have hcancel : (R s * A * Rinv s) * (R s * NormedSpace.exp (s • (A - J))) =
        R s * A * (Rinv s * R s) * NormedSpace.exp (s • (A - J)) := by noncomm_ring
    rw [hcancel, hRinv_mul s, mul_one]
    noncomm_ring
  have heq := TauCeti.eq_dysonSeriesLeft_mul hp_cont hf_deriv t
  simpa only [hR0, zero_smul, NormedSpace.exp_zero, mul_one] using heq.symm

/-- When `R` is `T`-periodic with two-sided continuous inverse `Rinv`, `R 0 = 1`,
`Commute J (R t)`, and `R'(t) = J * R t`, the pair `(R, A - J)` forms an explicit Floquet
representation of period `T` for `s ↦ R s * A * Rinv s`. -/
theorem isFloquetRepresentation_conj_of_hasDerivAt
    {R Rinv : ℝ → B} {A J : B} {T : ℝ}
    (hper : Function.Periodic R T) (hRinv_cont : Continuous Rinv) (hR0 : R 0 = 1)
    (hR_mul : ∀ t : ℝ, R t * Rinv t = 1) (hRinv_mul : ∀ t : ℝ, Rinv t * R t = 1)
    (hcomm : ∀ t : ℝ, Commute J (R t))
    (hR_deriv : ∀ t : ℝ, HasDerivAt R (J * R t) t) :
    TauCeti.IsFloquetRepresentation (fun s ↦ R s * A * Rinv s) T R (A - J) :=
  TauCeti.isFloquetRepresentation_iff.mpr
    ⟨hper, fun t ↦ ⟨⟨R t, Rinv t, hR_mul t, hRinv_mul t⟩, rfl⟩,
      dysonSeriesLeft_conj_of_hasDerivAt hRinv_cont hR0 hRinv_mul hcomm hR_deriv⟩

/-- At any period `T` where `R T = 1`, the rotating-frame left Dyson propagator evaluates directly
to `exp (T • (A - J))`. -/
theorem dysonSeriesLeft_conj_eq_exp_of_apply_eq_one
    {R Rinv : ℝ → B} {A J : B} {T : ℝ}
    (hRinv_cont : Continuous Rinv) (hR0 : R 0 = 1) (hRT : R T = 1)
    (hRinv_mul : ∀ t : ℝ, Rinv t * R t = 1)
    (hcomm : ∀ t : ℝ, Commute J (R t))
    (hR_deriv : ∀ t : ℝ, HasDerivAt R (J * R t) t) :
    TauCeti.dysonSeriesLeft (fun s ↦ R s * A * Rinv s) T =
      NormedSpace.exp (T • (A - J)) := by
  rw [dysonSeriesLeft_conj_of_hasDerivAt hRinv_cont hR0 hRinv_mul hcomm hR_deriv T, hRT, one_mul]

end RotatingFrameDyson

section PlanarMatrixExponential

private lemma map_algebraMap_exp_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    (NormedSpace.exp B).map (algebraMap ℝ ℂ) = NormedSpace.exp (B.map (algebraMap ℝ ℂ)) := by
  ext i j
  have hreal := Matrix.exp_series_hasSum_exp_apply B i j
  have hpush := hreal.map (algebraMap ℝ ℂ).toAddMonoidHom Complex.continuous_ofReal
  have hcongr : ((algebraMap ℝ ℂ).toAddMonoidHom ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (B ^ k) i j) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((B.map (algebraMap ℝ ℂ)) ^ k) i j := by
    funext k
    change algebraMap ℝ ℂ ((k.factorial⁻¹ : ℚ) • (B ^ k) i j) =
      (k.factorial⁻¹ : ℚ) • ((B.map (algebraMap ℝ ℂ)) ^ k) i j
    rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast, ← Matrix.map_pow, Matrix.map_apply]
  rw [hcongr] at hpush
  exact hpush.unique (Matrix.exp_series_hasSum_exp_apply (B.map (algebraMap ℝ ℂ)) i j)

private lemma charpoly_exp_of_upperTriangular_fin_two
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU10 : U 1 0 = 0) :
    (NormedSpace.exp U).charpoly =
      (X - C (Complex.exp (U 0 0))) * (X - C (Complex.exp (U 1 1))) := by
  have hU : U.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hexp10 : NormedSpace.exp U 1 0 = 0 := hU.exp (by decide : (0 : Fin 2) < 1)
  have hexp00 : NormedSpace.exp U 0 0 = Complex.exp (U 0 0) := by
    rw [hU.exp_apply_diag, Complex.exp_eq_exp_ℂ]
  have hexp11 : NormedSpace.exp U 1 1 = Complex.exp (U 1 1) := by
    rw [hU.exp_apply_diag, Complex.exp_eq_exp_ℂ]
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hexp00, hexp11, hexp10]
  simp only [mul_zero, sub_zero, map_add, map_mul]
  ring

private lemma charpoly_exp_fin_two_complex (M : Matrix (Fin 2) (Fin 2) ℂ) {w₁ w₂ : ℂ}
    (hM : M.charpoly = (X - C w₁) * (X - C w₂)) :
    (NormedSpace.exp M).charpoly =
      (X - C (Complex.exp w₁)) * (X - C (Complex.exp w₂)) := by
  have hdet : M.det = w₁ * w₂ := by
    have h0 := congrArg (Polynomial.eval 0) hM
    rw [Matrix.charpoly_fin_two] at h0
    simpa only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, zero_pow two_ne_zero,
      mul_zero, sub_zero, zero_add, zero_sub, neg_mul_neg] using h0
  have htr : M.trace = w₁ + w₂ := by
    have h1 := congrArg (Polynomial.eval 1) hM
    rw [Matrix.charpoly_fin_two, hdet] at h1
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, one_pow, mul_one] at h1
    linear_combination -h1
  have hroot₁ : (M 0 0 - w₁) * (M 1 1 - w₁) - M 0 1 * M 1 0 = 0 := by
    have hw := congrArg (Polynomial.eval w₁) hM
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at hw
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, sub_self, zero_mul] at hw
    linear_combination hw
  by_cases hb : M 0 1 = 0
  · have hprod : (M 0 0 - w₁) * (M 1 1 - w₁) = 0 := by
      simpa only [hb, zero_mul, sub_zero] using hroot₁
    have hsum : M 0 0 + M 1 1 = w₁ + w₂ := by rwa [Matrix.trace_fin_two] at htr
    have hMT : (NormedSpace.exp M).charpoly =
        (X - C (Complex.exp (M 0 0))) * (X - C (Complex.exp (M 1 1))) := by
      rw [← Matrix.charpoly_transpose, ← Matrix.exp_transpose]
      simpa only [Matrix.transpose_apply] using
        charpoly_exp_of_upperTriangular_fin_two Mᵀ (by simp [hb])
    rcases mul_eq_zero.mp hprod with h00 | h11
    · have hw₁ : M 0 0 = w₁ := sub_eq_zero.mp h00
      have hw₂ : M 1 1 = w₂ := by linear_combination hsum - hw₁
      rw [hMT, hw₁, hw₂]
    · have hw₁ : M 1 1 = w₁ := sub_eq_zero.mp h11
      have hw₂ : M 0 0 = w₂ := by linear_combination hsum - hw₁
      rw [hMT, hw₁, hw₂, mul_comm]
  · let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then M 0 1 else 0) else (if j = 0 then w₁ - M 0 0 else 1)
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (M 0 1)⁻¹ else 0)
        else (if j = 0 then -(w₁ - M 0 0) * (M 0 1)⁻¹ else 1)
    have hPP : P * Pinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, hb]
      ring
    have hPinvP : Pinv * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, hb]
    let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨P, Pinv, hPP, hPinvP⟩
    let U : Matrix (Fin 2) (Fin 2) ℂ := Pinv * M * P
    have hM_conj : M = (u : Matrix (Fin 2) (Fin 2) ℂ) * U * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
      change M = P * (Pinv * M * P) * Pinv
      calc M = 1 * M * 1 := by simp
        _ = (P * Pinv) * M * (P * Pinv) := by rw [hPP]
        _ = P * (Pinv * M * P) * Pinv := by simp only [Matrix.mul_assoc]
    have hU00 : U 0 0 = w₁ := by
      simp only [U, P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero, zero_mul, add_zero]
      field_simp [hb]
      ring
    have hU10 : U 1 0 = 0 := by
      simp only [U, P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero, one_mul]
      field_simp [hb]
      linear_combination -hroot₁
    have hU_tr : U.trace = M.trace := by
      dsimp only [U]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    have hU11 : U 1 1 = w₂ := by
      rw [Matrix.trace_fin_two, hU00, htr] at hU_tr
      linear_combination hU_tr
    have hexp_conj : NormedSpace.exp M =
        (u : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp U * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hM_conj, Matrix.exp_units_conj]
    have hexp_char : (NormedSpace.exp M).charpoly = (NormedSpace.exp U).charpoly := by
      rw [hexp_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      change (Pinv * P * NormedSpace.exp U).charpoly = (NormedSpace.exp U).charpoly
      rw [hPinvP, Matrix.one_mul]
    rw [hexp_char, charpoly_exp_of_upperTriangular_fin_two U hU10, hU00, hU11]

/-- **Planar real matrix exponential eigenvalue factorization**: for any
`A : Matrix (Fin 2) (Fin 2) ℝ` and `T : ℝ`, if
`(A.map (algebraMap ℝ ℂ)).charpoly = (X - C z₁) * (X - C z₂)`, then
`((NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)).charpoly =
  (X - C (Complex.exp (T * z₁))) * (X - C (Complex.exp (T * z₂)))`. -/
theorem charpoly_map_exp_smul_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) {z₁ z₂ : ℂ}
    (hchar : (A.map (algebraMap ℝ ℂ)).charpoly = (X - C z₁) * (X - C z₂)) :
    ((NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (Complex.exp (T * z₁))) * (X - C (Complex.exp (T * z₂))) := by
  rw [map_algebraMap_exp_matrix (T • A)]
  let AC : Matrix (Fin 2) (Fin 2) ℂ := A.map (algebraMap ℝ ℂ)
  have hdet : AC.det = z₁ * z₂ := by
    have h0 := congrArg (Polynomial.eval 0) hchar
    rw [Matrix.charpoly_fin_two] at h0
    simpa only [AC, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C,
      zero_pow two_ne_zero, mul_zero, sub_zero, zero_add, zero_sub, neg_mul_neg] using h0
  have htr : AC.trace = z₁ + z₂ := by
    have h1 := congrArg (Polynomial.eval 1) hchar
    rw [Matrix.charpoly_fin_two, hdet] at h1
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, one_pow, mul_one] at h1
    linear_combination -h1
  have hsmul_map : (T • A).map (algebraMap ℝ ℂ) = (T : ℂ) • AC := by ext i j; simp [AC]
  have hM_char : ((T • A).map (algebraMap ℝ ℂ)).charpoly =
      (X - C ((T : ℂ) * z₁)) * (X - C ((T : ℂ) * z₂)) := by
    rw [hsmul_map, Matrix.charpoly_fin_two, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin,
      htr, hdet, smul_eq_mul]
    simp only [map_add, map_mul, map_pow]
    ring
  exact charpoly_exp_fin_two_complex ((T • A).map (algebraMap ℝ ℂ)) hM_char

private lemma charpoly_map_eq_mul_of_sum_and_prod (A : Matrix (Fin 2) (Fin 2) ℝ) {z₁ z₂ : ℂ}
    (hsum : z₁ + z₂ = (A.trace : ℂ)) (hprod : z₁ * z₂ = (A.det : ℂ)) :
    (A.map (algebraMap ℝ ℂ)).charpoly = (X - C z₁) * (X - C z₂) := by
  have htr : (A.map (algebraMap ℝ ℂ)).trace = (A.trace : ℂ) := by simp [Matrix.trace_fin_two]
  have hdt : (A.map (algebraMap ℝ ℂ)).det = (A.det : ℂ) := by simp [Matrix.det_fin_two]
  rw [Matrix.charpoly_fin_two, htr, hdt, ← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

private lemma exists_charpoly_map_split_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ z₁ z₂ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly = (X - C z₁) * (X - C z₂) := by
  by_cases hdisc : 0 ≤ A.trace ^ 2 - 4 * A.det
  · let s : ℝ := Real.sqrt (A.trace ^ 2 - 4 * A.det)
    have hs : s ^ 2 = A.trace ^ 2 - 4 * A.det := Real.sq_sqrt hdisc
    let r₁ : ℝ := (A.trace + s) / 2
    let r₂ : ℝ := (A.trace - s) / 2
    refine ⟨(r₁ : ℂ), (r₂ : ℂ), charpoly_map_eq_mul_of_sum_and_prod A ?_ ?_⟩
    · exact_mod_cast (by dsimp [r₁, r₂]; ring)
    · have hr : r₁ * r₂ = A.det := by dsimp [r₁, r₂]; linear_combination -hs / 4
      exact_mod_cast hr
  · have hneg : 0 ≤ 4 * A.det - A.trace ^ 2 := by linarith
    let y : ℝ := Real.sqrt (4 * A.det - A.trace ^ 2) / 2
    have hy : y ^ 2 = A.det - A.trace ^ 2 / 4 := by
      dsimp [y]; rw [div_pow, Real.sq_sqrt hneg]; ring
    refine ⟨⟨A.trace / 2, y⟩, ⟨A.trace / 2, -y⟩, charpoly_map_eq_mul_of_sum_and_prod A ?_ ?_⟩
    · apply Complex.ext <;> simp
    · apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]; linarith [hy]
      · simp only [Complex.mul_im, Complex.ofReal_im]; ring

private lemma aeval_charpoly_exp_smul_fin_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}
    {z₁ z₂ μ : ℂ}
    (hchar : (A.map (algebraMap ℝ ℂ)).charpoly = (X - C z₁) * (X - C z₂)) :
    Polynomial.aeval μ (NormedSpace.exp (T • A)).charpoly = 0 ↔
      μ = Complex.exp (T * z₁) ∨ μ = Complex.exp (T * z₂) := by
  have haeval : Polynomial.aeval μ (NormedSpace.exp (T • A)).charpoly =
      (((NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)).charpoly).eval μ := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, charpoly_map_exp_smul_fin_two A T hchar]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]

/-- **Planar saddle matrix exponential multipliers (`det < 0`)**: if `0 < T` and
`A : Matrix (Fin 2) (Fin 2) ℝ` satisfies `A.det < 0`, then every complex characteristic root `μ` of
`exp (T • A)` satisfies `μ ≠ 1` and `‖μ‖ ≠ 1`, and `exp (T • A)` possesses both a strictly
contracting characteristic root `μs` (`0 < ‖μs‖ < 1`) and a strictly expanding characteristic root
`μu` (`1 < ‖μu‖`). -/
theorem exists_pos_lt_one_and_one_lt_of_det_neg {A : Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}
    (hT : 0 < T) (hdet : A.det < 0) :
    (∀ μ : ℂ, Polynomial.aeval μ (NormedSpace.exp (T • A)).charpoly = 0 →
      μ ≠ 1 ∧ ‖μ‖ ≠ 1) ∧
    (∃ μs : ℂ, Polynomial.aeval μs (NormedSpace.exp (T • A)).charpoly = 0 ∧
      0 < ‖μs‖ ∧ ‖μs‖ < 1) ∧
    (∃ μu : ℂ, Polynomial.aeval μu (NormedSpace.exp (T • A)).charpoly = 0 ∧
      1 < ‖μu‖) := by
  have hdisc : 0 ≤ A.trace ^ 2 - 4 * A.det := by nlinarith [sq_nonneg A.trace]
  let s : ℝ := Real.sqrt (A.trace ^ 2 - 4 * A.det)
  have hs : s ^ 2 = A.trace ^ 2 - 4 * A.det := Real.sq_sqrt hdisc
  have hs_gt : |A.trace| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  let r₁ : ℝ := (A.trace - s) / 2
  let r₂ : ℝ := (A.trace + s) / 2
  have hr₁_neg : r₁ < 0 := by have := le_abs_self A.trace; dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by have := neg_le_abs A.trace; dsimp [r₂]; linarith
  have hchar : (A.map (algebraMap ℝ ℂ)).charpoly = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
    refine charpoly_map_eq_mul_of_sum_and_prod A (by exact_mod_cast (by dsimp [r₁, r₂]; ring)) ?_
    have hr : r₁ * r₂ = A.det := by dsimp [r₁, r₂]; linear_combination -hs / 4
    exact_mod_cast hr
  let μs : ℂ := Complex.exp ((T : ℂ) * (r₁ : ℂ))
  let μu : ℂ := Complex.exp ((T : ℂ) * (r₂ : ℂ))
  have hμs_norm : ‖μs‖ = Real.exp (T * r₁) := by simp [μs, Complex.norm_exp]
  have hμu_norm : ‖μu‖ = Real.exp (T * r₂) := by simp [μu, Complex.norm_exp]
  have hμs_lt : ‖μs‖ < 1 := by
    rw [hμs_norm, Real.exp_lt_one_iff]; exact mul_neg_of_pos_of_neg hT hr₁_neg
  have hμs_pos : 0 < ‖μs‖ := by rw [hμs_norm]; exact Real.exp_pos _
  have hμu_gt : 1 < ‖μu‖ := by
    rw [hμu_norm, Real.one_lt_exp_iff]; exact mul_pos hT hr₂_pos
  refine ⟨fun μ hμ ↦ ?_,
    ⟨μs, (aeval_charpoly_exp_smul_fin_two_iff hchar).mpr (Or.inl rfl), hμs_pos, hμs_lt⟩,
    ⟨μu, (aeval_charpoly_exp_smul_fin_two_iff hchar).mpr (Or.inr rfl), hμu_gt⟩⟩
  rcases (aeval_charpoly_exp_smul_fin_two_iff hchar).mp hμ with rfl | rfl
  · exact ⟨fun h1 ↦ hμs_lt.ne ((congrArg norm h1).trans norm_one), hμs_lt.ne⟩
  · exact ⟨fun h1 ↦ hμu_gt.ne' ((congrArg norm h1).trans norm_one), hμu_gt.ne'⟩

/-- **Hurwitz planar matrix exponential multiplier contraction**: if `0 < T` and
`A : Matrix (Fin 2) (Fin 2) ℝ` is Hurwitz stable, then every complex characteristic root `μ` of
`exp (T • A)` satisfies `0 < ‖μ‖` and `‖μ‖ < 1`. -/
theorem norm_lt_one_of_isHurwitzStable_exp {A : Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}
    (hT : 0 < T) (hA : A.IsHurwitzStable) {μ : ℂ}
    (hμ : Polynomial.aeval μ (NormedSpace.exp (T • A)).charpoly = 0) :
    0 < ‖μ‖ ∧ ‖μ‖ < 1 := by
  obtain ⟨z₁, z₂, hchar⟩ := exists_charpoly_map_split_fin_two A
  have hroot_re : ∀ z : ℂ, ((X - C z₁) * (X - C z₂)).eval z = 0 → z.re < 0 := fun z hz ↦ by
    have haeval : Polynomial.aeval z A.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, hchar]
      exact hz
    exact Matrix.isHurwitzStable_iff.mp hA z haeval
  rcases (aeval_charpoly_exp_smul_fin_two_iff hchar).mp hμ with rfl | rfl
  · have hz₁ : z₁.re < 0 := hroot_re z₁ (by simp)
    rw [Complex.norm_exp]
    have hre : ((T : ℂ) * z₁).re = T * z₁.re := by simp
    rw [hre]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hT hz₁)⟩
  · have hz₂ : z₂.re < 0 := hroot_re z₂ (by simp)
    rw [Complex.norm_exp]
    have hre : ((T : ℂ) * z₂).re = T * z₂.re := by simp
    rw [hre]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hT hz₂)⟩

end PlanarMatrixExponential

end Papers.arxiv_2610_09176
