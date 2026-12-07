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

public import Papers.arxiv_2610_09176.FamilySymmetry
public import Papers.arxiv_2610_09176.OrbitStability
public import Papers.arxiv_2610_09176.PeriodicOrbit
public import Papers.arxiv_2610_09176.PeriodicUniqueness
public import Papers.arxiv_2610_09176.RouthHurwitzBounds

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Main Theorem, Resolution of Gasull Problem 19, and Higher-Dimensional Extension

This module assembles the headline results of Castañeda and Rebollo-Perdomo (`arXiv:2610.09176v1`):

1. **Main Theorem (`Theorem \ref{main-theorem}`, `main_theorem`)**: there exists a nonempty open
   region `U ⊆ (0, 1/500) × (0, 1/6)` containing `(1/1000, 1/10)` such that for every `(μ, e) ∈ U`,
   the polynomial vector field `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` on `ℝ³` is
   Hurwitz everywhere, has `0` as its unique singular point (which is locally asymptotically
   stable), and possesses **exact** two non-constant periodic orbits, both minimal-period
   `2π`-periodic and hyperbolic, namely `γ₁` (of saddle type) and `γ₂` (locally asymptotically
   stable).
2. **Resolution of Gasull Problem 19 and Meisters's polynomial question**: affirmative solutions to
   `Papers.arxiv_2610_09176.MeistersPolynomialPeriodicProblem3D` and
   `Papers.arxiv_2610_09176.GasullProblem19`, and a polynomial counterexample to the
   three-dimensional Markus–Yamabe conjecture (`¬ MarkusYamabeProperty 3`).
3. **Higher-Dimensional Extension (`Remark \ref{rem-nD-vec-field}`, `remark_nD_vector_field`)**:
   for every dimension `n > 3` and `(μ, e) ∈ U`, the suspended polynomial vector field
   `F̃_{μ,e}(x, y) = (F_{μ,e}(x), -y)` on `ℝⁿ` is Hurwitz everywhere, has `0` as its unique
   singular point (locally asymptotically stable), and has exact two non-constant hyperbolic
   `2π`-periodic orbits `γ̃₁ = γ₁ × {0}` (saddle) and `γ̃₂ = γ₂ × {0}` (locally asymptotically
   stable), refuting `MarkusYamabeProperty n` for all `n ≥ 3`.
4. **Origin Jacobian spectrum & Section 4 nullcline benchmarks**:
   characteristic polynomial `(λ + 1)((λ + 100 μ / 21)² + 1)` at the origin and exact intersection
   of the reduced cylindrical nullclines `{z = -r² / 10}` and `{21 r⁴ - 125 r² + 400 z² + 100 = 0}`
   in `{r > 0}` at `q₁ = (1, -1/10)` and `q₂ = (2, -2/5)`.

## Main declarations

* `Papers.arxiv_2610_09176.main_theorem`,
  `Papers.arxiv_2610_09176.meistersPolynomialPeriodicProblem3D_holds`,
  `Papers.arxiv_2610_09176.gasullProblem19_holds`,
  `Papers.arxiv_2610_09176.not_markusYamabeProperty_three`: Theorem 1
  and its immediate corollaries.
* `Papers.arxiv_2610_09176.projNDTo3CLM`, `Papers.arxiv_2610_09176.embed3ToNDCLM`,
  `Papers.arxiv_2610_09176.hurwitzFamilyFieldND`,
  `Papers.arxiv_2610_09176.isPolynomialVectorField_hurwitzFamilyFieldND`,
  `Papers.arxiv_2610_09176.isHurwitzVectorField_hurwitzFamilyFieldND`,
  `Papers.arxiv_2610_09176.hurwitzFamilyFieldND_eq_zero_iff`,
  `Papers.arxiv_2610_09176.isLocallyAsymptoticallyStable_hurwitzFamilyFieldND_zero`,
  `Papers.arxiv_2610_09176.eq_embed_inner_or_outer_of_isNonconstPeriodicOrbit_ND`,
  `Papers.arxiv_2610_09176.isHyperbolicPeriodicOrbit_embed_innerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isSaddlePeriodicOrbit_embed_innerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isHyperbolicPeriodicOrbit_embed_outerPeriodicCircle`,
  `Papers.arxiv_2610_09176.isLocallyAsymptoticallyStableOrbit_embed_outerPeriodicCircle`,
  `Papers.arxiv_2610_09176.remark_nD_vector_field`,
  `not_markusYamabeProperty_of_three_le`: Remark 1 for all `n > 3` and failure of
  `MarkusYamabeProperty n` for all
  `n ≥ 3`.
* `Papers.arxiv_2610_09176.charpoly_fderiv_hurwitzFamilyField_zero`,
  `Papers.arxiv_2610_09176.reducedPlanarField_nullcline_intersections`: origin Jacobian
  characteristic polynomial (Section 3, line 625) and cylindrical nullcline intersections
  (Section 4, ).

## Source correspondence

- Source file: `version-final-v2.tex` (`arXiv:2610.09176v1`).
- Theorem 1 (, lines 232–243) and proof (lines 360–560): `main_theorem`.
- Problem 1 (, lines 191–201): `meistersPolynomialPeriodicProblem3D_holds`,
  `gasullProblem19_holds`.
- Remark 1 (, lines 562–592): `hurwitzFamilyFieldND`,
  `remark_nD_vector_field`, `not_markusYamabeProperty_of_three_le`.
- Section 3 (, line 625) & Section 4 (, lines 877–884):
  `charpoly_fderiv_hurwitzFamilyField_zero`, `reducedPlanarField_nullcline_intersections`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology ODE

namespace Papers.arxiv_2610_09176

/-! ### 1. Main Theorem and Resolution of Gasull Problem 19 -/

section MainTheorem3D

/-- **Theorem 1**: there exists a nonempty open region
`U ⊆ (0, 1/500) × (0, 1/6)` containing `(1/1000, 1/10)` such that for every `(μ, e) ∈ U`:
- `Papers.arxiv_2610_09176.hurwitzFamilyField μ e` is a polynomial vector field on `ℝ³` that is
  Hurwitz at every point of `ℝ³`;
- the origin `0` is its unique equilibrium and is locally asymptotically stable;
- `Papers.arxiv_2610_09176.innerPeriodicCircle` (`γ₁`) and
  `Papers.arxiv_2610_09176.outerPeriodicCircle` (`γ₂`) are its **exact** two non-constant
  periodic orbits, both minimal-period `2π`-periodic and hyperbolic, with `γ₁` of saddle type and
  `γ₂` locally asymptotically stable. -/
theorem main_theorem :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ((1 / 1000 : ℝ), (1 / 10 : ℝ)) ∈ U ∧
      U ⊆ Ioo (0 : ℝ) (1 / 500) ×ˢ Ioo (0 : ℝ) (1 / 6) ∧
      ∀ p ∈ U,
        IsPolynomialVectorField (hurwitzFamilyField p.1 p.2) ∧
        IsHurwitzVectorField (hurwitzFamilyField p.1 p.2) ∧
        (∀ q : EuclideanSpace ℝ (Fin 3), hurwitzFamilyField p.1 p.2 q = 0 ↔ q = 0) ∧
        IsLocallyAsymptoticallyStable (hurwitzFamilyField p.1 p.2) 0 ∧
        IsHyperbolicPeriodicOrbit (hurwitzFamilyField p.1 p.2) (2 * Real.pi)
          innerPeriodicCircle ∧
        IsSaddlePeriodicOrbit (hurwitzFamilyField p.1 p.2) (2 * Real.pi)
          innerPeriodicCircle ∧
        IsMinimalPeriodicODESol (hurwitzFamilyField p.1 p.2) (2 * Real.pi)
          innerPeriodicTrajectory ∧
        range innerPeriodicTrajectory = innerPeriodicCircle ∧
        IsHyperbolicPeriodicOrbit (hurwitzFamilyField p.1 p.2) (2 * Real.pi)
          outerPeriodicCircle ∧
        IsLocallyAsymptoticallyStableOrbit (hurwitzFamilyField p.1 p.2)
          outerPeriodicCircle ∧
        IsMinimalPeriodicODESol (hurwitzFamilyField p.1 p.2) (2 * Real.pi)
          outerPeriodicTrajectory ∧
        range outerPeriodicTrajectory = outerPeriodicCircle ∧
        innerPeriodicCircle ≠ outerPeriodicCircle ∧
        ∀ Γ : Set (EuclideanSpace ℝ (Fin 3)),
          IsNonconstPeriodicOrbit (hurwitzFamilyField p.1 p.2) Γ →
            Γ = innerPeriodicCircle ∨ Γ = outerPeriodicCircle := by
  obtain ⟨U, hU_open, hbase_mem, hU_sub, hU_hurw⟩ := exists_open_region_hurwitz
  refine ⟨U, hU_open, hbase_mem, hU_sub, fun p hp ↦ ?_⟩
  obtain ⟨⟨hμ0, hμ1⟩, _⟩ := hU_sub hp
  have hμ_bound : p.1 ≤ 588 / 6575 := by linarith
  obtain ⟨heq0, hlas0, hhyp1, hsad1, hmin1, hrg1, hhyp2, hlas2, hmin2, hrg2, hne, huniq⟩ :=
    lemma_propiedades_dinamicas hμ0 hμ_bound p.2
  exact ⟨⟨hurwitzFamilyMvPoly p.1 p.2, hurwitzFamilyField_eq_mvPoly_eval p.1 p.2⟩,
    hU_hurw p hp, heq0, hlas0, hhyp1, hsad1, hmin1, hrg1, hhyp2, hlas2, hmin2, hrg2, hne, huniq⟩

/-- **Affirmative answer to Meisters's polynomial periodic-orbit question**: there exists a
polynomial Hurwitz vector field on `ℝ³` fixing the origin and admitting a non-constant periodic
orbit. -/
theorem meistersPolynomialPeriodicProblem3D_holds : MeistersPolynomialPeriodicProblem3D := by
  obtain ⟨U, _, hbase_mem, _, hU⟩ := main_theorem
  obtain ⟨hpoly, hhurw, heq0, _, _, _, _, _, _, _, _, _, _, _⟩ := hU _ hbase_mem
  exact ⟨hurwitzFamilyField (1 / 1000) (1 / 10), hpoly, (heq0 0).mpr rfl, hhurw,
    innerPeriodicCircle, isNonconstPeriodicOrbit_innerPeriodicCircle (1 / 1000) (1 / 10)⟩

/-- **Affirmative answer to Gasull's Problem 19**: there exists a `C^∞`
Hurwitz vector field on `ℝ³` fixing the origin and admitting a non-constant periodic orbit. -/
theorem gasullProblem19_holds : GasullProblem19 :=
  meistersPolynomialPeriodicProblem3D_holds.gasullProblem19

/-- **Failure of the three-dimensional Markus–Yamabe conjecture**: `MarkusYamabeProperty 3` is
false. -/
theorem not_markusYamabeProperty_three : ¬ MarkusYamabeProperty 3 := by
  intro hmy
  obtain ⟨U, _, hbase_mem, _, hU⟩ := main_theorem
  obtain ⟨hpoly, hhurw, heq0, _, _, _, _, _, _, _, _, _, _, _⟩ := hU _ hbase_mem
  have hgas := (hmy (hurwitzFamilyField (1 / 1000) (1 / 10))
    hpoly.contDiff ((heq0 0).mpr rfl) hhurw).2
  exact not_isGloballyAsymptoticallyStableIn_univ_of_isNonconstPeriodicOrbit
    (isNonconstPeriodicOrbit_innerPeriodicCircle (1 / 1000) (1 / 10)) 0 hgas

end MainTheorem3D

/-! ### 2. Higher-Dimensional Suspension (`Remark \ref{rem-nD-vec-field}`, `n > 3`) -/

section HigherDimensionalSuspension

/-- Continuous linear projection `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 3)` onto
the first three coordinates (padding with `0` if `n < 3`). -/
noncomputable def projNDTo3CLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      if hi : i.1 < n then
        (ContinuousLinearMap.proj (R := ℝ) ⟨i.1, hi⟩).comp
          (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))
      else 0)

/-- Continuous linear embedding `EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin n)` into
the first three coordinates (padding trailing coordinates with `0`). -/
noncomputable def embed3ToNDCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.pi fun i : Fin n ↦
      if hi : i.1 < 3 then
        (ContinuousLinearMap.proj (R := ℝ) ⟨i.1, hi⟩).comp
          (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))
      else 0)

@[simp, grind =]
theorem projNDTo3CLM_apply_of_lt {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin 3)
    (hi : i.1 < n) :
    projNDTo3CLM n x i = x ⟨i.1, hi⟩ := by
  simp [projNDTo3CLM, hi]

@[simp, grind =]
theorem embed3ToNDCLM_apply_of_lt {n : ℕ} (q : EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (hi : i.1 < 3) :
    embed3ToNDCLM n q i = q ⟨i.1, hi⟩ := by
  simp [embed3ToNDCLM, hi]

@[simp, grind =]
theorem embed3ToNDCLM_apply_of_not_lt {n : ℕ} (q : EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (hi : ¬ i.1 < 3) :
    embed3ToNDCLM n q i = 0 := by
  simp [embed3ToNDCLM, hi]

@[simp, grind =]
theorem projNDTo3CLM_embed3ToNDCLM {n : ℕ} (hn : 3 ≤ n) (q : EuclideanSpace ℝ (Fin 3)) :
    projNDTo3CLM n (embed3ToNDCLM n q) = q := by
  ext i
  have hi : i.1 < n := lt_of_lt_of_le i.2 hn
  simp [hi, i.2]

theorem injective_embed3ToNDCLM {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (embed3ToNDCLM n) := fun q₁ q₂ h ↦ by
  have h' := congrArg (projNDTo3CLM n) h
  simpa only [projNDTo3CLM_embed3ToNDCLM hn] using h'

theorem norm_embed3ToNDCLM {n : ℕ} (hn : 3 ≤ n) (q : EuclideanSpace ℝ (Fin 3)) :
    ‖embed3ToNDCLM n q‖ = ‖q‖ := by
  have hsum : ∑ i : Fin n, embed3ToNDCLM n q i ^ 2 = ∑ j : Fin 3, q j ^ 2 := by
    let emb : Fin 3 ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩, fun a b h ↦ by
      ext; exact Fin.mk.inj h⟩
    have hmap : ∑ j : Fin 3, embed3ToNDCLM n q (emb j) ^ 2 = ∑ j : Fin 3, q j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (emb j).1 < 3 := j.2
      rw [embed3ToNDCLM_apply_of_lt q (emb j) hj]
      rfl
    rw [← hmap, ← Finset.sum_map Finset.univ emb (fun i ↦ embed3ToNDCLM n q i ^ 2)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnot : ¬ i.1 < 3 := fun hlt ↦ hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _,
      by ext; rfl⟩)
    simp [hnot]
  refine (le_of_sq_le_sq ?_ (norm_nonneg _)).antisymm (le_of_sq_le_sq ?_ (norm_nonneg _))
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact hsum.le
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact hsum.ge

/-- **Suspended `n`-dimensional polynomial vector field `F̃_{μ,e}(x, y) = (F_{μ,e}(x), -y)`**
(`Remark \ref{rem-nD-vec-field}`) on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hurwitzFamilyFieldND (n : ℕ) (μ e : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  embed3ToNDCLM n (hurwitzFamilyField μ e (projNDTo3CLM n x)) -
    (x - embed3ToNDCLM n (projNDTo3CLM n x))

/-- Defining equation for `Papers.arxiv_2610_09176.hurwitzFamilyFieldND`. -/
theorem hurwitzFamilyFieldND_def (n : ℕ) (μ e : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hurwitzFamilyFieldND n μ e x =
      embed3ToNDCLM n (hurwitzFamilyField μ e (projNDTo3CLM n x)) -
        (x - embed3ToNDCLM n (projNDTo3CLM n x)) := rfl

@[simp, grind =]
theorem hurwitzFamilyFieldND_apply_of_lt {n : ℕ} (hn : 3 ≤ n) (μ e : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (hi : i.1 < 3) :
    hurwitzFamilyFieldND n μ e x i =
      hurwitzFamilyField μ e (projNDTo3CLM n x) ⟨i.1, hi⟩ := by
  simp [hurwitzFamilyFieldND_def, hi, lt_of_lt_of_le hi hn]

@[simp, grind =]
theorem hurwitzFamilyFieldND_apply_of_not_lt {n : ℕ} (μ e : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (hi : ¬ i.1 < 3) :
    hurwitzFamilyFieldND n μ e x i = -x i := by
  simp [hurwitzFamilyFieldND_def, hi]

@[simp, grind =]
theorem projNDTo3CLM_hurwitzFamilyFieldND {n : ℕ} (hn : 3 ≤ n) (μ e : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    projNDTo3CLM n (hurwitzFamilyFieldND n μ e x) =
      hurwitzFamilyField μ e (projNDTo3CLM n x) := by
  ext i
  have hi : i.1 < n := lt_of_lt_of_le i.2 hn
  simp [hurwitzFamilyFieldND_apply_of_lt hn, hi]

@[simp, grind =]
theorem hurwitzFamilyFieldND_embed3ToNDCLM {n : ℕ} (hn : 3 ≤ n) (μ e : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    hurwitzFamilyFieldND n μ e (embed3ToNDCLM n q) =
      embed3ToNDCLM n (hurwitzFamilyField μ e q) := by
  simp [hurwitzFamilyFieldND_def, projNDTo3CLM_embed3ToNDCLM hn]

/-- For every `n ≥ 3` and `μ, e : ℝ`, `Papers.arxiv_2610_09176.hurwitzFamilyFieldND n μ e` is a
polynomial vector field on `EuclideanSpace ℝ (Fin n)`. -/
theorem isPolynomialVectorField_hurwitzFamilyFieldND {n : ℕ} (hn : 3 ≤ n) (μ e : ℝ) :
    IsPolynomialVectorField (hurwitzFamilyFieldND n μ e) := by
  let emb : Fin 3 → Fin n := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩
  refine ⟨fun i ↦ if hi : i.1 < 3 then
      MvPolynomial.rename emb (hurwitzFamilyMvPoly μ e ⟨i.1, hi⟩)
    else -MvPolynomial.X i, fun x i ↦ ?_⟩
  by_cases hi : i.1 < 3
  · simp only [hi, ↓reduceDIte, hurwitzFamilyFieldND_apply_of_lt hn,
      hurwitzFamilyField_eq_mvPoly_eval, MvPolynomial.eval_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval f (hurwitzFamilyMvPoly μ e ⟨i.1, hi⟩))
      (funext fun j ↦ by simp [emb, lt_of_lt_of_le j.2 hn])
  · simp [hi]

private lemma hasFDerivAt_hurwitzFamilyFieldND (n : ℕ) (μ e : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (hurwitzFamilyFieldND n μ e)
      ((embed3ToNDCLM n).comp
        ((fderiv ℝ (hurwitzFamilyField μ e) (projNDTo3CLM n x)).comp (projNDTo3CLM n)) -
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (embed3ToNDCLM n).comp (projNDTo3CLM n))) x := by
  have h1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        embed3ToNDCLM n (hurwitzFamilyField μ e (projNDTo3CLM n y)))
      ((embed3ToNDCLM n).comp
        ((fderiv ℝ (hurwitzFamilyField μ e) (projNDTo3CLM n x)).comp (projNDTo3CLM n))) x :=
    (embed3ToNDCLM n).hasFDerivAt.comp x
      (((hasFDerivAt_hurwitzFamilyField μ e (projNDTo3CLM n x)).differentiableAt.hasFDerivAt).comp
        x (projNDTo3CLM n).hasFDerivAt)
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y - embed3ToNDCLM n (projNDTo3CLM n y))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (embed3ToNDCLM n).comp (projNDTo3CLM n)) x :=
    (hasFDerivAt_id x).sub ((embed3ToNDCLM n).hasFDerivAt.comp x (projNDTo3CLM n).hasFDerivAt)
  exact h1.sub h2

private lemma basisFun_toBasis_apply {m : ℕ} (j i : Fin m) :
    ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j).ofLp i = if i = j then 1 else 0 := by
  simp [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma basisFun_toBasis_repr {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.repr v i = v.ofLp i := by
  simp [EuclideanSpace.basisFun_repr]

/-- **Global Hurwitz property in dimension `n ≥ 3`**: if `hurwitzFamilyField μ e` is Hurwitz on
`ℝ³`, then `Papers.arxiv_2610_09176.hurwitzFamilyFieldND n μ e` is Hurwitz on `ℝⁿ`. -/
theorem isHurwitzVectorField_hurwitzFamilyFieldND {n : ℕ} (hn : 3 ≤ n) {μ e : ℝ}
    (hF : IsHurwitzVectorField (hurwitzFamilyField μ e)) :
    IsHurwitzVectorField (hurwitzFamilyFieldND n μ e) := by
  intro x
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  let bn := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := fderiv ℝ (hurwitzFamilyFieldND n μ e) x
  let L3 := fderiv ℝ (hurwitzFamilyField μ e) (projNDTo3CLM n x)
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bn bn L.toLinearMap
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b3 b3 L3.toLinearMap
  let σ : Fin 3 ⊕ Fin (n - 3) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have hL : L = (embed3ToNDCLM n).comp (L3.comp (projNDTo3CLM n)) -
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (embed3ToNDCLM n).comp (projNDTo3CLM n)) :=
    (hasFDerivAt_hurwitzFamilyFieldND n μ e x).fderiv
  have hL_embed : ∀ v : EuclideanSpace ℝ (Fin 3),
      L (embed3ToNDCLM n v) = embed3ToNDCLM n (L3 v) := by
    intro v
    simp only [hL, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      projNDTo3CLM_embed3ToNDCLM hn, sub_self, sub_zero]
  have hL_tail : ∀ y : EuclideanSpace ℝ (Fin n),
      projNDTo3CLM n y = 0 → L y = -y := by
    intro y hy
    simp only [hL, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      hy, map_zero, zero_sub, sub_zero]
  have hsub : Matrix.reindex σ.symm σ.symm M =
      Matrix.fromBlocks M3 0 0 (-1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) := by
    ext u v
    rcases u with i3 | ik <;> rcases v with j3 | jk
    · have hi : (σ (Sum.inl i3)).1 < 3 := i3.2
      have hvec : bn (σ (Sum.inl j3)) = embed3ToNDCLM n (b3 j3) := by
        ext r
        by_cases hr : r.1 < 3
        · rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_lt _ r hr, basisFun_toBasis_apply]
          simp [σ, Fin.ext_iff]
        · have hne : r ≠ σ (Sum.inl j3) := fun h ↦ hr (h ▸ j3.2)
          rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_not_lt _ r hr]
          simp only [hne, ↓reduceIte]
      simp only [M, M3, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        bn, b3, basisFun_toBasis_repr]
      rw [hvec, hL_embed, embed3ToNDCLM_apply_of_lt _ _ hi]
      exact congrArg (fun idx : Fin 3 ↦ (L3 (b3 j3)).ofLp idx) (Fin.ext rfl)
    · have hi : (σ (Sum.inl i3)).1 < 3 := i3.2
      have hproj : projNDTo3CLM n (bn (σ (Sum.inr jk))) = 0 := by
        ext r
        have hr : r.1 < n := lt_of_lt_of_le r.2 hn
        rw [projNDTo3CLM_apply_of_lt _ r hr, basisFun_toBasis_apply, WithLp.ofLp_zero,
          Pi.zero_apply]
        have hne : (⟨r.1, hr⟩ : Fin n) ≠ σ (Sum.inr jk) := by
          intro h
          have hv := congrArg Fin.val h
          simp [σ] at hv
          omega
        simp only [hne, ↓reduceIte]
      simp only [M, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, bn, basisFun_toBasis_repr]
      rw [hL_tail _ hproj]
      have hne : σ (Sum.inl i3) ≠ σ (Sum.inr jk) := σ.injective.ne Sum.inl_ne_inr
      change -(bn (σ (Sum.inr jk))).ofLp (σ (Sum.inl i3)) = 0
      rw [basisFun_toBasis_apply]
      simp only [hne, ↓reduceIte, neg_zero]
    · have hi : ¬ (σ (Sum.inr ik)).1 < 3 := by simp [σ]
      have hvec : bn (σ (Sum.inl j3)) = embed3ToNDCLM n (b3 j3) := by
        ext r
        by_cases hr : r.1 < 3
        · rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_lt _ r hr, basisFun_toBasis_apply]
          simp [σ, Fin.ext_iff]
        · have hne : r ≠ σ (Sum.inl j3) := fun h ↦ hr (h ▸ j3.2)
          rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_not_lt _ r hr]
          simp only [hne, ↓reduceIte]
      simp only [M, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, bn, basisFun_toBasis_repr]
      rw [hvec, hL_embed, embed3ToNDCLM_apply_of_not_lt _ _ hi]
    · have hproj : projNDTo3CLM n (bn (σ (Sum.inr jk))) = 0 := by
        ext r
        have hr : r.1 < n := lt_of_lt_of_le r.2 hn
        rw [projNDTo3CLM_apply_of_lt _ r hr, basisFun_toBasis_apply, WithLp.ofLp_zero,
          Pi.zero_apply]
        have hne : (⟨r.1, hr⟩ : Fin n) ≠ σ (Sum.inr jk) := by
          intro h
          have hv := congrArg Fin.val h
          simp [σ] at hv
          omega
        simp only [hne, ↓reduceIte]
      simp only [M, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, bn, basisFun_toBasis_repr]
      rw [hL_tail _ hproj]
      change -(bn (σ (Sum.inr jk))).ofLp (σ (Sum.inr ik)) = -(if ik = jk then (1 : ℝ) else 0)
      rw [basisFun_toBasis_apply]
      by_cases hik : ik = jk
      · subst hik
        simp
      · have hne : σ (Sum.inr ik) ≠ σ (Sum.inr jk) := σ.injective.ne (Sum.inr_injective.ne hik)
        simp only [hik, hne, ↓reduceIte, neg_zero]
  have hchar : (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).charpoly =
      (L3 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly *
        (X + C 1) ^ (n - 3) := by
    rw [← LinearMap.charpoly_toMatrix _ bn, ← LinearMap.charpoly_toMatrix _ b3]
    change M.charpoly = M3.charpoly * (X + C 1) ^ (n - 3)
    rw [← Matrix.charpoly_reindex σ.symm M, hsub, Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    have hneg1 : (-1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) =
        Matrix.diagonal (fun _ : Fin (n - 3) ↦ (-1 : ℝ)) := by
      ext i j
      simp only [Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hneg1, Matrix.charpoly_diagonal]
    simp [sub_neg_eq_add]
  intro z hz
  rw [hchar, map_mul, mul_eq_zero] at hz
  rcases hz with hz3 | hz_tail
  · exact ContinuousLinearMap.isHurwitzStable_iff.mp (hF (projNDTo3CLM n x)) z hz3
  · rw [map_pow, map_add, aeval_X, aeval_C, map_one] at hz_tail
    have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hz_tail)
    rw [hz_eq]
    norm_num

/-- **Unique singular point at `0` in dimension `n ≥ 3`**: for `3 ≤ n`, `0 < μ`, and `e : ℝ`, the
origin `0` is the unique equilibrium of `Papers.arxiv_2610_09176.hurwitzFamilyFieldND n μ e`. -/
theorem hurwitzFamilyFieldND_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) {μ : ℝ} (hμ : 0 < μ) (e : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hurwitzFamilyFieldND n μ e x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h0 ↦ by simp [h0, hurwitzFamilyFieldND_def]⟩
  have hx3 : projNDTo3CLM n x = 0 := by
    refine (hurwitzFamilyField_eq_zero_iff hμ e (projNDTo3CLM n x)).mp ?_
    rw [← projNDTo3CLM_hurwitzFamilyFieldND hn, hx, map_zero]
  ext i
  by_cases hi : i.1 < 3
  · have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q ⟨i.1, hi⟩) hx3
    simpa [hi, lt_of_lt_of_le hi hn] using this
  · have := congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) hx
    simp only [hurwitzFamilyFieldND_apply_of_not_lt μ e x i hi, WithLp.ofLp_zero, Pi.zero_apply,
      neg_eq_zero] at this
    exact this

private noncomputable def tailCoordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

private lemma tail_coord_eq_mul_exp_neg {n : ℕ} {μ e : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hx : ∀ t ∈ s, HasDerivWithinAt x (hurwitzFamilyFieldND n μ e (x t)) s t)
    (i : Fin n) (hi : ¬ i.1 < 3) {T : ℝ} (hIcc : Icc 0 T ⊆ s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t i = x 0 i * Real.exp (-t) := by
  have hderiv : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ x r i * Real.exp r) 0 (Icc 0 T) u := fun u hu ↦ by
    have hxi : HasDerivWithinAt (fun r ↦ x r i) (-x u i) (Icc 0 T) u := by
      have hd := (tailCoordCLM n i).hasFDerivAt.comp_hasDerivWithinAt u ((hx u (hIcc hu)).mono hIcc)
      change HasDerivWithinAt (fun r ↦ x r i) (hurwitzFamilyFieldND n μ e (x u) i) (Icc 0 T) u at hd
      rwa [hurwitzFamilyFieldND_apply_of_not_lt μ e (x u) i hi] at hd
    have hexp : HasDerivWithinAt Real.exp (Real.exp u) (Icc 0 T) u :=
      (Real.hasDerivAt_exp u).hasDerivWithinAt
    convert hxi.mul hexp using 1
    ring
  have hconst : x t i * Real.exp t = x 0 i * Real.exp 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rfl
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun r ↦ x r i * Real.exp r) (fun _ ↦ (0 : ℝ)) ht_pos
        (fun u hu ↦
          ((hderiv u ⟨hu.1, hu.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right ht.2))
        (fun u hu ↦
          (hderiv u ⟨hu.1.le, hu.2.le.trans ht.2⟩).hasDerivAt
            (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
      have hnum : x t i * Real.exp t - x 0 i * Real.exp 0 = 0 := by
        have hmul := congrArg (fun q : ℝ ↦ q * (t - 0)) hslope
        dsimp only at hmul
        rw [zero_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht_pos.ne')] at hmul
        exact hmul.symm
      exact sub_eq_zero.mp hnum
  simp only [Real.exp_zero, mul_one] at hconst
  calc x t i = (x t i * Real.exp t) * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = x 0 i * Real.exp (-t) := by rw [hconst]

private lemma norm_projNDTo3CLM_le {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projNDTo3CLM n x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let emb : Fin 3 ↪ Fin n := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩, fun a b h ↦ by
    ext; exact Fin.mk.inj h⟩
  have hmap : ∑ j : Fin 3, projNDTo3CLM n x j ^ 2 = ∑ j : Fin 3, x (emb j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [projNDTo3CLM_apply_of_lt x j (lt_of_lt_of_le j.2 hn)]
    rfl
  rw [hmap, ← Finset.sum_map Finset.univ emb (fun i ↦ x i ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Local asymptotic stability of `0` in dimension `n ≥ 3`**: for `3 ≤ n`, `0 < μ`, and `e : ℝ`,
the origin `0` is a locally asymptotically stable equilibrium of
`Papers.arxiv_2610_09176.hurwitzFamilyFieldND n μ e`. -/
theorem isLocallyAsymptoticallyStable_hurwitzFamilyFieldND_zero {n : ℕ} (hn : 3 ≤ n)
    {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsLocallyAsymptoticallyStable (hurwitzFamilyFieldND n μ e) 0 := by
  have hlas3 := isLocallyAsymptoticallyStable_hurwitzFamilyField_zero hμ e
  have hlyap : IsLyapunovStable (hurwitzFamilyFieldND n μ e) 0 := by
    refine ⟨by simp [hurwitzFamilyFieldND_def], fun ε hε ↦ ?_⟩
    obtain ⟨δ₃, hδ₃_pos, hstab₃⟩ := hlas3.1.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₃ (ε / 2), lt_min hδ₃_pos (half_pos hε), fun T hT x hx hinit t ht ↦ ?_⟩
    let x₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ projNDTo3CLM n (x s)
    have hx₃_sol : IsLocalForwardODESol (hurwitzFamilyField μ e) univ (x₃ 0) T x₃ :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        have hd := (projNDTo3CLM n).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
        simpa only [Function.comp_def, x₃, projNDTo3CLM_hurwitzFamilyFieldND hn] using hd⟩
    have hx₃_init : ‖x₃ 0 - 0‖ < δ₃ := by
      rw [sub_zero] at hinit ⊢
      exact (norm_projNDTo3CLM_le hn (x 0)).trans_lt (hinit.trans_le (min_le_left _ _))
    have hx₃_t : ‖x₃ t‖ < ε / 2 := by
      simpa only [sub_zero] using hstab₃ T hT x₃ hx₃_sol hx₃_init t ht
    have htail_le : ‖x t - embed3ToNDCLM n (x₃ t)‖ ≤ ‖x 0‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 < 3
      · simp only [x₃, PiLp.sub_apply, embed3ToNDCLM_apply_of_lt _ i hi,
          projNDTo3CLM_apply_of_lt _ ⟨i.1, hi⟩ (lt_of_lt_of_le hi hn), sub_self]
        rw [zero_pow (by decide)]
        exact sq_nonneg _
      · have hti := tail_coord_eq_mul_exp_neg (fun s hs ↦ hx.hasDerivWithinAt hs)
          i hi Subset.rfl ht
        simp only [x₃, PiLp.sub_apply, embed3ToNDCLM_apply_of_not_lt _ i hi, sub_zero, hti]
        have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
        have hmul : |x 0 i| * Real.exp (-t) ≤ |x 0 i| * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
        rw [mul_one] at hmul
        calc (x 0 i * Real.exp (-t)) ^ 2 = (|x 0 i| * Real.exp (-t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]
          _ ≤ (|x 0 i|) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
          _ = x 0 i ^ 2 := sq_abs _
    have hsplit : x t = embed3ToNDCLM n (x₃ t) + (x t - embed3ToNDCLM n (x₃ t)) := by
      abel
    rw [sub_zero, hsplit]
    calc ‖embed3ToNDCLM n (x₃ t) + (x t - embed3ToNDCLM n (x₃ t))‖
        ≤ ‖embed3ToNDCLM n (x₃ t)‖ + ‖x t - embed3ToNDCLM n (x₃ t)‖ := norm_add_le _ _
      _ = ‖x₃ t‖ + ‖x t - embed3ToNDCLM n (x₃ t)‖ := by rw [norm_embed3ToNDCLM hn]
      _ < ε / 2 + ε / 2 := by
        have hx0_lt : ‖x 0‖ < ε / 2 := by
          simpa only [sub_zero] using hinit.trans_le (min_le_right _ _)
        linarith
      _ = ε := add_halves ε
  obtain ⟨δ₃_att, hδ₃_att_pos, hatt₃⟩ := hlas3.2
  refine ⟨hlyap, δ₃_att, hδ₃_att_pos, fun x hx hinit ↦ ?_⟩
  let x₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ projNDTo3CLM n (x s)
  have hx₃_glob : IsGlobalForwardODESol (hurwitzFamilyField μ e) univ (x₃ 0) x₃ :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      have hd := (projNDTo3CLM n).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
      simpa only [Function.comp_def, x₃, projNDTo3CLM_hurwitzFamilyFieldND hn] using hd⟩
  have hx₃_init : ‖x₃ 0 - 0‖ < δ₃_att := by
    rw [sub_zero] at hinit ⊢
    exact (norm_projNDTo3CLM_le hn (x 0)).trans_lt hinit
  have hx₃_tend : Tendsto x₃ atTop (𝓝 0) := hatt₃ x₃ hx₃_glob hx₃_init
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx₃_tend ⊢
  have hx₃_norm : Tendsto (fun t ↦ ‖x₃ t‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using hx₃_tend
  have htail_norm : Tendsto (fun t ↦ ‖x 0‖ * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := ‖x 0‖)).mul
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hx₃_norm.add htail_norm)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [sub_zero]
  have hsplit : x t = embed3ToNDCLM n (x₃ t) + (x t - embed3ToNDCLM n (x₃ t)) := by abel
  have htail_t : ‖x t - embed3ToNDCLM n (x₃ t)‖ ≤ ‖x 0‖ * Real.exp (-t) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    have hexp_sq : (‖x 0‖ * Real.exp (-t)) ^ 2 =
        ∑ i : Fin n, (x 0 i * Real.exp (-t)) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.1 < 3
    · simp only [x₃, PiLp.sub_apply, embed3ToNDCLM_apply_of_lt _ i hi,
        projNDTo3CLM_apply_of_lt _ ⟨i.1, hi⟩ (lt_of_lt_of_le hi hn), sub_self]
      rw [zero_pow (by decide)]
      exact sq_nonneg _
    · have hti := tail_coord_eq_mul_exp_neg (fun s hs ↦ hx.hasDerivWithinAt hs)
        i hi Icc_subset_Ici_self ⟨ht, le_rfl⟩
      rw [PiLp.sub_apply, embed3ToNDCLM_apply_of_not_lt _ i hi, sub_zero, hti]
  calc ‖x t‖ = ‖embed3ToNDCLM n (x₃ t) + (x t - embed3ToNDCLM n (x₃ t))‖ := by rw [← hsplit]
    _ ≤ ‖embed3ToNDCLM n (x₃ t)‖ + ‖x t - embed3ToNDCLM n (x₃ t)‖ := norm_add_le _ _
    _ = ‖x₃ t‖ + ‖x t - embed3ToNDCLM n (x₃ t)‖ := by rw [norm_embed3ToNDCLM hn]
    _ ≤ ‖x₃ t‖ + ‖x 0‖ * Real.exp (-t) := add_le_add le_rfl htail_t

/-- **Uniqueness of the two periodic orbits in dimension `n ≥ 3`**: for `3 ≤ n` and
`0 < μ ≤ 588 / 6575`, every non-constant periodic orbit `Γ` of
`Papers.arxiv_2610_09176.hurwitzFamilyFieldND n μ e` is either
`embed3ToNDCLM n '' innerPeriodicCircle` or `embed3ToNDCLM n '' outerPeriodicCircle`. -/
theorem eq_embed_inner_or_outer_of_isNonconstPeriodicOrbit_ND {n : ℕ} (hn : 3 ≤ n)
    {μ e : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 588 / 6575)
    (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (hΓ : IsNonconstPeriodicOrbit (hurwitzFamilyFieldND n μ e) Γ) :
    Γ = (embed3ToNDCLM n) '' innerPeriodicCircle ∨
      Γ = (embed3ToNDCLM n) '' outerPeriodicCircle := by
  obtain ⟨T, c, hc, rfl⟩ := hΓ
  have htail_zero : ∀ (t : ℝ) (i : Fin n), ¬ i.1 < 3 → c t i = 0 := by
    intro t i hi
    have hper : c (t + T) i = c t i :=
      congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (hc.2.1 t)
    have hshift : c (t + T) i = c t i * Real.exp (-T) := by
      let d : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ c (s + t)
      have hd_sol : ∀ s ∈ univ, HasDerivWithinAt d (hurwitzFamilyFieldND n μ e (d s)) univ s :=
        fun s _ ↦ ((hc.2.2.2 (s + t)).comp_add_const s t).hasDerivWithinAt
      have heq := tail_coord_eq_mul_exp_neg hd_sol i hi (subset_univ _)
        ⟨hc.1.le, le_rfl⟩
      simpa only [d, add_comm T t, zero_add] using heq
    rw [hshift] at hper
    have hexp_ne : Real.exp (-T) ≠ 1 := ne_of_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc.1))
    have hmul : c t i * (Real.exp (-T) - 1) = 0 := by linear_combination hper
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hexp_ne)
  have hc_embed : ∀ t : ℝ, c t = embed3ToNDCLM n (projNDTo3CLM n (c t)) := fun t ↦ by
    ext i
    by_cases hi : i.1 < 3
    · simp [hi, lt_of_lt_of_le hi hn]
    · simp [hi, htail_zero t i hi]
  let c₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ projNDTo3CLM n (c t)
  have hc₃_sol : IsPeriodicODESol (hurwitzFamilyField μ e) T c₃ := by
    refine ⟨hc.1, fun t ↦ by dsimp [c₃]; rw [hc.2.1 t], ?_, fun t ↦ ?_⟩
    · obtain ⟨t₁, t₂, hne⟩ := hc.2.2.1
      refine ⟨t₁, t₂, fun heq ↦ hne ?_⟩
      rw [hc_embed t₁, hc_embed t₂]
      exact congrArg (embed3ToNDCLM n) heq
    · have hd := (projNDTo3CLM n).hasFDerivAt.comp_hasDerivAt t (hc.2.2.2 t)
      simpa only [Function.comp_def, c₃, projNDTo3CLM_hurwitzFamilyFieldND hn] using hd
  have hrange : range c = (embed3ToNDCLM n) '' range c₃ := by
    ext x
    simp only [mem_range, mem_image, exists_exists_eq_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, ← hc_embed t]⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, ← hc_embed t]⟩⟩
  rw [hrange]
  rcases eq_inner_or_outer_of_isNonconstPeriodicOrbit hμ0 hμ1 (range c₃) ⟨T, c₃, hc₃_sol, rfl⟩ with
    h1 | h2
  · exact Or.inl (congrArg _ h1)
  · exact Or.inr (congrArg _ h2)

private lemma charpoly_monodromy_embed3ToND {n : ℕ} (hn : 3 ≤ n) (μ e : ℝ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (T : ℝ) :
    ((monodromyCLM (hurwitzFamilyFieldND n μ e) (fun s ↦ embed3ToNDCLM n (c s)) T :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).charpoly =
      ((monodromyCLM (hurwitzFamilyField μ e) c T :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly *
        (X - C (Real.exp (-T))) ^ (n - 3) := by
  let L := monodromyCLM (hurwitzFamilyFieldND n μ e) (fun s ↦ embed3ToNDCLM n (c s)) T
  let L3 := monodromyCLM (hurwitzFamilyField μ e) c T
  let A : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun s ↦ fderiv ℝ (hurwitzFamilyFieldND n μ e) (embed3ToNDCLM n (c s))
  let A3 : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun s ↦ fderiv ℝ (hurwitzFamilyField μ e) (c s)
  have hA_eq : ∀ s : ℝ, A s =
      (embed3ToNDCLM n).comp ((A3 s).comp (projNDTo3CLM n)) -
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (embed3ToNDCLM n).comp (projNDTo3CLM n)) := fun s ↦ by
    dsimp [A, A3]
    rw [(hasFDerivAt_hurwitzFamilyFieldND n μ e (embed3ToNDCLM n (c s))).fderiv,
      projNDTo3CLM_embed3ToNDCLM hn]
  have hA3_cont : Continuous A3 :=
    ((contDiff_hurwitzFamilyField μ e (k := 1)).continuous_fderiv one_ne_zero).comp hc
  have hA_cont : Continuous A := by
    have heq_fn : A = fun s ↦
        (embed3ToNDCLM n).comp ((A3 s).comp (projNDTo3CLM n)) -
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
            (embed3ToNDCLM n).comp (projNDTo3CLM n)) := funext hA_eq
    rw [heq_fn]
    exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin n)) (embed3ToNDCLM n)).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).flip (projNDTo3CLM n))).continuous.comp hA3_cont).sub
      continuous_const
  have hL_embed : ∀ v : EuclideanSpace ℝ (Fin 3),
      L (embed3ToNDCLM n v) = embed3ToNDCLM n (L3 v) := by
    intro v
    let w₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ TauCeti.dysonSeriesLeft A3 s v
    have hw₃_deriv : ∀ s : ℝ, HasDerivAt w₃ (A3 s (w₃ s)) s := fun s ↦
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) v).hasFDerivAt.comp_hasDerivAt
        s (TauCeti.hasDerivAt_dysonSeriesLeft hA3_cont s)
    let w : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ embed3ToNDCLM n (w₃ s)
    have hw_deriv : ∀ s : ℝ, HasDerivAt w (A s (w s)) s := fun s ↦ by
      have hd := (embed3ToNDCLM n).hasFDerivAt.comp_hasDerivAt s (hw₃_deriv s)
      refine hd.congr_deriv ?_
      simp only [w, hA_eq s, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, projNDTo3CLM_embed3ToNDCLM hn, sub_self, sub_zero]
    have heq := TauCeti.eq_dysonSeriesLeft_apply hA_cont hw_deriv T
    have hw0 : w 0 = embed3ToNDCLM n v := by simp [w, w₃]
    have hwT : w T = embed3ToNDCLM n (L3 v) := by
      simp [w, w₃, L3, monodromyCLM_eq_dysonSeriesLeft, A3]
    simpa only [L, monodromyCLM_eq_dysonSeriesLeft, A, hw0, hwT] using heq.symm
  have hL_tail : ∀ y : EuclideanSpace ℝ (Fin n),
      projNDTo3CLM n y = 0 → L y = Real.exp (-T) • y := by
    intro y hy
    let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Real.exp (-s) • y
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (A s (u s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa only [Function.comp_def, neg_one_smul] using
          (Real.hasDerivAt_exp (-s)).scomp s (hasDerivAt_neg s)
      refine (hexp.smul_const y).congr_deriv ?_
      simp only [u, hA_eq s, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, hy, map_zero, zero_sub, sub_zero,
        neg_smul, smul_neg]
    have heq := TauCeti.eq_dysonSeriesLeft_apply hA_cont hu_deriv T
    have hu0 : u 0 = y := by simp [u]
    simpa only [L, monodromyCLM_eq_dysonSeriesLeft, A, hu0, u] using heq.symm
  let bn := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bn bn L.toLinearMap
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b3 b3 L3.toLinearMap
  let σ : Fin 3 ⊕ Fin (n - 3) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have hsub : Matrix.reindex σ.symm σ.symm M =
      Matrix.fromBlocks M3 0 0
        (Matrix.diagonal (fun _ : Fin (n - 3) ↦ Real.exp (-T))) := by
    ext u v
    rcases u with i3 | ik <;> rcases v with j3 | jk
    · have hi : (σ (Sum.inl i3)).1 < 3 := i3.2
      have hvec : bn (σ (Sum.inl j3)) = embed3ToNDCLM n (b3 j3) := by
        ext r
        by_cases hr : r.1 < 3
        · rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_lt _ r hr, basisFun_toBasis_apply]
          simp [σ, Fin.ext_iff]
        · have hne : r ≠ σ (Sum.inl j3) := fun h ↦ hr (h ▸ j3.2)
          rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_not_lt _ r hr]
          simp only [hne, ↓reduceIte]
      simp only [M, M3, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        bn, b3, basisFun_toBasis_repr]
      rw [hvec, hL_embed, embed3ToNDCLM_apply_of_lt _ _ hi]
      exact congrArg (fun idx : Fin 3 ↦ (L3 (b3 j3)).ofLp idx) (Fin.ext rfl)
    · have hi : (σ (Sum.inl i3)).1 < 3 := i3.2
      have hproj : projNDTo3CLM n (bn (σ (Sum.inr jk))) = 0 := by
        ext r
        have hr : r.1 < n := lt_of_lt_of_le r.2 hn
        rw [projNDTo3CLM_apply_of_lt _ r hr, basisFun_toBasis_apply, WithLp.ofLp_zero,
          Pi.zero_apply]
        have hne : (⟨r.1, hr⟩ : Fin n) ≠ σ (Sum.inr jk) := by
          intro h
          have hv := congrArg Fin.val h
          simp [σ] at hv
          omega
        simp only [hne, ↓reduceIte]
      simp only [M, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, bn, basisFun_toBasis_repr]
      rw [hL_tail _ hproj]
      have hne : σ (Sum.inl i3) ≠ σ (Sum.inr jk) := σ.injective.ne Sum.inl_ne_inr
      change (Real.exp (-T) • (bn (σ (Sum.inr jk))).ofLp (σ (Sum.inl i3))) = 0
      rw [basisFun_toBasis_apply]
      simp only [hne, ↓reduceIte, smul_zero]
    · have hi : ¬ (σ (Sum.inr ik)).1 < 3 := by simp [σ]
      have hvec : bn (σ (Sum.inl j3)) = embed3ToNDCLM n (b3 j3) := by
        ext r
        by_cases hr : r.1 < 3
        · rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_lt _ r hr, basisFun_toBasis_apply]
          simp [σ, Fin.ext_iff]
        · have hne : r ≠ σ (Sum.inl j3) := fun h ↦ hr (h ▸ j3.2)
          rw [basisFun_toBasis_apply, embed3ToNDCLM_apply_of_not_lt _ r hr]
          simp only [hne, ↓reduceIte]
      simp only [M, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, bn, basisFun_toBasis_repr]
      rw [hvec, hL_embed, embed3ToNDCLM_apply_of_not_lt _ _ hi]
    · have hproj : projNDTo3CLM n (bn (σ (Sum.inr jk))) = 0 := by
        ext r
        have hr : r.1 < n := lt_of_lt_of_le r.2 hn
        rw [projNDTo3CLM_apply_of_lt _ r hr, basisFun_toBasis_apply, WithLp.ofLp_zero,
          Pi.zero_apply]
        have hne : (⟨r.1, hr⟩ : Fin n) ≠ σ (Sum.inr jk) := by
          intro h
          have hv := congrArg Fin.val h
          simp [σ] at hv
          omega
        simp only [hne, ↓reduceIte]
      simp only [M, σ, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe, bn, basisFun_toBasis_repr]
      rw [hL_tail _ hproj]
      change (Real.exp (-T) • (bn (σ (Sum.inr jk))).ofLp (σ (Sum.inr ik))) =
        if ik = jk then Real.exp (-T) else 0
      rw [basisFun_toBasis_apply]
      by_cases hik : ik = jk
      · subst hik
        simp
      · have hne : σ (Sum.inr ik) ≠ σ (Sum.inr jk) := σ.injective.ne (Sum.inr_injective.ne hik)
        simp only [hik, hne, ↓reduceIte, smul_zero]
  rw [← LinearMap.charpoly_toMatrix _ bn, ← LinearMap.charpoly_toMatrix _ b3]
  change M.charpoly = M3.charpoly * (X - C (Real.exp (-T))) ^ (n - 3)
  rw [← Matrix.charpoly_reindex σ.symm M, hsub, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_diagonal]
  simp

private lemma isMinimalPeriodicODESol_embed3ToND {n : ℕ} (hn : 3 ≤ n) (μ e T : ℝ)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsMinimalPeriodicODESol (hurwitzFamilyField μ e) T c) :
    IsMinimalPeriodicODESol (hurwitzFamilyFieldND n μ e) T (fun s ↦ embed3ToNDCLM n (c s)) := by
  refine ⟨hc.1, fun s ↦ by dsimp; rw [hc.2.1 s], fun S hS hperS ↦ hc.2.2.1 S hS fun s ↦ ?_,
    fun s ↦ ?_⟩
  · exact injective_embed3ToNDCLM hn (hperS s)
  · have hd := (embed3ToNDCLM n).hasFDerivAt.comp_hasDerivAt s (hc.2.2.2 s)
    simpa only [Function.comp_def, hurwitzFamilyFieldND_embed3ToNDCLM hn] using hd

private lemma isHyperbolicPeriodicOrbit_embed3ToND {n : ℕ} (hn : 3 ≤ n) (μ e T : ℝ)
    {γ : Set (EuclideanSpace ℝ (Fin 3))}
    (hγ : IsHyperbolicPeriodicOrbit (hurwitzFamilyField μ e) T γ) :
    IsHyperbolicPeriodicOrbit (hurwitzFamilyFieldND n μ e) T ((embed3ToNDCLM n) '' γ) := by
  obtain ⟨_, c₃, hc₃_min, hc₃_range, hmult1, hno_unit⟩ := hγ
  have hT_pos : 0 < T := hc₃_min.1
  have hexp_lt1 : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT_pos)
  have hexp_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have hexp_ne1 : (algebraMap ℝ ℂ) (Real.exp (-T)) ≠ 1 := by
    rw [← map_one (algebraMap ℝ ℂ)]
    exact (algebraMap ℝ ℂ).injective.ne hexp_lt1.ne
  refine ⟨(isPolynomialVectorField_hurwitzFamilyFieldND hn μ e).contDiff.of_le le_top,
    fun s ↦ embed3ToNDCLM n (c₃ s), isMinimalPeriodicODESol_embed3ToND hn μ e T hc₃_min,
    by change Set.range ((embed3ToNDCLM n) ∘ c₃) = _; rw [Set.range_comp, hc₃_range], ?_, ?_⟩
  · rw [charpoly_monodromy_embed3ToND hn μ e hc₃_min.isPeriodicODESol.continuous T,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.rootMultiplicity_mul]
    · have hzero_mult :
          ((X - C ((algebraMap ℝ ℂ) (Real.exp (-T)))) ^ (n - 3)).rootMultiplicity 1 = 0 := by
        rw [Polynomial.rootMultiplicity_eq_zero]
        intro h
        rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at h
        exact hexp_ne1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)).symm
      rw [hmult1, hzero_mult, add_zero]
    · refine mul_ne_zero ?_ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
      intro h0
      rw [h0, Polynomial.rootMultiplicity_zero] at hmult1
      omega
  · intro z hz hz1
    rw [charpoly_monodromy_embed3ToND hn μ e hc₃_min.isPeriodicODESol.continuous T,
      map_mul, map_pow, map_sub, aeval_X, aeval_C, mul_eq_zero] at hz
    rcases hz with hz3 | hz_tail
    · exact hno_unit z hz3 hz1
    · have hz_eq : z = (algebraMap ℝ ℂ) (Real.exp (-T)) :=
        sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz_tail)
      rw [hz_eq]
      change ‖(Real.exp (-T) : ℂ)‖ ≠ 1
      rw [Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
      exact hexp_lt1.ne

/-- **Hyperbolicity of the embedded inner periodic orbit `γ̃₁`** (`Remark \ref{rem-nD-vec-field}`)
in dimension `n ≥ 3`. -/
theorem isHyperbolicPeriodicOrbit_embed_innerPeriodicCircle {n : ℕ} (hn : 3 ≤ n)
    {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsHyperbolicPeriodicOrbit (hurwitzFamilyFieldND n μ e) (2 * Real.pi)
      ((embed3ToNDCLM n) '' innerPeriodicCircle) :=
  isHyperbolicPeriodicOrbit_embed3ToND hn μ e (2 * Real.pi)
    (isHyperbolicPeriodicOrbit_innerPeriodicCircle hμ e)

/-- **Saddle property of the embedded inner periodic orbit `γ̃₁`** (`Remark \ref{rem-nD-vec-field}`)
in dimension `n ≥ 3`. -/
theorem isSaddlePeriodicOrbit_embed_innerPeriodicCircle {n : ℕ} (hn : 3 ≤ n)
    {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsSaddlePeriodicOrbit (hurwitzFamilyFieldND n μ e) (2 * Real.pi)
      ((embed3ToNDCLM n) '' innerPeriodicCircle) := by
  obtain ⟨_, c₃, hc₃_min, hc₃_range, ⟨μs, hμs_root, hμs_lt⟩, ⟨μu, hμu_root, hμu_gt⟩⟩ :=
    isSaddlePeriodicOrbit_innerPeriodicCircle hμ e
  refine ⟨isHyperbolicPeriodicOrbit_embed_innerPeriodicCircle hn hμ e,
    fun s ↦ embed3ToNDCLM n (c₃ s),
    isMinimalPeriodicODESol_embed3ToND hn μ e (2 * Real.pi) hc₃_min,
    by change Set.range ((embed3ToNDCLM n) ∘ c₃) = _; rw [Set.range_comp, hc₃_range],
    ⟨μs, ?_, hμs_lt⟩, ⟨μu, ?_, hμu_gt⟩⟩
  · rw [charpoly_monodromy_embed3ToND hn μ e hc₃_min.isPeriodicODESol.continuous (2 * Real.pi),
      map_mul, hμs_root, zero_mul]
  · rw [charpoly_monodromy_embed3ToND hn μ e hc₃_min.isPeriodicODESol.continuous (2 * Real.pi),
      map_mul, hμu_root, zero_mul]

/-- **Hyperbolicity of the embedded outer periodic orbit `γ̃₂`** (`Remark \ref{rem-nD-vec-field}`)
in dimension `n ≥ 3`. -/
theorem isHyperbolicPeriodicOrbit_embed_outerPeriodicCircle {n : ℕ} (hn : 3 ≤ n)
    {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsHyperbolicPeriodicOrbit (hurwitzFamilyFieldND n μ e) (2 * Real.pi)
      ((embed3ToNDCLM n) '' outerPeriodicCircle) :=
  isHyperbolicPeriodicOrbit_embed3ToND hn μ e (2 * Real.pi)
    (isHyperbolicPeriodicOrbit_outerPeriodicCircle hμ e)

private lemma infDist_proj_le_infDist_embed {n : ℕ} (hn : 3 ≤ n)
    (γ : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin n)) :
    infDist (projNDTo3CLM n x) γ ≤ infDist x ((embed3ToNDCLM n) '' γ) := by
  by_cases hγ : γ.Nonempty
  · refine (Metric.le_infDist (hγ.image (embed3ToNDCLM n))).mpr fun y hy ↦ ?_
    obtain ⟨q, hq, rfl⟩ := hy
    have hle : infDist (projNDTo3CLM n x) γ ≤ dist (projNDTo3CLM n x) q :=
      Metric.infDist_le_dist_of_mem (x := projNDTo3CLM n x) hq
    have hlip : dist (projNDTo3CLM n x) q ≤ dist x (embed3ToNDCLM n q) := by
      rw [dist_eq_norm, dist_eq_norm]
      nth_rw 1 [← projNDTo3CLM_embed3ToNDCLM hn q]
      rw [← map_sub]
      exact norm_projNDTo3CLM_le hn (x - embed3ToNDCLM n q)
    exact hle.trans hlip
  · simp [Set.not_nonempty_iff_eq_empty.mp hγ]

private lemma infDist_embed_le_infDist_proj_add_tail {n : ℕ} (hn : 3 ≤ n)
    {γ : Set (EuclideanSpace ℝ (Fin 3))} (hγ : γ.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    infDist x ((embed3ToNDCLM n) '' γ) ≤
      infDist (projNDTo3CLM n x) γ + ‖x - embed3ToNDCLM n (projNDTo3CLM n x)‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq, hq_lt⟩ := (Metric.infDist_lt_iff hγ).mp
    (lt_add_of_pos_right (infDist (projNDTo3CLM n x) γ) hε)
  have hmem : embed3ToNDCLM n q ∈ (embed3ToNDCLM n) '' γ := ⟨q, hq, rfl⟩
  have htri : infDist x ((embed3ToNDCLM n) '' γ) ≤
      ‖x - embed3ToNDCLM n (projNDTo3CLM n x)‖ + dist (projNDTo3CLM n x) q := by
    calc infDist x ((embed3ToNDCLM n) '' γ)
        ≤ dist x (embed3ToNDCLM n q) := Metric.infDist_le_dist_of_mem (x := x) hmem
      _ ≤ dist x (embed3ToNDCLM n (projNDTo3CLM n x)) +
            dist (embed3ToNDCLM n (projNDTo3CLM n x)) (embed3ToNDCLM n q) := dist_triangle _ _ _
      _ = ‖x - embed3ToNDCLM n (projNDTo3CLM n x)‖ + dist (projNDTo3CLM n x) q := by
          rw [dist_eq_norm]
          congr 1
          rw [dist_eq_norm, ← map_sub, norm_embed3ToNDCLM hn, dist_eq_norm]
  linarith

private lemma tail_norm_le_infDist_embed {n : ℕ} (hn : 3 ≤ n)
    {γ : Set (EuclideanSpace ℝ (Fin 3))} (hγ : γ.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - embed3ToNDCLM n (projNDTo3CLM n x)‖ ≤ infDist x ((embed3ToNDCLM n) '' γ) := by
  refine (Metric.le_infDist (hγ.image (embed3ToNDCLM n))).mpr fun y hy ↦ ?_
  obtain ⟨q, _, rfl⟩ := hy
  rw [dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i.1 < 3
  · simp only [PiLp.sub_apply, embed3ToNDCLM_apply_of_lt _ i hi,
      projNDTo3CLM_apply_of_lt _ ⟨i.1, hi⟩ (lt_of_lt_of_le hi hn), sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · simp [hi]

/-- **Orbital Lyapunov and local asymptotic stability of `γ̃₂`** (`Remark \ref{rem-nD-vec-field}`)
in dimension `n ≥ 3`. -/
theorem isLocallyAsymptoticallyStableOrbit_embed_outerPeriodicCircle {n : ℕ} (hn : 3 ≤ n)
    {μ : ℝ} (hμ : 0 < μ) (e : ℝ) :
    IsLocallyAsymptoticallyStableOrbit (hurwitzFamilyFieldND n μ e)
      ((embed3ToNDCLM n) '' outerPeriodicCircle) := by
  have hlas3 := isLocallyAsymptoticallyStableOrbit_outerPeriodicCircle hμ e
  have houter_ne : outerPeriodicCircle.Nonempty :=
    ⟨outerPeriodicTrajectory 0, range_outerPeriodicTrajectory ▸ mem_range_self 0⟩
  have hnonconst_nd : IsNonconstPeriodicOrbit (hurwitzFamilyFieldND n μ e)
      ((embed3ToNDCLM n) '' outerPeriodicCircle) :=
    (isHyperbolicPeriodicOrbit_embed_outerPeriodicCircle hn hμ e).isNonconstPeriodicOrbit
  have hlyap : IsOrbitallyLyapunovStable (hurwitzFamilyFieldND n μ e)
      ((embed3ToNDCLM n) '' outerPeriodicCircle) := by
    refine ⟨hnonconst_nd, fun ε hε ↦ ?_⟩
    obtain ⟨δ₃, hδ₃_pos, hstab₃⟩ := hlas3.1.2 (ε / 2) (half_pos hε)
    refine ⟨min δ₃ (ε / 2), lt_min hδ₃_pos (half_pos hε), fun τ hτ x hx hinit t ht ↦ ?_⟩
    let x₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ projNDTo3CLM n (x s)
    have hx₃_sol : IsLocalForwardODESol (hurwitzFamilyField μ e) univ (x₃ 0) τ x₃ :=
      ⟨hτ, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        have hd := (projNDTo3CLM n).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
        simpa only [Function.comp_def, x₃, projNDTo3CLM_hurwitzFamilyFieldND hn] using hd⟩
    have hx₃_init : infDist (x₃ 0) outerPeriodicCircle < δ₃ :=
      (infDist_proj_le_infDist_embed hn outerPeriodicCircle (x 0)).trans_lt
        (hinit.trans_le (min_le_left _ _))
    have hx₃_t : infDist (x₃ t) outerPeriodicCircle < ε / 2 :=
      hstab₃ τ hτ x₃ hx₃_sol hx₃_init t ht
    have htail_t : ‖x t - embed3ToNDCLM n (x₃ t)‖ ≤ ‖x 0 - embed3ToNDCLM n (x₃ 0)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 < 3
      · simp only [x₃, PiLp.sub_apply, embed3ToNDCLM_apply_of_lt _ i hi,
          projNDTo3CLM_apply_of_lt _ ⟨i.1, hi⟩ (lt_of_lt_of_le hi hn), sub_self, le_rfl]
      · have hti := tail_coord_eq_mul_exp_neg (fun s hs ↦ hx.hasDerivWithinAt hs)
          i hi Subset.rfl ht
        simp only [x₃, PiLp.sub_apply, embed3ToNDCLM_apply_of_not_lt _ i hi, sub_zero, hti]
        have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
        have hmul : |x 0 i| * Real.exp (-t) ≤ |x 0 i| * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
        rw [mul_one] at hmul
        calc (x 0 i * Real.exp (-t)) ^ 2 = (|x 0 i| * Real.exp (-t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]
          _ ≤ (|x 0 i|) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
          _ = x 0 i ^ 2 := sq_abs _
    have htail_init : ‖x 0 - embed3ToNDCLM n (x₃ 0)‖ < ε / 2 :=
      (tail_norm_le_infDist_embed hn houter_ne (x 0)).trans_lt (hinit.trans_le (min_le_right _ _))
    have hbound := infDist_embed_le_infDist_proj_add_tail hn houter_ne (x t)
    dsimp only [x₃] at hx₃_t htail_t htail_init
    linarith
  obtain ⟨δ₃_att, hδ₃_att_pos, hexist₃, hatt₃⟩ := hlas3.2
  refine ⟨hlyap, δ₃_att, hδ₃_att_pos, fun x₀ hx₀ ↦ ?_, fun x hx hinit ↦ ?_⟩
  · have hx₃₀ : infDist (projNDTo3CLM n x₀) outerPeriodicCircle < δ₃_att :=
      (infDist_proj_le_infDist_embed hn outerPeriodicCircle x₀).trans_lt hx₀
    obtain ⟨γ₃, hγ₃0, _, hγ₃_deriv⟩ := hexist₃ (projNDTo3CLM n x₀) hx₃₀
    let tail₀ : EuclideanSpace ℝ (Fin n) := x₀ - embed3ToNDCLM n (projNDTo3CLM n x₀)
    have htail₀_proj : projNDTo3CLM n tail₀ = 0 := by
      simp [tail₀, projNDTo3CLM_embed3ToNDCLM hn]
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ embed3ToNDCLM n (γ₃ t) + Real.exp (-t) • tail₀
    refine ⟨γ, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · simp [γ, tail₀, hγ₃0]
    · have h1 : HasDerivWithinAt (fun s ↦ embed3ToNDCLM n (γ₃ s))
          (embed3ToNDCLM n (hurwitzFamilyField μ e (γ₃ t))) (Ici 0) t := by
        have hd := (embed3ToNDCLM n).hasFDerivAt.comp_hasDerivWithinAt t (hγ₃_deriv t ht)
        simpa only [Function.comp_def] using hd
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s) • tail₀)
          ((-Real.exp (-t)) • tail₀) (Ici 0) t := by
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
          simpa only [Function.comp_def, neg_one_smul, smul_eq_mul, neg_one_mul] using
            (Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_neg t)
        exact (hexp.smul_const tail₀).hasDerivWithinAt
      refine (h1.add h2).congr_deriv ?_
      have hproj_γ : projNDTo3CLM n (γ t) = γ₃ t := by
        simp [γ, map_add, projNDTo3CLM_embed3ToNDCLM hn, map_smul, htail₀_proj]
      rw [hurwitzFamilyFieldND_def, hproj_γ]
      dsimp only [γ]
      rw [neg_smul]
      abel
  · let x₃ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ projNDTo3CLM n (x s)
    have hx₃_glob : IsGlobalForwardODESol (hurwitzFamilyField μ e) univ (x₃ 0) x₃ :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        have hd := (projNDTo3CLM n).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
        simpa only [Function.comp_def, x₃, projNDTo3CLM_hurwitzFamilyFieldND hn] using hd⟩
    have hx₃_init : infDist (x₃ 0) outerPeriodicCircle < δ₃_att :=
      (infDist_proj_le_infDist_embed hn outerPeriodicCircle (x 0)).trans_lt hinit
    have hx₃_tend := hatt₃ x₃ hx₃_glob hx₃_init
    rw [tendsto_iff_norm_sub_tendsto_zero] at hx₃_tend ⊢
    have hx₃_norm : Tendsto (fun t ↦ infDist (x₃ t) outerPeriodicCircle) atTop (𝓝 0) := by
      simpa only [sub_zero, Real.norm_of_nonneg infDist_nonneg] using hx₃_tend
    have htail_norm :
        Tendsto (fun t ↦ ‖x 0 - embed3ToNDCLM n (x₃ 0)‖ * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_const_nhds (x := ‖x 0 - embed3ToNDCLM n (x₃ 0)‖)).mul
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hx₃_norm.add htail_norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [sub_zero, Real.norm_of_nonneg infDist_nonneg]
    have htail_t : ‖x t - embed3ToNDCLM n (x₃ t)‖ ≤
        ‖x 0 - embed3ToNDCLM n (x₃ 0)‖ * Real.exp (-t) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq]
      have hexp_sq : (‖x 0 - embed3ToNDCLM n (x₃ 0)‖ * Real.exp (-t)) ^ 2 =
          ∑ i : Fin n, ((x 0 - embed3ToNDCLM n (x₃ 0)) i * Real.exp (-t)) ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 < 3
      · simp only [x₃, PiLp.sub_apply, embed3ToNDCLM_apply_of_lt _ i hi,
          projNDTo3CLM_apply_of_lt _ ⟨i.1, hi⟩ (lt_of_lt_of_le hi hn), sub_self]
        rw [zero_pow (by decide)]
        exact sq_nonneg _
      · have hti := tail_coord_eq_mul_exp_neg (fun s hs ↦ hx.hasDerivWithinAt hs)
          i hi Icc_subset_Ici_self ⟨ht, le_rfl⟩
        rw [PiLp.sub_apply, embed3ToNDCLM_apply_of_not_lt _ i hi, sub_zero, hti,
          PiLp.sub_apply, embed3ToNDCLM_apply_of_not_lt _ i hi, sub_zero]
    calc infDist (x t) ((embed3ToNDCLM n) '' outerPeriodicCircle)
        ≤ infDist (projNDTo3CLM n (x t)) outerPeriodicCircle +
            ‖x t - embed3ToNDCLM n (projNDTo3CLM n (x t))‖ :=
          infDist_embed_le_infDist_proj_add_tail hn houter_ne (x t)
      _ ≤ infDist (x₃ t) outerPeriodicCircle +
            ‖x 0 - embed3ToNDCLM n (x₃ 0)‖ * Real.exp (-t) :=
          add_le_add le_rfl htail_t

/-- **Remark 1 (, `n > 3`)**: for every `n > 3` and `(μ, e) ∈ U`, the
suspended polynomial vector field `F̃_{μ,e}(x, y) = (F_{μ,e}(x), -y)` on `ℝⁿ` is Hurwitz
everywhere, has `0` as its unique equilibrium (locally asymptotically stable), and possesses
**exact** two non-constant periodic orbits `γ̃₁ = embed3ToNDCLM n '' γ₁` and
`γ̃₂ = embed3ToNDCLM n '' γ₂`, both minimal-period `2π`-periodic and hyperbolic, with `γ̃₁` of
saddle type and `γ̃₂` locally asymptotically stable. -/
theorem remark_nD_vector_field {n : ℕ} (hn : 3 < n) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ((1 / 1000 : ℝ), (1 / 10 : ℝ)) ∈ U ∧
      U ⊆ Ioo (0 : ℝ) (1 / 500) ×ˢ Ioo (0 : ℝ) (1 / 6) ∧
      ∀ p ∈ U,
        IsPolynomialVectorField (hurwitzFamilyFieldND n p.1 p.2) ∧
        IsHurwitzVectorField (hurwitzFamilyFieldND n p.1 p.2) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), hurwitzFamilyFieldND n p.1 p.2 x = 0 ↔ x = 0) ∧
        IsLocallyAsymptoticallyStable (hurwitzFamilyFieldND n p.1 p.2) 0 ∧
        IsHyperbolicPeriodicOrbit (hurwitzFamilyFieldND n p.1 p.2) (2 * Real.pi)
          ((embed3ToNDCLM n) '' innerPeriodicCircle) ∧
        IsSaddlePeriodicOrbit (hurwitzFamilyFieldND n p.1 p.2) (2 * Real.pi)
          ((embed3ToNDCLM n) '' innerPeriodicCircle) ∧
        IsHyperbolicPeriodicOrbit (hurwitzFamilyFieldND n p.1 p.2) (2 * Real.pi)
          ((embed3ToNDCLM n) '' outerPeriodicCircle) ∧
        IsLocallyAsymptoticallyStableOrbit (hurwitzFamilyFieldND n p.1 p.2)
          ((embed3ToNDCLM n) '' outerPeriodicCircle) ∧
        ∀ Γ : Set (EuclideanSpace ℝ (Fin n)),
          IsNonconstPeriodicOrbit (hurwitzFamilyFieldND n p.1 p.2) Γ →
            Γ = (embed3ToNDCLM n) '' innerPeriodicCircle ∨
              Γ = (embed3ToNDCLM n) '' outerPeriodicCircle := by
  obtain ⟨U, hU_open, hbase_mem, hU_sub, hU3⟩ := main_theorem
  refine ⟨U, hU_open, hbase_mem, hU_sub, fun p hp ↦ ?_⟩
  obtain ⟨hμ0, hμ1⟩ := (hU_sub hp).1
  obtain ⟨_, hhurw3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hU3 p hp
  exact ⟨isPolynomialVectorField_hurwitzFamilyFieldND hn.le p.1 p.2,
    isHurwitzVectorField_hurwitzFamilyFieldND hn.le hhurw3,
    hurwitzFamilyFieldND_eq_zero_iff hn.le hμ0 p.2,
    isLocallyAsymptoticallyStable_hurwitzFamilyFieldND_zero hn.le hμ0 p.2,
    isHyperbolicPeriodicOrbit_embed_innerPeriodicCircle hn.le hμ0 p.2,
    isSaddlePeriodicOrbit_embed_innerPeriodicCircle hn.le hμ0 p.2,
    isHyperbolicPeriodicOrbit_embed_outerPeriodicCircle hn.le hμ0 p.2,
    isLocallyAsymptoticallyStableOrbit_embed_outerPeriodicCircle hn.le hμ0 p.2,
    eq_embed_inner_or_outer_of_isNonconstPeriodicOrbit_ND hn.le hμ0 (by linarith)⟩

/-- **Failure of the Markus–Yamabe conjecture in every dimension `n ≥ 3`**: for all `n ≥ 3`,
`MarkusYamabeProperty n` is false. -/
theorem not_markusYamabeProperty_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ MarkusYamabeProperty n := by
  intro hmy
  obtain ⟨U, _, hbase_mem, _, hU3⟩ := main_theorem
  obtain ⟨_, hhurw3, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hU3 _ hbase_mem
  have hpoly := isPolynomialVectorField_hurwitzFamilyFieldND hn (1 / 1000) (1 / 10)
  have hhurw := isHurwitzVectorField_hurwitzFamilyFieldND hn hhurw3
  have heq0 :=
    (hurwitzFamilyFieldND_eq_zero_iff hn (by norm_num : (0 : ℝ) < 1 / 1000) (1 / 10) 0).mpr rfl
  have hgas := (hmy (hurwitzFamilyFieldND n (1 / 1000) (1 / 10)) hpoly.contDiff heq0 hhurw).2
  have hper : IsNonconstPeriodicOrbit (hurwitzFamilyFieldND n (1 / 1000) (1 / 10))
      ((embed3ToNDCLM n) '' innerPeriodicCircle) := by
    refine ⟨2 * Real.pi, fun t ↦ embed3ToNDCLM n (innerPeriodicTrajectory t), ?_, ?_⟩
    · have hmin := isMinimalPeriodicODESol_innerPeriodicTrajectory (1 / 1000) (1 / 10)
      refine ⟨hmin.1, fun t ↦ by dsimp; rw [hmin.2.1 t], ?_, fun t ↦ ?_⟩
      · obtain ⟨t₁, t₂, hne⟩ := hmin.isPeriodicODESol.2.2.1
        exact ⟨t₁, t₂, fun h ↦ hne (injective_embed3ToNDCLM hn h)⟩
      · have hd := (embed3ToNDCLM n).hasFDerivAt.comp_hasDerivAt t (hmin.2.2.2 t)
        simpa only [Function.comp_def, hurwitzFamilyFieldND_embed3ToNDCLM hn] using hd
    · change Set.range ((embed3ToNDCLM n) ∘ innerPeriodicTrajectory) = _
      rw [Set.range_comp, range_innerPeriodicTrajectory]
  exact not_isGloballyAsymptoticallyStableIn_univ_of_isNonconstPeriodicOrbit hper 0 hgas

end HigherDimensionalSuspension

/-! ### 3. Origin Jacobian Spectrum (Section 3) and Cylindrical Nullclines (Section 4) -/

section BenchmarksAndNullclines

/-- **Characteristic polynomial of `DF_{μ,e}(0)`** (`arXiv:2610.09176v1`, Section 3, line 625):
`(λ + 1) ((λ + 100 μ / 21)² + 1)`, whose eigenvalues are `-1` and `-100 μ / 21 ± i`
(`-1` and `-1/210 ± i` at `μ₀ = 1/1000`). -/
theorem charpoly_fderiv_hurwitzFamilyField_zero (μ e : ℝ) :
    ((fderiv ℝ (hurwitzFamilyField μ e) 0 :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly =
      (X + C 1) * ((X + C (100 * μ / 21)) ^ 2 + C 1) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  rw [h0, charpoly_fderiv_hurwitzFamilyField_xz, charCoeff2_def, charCoeff1_def, charCoeff0_def,
    auxPolyG_def, auxPolyF1_def, auxPolyF2_def, auxPolyF3_def, auxPolyF4_def]
  have hc2 : (1 + μ * (6 * ((0 : ℝ) ^ 2 - 125 / 63) ^ 2 + 800 * 0 ^ 2 / 21 - 18650 / 1323)) =
      1 + 2 * (100 * μ / 21) := by ring
  have hc1 : (1 / 100 * (2 * e * (0 : ℝ) ^ 2 + (e * 0 ^ 2 + 10 * e * 0 + 10)) *
        (e * 0 ^ 2 + 10 * e * 0 + 10) +
      μ / 21 * (126 * 0 ^ 4 - 160 * 0 ^ 2 * 0 - 500 * 0 ^ 2 + 800 * 0 ^ 2 + 200) +
      5 * μ ^ 2 / 441 * (21 * 0 ^ 4 - 75 * 0 ^ 2 + 80 * 0 ^ 2 + 20) *
        (21 * 0 ^ 4 - 125 * 0 ^ 2 + 400 * 0 ^ 2 + 100)) =
      1 + 2 * (100 * μ / 21) + (100 * μ / 21) ^ 2 := by ring
  have hc0 : (1 / 100 * (e * (0 : ℝ) ^ 2 + 10 * e * 0 + 10) ^ 2 +
      5 * μ ^ 2 / 441 * (21 * 0 ^ 4 - 125 * 0 ^ 2 + 400 * 0 ^ 2 + 100) *
        (21 * 0 ^ 4 - 32 * 0 ^ 2 * 0 - 75 * 0 ^ 2 + 80 * 0 ^ 2 + 20)) =
      1 + (100 * μ / 21) ^ 2 := by ring
  rw [hc2, hc1, hc0]
  simp only [C_add, C_mul, C_pow, map_one, map_ofNat]
  ring

/-- **Nullcline intersections of `X_μ(r, z)`** (`arXiv:2610.09176v1`, Section 4, Figure 2):
for `0 < μ` and `0 < r`, the nullclines `{-z - r² / 10 = 0}` and
`{21 r⁴ - 125 r² + 400 z² + 100 = 0}` intersect exclusively at `q₁ = (1, -1/10)` and
`q₂ = (2, -2/5)`. -/
theorem reducedPlanarField_nullcline_intersections {μ : ℝ} (hμ : 0 < μ) {r z : ℝ} (hr : 0 < r) :
    (-z - r ^ 2 / 10 = 0 ∧ 21 * r ^ 4 - 125 * r ^ 2 + 400 * z ^ 2 + 100 = 0) ↔
      (r = 1 ∧ z = -1 / 10) ∨ (r = 2 ∧ z = -2 / 5) := by
  rw [← reducedPlanarField_eq_zero_of_pos hμ hr]
  constructor
  · rintro ⟨hz, hr_eq⟩
    ext i; fin_cases i
    · simp [hr_eq]
    · simp [hz]
  · intro hzero
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hzero
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hzero
    simp only [reducedPlanarField_apply_zero, reducedPlanarField_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hcoeff : -(μ * r / 21) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact ⟨h1, (mul_eq_zero.mp h0).resolve_left hcoeff⟩

end BenchmarksAndNullclines

end Papers.arxiv_2610_09176

end
