module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2605_03285.DoublyRobust
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Simulation Table 1 Data-Generating Processes and Doubly Robust Specification

Formalizes the Section 4.1 (`sec:sim`, Table 1 `tab:dgp`) data-generating configurations DGP 1–8
and Section 3.1 working parametric nuisance models for *Causal Small Area Estimation with
Survey-only Covariates* (`arXiv:2605.03285`):

- `DgpCovarMode`, `dgpCovarApply`, `dgpCovarModes`: linear vs quadratic `(X, Z)` covariate
  modes across DGPs 1–8.
- `dgpOutcomeFn`, `dgpPropensityFn`, `dgpAreaProbFn`: true outcome, treatment propensity, and
  multinomial area-assignment models in Section 4.1.
- `workingLinearModel`, `workingLogisticModel`, `workingMultinomialModel`: Section 3.1 working
  parametric models.
- `dgp_dr_condition_iff`: exact equivalence showing DGPs 1–5 satisfy the doubly robust
  specification condition of Theorem 1 under Section 3.1 working models, whereas DGPs 6–8 do not.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 3.1: `workingLinearModel`, `workingLogisticModel`, `workingMultinomialModel`.
- Section 4.1 (`sec:sim`, Table 1): `DgpCovarMode`, `dgpCovarApply`,
  `dgpCovarModes`, `dgpOutcomeFn`, `dgpPropensityFn`, `dgpAreaProbFn`, `dgp_dr_condition_iff`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2605_03285

public section

section SimulationTable1

/-- Covariate mode in Table 1 (`sec:sim`, `tab:dgp`): linear in `(X, Z)` vs quadratic in
`(X^2, Z^2)`. -/
inductive DgpCovarMode : Type
  | linear
  | quadratic
  deriving DecidableEq, Repr

/-- Covariate pair map associated to `DgpCovarMode` on scalar `(x, z)`. -/
@[expose] def dgpCovarApply : DgpCovarMode → ℝ × ℝ → ℝ × ℝ
  | .linear, p => p
  | .quadratic, p => (p.1 ^ 2, p.2 ^ 2)

/-- Definitional equality for `dgpCovarApply`. -/
theorem dgpCovarApply_def (m : DgpCovarMode) (p : ℝ × ℝ) :
    dgpCovarApply m p = match m with
      | .linear => p
      | .quadratic => (p.1 ^ 2, p.2 ^ 2) := by
  cases m <;> rfl

/-- Table 1 covariate configurations `(D_Y, D_T, D_A)` for DGPs 1–8 (`tab:dgp`). -/
@[expose] def dgpCovarModes : Fin 8 → DgpCovarMode × DgpCovarMode × DgpCovarMode
  | 0 => (.linear, .linear, .linear)
  | 1 => (.linear, .quadratic, .linear)
  | 2 => (.linear, .linear, .quadratic)
  | 3 => (.linear, .quadratic, .quadratic)
  | 4 => (.quadratic, .linear, .linear)
  | 5 => (.quadratic, .linear, .quadratic)
  | 6 => (.quadratic, .quadratic, .linear)
  | 7 => (.quadratic, .quadratic, .quadratic)

/-- Definitional equality for `dgpCovarModes`. -/
theorem dgpCovarModes_def (i : Fin 8) :
    dgpCovarModes i = match i with
      | 0 => (.linear, .linear, .linear)
      | 1 => (.linear, .quadratic, .linear)
      | 2 => (.linear, .linear, .quadratic)
      | 3 => (.linear, .quadratic, .quadratic)
      | 4 => (.quadratic, .linear, .linear)
      | 5 => (.quadratic, .linear, .quadratic)
      | 6 => (.quadratic, .quadratic, .linear)
      | 7 => (.quadratic, .quadratic, .quadratic) := by
  fin_cases i <;> rfl

/-- True outcome regression `f_t(D)` in Section 4.1 (`main.tex:805`). -/
@[expose] def dgpOutcomeFn (t : Bool) (d : ℝ × ℝ) : ℝ :=
  if t then 2 + d.1 + 1.4 * d.2 else 1 + 0.5 * d.1 + 0.7 * d.2

/-- Definitional equality for `dgpOutcomeFn`. -/
theorem dgpOutcomeFn_def (t : Bool) (d : ℝ × ℝ) :
    dgpOutcomeFn t d = if t then 2 + d.1 + 1.4 * d.2 else 1 + 0.5 * d.1 + 0.7 * d.2 := rfl

/-- True logistic propensity `f_T(D)` in Section 4.1 (`main.tex:806`). -/
@[expose] noncomputable def dgpPropensityFn (d : ℝ × ℝ) : ℝ :=
  Real.exp (-0.2 + 0.4 * d.1 + 0.4 * d.2) / (1 + Real.exp (-0.2 + 0.4 * d.1 + 0.4 * d.2))

/-- Definitional equality for `dgpPropensityFn`. -/
theorem dgpPropensityFn_def (d : ℝ × ℝ) :
    dgpPropensityFn d =
      Real.exp (-0.2 + 0.4 * d.1 + 0.4 * d.2) /
        (1 + Real.exp (-0.2 + 0.4 * d.1 + 0.4 * d.2)) := rfl

/-- True multinomial-logistic area probability `f_A(j | D)` (`main.tex:807`). -/
@[expose] noncomputable def dgpAreaProbFn {J : ℕ} (α : Fin J → ℝ × ℝ × ℝ) (j : Fin J)
    (d : ℝ × ℝ) : ℝ :=
  Real.exp ((α j).1 + (α j).2.1 * d.1 + (α j).2.2 * d.2) /
    ∑ l : Fin J, Real.exp ((α l).1 + (α l).2.1 * d.1 + (α l).2.2 * d.2)

/-- Definitional equality for `dgpAreaProbFn`. -/
theorem dgpAreaProbFn_def {J : ℕ} (α : Fin J → ℝ × ℝ × ℝ) (j : Fin J) (d : ℝ × ℝ) :
    dgpAreaProbFn α j d =
      Real.exp ((α j).1 + (α j).2.1 * d.1 + (α j).2.2 * d.2) /
        ∑ l : Fin J, Real.exp ((α l).1 + (α l).2.1 * d.1 + (α l).2.2 * d.2) := rfl

/-- Working linear-in-`(X, Z)` outcome model from Section 3.1 (`main.tex:566`). -/
@[expose] def workingLinearModel (β : Bool → ℝ × ℝ × ℝ) (t : Bool) (x z : ℝ) : ℝ :=
  (β t).1 + (β t).2.1 * x + (β t).2.2 * z

/-- Definitional equality for `workingLinearModel`. -/
theorem workingLinearModel_def (β : Bool → ℝ × ℝ × ℝ) (t : Bool) (x z : ℝ) :
    workingLinearModel β t x z = (β t).1 + (β t).2.1 * x + (β t).2.2 * z := rfl

/-- Working logistic propensity model from Section 3.1 (`main.tex:567-568`). -/
@[expose] noncomputable def workingLogisticModel (γ : ℝ × ℝ × ℝ) (x z : ℝ) : ℝ :=
  Real.exp (γ.1 + γ.2.1 * x + γ.2.2 * z) / (1 + Real.exp (γ.1 + γ.2.1 * x + γ.2.2 * z))

/-- Definitional equality for `workingLogisticModel`. -/
theorem workingLogisticModel_def (γ : ℝ × ℝ × ℝ) (x z : ℝ) :
    workingLogisticModel γ x z =
      Real.exp (γ.1 + γ.2.1 * x + γ.2.2 * z) /
        (1 + Real.exp (γ.1 + γ.2.1 * x + γ.2.2 * z)) := rfl

/-- Working multinomial-logistic area model from Section 3.1 (`main.tex:570-571`). -/
@[expose] noncomputable def workingMultinomialModel {J : ℕ} (α : Fin J → ℝ × ℝ × ℝ)
    (j : Fin J) (x z : ℝ) : ℝ :=
  Real.exp ((α j).1 + (α j).2.1 * x + (α j).2.2 * z) /
    ∑ l : Fin J, Real.exp ((α l).1 + (α l).2.1 * x + (α l).2.2 * z)

/-- Definitional equality for `workingMultinomialModel`. -/
theorem workingMultinomialModel_def {J : ℕ} (α : Fin J → ℝ × ℝ × ℝ) (j : Fin J)
    (x z : ℝ) :
    workingMultinomialModel α j x z =
      Real.exp ((α j).1 + (α j).2.1 * x + (α j).2.2 * z) /
        ∑ l : Fin J, Real.exp ((α l).1 + (α l).2.1 * x + (α l).2.2 * z) := rfl

private lemma not_quadratic_eq_affine {a b d : ℝ} (hd : d ≠ 0) :
    ∃ x : ℝ, d * x ^ 2 ≠ a + b * x := by
  by_cases h1 : d * (-1 : ℝ) ^ 2 = a + b * (-1)
  · by_cases h0 : d * (0 : ℝ) ^ 2 = a + b * 0
    · by_cases hp : d * (1 : ℝ) ^ 2 = a + b * 1
      · exact False.elim (hd (by linarith))
      · exact ⟨1, hp⟩
    · exact ⟨0, h0⟩
  · exact ⟨-1, h1⟩

private lemma dgpPropensityFn_injective :
    Function.Injective (fun u : ℝ ↦ Real.exp u / (1 + Real.exp u)) := by
  intro u v huv
  have hu : 0 < 1 + Real.exp u := by positivity
  have hv : 0 < 1 + Real.exp v := by positivity
  have h1 : Real.exp u * (1 + Real.exp v) = Real.exp v * (1 + Real.exp u) :=
    (div_eq_div_iff hu.ne' hv.ne').mp huv
  exact Real.exp_injective (by linarith)

/-- Exact characterization of Table 1 (`tab:dgp`, `main.tex:824`): under non-trivial area
parameters (`α j` vs `α k` with distinct slope in `x` or `z`), DGPs 1–5 (`i.val < 5`) admit
working Section 3.1 parameters satisfying the doubly robust specification condition of Theorem 1,
whereas DGPs 6–8 (`5 ≤ i.val`) do not. -/
theorem dgp_dr_condition_iff {J : ℕ} {α : Fin J → ℝ × ℝ × ℝ} {j k : Fin J}
    (hdiff : (α j).2.1 ≠ (α k).2.1 ∨ (α j).2.2 ≠ (α k).2.2) (i : Fin 8) :
    ((∃ β : Bool → ℝ × ℝ × ℝ, ∀ t x z,
        workingLinearModel β t x z = dgpOutcomeFn t (dgpCovarApply (dgpCovarModes i).1 (x, z))) ∨
      ((∃ γ : ℝ × ℝ × ℝ, ∀ x z,
          workingLogisticModel γ x z =
            dgpPropensityFn (dgpCovarApply (dgpCovarModes i).2.1 (x, z))) ∧
        (∃ αh : Fin J → ℝ × ℝ × ℝ, ∀ l x z,
          workingMultinomialModel αh l x z =
            dgpAreaProbFn α l (dgpCovarApply (dgpCovarModes i).2.2 (x, z))))) ↔
      i.val < 5 := by
  have hlin_y : ∃ β : Bool → ℝ × ℝ × ℝ, ∀ t x z,
      workingLinearModel β t x z = dgpOutcomeFn t (dgpCovarApply .linear (x, z)) := by
    refine ⟨fun t ↦ if t then (2, 1, 1.4) else (1, 0.5, 0.7), fun t x z ↦ ?_⟩
    cases t <;> simp [workingLinearModel, dgpOutcomeFn, dgpCovarApply]
  have hno_y : ¬ ∃ β : Bool → ℝ × ℝ × ℝ, ∀ t x z,
      workingLinearModel β t x z = dgpOutcomeFn t (dgpCovarApply .quadratic (x, z)) := by
    rintro ⟨β, hβ⟩
    obtain ⟨x, hx⟩ := not_quadratic_eq_affine (a := (β true).1 + (β true).2.2 * 0 - 2)
      (b := (β true).2.1) (d := 1) one_ne_zero
    have hpt := hβ true x 0
    simp only [workingLinearModel, dgpOutcomeFn, dgpCovarApply, ↓reduceIte, mul_zero, add_zero]
      at hpt
    exact hx (by linarith)
  have hlin_e : ∃ γ : ℝ × ℝ × ℝ, ∀ x z,
      workingLogisticModel γ x z = dgpPropensityFn (dgpCovarApply .linear (x, z)) := by
    refine ⟨(-0.2, 0.4, 0.4), fun x z ↦ ?_⟩
    simp [workingLogisticModel, dgpPropensityFn, dgpCovarApply]
  have hno_e : ¬ ∃ γ : ℝ × ℝ × ℝ, ∀ x z,
      workingLogisticModel γ x z = dgpPropensityFn (dgpCovarApply .quadratic (x, z)) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨x, hx⟩ := not_quadratic_eq_affine (a := γ.1 + 0.2) (b := γ.2.1) (d := 0.4)
      (by norm_num)
    have hpt := dgpPropensityFn_injective (hγ x 0)
    simp only [dgpCovarApply, mul_zero, add_zero] at hpt
    exact hx (by linarith)
  have hlin_a : ∃ αh : Fin J → ℝ × ℝ × ℝ, ∀ l x z,
      workingMultinomialModel αh l x z = dgpAreaProbFn α l (dgpCovarApply .linear (x, z)) := by
    refine ⟨α, fun l x z ↦ ?_⟩
    simp [workingMultinomialModel, dgpAreaProbFn, dgpCovarApply]
  have hno_a : ¬ ∃ αh : Fin J → ℝ × ℝ × ℝ, ∀ l x z,
      workingMultinomialModel αh l x z = dgpAreaProbFn α l (dgpCovarApply .quadratic (x, z)) := by
    rintro ⟨αh, hαh⟩
    have hratio (x z : ℝ) :
        ((αh j).1 - (αh k).1) + ((αh j).2.1 - (αh k).2.1) * x +
          ((αh j).2.2 - (αh k).2.2) * z =
        ((α j).1 - (α k).1) + ((α j).2.1 - (α k).2.1) * x ^ 2 +
          ((α j).2.2 - (α k).2.2) * z ^ 2 := by
      have hj := hαh j x z
      have hk := hαh k x z
      simp only [workingMultinomialModel, dgpAreaProbFn, dgpCovarApply] at hj hk
      have hden_pos1 : 0 < ∑ l : Fin J, Real.exp ((αh l).1 + (αh l).2.1 * x + (αh l).2.2 * z) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      have hden_pos2 : 0 < ∑ l : Fin J,
          Real.exp ((α l).1 + (α l).2.1 * x ^ 2 + (α l).2.2 * z ^ 2) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      have hq : Real.exp ((αh j).1 + (αh j).2.1 * x + (αh j).2.2 * z) /
          Real.exp ((αh k).1 + (αh k).2.1 * x + (αh k).2.2 * z) =
          Real.exp ((α j).1 + (α j).2.1 * x ^ 2 + (α j).2.2 * z ^ 2) /
          Real.exp ((α k).1 + (α k).2.1 * x ^ 2 + (α k).2.2 * z ^ 2) := by
        calc Real.exp ((αh j).1 + (αh j).2.1 * x + (αh j).2.2 * z) /
              Real.exp ((αh k).1 + (αh k).2.1 * x + (αh k).2.2 * z)
            = (Real.exp ((αh j).1 + (αh j).2.1 * x + (αh j).2.2 * z) /
                ∑ l : Fin J, Real.exp ((αh l).1 + (αh l).2.1 * x + (αh l).2.2 * z)) /
                (Real.exp ((αh k).1 + (αh k).2.1 * x + (αh k).2.2 * z) /
                ∑ l : Fin J, Real.exp ((αh l).1 + (αh l).2.1 * x + (αh l).2.2 * z)) :=
                (div_div_div_cancel_right₀ hden_pos1.ne' _ _).symm
          _ = (Real.exp ((α j).1 + (α j).2.1 * x ^ 2 + (α j).2.2 * z ^ 2) /
                ∑ l : Fin J, Real.exp ((α l).1 + (α l).2.1 * x ^ 2 + (α l).2.2 * z ^ 2)) /
                (Real.exp ((α k).1 + (α k).2.1 * x ^ 2 + (α k).2.2 * z ^ 2) /
                ∑ l : Fin J, Real.exp ((α l).1 + (α l).2.1 * x ^ 2 + (α l).2.2 * z ^ 2)) := by
                rw [hj, hk]
          _ = Real.exp ((α j).1 + (α j).2.1 * x ^ 2 + (α j).2.2 * z ^ 2) /
              Real.exp ((α k).1 + (α k).2.1 * x ^ 2 + (α k).2.2 * z ^ 2) :=
              div_div_div_cancel_right₀ hden_pos2.ne' _ _
      rw [← Real.exp_sub, ← Real.exp_sub] at hq
      have hinj := Real.exp_injective hq
      linarith
    rcases hdiff with hdx | hdz
    · obtain ⟨x, hx⟩ := not_quadratic_eq_affine
        (a := ((αh j).1 - (αh k).1) - ((α j).1 - (α k).1))
        (b := (αh j).2.1 - (αh k).2.1) (d := (α j).2.1 - (α k).2.1) (sub_ne_zero.mpr hdx)
      have h0 := hratio x 0
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      exact hx (by linarith)
    · obtain ⟨z, hz⟩ := not_quadratic_eq_affine
        (a := ((αh j).1 - (αh k).1) - ((α j).1 - (α k).1))
        (b := (αh j).2.2 - (αh k).2.2) (d := (α j).2.2 - (α k).2.2) (sub_ne_zero.mpr hdz)
      have h0 := hratio 0 z
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      exact hz (by linarith)
  fin_cases i
  · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl hlin_y⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl hlin_y⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl hlin_y⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl hlin_y⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inr ⟨hlin_e, hlin_a⟩⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    rcases h with hy | ⟨_, ha⟩
    · exact False.elim (hno_y hy)
    · exact False.elim (hno_a ha)
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    rcases h with hy | ⟨he, _⟩
    · exact False.elim (hno_y hy)
    · exact False.elim (hno_e he)
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    rcases h with hy | ⟨he, _⟩
    · exact False.elim (hno_y hy)
    · exact False.elim (hno_e he)

end SimulationTable1

end

end Papers.arxiv_2605_03285
