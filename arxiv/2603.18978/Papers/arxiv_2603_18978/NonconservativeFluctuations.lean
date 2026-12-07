module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2603_18978.ConservationLaws

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonconservative Hyperbolic Systems, Fluctuations, and Four Specialized Forms

Formalization of the first half of Section 3 of Artiano–Ranocha (`arXiv:2603.18978`): smooth
entropy conservation for nonconservative hyperbolic systems `∂_t u + ∂_x f(u) + H(u) ∂_x g(u) = 0`,
the purely algebraic fluctuation characterization (without assuming entropy convexity), the four
specialized nonconservative three-point semi-discretizations and their algebraic reductions, and
the exact necessary-and-sufficient finite-volume entropy characterizations for Forms 1–4. The
affine/multi-term linear-combination theory and concrete witnesses reside in
`Papers.arxiv-2603.18978.NonconservativeSystems`.

## Main declarations

* **Continuous nonconservative system and smooth entropy equality**:
  `smooth_entropy_conservation_nc_of_fderiv`, `smooth_entropy_conservation_nc`.
* **Fluctuation-form finite-volume characterization and reduction engine**:
  `fvFluctuationCellRHS`, `fluctuationNumericalEntropyFlux`,
  `isConsistentFlux_fluctuationNumericalEntropyFlux`, `fluctuation_cell_excess_eq`,
  `algebraic_lemma_fluctuation_ineq`, `algebraic_lemma_fluctuation_unique_entropyFlux`,
  `algebraic_lemma_fluctuation_eq`, `fvFluctuation_isFVEntropyStable_iff`,
  `fvFluctuation_isFVEntropyConservative_iff`, `FluctuationReduction`.
* **Specialized nonconservative three-point semi-discretizations and reductions**:
  `fvNCCentralCellRHS`, `fvNCForm1CellRHS`, `fvNCForm2CellRHS`, `fvNCForm3CellRHS`,
  `fvNCForm4CellRHS`, `matVecProdMean`, `fvNCForm1CellRHS_eq_central`,
  `fvNCForm2CellRHS_arithmeticMeanFlux_eq_form1`, `fvNCForm4CellRHS_matVecProdMean_eq_form1`,
  `fvNCForm4CellRHS_mulVec_vecMean_eq_form3`.
* **Algebraic lemmas and finite-volume theorems for Forms 1–4**:
  `ncForm3NumericalEntropyFlux`, `isConsistentFlux_ncForm3NumericalEntropyFlux`,
  `algebraic_lemma_nc_form3_ineq`, `algebraic_lemma_nc_form3_unique_entropyFlux`,
  `algebraic_lemma_nc_form3_eq`, `fvNCForm3_isFVEntropyStable_iff`,
  `fvNCForm3_isFVEntropyConservative_iff`,
  `ncForm1NumericalEntropyFlux`, `isConsistentFlux_ncForm1NumericalEntropyFlux`,
  `algebraic_lemma_nc_form1_ineq`, `algebraic_lemma_nc_form1_unique_entropyFlux`,
  `algebraic_lemma_nc_form1_eq`, `fvNCForm1_isFVEntropyStable_iff`,
  `fvNCForm1_isFVEntropyConservative_iff`,
  `ncForm2NumericalEntropyFlux`, `isConsistentFlux_ncForm2NumericalEntropyFlux`,
  `algebraic_lemma_nc_form2_ineq`, `algebraic_lemma_nc_form2_unique_entropyFlux`,
  `algebraic_lemma_nc_form2_eq`, `fvNCForm2_isFVEntropyStable_iff`,
  `fvNCForm2_isFVEntropyConservative_iff`,
  `ncForm4NumericalEntropyFlux`, `isConsistentFlux_ncForm4NumericalEntropyFlux`,
  `algebraic_lemma_nc_form4_ineq`, `algebraic_lemma_nc_form4_unique_entropyFlux`,
  `algebraic_lemma_nc_form4_eq`, `fvNCForm4_isFVEntropyStable_iff`,
  `fvNCForm4_isFVEntropyConservative_iff`.

## Source correspondence

* `3_nonconservative_hyperbolic_systems.tex`:
  - Eqs. (7) and (29) (lines 6–21, continuous nonconservative compatibility):
    `smooth_entropy_conservation_nc_of_fderiv`, `smooth_entropy_conservation_nc`.
  - Lemma 3.1 and Eq. (37) (fluctuation form characterization):
    `fvFluctuationCellRHS`, `fluctuationNumericalEntropyFlux`,
    `algebraic_lemma_fluctuation_ineq`, `algebraic_lemma_fluctuation_unique_entropyFlux`,
    `algebraic_lemma_fluctuation_eq`, `fvFluctuation_isFVEntropyStable_iff`,
    `fvFluctuation_isFVEntropyConservative_iff`.
  - Eqs. (38)–(42), Lemmas 3.4–3.7, Theorems 3.8–3.11 / Eqs. (80)–(83), Table 1:
    `fvNCCentralCellRHS`, `fvNCForm1CellRHS`–`fvNCForm4CellRHS`, `matVecProdMean`,
    `ncForm1NumericalEntropyFlux`–`ncForm4NumericalEntropyFlux`, and corresponding `_ineq`,
    `_eq`, `_unique_entropyFlux`, and `fvNCForm*_isFVEntropy*_iff` theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Continuous Nonconservative Hyperbolic System and Smooth Entropy Equality -/

section SmoothNonconservative

/-- Smooth entropy conservation for a space-time solution `u` satisfying the quasilinear
nonconservative hyperbolic system
`u_t + fderiv ℝ f (u t x) u_x + H (u t x) *ᵥ fderiv ℝ g (u t x) u_x = 0` and compatibility
`∀ v, fderiv ℝ U (u t x) (fderiv ℝ f (u t x) v + H (u t x) *ᵥ fderiv ℝ g (u t x) v) =
  fderiv ℝ F (u t x) v`. -/
theorem smooth_entropy_conservation_nc_of_fderiv {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {U F : (Fin n → ℝ) → ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} {u_t u_x : Fin n → ℝ} {t x : ℝ}
    (hut : HasDerivAt (fun τ ↦ u τ x) u_t t) (hux : HasDerivAt (fun ξ ↦ u t ξ) u_x x)
    (hU : DifferentiableAt ℝ U (u t x)) (hF : DifferentiableAt ℝ F (u t x))
    (hcompat : ∀ v : Fin n → ℝ,
      fderiv ℝ U (u t x) (fderiv ℝ f (u t x) v + H (u t x) *ᵥ fderiv ℝ g (u t x) v) =
        fderiv ℝ F (u t x) v)
    (hpde : u_t + fderiv ℝ f (u t x) u_x + H (u t x) *ᵥ fderiv ℝ g (u t x) u_x = 0) :
    HasDerivAt (fun τ ↦ U (u τ x)) (fderiv ℝ U (u t x) u_t) t ∧
      HasDerivAt (fun ξ ↦ F (u t ξ)) (fderiv ℝ F (u t x) u_x) x ∧
      fderiv ℝ U (u t x) u_t + fderiv ℝ F (u t x) u_x = 0 := by
  refine ⟨hU.hasFDerivAt.comp_hasDerivAt t hut, hF.hasFDerivAt.comp_hasDerivAt x hux, ?_⟩
  have hpde' : u_t + (fderiv ℝ f (u t x) u_x + H (u t x) *ᵥ fderiv ℝ g (u t x) u_x) = 0 := by
    rwa [← add_assoc]
  rw [← hcompat u_x, ← ContinuousLinearMap.map_add, hpde', ContinuousLinearMap.map_zero]

/-- Smooth entropy conservation `∂_t (U ∘ u) + ∂_x (F ∘ u) = 0` for a differentiable space-time
solution of `∂_t u + ∂_x (f ∘ u) + H(u) ∂_x (g ∘ u) = 0` equipped with a compatible entropy pair
`(U, F)`. -/
theorem smooth_entropy_conservation_nc {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)} {U F : (Fin n → ℝ) → ℝ}
    {u : ℝ → ℝ → (Fin n → ℝ)} {u_t u_x : Fin n → ℝ} {t x : ℝ}
    (hut : HasDerivAt (fun τ ↦ u τ x) u_t t) (hux : HasDerivAt (fun ξ ↦ u t ξ) u_x x)
    (hf : DifferentiableAt ℝ f (u t x)) (hg : DifferentiableAt ℝ g (u t x))
    (hU : DifferentiableAt ℝ U (u t x)) (hF : DifferentiableAt ℝ F (u t x))
    (hcompat : ∀ v : Fin n → ℝ,
      fderiv ℝ U (u t x) (fderiv ℝ f (u t x) v + H (u t x) *ᵥ fderiv ℝ g (u t x) v) =
        fderiv ℝ F (u t x) v)
    (hpde : deriv (fun τ ↦ u τ x) t + deriv (fun ξ ↦ f (u t ξ)) x +
      H (u t x) *ᵥ deriv (fun ξ ↦ g (u t ξ)) x = 0) :
    HasDerivAt (fun τ ↦ U (u τ x)) (fderiv ℝ U (u t x) u_t) t ∧
      HasDerivAt (fun ξ ↦ F (u t ξ)) (fderiv ℝ F (u t x) u_x) x ∧
      deriv (fun τ ↦ U (u τ x)) t + deriv (fun ξ ↦ F (u t ξ)) x = 0 := by
  have hfx : HasDerivAt (fun ξ ↦ f (u t ξ)) (fderiv ℝ f (u t x) u_x) x :=
    hf.hasFDerivAt.comp_hasDerivAt x hux
  have hgx : HasDerivAt (fun ξ ↦ g (u t ξ)) (fderiv ℝ g (u t x) u_x) x :=
    hg.hasFDerivAt.comp_hasDerivAt x hux
  rw [hut.deriv, hfx.deriv, hgx.deriv] at hpde
  obtain ⟨hUt, hFx, hsum⟩ := smooth_entropy_conservation_nc_of_fderiv hut hux hU hF hcompat hpde
  exact ⟨hUt, hFx, by rw [hUt.deriv, hFx.deriv, hsum]⟩

end SmoothNonconservative

/-! ### Algebraic Characterization of the Fluctuation Form -/

section FluctuationForm

/-- Three-point finite-volume semi-discrete operator in fluctuation form
`-(Δx⁻¹) • (DPlus uMinus u0 + DMinus u0 uPlus)`. -/
@[expose] noncomputable def fvFluctuationCellRHS {n : ℕ} (Δx : ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (DPlus uMinus u0 + DMinus u0 uPlus)

theorem fvFluctuationCellRHS_def {n : ℕ} (Δx : ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    fvFluctuationCellRHS Δx DPlus DMinus =
      fun uMinus u0 uPlus ↦ -(Δx⁻¹) • (DPlus uMinus u0 + DMinus u0 uPlus) := rfl

@[simp, grind =]
theorem fvFluctuationCellRHS_apply {n : ℕ} (Δx : ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvFluctuationCellRHS Δx DPlus DMinus uMinus u0 uPlus =
      -(Δx⁻¹) • (DPlus uMinus u0 + DMinus u0 uPlus) := rfl

/-- Numerical entropy flux
`{{F}} + 2⁻¹ * (ω uMinus ⬝ᵥ DMinus uMinus uPlus) - 2⁻¹ * (ω uPlus ⬝ᵥ DPlus uMinus uPlus)`
uniquely associated with an entropy-conservative fluctuation scheme. -/
@[expose] noncomputable def fluctuationNumericalEntropyFlux {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus uPlus : Fin n → ℝ) : ℝ :=
  scalarMean (F uMinus) (F uPlus) +
    2⁻¹ * (ω uMinus ⬝ᵥ DMinus uMinus uPlus) - 2⁻¹ * (ω uPlus ⬝ᵥ DPlus uMinus uPlus)

theorem fluctuationNumericalEntropyFlux_def {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    fluctuationNumericalEntropyFlux ω F DPlus DMinus = fun uMinus uPlus ↦
      scalarMean (F uMinus) (F uPlus) +
        2⁻¹ * (ω uMinus ⬝ᵥ DMinus uMinus uPlus) - 2⁻¹ * (ω uPlus ⬝ᵥ DPlus uMinus uPlus) := rfl

@[simp, grind =]
theorem fluctuationNumericalEntropyFlux_apply {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus uPlus : Fin n → ℝ) :
    fluctuationNumericalEntropyFlux ω F DPlus DMinus uMinus uPlus =
      scalarMean (F uMinus) (F uPlus) +
        2⁻¹ * (ω uMinus ⬝ᵥ DMinus uMinus uPlus) - 2⁻¹ * (ω uPlus ⬝ᵥ DPlus uMinus uPlus) := rfl

/-- Consistency of `fluctuationNumericalEntropyFlux` with `F` whenever `DPlus u u = 0` and
`DMinus u u = 0` for all `u ∈ Y`. -/
theorem isConsistentFlux_fluctuationNumericalEntropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ Y, DPlus u u = 0) (hDMinus : ∀ u ∈ Y, DMinus u u = 0) :
    IsConsistentFlux Y F (fluctuationNumericalEntropyFlux ω F DPlus DMinus) := by
  rw [isConsistentFlux_iff]
  intro u hu
  rw [fluctuationNumericalEntropyFlux_apply, hDPlus u hu, hDMinus u hu, scalarMean_self,
    dotProduct_zero]
  ring

/-- Exact decomposition of the fluctuation cell entropy excess into the average of the left and
right interface Castro residuals. -/
theorem fluctuation_cell_excess_eq {n : ℕ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    ω u0 ⬝ᵥ (DPlus uMinus u0 + DMinus u0 uPlus) -
        (fluctuationNumericalEntropyFlux ω F DPlus DMinus u0 uPlus -
          fluctuationNumericalEntropyFlux ω F DPlus DMinus uMinus u0) =
      2⁻¹ * ((ω u0 ⬝ᵥ DPlus uMinus u0 + ω uMinus ⬝ᵥ DMinus uMinus u0) - (F u0 - F uMinus)) +
        2⁻¹ * ((ω uPlus ⬝ᵥ DPlus u0 uPlus + ω u0 ⬝ᵥ DMinus u0 uPlus) - (F uPlus - F u0)) := by
  simp only [fluctuationNumericalEntropyFlux_apply, scalarMean_apply, dotProduct_add]
  ring

/-- Purely algebraic characterization of entropy stability for two-point fluctuations `DPlus` and
`DMinus` satisfying `DPlus u u = 0` and `DMinus u u = 0` on `Y`. -/
theorem algebraic_lemma_fluctuation_ineq {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ Y, DPlus u u = 0) (hDMinus : ∀ u ∈ Y, DMinus u u = 0) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (DPlus uMinus u0 + DMinus u0 uPlus)) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        F uPlus - F uMinus ≤ ω uPlus ⬝ᵥ DPlus uMinus uPlus + ω uMinus ⬝ᵥ DMinus uMinus uPlus := by
  refine ⟨fun ⟨FNum, hFcons, hcell⟩ uMinus huM uPlus huP ↦ ?_, fun hfluc ↦ ?_⟩
  · have hM := hcell uMinus huM uMinus huM uPlus huP
    have hP := hcell uMinus huM uPlus huP uPlus huP
    rw [hDPlus uMinus huM, zero_add, hFcons.apply huM] at hM
    rw [hDMinus uPlus huP, add_zero, hFcons.apply huP] at hP
    linarith
  · refine ⟨fluctuationNumericalEntropyFlux ω F DPlus DMinus,
      isConsistentFlux_fluctuationNumericalEntropyFlux hDPlus hDMinus,
      fun uMinus huM u0 hu0 uPlus huP ↦ ?_⟩
    linarith [hfluc uMinus huM u0 hu0, hfluc u0 hu0 uPlus huP,
      fluctuation_cell_excess_eq ω F DPlus DMinus uMinus u0 uPlus]

/-- Uniqueness of the numerical entropy flux for entropy-conservative fluctuations on `Y × Y`. -/
theorem algebraic_lemma_fluctuation_unique_entropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hDPlus : ∀ u ∈ Y, DPlus u u = 0) (hDMinus : ∀ u ∈ Y, DMinus u u = 0)
    (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (DPlus uMinus u0 + DMinus u0 uPlus) = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = fluctuationNumericalEntropyFlux ω F DPlus DMinus uMinus uPlus := by
  intro uMinus huM uPlus huP
  have hM := heq uMinus huM uMinus huM uPlus huP
  have hP := heq uMinus huM uPlus huP uPlus huP
  rw [hDPlus uMinus huM, zero_add, hFcons.apply huM] at hM
  rw [hDMinus uPlus huP, add_zero, hFcons.apply huP] at hP
  rw [fluctuationNumericalEntropyFlux_apply, scalarMean_apply]
  linarith

/-- Purely algebraic characterization of entropy conservation for two-point fluctuations `DPlus`
and `DMinus` satisfying `DPlus u u = 0` and `DMinus u u = 0` on `Y`. -/
theorem algebraic_lemma_fluctuation_eq {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ Y, DPlus u u = 0) (hDMinus : ∀ u ∈ Y, DMinus u u = 0) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ (DPlus uMinus u0 + DMinus u0 uPlus) = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        ω uPlus ⬝ᵥ DPlus uMinus uPlus + ω uMinus ⬝ᵥ DMinus uMinus uPlus = F uPlus - F uMinus := by
  refine ⟨fun ⟨FNum, hFcons, hcell⟩ uMinus huM uPlus huP ↦ ?_, fun hfluc ↦ ?_⟩
  · have hM := hcell uMinus huM uMinus huM uPlus huP
    have hP := hcell uMinus huM uPlus huP uPlus huP
    rw [hDPlus uMinus huM, zero_add, hFcons.apply huM] at hM
    rw [hDMinus uPlus huP, add_zero, hFcons.apply huP] at hP
    linarith
  · refine ⟨fluctuationNumericalEntropyFlux ω F DPlus DMinus,
      isConsistentFlux_fluctuationNumericalEntropyFlux hDPlus hDMinus,
      fun uMinus huM u0 hu0 uPlus huP ↦ ?_⟩
    linarith [hfluc uMinus huM u0 hu0, hfluc u0 hu0 uPlus huP,
      fluctuation_cell_excess_eq ω F DPlus DMinus uMinus u0 uPlus]

/-- Necessary and sufficient condition for three-point finite-volume entropy stability of a
fluctuation scheme `fvFluctuationCellRHS Δx DPlus DMinus`. -/
theorem fvFluctuation_isFVEntropyStable_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ Y, DPlus u u = 0) (hDMinus : ∀ u ∈ Y, DMinus u u = 0) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvFluctuationCellRHS Δx DPlus DMinus) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        scalarJump (F uMinus) (F uPlus) ≤
          ω uPlus ⬝ᵥ DPlus uMinus uPlus + ω uMinus ⬝ᵥ DMinus uMinus uPlus := by
  simp_rw [fvFluctuationCellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_fluctuation_ineq hDPlus hDMinus]
  simp only [scalarJump_apply]

/-- Necessary and sufficient condition for three-point finite-volume entropy conservation of a
fluctuation scheme `fvFluctuationCellRHS Δx DPlus DMinus`. -/
theorem fvFluctuation_isFVEntropyConservative_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {DPlus DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hDPlus : ∀ u ∈ Y, DPlus u u = 0) (hDMinus : ∀ u ∈ Y, DMinus u u = 0) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvFluctuationCellRHS Δx DPlus DMinus) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        ω uPlus ⬝ᵥ DPlus uMinus uPlus + ω uMinus ⬝ᵥ DMinus uMinus uPlus =
          scalarJump (F uMinus) (F uPlus) := by
  simp_rw [fvFluctuationCellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_fluctuation_eq hDPlus hDMinus]
  simp only [scalarJump_apply]

/-! ### Reduction Engine from Cell Operators to Fluctuations -/

/-- Packaging bundling a fluctuation decomposition `(DPlus, DMinus)` of a three-point cell
difference `cellDiff` together with its two-point entropy residual `twoPtLHS` and unique numerical
entropy flux `FNumCand`. -/
structure FluctuationReduction {n : ℕ} (Y : Set (Fin n → ℝ))
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (twoPtLHS FNumCand : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) where
  /-- Right fluctuation `D^+`. -/
  DPlus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Left fluctuation `D^-`. -/
  DMinus : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Diagonal vanishing of `D^+` on `Y`. -/
  dPlus_diag : ∀ u ∈ Y, DPlus u u = 0
  /-- Diagonal vanishing of `D^-` on `Y`. -/
  dMinus_diag : ∀ u ∈ Y, DMinus u u = 0
  /-- Decomposition of the cell difference into `D^+ + D^-`. -/
  cell_eq : ∀ uM u0 uP, DPlus uM u0 + DMinus u0 uP = cellDiff uM u0 uP
  /-- Equivalence of the two-point fluctuation residual with `twoPtLHS ≤ ⟦ψ⟧`. -/
  res_eq : ∀ uM uP,
    ω uP ⬝ᵥ DPlus uM uP + ω uM ⬝ᵥ DMinus uM uP - (F uP - F uM) =
      scalarJump (fluxPotential f F ω uM) (fluxPotential f F ω uP) - twoPtLHS uM uP
  /-- Identification of `fluctuationNumericalEntropyFlux` with `FNumCand`. -/
  flux_eq : ∀ uM uP, fluctuationNumericalEntropyFlux ω F DPlus DMinus uM uP = FNumCand uM uP

/-- Consistency of `FNumCand` induced by `FluctuationReduction`. -/
theorem FluctuationReduction.isConsistentFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {twoPtLHS FNumCand : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (R : FluctuationReduction Y ω f F cellDiff twoPtLHS FNumCand) :
    IsConsistentFlux Y F FNumCand := by
  rw [isConsistentFlux_iff]
  intro u hu
  rw [← R.flux_eq u u]
  exact (isConsistentFlux_fluctuationNumericalEntropyFlux R.dPlus_diag R.dMinus_diag).apply hu

/-- Algebraic inequality characterization induced by `FluctuationReduction`. -/
theorem FluctuationReduction.ineq_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {twoPtLHS FNumCand : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (R : FluctuationReduction Y ω f F cellDiff twoPtLHS FNumCand) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ cellDiff uMinus u0 uPlus) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        twoPtLHS uMinus uPlus ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [← R.cell_eq]
  rw [algebraic_lemma_fluctuation_ineq R.dPlus_diag R.dMinus_diag]
  exact ⟨fun h uM huM uP huP ↦ by linarith [h uM huM uP huP, R.res_eq uM uP],
    fun h uM huM uP huP ↦ by linarith [h uM huM uP huP, R.res_eq uM uP]⟩

/-- Algebraic equality characterization induced by `FluctuationReduction`. -/
theorem FluctuationReduction.eq_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {twoPtLHS FNumCand : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (R : FluctuationReduction Y ω f F cellDiff twoPtLHS FNumCand) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ cellDiff uMinus u0 uPlus = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        twoPtLHS uMinus uPlus =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [← R.cell_eq]
  rw [algebraic_lemma_fluctuation_eq R.dPlus_diag R.dMinus_diag]
  exact ⟨fun h uM huM uP huP ↦ by linarith [h uM huM uP huP, R.res_eq uM uP],
    fun h uM huM uP huP ↦ by linarith [h uM huM uP huP, R.res_eq uM uP]⟩

/-- Uniqueness of the numerical entropy flux induced by `FluctuationReduction`. -/
theorem FluctuationReduction.unique_entropyFlux {n : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {cellDiff : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {twoPtLHS FNumCand FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (R : FluctuationReduction Y ω f F cellDiff twoPtLHS FNumCand)
    (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ cellDiff uMinus u0 uPlus = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y, FNum uMinus uPlus = FNumCand uMinus uPlus := by
  intro uM huM uP huP
  rw [← R.flux_eq uM uP]
  refine algebraic_lemma_fluctuation_unique_entropyFlux R.dPlus_diag R.dMinus_diag hFcons
    (fun vM hvM v0 hv0 vP hvP ↦ ?_) uM huM uP huP
  rw [R.cell_eq]
  exact heq vM hvM v0 hv0 vP hvP

end FluctuationForm

/-! ### Specialized Nonconservative Semi-Discretizations and Algebraic Reductions -/

section SpecializedForms

/-- Central nonconservative finite-volume cell operator approximating `H(u) ∂_x g(u)` by
`H(u0) *ᵥ ((g uPlus - g uMinus) / 2)`. -/
@[expose] noncomputable def fvNCCentralCellRHS {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (2⁻¹ : ℝ) • (H u0 *ᵥ (g uPlus - g uMinus)))

theorem fvNCCentralCellRHS_def {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    fvNCCentralCellRHS Δx fNum H g = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (2⁻¹ : ℝ) • (H u0 *ᵥ (g uPlus - g uMinus))) := rfl

@[simp, grind =]
theorem fvNCCentralCellRHS_apply {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCCentralCellRHS Δx fNum H g uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (2⁻¹ : ℝ) • (H u0 *ᵥ (g uPlus - g uMinus))) := rfl

/-- First specialized nonconservative finite-volume cell operator using pointwise `H(u0)` paired
with the average of adjacent jumps `⟦g⟧_{i+1/2} + ⟦g⟧_{i-1/2}`. -/
@[expose] noncomputable def fvNCForm1CellRHS {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
    (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uPlus) + H u0 *ᵥ vecJump (g uMinus) (g u0)))

theorem fvNCForm1CellRHS_def {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    fvNCForm1CellRHS Δx fNum H g = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uPlus) + H u0 *ᵥ vecJump (g uMinus) (g u0))) := rfl

@[simp, grind =]
theorem fvNCForm1CellRHS_apply {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm1CellRHS Δx fNum H g uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uPlus) + H u0 *ᵥ vecJump (g uMinus) (g u0))) := rfl

/-- Second specialized nonconservative finite-volume cell operator using pointwise `H(u0)` paired
with a two-point numerical flux difference `gNum u0 uPlus - gNum uMinus u0`. -/
@[expose] noncomputable def fvNCForm2CellRHS {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (H u0 *ᵥ gNum u0 uPlus - H u0 *ᵥ gNum uMinus u0))

theorem fvNCForm2CellRHS_def {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) :
    fvNCForm2CellRHS Δx fNum H gNum = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (H u0 *ᵥ gNum u0 uPlus - H u0 *ᵥ gNum uMinus u0)) := rfl

@[simp, grind =]
theorem fvNCForm2CellRHS_apply {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm2CellRHS Δx fNum H gNum uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (H u0 *ᵥ gNum u0 uPlus - H u0 *ᵥ gNum uMinus u0)) := rfl

/-- Third specialized nonconservative finite-volume cell operator using a two-point matrix flux
`HNum` paired with interface jumps `⟦g⟧`. -/
@[expose] noncomputable def fvNCForm3CellRHS {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
    (2⁻¹ : ℝ) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
      HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)))

theorem fvNCForm3CellRHS_def {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    fvNCForm3CellRHS Δx fNum HNum g = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (2⁻¹ : ℝ) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
          HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0))) := rfl

@[simp, grind =]
theorem fvNCForm3CellRHS_apply {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm3CellRHS Δx fNum HNum g uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 +
        (2⁻¹ : ℝ) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
          HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0))) := rfl

/-- Fourth specialized nonconservative finite-volume cell operator combining a two-point product
flux `HgNum` with a subtraction of `(HNum u0 uPlus - HNum uMinus u0) *ᵥ g u0`. -/
@[expose] noncomputable def fvNCForm4CellRHS {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) : Fin n → ℝ :=
  -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (HgNum u0 uPlus - HgNum uMinus u0) -
    (HNum u0 uPlus *ᵥ g u0 - HNum uMinus u0 *ᵥ g u0))

theorem fvNCForm4CellRHS_def {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    fvNCForm4CellRHS Δx fNum HNum HgNum g = fun uMinus u0 uPlus ↦
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (HgNum u0 uPlus - HgNum uMinus u0) -
        (HNum u0 uPlus *ᵥ g u0 - HNum uMinus u0 *ᵥ g u0)) := rfl

@[simp, grind =]
theorem fvNCForm4CellRHS_apply {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm4CellRHS Δx fNum HNum HgNum g uMinus u0 uPlus =
      -(Δx⁻¹) • (fNum u0 uPlus - fNum uMinus u0 + (HgNum u0 uPlus - HgNum uMinus u0) -
        (HNum u0 uPlus *ᵥ g u0 - HNum uMinus u0 *ᵥ g u0)) := rfl

/-- Cross-interface matrix-vector product mean
`((H · g))(uMinus, uPlus) = (2⁻¹ : ℝ) • (H uMinus *ᵥ g uPlus + H uPlus *ᵥ g uMinus)`. -/
@[expose] noncomputable def matVecProdMean {n m : ℕ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus uPlus : Fin n → ℝ) : Fin n → ℝ :=
  (2⁻¹ : ℝ) • (H uMinus *ᵥ g uPlus + H uPlus *ᵥ g uMinus)

theorem matVecProdMean_def {n m : ℕ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    matVecProdMean H g = fun uMinus uPlus ↦
      (2⁻¹ : ℝ) • (H uMinus *ᵥ g uPlus + H uPlus *ᵥ g uMinus) := rfl

@[simp, grind =]
theorem matVecProdMean_apply {n m : ℕ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus uPlus : Fin n → ℝ) :
    matVecProdMean H g uMinus uPlus =
      (2⁻¹ : ℝ) • (H uMinus *ᵥ g uPlus + H uPlus *ᵥ g uMinus) := rfl

/-- Consistency of `matVecProdMean H g` with the pointwise product `u ↦ H u *ᵥ g u`. -/
theorem isConsistentFlux_matVecProdMean {n m : ℕ} (Y : Set (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) (matVecProdMean H g) := by
  rw [isConsistentFlux_iff]
  intro u _
  rw [matVecProdMean_apply, ← two_smul ℝ (H u *ᵥ g u), smul_smul]
  norm_num

/-- Symmetry of `matVecProdMean H g` on any state set `Y`. -/
theorem isSymmetricFlux_matVecProdMean {n m : ℕ} (Y : Set (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsSymmetricFlux Y (matVecProdMean H g) := by
  rw [isSymmetricFlux_iff]
  intro u _ v _
  rw [matVecProdMean_apply, matVecProdMean_apply, add_comm]

/-- Form 1 coincides identically with the central discretization `fvNCCentralCellRHS`. -/
theorem fvNCForm1CellRHS_eq_central {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm1CellRHS Δx fNum H g uMinus u0 uPlus =
      fvNCCentralCellRHS Δx fNum H g uMinus u0 uPlus := by
  rw [fvNCForm1CellRHS_apply, fvNCCentralCellRHS_apply, ← Matrix.mulVec_add, vecJump_add_vecJump]

/-- Choosing the arithmetic-mean flux `gNum = arithmeticMeanFlux g` in Form 2 recovers Form 1. -/
theorem fvNCForm2CellRHS_arithmeticMeanFlux_eq_form1 {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm2CellRHS Δx fNum H (arithmeticMeanFlux g) uMinus u0 uPlus =
      fvNCForm1CellRHS Δx fNum H g uMinus u0 uPlus := by
  rw [fvNCForm2CellRHS_apply, fvNCForm1CellRHS_apply, arithmeticMeanFlux_eq_vecMean,
    arithmeticMeanFlux_eq_vecMean, ← Matrix.mulVec_sub, vecMean_sub_vecMean, Matrix.mulVec_smul,
    Matrix.mulVec_add]

/-- Choosing `HgNum = matVecProdMean H g` and `HNum = arithmeticMeanFlux H` in Form 4 recovers
Form 1. -/
theorem fvNCForm4CellRHS_matVecProdMean_eq_form1 {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm4CellRHS Δx fNum (arithmeticMeanFlux H) (matVecProdMean H g) g uMinus u0 uPlus =
      fvNCForm1CellRHS Δx fNum H g uMinus u0 uPlus := by
  rw [fvNCForm4CellRHS_apply, fvNCForm1CellRHS_apply]
  congr 1
  simp only [matVecProdMean_apply, arithmeticMeanFlux_apply, vecJump_apply, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_sub]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Choosing `HgNum uMinus uPlus = HNum uMinus uPlus *ᵥ vecMean (g uMinus) (g uPlus)` in Form 4
recovers Form 3 for any matrix two-point flux `HNum`. -/
theorem fvNCForm4CellRHS_mulVec_vecMean_eq_form3 {n m : ℕ} (Δx : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) (uMinus u0 uPlus : Fin n → ℝ) :
    fvNCForm4CellRHS Δx fNum HNum
        (fun uM uP ↦ HNum uM uP *ᵥ vecMean (g uM) (g uP)) g uMinus u0 uPlus =
      fvNCForm3CellRHS Δx fNum HNum g uMinus u0 uPlus := by
  rw [fvNCForm4CellRHS_apply, fvNCForm3CellRHS_apply]
  congr 1
  simp only [vecMean_apply, vecJump_apply, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SpecializedForms

/-! ### Algebraic Lemmas and Finite-Volume Theorems for Specialized Forms 1–4 -/

section FourFormsCharacterization

/-! #### Third Form -/

/-- Unique numerical entropy flux for the third nonconservative form:
`FNum = {{F}} + {{ω}} ⬝ᵥ fNum - {{ω ⬝ᵥ f}} - 4⁻¹ * (⟦ω⟧ ⬝ᵥ (HNum *ᵥ ⟦g⟧))`. -/
@[expose] noncomputable def ncForm3NumericalEntropyFlux {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uMinus uPlus : Fin n → ℝ) : ℝ :=
  tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
    4⁻¹ * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)))

theorem ncForm3NumericalEntropyFlux_def {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    ncForm3NumericalEntropyFlux ω f F g fNum HNum = fun uMinus uPlus ↦
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        4⁻¹ * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ
          (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) := rfl

@[simp, grind =]
theorem ncForm3NumericalEntropyFlux_apply {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (uMinus uPlus : Fin n → ℝ) :
    ncForm3NumericalEntropyFlux ω f F g fNum HNum uMinus uPlus =
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        4⁻¹ * (vecJump (ω uMinus) (ω uPlus) ⬝ᵥ
          (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus))) := rfl

private noncomputable def form3Reduction {n m : ℕ} {Y : Set (Fin n → ℝ)}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    FluctuationReduction Y ω f F
      (fun uM u0 uP ↦ fNum u0 uP - fNum uM u0 +
        (2⁻¹ : ℝ) • (HNum u0 uP *ᵥ vecJump (g u0) (g uP) + HNum uM u0 *ᵥ vecJump (g uM) (g u0)))
      (fun uM uP ↦ vecJump (ω uM) (ω uP) ⬝ᵥ fNum uM uP -
        vecMean (ω uM) (ω uP) ⬝ᵥ (HNum uM uP *ᵥ vecJump (g uM) (g uP)))
      (ncForm3NumericalEntropyFlux ω f F g fNum HNum) where
  DPlus uM uP := f uP - fNum uM uP + (2⁻¹ : ℝ) • (HNum uM uP *ᵥ vecJump (g uM) (g uP))
  DMinus uM uP := fNum uM uP - f uM + (2⁻¹ : ℝ) • (HNum uM uP *ᵥ vecJump (g uM) (g uP))
  dPlus_diag u hu := by simp [hf.apply hu]
  dMinus_diag u hu := by simp [hf.apply hu]
  cell_eq uM u0 uP := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  res_eq uM uP := by
    simp only [scalarJump_apply, fluxPotential_apply, vecJump_apply, vecMean_dotProduct,
      scalarMean_apply, dotProduct_add, dotProduct_sub, dotProduct_smul, sub_dotProduct,
      smul_eq_mul]
    ring
  flux_eq uM uP := by
    simp only [fluctuationNumericalEntropyFlux_apply, ncForm3NumericalEntropyFlux_apply,
      tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, vecJump_dotProduct, scalarMean_apply,
      scalarJump_apply, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring

/-- Consistency of `ncForm3NumericalEntropyFlux` with `F` whenever `fNum` is consistent with `f`. -/
theorem isConsistentFlux_ncForm3NumericalEntropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    IsConsistentFlux Y F (ncForm3NumericalEntropyFlux ω f F g fNum HNum) :=
  (form3Reduction ω f F g fNum HNum hf).isConsistentFlux

/-- Algebraic inequality characterization for the third nonconservative form. -/
theorem algebraic_lemma_nc_form3_ineq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (2⁻¹ : ℝ) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
              HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0)))) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) ≤
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form3Reduction ω f F g fNum HNum hf).ineq_iff

/-- Uniqueness of the numerical entropy flux `ncForm3NumericalEntropyFlux` for the third form. -/
theorem algebraic_lemma_nc_form3_unique_entropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : IsConsistentFlux Y f fNum) (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
        (2⁻¹ : ℝ) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
          HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0))) = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = ncForm3NumericalEntropyFlux ω f F g fNum HNum uMinus uPlus :=
  (form3Reduction ω f F g fNum HNum hf).unique_entropyFlux hFcons heq

/-- Algebraic equality characterization for the third nonconservative form. -/
theorem algebraic_lemma_nc_form3_eq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (2⁻¹ : ℝ) • (HNum u0 uPlus *ᵥ vecJump (g u0) (g uPlus) +
              HNum uMinus u0 *ᵥ vecJump (g uMinus) (g u0))) = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) =
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form3Reduction ω f F g fNum HNum hf).eq_iff

/-- Necessary and sufficient condition for finite-volume entropy stability of Form 3. -/
theorem fvNCForm3_isFVEntropyStable_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) ≤
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm3CellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_nc_form3_ineq HNum hf]

/-- Necessary and sufficient condition for finite-volume entropy conservation of Form 3. -/
theorem fvNCForm3_isFVEntropyConservative_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCForm3CellRHS Δx fNum HNum g) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean (ω uMinus) (ω uPlus) ⬝ᵥ (HNum uMinus uPlus *ᵥ vecJump (g uMinus) (g uPlus)) =
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm3CellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_nc_form3_eq HNum hf]

/-! #### First Form -/

/-- Unique numerical entropy flux for the first nonconservative form:
`FNum = {{F}} + {{ω}} ⬝ᵥ fNum - {{ω ⬝ᵥ f}} - 4⁻¹ * (⟦ω · H⟧ ⬝ᵥ ⟦g⟧)`. -/
@[expose] noncomputable def ncForm1NumericalEntropyFlux {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus uPlus : Fin n → ℝ) : ℝ :=
  tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
    4⁻¹ * (vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
      vecJump (g uMinus) (g uPlus))

theorem ncForm1NumericalEntropyFlux_def {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    ncForm1NumericalEntropyFlux ω f F H g fNum = fun uMinus uPlus ↦
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        4⁻¹ * (vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
          vecJump (g uMinus) (g uPlus)) := rfl

@[simp, grind =]
theorem ncForm1NumericalEntropyFlux_apply {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus uPlus : Fin n → ℝ) :
    ncForm1NumericalEntropyFlux ω f F H g fNum uMinus uPlus =
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        4⁻¹ * (vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
          vecJump (g uMinus) (g uPlus)) := rfl

private noncomputable def form1Reduction {n m : ℕ} {Y : Set (Fin n → ℝ)}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hf : IsConsistentFlux Y f fNum) :
    FluctuationReduction Y ω f F
      (fun uM u0 uP ↦ fNum u0 uP - fNum uM u0 +
        (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uP) + H u0 *ᵥ vecJump (g uM) (g u0)))
      (fun uM uP ↦ vecJump (ω uM) (ω uP) ⬝ᵥ fNum uM uP -
        vecMean ((H uM)ᵀ *ᵥ ω uM) ((H uP)ᵀ *ᵥ ω uP) ⬝ᵥ vecJump (g uM) (g uP))
      (ncForm1NumericalEntropyFlux ω f F H g fNum) where
  DPlus uM uP := f uP - fNum uM uP + (2⁻¹ : ℝ) • (H uP *ᵥ vecJump (g uM) (g uP))
  DMinus uM uP := fNum uM uP - f uM + (2⁻¹ : ℝ) • (H uM *ᵥ vecJump (g uM) (g uP))
  dPlus_diag u hu := by simp [hf.apply hu]
  dMinus_diag u hu := by simp [hf.apply hu]
  cell_eq uM u0 uP := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  res_eq uM uP := by
    simp only [scalarJump_apply, fluxPotential_apply, vecJump_apply, vecMean_dotProduct,
      scalarMean_apply, dotProduct_add, dotProduct_sub, dotProduct_smul, sub_dotProduct,
      smul_eq_mul, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.mulVec_sub]
    ring
  flux_eq uM uP := by
    simp only [fluctuationNumericalEntropyFlux_apply, ncForm1NumericalEntropyFlux_apply,
      tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, vecJump_dotProduct, scalarMean_apply,
      scalarJump_apply, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    ring

/-- Consistency of `ncForm1NumericalEntropyFlux` with `F` whenever `fNum` is consistent with `f`. -/
theorem isConsistentFlux_ncForm1NumericalEntropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsConsistentFlux Y f fNum) :
    IsConsistentFlux Y F (ncForm1NumericalEntropyFlux ω f F H g fNum) :=
  (form1Reduction ω f F H g fNum hf).isConsistentFlux

/-- Algebraic inequality characterization for the first nonconservative form. -/
theorem algebraic_lemma_nc_form1_ineq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uPlus) + H u0 *ᵥ vecJump (g uMinus) (g u0)))) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus) ≤
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form1Reduction ω f F H g fNum hf).ineq_iff

/-- Uniqueness of the numerical entropy flux `ncForm1NumericalEntropyFlux` for the first form. -/
theorem algebraic_lemma_nc_form1_unique_entropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : IsConsistentFlux Y f fNum) (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
        (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
          H u0 *ᵥ vecJump (g uMinus) (g u0))) = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = ncForm1NumericalEntropyFlux ω f F H g fNum uMinus uPlus :=
  (form1Reduction ω f F H g fNum hf).unique_entropyFlux hFcons heq

/-- Algebraic equality characterization for the first nonconservative form. -/
theorem algebraic_lemma_nc_form1_eq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsConsistentFlux Y f fNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (2⁻¹ : ℝ) • (H u0 *ᵥ vecJump (g u0) (g uPlus) +
              H u0 *ᵥ vecJump (g uMinus) (g u0))) = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus) =
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form1Reduction ω f F H g fNum hf).eq_iff

/-- Necessary and sufficient condition for finite-volume entropy stability of Form 1. -/
theorem fvNCForm1_isFVEntropyStable_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCForm1CellRHS Δx fNum H g) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus) ≤
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm1CellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_nc_form1_ineq H g hf]

/-- Necessary and sufficient condition for finite-volume entropy conservation of Form 1. -/
theorem fvNCForm1_isFVEntropyConservative_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hf : IsConsistentFlux Y f fNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCForm1CellRHS Δx fNum H g) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus -
          vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ
            vecJump (g uMinus) (g uPlus) =
            scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm1CellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_nc_form1_eq H g hf]

/-! #### Second Form -/

/-- Unique numerical entropy flux for the second nonconservative form:
`FNum = {{F}} + {{ω}} ⬝ᵥ fNum - {{ω ⬝ᵥ f}} - {{ω ⬝ᵥ H g}} + {{ω · H}} ⬝ᵥ gNum`. -/
@[expose] noncomputable def ncForm2NumericalEntropyFlux {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (uMinus uPlus : Fin n → ℝ) : ℝ :=
  tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
    scalarMean (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus)) (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) +
    vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus

theorem ncForm2NumericalEntropyFlux_def {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) :
    ncForm2NumericalEntropyFlux ω f F H g fNum gNum = fun uMinus uPlus ↦
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        scalarMean (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus)) (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) +
        vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus := rfl

@[simp, grind =]
theorem ncForm2NumericalEntropyFlux_apply {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)) (uMinus uPlus : Fin n → ℝ) :
    ncForm2NumericalEntropyFlux ω f F H g fNum gNum uMinus uPlus =
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus -
        scalarMean (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus)) (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) +
        vecMean ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus := rfl

private noncomputable def form2Reduction {n m : ℕ} {Y : Set (Fin n → ℝ)}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum) :
    FluctuationReduction Y ω f F
      (fun uM u0 uP ↦ fNum u0 uP - fNum uM u0 + (H u0 *ᵥ gNum u0 uP - H u0 *ᵥ gNum uM u0))
      (fun uM uP ↦ vecJump (ω uM) (ω uP) ⬝ᵥ fNum uM uP +
        vecJump ((H uM)ᵀ *ᵥ ω uM) ((H uP)ᵀ *ᵥ ω uP) ⬝ᵥ gNum uM uP -
        scalarJump (ω uM ⬝ᵥ (H uM *ᵥ g uM)) (ω uP ⬝ᵥ (H uP *ᵥ g uP)))
      (ncForm2NumericalEntropyFlux ω f F H g fNum gNum) where
  DPlus uM uP := f uP - fNum uM uP + (H uP *ᵥ g uP - H uP *ᵥ gNum uM uP)
  DMinus uM uP := fNum uM uP - f uM + (H uM *ᵥ gNum uM uP - H uM *ᵥ g uM)
  dPlus_diag u hu := by simp [hf.apply hu, hg.apply hu]
  dMinus_diag u hu := by simp [hf.apply hu, hg.apply hu]
  cell_eq uM u0 uP := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  res_eq uM uP := by
    simp only [scalarJump_apply, fluxPotential_apply, vecJump_apply, dotProduct_add, dotProduct_sub,
      sub_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    ring
  flux_eq uM uP := by
    simp only [fluctuationNumericalEntropyFlux_apply, ncForm2NumericalEntropyFlux_apply,
      tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, scalarMean_apply, dotProduct_add,
      dotProduct_sub, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    ring

/-- Consistency of `ncForm2NumericalEntropyFlux` with `F` whenever `fNum` and `gNum` are
consistent with `f` and `g`. -/
theorem isConsistentFlux_ncForm2NumericalEntropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum) :
    IsConsistentFlux Y F (ncForm2NumericalEntropyFlux ω f F H g fNum gNum) :=
  (form2Reduction ω f F H g fNum gNum hf hg).isConsistentFlux

/-- Algebraic inequality characterization for the second nonconservative form. -/
theorem algebraic_lemma_nc_form2_ineq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (H u0 *ᵥ gNum u0 uPlus - H u0 *ᵥ gNum uMinus u0))) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus -
          scalarJump (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus))
            (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form2Reduction ω f F H g fNum gNum hf hg).ineq_iff

/-- Uniqueness of the numerical entropy flux `ncForm2NumericalEntropyFlux` for the second form. -/
theorem algebraic_lemma_nc_form2_unique_entropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum)
    (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
        (H u0 *ᵥ gNum u0 uPlus - H u0 *ᵥ gNum uMinus u0)) = FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = ncForm2NumericalEntropyFlux ω f F H g fNum gNum uMinus uPlus :=
  (form2Reduction ω f F H g fNum gNum hf hg).unique_entropyFlux hFcons heq

/-- Algebraic equality characterization for the second nonconservative form. -/
theorem algebraic_lemma_nc_form2_eq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (H u0 *ᵥ gNum u0 uPlus - H u0 *ᵥ gNum uMinus u0)) = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus -
          scalarJump (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus))
            (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form2Reduction ω f F H g fNum gNum hf hg).eq_iff

/-- Necessary and sufficient condition for finite-volume entropy stability of Form 2. -/
theorem fvNCForm2_isFVEntropyStable_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCForm2CellRHS Δx fNum H gNum) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus -
          scalarJump (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus))
            (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm2CellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_nc_form2_ineq H hf hg]

/-- Necessary and sufficient condition for finite-volume entropy conservation of Form 2. -/
theorem fvNCForm2_isFVEntropyConservative_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {gNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hg : IsConsistentFlux Y g gNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCForm2CellRHS Δx fNum H gNum) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump ((H uMinus)ᵀ *ᵥ ω uMinus) ((H uPlus)ᵀ *ᵥ ω uPlus) ⬝ᵥ gNum uMinus uPlus -
          scalarJump (ω uMinus ⬝ᵥ (H uMinus *ᵥ g uMinus))
            (ω uPlus ⬝ᵥ (H uPlus *ᵥ g uPlus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm2CellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_nc_form2_eq H hf hg]

/-! #### Fourth Form -/

/-- Unique numerical entropy flux for the fourth nonconservative form:
`FNum = {{F}} + {{ω}} ⬝ᵥ fNum - {{ω ⬝ᵥ f}} + {{ω}} ⬝ᵥ HgNum -
  2⁻¹ * (ω uPlus ⬝ᵥ (HNum *ᵥ g uPlus)) - 2⁻¹ * (ω uMinus ⬝ᵥ (HNum *ᵥ g uMinus))`. -/
@[expose] noncomputable def ncForm4NumericalEntropyFlux {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus uPlus : Fin n → ℝ) : ℝ :=
  tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus +
    vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
    2⁻¹ * (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus)) -
    2⁻¹ * (ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus))

theorem ncForm4NumericalEntropyFlux_def {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    ncForm4NumericalEntropyFlux ω f F g fNum HNum HgNum = fun uMinus uPlus ↦
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus +
        vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
        2⁻¹ * (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus)) -
        2⁻¹ * (ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus)) := rfl

@[simp, grind =]
theorem ncForm4NumericalEntropyFlux_apply {n m : ℕ}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (uMinus uPlus : Fin n → ℝ) :
    ncForm4NumericalEntropyFlux ω f F g fNum HNum HgNum uMinus uPlus =
      tadmorNumericalEntropyFlux ω f F fNum uMinus uPlus +
        vecMean (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
        2⁻¹ * (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus)) -
        2⁻¹ * (ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus)) := rfl

private noncomputable def form4Reduction {n m : ℕ} {Y : Set (Fin n → ℝ)}
    (ω f : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (g : (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) :
    FluctuationReduction Y ω f F
      (fun uM u0 uP ↦ fNum u0 uP - fNum uM u0 + (HgNum u0 uP - HgNum uM u0) -
        (HNum u0 uP *ᵥ g u0 - HNum uM u0 *ᵥ g u0))
      (fun uM uP ↦ vecJump (ω uM) (ω uP) ⬝ᵥ fNum uM uP + vecJump (ω uM) (ω uP) ⬝ᵥ HgNum uM uP -
        (ω uP ⬝ᵥ (HNum uM uP *ᵥ g uP) - ω uM ⬝ᵥ (HNum uM uP *ᵥ g uM)))
      (ncForm4NumericalEntropyFlux ω f F g fNum HNum HgNum) where
  DPlus uM uP := f uP - fNum uM uP - HgNum uM uP + HNum uM uP *ᵥ g uP
  DMinus uM uP := fNum uM uP - f uM + HgNum uM uP - HNum uM uP *ᵥ g uM
  dPlus_diag u hu := by simp [hf.apply hu, hH.apply hu, hHg.apply hu]
  dMinus_diag u hu := by simp [hf.apply hu, hH.apply hu, hHg.apply hu]
  cell_eq uM u0 uP := by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  res_eq uM uP := by
    simp only [scalarJump_apply, fluxPotential_apply, vecJump_apply, dotProduct_add, dotProduct_sub,
      sub_dotProduct]
    ring
  flux_eq uM uP := by
    simp only [fluctuationNumericalEntropyFlux_apply, ncForm4NumericalEntropyFlux_apply,
      tadmorNumericalEntropyFlux_apply, vecMean_dotProduct, scalarMean_apply, dotProduct_add,
      dotProduct_sub]
    ring

/-- Consistency of `ncForm4NumericalEntropyFlux` with `F` whenever `fNum`, `HNum`, and `HgNum`
are consistent with `f`, `H`, and `u ↦ H u *ᵥ g u`. -/
theorem isConsistentFlux_ncForm4NumericalEntropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) :
    IsConsistentFlux Y F (ncForm4NumericalEntropyFlux ω f F g fNum HNum HgNum) :=
  (form4Reduction ω f F H g fNum HNum HgNum hf hH hHg).isConsistentFlux

/-- Algebraic inequality characterization for the fourth nonconservative form. -/
theorem algebraic_lemma_nc_form4_ineq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          FNum u0 uPlus - FNum uMinus u0 ≤ ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
            (HgNum u0 uPlus - HgNum uMinus u0) -
            (HNum u0 uPlus *ᵥ g u0 - HNum uMinus u0 *ᵥ g u0))) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
          (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus) -
            ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form4Reduction ω f F H g fNum HNum HgNum hf hH hHg).ineq_iff

/-- Uniqueness of the numerical entropy flux `ncForm4NumericalEntropyFlux` for the fourth form. -/
theorem algebraic_lemma_nc_form4_unique_entropyFlux {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) (hFcons : IsConsistentFlux Y F FNum)
    (heq : ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
      ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 +
        (HgNum u0 uPlus - HgNum uMinus u0) - (HNum u0 uPlus *ᵥ g u0 - HNum uMinus u0 *ᵥ g u0)) =
        FNum u0 uPlus - FNum uMinus u0) :
    ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
      FNum uMinus uPlus = ncForm4NumericalEntropyFlux ω f F g fNum HNum HgNum uMinus uPlus :=
  (form4Reduction ω f F H g fNum HNum HgNum hf hH hHg).unique_entropyFlux hFcons heq

/-- Algebraic equality characterization for the fourth nonconservative form. -/
theorem algebraic_lemma_nc_form4_eq {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) :
    (∃ FNum : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, IsConsistentFlux Y F FNum ∧
        ∀ uMinus ∈ Y, ∀ u0 ∈ Y, ∀ uPlus ∈ Y,
          ω u0 ⬝ᵥ (fNum u0 uPlus - fNum uMinus u0 + (HgNum u0 uPlus - HgNum uMinus u0) -
            (HNum u0 uPlus *ᵥ g u0 - HNum uMinus u0 *ᵥ g u0)) = FNum u0 uPlus - FNum uMinus u0) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
          (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus) -
            ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) :=
  (form4Reduction ω f F H g fNum HNum HgNum hf hH hHg).eq_iff

/-- Necessary and sufficient condition for finite-volume entropy stability of Form 4. -/
theorem fvNCForm4_isFVEntropyStable_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) :
    IsFVEntropyStable Y ω F (fun Δx ↦ fvNCForm4CellRHS Δx fNum HNum HgNum g) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
          (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus) -
            ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus)) ≤
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm4CellRHS_def]
  rw [isFVEntropyStable_neg_inv_smul_iff, algebraic_lemma_nc_form4_ineq hf hH hHg]

/-- Necessary and sufficient condition for finite-volume entropy conservation of Form 4. -/
theorem fvNCForm4_isFVEntropyConservative_iff {n m : ℕ} {Y : Set (Fin n → ℝ)}
    {ω f : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {HgNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsConsistentFlux Y f fNum) (hH : IsConsistentFlux Y H HNum)
    (hHg : IsConsistentFlux Y (fun u ↦ H u *ᵥ g u) HgNum) :
    IsFVEntropyConservative Y ω F (fun Δx ↦ fvNCForm4CellRHS Δx fNum HNum HgNum g) ↔
      ∀ uMinus ∈ Y, ∀ uPlus ∈ Y,
        vecJump (ω uMinus) (ω uPlus) ⬝ᵥ fNum uMinus uPlus +
          vecJump (ω uMinus) (ω uPlus) ⬝ᵥ HgNum uMinus uPlus -
          (ω uPlus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uPlus) -
            ω uMinus ⬝ᵥ (HNum uMinus uPlus *ᵥ g uMinus)) =
          scalarJump (fluxPotential f F ω uMinus) (fluxPotential f F ω uPlus) := by
  simp_rw [fvNCForm4CellRHS_def]
  rw [isFVEntropyConservative_neg_inv_smul_iff, algebraic_lemma_nc_form4_eq hf hH hHg]

end FourFormsCharacterization

end Papers.arxiv_2603_18978
