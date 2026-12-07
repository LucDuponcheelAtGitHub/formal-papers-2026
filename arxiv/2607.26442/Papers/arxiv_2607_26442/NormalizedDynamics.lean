module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velimir Todorovski, Kwang Hak Kim,
   Alessandro Astolfi, Miroslav Krstic, "Global Exponential Stabilization of the Kinematic
   Bicycle Model of a Car in Polar Coordinates", arXiv:2607.26442 (v2),
   https://arxiv.org/abs/2607.26442. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26442.Backstepping

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smoothness and ODE Equivalence of the Backstepping and Range-Normalized Systems

Establishes $C^\infty$ smoothness and local Lipschitz regularity of the range-normalized control
laws and closed-loop vector field of *Global Exponential Stabilization of the Kinematic Bicycle
Model of a Car in Polar Coordinates* (`arXiv:2607.26442v2`), together with the exact ODE
equivalences connecting the polar bicycle model `(2)` to the intermediate strict-feedback forms
`(11)` and `(14)` and the range-normalized dynamics `(20)` on $\mathcal{S}$.

## Main declarations

- `Papers.arxiv_2607_26442.contDiff_gammaOfNormalized`,
  `Papers.arxiv_2607_26442.contDiff_tildeVarphiLaw`,
  `Papers.arxiv_2607_26442.contDiff_closedLoopSteering`,
  `Papers.arxiv_2607_26442.contDiff_closedLoopHatAccel`,
  `Papers.arxiv_2607_26442.contDiff_closedLoopTildeAccel`,
  `Papers.arxiv_2607_26442.contDiff_closedLoopAccel`,
  `Papers.arxiv_2607_26442.contDiff_normalizedClosedLoopField`,
  `Papers.arxiv_2607_26442.locallyLipschitz_normalizedClosedLoopField`: $C^\infty$ smoothness and
  local Lipschitz regularity on $\mathbb{R}^4$.
- `Papers.arxiv_2607_26442.isForwardODESolFrom_backstep1_of_polar`,
  `Papers.arxiv_2607_26442.isForwardODESolFrom_backstep2_of_polar`: ODE pushforwards from `(2)`
  to `(11)` and `(14)` on $\mathcal{S}$.
- `Papers.arxiv_2607_26442.isForwardODESolFrom_normalized_of_polar`,
  `Papers.arxiv_2607_26442.isForwardODESolFrom_polar_of_normalized`,
  `Papers.arxiv_2607_26442.isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop`,
  `Papers.arxiv_2607_26442.isForwardODESolFrom_polarClosedLoop_of_normalizedClosedLoop`: exact
  forward ODE equivalence between the polar bicycle `(2)` and the range-normalized system `(20)` on
  $\mathcal{S}$.

## Source correspondence

- Source: `CDC_Bicycle_Version2.tex` (`arXiv:2607.26442v2`),
  Section 3:
  - : `isForwardODESolFrom_backstep1_of_polar`.
  - : `isForwardODESolFrom_backstep2_of_polar`.
  - : `isForwardODESolFrom_normalized_of_polar`,
    `isForwardODESolFrom_polar_of_normalized`, `contDiff_normalizedClosedLoopField`,
    `isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop`,
    `isForwardODESolFrom_polarClosedLoop_of_normalizedClosedLoop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_26442

open Set

private lemma hasDerivWithinAt_prod_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {a : E} {b : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f (a, b) s t) :
    HasDerivWithinAt (fun u ↦ (f u).1) a s t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_prod_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {a : E} {b : F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f (a, b) s t) :
    HasDerivWithinAt (fun u ↦ (f u).2) b s t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_quad {f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b c d : ℝ} {s : Set ℝ} {t : ℝ}
    (h₁ : HasDerivWithinAt f₁ a s t) (h₂ : HasDerivWithinAt f₂ b s t)
    (h₃ : HasDerivWithinAt f₃ c s t) (h₄ : HasDerivWithinAt f₄ d s t) :
    HasDerivWithinAt (fun u ↦ (f₁ u, f₂ u, f₃ u, f₄ u)) (a, b, c, d) s t :=
  HasDerivWithinAt.prodMk h₁ (HasDerivWithinAt.prodMk h₂ (HasDerivWithinAt.prodMk h₃ h₄))

private lemma hasDerivWithinAt_quad_coords {f : ℝ → ℝ × ℝ × ℝ × ℝ} {a b c d : ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f (a, b, c, d) s t) :
    HasDerivWithinAt (fun u ↦ (f u).1) a s t ∧
      HasDerivWithinAt (fun u ↦ (f u).2.1) b s t ∧
      HasDerivWithinAt (fun u ↦ (f u).2.2.1) c s t ∧
      HasDerivWithinAt (fun u ↦ (f u).2.2.2) d s t := by
  have h1 := hasDerivWithinAt_prod_fst hf
  have h234 := hasDerivWithinAt_prod_snd hf
  have h2 := hasDerivWithinAt_prod_fst h234
  have h34 := hasDerivWithinAt_prod_snd h234
  exact ⟨h1, h2, hasDerivWithinAt_prod_fst h34, hasDerivWithinAt_prod_snd h34⟩

/-! ### Smoothness and Local Lipschitz Regularity -/

section Smoothness

private lemma contDiff_coord1 :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1) :=
  contDiff_fst

private lemma contDiff_coord2 :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.2.1) :=
  contDiff_fst.comp contDiff_snd

private lemma contDiff_coord3 :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.2.2.1) :=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)

private lemma contDiff_coord4 :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.2.2.2) :=
  contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

/-- `gammaOfNormalized k₂` is $C^\infty$ smooth on `ℝ⁴`. -/
theorem contDiff_gammaOfNormalized (k₂ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (gammaOfNormalized k₂) := by
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1 * Θ.2.2.1) :=
    contDiff_coord1.mul contDiff_coord3
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ k₂ * Θ.1 * Θ.2.1) :=
    ((contDiff_const (c := k₂)).mul contDiff_coord1).mul contDiff_coord2
  exact h1.sub (Real.contDiff_arctan.comp h2)

private lemma normFactor_k2_ne_zero (k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    normFactor (k₂ * Θ.1 * Θ.2.1) ≠ 0 :=
  normFactor_ne_zero _

private lemma normFactor_k2_sq_ne_zero (k₂ : ℝ) (Θ : ℝ × ℝ × ℝ × ℝ) :
    normFactor (k₂ * Θ.1 * Θ.2.1) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (normFactor_ne_zero _)

private lemma contDiff_normFactor_k2 (k₂ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ normFactor (k₂ * Θ.1 * Θ.2.1)) :=
  contDiff_normFactor.comp (((contDiff_const (c := k₂)).mul contDiff_coord1).mul contDiff_coord2)

private lemma contDiff_psi1_norm (k₂ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) :=
  contDiff_psi1.comp ((contDiff_coord1.mul contDiff_coord3).prodMk (contDiff_gammaOfNormalized k₂))

private lemma contDiff_psi2_norm (k₂ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ psi2 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) :=
  contDiff_psi2.comp ((contDiff_coord1.mul contDiff_coord3).prodMk (contDiff_gammaOfNormalized k₂))

private lemma contDiff_psi2_sub_rho_delta_psi1 (k₂ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun Θ : ℝ × ℝ × ℝ × ℝ ↦
        psi2 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ) -
          Θ.1 * Θ.2.1 * psi1 (Θ.1 * Θ.2.2.1) (gammaOfNormalized k₂ Θ)) :=
  (contDiff_psi2_norm k₂).sub ((contDiff_coord1.mul contDiff_coord2).mul (contDiff_psi1_norm k₂))

/-- Auxiliary steering feedback law `tildeVarphiLaw` is $C^\infty$ smooth on `ℝ⁴`. -/
theorem contDiff_tildeVarphiLaw (k₁ k₂ k₃ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (tildeVarphiLaw k₁ k₂ k₃) := by
  have ha := (contDiff_const (c := -k₃)).mul contDiff_coord3
  have hb := (((contDiff_const (c := k₁)).mul (contDiff_normFactor_k2 k₂)).mul
    (contDiff_psi1_norm k₂)).mul (contDiff_coord1.pow 3)
  have hc := (((contDiff_const (c := k₁)).mul (contDiff_normFactor_k2 k₂)).mul
    (contDiff_psi2_sub_rho_delta_psi1 k₂)).mul contDiff_coord2
  exact (ha.sub hb).sub hc

/-- Closed-loop steering feedback law `closedLoopSteering` is $C^\infty$ smooth on `ℝ⁴`. -/
theorem contDiff_closedLoopSteering (L k₁ k₂ k₃ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (closedLoopSteering L k₁ k₂ k₃) := by
  have hpre : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ L / (k₁ * normFactor (k₂ * Θ.1 * Θ.2.1))) := by
    have heq : (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ L / (k₁ * normFactor (k₂ * Θ.1 * Θ.2.1))) =
        (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ (L / k₁) / normFactor (k₂ * Θ.1 * Θ.2.1)) := by
      ext Θ
      rw [div_div]
    rw [heq]
    exact (contDiff_const (c := L / k₁)).div (contDiff_normFactor_k2 k₂) (normFactor_k2_ne_zero k₂)
  have ht1 := (contDiff_tildeVarphiLaw k₁ k₂ k₃).neg.add
    ((contDiff_const (c := k₁)).mul contDiff_coord3)
  have ht2 := (((((contDiff_const (c := k₁)).mul contDiff_coord1).mul
    (contDiff_normFactor_k2 k₂)).mul (contDiff_psi1_norm k₂)).mul (contDiff_coord3.pow 2))
  have ht3 := ((contDiff_const (c := k₁)).add
    ((contDiff_const (c := k₁ * k₂)).div ((contDiff_normFactor_k2 k₂).pow 2)
      (normFactor_k2_sq_ne_zero k₂))).mul
    ((((contDiff_normFactor_k2 k₂).mul (contDiff_psi2_norm k₂)).mul contDiff_coord3).sub
      ((contDiff_const (c := k₂)).mul contDiff_coord2))
  have ht4a := (((contDiff_normFactor_k2 k₂).inv (normFactor_k2_ne_zero k₂)).sub
    ((contDiff_coord1.mul contDiff_coord3).mul (contDiff_psi1_norm k₂))).mul contDiff_coord3
  have ht4b := ((contDiff_const (c := (1 : ℝ))).add
    ((contDiff_const (c := k₂)).div ((contDiff_normFactor_k2 k₂).pow 2)
      (normFactor_k2_sq_ne_zero k₂))).mul
    (((contDiff_psi2_norm k₂).mul contDiff_coord3).sub
      (((contDiff_const (c := k₂)).mul contDiff_coord2).div (contDiff_normFactor_k2 k₂)
        (normFactor_k2_ne_zero k₂)))
  exact hpre.mul (((ht1.sub ht2).add ht3).add ((ht4a.add ht4b).mul contDiff_coord4))

/-- Closed-loop auxiliary acceleration `closedLoopHatAccel` is $C^\infty$ smooth on `ℝ⁴`. -/
theorem contDiff_closedLoopHatAccel (L k₁ k₂ k₃ k₄ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (closedLoopHatAccel L k₁ k₂ k₃ k₄) := by
  have ha := (contDiff_const (c := -k₄)).mul contDiff_coord4
  have hb := ((((contDiff_psi1_norm k₂).mul (contDiff_coord1.pow 2)).mul contDiff_coord3).sub
    (contDiff_coord1.div (contDiff_normFactor_k2 k₂) (normFactor_k2_ne_zero k₂))).mul
    contDiff_coord1
  have hc := (((contDiff_psi2_sub_rho_delta_psi1 k₂).mul contDiff_coord3).add
    (((contDiff_const (c := 1 - k₂)).mul contDiff_coord2).div (contDiff_normFactor_k2 k₂)
      (normFactor_k2_ne_zero k₂))).mul contDiff_coord2
  have hd := ((contDiff_closedLoopSteering L k₁ k₂ k₃).div_const L).mul contDiff_coord3
  exact ((ha.sub hb).sub hc).add hd

/-- Closed-loop intermediate acceleration `closedLoopTildeAccel` is $C^\infty$ smooth on `ℝ⁴`. -/
theorem contDiff_closedLoopTildeAccel (L k₁ k₂ k₃ k₄ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (closedLoopTildeAccel L k₁ k₂ k₃ k₄) := by
  have ht1 := (contDiff_closedLoopHatAccel L k₁ k₂ k₃ k₄).sub
    ((contDiff_const (c := k₁)).mul contDiff_coord4)
  have ht2 := (((((contDiff_const (c := k₁)).mul (contDiff_normFactor_k2 k₂)).mul
    (contDiff_psi1_norm k₂)).mul contDiff_coord1).mul contDiff_coord3).mul contDiff_coord4
  have ht3 := ((((contDiff_psi1_norm k₂).mul contDiff_coord1).mul contDiff_coord3).sub
    ((contDiff_const (c := (1 : ℝ))).div (contDiff_normFactor_k2 k₂)
      (normFactor_k2_ne_zero k₂))).mul (contDiff_coord4.pow 2)
  exact contDiff_coord1.mul ((ht1.add ht2).add ht3)

/-- Closed-loop physical longitudinal acceleration `closedLoopAccel` is $C^\infty$ smooth on
`ℝ⁴`. -/
theorem contDiff_closedLoopAccel (L k₁ k₂ k₃ k₄ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (closedLoopAccel L k₁ k₂ k₃ k₄) := by
  have hδ : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1 * Θ.2.1) :=
    contDiff_coord1.mul contDiff_coord2
  have hz : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1 * Θ.2.2.1) :=
    contDiff_coord1.mul contDiff_coord3
  have hvhat : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1 * Θ.2.2.2) :=
    contDiff_coord1.mul contDiff_coord4
  have hN : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ normFactor (k₂ * (Θ.1 * Θ.2.1))) :=
    contDiff_normFactor.comp ((contDiff_const (c := k₂)).mul hδ)
  have hN2ne : ∀ Θ : ℝ × ℝ × ℝ × ℝ, normFactor (k₂ * (Θ.1 * Θ.2.1)) ^ 2 ≠ 0 :=
    fun Θ ↦ pow_ne_zero 2 (normFactor_ne_zero _)
  have hγ : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun Θ : ℝ × ℝ × ℝ × ℝ ↦ Θ.1 * Θ.2.2.1 - Real.arctan (k₂ * (Θ.1 * Θ.2.1))) :=
    hz.sub (Real.contDiff_arctan.comp ((contDiff_const (c := k₂)).mul hδ))
  have hp1 := contDiff_psi1.comp (hz.prodMk hγ)
  have hp2 := contDiff_psi2.comp (hz.prodMk hγ)
  have hv := hvhat.add (((contDiff_const (c := k₁)).mul hN).mul contDiff_coord1)
  have hbr1 := (contDiff_const (c := (1 : ℝ))).add
    (((contDiff_const (c := k₂ ^ 3)).mul (hδ.pow 2)).div (hN.pow 2) hN2ne)
  have hbr2 := (hN.mul (hp1.add
    ((((contDiff_const (c := k₂ ^ 2)).mul hδ).div (hN.pow 2) hN2ne).mul hp2))).mul hz
  exact (contDiff_closedLoopTildeAccel L k₁ k₂ k₃ k₄).sub
    (((contDiff_const (c := k₁)).mul hv).mul (hbr1.sub hbr2))

/-- Closed-loop range-normalized vector field `normalizedClosedLoopField` is $C^\infty$ smooth on
`ℝ⁴`. -/
theorem contDiff_normalizedClosedLoopField (L k₁ k₂ k₃ k₄ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (normalizedClosedLoopField L k₁ k₂ k₃ k₄) := by
  have hc1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦
      (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ).1) :=
    (((contDiff_const (c := -k₁)).mul contDiff_coord1).add
      (((((contDiff_const (c := k₁)).mul (contDiff_normFactor_k2 k₂)).mul
        (contDiff_psi1_norm k₂)).mul (contDiff_coord1.pow 2)).mul contDiff_coord3)).add
      (((((contDiff_psi1_norm k₂).mul (contDiff_coord1.pow 2)).mul contDiff_coord3).sub
        (contDiff_coord1.div (contDiff_normFactor_k2 k₂) (normFactor_k2_ne_zero k₂))).mul
        contDiff_coord4)
  have hc2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦
      (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ).2.1) :=
    (((contDiff_const (c := -k₁ * (k₂ - 1))).mul contDiff_coord2).add
      ((((contDiff_const (c := k₁)).mul (contDiff_normFactor_k2 k₂)).mul
        (contDiff_psi2_sub_rho_delta_psi1 k₂)).mul contDiff_coord3)).add
      ((((contDiff_psi2_sub_rho_delta_psi1 k₂).mul contDiff_coord3).add
        (((contDiff_const (c := 1 - k₂)).mul contDiff_coord2).div (contDiff_normFactor_k2 k₂)
          (normFactor_k2_ne_zero k₂))).mul contDiff_coord4)
  have hc3 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦
      (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ).2.2.1) :=
    (contDiff_tildeVarphiLaw k₁ k₂ k₃).sub
      (((contDiff_closedLoopSteering L k₁ k₂ k₃).div_const L).mul contDiff_coord4)
  have hc4 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun Θ : ℝ × ℝ × ℝ × ℝ ↦
      (normalizedClosedLoopField L k₁ k₂ k₃ k₄ Θ).2.2.2) :=
    contDiff_closedLoopHatAccel L k₁ k₂ k₃ k₄
  exact hc1.prodMk (hc2.prodMk (hc3.prodMk hc4))

/-- `normalizedClosedLoopField` is locally Lipschitz on `Set.univ` in `ℝ⁴`. -/
theorem locallyLipschitz_normalizedClosedLoopField (L k₁ k₂ k₃ k₄ : ℝ) :
    LocallyLipschitzOn Set.univ (normalizedClosedLoopField L k₁ k₂ k₃ k₄) :=
  ((contDiff_normalizedClosedLoopField L k₁ k₂ k₃ k₄).of_le
    le_top).locallyLipschitz.locallyLipschitzOn

end Smoothness

/-! ### Exact ODE Equivalences Across Backstepping and Range-Normalized Coordinates -/

section ODEEquivalences

/-- First backstepping ODE equivalence `(2) → (11)` on `polarStateSpace`. -/
theorem isForwardODESolFrom_backstep1_of_polar {L k₂ : ℝ} {a φ : ℝ → ℝ}
    {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom (fun t ↦ polarBicycleField L (a t) (φ t))
      polarStateSpace t₀ q₀ q) :
    IsForwardODESolFrom (fun t ↦ backstep1Field L k₂ (a t) (φ t))
      polarStateSpace t₀ (polarToBackstep1 k₂ q₀) (fun t ↦ polarToBackstep1 k₂ (q t)) := by
  refine ⟨hq.1 ▸ rfl, fun t ht ↦ hq.2.1 t ht, fun t ht ↦ ?_⟩
  have hqt := hq.2.2 t ht
  change HasDerivWithinAt q (polarBicycleField L (a t) (φ t) (q t)) (Ici t₀) t at hqt
  rw [polarBicycleField_def] at hqt
  obtain ⟨hρ, hδ, hγ, hv⟩ := hasDerivWithinAt_quad_coords hqt
  set ρ := (q t).1; set δ := (q t).2.1; set γ := (q t).2.2.1; set v := (q t).2.2.2
  set z := γ + Real.arctan (k₂ * δ); set N := normFactor (k₂ * δ)
  have hρne : ρ ≠ 0 := (hq.2.1 t ht).ne'
  have hNne : N ≠ 0 := normFactor_ne_zero _
  have hNsq : N ^ 2 = 1 + (k₂ * δ) ^ 2 := normFactor_sq _
  have hzγ : z - γ = Real.arctan (k₂ * δ) := by ring
  have hγz : z - Real.arctan (k₂ * δ) = γ := by ring
  have hcos : Real.cos γ = 1 / N - z * psi1 z γ := by
    have h1 := mul_psi1 z γ
    rw [hzγ, cos_arctan_eq_inv_normFactor] at h1
    linarith
  have hsin : Real.sin γ = -(k₂ * δ / N) + z * psi2 z γ := by
    have h2 := mul_psi2 z γ
    rw [hzγ, sin_arctan_eq_div_normFactor] at h2
    linarith
  have hρ' : HasDerivWithinAt (fun u ↦ (q u).1)
      (-v / N + v * psi1 z γ * z) (Ici t₀) t := by
    refine hρ.congr_deriv ?_
    rw [hcos]
    ring
  have hδ' : HasDerivWithinAt (fun u ↦ (q u).2.1)
      (-(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z γ * z) (Ici t₀) t := by
    refine hδ.congr_deriv ?_
    rw [hsin]
    ring
  have harctan : HasDerivWithinAt (fun u ↦ Real.arctan (k₂ * (q u).2.1))
      (1 / (1 + (k₂ * δ) ^ 2) * (k₂ * (v / ρ * Real.sin γ))) (Ici t₀) t := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_arctan (k₂ * δ)).comp_hasDerivWithinAt t (hδ.const_mul k₂)
  have hz' : HasDerivWithinAt (fun u ↦ (q u).2.2.1 + Real.arctan (k₂ * (q u).2.1))
      (-(v / L) * φ t - (v / ρ) * (1 + k₂ / N ^ 2) * (k₂ * δ / N - psi2 z γ * z)) (Ici t₀) t := by
    refine (hγ.add harctan).congr_deriv ?_
    rw [← hNsq, hsin]
    field_simp [hρne, hNne]
    ring
  simpa only [polarToBackstep1_def, backstep1Field_def, hγz, ρ, δ, γ, v, z, N] using
    hasDerivWithinAt_quad hρ' hδ' hz' hv

/-- Second backstepping ODE equivalence `(2) + (13) → (14)` on `polarStateSpace`. -/
theorem isForwardODESolFrom_backstep2_of_polar {L k₁ k₂ : ℝ} {atilde φ : ℝ → ℝ}
    {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom
      (fun t ↦ polarBicycleField L
        (accelFirstLaw k₁ k₂ (atilde t) (polarToBackstep2 k₁ k₂ (q t))) (φ t))
      polarStateSpace t₀ q₀ q) :
    IsForwardODESolFrom (fun t ↦ backstep2Field L k₁ k₂ (atilde t) (φ t))
      polarStateSpace t₀ (polarToBackstep2 k₁ k₂ q₀) (fun t ↦ polarToBackstep2 k₁ k₂ (q t)) := by
  have hb1 := isForwardODESolFrom_backstep1_of_polar (k₂ := k₂) hq
  refine ⟨hq.1 ▸ rfl, fun t ht ↦ hq.2.1 t ht, fun t ht ↦ ?_⟩
  have hwt := hb1.2.2 t ht
  change HasDerivWithinAt (fun u ↦ polarToBackstep1 k₂ (q u))
    (backstep1Field L k₂ (accelFirstLaw k₁ k₂ (atilde t) (polarToBackstep2 k₁ k₂ (q t))) (φ t)
      (polarToBackstep1 k₂ (q t))) (Ici t₀) t at hwt
  rw [backstep1Field_def] at hwt
  obtain ⟨hρ, hδ, hz, hv⟩ := hasDerivWithinAt_quad_coords hwt
  set ρ := (q t).1; set δ := (q t).2.1; set γ := (q t).2.2.1; set v := (q t).2.2.2
  set z := γ + Real.arctan (k₂ * δ); set N := normFactor (k₂ * δ); set vhat := v - k₁ * N * ρ
  have hρne : ρ ≠ 0 := (hq.2.1 t ht).ne'
  have hNne : N ≠ 0 := normFactor_ne_zero _
  have hγz : z - Real.arctan (k₂ * δ) = γ := by ring
  have hv_eq : v = vhat + k₁ * N * ρ := by ring
  have hρ_raw : HasDerivWithinAt (fun u ↦ (q u).1) (-v / N + v * psi1 z γ * z) (Ici t₀) t := by
    refine hρ.congr_deriv ?_
    change -v / N + v * psi1 z (z - Real.arctan (k₂ * δ)) * z = _
    rw [hγz]
  have hδ_raw : HasDerivWithinAt (fun u ↦ (q u).2.1)
      (-(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z γ * z) (Ici t₀) t := by
    refine hδ.congr_deriv ?_
    change -(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z (z - Real.arctan (k₂ * δ)) * z = _
    rw [hγz]
  have hz_raw : HasDerivWithinAt (fun u ↦ (q u).2.2.1 + Real.arctan (k₂ * (q u).2.1))
      (-(v / L) * φ t - (v / ρ) * (1 + k₂ / N ^ 2) * (k₂ * δ / N - psi2 z γ * z)) (Ici t₀) t := by
    refine hz.congr_deriv ?_
    change -(v / L) * φ t - (v / ρ) * (1 + k₂ / N ^ 2) *
      (k₂ * δ / N - psi2 z (z - Real.arctan (k₂ * δ)) * z) = _
    rw [hγz]
  have hρ' : HasDerivWithinAt (fun u ↦ (q u).1)
      (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat) (Ici t₀) t := by
    refine hρ_raw.congr_deriv ?_
    rw [hv_eq]
    field_simp [hNne]
    ring
  have hδ' : HasDerivWithinAt (fun u ↦ (q u).2.1)
      (-k₁ * k₂ * δ + k₁ * N * psi2 z γ * z +
        (vhat / ρ) * (psi2 z γ * z - k₂ * N⁻¹ * δ)) (Ici t₀) t := by
    refine hδ_raw.congr_deriv ?_
    rw [hv_eq]
    field_simp [hρne, hNne]
    ring
  have hz' : HasDerivWithinAt (fun u ↦ (q u).2.2.1 + Real.arctan (k₂ * (q u).2.1))
      (((vhat + k₁ * N * ρ) / ρ) * (1 + k₂ / N ^ 2) * (psi2 z γ * z - k₂ * δ / N) -
        ((vhat + k₁ * N * ρ) / L) * φ t) (Ici t₀) t := by
    refine hz_raw.congr_deriv ?_
    rw [hv_eq]
    ring
  have hN_deriv : HasDerivWithinAt (fun u ↦ normFactor (k₂ * (q u).2.1))
      ((k₂ * δ / N) * (k₂ * (-(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z γ * z))) (Ici t₀) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_normFactor (k₂ * δ)).comp_hasDerivWithinAt t (hδ_raw.const_mul k₂)
  have hprod : HasDerivWithinAt (fun u ↦ k₁ * normFactor (k₂ * (q u).2.1) * (q u).1)
      ((k₁ * ((k₂ * δ / N) * (k₂ * (-(v / ρ) * (k₂ * δ / N) + (v / ρ) * psi2 z γ * z)))) * ρ +
        (k₁ * N) * (-v / N + v * psi1 z γ * z)) (Ici t₀) t :=
    (hN_deriv.const_mul k₁).mul hρ_raw
  have hvhat' : HasDerivWithinAt (fun u ↦ (q u).2.2.2 - k₁ * normFactor (k₂ * (q u).2.1) * (q u).1)
      (atilde t) (Ici t₀) t := by
    refine (hv.sub hprod).congr_deriv ?_
    simp only [accelFirstLaw_def, polarToBackstep2_def]
    change (atilde t - k₁ * (vhat + k₁ * N * ρ) *
        (1 + k₂ ^ 3 * δ ^ 2 / N ^ 2 -
          N * (psi1 z (z - Real.arctan (k₂ * δ)) +
            k₂ ^ 2 * δ / N ^ 2 * psi2 z (z - Real.arctan (k₂ * δ))) * z)) -
      (k₁ * (k₂ * δ / N * (k₂ * (-(v / ρ) * (k₂ * δ / N) + v / ρ * psi2 z γ * z))) * ρ +
        k₁ * N * (-v / N + v * psi1 z γ * z)) = atilde t
    rw [hγz, hv_eq]
    field_simp [hρne, hNne]
    ring
  simpa only [polarToBackstep2_def, backstep2Field_def, hγz, ρ, δ, γ, v, z, N, vhat] using
    hasDerivWithinAt_quad hρ' hδ' hz' hvhat'

/-- Forward ODE pushforward `(2) + (13) + (18) + (19) → (20)` from polar to range-normalized
coordinates on `polarStateSpace`. -/
theorem isForwardODESolFrom_normalized_of_polar {L k₁ k₂ : ℝ} (hL : L ≠ 0) (hk₁ : k₁ ≠ 0)
    {tildeVarphi hatA : ℝ → ℝ} {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom
      (fun t ↦
        let Θ := polarToNormalized k₁ k₂ (q t)
        let φ := steeringLaw L k₁ k₂ (tildeVarphi t) Θ
        let atilde := tildeAccelLaw k₁ k₂ (hatA t) Θ
        let a := accelFirstLaw k₁ k₂ atilde (polarToBackstep2 k₁ k₂ (q t))
        polarBicycleField L a φ)
      polarStateSpace t₀ q₀ q) :
    IsForwardODESolFrom
      (fun t ↦
        let Θ := polarToNormalized k₁ k₂ (q t)
        let φ := steeringLaw L k₁ k₂ (tildeVarphi t) Θ
        normalizedOpenLoopField L k₁ k₂ (tildeVarphi t) (hatA t) φ)
      polarStateSpace t₀ (polarToNormalized k₁ k₂ q₀) (fun t ↦ polarToNormalized k₁ k₂ (q t)) := by
  let atildeF : ℝ → ℝ := fun t ↦ tildeAccelLaw k₁ k₂ (hatA t) (polarToNormalized k₁ k₂ (q t))
  let φF : ℝ → ℝ := fun t ↦ steeringLaw L k₁ k₂ (tildeVarphi t) (polarToNormalized k₁ k₂ (q t))
  have hb2 := isForwardODESolFrom_backstep2_of_polar (L := L) (k₁ := k₁) (k₂ := k₂)
    (atilde := atildeF) (φ := φF) hq
  refine ⟨hq.1 ▸ rfl, fun t ht ↦ hq.2.1 t ht, fun t ht ↦ ?_⟩
  have hwt := hb2.2.2 t ht
  change HasDerivWithinAt (fun u ↦ polarToBackstep2 k₁ k₂ (q u))
    (backstep2Field L k₁ k₂ (atildeF t) (φF t) (polarToBackstep2 k₁ k₂ (q t))) (Ici t₀) t at hwt
  rw [backstep2Field_def] at hwt
  obtain ⟨hρ, hδ, hz, hvhat⟩ := hasDerivWithinAt_quad_coords hwt
  set ρ := (q t).1; set δ := (q t).2.1; set γ := (q t).2.2.1; set v := (q t).2.2.2
  set z := γ + Real.arctan (k₂ * δ); set N := normFactor (k₂ * δ)
  set vhat := v - k₁ * N * ρ
  set δb := δ / ρ; set zb := z / ρ; set vb := v / ρ - k₁ * N
  have hρne : ρ ≠ 0 := (hq.2.1 t ht).ne'
  have hNne : N ≠ 0 := normFactor_ne_zero _
  have hkd : k₂ * ρ * δb = k₂ * δ := by
    dsimp [δb]
    field_simp [hρne]
  have hrzb : ρ * zb = z := mul_div_cancel₀ z hρne
  have hrδb : ρ * δb = δ := mul_div_cancel₀ δ hρne
  have hγnorm : gammaOfNormalized k₂ (polarToNormalized k₁ k₂ (q t)) = γ := by
    simp only [gammaOfNormalized_def, polarToNormalized_def]
    change ρ * zb - Real.arctan (k₂ * ρ * δb) = γ
    rw [hrzb, hkd]
    dsimp [z]
    ring
  have hγz : z - Real.arctan (k₂ * δ) = γ := by ring
  have hvhat_eq : vhat = ρ * vb := by
    dsimp [vhat, vb]
    field_simp [hρne]
  have hρ_raw : HasDerivWithinAt (fun u ↦ (q u).1)
      (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat) (Ici t₀) t := by
    simpa only [polarToBackstep2_def, hγz, ρ, δ, γ, v, z, N, vhat] using hρ
  have hδ_raw : HasDerivWithinAt (fun u ↦ (q u).2.1)
      (-k₁ * k₂ * δ + k₁ * N * psi2 z γ * z +
        (vhat / ρ) * (psi2 z γ * z - k₂ * N⁻¹ * δ)) (Ici t₀) t := by
    simpa only [polarToBackstep2_def, hγz, ρ, δ, γ, v, z, N, vhat] using hδ
  have hz_raw : HasDerivWithinAt (fun u ↦ (q u).2.2.1 + Real.arctan (k₂ * (q u).2.1))
      (((vhat + k₁ * N * ρ) / ρ) * (1 + k₂ / N ^ 2) * (psi2 z γ * z - k₂ * δ / N) -
        ((vhat + k₁ * N * ρ) / L) * φF t) (Ici t₀) t := by
    simpa only [polarToBackstep2_def, hγz, ρ, δ, γ, v, z, N, vhat] using hz
  have hvhat_raw : HasDerivWithinAt
      (fun u ↦ (q u).2.2.2 - k₁ * normFactor (k₂ * (q u).2.1) * (q u).1)
      (atildeF t) (Ici t₀) t := by
    simpa only [polarToBackstep2_def, ρ, δ, γ, v, z, N, vhat] using hvhat
  have hρ' : HasDerivWithinAt (fun u ↦ (q u).1)
      (-k₁ * ρ + k₁ * N * psi1 z γ * ρ ^ 2 * zb + (psi1 z γ * ρ ^ 2 * zb - ρ / N) * vb)
      (Ici t₀) t := by
    refine hρ_raw.congr_deriv ?_
    rw [hvhat_eq, ← hrzb]
    field_simp [hNne]
  have hδb' : HasDerivWithinAt (fun u ↦ (q u).2.1 / (q u).1)
      (-k₁ * (k₂ - 1) * δb + k₁ * N * (psi2 z γ - ρ * δb * psi1 z γ) * zb +
        ((psi2 z γ - ρ * δb * psi1 z γ) * zb + (1 - k₂) * δb / N) * vb) (Ici t₀) t := by
    refine (hδ_raw.div hρ_raw hρne).congr_deriv ?_
    change ((-k₁ * k₂ * δ + k₁ * N * psi2 z γ * z +
        (vhat / ρ) * (psi2 z γ * z - k₂ * N⁻¹ * δ)) * ρ -
      δ * (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat)) / ρ ^ 2 = _
    rw [hvhat_eq, ← hrzb, ← hrδb]
    field_simp [hρne, hNne]
    ring
  have hzb' : HasDerivWithinAt (fun u ↦ ((q u).2.2.1 + Real.arctan (k₂ * (q u).2.1)) / (q u).1)
      (tildeVarphi t - (φF t / L) * vb) (Ici t₀) t := by
    refine (hz_raw.div hρ_raw hρne).congr_deriv ?_
    have hφ_eq : φF t = (L / (k₁ * N)) *
        (-tildeVarphi t + k₁ * zb - k₁ * ρ * N * psi1 z γ * zb ^ 2 +
          (k₁ + k₁ * k₂ / N ^ 2) * (N * psi2 z γ * zb - k₂ * δb) +
          ((N⁻¹ - ρ * zb * psi1 z γ) * zb +
            (1 + k₂ / N ^ 2) * (psi2 z γ * zb - k₂ * δb / N)) * vb) := by
      change steeringLaw L k₁ k₂ (tildeVarphi t) (polarToNormalized k₁ k₂ (q t)) = _
      rw [steeringLaw_def, hγnorm]
      change (L / (k₁ * normFactor (k₂ * ρ * δb))) * _ = _
      rw [hkd, hrzb]
    change ((((vhat + k₁ * N * ρ) / ρ) * (1 + k₂ / N ^ 2) * (psi2 z γ * z - k₂ * δ / N) -
        ((vhat + k₁ * N * ρ) / L) * φF t) * ρ -
      z * (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat)) / ρ ^ 2 =
      tildeVarphi t - φF t / L * vb
    rw [hvhat_eq, hφ_eq, ← hrzb, ← hrδb]
    field_simp [hρne, hNne, hk₁, hL]
    ring
  have hvb_div : HasDerivWithinAt
      (fun u ↦ ((q u).2.2.2 - k₁ * normFactor (k₂ * (q u).2.1) * (q u).1) / (q u).1)
      (hatA t) (Ici t₀) t := by
    refine (hvhat_raw.div hρ_raw hρne).congr_deriv ?_
    have hat_eq : atildeF t = ρ * (hatA t - k₁ * vb + k₁ * N * psi1 z γ * ρ * zb * vb +
        (psi1 z γ * ρ * zb - 1 / N) * vb ^ 2) := by
      change tildeAccelLaw k₁ k₂ (hatA t) (polarToNormalized k₁ k₂ (q t)) = _
      rw [tildeAccelLaw_def, hγnorm]
      change ρ * (hatA t - k₁ * vb +
        k₁ * normFactor (k₂ * ρ * δb) * psi1 (ρ * zb) γ * ρ * zb * vb +
        (psi1 (ρ * zb) γ * ρ * zb - 1 / normFactor (k₂ * ρ * δb)) * vb ^ 2) = _
      rw [hkd, hrzb]
    change (atildeF t * ρ -
      vhat * (-k₁ * ρ + k₁ * N * ρ * psi1 z γ * z + (psi1 z γ * z - N⁻¹) * vhat)) / ρ ^ 2 =
      hatA t
    rw [hat_eq, hvhat_eq, ← hrzb]
    field_simp [hρne, hNne]
    ring
  have hvb' : HasDerivWithinAt
      (fun u ↦ (q u).2.2.2 / (q u).1 - k₁ * normFactor (k₂ * (q u).2.1)) (hatA t) (Ici t₀) t := by
    refine hvb_div.congr_of_mem (fun u hu ↦ ?_) ht
    have hune : (q u).1 ≠ 0 := (hq.2.1 u hu).ne'
    field_simp [hune]
  have hgoal := hasDerivWithinAt_quad hρ' hδb' hzb' hvb'
  change HasDerivWithinAt (fun u ↦ polarToNormalized k₁ k₂ (q u))
    (normalizedOpenLoopField L k₁ k₂ (tildeVarphi t) (hatA t) (φF t)
      (polarToNormalized k₁ k₂ (q t))) (Ici t₀) t
  rw [normalizedOpenLoopField_def]
  simp only [hγnorm]
  change HasDerivWithinAt (fun u ↦ polarToNormalized k₁ k₂ (q u))
    (-k₁ * ρ + k₁ * normFactor (k₂ * ρ * δb) * psi1 (ρ * zb) γ * ρ ^ 2 * zb +
        (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / normFactor (k₂ * ρ * δb)) * vb,
      -k₁ * (k₂ - 1) * δb + k₁ * normFactor (k₂ * ρ * δb) *
          (psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb +
        ((psi2 (ρ * zb) γ - ρ * δb * psi1 (ρ * zb) γ) * zb +
          (1 - k₂) * δb / normFactor (k₂ * ρ * δb)) * vb,
      tildeVarphi t - φF t / L * vb,
      hatA t) (Ici t₀) t
  rw [hkd, hrzb]
  exact hgoal

/-- Reverse ODE pushforward `(20) + (19) → (2) + (13) + (18)` from range-normalized to polar
coordinates on `polarStateSpace`. -/
theorem isForwardODESolFrom_polar_of_normalized {L k₁ k₂ : ℝ} (hL : L ≠ 0) (hk₁ : k₁ ≠ 0)
    {tildeVarphi hatA : ℝ → ℝ} {t₀ : ℝ} {Θ₀ : ℝ × ℝ × ℝ × ℝ} {Θ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΘ : IsForwardODESolFrom
      (fun t ↦ normalizedOpenLoopField L k₁ k₂ (tildeVarphi t) (hatA t)
        (steeringLaw L k₁ k₂ (tildeVarphi t) (Θ t)))
      polarStateSpace t₀ Θ₀ Θ) :
    IsForwardODESolFrom
      (fun t ↦
        let φ := steeringLaw L k₁ k₂ (tildeVarphi t) (Θ t)
        let atilde := tildeAccelLaw k₁ k₂ (hatA t) (Θ t)
        let a := accelFirstLaw k₁ k₂ atilde
          ((Θ t).1, (Θ t).1 * (Θ t).2.1, (Θ t).1 * (Θ t).2.2.1, (Θ t).1 * (Θ t).2.2.2)
        polarBicycleField L a φ)
      polarStateSpace t₀ (normalizedToPolar k₁ k₂ Θ₀) (fun t ↦ normalizedToPolar k₁ k₂ (Θ t)) := by
  refine ⟨hΘ.1 ▸ rfl, fun t ht ↦ hΘ.2.1 t ht, fun t ht ↦ ?_⟩
  let φ := steeringLaw L k₁ k₂ (tildeVarphi t) (Θ t)
  have hΘt := hΘ.2.2 t ht
  change HasDerivWithinAt Θ
    (normalizedOpenLoopField L k₁ k₂ (tildeVarphi t) (hatA t) φ (Θ t)) (Ici t₀) t at hΘt
  rw [normalizedOpenLoopField_def] at hΘt
  obtain ⟨hρ, hδb, hzb, hvb⟩ := hasDerivWithinAt_quad_coords hΘt
  set ρ := (Θ t).1
  set δb := (Θ t).2.1
  set zb := (Θ t).2.2.1
  set vb := (Θ t).2.2.2
  set γ := gammaOfNormalized k₂ (Θ t)
  set N := normFactor (k₂ * ρ * δb)
  set v := ρ * vb + k₁ * ρ * N
  have hρne : ρ ≠ 0 := (hΘ.2.1 t ht).ne'
  have hNne : N ≠ 0 := normFactor_ne_zero _
  have hNsq : N ^ 2 = 1 + (k₂ * ρ * δb) ^ 2 := normFactor_sq _
  have hrzγ : ρ * zb - γ = Real.arctan (k₂ * ρ * δb) := by
    dsimp [γ]
    rw [gammaOfNormalized_def]
    ring
  have hcos : Real.cos γ = 1 / N - ρ * zb * psi1 (ρ * zb) γ := by
    have h1 := mul_psi1 (ρ * zb) γ
    rw [hrzγ, cos_arctan_eq_inv_normFactor] at h1
    linarith
  have hsin : Real.sin γ = -(k₂ * ρ * δb / N) + ρ * zb * psi2 (ρ * zb) γ := by
    have h2 := mul_psi2 (ρ * zb) γ
    rw [hrzγ, sin_arctan_eq_div_normFactor] at h2
    linarith
  have hρ' : HasDerivWithinAt (fun u ↦ (Θ u).1) (-v * Real.cos γ) (Ici t₀) t := by
    refine hρ.congr_deriv ?_
    rw [hcos]
    dsimp [v]
    field_simp [hNne]
    ring
  have hδ' : HasDerivWithinAt (fun u ↦ (Θ u).1 * (Θ u).2.1)
      ((v / ρ) * Real.sin γ) (Ici t₀) t := by
    refine (hρ.mul hδb).congr_deriv ?_
    rw [hsin]
    dsimp [v]
    field_simp [hρne, hNne]
    ring
  have harctan : HasDerivWithinAt (fun u ↦ Real.arctan (k₂ * (Θ u).1 * (Θ u).2.1))
      ((1 + (k₂ * ρ * δb) ^ 2)⁻¹ * (k₂ * ((v / ρ) * Real.sin γ))) (Ici t₀) t := by
    have hmul : (fun u ↦ Real.arctan (k₂ * (Θ u).1 * (Θ u).2.1)) =
        (fun u ↦ Real.arctan (k₂ * ((Θ u).1 * (Θ u).2.1))) := by
      funext u
      rw [mul_assoc]
    rw [hmul]
    refine ((Real.hasDerivAt_arctan (k₂ * (ρ * δb))).comp_hasDerivWithinAt t
      (hδ'.const_mul k₂)).congr_deriv ?_
    ring
  have hγ' : HasDerivWithinAt
      (fun u ↦ (Θ u).1 * (Θ u).2.2.1 - Real.arctan (k₂ * (Θ u).1 * (Θ u).2.1))
      ((v / ρ) * Real.sin γ - (v / L) * φ) (Ici t₀) t := by
    refine ((hρ.mul hzb).sub harctan).congr_deriv ?_
    have hφ_def : φ = (L / (k₁ * N)) *
        (-tildeVarphi t + k₁ * zb - k₁ * ρ * N * psi1 (ρ * zb) γ * zb ^ 2 +
          (k₁ + k₁ * k₂ / N ^ 2) * (N * psi2 (ρ * zb) γ * zb - k₂ * δb) +
          ((N⁻¹ - ρ * zb * psi1 (ρ * zb) γ) * zb +
            (1 + k₂ / N ^ 2) * (psi2 (ρ * zb) γ * zb - k₂ * δb / N)) * vb) := rfl
    rw [← hNsq, hsin, hφ_def]
    dsimp [v]
    field_simp [hρne, hNne, hk₁, hL]
    ring
  have hN_deriv : HasDerivWithinAt (fun u ↦ normFactor (k₂ * (Θ u).1 * (Θ u).2.1))
      ((k₂ * ρ * δb / N) * (k₂ * ((v / ρ) * Real.sin γ))) (Ici t₀) t := by
    have hmul : (fun u ↦ normFactor (k₂ * (Θ u).1 * (Θ u).2.1)) =
        (fun u ↦ normFactor (k₂ * ((Θ u).1 * (Θ u).2.1))) := by
      funext u
      rw [mul_assoc]
    rw [hmul]
    refine ((hasDerivAt_normFactor (k₂ * (ρ * δb))).comp_hasDerivWithinAt t
      (hδ'.const_mul k₂)).congr_deriv ?_
    dsimp only [N]
    rw [mul_assoc]
  have hv' : HasDerivWithinAt
      (fun u ↦ (Θ u).1 * (Θ u).2.2.2 + k₁ * (Θ u).1 * normFactor (k₂ * (Θ u).1 * (Θ u).2.1))
      (accelFirstLaw k₁ k₂ (tildeAccelLaw k₁ k₂ (hatA t) (Θ t))
        (ρ, ρ * δb, ρ * zb, ρ * vb)) (Ici t₀) t := by
    have h1 := hρ.mul hvb
    have h2 := (hρ.const_mul k₁).mul hN_deriv
    refine (h1.add h2).congr_deriv ?_
    simp only [accelFirstLaw_def, tildeAccelLaw_def]
    have hkd_assoc : k₂ * (ρ * δb) = k₂ * ρ * δb := by ring
    have hγ_eq : ρ * zb - Real.arctan (k₂ * ρ * δb) = γ := rfl
    rw [hkd_assoc, hγ_eq]
    change (-k₁ * ρ + k₁ * N * psi1 (ρ * zb) γ * ρ ^ 2 * zb +
          (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / N) * vb) * vb + ρ * hatA t +
        (k₁ * (-k₁ * ρ + k₁ * N * psi1 (ρ * zb) γ * ρ ^ 2 * zb +
          (psi1 (ρ * zb) γ * ρ ^ 2 * zb - ρ / N) * vb) * N +
        k₁ * ρ * (k₂ * ρ * δb / N * (k₂ * (v / ρ * Real.sin γ)))) =
      ρ * (hatA t - k₁ * vb + k₁ * N * psi1 (ρ * zb) γ * ρ * zb * vb +
        (psi1 (ρ * zb) γ * ρ * zb - 1 / N) * vb ^ 2) -
      k₁ * (ρ * vb + k₁ * N * ρ) *
        (1 + k₂ ^ 3 * (ρ * δb) ^ 2 / N ^ 2 -
          N * (psi1 (ρ * zb) γ + k₂ ^ 2 * (ρ * δb) / N ^ 2 * psi2 (ρ * zb) γ) * (ρ * zb))
    rw [hsin]
    dsimp [v]
    field_simp [hρne, hNne]
    ring
  simpa only [normalizedToPolar_def, polarBicycleField_def, gammaOfNormalized_def,
    ρ, δb, zb, vb, γ, N, v, φ] using hasDerivWithinAt_quad hρ' hδ' hγ' hv'

/-- Closed-loop ODE pushforward from the polar bicycle `(2)` to the range-normalized system `(20)`
on `polarStateSpace`. -/
theorem isForwardODESolFrom_normalizedClosedLoop_of_polarClosedLoop
    {L k₁ k₂ k₃ k₄ : ℝ} (hL : L ≠ 0) (hk₁ : k₁ ≠ 0)
    {t₀ : ℝ} {q₀ : ℝ × ℝ × ℝ × ℝ} {q : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hq : IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ q₀ q) :
    IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ (polarToNormalized k₁ k₂ q₀) (fun t ↦ polarToNormalized k₁ k₂ (q t)) := by
  have hq' : IsForwardODESolFrom
      (fun t ↦
        let Θ := polarToNormalized k₁ k₂ (q t)
        let φ := steeringLaw L k₁ k₂ (tildeVarphiLaw k₁ k₂ k₃ Θ) Θ
        let atilde := tildeAccelLaw k₁ k₂ (closedLoopHatAccel L k₁ k₂ k₃ k₄ Θ) Θ
        let a := accelFirstLaw k₁ k₂ atilde (polarToBackstep2 k₁ k₂ (q t))
        polarBicycleField L a φ)
      polarStateSpace t₀ q₀ q := by
    refine ⟨hq.1, hq.2.1, fun t ht ↦ ?_⟩
    have hmem : q t ∈ polarStateSpace := hq.2.1 t ht
    have hscale : polarToBackstep2 k₁ k₂ (q t) =
        ((polarToNormalized k₁ k₂ (q t)).1,
          (polarToNormalized k₁ k₂ (q t)).1 * (polarToNormalized k₁ k₂ (q t)).2.1,
          (polarToNormalized k₁ k₂ (q t)).1 * (polarToNormalized k₁ k₂ (q t)).2.2.1,
          (polarToNormalized k₁ k₂ (q t)).1 * (polarToNormalized k₁ k₂ (q t)).2.2.2) := by
      conv_lhs => rw [← normalizedToPolar_polarToNormalized (k₁ := k₁) (k₂ := k₂) hmem]
      exact polarToBackstep2_normalizedToPolar k₁ k₂ _
    have hqt := hq.2.2 t ht
    refine hqt.congr_deriv ?_
    simp only [polarClosedLoopField_def, closedLoopAccel_def, closedLoopTildeAccel_def,
      closedLoopSteering_def, hscale]
  have hres := isForwardODESolFrom_normalized_of_polar hL hk₁
    (tildeVarphi := fun t ↦ tildeVarphiLaw k₁ k₂ k₃ (polarToNormalized k₁ k₂ (q t)))
    (hatA := fun t ↦ closedLoopHatAccel L k₁ k₂ k₃ k₄ (polarToNormalized k₁ k₂ (q t))) hq'
  refine ⟨hres.1, hres.2.1, fun t ht ↦ ?_⟩
  simpa only [normalizedClosedLoopField_def, closedLoopSteering_def] using hres.2.2 t ht

/-- Closed-loop ODE pushforward from the range-normalized system `(20)` to the polar bicycle `(2)`
on `polarStateSpace`. -/
theorem isForwardODESolFrom_polarClosedLoop_of_normalizedClosedLoop
    {L k₁ k₂ k₃ k₄ : ℝ} (hL : L ≠ 0) (hk₁ : k₁ ≠ 0)
    {t₀ : ℝ} {Θ₀ : ℝ × ℝ × ℝ × ℝ} {Θ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΘ : IsForwardODESolFrom (fun _ ↦ normalizedClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ Θ₀ Θ) :
    IsForwardODESolFrom (fun _ ↦ polarClosedLoopField L k₁ k₂ k₃ k₄)
      polarStateSpace t₀ (normalizedToPolar k₁ k₂ Θ₀) (fun t ↦ normalizedToPolar k₁ k₂ (Θ t)) := by
  have hΘ' : IsForwardODESolFrom
      (fun t ↦ normalizedOpenLoopField L k₁ k₂
        (tildeVarphiLaw k₁ k₂ k₃ (Θ t))
        (closedLoopHatAccel L k₁ k₂ k₃ k₄ (Θ t))
        (steeringLaw L k₁ k₂ (tildeVarphiLaw k₁ k₂ k₃ (Θ t)) (Θ t)))
      polarStateSpace t₀ Θ₀ Θ := by
    refine ⟨hΘ.1, hΘ.2.1, fun t ht ↦ ?_⟩
    simpa only [normalizedClosedLoopField_def, closedLoopSteering_def] using hΘ.2.2 t ht
  have hres := isForwardODESolFrom_polar_of_normalized hL hk₁
    (tildeVarphi := fun t ↦ tildeVarphiLaw k₁ k₂ k₃ (Θ t))
    (hatA := fun t ↦ closedLoopHatAccel L k₁ k₂ k₃ k₄ (Θ t)) hΘ'
  refine ⟨hres.1, hres.2.1, fun t ht ↦ ?_⟩
  have hinv : polarToNormalized k₁ k₂ (normalizedToPolar k₁ k₂ (Θ t)) = Θ t :=
    polarToNormalized_normalizedToPolar (hΘ.2.1 t ht)
  refine (hres.2.2 t ht).congr_deriv ?_
  simp only [polarClosedLoopField_def, hinv, closedLoopAccel_def, closedLoopTildeAccel_def,
    closedLoopSteering_def]

end ODEEquivalences

end Papers.arxiv_2607_26442
