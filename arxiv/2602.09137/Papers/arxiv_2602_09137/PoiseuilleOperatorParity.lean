module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_09137.ObliqueWaveSymmetry

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Poiseuille State-Space Operator Parity and Hilbert Block Adjoints

Formalization of Appendix G (`\label{app.GalilTrEven}`, Eqs. `(G2)`–`(G4)`, lines 2449–2527) for
the Poiseuille `(v, η)` state-space operators and bounded `3 × 3` Hilbert-space block parity of
Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard
Lean axioms:

1. **Poiseuille `(v, η)` state-space & forcing parity (`PRF2026:2449–2472`)**: `dirichletLapInv`
   a.e.-congruence and reflection laws, parity intertwining of `osSqARepaired11`, `osSqA21`,
   `osSqA22`, `osSqBRepaired1`, `osSqBRepaired2`, and `osSqCRepaired` under `stateParity2` and
   `forceParity3`, and full strong frequency-response intertwining.
2. **Signed `3 × 3` parity involution & Hilbert-space adjoints (`Eqs. (G2)–(G4)`)**:
   equivalence between `IsParityBlock3 P M` and commutation with `signedParity3 P = diag(-P, P,
   -P)`, matrix multiplication/adjoint closure, `blockComponent3` extraction, and
   `IsEvenOp (signedParity3Lp P)` invariance for `G`, `G ∘ G†`, and `G† ∘ G` on
   `WithLp 2 (Fin 3 → H)`.

## Source correspondence

* Appendix G (`\label{app.GalilTrEven}`, Eqs. `(G2)`–`(G4)`, lines 2449–2527) and Section 3.1
  of `arXiv:2602.09137v3`.

## Formalization notes

Uses repaired Eq. `(A1)` operators (`osSqARepaired11`, `osSqBRepaired1`, `osSqCRepaired`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

/-! ### Section 1: Poiseuille `(v, η)` State-Space and Strong Frequency-Response Parity -/

section PoiseuilleStateSpaceParity

/-- Congruence of `dirichletLapInv` on `[-1, 1]` under a.e.-equal `L²(-1, 1)` forcings. -/
theorem dirichletLapInv_congr_ae (k : ℝ × ℝ) {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g)
    (hfg : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g) :
    Set.EqOn (dirichletLapInv k f hf) (dirichletLapInv k g hg) (Set.Icc (-1 : ℝ) 1) := by
  refine dirichletLapInv_unique_on_Icc k g hg (dirichletLapInv_isInH2 k f hf)
    (dirichletLapInv_bc k f hf).1 (dirichletLapInv_bc k f hf).2 ?_
  filter_upwards [dirichletLapInv_ae_eq k f hf, hfg] with y h1 h2
  rw [h1, h2]

/-- Negation law for `dirichletLapInv` on `[-1, 1]`. -/
theorem dirichletLapInv_neg (k : ℝ × ℝ) (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    Set.EqOn (dirichletLapInv k (-f) hf.neg) (fun y ↦ -(dirichletLapInv k f hf y))
      (Set.Icc (-1 : ℝ) 1) := by
  refine (dirichletLapInv_unique_on_Icc k (-f) hf.neg (dirichletLapInv_isInH2 k f hf).neg
    (by simp [(dirichletLapInv_bc k f hf).1]) (by simp [(dirichletLapInv_bc k f hf).2]) ?_).symm
  filter_upwards [dirichletLapInv_ae_eq k f hf] with y hy
  change deriv (deriv (-dirichletLapInv k f hf)) y -
      ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * (-dirichletLapInv k f hf y) = (-f) y
  have hd2 : deriv (deriv (-dirichletLapInv k f hf)) y =
      -deriv (deriv (dirichletLapInv k f hf)) y := by
    have hd1 : deriv (-dirichletLapInv k f hf) = fun s ↦ -deriv (dirichletLapInv k f hf) s :=
      funext fun s ↦ deriv.neg
    rw [hd1]; exact deriv.neg
  rw [hd2, Pi.neg_apply]; linear_combination -hy

/-- Reflection invariance of `dirichletLapInv`: `Δ_k⁻¹ (Π f) = Π (Δ_k⁻¹ f)` on `[-1, 1]`. -/
theorem dirichletLapInv_reflectFun (k : ℝ × ℝ) (f : ℝ → ℂ)
    (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    Set.EqOn (dirichletLapInv k (reflectFun f) (reflectFun_isInL2Interval hf))
      (reflectFun (dirichletLapInv k f hf)) (Set.Icc (-1 : ℝ) 1) := by
  refine (dirichletLapInv_unique_on_Icc k (reflectFun f) (reflectFun_isInL2Interval hf)
    (reflectFun_isInH2Interval (dirichletLapInv_isInH2 k f hf)).1
    (by simp [(dirichletLapInv_bc k f hf).2])
    (by simp [(dirichletLapInv_bc k f hf).1]) ?_).symm
  have hae := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (dirichletLapInv_ae_eq k f hf)
  filter_upwards [hae] with y hy
  rw [deriv2_reflectFun, reflectFun_apply, reflectFun_apply]; exact hy

/-- Reflection intertwining for `modeLaplacian k`: `Δ_k (Π u) = Π (Δ_k u)`. -/
theorem modeLaplacian_reflectFun (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) :
    modeLaplacian k (reflectFun u) y = reflectFun (modeLaplacian k u) y := by
  rw [modeLaplacian_apply, deriv2_reflectFun, reflectFun_apply, reflectFun_apply,
    modeLaplacian_apply]

/-- Reflection intertwining for `modeBiharmonic k`: `Δ_k² (Π u) = Π (Δ_k² u)`. -/
theorem modeBiharmonic_reflectFun (k : ℝ × ℝ) (u : ℝ → ℂ) (y : ℝ) :
    modeBiharmonic k (reflectFun u) y = reflectFun (modeBiharmonic k u) y := by
  have hfn : modeLaplacian k (reflectFun u) = reflectFun (modeLaplacian k u) :=
    funext fun s ↦ modeLaplacian_reflectFun k u s
  change modeLaplacian k (modeLaplacian k (reflectFun u)) y =
    reflectFun (modeLaplacian k (modeLaplacian k u)) y
  rw [hfn]; exact modeLaplacian_reflectFun k (modeLaplacian k u) y

/-- Poiseuille Orr–Sommerfeld diagonal entry `A₁₁` commutes with `Π` on `[-1, 1]`
(`PRF2026:2449–2472`). -/
theorem osSqARepaired11_poiseuille_reflectFun (Re c : ℝ) (k : ℝ × ℝ) (v : ℝ → ℂ)
    (h1 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k (reflectFun v) y -
        Complex.I * (k.1 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian k (reflectFun v) y +
        Complex.I * (k.1 : ℂ) * ((-2 : ℝ) : ℂ) * reflectFun v y)
    (h2 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k v y -
        Complex.I * (k.1 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian k v y +
        Complex.I * (k.1 : ℂ) * ((-2 : ℝ) : ℂ) * v y) :
    Set.EqOn
      (osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c k (reflectFun v) h1)
      (reflectFun (osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c k v h2))
      (Set.Icc (-1 : ℝ) 1) := by
  have hae : (fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k (reflectFun v) y -
        Complex.I * (k.1 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian k (reflectFun v) y +
        Complex.I * (k.1 : ℂ) * ((-2 : ℝ) : ℂ) * reflectFun v y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      reflectFun (fun y ↦
        ((1 / Re : ℝ) : ℂ) * modeBiharmonic k v y -
          Complex.I * (k.1 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
            modeLaplacian k v y +
          Complex.I * (k.1 : ℂ) * ((-2 : ℝ) : ℂ) * v y) := by
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [modeBiharmonic_reflectFun, modeLaplacian_reflectFun, reflectFun_apply, reflectFun_apply,
      reflectFun_apply, reflectFun_apply, TauCeti.PDE.poiseuilleProfile_apply,
      TauCeti.PDE.poiseuilleProfile_apply]
    ring_nf
  exact (dirichletLapInv_congr_ae k h1 (reflectFun_isInL2Interval h2) hae).trans
    (dirichletLapInv_reflectFun k _ h2)

/-- Poiseuille lift-up entry `A₂₁` anti-commutes with `Π` (`A₂₁ (Π v) = -Π (A₂₁ v)`). -/
theorem osSqA21_poiseuille_reflectFun (k : ℝ × ℝ) (v : ℝ → ℂ) (y : ℝ) :
    osSqA21 (fun s ↦ -2 * s) k (reflectFun v) y =
      -reflectFun (osSqA21 (fun s ↦ -2 * s) k v) y := by
  simp only [osSqA21_apply, reflectFun_apply]; push_cast; ring

/-- Poiseuille Squire diagonal entry `A₂₂` commutes with `-Π` (`A₂₂ (-Π η) = -Π (A₂₂ η)`). -/
theorem osSqA22_poiseuille_reflectFun (Re c : ℝ) (k : ℝ × ℝ) (η : ℝ → ℂ) (y : ℝ) :
    osSqA22 Re TauCeti.PDE.poiseuilleProfile c k (-reflectFun η) y =
      -reflectFun (osSqA22 Re TauCeti.PDE.poiseuilleProfile c k η) y := by
  have hml : modeLaplacian k (-reflectFun η) y = -reflectFun (modeLaplacian k η) y := by
    have hd1 : deriv (-reflectFun η) = -deriv (reflectFun η) := funext fun _ ↦ deriv.neg
    rw [modeLaplacian_apply, hd1, deriv.neg, deriv2_reflectFun, reflectFun_apply,
      modeLaplacian_apply, Pi.neg_apply, reflectFun_apply]
    ring
  simp only [osSqA22_apply, hml, reflectFun_apply, TauCeti.PDE.poiseuilleProfile_apply,
    Pi.neg_apply, mul_neg, neg_sq]
  ring

/-- State-space parity involution `diag(Π, -Π)` on `(v, η)` pairs (`PRF2026:2449–2472`). -/
def stateParity2 (x : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (reflectFun x.1, -reflectFun x.2)

@[simp, grind =]
theorem stateParity2_apply (x : (ℝ → ℂ) × (ℝ → ℂ)) :
    stateParity2 x = (reflectFun x.1, -reflectFun x.2) := rfl

/-- Three-component physical forcing/velocity parity `diag(-Π, Π, -Π)` (`PRF2026:2449–2472`). -/
def forceParity3 (d : ℝ → Fin 3 → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  ![-reflectFun (fun s ↦ d s 0) y, reflectFun (fun s ↦ d s 1) y, -reflectFun (fun s ↦ d s 2) y]

@[simp, grind =]
theorem forceParity3_apply (d : ℝ → Fin 3 → ℂ) (y : ℝ) :
    forceParity3 d y = ![-reflectFun (fun s ↦ d s 0) y, reflectFun (fun s ↦ d s 1) y,
      -reflectFun (fun s ↦ d s 2) y] := rfl

theorem forceParity3_involutive (d : ℝ → Fin 3 → ℂ) :
    forceParity3 (forceParity3 d) = d := by
  ext y i; fin_cases i <;> simp [forceParity3]

/-- Repaired `B₁` forcing map intertwines `forceParity3` into wall-normal reflection `Π`:
`B₁ (diag(-Π, Π, -Π) d) = Π (B₁ d)` on `[-1, 1]`. -/
theorem osSqBRepaired1_reflectFun (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ)
    (h1 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ forceParity3 d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * forceParity3 d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ forceParity3 d s 2) y)
    (h2 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ d s 2) y) :
    Set.EqOn (osSqBRepaired1 k (forceParity3 d) h1) (reflectFun (osSqBRepaired1 k d h2))
      (Set.Icc (-1 : ℝ) 1) := by
  have hd0 : ∀ y : ℝ, deriv (fun s ↦ forceParity3 d s 0) y = deriv (fun s ↦ d s 0) (-y) := by
    intro y
    have hfn : (fun s ↦ forceParity3 d s 0) = -reflectFun (fun s ↦ d s 0) := rfl
    rw [hfn, deriv.neg, deriv_reflectFun, neg_neg]
  have hd2 : ∀ y : ℝ, deriv (fun s ↦ forceParity3 d s 2) y = deriv (fun s ↦ d s 2) (-y) := by
    intro y
    have hfn : (fun s ↦ forceParity3 d s 2) = -reflectFun (fun s ↦ d s 2) := rfl
    rw [hfn, deriv.neg, deriv_reflectFun, neg_neg]
  have hae : (fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ forceParity3 d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * forceParity3 d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ forceParity3 d s 2) y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      reflectFun (fun y ↦
        -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
          ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
          Complex.I * (k.2 : ℂ) * deriv (fun s ↦ d s 2) y) := by
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [hd0 y, hd2 y]
    simp only [forceParity3_apply, Matrix.cons_val_one, Matrix.cons_val_zero, reflectFun_apply]
  exact (dirichletLapInv_congr_ae k h1 (reflectFun_isInL2Interval h2) hae).trans
    (dirichletLapInv_reflectFun k _ h2)

/-- Repaired `B₂` vorticity forcing map intertwines `forceParity3` into `-Π`:
`B₂ (diag(-Π, Π, -Π) d) = -Π (B₂ d)`. -/
theorem osSqBRepaired2_reflectFun (k : ℝ × ℝ) (d : ℝ → Fin 3 → ℂ) (y : ℝ) :
    osSqBRepaired2 k (forceParity3 d) y = -reflectFun (osSqBRepaired2 k d) y := by
  simp only [osSqBRepaired2_apply, forceParity3_apply, reflectFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Repaired velocity reconstruction map `C_k` intertwines `stateParity2` (`(Π v, -Π η)`) into
`forceParity3` (`diag(-Π, Π, -Π)`). -/
theorem osSqCRepaired_reflectFun (k : ℝ × ℝ) (v η : ℝ → ℂ) (y : ℝ) :
    osSqCRepaired k (stateParity2 (v, η)).1 (stateParity2 (v, η)).2 y =
      forceParity3 (osSqCRepaired k v η) y := by
  ext i
  fin_cases i
  · simp [osSqCRepaired_apply, stateParity2_apply, forceParity3_apply, deriv_reflectFun,
      reflectFun_apply]; ring
  · simp [osSqCRepaired_apply, stateParity2_apply, forceParity3_apply, reflectFun_apply]
  · simp [osSqCRepaired_apply, stateParity2_apply, forceParity3_apply, deriv_reflectFun,
      reflectFun_apply]; ring

/-- **Strong Poiseuille frequency-response parity intertwining (`PRF2026:2449–2472`)**:
if `(v, η)` solves `(i c k_x I + A_k)(v, η) + B_k d = 0` on `[-1, 1]`, then
`stateParity2 (v, η) = (Π v, -Π η)` solves the same system at `forceParity3 d = diag(-Π, Π, -Π) d`,
and `C_k (Π v, -Π η) = forceParity3 (C_k (v, η))`. -/
theorem poiseuille_strongFreqResp_parity (Re c : ℝ) (k : ℝ × ℝ) (v η : ℝ → ℂ)
    (d : ℝ → Fin 3 → ℂ)
    (hv_l2 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k v y -
        Complex.I * (k.1 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian k v y +
        Complex.I * (k.1 : ℂ) * ((-2 : ℝ) : ℂ) * v y)
    (hv_ref_l2 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      ((1 / Re : ℝ) : ℂ) * modeBiharmonic k (reflectFun v) y -
        Complex.I * (k.1 : ℂ) * ((TauCeti.PDE.poiseuilleProfile y - c : ℝ) : ℂ) *
          modeLaplacian k (reflectFun v) y +
        Complex.I * (k.1 : ℂ) * ((-2 : ℝ) : ℂ) * reflectFun v y)
    (hd1_l2 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ d s 2) y)
    (hd1_ref_l2 : TauCeti.IsInL2Interval (-1) 1 fun y ↦
      -Complex.I * (k.1 : ℂ) * deriv (fun s ↦ forceParity3 d s 0) y -
        ((k.1 ^ 2 + k.2 ^ 2 : ℝ) : ℂ) * forceParity3 d y 1 -
        Complex.I * (k.2 : ℂ) * deriv (fun s ↦ forceParity3 d s 2) y)
    (hsol1 : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Complex.I * (c : ℂ) * (k.1 : ℂ) * v y +
        osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c k v hv_l2 y +
        osSqBRepaired1 k d hd1_l2 y = 0)
    (hsol2 : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Complex.I * (c : ℂ) * (k.1 : ℂ) * η y +
        osSqA21 (fun s ↦ -2 * s) k v y +
        osSqA22 Re TauCeti.PDE.poiseuilleProfile c k η y +
        osSqBRepaired2 k d y = 0) :
    (∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Complex.I * (c : ℂ) * (k.1 : ℂ) * (stateParity2 (v, η)).1 y +
        osSqARepaired11 Re TauCeti.PDE.poiseuilleProfile (fun _ ↦ -2) c k
          (stateParity2 (v, η)).1 hv_ref_l2 y +
        osSqBRepaired1 k (forceParity3 d) hd1_ref_l2 y = 0) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Complex.I * (c : ℂ) * (k.1 : ℂ) * (stateParity2 (v, η)).2 y +
        osSqA21 (fun s ↦ -2 * s) k (stateParity2 (v, η)).1 y +
        osSqA22 Re TauCeti.PDE.poiseuilleProfile c k (stateParity2 (v, η)).2 y +
        osSqBRepaired2 k (forceParity3 d) y = 0) ∧
    (∀ y : ℝ, osSqCRepaired k (stateParity2 (v, η)).1 (stateParity2 (v, η)).2 y =
      forceParity3 (osSqCRepaired k v η) y) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y ↦ osSqCRepaired_reflectFun k v η y⟩
  · have hmy : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hA := osSqARepaired11_poiseuille_reflectFun Re c k v hv_ref_l2 hv_l2 hy
    have hB := osSqBRepaired1_reflectFun k d hd1_ref_l2 hd1_l2 hy
    have hs := hsol1 (-y) hmy
    simp only [stateParity2_apply, reflectFun_apply] at hA hB ⊢
    rw [hA, hB]; exact hs
  · have hmy : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hA21 := osSqA21_poiseuille_reflectFun k v y
    have hA22 := osSqA22_poiseuille_reflectFun Re c k η y
    have hB2 := osSqBRepaired2_reflectFun k d y
    have hs := hsol2 (-y) hmy
    change Complex.I * (c : ℂ) * (k.1 : ℂ) * (-reflectFun η y) +
      osSqA21 (fun s ↦ -2 * s) k (reflectFun v) y +
      osSqA22 Re TauCeti.PDE.poiseuilleProfile c k (-reflectFun η) y +
      osSqBRepaired2 k (forceParity3 d) y = 0
    rw [hA21, hA22, hB2]
    simp only [reflectFun_apply] at hs ⊢
    linear_combination -hs

end PoiseuilleStateSpaceParity

/-! ### Section 2: Signed `3 × 3` Parity Involution, Matrix Algebra, and Hilbert Adjoints -/

section SignedParityBlock3

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Signed `3 × 3` parity involution `diag(-P, P, -P)` acting as `+P` on coordinate `1` and
`-P` on coordinates `0, 2`. -/
def signedParity3 (P : H →L[ℂ] H) : (Fin 3 → H) →L[ℂ] (Fin 3 → H) :=
  ContinuousLinearMap.pi fun i ↦
    if i = 1 then P.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ H) 1)
    else (-P).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ H) i)

@[simp, grind =]
theorem signedParity3_apply (P : H →L[ℂ] H) (x : Fin 3 → H) (i : Fin 3) :
    signedParity3 P x i = if i = 1 then P (x 1) else -P (x i) := by
  dsimp only [signedParity3]
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> simp [ContinuousLinearMap.proj]

theorem signedParity3_apply_vec (P : H →L[ℂ] H) (x : Fin 3 → H) :
    signedParity3 P x = ![-P (x 0), P (x 1), -P (x 2)] := by
  ext i; fin_cases i <;> simp [signedParity3_apply]

theorem signedParity3_involutive {P : H →L[ℂ] H}
    (hP : P.comp P = ContinuousLinearMap.id ℂ H) :
    (signedParity3 P).comp (signedParity3 P) = ContinuousLinearMap.id ℂ (Fin 3 → H) := by
  have hPP : ∀ z : H, P (P z) = z := DFunLike.congr_fun hP
  ext x i
  simp only [ContinuousLinearMap.comp_apply, signedParity3_apply, ContinuousLinearMap.id_apply]
  split_ifs with h <;> simp [h, hPP]

/-- Negating the parity involution preserves the `IsEvenOp` predicate. -/
theorem isEvenOp_neg_parity_iff (P S : H →L[ℂ] H) :
    IsEvenOp (-P) S ↔ IsEvenOp P S := by
  simp only [isEvenOp_iff_apply, neg_apply, map_neg, neg_inj]

/-- **Eq. `(G3)` equivalence**: `blockMatrixOp3 M` satisfies `IsParityBlock3 P M` if and
only if it is even with respect to `signedParity3 P = diag(-P, P, -P)`. -/
theorem isParityBlock3_iff_isEvenOp_signedParity3 (P : H →L[ℂ] H)
    (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    IsParityBlock3 P M ↔ IsEvenOp (signedParity3 P) (blockMatrixOp3 M) := by
  constructor
  · intro hM; rw [isEvenOp_iff_apply]; intro x; ext i
    simp only [blockMatrixOp3_apply, signedParity3_apply]
    split_ifs with hi
    · subst hi; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := hM 1 j
      by_cases hj : j = 1
      · simp only [hj, ↓reduceIte] at hij ⊢; exact isEvenOp_iff_apply.1 hij (x 1)
      · simp only [hj, ↓reduceIte] at hij ⊢
        rw [map_neg, isOddOp_iff_apply.1 hij (x j), neg_neg]
    · rw [map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij := hM i j
      by_cases hj : j = 1
      · simp only [hi, hj, ↓reduceIte] at hij ⊢; exact isOddOp_iff_apply.1 hij (x 1)
      · simp only [hi, hj, ↓reduceIte] at hij ⊢; rw [map_neg, isEvenOp_iff_apply.1 hij (x j)]
  · intro hev i j
    have hcomp : ∀ z : H, blockMatrixOp3 M (signedParity3 P (Pi.single j z)) i =
        signedParity3 P (blockMatrixOp3 M (Pi.single j z)) i := fun z ↦
      congrFun (isEvenOp_iff_apply.1 hev (Pi.single j z)) i
    have hsingle (z : H) (hj1 : j ≠ 1) :
        (∑ k : Fin 3, M i k (signedParity3 P (Pi.single j z) k)) = -M i j (P z) := by
      rw [Finset.sum_eq_single j]
      · simp [signedParity3_apply, hj1]
      · intro k _ hk
        by_cases hk1 : k = 1
        · simp [signedParity3_apply, hk1, Pi.single_eq_of_ne hj1.symm]
        · simp [signedParity3_apply, hk1, Pi.single_eq_of_ne hk]
      · intro hn; exact absurd (Finset.mem_univ j) hn
    have hsingle1 (z : H) :
        (∑ k : Fin 3, M i k (signedParity3 P (Pi.single (1 : Fin 3) z) k)) = M i 1 (P z) := by
      rw [Finset.sum_eq_single (1 : Fin 3)]
      · simp [signedParity3_apply]
      · intro k _ hk
        simp [signedParity3_apply, hk]
      · intro hn; exact absurd (Finset.mem_univ (1 : Fin 3)) hn
    have hrhs (z : H) : blockMatrixOp3 M (Pi.single j z) i = M i j z := by
      rw [blockMatrixOp3_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hn; exact absurd (Finset.mem_univ j) hn
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · subst hi; subst hj; simp only [↓reduceIte, isEvenOp_iff_apply]; intro z
      have hz := hcomp z
      rw [blockMatrixOp3_apply, hsingle1 z, signedParity3_apply, hrhs] at hz
      simpa using hz
    · subst hi; simp only [hj, isOddOp_iff_apply]; intro z
      have hz := hcomp z
      rw [blockMatrixOp3_apply, hsingle z hj, signedParity3_apply, hrhs] at hz
      simp only [↓reduceIte] at hz
      exact neg_eq_iff_eq_neg.1 hz
    · subst hj; simp only [hi, isOddOp_iff_apply]; intro z
      have hz := hcomp z
      rw [blockMatrixOp3_apply, hsingle1 z, signedParity3_apply, hrhs] at hz
      simp only [hi, ↓reduceIte] at hz
      exact hz
    · simp only [hi, hj, ↓reduceIte, isEvenOp_iff_apply]; intro z
      have hz := hcomp z
      rw [blockMatrixOp3_apply, hsingle z hj, signedParity3_apply, hrhs] at hz
      simp only [hi, ↓reduceIte] at hz
      exact neg_inj.1 hz

/-- Extract the `(i, j)` bounded block operator from a bounded operator on `Fin 3 → H`. -/
def blockComponent3 (G : (Fin 3 → H) →L[ℂ] (Fin 3 → H)) (i j : Fin 3) : H →L[ℂ] H :=
  let L : H →ₗ[ℂ] H :=
    { toFun := fun z ↦ G (Pi.single j z) i
      map_add' := fun z w ↦ by rw [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c z ↦ by
        rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
  L.mkContinuous ‖G‖ fun z ↦ by
    let v : Fin 3 → H := Pi.single j z
    have h1 : ‖L z‖ ≤ ‖G v‖ := norm_le_pi_norm (G v) i
    have h2 : ‖G v‖ ≤ ‖G‖ * ‖v‖ := G.le_opNorm v
    have h3 : ‖v‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun k ↦ by
      by_cases hk : k = j <;> simp [v, hk]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))

@[simp, grind =]
theorem blockComponent3_apply (G : (Fin 3 → H) →L[ℂ] (Fin 3 → H)) (i j : Fin 3) (z : H) :
    blockComponent3 G i j z = G (Pi.single j z) i := rfl

theorem blockMatrixOp3_blockComponent3 (G : (Fin 3 → H) →L[ℂ] (Fin 3 → H)) :
    blockMatrixOp3 (blockComponent3 G) = G := by
  ext x i
  rw [blockMatrixOp3_apply]
  have hx : x = ∑ j : Fin 3, Pi.single j (x j) := (Finset.univ_sum_single x).symm
  conv_rhs => rw [hx, map_sum, Finset.sum_apply]
  rfl

/-- Any bounded `3 × 3` frequency-response operator intertwining `signedParity3 P = diag(-P, P,
-P)` automatically has the `IsParityBlock3 P` checkerboard parity structure (`Eq. (G3)`).
-/
theorem isParityBlock3_freqResp_of_intertwine {P : H →L[ℂ] H}
    (G : (Fin 3 → H) →L[ℂ] (Fin 3 → H))
    (hG : ∀ x : Fin 3 → H, G (signedParity3 P x) = signedParity3 P (G x)) :
    G = blockMatrixOp3 (blockComponent3 G) ∧ IsParityBlock3 P (blockComponent3 G) := by
  have heq : blockMatrixOp3 (blockComponent3 G) = G := blockMatrixOp3_blockComponent3 G
  refine ⟨heq.symm, (isParityBlock3_iff_isEvenOp_signedParity3 P (blockComponent3 G)).2 ?_⟩
  rw [heq]
  exact isEvenOp_iff_apply.2 hG

/-- Block matrix multiplication `(A * B)_{ik} = ∑_j A_{ij} ∘L B_{jk}`. -/
def blockMatrixMul3 (A B : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    Fin 3 → Fin 3 → (H →L[ℂ] H) :=
  fun i k ↦ ∑ j : Fin 3, (A i j).comp (B j k)

@[simp, grind =]
theorem blockMatrixMul3_apply (A B : Fin 3 → Fin 3 → (H →L[ℂ] H)) (i k : Fin 3) :
    blockMatrixMul3 A B i k = ∑ j : Fin 3, (A i j).comp (B j k) := rfl

theorem blockMatrixOp3_comp (A B : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    (blockMatrixOp3 A).comp (blockMatrixOp3 B) = blockMatrixOp3 (blockMatrixMul3 A B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, blockMatrixOp3_apply, blockMatrixMul3_apply,
    sum_apply, map_sum]
  rw [Finset.sum_comm]

theorem isParityBlock3_comp {P : H →L[ℂ] H} {A B : Fin 3 → Fin 3 → (H →L[ℂ] H)}
    (hA : IsParityBlock3 P A) (hB : IsParityBlock3 P B) :
    IsParityBlock3 P (blockMatrixMul3 A B) := by
  rw [isParityBlock3_iff_isEvenOp_signedParity3, ← blockMatrixOp3_comp]
  exact ((isParityBlock3_iff_isEvenOp_signedParity3 P A).1 hA).comp_even
    ((isParityBlock3_iff_isEvenOp_signedParity3 P B).1 hB)

end SignedParityBlock3

section HilbertBlock3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Componentwise Hilbert adjoint of a `3 × 3` block matrix operator. -/
def adjointMatrix3 (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    Fin 3 → Fin 3 → (H →L[ℂ] H) :=
  fun i j ↦ (M j i).adjoint

@[simp, grind =]
theorem adjointMatrix3_apply (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) (i j : Fin 3) :
    adjointMatrix3 M i j = (M j i).adjoint := rfl

theorem isParityBlock3_adjoint {P : H →L[ℂ] H} (hP : IsParityInvolution P)
    {M : Fin 3 → Fin 3 → (H →L[ℂ] H)} (hM : IsParityBlock3 P M) :
    IsParityBlock3 P (adjointMatrix3 M) := by
  intro i j
  have hji := hM j i
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  all_goals simp only [hi, hj, ↓reduceIte, adjointMatrix3_apply] at hji ⊢; exact hji.adjoint hP

theorem isParityBlock3_comp_adjoint {P : H →L[ℂ] H} (hP : IsParityInvolution P)
    {M : Fin 3 → Fin 3 → (H →L[ℂ] H)} (hM : IsParityBlock3 P M) :
    IsParityBlock3 P (blockMatrixMul3 M (adjointMatrix3 M)) :=
  isParityBlock3_comp hM (isParityBlock3_adjoint hP hM)

end HilbertBlock3

section HilbertWithLp2

variable {H : Type*} [NormedAddCommGroup H]

/-- `WithLp 2 (Fin 3 → H)` version of `signedParity3 P`. -/
def signedParity3Lp [NormedSpace ℂ H] (P : H →L[ℂ] H) :
    WithLp 2 (Fin 3 → H) →L[ℂ] WithLp 2 (Fin 3 → H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ H)).symm.toContinuousLinearMap.comp
    ((signedParity3 P).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ H)).toContinuousLinearMap)

@[simp, grind =]
theorem signedParity3Lp_apply [NormedSpace ℂ H] (P : H →L[ℂ] H) (x : WithLp 2 (Fin 3 → H))
    (i : Fin 3) :
    signedParity3Lp P x i = if i = 1 then P (x 1) else -P (x i) := by
  dsimp only [signedParity3Lp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv,
    PiLp.toLp_apply, signedParity3_apply]

theorem isParityInvolution_signedParity3Lp [InnerProductSpace ℂ H] {P : H →L[ℂ] H}
    (hP : IsParityInvolution P) : IsParityInvolution (signedParity3Lp P) := by
  refine ⟨?_, ?_⟩
  · ext x i
    simp only [ContinuousLinearMap.comp_apply, signedParity3Lp_apply, ContinuousLinearMap.id_apply]
    split_ifs with h <;> simp [h, hP.apply_apply]
  · intro x y
    change ⟪signedParity3Lp P x, y⟫_ℂ = ⟪x, signedParity3Lp P y⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [signedParity3Lp_apply]
    split_ifs with h
    · subst h; exact hP.inner_left_right (x 1) (y 1)
    · rw [inner_neg_left, inner_neg_right, hP.inner_left_right (x i) (y i)]

/-- `WithLp 2 (Fin 3 → H)` version of `blockMatrixOp3 M`. -/
def blockMatrixOp3Lp [NormedSpace ℂ H] (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    WithLp 2 (Fin 3 → H) →L[ℂ] WithLp 2 (Fin 3 → H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ H)).symm.toContinuousLinearMap.comp
    ((blockMatrixOp3 M).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ H)).toContinuousLinearMap)

@[simp, grind =]
theorem blockMatrixOp3Lp_apply [NormedSpace ℂ H] (M : Fin 3 → Fin 3 → (H →L[ℂ] H))
    (x : WithLp 2 (Fin 3 → H)) (i : Fin 3) :
    blockMatrixOp3Lp M x i = ∑ j : Fin 3, M i j (x j) := by
  dsimp only [blockMatrixOp3Lp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv,
    PiLp.toLp_apply, blockMatrixOp3_apply]

theorem blockMatrixOp3Lp_comp [NormedSpace ℂ H] (A B : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    (blockMatrixOp3Lp A).comp (blockMatrixOp3Lp B) = blockMatrixOp3Lp (blockMatrixMul3 A B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, blockMatrixOp3Lp_apply, blockMatrixMul3_apply,
    sum_apply, map_sum]
  rw [Finset.sum_comm]

theorem blockMatrixOp3Lp_adjoint [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Fin 3 → Fin 3 → (H →L[ℂ] H)) :
    (blockMatrixOp3Lp M).adjoint = blockMatrixOp3Lp (adjointMatrix3 M) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  trans ∑ i : Fin 3, ∑ j : Fin 3, ⟪(M j i).adjoint (x j), y i⟫_ℂ
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [blockMatrixOp3Lp_apply, sum_inner]
    rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockMatrixOp3Lp_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ContinuousLinearMap.adjoint_inner_left (M j i) (y i) (x j)

/-- **Eqs. `(G3)`–`(G4)` Hilbert-space parity closure**: for every `IsParityBlock3 P M`, `G`,
`G ∘ G†`, and `G† ∘ G` on `WithLp 2 (Fin 3 → H)` are all even with respect to
`signedParity3Lp P = diag(-P, P, -P)`. -/
theorem isEvenOp_signedParity3Lp_comp_adjoint [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsParityInvolution P) {M : Fin 3 → Fin 3 → (H →L[ℂ] H)}
    (hM : IsParityBlock3 P M) :
    IsEvenOp (signedParity3Lp P) (blockMatrixOp3Lp M) ∧
      IsEvenOp (signedParity3Lp P)
        ((blockMatrixOp3Lp M).comp (blockMatrixOp3Lp M).adjoint) ∧
      IsEvenOp (signedParity3Lp P)
        ((blockMatrixOp3Lp M).adjoint.comp (blockMatrixOp3Lp M)) := by
  have hG : IsEvenOp (signedParity3Lp P) (blockMatrixOp3Lp M) := by
    rw [isEvenOp_iff_apply]
    intro x; ext i
    have hM' := isEvenOp_iff_apply.1 ((isParityBlock3_iff_isEvenOp_signedParity3 P M).1 hM)
      (WithLp.ofLp x)
    have hmi := congrFun hM' i
    simp only [signedParity3Lp_apply, blockMatrixOp3Lp_apply, signedParity3_apply,
      blockMatrixOp3_apply] at hmi ⊢
    exact hmi
  have hPLp := isParityInvolution_signedParity3Lp hP
  exact ⟨hG, hG.self_comp_adjoint hPLp, hG.adjoint_comp_self hPLp⟩

end HilbertWithLp2

end Papers.arxiv_2602_09137

end
