module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2610_23428.VolumePotential
public import Papers.arxiv_2610_23428.WkbModes
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rotational Equivariance and Angular Mode Multiplicities in Dimensions Two and Three

This module formalizes the rotational symmetry of radiating Helmholtz volume potentials with
radial contrast profiles and the angular mode multiplicities in dimensions $d = 2$ and $d = 3$
from Section 2.1 of Karamehmedović and Triki (`arXiv:2610.23428`), proved in Lean with standard
axioms.

In dimensions $d = 2, 3$, every orthogonal transformation $U \in O(d)$ induces a unitary
equivalence on $L^2(B_R)$ that preserves the outgoing fundamental solutions $\Phi_k^{(2)}$ and
$\Phi_k^{(3)}$, commutes with the volume potential $V_{a(\|\cdot\|)}(k)$ for any radial profile,
and leaves every eigenspace of $k^2 V_{q_t}(k)$ invariant along the homotopy
$q_t = (1 - t) q_0 + t q_{\mathrm{rad}}$. Moreover, the angular Fourier subspaces in $d = 2$ have
dimension $1$ for $m = 0$ and $2$ for $m \ge 1$, while the real and complex spherical harmonic
subspaces of degree $\ell \in \mathbb{N}_0$ in $d = 3$ have dimension $2\ell + 1$.

## Main declarations

* `Papers.arxiv_2610_23428.measurePreserving_linearIsometryEquiv_ball`,
  `Papers.arxiv_2610_23428.ballLinearIsometryEquiv`:
  measure-preserving action of orthogonal transformations on `measureBall d R` and induced unitary
  equivalences on $L^2(B_R)$.
* `Papers.arxiv_2610_23428.helmholtzFundSol2D_linearIsometryEquiv`,
  `Papers.arxiv_2610_23428.helmholtzFundSol3D_linearIsometryEquiv`,
  `Papers.arxiv_2610_23428.volumePotential2D_radial_comm_isometry`,
  `Papers.arxiv_2610_23428.volumePotential3D_radial_comm_isometry`,
  `Papers.arxiv_2610_23428.eigenspace_radialPotential2D_isometry_invariant`,
  `Papers.arxiv_2610_23428.eigenspace_radialPotential3D_isometry_invariant`:
  rotational invariance of $\Phi_k^{(2)}, \Phi_k^{(3)}$, commutation of $V_{a(\|\cdot\|)}(k)$ with
  orthogonal transformations, and eigenspace invariance along the radial contrast homotopy.
* `Papers.arxiv_2610_23428.polarCosMode`, `Papers.arxiv_2610_23428.polarSinMode`,
  `Papers.arxiv_2610_23428.polarModeSubspace`,
  `Papers.arxiv_2610_23428.finrank_polarModeSubspace_zero`,
  `Papers.arxiv_2610_23428.linearIndependent_polarCosSin`,
  `Papers.arxiv_2610_23428.finrank_polarModeSubspace_of_pos`,
  `Papers.arxiv_2610_23428.polarAngularMode_add`,
  `Papers.arxiv_2610_23428.polarAngle2D`,
  `Papers.arxiv_2610_23428.spatialPolarModeSubspace`,
  `Papers.arxiv_2610_23428.finrank_spatialPolarModeSubspace_zero`,
  `Papers.arxiv_2610_23428.finrank_spatialPolarModeSubspace_of_pos`:
  two-dimensional angular Fourier mode linear independence, rotation-shift invariance, and
  multiplicities $1$ ($m = 0$) and $2$ ($m \ge 1$).
* `Papers.arxiv_2610_23428.linearIndependent_realSphericalHarmonic`,
  `Papers.arxiv_2610_23428.sphericalHarmonicSubspace`,
  `Papers.arxiv_2610_23428.finrank_sphericalHarmonicSubspace`,
  `Papers.arxiv_2610_23428.linearIndependent_complexSphericalHarmonic`,
  `Papers.arxiv_2610_23428.complexSphericalHarmonicSubspace`,
  `Papers.arxiv_2610_23428.finrank_complexSphericalHarmonicSubspace`:
  three-dimensional linear independence and multiplicity $2\ell + 1$ of real and complex spherical
  harmonics of angular degree $\ell$.

## Source correspondence

* `main.tex` (Section 2.1, lines 161–166):
  - Rotational invariance of the radial Helmholtz operator and eigenspaces in $d = 2, 3$:
    `measurePreserving_linearIsometryEquiv_ball`, `ballLinearIsometryEquiv`,
    `helmholtzFundSol2D_linearIsometryEquiv`, `helmholtzFundSol3D_linearIsometryEquiv`,
    `volumePotential2D_radial_comm_isometry`, `volumePotential3D_radial_comm_isometry`,
    `eigenspace_radialPotential2D_isometry_invariant`,
    `eigenspace_radialPotential3D_isometry_invariant`.
  - Angular Fourier mode multiplicities ($1$ for $m = 0$, $2$ for $m \neq 0$) in $d = 2$:
    `polarCosMode`, `polarSinMode`, `polarModeSubspace`, `finrank_polarModeSubspace_zero`,
    `linearIndependent_polarCosSin`, `finrank_polarModeSubspace_of_pos`, `polarAngularMode_add`,
    `polarAngle2D`, `spatialPolarModeSubspace`, `finrank_spatialPolarModeSubspace_zero`,
    `finrank_spatialPolarModeSubspace_of_pos`.
  - Spherical harmonic multiplicities ($2\ell + 1$ for $\ell \in \mathbb{N}_0$) in $d = 3$:
    `linearIndependent_realSphericalHarmonic`, `sphericalHarmonicSubspace`,
    `finrank_sphericalHarmonicSubspace`, `linearIndependent_complexSphericalHarmonic`,
    `complexSphericalHarmonicSubspace`, `finrank_complexSphericalHarmonicSubspace`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2610_23428

/-! ### 1. Rotational Equivariance of Volume Potentials and Eigenspaces ($d = 2, 3$) -/

private lemma preimage_linearIsometryEquiv_domainBall (d : ℕ) (R : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    U ⁻¹' domainBall d R = domainBall d R := by
  ext x
  simp [mem_domainBall_iff]

/-- Every orthogonal transformation `U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`
preserves the restricted ball measure `measureBall d R`. -/
theorem measurePreserving_linearIsometryEquiv_ball (d : ℕ) (R : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U (measureBall d R) (measureBall d R) where
  measurable := U.continuous.measurable
  map_eq := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply U.continuous.measurable hs, measureBall_def,
      Measure.restrict_apply (U.continuous.measurable hs), Measure.restrict_apply hs,
      ← U.measurePreserving.measure_preimage
        (hs.inter (measurableSet_domainBall d R)).nullMeasurableSet,
      Set.preimage_inter, preimage_linearIsometryEquiv_domainBall]

/-- Unitary operator on $L^2(B_R)$ induced by an orthogonal transformation
`U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` via precomposition `φ ↦ φ ∘ U`. -/
@[expose] def ballLinearIsometryEquiv (d : ℕ) (R : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (measureBall d R) ≃ₗᵢ[ℂ] Lp ℂ 2 (measureBall d R) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_linearIsometryEquiv_ball d R U)
    (measurePreserving_linearIsometryEquiv_ball d R U.symm)
    (Eventually.of_forall fun x ↦ U.apply_symm_apply x)

/-- Definitional unfolding of `ballLinearIsometryEquiv`. -/
theorem ballLinearIsometryEquiv_def (d : ℕ) (R : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ballLinearIsometryEquiv d R U =
      MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
        (measurePreserving_linearIsometryEquiv_ball d R U)
        (measurePreserving_linearIsometryEquiv_ball d R U.symm)
        (Eventually.of_forall fun x ↦ U.apply_symm_apply x) := rfl

/-- Almost-everywhere pointwise action `(ballLinearIsometryEquiv d R U φ) x = φ (U x)`. -/
theorem coeFn_ballLinearIsometryEquiv (d : ℕ) (R : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (φ : Lp ℂ 2 (measureBall d R)) :
    ⇑(ballLinearIsometryEquiv d R U φ) =ᵐ[measureBall d R] ⇑φ ∘ U :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ φ

/-- Almost-everywhere pointwise action of the inverse `(ballLinearIsometryEquiv d R U).symm`. -/
theorem coeFn_ballLinearIsometryEquiv_symm (d : ℕ) (R : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (φ : Lp ℂ 2 (measureBall d R)) :
    ⇑((ballLinearIsometryEquiv d R U).symm φ) =ᵐ[measureBall d R] ⇑φ ∘ U.symm :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ φ

/-- Rotational invariance of the 2D outgoing Helmholtz fundamental solution:
$\Phi_k^{(2)}(U z) = \Phi_k^{(2)}(z)$. -/
@[simp]
theorem helmholtzFundSol2D_linearIsometryEquiv (k : ℝ)
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2D k (U z) = helmholtzFundSol2D k z := by
  simp [helmholtzFundSol2D_def]

/-- Rotational invariance of the 3D outgoing Helmholtz fundamental solution:
$\Phi_k^{(3)}(U z) = \Phi_k^{(3)}(z)$. -/
@[simp]
theorem helmholtzFundSol3D_linearIsometryEquiv (k : ℝ)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) :
    helmholtzFundSol3D k (U z) = helmholtzFundSol3D k z := by
  simp [helmholtzFundSol3D_def]

/-- Commutation of the 2D radiating volume potential $V_{a(\|\cdot\|)}(k)$ with orthogonal
transformations on $L^2(B_R)$. -/
theorem volumePotential2D_radial_comm_isometry {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (aRad : ℝ → ℂ) (ha : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ aRad ‖x‖) ⊤ (measureBall 2 R))
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (φ : Lp ℂ 2 (measureBall 2 R)) :
    ballLinearIsometryEquiv 2 R U (volumePotential2D k R hk hR (fun x ↦ aRad ‖x‖) ha φ) =
      volumePotential2D k R hk hR (fun x ↦ aRad ‖x‖) ha (ballLinearIsometryEquiv 2 R U φ) := by
  rw [Lp.ext_iff]
  set V := volumePotential2D k R hk hR (fun x ↦ aRad ‖x‖) ha
  set W := ballLinearIsometryEquiv 2 R U
  have hmp := measurePreserving_linearIsometryEquiv_ball 2 R U
  have hU_me : MeasurableEmbedding U := U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hWV : ∀ᵐ x ∂measureBall 2 R, (W (V φ)) x = (V φ) (U x) :=
    coeFn_ballLinearIsometryEquiv 2 R U (V φ)
  have hV_Ux : ∀ᵐ x ∂measureBall 2 R, (V φ) (U x) =
      ∫ y, helmholtzFundSol2D k (U x - y) * (aRad ‖y‖ * φ y) ∂measureBall 2 R :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually (coeFn_volumePotential2D hk hR ha φ)
  have hVW : ∀ᵐ x ∂measureBall 2 R, (V (W φ)) x =
      ∫ y, helmholtzFundSol2D k (x - y) * (aRad ‖y‖ * (W φ) y) ∂measureBall 2 R :=
    coeFn_volumePotential2D hk hR ha (W φ)
  have hW_ae : ∀ᵐ y ∂measureBall 2 R, (W φ) y = φ (U y) :=
    coeFn_ballLinearIsometryEquiv 2 R U φ
  filter_upwards [hWV, hV_Ux, hVW] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  have hchg : (∫ y, helmholtzFundSol2D k (U x - y) * (aRad ‖y‖ * φ y) ∂measureBall 2 R) =
      ∫ y, helmholtzFundSol2D k (U x - U y) * (aRad ‖U y‖ * φ (U y)) ∂measureBall 2 R := by
    simpa [Function.comp_def] using
      (hmp.integral_comp hU_me
        (fun y ↦ helmholtzFundSol2D k (U x - y) * (aRad ‖y‖ * φ y))).symm
  rw [hchg]
  refine integral_congr_ae ?_
  filter_upwards [hW_ae] with y hy
  rw [← map_sub U x y, helmholtzFundSol2D_linearIsometryEquiv, LinearIsometryEquiv.norm_map, hy]

/-- Commutation of the 3D radiating volume potential $V_{a(\|\cdot\|)}(k)$ with orthogonal
transformations on $L^2(B_R)$. -/
theorem volumePotential3D_radial_comm_isometry {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    (aRad : ℝ → ℂ) (ha : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ aRad ‖x‖) ⊤ (measureBall 3 R))
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (φ : Lp ℂ 2 (measureBall 3 R)) :
    ballLinearIsometryEquiv 3 R U (volumePotential3D k R hk hR (fun x ↦ aRad ‖x‖) ha φ) =
      volumePotential3D k R hk hR (fun x ↦ aRad ‖x‖) ha (ballLinearIsometryEquiv 3 R U φ) := by
  rw [Lp.ext_iff]
  set V := volumePotential3D k R hk hR (fun x ↦ aRad ‖x‖) ha
  set W := ballLinearIsometryEquiv 3 R U
  have hmp := measurePreserving_linearIsometryEquiv_ball 3 R U
  have hU_me : MeasurableEmbedding U := U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hWV : ∀ᵐ x ∂measureBall 3 R, (W (V φ)) x = (V φ) (U x) :=
    coeFn_ballLinearIsometryEquiv 3 R U (V φ)
  have hV_Ux : ∀ᵐ x ∂measureBall 3 R, (V φ) (U x) =
      ∫ y, helmholtzFundSol3D k (U x - y) * (aRad ‖y‖ * φ y) ∂measureBall 3 R :=
    hmp.quasiMeasurePreserving.tendsto_ae.eventually (coeFn_volumePotential3D hk hR ha φ)
  have hVW : ∀ᵐ x ∂measureBall 3 R, (V (W φ)) x =
      ∫ y, helmholtzFundSol3D k (x - y) * (aRad ‖y‖ * (W φ) y) ∂measureBall 3 R :=
    coeFn_volumePotential3D hk hR ha (W φ)
  have hW_ae : ∀ᵐ y ∂measureBall 3 R, (W φ) y = φ (U y) :=
    coeFn_ballLinearIsometryEquiv 3 R U φ
  filter_upwards [hWV, hV_Ux, hVW] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  have hchg : (∫ y, helmholtzFundSol3D k (U x - y) * (aRad ‖y‖ * φ y) ∂measureBall 3 R) =
      ∫ y, helmholtzFundSol3D k (U x - U y) * (aRad ‖U y‖ * φ (U y)) ∂measureBall 3 R := by
    simpa [Function.comp_def] using
      (hmp.integral_comp hU_me
        (fun y ↦ helmholtzFundSol3D k (U x - y) * (aRad ‖y‖ * φ y))).symm
  rw [hchg]
  refine integral_congr_ae ?_
  filter_upwards [hW_ae] with y hy
  rw [← map_sub U x y, helmholtzFundSol3D_linearIsometryEquiv, LinearIsometryEquiv.norm_map, hy]

/-- Membership invariance of eigenspaces of $k^2 V_{q_t}(k)$ under orthogonal transformations
in $d = 2$. -/
theorem mem_eigenspace_radialPotential2D_isometry_iff {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqt : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ))
      ⊤ (measureBall 2 R))
    (lam : ℂ) (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (φ : Lp ℂ 2 (measureBall 2 R)) :
    ballLinearIsometryEquiv 2 R U φ ∈
        Module.End.eigenspace
          (((k : ℂ) ^ 2 •
            volumePotential2D k R hk hR
              (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam ↔
      φ ∈
        Module.End.eigenspace
          (((k : ℂ) ^ 2 •
            volumePotential2D k R hk hR
              (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam := by
  set aRad : ℝ → ℂ := fun r ↦ (((1 - t) * q₀ + t * qRad r : ℝ) : ℂ)
  set V := volumePotential2D k R hk hR (fun x ↦ aRad ‖x‖) hqt
  set W := ballLinearIsometryEquiv 2 R U
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change (k : ℂ) ^ 2 • V (W φ) = lam • W φ ↔ (k : ℂ) ^ 2 • V φ = lam • φ
  have hcomm : V (W φ) = W (V φ) := (volumePotential2D_radial_comm_isometry hk hR aRad hqt U φ).symm
  rw [hcomm, ← map_smul W ((k : ℂ) ^ 2) (V φ), ← map_smul W lam φ]
  exact W.injective.eq_iff

/-- Submodule invariance of every eigenspace of $k^2 V_{q_t}(k)$ under orthogonal transformations
in $d = 2$ along the radial homotopy $q_t = (1 - t) q_0 + t q_{\mathrm{rad}}$. -/
theorem eigenspace_radialPotential2D_isometry_invariant {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqt : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ))
      ⊤ (measureBall 2 R))
    (lam : ℂ) (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Submodule.map (ballLinearIsometryEquiv 2 R U).toLinearEquiv.toLinearMap
      (Module.End.eigenspace
        (((k : ℂ) ^ 2 •
          volumePotential2D k R hk hR
            (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam) =
      Module.End.eigenspace
        (((k : ℂ) ^ 2 •
          volumePotential2D k R hk hR
            (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam := by
  ext ψ
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (mem_eigenspace_radialPotential2D_isometry_iff hk hR qRad hqt lam U φ).mpr hφ
  · intro hψ
    refine ⟨(ballLinearIsometryEquiv 2 R U).symm ψ, ?_,
      (ballLinearIsometryEquiv 2 R U).apply_symm_apply ψ⟩
    refine (mem_eigenspace_radialPotential2D_isometry_iff hk hR qRad hqt lam U _).mp ?_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hψ

/-- Membership invariance of eigenspaces of $k^2 V_{q_t}(k)$ under orthogonal transformations
in $d = 3$. -/
theorem mem_eigenspace_radialPotential3D_isometry_iff {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqt : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ))
      ⊤ (measureBall 3 R))
    (lam : ℂ) (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (φ : Lp ℂ 2 (measureBall 3 R)) :
    ballLinearIsometryEquiv 3 R U φ ∈
        Module.End.eigenspace
          (((k : ℂ) ^ 2 •
            volumePotential3D k R hk hR
              (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam ↔
      φ ∈
        Module.End.eigenspace
          (((k : ℂ) ^ 2 •
            volumePotential3D k R hk hR
              (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam := by
  set aRad : ℝ → ℂ := fun r ↦ (((1 - t) * q₀ + t * qRad r : ℝ) : ℂ)
  set V := volumePotential3D k R hk hR (fun x ↦ aRad ‖x‖) hqt
  set W := ballLinearIsometryEquiv 3 R U
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change (k : ℂ) ^ 2 • V (W φ) = lam • W φ ↔ (k : ℂ) ^ 2 • V φ = lam • φ
  have hcomm : V (W φ) = W (V φ) := (volumePotential3D_radial_comm_isometry hk hR aRad hqt U φ).symm
  rw [hcomm, ← map_smul W ((k : ℂ) ^ 2) (V φ), ← map_smul W lam φ]
  exact W.injective.eq_iff

/-- Submodule invariance of every eigenspace of $k^2 V_{q_t}(k)$ under orthogonal transformations
in $d = 3$ along the radial homotopy $q_t = (1 - t) q_0 + t q_{\mathrm{rad}}$. -/
theorem eigenspace_radialPotential3D_isometry_invariant {k R q₀ t : ℝ} (hk : 0 < k) (hR : 0 < R)
    (qRad : ℝ → ℝ)
    (hqt : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ))
      ⊤ (measureBall 3 R))
    (lam : ℂ) (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Submodule.map (ballLinearIsometryEquiv 3 R U).toLinearEquiv.toLinearMap
      (Module.End.eigenspace
        (((k : ℂ) ^ 2 •
          volumePotential3D k R hk hR
            (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam) =
      Module.End.eigenspace
        (((k : ℂ) ^ 2 •
          volumePotential3D k R hk hR
            (fun x ↦ (((1 - t) * q₀ + t * qRad ‖x‖ : ℝ) : ℂ)) hqt).toLinearMap) lam := by
  ext ψ
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (mem_eigenspace_radialPotential3D_isometry_iff hk hR qRad hqt lam U φ).mpr hφ
  · intro hψ
    refine ⟨(ballLinearIsometryEquiv 3 R U).symm ψ, ?_,
      (ballLinearIsometryEquiv 3 R U).apply_symm_apply ψ⟩
    refine (mem_eigenspace_radialPotential3D_isometry_iff hk hR qRad hqt lam U _).mp ?_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hψ

/-! ### 2. Two-Dimensional Angular Fourier Mode Linear Independence and Multiplicities -/

/-- Polar cosine angular mode $\theta \mapsto \cos(m\theta)$ for $m \in \mathbb{N}_0$. -/
@[expose] def polarCosMode (m : ℕ) (θ : ℝ) : ℝ := Real.cos ((m : ℝ) * θ)

/-- Definitional unfolding of `polarCosMode`. -/
theorem polarCosMode_def (m : ℕ) (θ : ℝ) : polarCosMode m θ = Real.cos ((m : ℝ) * θ) := rfl

/-- Pointwise evaluation of `polarCosMode`. -/
@[simp, grind =]
theorem polarCosMode_apply (m : ℕ) (θ : ℝ) : polarCosMode m θ = Real.cos ((m : ℝ) * θ) := rfl

/-- Polar sine angular mode $\theta \mapsto \sin(m\theta)$ for $m \in \mathbb{N}_0$. -/
@[expose] def polarSinMode (m : ℕ) (θ : ℝ) : ℝ := Real.sin ((m : ℝ) * θ)

/-- Definitional unfolding of `polarSinMode`. -/
theorem polarSinMode_def (m : ℕ) (θ : ℝ) : polarSinMode m θ = Real.sin ((m : ℝ) * θ) := rfl

/-- Pointwise evaluation of `polarSinMode`. -/
@[simp, grind =]
theorem polarSinMode_apply (m : ℕ) (θ : ℝ) : polarSinMode m θ = Real.sin ((m : ℝ) * θ) := rfl

/-- Subspace of angular functions $\mathbb{R} \to \mathbb{R}$ spanned by
$\{\cos(m\theta), \sin(m\theta)\}$ for $m \in \mathbb{N}_0$. -/
@[expose] def polarModeSubspace (m : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {polarCosMode m, polarSinMode m}

/-- Definitional unfolding of `polarModeSubspace`. -/
theorem polarModeSubspace_def (m : ℕ) :
    polarModeSubspace m = Submodule.span ℝ {polarCosMode m, polarSinMode m} := rfl

/-- Rotation-shift addition formula for `polarAngularMode m a b`. -/
theorem polarAngularMode_add (m : ℕ) (a b θ α : ℝ) :
    polarAngularMode m a b (θ + α) =
      polarAngularMode m
        (a * Real.cos ((m : ℝ) * α) + b * Real.sin ((m : ℝ) * α))
        (b * Real.cos ((m : ℝ) * α) - a * Real.sin ((m : ℝ) * α)) θ := by
  simp only [polarAngularMode_apply, mul_add]
  rw [Real.cos_add, Real.sin_add]
  ring

/-- Invariance of `polarModeSubspace m` under angle translation $\theta \mapsto \theta + \alpha$. -/
theorem polarModeSubspace_shift_mem {m : ℕ} {f : ℝ → ℝ} (hf : f ∈ polarModeSubspace m) (α : ℝ) :
    (fun θ ↦ f (θ + α)) ∈ polarModeSubspace m := by
  rw [polarModeSubspace_def, Submodule.mem_span_pair] at hf ⊢
  obtain ⟨a, b, rfl⟩ := hf
  refine ⟨a * Real.cos ((m : ℝ) * α) + b * Real.sin ((m : ℝ) * α),
    b * Real.cos ((m : ℝ) * α) - a * Real.sin ((m : ℝ) * α), ?_⟩
  ext θ
  simpa [polarAngularMode_apply] using (polarAngularMode_add m a b θ α).symm

/-- For $m = 0$, the angular Fourier mode subspace has dimension $1$. -/
theorem finrank_polarModeSubspace_zero : Module.finrank ℝ (polarModeSubspace 0) = 1 := by
  have hcos : polarCosMode 0 ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [polarCosMode] at h
  have hsin : polarSinMode 0 = 0 := by
    ext θ
    simp [polarSinMode]
  rw [polarModeSubspace_def, hsin, Set.pair_comm, Submodule.span_insert_zero]
  exact finrank_span_singleton hcos

/-- For every $m \ge 1$, the functions $\theta \mapsto \cos(m\theta)$ and
$\theta \mapsto \sin(m\theta)$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_polarCosSin {m : ℕ} (hm : 1 ≤ m) :
    LinearIndependent ℝ ![polarCosMode m, polarSinMode m] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hpt : ∀ θ : ℝ, polarAngularMode m (g 0) (g 1) θ = 0 := by
    intro θ
    have h0 := congrFun hg θ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, polarCosMode_apply, polarSinMode_apply] at h0
    simpa only [polarAngularMode_apply] using h0
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAngularMode m (g 0) (g 1) θ ^ 2 = 0 := by
    simp_rw [hpt]
    simp
  rw [integral_polarAngularMode_sq, ite_eq_right_iff.mpr fun hm0 ↦ by omega] at hint
  have hsq : g 0 ^ 2 + g 1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp hint with hpi | hsum
    · exact absurd hpi Real.pi_ne_zero
    · exact hsum
  have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  intro i
  fin_cases i <;> assumption

/-- For every $m \ge 1$, the angular Fourier mode subspace has dimension $2$. -/
theorem finrank_polarModeSubspace_of_pos {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (polarModeSubspace m) = 2 := by
  have hrange : Set.range ![polarCosMode m, polarSinMode m] = {polarCosMode m, polarSinMode m} := by
    ext f
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [polarModeSubspace_def, ← hrange]
  simpa using finrank_span_eq_card (linearIndependent_polarCosSin hm)

/-- Polar angle $\theta(x) = \arg(x_0 + i x_1) \in (-\pi, \pi]$ on $\mathbb{R}^2$. -/
@[expose] def polarAngle2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)

/-- Definitional unfolding of `polarAngle2D`. -/
theorem polarAngle2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle2D x = Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := rfl

/-- On a polar point `polarPoint r θ` with `0 < r` and `θ ∈ (-π, π]`, `polarAngle2D` recovers
`θ`. -/
theorem polarAngle2D_polarPoint {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    polarAngle2D (polarPoint r θ) = θ := by
  rw [polarAngle2D_def, polarPoint_apply_zero, polarPoint_apply_one]
  have hcast : ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    push_cast; ring
  rw [hcast]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

/-- Spatial 2D cosine mode $x \mapsto v(\|x\|) \cos(m \theta(x))$ on $\mathbb{R}^2$. -/
@[expose] def spatialPolarCosMode (v : ℝ → ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v ‖x‖ * polarCosMode m (polarAngle2D x)

/-- Spatial 2D sine mode $x \mapsto v(\|x\|) \sin(m \theta(x))$ on $\mathbb{R}^2$. -/
@[expose] def spatialPolarSinMode (v : ℝ → ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v ‖x‖ * polarSinMode m (polarAngle2D x)

/-- Spatial 2D angular mode subspace on $\mathbb{R}^2$ associated with radial factor `v` and
angular index `m`. -/
@[expose] def spatialPolarModeSubspace (v : ℝ → ℝ) (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Submodule.span ℝ {spatialPolarCosMode v m, spatialPolarSinMode v m}

/-- For $m = 0$ and any radial profile `v` nonvanishing at some radius `r₀ > 0`, the spatial 2D
angular mode subspace has dimension $1$. -/
theorem finrank_spatialPolarModeSubspace_zero {v : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hv : v r₀ ≠ 0) :
    Module.finrank ℝ (spatialPolarModeSubspace v 0) = 1 := by
  have hcos : spatialPolarCosMode v 0 ≠ 0 := by
    intro h0
    have h := congrFun h0 (polarPoint r₀ 0)
    rw [spatialPolarCosMode, norm_polarPoint_of_nonneg hr₀.le, polarCosMode_apply,
      Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Pi.zero_apply] at h
    exact hv h
  have hsin : spatialPolarSinMode v 0 = 0 := by
    ext x
    simp [spatialPolarSinMode, polarSinMode]
  rw [spatialPolarModeSubspace, hsin, Set.pair_comm, Submodule.span_insert_zero]
  exact finrank_span_singleton hcos

/-- For $m \ge 1$ and any radial profile `v` nonvanishing at some radius `r₀ > 0`, the spatial 2D
cosine and sine modes are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_spatialPolarCosSin {v : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hv : v r₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    LinearIndependent ℝ ![spatialPolarCosMode v m, spatialPolarSinMode v m] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have heval : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      g 0 * Real.cos ((m : ℝ) * θ) + g 1 * Real.sin ((m : ℝ) * θ) = 0 := by
    intro θ hθ
    have h0 := congrFun hg (polarPoint r₀ θ)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, spatialPolarCosMode, spatialPolarSinMode,
      norm_polarPoint_of_nonneg hr₀.le, polarAngle2D_polarPoint hr₀ hθ, polarCosMode_apply,
      polarSinMode_apply] at h0
    have hfac : v r₀ * (g 0 * Real.cos ((m : ℝ) * θ) + g 1 * Real.sin ((m : ℝ) * θ)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hv
  have hg0 : g 0 = 0 := by
    have h0 := heval 0 ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    simpa using h0
  have hg1 : g 1 = 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    set θ₁ : ℝ := Real.pi / (2 * (m : ℝ))
    have hθ₁_pos : 0 < θ₁ := div_pos Real.pi_pos (by positivity)
    have hθ₁_le : θ₁ ≤ Real.pi := by
      have hden : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      exact div_le_self Real.pi_pos.le hden
    have h1 := heval θ₁ ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ₁_pos, hθ₁_le⟩
    have hmθ₁ : (m : ℝ) * θ₁ = Real.pi / 2 := by
      dsimp [θ₁]; field_simp [hm_pos.ne']
    rw [hg0, zero_mul, zero_add, hmθ₁, Real.sin_pi_div_two, mul_one] at h1
    exact h1
  intro i
  fin_cases i <;> assumption

/-- For $m \ge 1$ and any radial profile `v` nonvanishing at some radius `r₀ > 0`, the spatial 2D
angular mode subspace has dimension $2$. -/
theorem finrank_spatialPolarModeSubspace_of_pos {v : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hv : v r₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (spatialPolarModeSubspace v m) = 2 := by
  have hrange : Set.range ![spatialPolarCosMode v m, spatialPolarSinMode v m] =
      {spatialPolarCosMode v m, spatialPolarSinMode v m} := by
    ext f
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [spatialPolarModeSubspace, ← hrange]
  simpa using finrank_span_eq_card (linearIndependent_spatialPolarCosSin hr₀ hv hm)

/-! ### 3. Three-Dimensional Spherical Harmonic Linear Independence and Multiplicities -/

private lemma continuous_sphericalHarmonicRe_uncurry (ℓ : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonicRe ℓ m p.1 p.2) := by
  have hφ : Continuous (fun φ : ℝ ↦ SphericalHarmonic.sphericalHarmonicRe ℓ m 0 φ) :=
    Complex.continuous_re.comp (SphericalHarmonic.continuous_sphericalHarmonic_phi ℓ m 0)
  have heq : (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonicRe ℓ m p.1 p.2) =
      fun p : ℝ × ℝ ↦
        SphericalHarmonic.sphericalHarmonicRe ℓ m 0 p.2 * Real.cos ((m : ℝ) * p.1) := by
    ext ⟨θ, φ⟩
    simp [SphericalHarmonic.sphericalHarmonicRe_eq]
  rw [heq]
  exact (hφ.comp continuous_snd).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_fst))

private lemma continuous_sphericalHarmonicIm_uncurry (ℓ : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonicIm ℓ m p.1 p.2) := by
  have hφ : Continuous (fun φ : ℝ ↦ SphericalHarmonic.sphericalHarmonicRe ℓ m 0 φ) :=
    Complex.continuous_re.comp (SphericalHarmonic.continuous_sphericalHarmonic_phi ℓ m 0)
  have heq : (fun p : ℝ × ℝ ↦ SphericalHarmonic.sphericalHarmonicIm ℓ m p.1 p.2) =
      fun p : ℝ × ℝ ↦
        SphericalHarmonic.sphericalHarmonicRe ℓ m 0 p.2 * Real.sin ((m : ℝ) * p.1) := by
    ext ⟨θ, φ⟩
    simp [SphericalHarmonic.sphericalHarmonicRe_eq, SphericalHarmonic.sphericalHarmonicIm_eq]
  rw [heq]
  exact (hφ.comp continuous_snd).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_fst))

private lemma continuous_realSphericalHarmonic_uncurry (ℓ : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ realSphericalHarmonic ℓ m p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ realSphericalHarmonic ℓ m p.1 p.2) =
      if 0 < m then fun p ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicRe ℓ m p.1 p.2
      else if m = 0 then fun p ↦ SphericalHarmonic.sphericalHarmonicRe ℓ 0 p.1 p.2
      else fun p ↦ Real.sqrt 2 * SphericalHarmonic.sphericalHarmonicIm ℓ (-m) p.1 p.2 := by
    ext ⟨θ, φ⟩
    simp only [realSphericalHarmonic_def]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact continuous_const.mul (continuous_sphericalHarmonicRe_uncurry ℓ m)
  · exact continuous_sphericalHarmonicRe_uncurry ℓ 0
  · exact continuous_const.mul (continuous_sphericalHarmonicIm_uncurry ℓ (-m))

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum_real s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sphericalInnerReal_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ ↦ f i p.1 p.2))
    (g : ℝ → ℝ → ℝ) (hg : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    SphericalHarmonic.sphericalInnerReal (∑ i ∈ s, c i • f i) g =
      ∑ i ∈ s, c i * SphericalHarmonic.sphericalInnerReal (f i) g := by
  simp only [SphericalHarmonic.sphericalInnerReal_def]
  have hterm_cont : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ ↦ (c i * f i p.1 p.2) * g p.1 p.2) :=
    fun i hi ↦ (continuous_const.mul (hf i hi)).mul hg
  have hθ_int : ∀ φ : ℝ, ∀ i ∈ s,
      IntervalIntegrable (fun θ ↦ (c i * f i θ φ) * g θ φ) volume 0 (2 * Real.pi) :=
    fun φ i hi ↦ ((hterm_cont i hi).comp (continuous_id.prodMk continuous_const)).intervalIntegrable
      _ _
  have hφ_int : ∀ i ∈ s,
      IntervalIntegrable
        (fun φ ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ φ * g θ φ) * Real.sin φ)
        volume 0 Real.pi := by
    intro i hi
    have hprod : Continuous (fun p : ℝ × ℝ ↦ f i p.2 p.1 * g p.2 p.1) :=
      ((hf i hi).mul hg).comp continuous_swap
    have hparam : Continuous (fun φ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ φ * g θ φ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hprod 0 (2 * Real.pi)
    exact (hparam.mul Real.continuous_sin).intervalIntegrable _ _
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ i ∈ s, c i • f i) θ φ * g θ φ) * Real.sin φ =
        ∑ i ∈ s, c i * ((∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ φ * g θ φ) * Real.sin φ) := by
    intro φ
    have hsum_fn : (fun θ ↦ (∑ i ∈ s, c i • f i) θ φ * g θ φ) =
        fun θ ↦ ∑ i ∈ s, (c i * f i θ φ) * g θ φ := by
      ext θ
      simp [Finset.sum_apply, Finset.sum_mul]
    rw [hsum_fn, intervalIntegral_finset_sum_real s _ (hθ_int φ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (fun θ ↦ (c i * f i θ φ) * g θ φ) = fun θ ↦ c i * (f i θ φ * g θ φ) := by
      ext θ; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hinner]
  rw [intervalIntegral_finset_sum_real s _ fun i hi ↦ (hφ_int i hi).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

/-- Linear independence over $\mathbb{R}$ of the $2\ell + 1$ real spherical harmonics
$\{Y_\ell^m : -\ell \le m \le \ell\}$ of degree $\ell \in \mathbb{N}_0$. -/
theorem linearIndependent_realSphericalHarmonic (ℓ : ℕ) :
    LinearIndependent ℝ
      (fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ realSphericalHarmonic ℓ m.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg m₀
  have h0 : SphericalHarmonic.sphericalInnerReal
      (∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), g m • realSphericalHarmonic ℓ m.1)
      (realSphericalHarmonic ℓ m₀.1) = 0 := by
    rw [hg]
    change SphericalHarmonic.sphericalInnerReal (fun _ _ ↦ 0) _ = 0
    exact SphericalHarmonic.sphericalInnerReal_zero_left _
  rw [sphericalInnerReal_sum_left Finset.univ g _
    (fun m _ ↦ continuous_realSphericalHarmonic_uncurry ℓ m.1) _
    (continuous_realSphericalHarmonic_uncurry ℓ m₀.1)] at h0
  have horth : ∀ m ∈ (Finset.univ : Finset (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ))),
      g m * SphericalHarmonic.sphericalInnerReal
        (realSphericalHarmonic ℓ m.1) (realSphericalHarmonic ℓ m₀.1) =
      if m = m₀ then g m₀ else 0 := by
    intro m _
    have hm_abs : |m.1| ≤ (ℓ : ℤ) := abs_le.mpr m.2
    have hm₀_abs : |m₀.1| ≤ (ℓ : ℤ) := abs_le.mpr m₀.2
    rw [sphericalInnerReal_realSphericalHarmonic hm_abs hm₀_abs]
    by_cases heq : m = m₀
    · subst heq; simp
    · have hpair : (ℓ, m.1) ≠ (ℓ, m₀.1) := fun h ↦ heq (Subtype.ext (Prod.mk.inj h).2)
      simp [heq, hpair]
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' Finset.univ m₀] at h0
  simpa using h0

/-- Real spherical harmonic subspace of degree $\ell \in \mathbb{N}_0$ spanned by
$\{Y_\ell^m : -\ell \le m \le \ell\}$. -/
@[expose] def sphericalHarmonicSubspace (ℓ : ℕ) : Submodule ℝ (ℝ → ℝ → ℝ) :=
  Submodule.span ℝ
    (Set.range (fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ realSphericalHarmonic ℓ m.1))

/-- Definitional unfolding of `sphericalHarmonicSubspace`. -/
theorem sphericalHarmonicSubspace_def (ℓ : ℕ) :
    sphericalHarmonicSubspace ℓ =
      Submodule.span ℝ
        (Set.range (fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ realSphericalHarmonic ℓ m.1)) := rfl

private lemma card_Icc_neg_self (ℓ : ℕ) :
    Fintype.card (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) = 2 * ℓ + 1 := by
  rw [Fintype.card_Icc, Int.card_Icc]
  omega

/-- Multiplicity $2\ell + 1$ of the real spherical harmonic subspace of degree
$\ell \in \mathbb{N}_0$. -/
theorem finrank_sphericalHarmonicSubspace (ℓ : ℕ) :
    Module.finrank ℝ (sphericalHarmonicSubspace ℓ) = 2 * ℓ + 1 := by
  rw [sphericalHarmonicSubspace_def,
    finrank_span_eq_card (linearIndependent_realSphericalHarmonic ℓ), card_Icc_neg_self]

/-- Complex linear independence of the $2\ell + 1$ real spherical harmonics
$\{Y_\ell^m : -\ell \le m \le \ell\}$ viewed in $\mathbb{R} \to \mathbb{R} \to \mathbb{C}$. -/
theorem linearIndependent_complexSphericalHarmonic (ℓ : ℕ) :
    LinearIndependent ℂ
      (fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
        fun θ φ : ℝ ↦ (realSphericalHarmonic ℓ m.1 θ φ : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hre : ∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), (c m).re • realSphericalHarmonic ℓ m.1 = 0 := by
    ext θ φ
    have h0 := congrArg Complex.re (congrFun (congrFun hc θ) φ)
    simpa [Finset.sum_apply, Complex.re_sum] using h0
  have him : ∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), (c m).im • realSphericalHarmonic ℓ m.1 = 0 := by
    ext θ φ
    have h0 := congrArg Complex.im (congrFun (congrFun hc θ) φ)
    simpa [Finset.sum_apply, Complex.im_sum] using h0
  have hre_zero := (Fintype.linearIndependent_iff.mp (linearIndependent_realSphericalHarmonic ℓ))
    (fun m ↦ (c m).re) hre
  have him_zero := (Fintype.linearIndependent_iff.mp (linearIndependent_realSphericalHarmonic ℓ))
    (fun m ↦ (c m).im) him
  intro m
  exact Complex.ext (hre_zero m) (him_zero m)

/-- Complex spherical harmonic subspace of degree $\ell \in \mathbb{N}_0$ spanned over $\mathbb{C}$
by $\{Y_\ell^m : -\ell \le m \le \ell\}$. -/
@[expose] def complexSphericalHarmonicSubspace (ℓ : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) :=
  Submodule.span ℂ
    (Set.range
      (fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
        fun θ φ : ℝ ↦ (realSphericalHarmonic ℓ m.1 θ φ : ℂ)))

/-- Definitional unfolding of `complexSphericalHarmonicSubspace`. -/
theorem complexSphericalHarmonicSubspace_def (ℓ : ℕ) :
    complexSphericalHarmonicSubspace ℓ =
      Submodule.span ℂ
        (Set.range
          (fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
            fun θ φ : ℝ ↦ (realSphericalHarmonic ℓ m.1 θ φ : ℂ))) := rfl

/-- Multiplicity $2\ell + 1$ of the complex spherical harmonic subspace of degree
$\ell \in \mathbb{N}_0$. -/
theorem finrank_complexSphericalHarmonicSubspace (ℓ : ℕ) :
    Module.finrank ℂ (complexSphericalHarmonicSubspace ℓ) = 2 * ℓ + 1 := by
  rw [complexSphericalHarmonicSubspace_def,
    finrank_span_eq_card (linearIndependent_complexSphericalHarmonic ℓ), card_Icc_neg_self]

end Papers.arxiv_2610_23428

end
