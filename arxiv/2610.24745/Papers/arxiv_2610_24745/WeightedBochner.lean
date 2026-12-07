module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PLaplaceBochner
public import Papers.arxiv_2610_24745.Defs

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Weighted Bochner Identity and Inequality for the Principal Operator

Formalizes the weighted Bochner identity, adapted-frame Hessian lower bound, Ricci-bounded
weighted Bochner inequality, and differentiated mean-curvature right-hand side identity for
`arXiv:2610.24745v2` (*Interior gradient estimates for mean curvature equations on Riemannian
manifolds*, by Weiyang Li and Fanheng Xu), under standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2610.24745»`:
- `principalOp_gradNormSq_eq_at`, `principalOp_gradNormSq_eq_of_mem_nonvanishingGradSet`:
  weighted Bochner identity for `ℒ z` where `z = ‖∇u‖²` and `ℒ u = G`.
- `hessianSqNorm_ge_of_principalOp`:
  adapted-frame Hessian lower bound `|Hess u|² ≥ (ℒ u)² / n + ((2 + z) / (4 W⁴)) ‖∇z‖²`.
- `principalOp_gradNormSq_ge_at`, `principalOp_gradNormSq_ge_of_mem_nonvanishingGradSet`:
  weighted Bochner inequality under a Ricci lower bound `Ric(∇u, ∇u) ≥ -(n - 1) κ² z`.
- `two_inner_mgradient_rhs_eq`, `principalOp_gradNormSq_ge_of_meanCurvature`:
  Sasaki expansion of `2⟪∇u, ∇(W f(x, ∇u))⟫` and combined lower bound for `ℒ z`.

## Source correspondence

- `mean_curvature_equation.tex` (`arXiv:2610.24745v2`):
  - Lemma 2.3 (`\label{lem:bochner}`), part 1: `principalOp_gradNormSq_eq_at`,
    `principalOp_gradNormSq_eq_of_mem_nonvanishingGradSet`.
  - Lemma 2.3 (`\label{lem:bochner}`), part 2: `hessianSqNorm_ge_of_principalOp`.
  - Lemma 2.3 (`\label{lem:bochner}`), part 3 and `\eqref{eq:bochner-ineq}`:
    `principalOp_gradNormSq_ge_at`, `principalOp_gradNormSq_ge_of_mem_nonvanishingGradSet`.
  - `\eqref{eq-UG}` and `\eqref{eq-Lz}`: `two_inner_mgradient_rhs_eq`,
    `principalOp_gradNormSq_ge_of_meanCurvature`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Weighted Bochner Identity (Lemma 2.3, Part 1) -/

section WeightedBochnerIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma mvfderiv_inner_mgradient_gradNormSq_mgradient {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) :
    mvfderiv I (fun y ↦ inner ℝ (mgradient I (gradNormSq I u) y) (mgradient I u y)) x
        (mgradient I u x) =
      hessian I (gradNormSq I u) x (mgradient I u x) (mgradient I u x) +
        (1 / 2 : ℝ) * ‖mgradient I (gradNormSq I u) x‖ ^ 2 := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu2 : ContMDiffAt I 𝓘(ℝ) 2 u x := hu.of_le (by norm_num)
  have hu3 : ContMDiffAt I 𝓘(ℝ) (((2 : ℕ∞) : ℕ∞ω) + 1) u x := by
    have h3 : (((2 : ℕ∞) : ℕ∞ω) + 1) = 3 := by norm_num
    rwa [h3]
  have hz2 : ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) x := contMDiffAt_gradNormSq (k := 2) hu3
  have hgz_md : MDiffAt (T% (mgradient I (gradNormSq I u))) x :=
    (contMDiffAt_mgradient (n := 1) hz2).mdifferentiableAt one_ne_zero
  have hgu_md : MDiffAt (T% (mgradient I u)) x :=
    (contMDiffAt_mgradient (n := 1) hu2).mdifferentiableAt one_ne_zero
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (mgradient I u) hgz_md hgu_md
  dsimp only at hmc
  have hcov_u : leviCivitaConnection I M (mgradient I u) x (mgradient I u x) =
      (1 / 2 : ℝ) • mgradient I (gradNormSq I u) x := by
    rw [mgradient_gradNormSq hu2, smul_smul]; norm_num
  rw [hmc, ← hessian_def, hcov_u, real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma mvfderiv_inv_two_areaFactor_sq {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) (X : TangentSpace I x) :
    mvfderiv I (fun y : M ↦ (2 * areaFactor I u y ^ 2)⁻¹) x X =
      -(2 * areaFactor I u x ^ 4)⁻¹ * inner ℝ (mgradient I (gradNormSq I u) x) X := by
  have hu3 : ContMDiffAt I 𝓘(ℝ) (((2 : ℕ∞) : ℕ∞ω) + 1) u x := by
    have h3 : (((2 : ℕ∞) : ℕ∞ω) + 1) = 3 := by norm_num
    rwa [h3]
  have hz2 : ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) x := contMDiffAt_gradNormSq (k := 2) hu3
  have hz_md : MDifferentiableAt I 𝓘(ℝ) (gradNormSq I u) x :=
    hz2.mdifferentiableAt (by norm_num)
  have hW_ne : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
  have hpos : 2 * (1 + gradNormSq I u x) ≠ 0 := by
    have : 1 + gradNormSq I u x = areaFactor I u x ^ 2 := (areaFactor_sq (I := I) u x).symm
    rw [this]; positivity
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) 2 (gradNormSq I u x) := by
    simpa using ((hasDerivAt_id (gradNormSq I u x)).const_add (1 : ℝ)).const_mul (2 : ℝ)
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (2 * (1 + t))⁻¹)
      (-(2 * areaFactor I u x ^ 4)⁻¹) (gradNormSq I u x) := by
    refine (hd_lin.inv hpos).congr_deriv ?_
    have hsq : 1 + gradNormSq I u x = areaFactor I u x ^ 2 := (areaFactor_sq (I := I) u x).symm
    rw [hsq]; field_simp [hW_ne]
  have hfn : (fun y : M ↦ (2 * areaFactor I u y ^ 2)⁻¹) =
      (fun t : ℝ ↦ (2 * (1 + t))⁻¹) ∘ gradNormSq I u := by
    ext y; simp [areaFactor_sq (I := I) u y]
  rw [hfn, mvfderiv_comp_apply_of_differentiableAt hd_inv.differentiableAt hz_md X,
    hd_inv.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ← inner_mgradient]
  ring

/-- Pointwise weighted Bochner identity at `x`: when `u` is `C³` at `x`, `G` is `C¹` at `x`, and
`ℒ u = G` near `x`,
`ℒ z(x) = 2 |Hess u(x)|² + 2 ⟪∇u(x), ∇G(x)⟫ + ‖∇z(x)‖² / (2 W(x)²) - ⟪∇z(x), ∇u(x)⟫² / W(x)⁴`
`+ 2 Ric_x(∇u(x), ∇u(x))`, where `z = ‖∇u‖²`. -/
theorem principalOp_gradNormSq_eq_at [I.Boundaryless] [T2Space M] {u G : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) (hG : ContMDiffAt I 𝓘(ℝ) 1 G x)
    (heq : principalOp I u u =ᶠ[𝓝 x] G) :
    principalOp I u (gradNormSq I u) x =
      2 * TauCeti.Manifold.hessianSqNorm I u x +
        2 * inner ℝ (mgradient I u x) (mgradient I G x) +
        ‖mgradient I (gradNormSq I u) x‖ ^ 2 / (2 * areaFactor I u x ^ 2) -
        inner ℝ (mgradient I (gradNormSq I u) x) (mgradient I u x) ^ 2 /
          areaFactor I u x ^ 4 +
        2 * (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hx_not_bdry : x ∉ I.boundary M := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I) (M := M)]
    exact Set.notMem_empty x
  have hboch := laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three hx_not_bdry hu
    (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hessianSqNorm_def] at hboch
  have hu2 : ContMDiffAt I 𝓘(ℝ) 2 u x := hu.of_le (by norm_num)
  have hu3 : ContMDiffAt I 𝓘(ℝ) (((2 : ℕ∞) : ℕ∞ω) + 1) u x := by
    have h3 : (((2 : ℕ∞) : ℕ∞ω) + 1) = 3 := by norm_num
    rwa [h3]
  have hz2 : ContMDiffAt I 𝓘(ℝ) 2 (gradNormSq I u) x := contMDiffAt_gradNormSq (k := 2) hu3
  let A : M → ℝ := fun y ↦ inner ℝ (mgradient I (gradNormSq I u) y) (mgradient I u y)
  let B : M → ℝ := fun y ↦ (2 * areaFactor I u y ^ 2)⁻¹
  have hA_cd1 : ContMDiffAt I 𝓘(ℝ) 1 A x := by
    have h1 : ContMDiffAt I I.tangent 1 (T% (mgradient I (gradNormSq I u))) x :=
      contMDiffAt_mgradient (n := 1) hz2
    have h2 : ContMDiffAt I I.tangent 1 (T% (mgradient I u)) x :=
      contMDiffAt_mgradient (n := 1) hu2
    exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) h1 h2
  have hB_cd1 : ContMDiffAt I 𝓘(ℝ) 1 B x := by
    have hW1 : ContMDiffAt I 𝓘(ℝ) 1 (areaFactor I u) x :=
      contMDiffAt_areaFactor (k := 1) (by simpa [one_add_one_eq_two] using hu2)
    have hW2 : ContMDiffAt I 𝓘(ℝ) 1 (fun y : M ↦ 2 * areaFactor I u y ^ 2) x :=
      contMDiffAt_const.mul (hW1.pow 2)
    have hne : 2 * areaFactor I u x ^ 2 ≠ 0 := by
      have := areaFactor_ne_zero (I := I) u x; positivity
    exact (contDiffAt_inv (𝕜 := ℝ) hne).comp_contMDiffAt
      (f := fun y : M ↦ 2 * areaFactor I u y ^ 2) hW2
  have hA_md : MDifferentiableAt I 𝓘(ℝ) A x := hA_cd1.mdifferentiableAt one_ne_zero
  have hB_md : MDifferentiableAt I 𝓘(ℝ) B x := hB_cd1.mdifferentiableAt one_ne_zero
  have hG_md : MDifferentiableAt I 𝓘(ℝ) G x := hG.mdifferentiableAt one_ne_zero
  have hlap_ev : laplaceBeltrami I u =ᶠ[𝓝 x] G + A * B := by
    obtain ⟨V, hVx, -, hV⟩ := hu2.contMDiffOn (m := 2) le_rfl (by simp)
    rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVx
    obtain ⟨U, hUV, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hVx
    filter_upwards [heq, hU_open.mem_nhds hxU] with y hy_eq hyU
    have huy2 : ContMDiffAt I 𝓘(ℝ) 2 u y := (hV.mono hUV).contMDiffAt (hU_open.mem_nhds hyU)
    have hW2 : areaFactor I u y ^ 2 ≠ 0 := pow_ne_zero 2 (areaFactor_ne_zero (I := I) u y)
    have hpr : principalOp I u u y = G y := hy_eq
    rw [principalOp_def] at hpr
    have hinner_z : inner ℝ (mgradient I (gradNormSq I u) y) (mgradient I u y) =
        2 * hessian I u y (mgradient I u y) (mgradient I u y) :=
      inner_mgradient_gradNormSq huy2 (mgradient I u y)
    simp only [Pi.add_apply, Pi.mul_apply, A, B]
    rw [hinner_z, ← hpr]
    field_simp [hW2]
    ring
  have hmv_lap : inner ℝ (mgradient I (laplaceBeltrami I u) x) (mgradient I u x) =
      inner ℝ (mgradient I G x) (mgradient I u x) +
        A x * mvfderiv I B x (mgradient I u x) + B x * mvfderiv I A x (mgradient I u x) := by
    rw [inner_mgradient, hlap_ev.mvfderiv_eq, mvfderiv_add hG_md (hA_md.mul hB_md),
      mvfderiv_mul hA_md hB_md, add_apply, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← inner_mgradient]
    ring
  have hW_ne : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
  have hmv_A : mvfderiv I A x (mgradient I u x) =
      hessian I (gradNormSq I u) x (mgradient I u x) (mgradient I u x) +
        (1 / 2 : ℝ) * ‖mgradient I (gradNormSq I u) x‖ ^ 2 :=
    mvfderiv_inner_mgradient_gradNormSq_mgradient hu
  have hmv_B : mvfderiv I B x (mgradient I u x) =
      -(2 * areaFactor I u x ^ 4)⁻¹ *
        inner ℝ (mgradient I (gradNormSq I u) x) (mgradient I u x) :=
    mvfderiv_inv_two_areaFactor_sq hu (mgradient I u x)
  rw [principalOp_def]
  have hlap_z : laplaceBeltrami I (gradNormSq I u) x =
      2 * (TauCeti.Manifold.hessianSqNorm I u x +
        inner ℝ (mgradient I (laplaceBeltrami I u) x) (mgradient I u x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x)) := by
    have : (fun y : M ↦ ‖mgradient I u y‖ ^ 2) = gradNormSq I u :=
      funext fun y ↦ (gradNormSq_def I u y).symm
    rw [this] at hboch
    linarith
  rw [hlap_z, hmv_lap, hmv_A, hmv_B, real_inner_comm (mgradient I G x) (mgradient I u x)]
  dsimp only [A, B]
  field_simp [hW_ne]
  ring

/-- Weighted Bochner identity on the nonvanishing gradient set `Ω_* = {x ∈ Ω | 0 < ‖∇u(x)‖²}`
for a solution `u ∈ C¹(Ω) ∩ C³(Ω_*)` of `ℒ u = G` with `G ∈ C¹(Ω_*)`. -/
theorem principalOp_gradNormSq_eq_of_mem_nonvanishingGradSet [I.Boundaryless] [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω) {u G : M → ℝ}
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u Ω))
    (hG : ContMDiffOn I 𝓘(ℝ) 1 G (nonvanishingGradSet I u Ω))
    (hsol : ∀ y ∈ nonvanishingGradSet I u Ω, principalOp I u u y = G y)
    {x : M} (hx : x ∈ nonvanishingGradSet I u Ω) :
    principalOp I u (gradNormSq I u) x =
      2 * TauCeti.Manifold.hessianSqNorm I u x +
        2 * inner ℝ (mgradient I u x) (mgradient I G x) +
        ‖mgradient I (gradNormSq I u) x‖ ^ 2 / (2 * areaFactor I u x ^ 2) -
        inner ℝ (mgradient I (gradNormSq I u) x) (mgradient I u x) ^ 2 /
          areaFactor I u x ^ 4 +
        2 * (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) := by
  have hopen : IsOpen (nonvanishingGradSet I u Ω) := isOpen_nonvanishingGradSet hΩ hu1
  have hnhds : nonvanishingGradSet I u Ω ∈ 𝓝 x := hopen.mem_nhds hx
  exact principalOp_gradNormSq_eq_at ((hu3 x hx).contMDiffAt hnhds)
    ((hG x hx).contMDiffAt hnhds) (Filter.eventually_of_mem hnhds hsol)

end WeightedBochnerIdentity

/-! ### 2. Adapted-Frame Hessian Lower Bound (Lemma 2.3, Part 2) -/

section HessianLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_orthonormalBasis_mem {x : M} (ν : TangentSpace I x) (hν : ‖ν‖ = 1) :
    ∃ (uFin : Finset (TangentSpace I x)) (b : OrthonormalBasis uFin ℝ (TangentSpace I x))
      (i₀ : uFin), b i₀ = ν := by
  classical
  have _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have horth : Orthonormal ℝ ((↑) : ({ν} : Set (TangentSpace I x)) → TangentSpace I x) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [Set.mem_singleton_iff] at ha hc; subst ha hc; simp [hν]
  obtain ⟨uFin, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
  exact ⟨uFin, b, ⟨ν, hsub (Set.mem_singleton ν)⟩, by simpa using congrFun hb ⟨ν, hsub rfl⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma sum_inner_sq_orthonormalBasis_tangent {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, inner ℝ v (b i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (b i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (b i) v • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (b i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

/-- Adapted-frame Hessian lower bound: for any `C²` function `u` at `x` on a manifold of
dimension `n ≥ 1`,
`(ℒ u(x))² / n + ((2 + z(x)) / (4 W(x)⁴)) ‖∇z(x)‖² ≤ |Hess u(x)|²`. -/
theorem hessianSqNorm_ge_of_principalOp (hn : 1 ≤ Module.finrank ℝ E) {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    (principalOp I u u x) ^ 2 / (Module.finrank ℝ E : ℝ) +
        (2 + gradNormSq I u x) / (4 * areaFactor I u x ^ 4) *
          ‖mgradient I (gradNormSq I u) x‖ ^ 2 ≤
      TauCeti.Manifold.hessianSqNorm I u x := by
  classical
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  rcases eq_or_ne (mgradient I u x) (0 : TangentSpace I x) with hg0 | hg0
  · let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
        (Module.finrank ℝ E : ℝ) := by
      simp [TauCeti.finrank_tangentSpace (I := I) x]
    have hpr : principalOp I u u x = ∑ i, hessian I u x (b i) (b i) := by
      rw [principalOp_def, hg0, hessian_zero_left, zero_div, sub_zero,
        laplaceBeltrami_eq_sum_hessian I u x b]
    have hcs : (principalOp I u u x) ^ 2 / (Module.finrank ℝ E : ℝ) ≤
        ∑ i, hessian I u x (b i) (b i) ^ 2 := by
      rw [hpr, div_le_iff₀ hn_pos, mul_comm, ← hcard]
      exact sq_sum_le_card_mul_sum_sq
    have hdiag : ∑ i, hessian I u x (b i) (b i) ^ 2 ≤ TauCeti.Manifold.hessianSqNorm I u x := by
      rw [hessianSqNorm_eq_sum_of_orthonormalBasis I u x b]
      exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun j ↦ hessian I u x (b i) (b j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hgz0 : mgradient I (gradNormSq I u) x = 0 := by
      rw [mgradient_gradNormSq hu, hg0, map_zero, smul_zero]
    rw [hgz0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact hcs.trans hdiag
  · set g := mgradient I u x
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set ν : TangentSpace I x := ‖g‖⁻¹ • g
    have hν_norm : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
    obtain ⟨uFin, b, i₀, hb0⟩ := exists_orthonormalBasis_mem ν hν_norm
    let rest : Finset uFin := Finset.univ.erase i₀
    let H : uFin → uFin → ℝ := fun i j ↦ hessian I u x (b i) (b j)
    have hcard : (Fintype.card uFin : ℝ) = (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans
        (TauCeti.finrank_tangentSpace (I := I) x)
    have hW_ne : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
    have hW2_eq : areaFactor I u x ^ 2 = 1 + gradNormSq I u x := areaFactor_sq (I := I) u x
    have hHgg : hessian I u x g g = gradNormSq I u x * H i₀ i₀ := by
      have hg_eq : g = ‖g‖ • b i₀ := by
        rw [hb0]; simp [ν, smul_smul, mul_inv_cancel₀ hgn.ne']
      rw [hg_eq, hessian_smul_left, hessian_smul_right, gradNormSq_def]
      dsimp only [H]
      ring
    have hpr : principalOp I u u x = H i₀ i₀ / areaFactor I u x ^ 2 + ∑ j ∈ rest, H j j := by
      rw [principalOp_def, laplaceBeltrami_eq_sum_hessian I u x b,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hHgg]
      dsimp only [H, rest]
      field_simp [hW_ne]
      linear_combination hessian I u x (b i₀) (b i₀) * hW2_eq
    let a : uFin → ℝ := fun j ↦ if j = i₀ then H i₀ i₀ / areaFactor I u x ^ 2 else H j j
    have hsum_a : ∑ j, a j = principalOp I u u x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hpr]
      simp only [a, ↓reduceIte, add_right_inj]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hsum_a_sq : ∑ j, a j ^ 2 =
        H i₀ i₀ ^ 2 / areaFactor I u x ^ 4 + ∑ j ∈ rest, H j j ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [a, ↓reduceIte, div_pow, ← pow_mul]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hcs : (principalOp I u u x) ^ 2 / (Module.finrank ℝ E : ℝ) ≤
        H i₀ i₀ ^ 2 / areaFactor I u x ^ 4 + ∑ j ∈ rest, H j j ^ 2 := by
      rw [← hsum_a, ← hsum_a_sq, div_le_iff₀ hn_pos, mul_comm, ← hcard]
      exact sq_sum_le_card_mul_sum_sq
    have hsymm : ∀ j, H j i₀ = H i₀ j := fun j ↦ hessian_symm x hu (b j) (b i₀)
    have hHsq_ge : H i₀ i₀ ^ 2 + 2 * ∑ j ∈ rest, H i₀ j ^ 2 + ∑ j ∈ rest, H j j ^ 2 ≤
        TauCeti.Manifold.hessianSqNorm I u x := by
      rw [hessianSqNorm_eq_sum_of_orthonormalBasis I u x b]
      change H i₀ i₀ ^ 2 + 2 * ∑ j ∈ rest, H i₀ j ^ 2 + ∑ j ∈ rest, H j j ^ 2 ≤
        ∑ i, ∑ j, H i j ^ 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hcol : ∑ i ∈ rest, ∑ j : uFin, H i j ^ 2 =
          ∑ i ∈ rest, (H i i₀ ^ 2 + ∑ j ∈ rest, H i j ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      rw [hcol, Finset.sum_add_distrib]
      have hcol1 : ∑ i ∈ rest, H i i₀ ^ 2 = ∑ j ∈ rest, H i₀ j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hsymm j]
      have hdiag_rest : ∑ j ∈ rest, H j j ^ 2 ≤ ∑ i ∈ rest, ∑ j ∈ rest, H i j ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ Finset.single_le_sum
          (f := fun j ↦ H i j ^ 2) (fun _ _ ↦ sq_nonneg _) hi
      linarith
    set z := gradNormSq I u x
    set W := areaFactor I u x
    have hz_nonneg : 0 ≤ z := gradNormSq_nonneg (I := I) u x
    have hW4_pos : 0 < W ^ 4 := pow_pos (areaFactor_pos (I := I) u x) 4
    have hcoeff1 : 1 - (W ^ 4)⁻¹ = z * (2 + z) / W ^ 4 := by
      have hW4_eq : W ^ 4 = (1 + z) ^ 2 := by
        calc
          W ^ 4 = (W ^ 2) ^ 2 := by ring
          _ = (1 + z) ^ 2 := by rw [hW2_eq]
      rw [eq_div_iff hW4_pos.ne', sub_mul, inv_mul_cancel₀ hW4_pos.ne', one_mul, hW4_eq]
      ring
    have hcoeff2 : z * (2 + z) / W ^ 4 ≤ 2 := by
      rw [div_le_iff₀ hW4_pos]
      have hW4_eq : W ^ 4 = (1 + z) ^ 2 := by
        calc
          W ^ 4 = (W ^ 2) ^ 2 := by ring
          _ = (1 + z) ^ 2 := by rw [hW2_eq]
      rw [hW4_eq]
      nlinarith
    have hrow_sum : H i₀ i₀ ^ 2 + ∑ j ∈ rest, H i₀ j ^ 2 = ∑ j, H i₀ j ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun j ↦ H i₀ j ^ 2) (Finset.mem_univ i₀)
    have hrest_nonneg : 0 ≤ ∑ j ∈ rest, H i₀ j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hquad_bound : (z * (2 + z) / W ^ 4) * ∑ j, H i₀ j ^ 2 ≤
        (1 - (W ^ 4)⁻¹) * H i₀ i₀ ^ 2 + 2 * ∑ j ∈ rest, H i₀ j ^ 2 := by
      rw [hcoeff1, ← hrow_sum, mul_add]
      nlinarith
    have hgrad_z_norm : ‖mgradient I (gradNormSq I u) x‖ ^ 2 = 4 * z * ∑ j, H i₀ j ^ 2 := by
      rw [← sum_inner_sq_orthonormalBasis_tangent b (mgradient I (gradNormSq I u) x)]
      have hterm : ∀ j, inner ℝ (mgradient I (gradNormSq I u) x) (b j) ^ 2 =
          4 * z * H i₀ j ^ 2 := fun j ↦ by
        have hg_eq : g = ‖g‖ • b i₀ := by
          rw [hb0]; simp [ν, smul_smul, mul_inv_cancel₀ hgn.ne']
        rw [inner_mgradient_gradNormSq hu]
        change (2 * hessian I u x g (b j)) ^ 2 = 4 * z * H i₀ j ^ 2
        rw [hg_eq, hessian_smul_left]
        dsimp only [H, z]
        rw [gradNormSq_def]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hfinal_term : (2 + z) / (4 * W ^ 4) * ‖mgradient I (gradNormSq I u) x‖ ^ 2 =
        (z * (2 + z) / W ^ 4) * ∑ j, H i₀ j ^ 2 := by
      rw [hgrad_z_norm]
      field_simp [hW_ne]
    have hsub_term : H i₀ i₀ ^ 2 - H i₀ i₀ ^ 2 / W ^ 4 = (1 - (W ^ 4)⁻¹) * H i₀ i₀ ^ 2 := by
      ring
    linarith

end HessianLowerBound

/-! ### 3. Weighted Bochner Inequality (`\eqref{eq:bochner-ineq}`, Lemma 2.3, Part 3) -/

section WeightedBochnerInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise weighted Bochner inequality at `x`: under `1 ≤ finrank ℝ E`, `u` of class `C³` at
`x`, `G` of class `C¹` at `x` with `ℒ u = G` near `x`, and `Ric_x(∇u, ∇u) ≥ -(n - 1) κ² z`,
`ℒ z(x) ≥ 2⟪∇u, ∇G⟫ + (2 / n) G² + ((3 + 2 z) / (2 W⁴)) ‖∇z‖² - ⟪∇z, ∇u⟫² / W⁴`
`- 2(n - 1) κ² z`. -/
theorem principalOp_gradNormSq_ge_at [I.Boundaryless] [T2Space M]
    (hn : 1 ≤ Module.finrank ℝ E) {u G : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 3 u x) (hG : ContMDiffAt I 𝓘(ℝ) 1 G x)
    (heq : principalOp I u u =ᶠ[𝓝 x] G) {κ : ℝ}
    (hric : -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u x) ≤
      (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x)) :
    principalOp I u (gradNormSq I u) x ≥
      2 * inner ℝ (mgradient I u x) (mgradient I G x) +
        (2 / (Module.finrank ℝ E : ℝ)) * G x ^ 2 +
        (3 + 2 * gradNormSq I u x) / (2 * areaFactor I u x ^ 4) *
          ‖mgradient I (gradNormSq I u) x‖ ^ 2 -
        inner ℝ (mgradient I (gradNormSq I u) x) (mgradient I u x) ^ 2 /
          areaFactor I u x ^ 4 -
        2 * (((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u x) := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hid := principalOp_gradNormSq_eq_at hu hG heq
  have hhess := hessianSqNorm_ge_of_principalOp hn (hu.of_le (by norm_num))
  have hGx : principalOp I u u x = G x := heq.self_of_nhds
  rw [hGx] at hhess
  have hW_ne : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
  have hW2_eq : areaFactor I u x ^ 2 = 1 + gradNormSq I u x := areaFactor_sq (I := I) u x
  have hcoeff : 2 * ((2 + gradNormSq I u x) / (4 * areaFactor I u x ^ 4)) +
      1 / (2 * areaFactor I u x ^ 2) =
      (3 + 2 * gradNormSq I u x) / (2 * areaFactor I u x ^ 4) := by
    have hW4_eq : areaFactor I u x ^ 4 = areaFactor I u x ^ 2 * (1 + gradNormSq I u x) := by
      calc
        areaFactor I u x ^ 4 = areaFactor I u x ^ 2 * areaFactor I u x ^ 2 := by ring
        _ = areaFactor I u x ^ 2 * (1 + gradNormSq I u x) := by rw [hW2_eq]
    rw [eq_div_iff (by positivity)]
    calc
      (2 * ((2 + gradNormSq I u x) / (4 * areaFactor I u x ^ 4)) +
          1 / (2 * areaFactor I u x ^ 2)) * (2 * areaFactor I u x ^ 4)
          = (2 + gradNormSq I u x) + areaFactor I u x ^ 2 := by field_simp [hW_ne]; ring
      _ = 3 + 2 * gradNormSq I u x := by rw [hW2_eq]; ring
  have hcomb : 2 * ((2 + gradNormSq I u x) / (4 * areaFactor I u x ^ 4) *
        ‖mgradient I (gradNormSq I u) x‖ ^ 2) +
      ‖mgradient I (gradNormSq I u) x‖ ^ 2 / (2 * areaFactor I u x ^ 2) =
      (3 + 2 * gradNormSq I u x) / (2 * areaFactor I u x ^ 4) *
        ‖mgradient I (gradNormSq I u) x‖ ^ 2 := by
    calc
      2 * ((2 + gradNormSq I u x) / (4 * areaFactor I u x ^ 4) *
            ‖mgradient I (gradNormSq I u) x‖ ^ 2) +
          ‖mgradient I (gradNormSq I u) x‖ ^ 2 / (2 * areaFactor I u x ^ 2)
          = (2 * ((2 + gradNormSq I u x) / (4 * areaFactor I u x ^ 4)) +
              1 / (2 * areaFactor I u x ^ 2)) * ‖mgradient I (gradNormSq I u) x‖ ^ 2 := by ring
      _ = (3 + 2 * gradNormSq I u x) / (2 * areaFactor I u x ^ 4) *
            ‖mgradient I (gradNormSq I u) x‖ ^ 2 := by rw [hcoeff]
  have hG2 : 2 * (G x ^ 2 / (Module.finrank ℝ E : ℝ)) =
      (2 / (Module.finrank ℝ E : ℝ)) * G x ^ 2 := by ring
  linarith

/-- Weighted Bochner inequality on `Ω_* = nonvanishingGradSet I u Ω` for `u ∈ C¹(Ω) ∩ C³(Ω_*)`
solving `ℒ u = G` on `Ω_*` with `G ∈ C¹(Ω_*)`. -/
theorem principalOp_gradNormSq_ge_of_mem_nonvanishingGradSet [I.Boundaryless] [T2Space M]
    (hn : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsOpen Ω) {u G : M → ℝ}
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u Ω))
    (hG : ContMDiffOn I 𝓘(ℝ) 1 G (nonvanishingGradSet I u Ω))
    (hsol : ∀ y ∈ nonvanishingGradSet I u Ω, principalOp I u u y = G y)
    {x : M} (hx : x ∈ nonvanishingGradSet I u Ω) {κ : ℝ}
    (hric : -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u x) ≤
      (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x)) :
    principalOp I u (gradNormSq I u) x ≥
      2 * inner ℝ (mgradient I u x) (mgradient I G x) +
        (2 / (Module.finrank ℝ E : ℝ)) * G x ^ 2 +
        (3 + 2 * gradNormSq I u x) / (2 * areaFactor I u x ^ 4) *
          ‖mgradient I (gradNormSq I u) x‖ ^ 2 -
        inner ℝ (mgradient I (gradNormSq I u) x) (mgradient I u x) ^ 2 /
          areaFactor I u x ^ 4 -
        2 * (((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u x) := by
  have hopen : IsOpen (nonvanishingGradSet I u Ω) := isOpen_nonvanishingGradSet hΩ hu1
  have hnhds : nonvanishingGradSet I u Ω ∈ 𝓝 x := hopen.mem_nhds hx
  exact principalOp_gradNormSq_ge_at hn ((hu3 x hx).contMDiffAt hnhds)
    ((hG x hx).contMDiffAt hnhds) (Filter.eventually_of_mem hnhds hsol) hric

end WeightedBochnerInequality

/-! ### 4. Differentiated Mean-Curvature Right-Hand Side (`\eqref{eq-UG}`, `\eqref{eq-Lz}`) -/

section MeanCurvatureRhs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Sasaki chain-rule expansion (`\eqref{eq-UG}`) for `G(y) = W(y) f(y, ∇u(y))` along `∇u(x)`:
`2⟪∇u, ∇G⟫ = (f / W) ⟪∇u, ∇z⟫ + 2 W ⟪∇^h f, ∇u⟫ + W ⟪∇^v f, ∇z⟫`. -/
theorem two_inner_mgradient_rhs_eq [I.Boundaryless] {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u U)
    {x : M} (hx : x ∈ U) (hux : mgradient I u x ≠ 0) :
    2 * inner ℝ (mgradient I u x)
          (mgradient I (fun y ↦ areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y))) x) =
      (f (TotalSpace.mk' E x (mgradient I u x)) / areaFactor I u x) *
        inner ℝ (mgradient I u x) (mgradient I (gradNormSq I u) x) +
      2 * areaFactor I u x *
        inner ℝ (horizontalGradient I f x (mgradient I u x)) (mgradient I u x) +
      areaFactor I u x *
        inner ℝ (verticalGradient I f x (mgradient I u x)) (mgradient I (gradNormSq I u) x) := by
  have hu_at : ContMDiffAt I 𝓘(ℝ) 2 u x := (hu x hx).contMDiffAt (hU.mem_nhds hx)
  have hW_at : ContMDiffAt I 𝓘(ℝ) 1 (areaFactor I u) x :=
    contMDiffAt_areaFactor (k := 1) (by simpa [one_add_one_eq_two] using hu_at)
  have hW_md : MDifferentiableAt I 𝓘(ℝ) (areaFactor I u) x := hW_at.mdifferentiableAt one_ne_zero
  have hf_on : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y)))
      {y ∈ U | mgradient I u y ≠ 0} :=
    contMDiffOn_comp_mgradient_slit hf hU hu
  have hset_eq : {y ∈ U | mgradient I u y ≠ 0} = nonvanishingGradSet I u U := by
    ext y; exact mem_nonvanishingGradSet_iff_mgradient_ne_zero.symm
  have hopen_slit : IsOpen {y ∈ U | mgradient I u y ≠ 0} := by
    rw [hset_eq]
    exact isOpen_nonvanishingGradSet hU (hu.of_le one_le_two)
  have hf_at : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x :=
    (hf_on x ⟨hx, hux⟩).contMDiffAt (hopen_slit.mem_nhds ⟨hx, hux⟩)
  have hf_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x :=
    hf_at.mdifferentiableAt one_ne_zero
  have hW_ne : areaFactor I u x ≠ 0 := areaFactor_ne_zero (I := I) u x
  have hprod : inner ℝ (mgradient I u x)
      (mgradient I (fun y ↦ areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y))) x) =
      areaFactor I u x *
        mvfderiv I (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) x (mgradient I u x) +
      f (TotalSpace.mk' E x (mgradient I u x)) *
        mvfderiv I (areaFactor I u) x (mgradient I u x) := by
    rw [real_inner_comm, inner_mgradient,
      show (fun y ↦ areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y))) =
        areaFactor I u * (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))) from rfl,
      mvfderiv_mul hW_md hf_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hchain := mvfderiv_comp_mgradient_eq hf hU hu hx hux (mgradient I u x)
  have hW_dir : mvfderiv I (areaFactor I u) x (mgradient I u x) =
      (2 * areaFactor I u x)⁻¹ * inner ℝ (mgradient I u x) (mgradient I (gradNormSq I u) x) := by
    rw [← inner_mgradient, mgradient_areaFactor hu_at, real_inner_smul_left,
      real_inner_comm (mgradient I (gradNormSq I u) x) (mgradient I u x)]
  have hvert : inner ℝ (verticalGradient I f x (mgradient I u x))
      (mgradient I (gradNormSq I u) x) =
      2 * inner ℝ (verticalGradient I f x (mgradient I u x))
        (leviCivitaConnection I M (mgradient I u) x (mgradient I u x)) := by
    rw [mgradient_gradNormSq hu_at, real_inner_smul_right]
  rw [hprod, hchain, hW_dir, mul_add, mul_add]
  linear_combination (-areaFactor I u x) * hvert +
    (f (TotalSpace.mk' E x (mgradient I u x)) *
      inner ℝ (mgradient I u x) (mgradient I (gradNormSq I u) x)) *
      (by field_simp [hW_ne] : 2 * (2 * areaFactor I u x)⁻¹ =
        (areaFactor I u x)⁻¹)

/-- Combined mean-curvature weighted Bochner inequality (`\eqref{eq-Lz}`) on
`Ω_* = nonvanishingGradSet I u Ω` for a solution `u ∈ C¹(Ω) ∩ C³(Ω_*)` of
`ℒ u = W f(x, ∇u)` with `f ∈ C¹(TM \ 0_M)`. -/
theorem principalOp_gradNormSq_ge_of_meanCurvature [I.Boundaryless] [T2Space M]
    (hn : 1 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ}
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u Ω))
    (hsol : ∀ y ∈ nonvanishingGradSet I u Ω,
      principalOp I u u y = areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y)))
    {x : M} (hx : x ∈ nonvanishingGradSet I u Ω) {κ : ℝ}
    (hric : -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u x) ≤
      (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x)) :
    principalOp I u (gradNormSq I u) x ≥
      (f (TotalSpace.mk' E x (mgradient I u x)) / areaFactor I u x) *
        inner ℝ (mgradient I u x) (mgradient I (gradNormSq I u) x) +
      2 * areaFactor I u x *
        inner ℝ (horizontalGradient I f x (mgradient I u x)) (mgradient I u x) +
      areaFactor I u x *
        inner ℝ (verticalGradient I f x (mgradient I u x)) (mgradient I (gradNormSq I u) x) +
      (2 / (Module.finrank ℝ E : ℝ)) *
        areaFactor I u x ^ 2 * f (TotalSpace.mk' E x (mgradient I u x)) ^ 2 +
      (3 + 2 * gradNormSq I u x) / (2 * areaFactor I u x ^ 4) *
        ‖mgradient I (gradNormSq I u) x‖ ^ 2 -
      inner ℝ (mgradient I (gradNormSq I u) x) (mgradient I u x) ^ 2 /
        areaFactor I u x ^ 4 -
      2 * (((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * gradNormSq I u x) := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hopen : IsOpen (nonvanishingGradSet I u Ω) := isOpen_nonvanishingGradSet hΩ hu1
  have hu2_on : ContMDiffOn I 𝓘(ℝ) 2 u (nonvanishingGradSet I u Ω) := hu3.of_le (by norm_num)
  have hW_on : ContMDiffOn I 𝓘(ℝ) 1 (areaFactor I u) (nonvanishingGradSet I u Ω) :=
    contMDiffOn_areaFactor (k := 1) hopen (by simpa [one_add_one_eq_two] using hu2_on)
  have hf_on : ContMDiffOn I 𝓘(ℝ) 1 (fun y ↦ f (TotalSpace.mk' E y (mgradient I u y)))
      {y ∈ nonvanishingGradSet I u Ω | mgradient I u y ≠ 0} :=
    contMDiffOn_comp_mgradient_slit hf hopen hu2_on
  have hsub_eq : {y ∈ nonvanishingGradSet I u Ω | mgradient I u y ≠ 0} =
      nonvanishingGradSet I u Ω := by
    ext y
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp h).2⟩⟩
  rw [hsub_eq] at hf_on
  let G : M → ℝ := fun y ↦ areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y))
  have hG_on : ContMDiffOn I 𝓘(ℝ) 1 G (nonvanishingGradSet I u Ω) := hW_on.mul hf_on
  have hboch :=
    principalOp_gradNormSq_ge_of_mem_nonvanishingGradSet hn hΩ hu1 hu3 hG_on hsol hx hric
  have hux : mgradient I u x ≠ 0 := (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx).2
  have hUG := two_inner_mgradient_rhs_eq hf hopen hu2_on hx hux
  have hG_sq : (2 / (Module.finrank ℝ E : ℝ)) * G x ^ 2 =
      (2 / (Module.finrank ℝ E : ℝ)) *
        areaFactor I u x ^ 2 * f (TotalSpace.mk' E x (mgradient I u x)) ^ 2 := by
    dsimp only [G]; ring
  linarith

end MeanCurvatureRhs

end Papers.arxiv_2610_24745
