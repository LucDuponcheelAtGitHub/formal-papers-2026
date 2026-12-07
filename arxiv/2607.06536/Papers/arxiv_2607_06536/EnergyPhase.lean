module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Juergen Beyn, Michail E. Kavousanakis,
   Yannis G. Kevrekidis, "The Right Space for Dynamics: Numerics with Diffeomorphism
   Equivariance", arXiv:2607.06536 (v1), https://arxiv.org/abs/2607.06536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06536.VariationalPhase
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Energy-Based Phase Conditions, Elliptic Structure, and Circle Counterexamples

Formalization of the second half of Section 3 of Beyn, Kavousanakis, and Kevrekidis
(`arXiv:2607.06536v1`) under standard Lean axioms: variational derivation of the energy-based
phase condition (type II), time differentiation to the hidden index-$2$ constraint, invariance of
the initial algebraic defect along solutions satisfying the hidden constraint, variational
derivation and global minimality of the semi-discrete energy phase condition (type I) together
with its Frobenius norm representation and truncated Taylor justification, exact one-dimensional
second-order elliptic expansions, and compact-manifold counterexamples on the unit circle $S^1$.

## Main declarations

* `Papers.arxiv_2607_06536.hasDerivAt_energyPhaseFunctional`,
  `Papers.arxiv_2607_06536.energyPhaseFunctional_stationary_iff`,
  `Papers.arxiv_2607_06536.energyPhaseConstraint_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2607_06536.hasDerivAt_energyPhaseConstraint`,
  `Papers.arxiv_2607_06536.energyPhaseHiddenFunc_eq_zero_of_isFreezingSolution`,
  `Papers.arxiv_2607_06536.energyPhaseConstraint_eq_initial_of_hidden`
* `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunctional_eq_integral_frobenius`,
  `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunctional_add_smul`,
  `Papers.arxiv_2607_06536.hasDerivAt_semiDiscreteEnergyPhaseFunctional`,
  `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunctional_stationary_iff`,
  `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunctional_le_of_eq_zero`
* `Papers.arxiv_2607_06536.hasDerivAt_mvfderiv_of_isFreezingSolution`,
  `Papers.arxiv_2607_06536.isLittleO_mvfderiv_apply_of_isFreezingSolution`,
  `Papers.arxiv_2607_06536.isLittleO_mvfderiv_of_isFreezingSolution`
* `Papers.arxiv_2607_06536.energyPhaseConstraint_real_eq`,
  `Papers.arxiv_2607_06536.energyPhaseHiddenFunc_real_eq`,
  `Papers.arxiv_2607_06536.energyPhaseHiddenFunc_real_eq_zero_iff_of_constraint`,
  `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunc_real_eq`
* `Papers.arxiv_2607_06536.ellipseOnCircle`, `Papers.arxiv_2607_06536.circleUnitTangent`,
  `Papers.arxiv_2607_06536.exists_energyPhaseConstraint_ellipseOnCircle_ne_zero`,
  `Papers.arxiv_2607_06536.exists_smooth_vectorField_energyPhaseHiddenFunc_drift_ne`

## Source correspondence

* Section 3.1 (semi-discrete functional and Taylor expansion,
  `diffeoequivariance_new.tex:625-662`):
  `semiDiscreteEnergyPhaseFunctional_eq_integral_frobenius`,
  `hasDerivAt_mvfderiv_of_isFreezingSolution`, `isLittleO_mvfderiv_apply_of_isFreezingSolution`,
  `isLittleO_mvfderiv_of_isFreezingSolution`.
* Section 3.2, Item (3) (Eqs. (3.9)–(3.11), `diffeoequivariance_new.tex:891-937`):
  `hasDerivAt_energyPhaseFunctional`, `energyPhaseFunctional_stationary_iff`,
  `energyPhaseConstraint_eq_zero_of_isLocalMin`, `hasDerivAt_energyPhaseConstraint`,
  `energyPhaseHiddenFunc_eq_zero_of_isFreezingSolution`,
  `energyPhaseConstraint_eq_initial_of_hidden`, `energyPhaseConstraint_real_eq`,
  `energyPhaseHiddenFunc_real_eq`, `energyPhaseHiddenFunc_real_eq_zero_iff_of_constraint`,
  `ellipseOnCircle`, `exists_energyPhaseConstraint_ellipseOnCircle_ne_zero`,
  `exists_smooth_vectorField_energyPhaseHiddenFunc_drift_ne`.
* Section 3.2, Item (4) (Eq. (3.12) and summary display, `diffeoequivariance_new.tex:938-965`):
  `semiDiscreteEnergyPhaseFunctional_add_smul`, `hasDerivAt_semiDiscreteEnergyPhaseFunctional`,
  `semiDiscreteEnergyPhaseFunctional_stationary_iff`,
  `semiDiscreteEnergyPhaseFunctional_le_of_eq_zero`, `semiDiscreteEnergyPhaseFunc_real_eq`.

## Formalization Notes

In `arXiv:2607.06536v1`, Section 3.2, Item (3), Eq. (3.11) (`diffeoequivariance_new.tex:924-930`)
writes Eq. (3.10) in zero-first-order-derivative form
$[\partial_x v^\top \partial_x v]\,\Delta_M \mu = a\,\mu + b$. Expanding Eq. (3.10)
on $M = \mathbb{R}$ (`energyPhaseHiddenFunc_real_eq`) exhibits the first-order drift term
$3\langle \partial_x v, \partial_x^2 v\rangle\,\partial_x \mu$, which vanishes when Eq. (3.9) holds
(`energyPhaseHiddenFunc_real_eq_zero_iff_of_constraint`), whereas
on $S^1$ for `ellipseOnCircle`, `exists_smooth_vectorField_energyPhaseHiddenFunc_drift_ne` proves
nonzero dependence on the first derivative of $\mu$. Likewise Eq. (3.12) carries
the first-order term $2\,\Delta t\,\langle \partial_x v, \partial_x^2 v\rangle\,\partial_x \mu$
(`semiDiscreteEnergyPhaseFunc_real_eq`).
-/

public section

namespace Papers.arxiv_2607_06536

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Laplacian Manifold Matrix Topology

noncomputable section

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiff_mvfderiv_proj [IsManifold I 1 M] {d : ℕ}
    {w : M → EuclideanSpace ℝ (Fin d)} {m n : ℕ∞ω}
    (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n w) {ξ : (x : M) → TangentSpace I x}
    (hξ : ContMDiff I I.tangent m (T% ξ)) (hmn : m + 1 ≤ n) (ℓ : Fin d) :
    ContMDiff I 𝓘(ℝ) m (fun y ↦ mvfderiv I (fun z ↦ w z ℓ) y (ξ y)) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).contMDiff_mvfderiv_apply hmn).comp hξ

private lemma contMDiff_semiDiscrete_base [IsManifold I 1 M] {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {w : M → EuclideanSpace ℝ (Fin d)} (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 w)
    (hFw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 (F w))
    {μ : (x : M) → TangentSpace I x} (hμ : ContMDiff I I.tangent 2 (T% μ)) (ℓ : Fin d) :
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ w y ℓ + dt * modifiedEvolutionOp I F w μ y ℓ) := by
  have hmvfℓ : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ mvfderiv I w y (μ y) ℓ) :=
    (contMDiff_mvfderiv_proj hw hμ (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3) ℓ).congr fun y ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).mvfderiv_comp_apply
        ((hw y).mdifferentiableAt (by simp)) (μ y)).symm
  have hmod : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ modifiedEvolutionOp I F w μ y ℓ) := by
    rw [show (fun y ↦ modifiedEvolutionOp I F w μ y ℓ) =
        (fun y ↦ F w y ℓ) + (fun y ↦ mvfderiv I w y (μ y) ℓ) from funext fun y ↦ by
      rw [modifiedEvolutionOp_apply, Pi.add_apply, PiLp.add_apply]]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hFw).add hmvfℓ
  exact (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).of_le
    (by norm_num : (2 : ℕ∞ω) ≤ 3)).add (contMDiff_const.mul hmod)

private lemma mvfderiv_eq_sum_smulRightL [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (L : TangentSpace I x →L[ℝ] V) :
    L = ∑ i, ContinuousLinearMap.smulRightL ℝ (TangentSpace I x) V (innerSL ℝ (b i)) (L (b i)) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [FunLike.coe_sum, Finset.sum_apply]; change L w = ∑ i, inner ℝ (b i) w • L (b i)
    simp_rw [← map_smul]; rw [← map_sum, b.sum_repr' w]

end Helpers

/-! ### 1. Energy-based phase condition, hidden constraint, and defect invariance -/

section EnergyPhase

section EnergyVariational

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma hasDerivAt_integral_norm_sq_mgradient_comp {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    {γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2)) (hγ0 : γ 0 = 1)
    {ν : (x : M) → TangentSpace I x}
    (hν : ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ τ x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (ν x))) :
    HasDerivAt (fun τ ↦ ∫ x, ‖mgradient I (fun y ↦ w (γ τ y)) x‖ ^ 2
        ∂TauCeti.riemannianVolume I M)
      (-2 * ∫ x, mvfderiv I w x (ν x) * laplaceBeltrami I w x
        ∂TauCeti.riemannianVolume I M) 0 := by
  let u : ℝ → M → ℝ := fun τ y ↦ w (γ τ y)
  let ut : ℝ → M → ℝ := fun τ y ↦ deriv (fun r ↦ u r y) τ
  have hu_s : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) := hw.comp hγ
  have hut_s := contMDiff_deriv_uncurry hu_s
  have hF_cont : Continuous (Function.uncurry fun τ x ↦ ‖mgradient I (u τ) x‖ ^ 2) := by
    simpa only [Function.uncurry_def, real_inner_self_eq_norm_sq] using
      continuous_inner_mgradient_uncurry (I := I) (hu_s.of_le (by simp)) (hu_s.of_le (by simp))
  have hF'_cont : Continuous (Function.uncurry fun τ x ↦
      2 * inner ℝ (mgradient I (ut τ) x) (mgradient I (u τ) x)) :=
    continuous_const.mul
      (continuous_inner_mgradient_uncurry (I := I) (hut_s.of_le (by simp)) (hu_s.of_le (by simp)))
  have hder := hasDerivAt_integral_of_cont (I := I) (M := M) hF_cont hF'_cont fun τ x ↦ by
    refine ((hasDerivAt_mgradient_uncurry (hu_s.of_le (by simp)) τ x).norm_sq).congr_deriv ?_
    simp only [real_inner_comm]; ring
  have hut0 : ut 0 = fun y ↦ mvfderiv I w y (ν y) := funext fun y ↦ by
    have hc := (TauCeti.Manifold.hasDerivAt_comp_curve ((hw (γ 0 y)).mdifferentiableAt (by simp))
      (hν y)).deriv
    have hgen : ∀ (z : M) (_ : z = y) (v : TangentSpace I y),
        deriv (fun r ↦ w (γ r y)) 0 = mvfderiv I w z v → ut 0 y = mvfderiv I w y v := by
      rintro z rfl v hzw; exact hzw
    exact hgen (γ 0 y) (by rw [hγ0, Diffeomorph.one_apply]) (ν y) hc
  have hgreen : ∫ x, ut 0 x * laplaceBeltrami I w x ∂TauCeti.riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I (ut 0) x) (mgradient I w x) ∂TauCeti.riemannianVolume I M := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, ut] using
      TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
        ((hut_s.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp))
        (HasCompactSupport.of_compactSpace (ut 0)) (hw.of_le (by simp))
  refine hder.congr_deriv ?_
  rw [show u 0 = w from funext fun y ↦ by simp only [u, hγ0, Diffeomorph.one_apply],
    integral_const_mul, ← neg_eq_iff_eq_neg.mpr hgreen, hut0]; ring

/-- First variation of `energyPhaseFunctional` along a smooth diffeomorphism path `γ` with
`γ 0 = 1`. -/
theorem hasDerivAt_energyPhaseFunctional {d : ℕ} {w : M → EuclideanSpace ℝ (Fin d)}
    (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ w) {γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2)) (hγ0 : γ 0 = 1)
    {ν : (x : M) → TangentSpace I x}
    (hν : ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ τ x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (ν x))) :
    HasDerivAt (fun τ ↦ energyPhaseFunctional I M w (γ τ))
      (-2 * ∫ x, energyPhaseConstraint I w (TotalSpace.mk' E x (ν x))
        ∂TauCeti.riemannianVolume I M) 0 := by
  rw [show (fun τ ↦ energyPhaseFunctional I M w (γ τ)) = fun τ ↦
      ∑ ℓ : Fin d, ∫ x, ‖mgradient I (fun y ↦ w (γ τ y) ℓ) x‖ ^ 2
        ∂TauCeti.riemannianVolume I M from funext fun τ ↦ by
    rw [energyPhaseFunctional_def, integral_finsetSum]
    exact fun ℓ _ ↦ integrable_cc (TauCeti.Manifold.continuous_norm_sq_mgradient
      (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp
        (hw.comp (γ τ).contMDiff)).of_le (by simp)))]
  refine (HasDerivAt.fun_sum fun (ℓ : Fin d) _ ↦ hasDerivAt_integral_norm_sq_mgradient_comp I M
    ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw) hγ hγ0 hν).congr_deriv ?_
  have hν_s : ContMDiff I I.tangent ∞ (T% ν) := by
    refine ((TauCeti.Manifold.contMDiff_mfderiv_apply_one_zero (m := ∞) hγ (by simp)).comp
      (contMDiff_const.prodMk contMDiff_id :
        ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x ↦ ((0 : ℝ), x))).congr fun x ↦ ?_
    have hx0 : γ 0 x = x := by rw [hγ0, Diffeomorph.one_apply]
    have heq := tangentSpaceCast_eq_of_eq hx0 _ (ν x) (DFunLike.congr_fun
      ((hasMFDerivAt_path_at (hγ.of_le (by simp)) 0 x).mfderiv.symm.trans (hν x).mfderiv) 1)
    have hmk : ∀ (y : M) (_ : y = x) (v : TangentSpace I y) (u : TangentSpace I x),
        tangentSpaceCast I y x v = u → TotalSpace.mk' E y v = TotalSpace.mk' E x u := by
      rintro y rfl v u rfl; rfl
    exact (hmk (γ 0 x) hx0 _ (ν x) heq).symm
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · simp only [energyPhaseConstraint_apply]; rfl
  · exact fun ℓ _ ↦ integrable_cc ((continuous_mvfderiv_sec
      (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      hν_s.continuous).mul (TauCeti.Manifold.continuous_laplaceBeltrami
        (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))))

/-- Stationarity of `τ ↦ ρ₃(w, γ(τ))` at `γ 0 = 1` over smooth paths `γ` is equivalent to
pointwise vanishing of `energyPhaseConstraint I w` on `TM`. -/
theorem energyPhaseFunctional_stationary_iff {d : ℕ} {w : M → EuclideanSpace ℝ (Fin d)}
    (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ w) :
    (∀ γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, γ 0 = 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2) →
      HasDerivAt (fun τ ↦ energyPhaseFunctional I M w (γ τ)) 0 0) ↔
      ∀ z : TangentBundle I M, energyPhaseConstraint I w z = 0 := by
  refine ⟨fun hstat ↦ ?_, fun hzero γ hγ0 hγs ↦ ?_⟩
  · have hcont : Continuous (energyPhaseConstraint I w) := by
      rw [show energyPhaseConstraint I w = fun z ↦ ∑ ℓ : Fin d,
          mvfderiv I (fun y ↦ w y ℓ) z.1 z.2 * laplaceBeltrami I (fun y ↦ w y ℓ) z.1 from
        funext (energyPhaseConstraint_def I w)]
      exact continuous_finsetSum _ fun ℓ _ ↦
        ((((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).of_le
            (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiff_mvfderiv_apply
            (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous.mul
          ((TauCeti.Manifold.continuous_laplaceBeltrami
            (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).of_le
              (by simp : (2 : ℕ∞ω) ≤ ∞))).comp (FiberBundle.continuous_proj E (TangentSpace I)))
    refine fundamental_lemma_calculus_of_variations_tangentBundle hcont (fun x X c ↦ by
        simp only [energyPhaseConstraint_apply, map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum])
      fun ν hν ↦ ?_
    obtain ⟨γ, hγ0, hγs, hγv⟩ := exists_diffeomorph_path_of_vectorField ν hν
    linarith [(hstat γ hγ0 hγs).unique (hasDerivAt_energyPhaseFunctional I M hw hγs hγ0 hγv)]
  · simpa only [hzero, integral_zero, mul_zero] using hasDerivAt_energyPhaseFunctional I M hw
      hγs hγ0 (hasMFDerivAt_path_zero (hγs.of_le (by simp)) hγ0)

/-- A local minimum of `γ ↦ ρ₃(w, γ)` at `γ = 1` along every smooth diffeomorphism path satisfies
`energyPhaseConstraint I w z = 0` on `TM`. -/
theorem energyPhaseConstraint_eq_zero_of_isLocalMin {d : ℕ} {w : M → EuclideanSpace ℝ (Fin d)}
    (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ w)
    (hmin : ∀ γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, γ 0 = 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2) →
      IsLocalMin (fun τ ↦ energyPhaseFunctional I M w (γ τ)) 0) :
    ∀ z : TangentBundle I M, energyPhaseConstraint I w z = 0 :=
  (energyPhaseFunctional_stationary_iff I M hw).1 fun γ hγ0 hγs ↦
    (hasDerivAt_energyPhaseFunctional I M hw hγs hγ0
      (hasMFDerivAt_path_zero (hγs.of_le (by simp)) hγ0)
      ).differentiableAt.hasDerivAt.congr_deriv (hmin γ hγ0 hγs).deriv_eq_zero

end EnergyVariational

section EnergyHidden

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Time derivative of `energyPhaseConstraint I (v s) z` along a jointly smooth solution of the
Freezing equation. -/
theorem hasDerivAt_energyPhaseConstraint {d : ℕ} {n : ℕ∞ω}
    {F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))}
    {v : ℝ → M → EuclideanSpace ℝ (Fin d)} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → EuclideanSpace ℝ (Fin d)} {S : Set ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (Function.uncurry v))
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S) (z : TangentBundle I M) :
    HasDerivAt (fun s ↦ energyPhaseConstraint I (v s) z)
      (energyPhaseHiddenFunc I F (v t) (μ t) z) t := by
  obtain ⟨_, _, hderiv⟩ := (isFreezingSolution_iff I).mp hsol
  simp_rw [energyPhaseConstraint_def, energyPhaseHiddenFunc_def]
  refine HasDerivAt.fun_sum fun ℓ _ ↦ ?_
  let u : ℝ → M → ℝ := fun s y ↦ v s y ℓ
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) :=
    (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hv
  have hdt : (fun y ↦ deriv (fun s ↦ u s y) t) =
      fun y ↦ modifiedEvolutionOp I F (v t) (μ t) y ℓ := funext fun y ↦ by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).hasFDerivAt.comp_hasDerivAt t (hderiv t ht y).1
    rw [← modifiedEvolutionOp_apply I F (v t) (μ t) y] at hcomp; exact hcomp.deriv
  have h1 := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
    ((hu (t, z.1)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp)) z.2
  have h2 := hasDerivAt_laplaceBeltrami_uncurry hu t z.1
  rw [hdt] at h1 h2; exact h1.mul h2

/-- Hidden index-$2$ energy-based phase constraint obtained by differentiating
`energyPhaseConstraint I (v t) z = 0` along a jointly smooth `IsFreezingSolution`. -/
theorem energyPhaseHiddenFunc_eq_zero_of_isFreezingSolution {d : ℕ} {n : ℕ∞ω}
    {F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))}
    {v : ℝ → M → EuclideanSpace ℝ (Fin d)} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → EuclideanSpace ℝ (Fin d)} {S : Set ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (Function.uncurry v))
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S)
    (ht_u : UniqueDiffWithinAt ℝ S t) {z : TangentBundle I M}
    (hconst : ∀ s ∈ S, energyPhaseConstraint I (v s) z = 0) :
    energyPhaseHiddenFunc I F (v t) (μ t) z = 0 := by
  have hder := (hasDerivAt_energyPhaseConstraint I hv hsol ht z).hasDerivWithinAt (s := S)
  have h0 : HasDerivWithinAt (fun s ↦ energyPhaseConstraint I (v s) z) 0 S t :=
    (hasDerivWithinAt_const t S (0 : ℝ)).congr (fun s hs ↦ hconst s hs) (hconst t ht)
  exact (hder.derivWithin ht_u).symm.trans (h0.derivWithin ht_u)

/-- Invariance of the energy-phase algebraic defect on any convex time set `S ∋ 0` along a jointly
smooth `IsFreezingSolution` satisfying `energyPhaseHiddenFunc = 0`. -/
theorem energyPhaseConstraint_eq_initial_of_hidden {d : ℕ} {n : ℕ∞ω}
    {F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))}
    {v : ℝ → M → EuclideanSpace ℝ (Fin d)} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → EuclideanSpace ℝ (Fin d)} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (Function.uncurry v))
    (hsol : IsFreezingSolution I F v g μ u₀ S) {z : TangentBundle I M}
    (hhidden : ∀ t ∈ S, energyPhaseHiddenFunc I F (v t) (μ t) z = 0) :
    ∀ t ∈ S, energyPhaseConstraint I (v t) z = energyPhaseConstraint I u₀ z := fun t ht ↦ by
  have hder : ∀ s ∈ S, HasDerivAt (fun r ↦ energyPhaseConstraint I (v r) z) 0 s :=
    fun s hs ↦ by simpa only [hhidden s hs] using hasDerivAt_energyPhaseConstraint I hv hsol hs z
  rw [eq_zero_val_of_hasDerivAt_zero_on_convex hS h0 hder ht,
    ((isFreezingSolution_iff I).mp hsol).1]

end EnergyHidden

end EnergyPhase

/-! ### 2. Semi-discrete energy-based phase condition and Taylor justification -/

section SemiDiscreteEnergyPhase

/-- Integrated Frobenius norm representation of `semiDiscreteEnergyPhaseFunctional`. -/
theorem semiDiscreteEnergyPhaseFunctional_eq_integral_frobenius
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {w : M → EuclideanSpace ℝ (Fin d)} (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 w)
    (hFw : MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (F w))
    {ν : (x : M) → TangentSpace I x} (hν : ContMDiff I I.tangent 1 (T% ν))
    {ι : Type*} [Fintype ι] (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    semiDiscreteEnergyPhaseFunctional I M F dt w ν =
      ∫ x, ∑ i, ‖mvfderiv I w x (b x i) +
        dt • mvfderiv I (modifiedEvolutionOp I F w ν) x (b x i)‖ ^ 2
          ∂TauCeti.riemannianVolume I M := by
  have hw_md := (hw.of_le one_le_two).mdifferentiable one_ne_zero
  have hmvf_md := ((hw.contMDiff_mvfderiv_apply (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).comp
    hν).mdifferentiable one_ne_zero
  have hmod_md : MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (modifiedEvolutionOp I F w ν) := by
    rw [modifiedEvolutionOp_def]; exact fun x ↦ (hFw x).add (hmvf_md x)
  let u : M → EuclideanSpace ℝ (Fin d) := w + dt • modifiedEvolutionOp I F w ν
  have hu_md : MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) u :=
    fun x ↦ (hw_md x).add ((hmod_md x).const_smul dt)
  rw [semiDiscreteEnergyPhaseFunctional_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hcoord (ℓ : Fin d) :
      (fun y ↦ w y ℓ + dt * (F w y ℓ + mvfderiv I w y (ν y) ℓ)) = fun y ↦ u y ℓ := by
    ext y; simp only [u, modifiedEvolutionOp_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  simp_rw [hcoord, (sum_norm_sq_mvfderiv_eq_sum_norm_sq_mgradient (hu_md x) (b x)).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [u]
  rw [mvfderiv_add (hw_md x) ((hmod_md x).const_smul dt), TauCeti.mvfderiv_const_smul_field,
    add_apply, smul_apply]

section SemiDiscreteVariational

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Quadratic expansion of `semiDiscreteEnergyPhaseFunctional` along `μ + τ • ν`. -/
theorem semiDiscreteEnergyPhaseFunctional_add_smul {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {w : M → EuclideanSpace ℝ (Fin d)} (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 w)
    (hFw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 (F w))
    {μ ν : (x : M) → TangentSpace I x} (hμ : ContMDiff I I.tangent 2 (T% μ))
    (hν : ContMDiff I I.tangent 1 (T% ν)) (τ : ℝ) :
    semiDiscreteEnergyPhaseFunctional I M F dt w (fun x ↦ μ x + τ • ν x) =
      semiDiscreteEnergyPhaseFunctional I M F dt w μ +
        τ * (-2 * dt * ∫ x, semiDiscreteEnergyPhaseFunc I F dt w μ (TotalSpace.mk' E x (ν x))
          ∂TauCeti.riemannianVolume I M) +
        τ ^ 2 * (dt ^ 2 * ∫ x, ∑ ℓ : Fin d,
          ‖mgradient I (fun y ↦ mvfderiv I (fun z ↦ w z ℓ) y (ν y)) x‖ ^ 2
            ∂TauCeti.riemannianVolume I M) := by
  let vol := TauCeti.riemannianVolume I M
  let f : Fin d → M → ℝ := fun ℓ y ↦ w y ℓ + dt * modifiedEvolutionOp I F w μ y ℓ
  let g : Fin d → M → ℝ := fun ℓ y ↦ mvfderiv I (fun z ↦ w z ℓ) y (ν y)
  let hτ : Fin d → M → ℝ := fun ℓ y ↦ w y ℓ + dt * (F w y ℓ + mvfderiv I w y (μ y + τ • ν y) ℓ)
  have hf_c2 := contMDiff_semiDiscrete_base F dt hw hFw hμ
  have hg_c1 :=
    contMDiff_mvfderiv_proj (hw.of_le (by norm_num)) hν (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hpt (ℓ : Fin d) : hτ ℓ = f ℓ + (τ * dt) • g ℓ := funext fun y ↦ by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).mvfderiv_comp_apply
      ((hw y).mdifferentiableAt (by simp)) (ν y)
    simp only [hτ, f, g, modifiedEvolutionOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]
    change w y ℓ + dt * (F w y ℓ + (mvfderiv I w y (μ y) ℓ + τ * mvfderiv I w y (ν y) ℓ)) =
      w y ℓ + dt * (F w y ℓ + mvfderiv I w y (μ y) ℓ) +
        τ * dt * mvfderiv I ((EuclideanSpace.proj (𝕜 := ℝ) ℓ) ∘ w) y (ν y)
    rw [hproj]; simp only [EuclideanSpace.coe_proj]; ring
  have hint_f (ℓ : Fin d) := integrable_cc (I := I) (M := M)
    (TauCeti.Manifold.continuous_norm_sq_mgradient ((hf_c2 ℓ).of_le one_le_two))
  have hint_g (ℓ : Fin d) :=
    integrable_cc (I := I) (M := M) (TauCeti.Manifold.continuous_norm_sq_mgradient (hg_c1 ℓ))
  have hint_p (ℓ : Fin d) : Integrable (fun x ↦ g ℓ x * laplaceBeltrami I (f ℓ) x) vol :=
    integrable_cc ((hg_c1 ℓ).continuous.mul (TauCeti.Manifold.continuous_laplaceBeltrami (hf_c2 ℓ)))
  have hint_tau (ℓ : Fin d) : Integrable (fun x ↦ ‖mgradient I (hτ ℓ) x‖ ^ 2) vol := by
    rw [hpt ℓ]
    exact integrable_cc (TauCeti.Manifold.continuous_norm_sq_mgradient
      (((hf_c2 ℓ).of_le one_le_two).add ((contMDiff_const (c := τ * dt)).mul (hg_c1 ℓ))))
  have hterm (ℓ : Fin d) : (∫ x, ‖mgradient I (hτ ℓ) x‖ ^ 2 ∂vol) =
      (∫ x, ‖mgradient I (f ℓ) x‖ ^ 2 ∂vol) +
        τ * (-2 * dt * ∫ x, g ℓ x * laplaceBeltrami I (f ℓ) x ∂vol) +
        τ ^ 2 * (dt ^ 2 * ∫ x, ‖mgradient I (g ℓ) x‖ ^ 2 ∂vol) := by
    rw [hpt ℓ]
    have h2 := integrable_cc (I := I) (M := M)
      (TauCeti.Manifold.continuous_inner_mgradient (hg_c1 ℓ) ((hf_c2 ℓ).of_le one_le_two))
    have hadd1 := integral_add ((hint_f ℓ).add (h2.const_mul (2 * (τ * dt))))
      ((hint_g ℓ).const_mul ((τ * dt) ^ 2))
    have hadd2 := integral_add (hint_f ℓ) (h2.const_mul (2 * (τ * dt)))
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
    have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami (I := I)
      (hg_c1 ℓ) (HasCompactSupport.of_compactSpace (g ℓ)) (hf_c2 ℓ)
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      TauCeti.Manifold.norm_sq_mgradient_add_smul
        (((hf_c2 ℓ).of_le one_le_two).mdifferentiable one_ne_zero)
        ((hg_c1 ℓ).mdifferentiable one_ne_zero) (τ * dt) x),
      hadd1, hadd2, ← neg_eq_iff_eq_neg.mpr hgreen]
    ring
  have hbase_eq (ℓ : Fin d) : (fun y ↦ w y ℓ + dt * (F w y ℓ + mvfderiv I w y (μ y) ℓ)) = f ℓ :=
    funext fun y ↦ by simp only [f, modifiedEvolutionOp_apply, PiLp.add_apply]
  rw [semiDiscreteEnergyPhaseFunctional_def, semiDiscreteEnergyPhaseFunctional_def,
    integral_finsetSum _ fun ℓ _ ↦ hint_tau ℓ]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun ℓ _ ↦ hint_f ℓ, ← integral_finsetSum _ fun ℓ _ ↦ hint_p ℓ,
    ← integral_finsetSum _ fun ℓ _ ↦ hint_g ℓ]
  simp_rw [semiDiscreteEnergyPhaseFunc_apply, hbase_eq]; rfl

/-- First variation of `semiDiscreteEnergyPhaseFunctional` along `μ + τ • ν` at `τ = 0`. -/
theorem hasDerivAt_semiDiscreteEnergyPhaseFunctional {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {w : M → EuclideanSpace ℝ (Fin d)} (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 w)
    (hFw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 (F w))
    {μ ν : (x : M) → TangentSpace I x} (hμ : ContMDiff I I.tangent 2 (T% μ))
    (hν : ContMDiff I I.tangent 1 (T% ν)) :
    HasDerivAt (fun τ : ℝ ↦ semiDiscreteEnergyPhaseFunctional I M F dt w (fun x ↦ μ x + τ • ν x))
      (-2 * dt * ∫ x, semiDiscreteEnergyPhaseFunc I F dt w μ (TotalSpace.mk' E x (ν x))
        ∂TauCeti.riemannianVolume I M) 0 := by
  rw [show (fun τ : ℝ ↦
        semiDiscreteEnergyPhaseFunctional I M F dt w (fun x ↦ μ x + τ • ν x)) = _ from
      funext (semiDiscreteEnergyPhaseFunctional_add_smul I M F dt hw hFw hμ hν)]
  exact hasDerivAt_quad _ _ _

/-- For `dt ≠ 0`, stationarity of `τ ↦ ρ₄(w, μ + τ ν)` at `τ = 0` over smooth vector fields `ν`
is equivalent to pointwise vanishing of `semiDiscreteEnergyPhaseFunc I F dt w μ` on `TM`. -/
theorem semiDiscreteEnergyPhaseFunctional_stationary_iff {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))) {dt : ℝ}
    (hdt : dt ≠ 0) {w : M → EuclideanSpace ℝ (Fin d)}
    (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 w)
    (hFw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 (F w))
    {μ : (x : M) → TangentSpace I x} (hμ : ContMDiff I I.tangent 2 (T% μ)) :
    (∀ ν : (x : M) → TangentSpace I x, CMDiff ∞ (T% ν) →
      HasDerivAt (fun τ : ℝ ↦
        semiDiscreteEnergyPhaseFunctional I M F dt w (fun x ↦ μ x + τ • ν x)) 0 0) ↔
      ∀ z : TangentBundle I M, semiDiscreteEnergyPhaseFunc I F dt w μ z = 0 := by
  refine ⟨fun hstat ↦ ?_, fun hzero ν hν ↦ ?_⟩
  · have hcont : Continuous (semiDiscreteEnergyPhaseFunc I F dt w μ) := by
      rw [show semiDiscreteEnergyPhaseFunc I F dt w μ = fun z ↦ ∑ ℓ : Fin d,
          mvfderiv I (fun y ↦ w y ℓ) z.1 z.2 *
            laplaceBeltrami I (fun y ↦ w y ℓ + dt * modifiedEvolutionOp I F w μ y ℓ) z.1 from
        funext (semiDiscreteEnergyPhaseFunc_def I F dt w μ)]
      exact continuous_finsetSum _ fun ℓ _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).contMDiff.comp hw).of_le
            (by norm_num : (1 : ℕ∞ω) ≤ 3) |>.contMDiff_mvfderiv_apply
            (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous.mul
          ((TauCeti.Manifold.continuous_laplaceBeltrami
            (contMDiff_semiDiscrete_base F dt hw hFw hμ ℓ)).comp
            (FiberBundle.continuous_proj E (TangentSpace I)))
    refine fundamental_lemma_calculus_of_variations_tangentBundle hcont (fun x X c ↦ by
        simp only [semiDiscreteEnergyPhaseFunc_apply, map_smul, smul_eq_mul, mul_assoc,
          Finset.mul_sum]) fun ν hν ↦ ?_
    exact (mul_eq_zero.mp ((hstat ν hν).unique
      (hasDerivAt_semiDiscreteEnergyPhaseFunctional I M F dt hw hFw hμ
        (hν.of_le (by simp)))).symm).resolve_left (mul_ne_zero (by norm_num) hdt)
  · simpa only [hzero, integral_zero, mul_zero] using
      hasDerivAt_semiDiscreteEnergyPhaseFunctional I M F dt hw hFw hμ (hν.of_le (by simp))

/-- Global minimality of `semiDiscreteEnergyPhaseFunctional` over `C¹` vector fields when
`semiDiscreteEnergyPhaseFunc I F dt w μ` vanishes on `TM`. -/
theorem semiDiscreteEnergyPhaseFunctional_le_of_eq_zero {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {w : M → EuclideanSpace ℝ (Fin d)} (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 w)
    (hFw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 (F w))
    {μ ν : (x : M) → TangentSpace I x} (hμ : ContMDiff I I.tangent 2 (T% μ))
    (hν : ContMDiff I I.tangent 1 (T% ν))
    (hcond : ∀ z : TangentBundle I M, semiDiscreteEnergyPhaseFunc I F dt w μ z = 0) :
    semiDiscreteEnergyPhaseFunctional I M F dt w μ ≤
      semiDiscreteEnergyPhaseFunctional I M F dt w ν := by
  have hquad := semiDiscreteEnergyPhaseFunctional_add_smul I M F dt hw hFw hμ
    (show ContMDiff I I.tangent 1 (T% (fun x ↦ ν x - μ x)) from
      hν.sub_section (hμ.of_le one_le_two)) 1
  rw [show (fun x ↦ μ x + (1 : ℝ) • (ν x - μ x)) = ν from
    funext fun x ↦ by simp only [one_smul, add_sub_cancel], one_mul, one_pow, one_mul] at hquad
  simp only [hcond, integral_zero, mul_zero, add_zero] at hquad
  have hnn : 0 ≤ ∫ x, ∑ ℓ : Fin d,
      ‖mgradient I (fun y ↦ mvfderiv I (fun z ↦ w z ℓ) y (ν y - μ y)) x‖ ^ 2
        ∂TauCeti.riemannianVolume I M :=
    integral_nonneg fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [mul_nonneg (sq_nonneg dt) hnn]

end SemiDiscreteVariational

end SemiDiscreteEnergyPhase

section TaylorMotivation

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞ω} {F : (M → V) → (M → V)}
  {v : ℝ → M → V} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M} {μ : ℝ → (x : M) → TangentSpace I x}
  {u₀ : M → V} {S : Set ℝ}

/-- Time derivative of `s ↦ ∂ₓ v(s, x)` along a jointly `C²` Freezing solution. -/
theorem hasDerivAt_mvfderiv_of_isFreezingSolution [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 2 (Function.uncurry v))
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S) (x : M) :
    HasDerivAt (fun s ↦ mvfderiv I (v s) x)
      (mvfderiv I (modifiedEvolutionOp I F (v t) (μ t)) x) t := by
  obtain ⟨_, _, hderiv⟩ := (isFreezingSolution_iff I).mp hsol
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let T := fun i ↦ ContinuousLinearMap.smulRightL ℝ (TangentSpace I x) V (innerSL ℝ (b i))
  have hdt : (fun y ↦ deriv (fun r ↦ v r y) t) = modifiedEvolutionOp I F (v t) (μ t) :=
    funext fun y ↦ by rw [modifiedEvolutionOp_apply]; exact (hderiv t ht y).1.deriv
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  rw [show (fun p : ℝ × ℝ ↦ mvfderiv I (v p.1) x - mvfderiv I (v p.2) x -
        (ContinuousLinearMap.toSpanSingleton ℝ
          (mvfderiv I (modifiedEvolutionOp I F (v t) (μ t)) x)) (p.1 - p.2)) =
      fun p ↦ ∑ i, T i (mvfderiv I (v p.1) x (b i) - mvfderiv I (v p.2) x (b i) -
        (p.1 - p.2) • mvfderiv I (modifiedEvolutionOp I F (v t) (μ t)) x (b i)) from
    funext fun p ↦ by
      conv_lhs =>
        rw [mvfderiv_eq_sum_smulRightL b (mvfderiv I (v p.1) x),
          mvfderiv_eq_sum_smulRightL b (mvfderiv I (v p.2) x),
          mvfderiv_eq_sum_smulRightL b (mvfderiv I (modifiedEvolutionOp I F (v t) (μ t)) x)]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, map_sub, map_smul, Finset.smul_sum,
        ← Finset.sum_sub_distrib, T, sub_smul]]
  refine Asymptotics.IsLittleOTVS.fun_sum fun i _ ↦ ?_
  have h1 := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
    ((hv (t, x)).of_le (by rw [minSmoothness_of_isRCLikeNormedField])) (b i)
  rw [hdt] at h1
  exact (T i).isBigOTVS_comp.trans_isLittleOTVS h1.hasFDerivAtFilter.isLittleOTVS

/-- Directional first-order Taylor expansion of `∂ₓ v(t + Δt, x) X` along a jointly `C²`
Freezing solution. -/
theorem isLittleO_mvfderiv_apply_of_isFreezingSolution
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 2 (Function.uncurry v))
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S)
    (x : M) (X : TangentSpace I x) :
    (fun dt : ℝ ↦ mvfderiv I (v (t + dt)) x X -
        (mvfderiv I (v t) x X + dt • mvfderiv I (modifiedEvolutionOp I F (v t) (μ t)) x X))
      =o[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
  obtain ⟨_, _, hderiv⟩ := (isFreezingSolution_iff I).mp hsol
  have hder := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
    ((hv (t, x)).of_le (by rw [minSmoothness_of_isRCLikeNormedField])) X
  rw [show (fun y ↦ deriv (fun r ↦ v r y) t) = modifiedEvolutionOp I F (v t) (μ t) from
    funext fun y ↦ by rw [modifiedEvolutionOp_apply]; exact (hderiv t ht y).1.deriv] at hder
  have hshift := hder.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t) (add_zero t).symm
  simp only [Function.comp_def, id_eq, one_smul] at hshift
  simpa only [add_zero, sub_zero, sub_add_eq_sub_sub] using hshift.isLittleO

/-- Operator-norm first-order Taylor justification of `semiDiscreteEnergyPhaseFunctional` along a
jointly `C²` Freezing solution. -/
theorem isLittleO_mvfderiv_of_isFreezingSolution [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 2 (Function.uncurry v))
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S) (x : M) :
    (fun dt : ℝ ↦ mvfderiv I (v (t + dt)) x -
        (mvfderiv I (v t) x + dt • mvfderiv I (modifiedEvolutionOp I F (v t) (μ t)) x))
      =o[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
  have hshift := (hasDerivAt_mvfderiv_of_isFreezingSolution I hv hsol ht x).isLittleO.comp_tendsto
    ((continuous_const_add t).continuousAt.tendsto.mono_right (by simp) :
      Filter.Tendsto (fun dt : ℝ ↦ t + dt) (𝓝 (0 : ℝ)) (𝓝 t))
  simpa only [Function.comp_def, add_sub_cancel_left,
    ContinuousLinearMap.toSpanSingleton_apply, sub_add_eq_sub_sub] using hshift

end TaylorMotivation

/-! ### 3. One-dimensional second-order elliptic expansions -/

section OneDimEllipticStructure

private lemma mvfderiv_real_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) (x : ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ) f x ξ = NormedSpace.fromTangentSpace x ξ • deriv f x := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  let c : ℝ := NormedSpace.fromTangentSpace x ξ
  change fderiv ℝ f x c = c • deriv f x
  conv_lhs => rw [show c = c • (1 : ℝ) by simp]
  rw [map_smul, fderiv_apply_one_eq_deriv]

private lemma laplaceBeltrami_real_eq_deriv_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    laplaceBeltrami 𝓘(ℝ, ℝ) φ x = deriv (deriv φ) x := by
  rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian hφ x]
  let b : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.singleton (Fin 1) ℝ
  have hdiff := (hφ.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Finset.univ_unique,
    Finset.sum_singleton, show b default = (1 : ℝ) from OrthonormalBasis.singleton_apply default]
  simp only [fderiv_apply_one_eq_deriv]

private lemma deriv_proj_eq {d : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw : Differentiable ℝ w)
    (ℓ : Fin d) : deriv (fun y ↦ w y ℓ) = fun y ↦ deriv w y ℓ :=
  funext fun y ↦ ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).hasFDerivAt.comp_hasDerivAt y
    (hw y).hasDerivAt).deriv

private lemma deriv_deriv_add_mul {a b c : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hc : ContDiff ℝ 2 c) :
    ContDiff ℝ 2 (fun y ↦ a y + b y * c y) ∧
      (∀ x, deriv (fun y ↦ a y + b y * c y) x = deriv a x + deriv b x * c x + b x * deriv c x) ∧
      ∀ x, deriv (deriv (fun y ↦ a y + b y * c y)) x =
        deriv (deriv a) x + deriv (deriv b) x * c x +
          2 * deriv b x * deriv c x + b x * deriv (deriv c) x := by
  have hd1 : deriv (fun y ↦ a y + b y * c y) =
      fun y ↦ deriv a y + (deriv b y * c y + b y * deriv c y) := funext fun y ↦
    ((ha.differentiable (by decide) y).hasDerivAt.fun_add
      ((hb.differentiable (by decide) y).hasDerivAt.fun_mul
        (hc.differentiable (by decide) y).hasDerivAt)).deriv
  refine ⟨ha.add (hb.mul hc), fun x ↦ by rw [congr_fun hd1 x]; ring, fun x ↦ ?_⟩
  rw [hd1, ((ha.differentiable_deriv_two x).hasDerivAt.fun_add
    (((hb.differentiable_deriv_two x).hasDerivAt.fun_mul
      (hc.differentiable (by decide) x).hasDerivAt).fun_add
      ((hb.differentiable (by decide) x).hasDerivAt.fun_mul
        (hc.differentiable_deriv_two x).hasDerivAt))).deriv]
  ring

private lemma modifiedEvolutionOp_real_coord {d : ℕ}
    (F : (ℝ → EuclideanSpace ℝ (Fin d)) → (ℝ → EuclideanSpace ℝ (Fin d)))
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 3 v) (hFv : ContDiff ℝ 2 (F v))
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ 2 μ) (ℓ : Fin d) :
    let μT : (y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (μ y)
    ContDiff ℝ 2 (fun y ↦ modifiedEvolutionOp 𝓘(ℝ, ℝ) F v μT y ℓ) ∧
      (∀ x, deriv (fun y ↦ modifiedEvolutionOp 𝓘(ℝ, ℝ) F v μT y ℓ) x =
        deriv (F v) x ℓ + deriv μ x * deriv v x ℓ + μ x * deriv (deriv v) x ℓ) ∧
      ∀ x, deriv (deriv (fun y ↦ modifiedEvolutionOp 𝓘(ℝ, ℝ) F v μT y ℓ)) x =
        deriv (deriv (F v)) x ℓ + deriv (deriv μ) x * deriv v x ℓ +
          2 * deriv μ x * deriv (deriv v) x ℓ + μ x * deriv (deriv (deriv v)) x ℓ := by
  let vℓ : ℝ → ℝ := fun y ↦ v y ℓ
  let fℓ : ℝ → ℝ := fun y ↦ F v y ℓ
  have hv_c2 : ContDiff ℝ 2 (deriv v) := (show ContDiff ℝ ((2 : ℕ) + 1) v from hv).deriv'
  have hvℓ_c3 : ContDiff ℝ ((2 : ℕ) + 1) vℓ := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff.comp hv
  have hfℓ_c2 : ContDiff ℝ 2 fℓ := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff.comp hFv
  have hvℓ' := deriv_proj_eq (hv.differentiable (by decide)) ℓ
  have hvℓ'' : deriv (deriv vℓ) = fun y ↦ deriv (deriv v) y ℓ := by
    rw [hvℓ']; exact deriv_proj_eq (hv_c2.differentiable (by decide)) ℓ
  have hvℓ''' : deriv (deriv (deriv vℓ)) = fun y ↦ deriv (deriv (deriv v)) y ℓ := by
    rw [hvℓ'']; exact deriv_proj_eq hv_c2.differentiable_deriv_two ℓ
  have hfℓ' := deriv_proj_eq (hFv.differentiable (by decide)) ℓ
  have hfℓ'' : deriv (deriv fℓ) = fun y ↦ deriv (deriv (F v)) y ℓ := by
    rw [hfℓ']; exact deriv_proj_eq hFv.differentiable_deriv_two ℓ
  have hmod : (fun y ↦ modifiedEvolutionOp 𝓘(ℝ, ℝ) F v
      (fun z ↦ (NormedSpace.fromTangentSpace z).symm (μ z)) y ℓ) =
      fun y ↦ fℓ y + μ y * deriv vℓ y := funext fun y ↦ by
    rw [modifiedEvolutionOp_apply, mvfderiv_real_apply, ContinuousLinearEquiv.apply_symm_apply,
      hvℓ']; simp [fℓ, PiLp.add_apply, PiLp.smul_apply]
  obtain ⟨hc2, hd1, hd2⟩ := deriv_deriv_add_mul hfℓ_c2 hμ hvℓ_c3.deriv'
  dsimp only; rw [hmod]
  exact ⟨hc2, fun x ↦ by rw [hd1 x, hfℓ', hvℓ'', hvℓ'],
    fun x ↦ by rw [hd2 x, hfℓ'', hvℓ''', hvℓ'', hvℓ']⟩

/-- On $M = \mathbb{R}$, the energy-based algebraic phase constraint at unit tangent vector $1$
equals $\langle v'(x), v''(x) \rangle$. -/
theorem energyPhaseConstraint_real_eq {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 2 v) (x : ℝ) :
    energyPhaseConstraint 𝓘(ℝ, ℝ) v (TotalSpace.mk' ℝ x (1 : TangentSpace 𝓘(ℝ, ℝ) x)) =
      inner ℝ (deriv v x) (deriv (deriv v) x) := by
  rw [energyPhaseConstraint_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hc2 : ContDiff ℝ 2 (fun y ↦ v y ℓ) := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff.comp hv
  rw [mvfderiv_real_apply, show NormedSpace.fromTangentSpace x
      (1 : TangentSpace 𝓘(ℝ, ℝ) x) = 1 from rfl, one_smul, laplaceBeltrami_real_eq_deriv_deriv hc2,
    deriv_proj_eq (hv.differentiable (by decide)) ℓ, deriv_proj_eq hv.differentiable_deriv_two ℓ]
  simp [mul_comm]

/-- Exact one-dimensional second-order differential operator expansion of `energyPhaseHiddenFunc`,
exhibiting the principal elliptic term $\|v'(x)\|^2 \mu''(x)$ and first-order drift
$3 \langle v'(x), v''(x) \rangle \mu'(x)$. -/
theorem energyPhaseHiddenFunc_real_eq {d : ℕ}
    (F : (ℝ → EuclideanSpace ℝ (Fin d)) → (ℝ → EuclideanSpace ℝ (Fin d)))
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 3 v) (hFv : ContDiff ℝ 2 (F v))
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ 2 μ) (x : ℝ) :
    energyPhaseHiddenFunc 𝓘(ℝ, ℝ) F v (fun y ↦ (NormedSpace.fromTangentSpace y).symm (μ y))
        (TotalSpace.mk' ℝ x (1 : TangentSpace 𝓘(ℝ, ℝ) x)) =
      ‖deriv v x‖ ^ 2 * deriv (deriv μ) x +
        3 * inner ℝ (deriv v x) (deriv (deriv v) x) * deriv μ x +
        (inner ℝ (deriv v x) (deriv (deriv (deriv v)) x) + ‖deriv (deriv v) x‖ ^ 2) * μ x +
        (inner ℝ (deriv (F v) x) (deriv (deriv v) x) +
          inner ℝ (deriv v x) (deriv (deriv (F v)) x)) := by
  let μT : (y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (μ y)
  have hv_d1 := hv.differentiable (by decide)
  have hv_d2 := (hv.of_le (by decide)).differentiable_deriv_two
  rw [energyPhaseHiddenFunc_apply]
  have hterm (ℓ : Fin d) :
      mvfderiv 𝓘(ℝ, ℝ) (fun y ↦ modifiedEvolutionOp 𝓘(ℝ, ℝ) F v μT y ℓ) x 1 *
          laplaceBeltrami 𝓘(ℝ, ℝ) (fun y ↦ v y ℓ) x +
        mvfderiv 𝓘(ℝ, ℝ) (fun y ↦ v y ℓ) x 1 *
          laplaceBeltrami 𝓘(ℝ, ℝ) (fun y ↦ modifiedEvolutionOp 𝓘(ℝ, ℝ) F v μT y ℓ) x =
      (deriv v x ℓ) ^ 2 * deriv (deriv μ) x +
        3 * (deriv (deriv v) x ℓ * deriv v x ℓ) * deriv μ x +
        (deriv (deriv (deriv v)) x ℓ * deriv v x ℓ + (deriv (deriv v) x ℓ) ^ 2) * μ x +
        (deriv (deriv v) x ℓ * deriv (F v) x ℓ + deriv (deriv (F v)) x ℓ * deriv v x ℓ) := by
    obtain ⟨hm_c2, hm_d1, hm_d2⟩ := modifiedEvolutionOp_real_coord F hv hFv hμ ℓ
    have hvℓ_c2 : ContDiff ℝ 2 (fun y ↦ v y ℓ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff.comp (hv.of_le (by decide))
    rw [mvfderiv_real_apply, mvfderiv_real_apply,
      show NormedSpace.fromTangentSpace x (1 : TangentSpace 𝓘(ℝ, ℝ) x) = 1 from rfl,
      one_smul, one_smul, laplaceBeltrami_real_eq_deriv_deriv hvℓ_c2 x,
      laplaceBeltrami_real_eq_deriv_deriv hm_c2 x, hm_d1 x, hm_d2 x,
      deriv_proj_eq hv_d1 ℓ, deriv_proj_eq hv_d2 ℓ]; ring
  dsimp only [μT] at hterm
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]

/-- When the energy-based algebraic constraint holds at $x \in \mathbb{R}$, the first-order drift
term vanishes and `energyPhaseHiddenFunc = 0` reduces to zero-first-order-term form. -/
theorem energyPhaseHiddenFunc_real_eq_zero_iff_of_constraint {d : ℕ}
    (F : (ℝ → EuclideanSpace ℝ (Fin d)) → (ℝ → EuclideanSpace ℝ (Fin d)))
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 3 v) (hFv : ContDiff ℝ 2 (F v))
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ 2 μ) {x : ℝ}
    (hconst : energyPhaseConstraint 𝓘(ℝ, ℝ) v
      (TotalSpace.mk' ℝ x (1 : TangentSpace 𝓘(ℝ, ℝ) x)) = 0) :
    energyPhaseHiddenFunc 𝓘(ℝ, ℝ) F v (fun y ↦ (NormedSpace.fromTangentSpace y).symm (μ y))
        (TotalSpace.mk' ℝ x (1 : TangentSpace 𝓘(ℝ, ℝ) x)) = 0 ↔
      ‖deriv v x‖ ^ 2 * deriv (deriv μ) x =
        -(inner ℝ (deriv v x) (deriv (deriv (deriv v)) x) + ‖deriv (deriv v) x‖ ^ 2) * μ x -
          (inner ℝ (deriv (F v) x) (deriv (deriv v) x) +
            inner ℝ (deriv v x) (deriv (deriv (F v)) x)) := by
  rw [energyPhaseConstraint_real_eq (hv.of_le (by decide)) x] at hconst
  rw [energyPhaseHiddenFunc_real_eq F hv hFv hμ x, hconst]
  constructor <;> intro h <;> linarith

/-- Exact one-dimensional second-order differential operator expansion of
`semiDiscreteEnergyPhaseFunc`. -/
theorem semiDiscreteEnergyPhaseFunc_real_eq {d : ℕ}
    (F : (ℝ → EuclideanSpace ℝ (Fin d)) → (ℝ → EuclideanSpace ℝ (Fin d))) (dt : ℝ)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : ContDiff ℝ 3 v) (hFv : ContDiff ℝ 2 (F v))
    {μ : ℝ → ℝ} (hμ : ContDiff ℝ 2 μ) (x : ℝ) :
    semiDiscreteEnergyPhaseFunc 𝓘(ℝ, ℝ) F dt v
        (fun y ↦ (NormedSpace.fromTangentSpace y).symm (μ y))
        (TotalSpace.mk' ℝ x (1 : TangentSpace 𝓘(ℝ, ℝ) x)) =
      dt * ‖deriv v x‖ ^ 2 * deriv (deriv μ) x +
        2 * dt * inner ℝ (deriv v x) (deriv (deriv v) x) * deriv μ x +
        dt * inner ℝ (deriv v x) (deriv (deriv (deriv v)) x) * μ x +
        inner ℝ (deriv v x) (deriv (deriv v) x + dt • deriv (deriv (F v)) x) := by
  let μT : (y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (μ y)
  have hv_d1 := hv.differentiable (by decide)
  have hv_d2 := (hv.of_le (by decide)).differentiable_deriv_two
  rw [semiDiscreteEnergyPhaseFunc_apply]
  have hterm (ℓ : Fin d) :
      mvfderiv 𝓘(ℝ, ℝ) (fun y ↦ v y ℓ) x 1 *
        laplaceBeltrami 𝓘(ℝ, ℝ) (fun y ↦ v y ℓ + dt * modifiedEvolutionOp 𝓘(ℝ, ℝ) F v μT y ℓ) x =
      dt * (deriv v x ℓ) ^ 2 * deriv (deriv μ) x +
        2 * dt * (deriv (deriv v) x ℓ * deriv v x ℓ) * deriv μ x +
        dt * (deriv (deriv (deriv v)) x ℓ * deriv v x ℓ) * μ x +
        (deriv (deriv v) x ℓ + dt * deriv (deriv (F v)) x ℓ) * deriv v x ℓ := by
    obtain ⟨hm_c2, _, hm_d2⟩ := modifiedEvolutionOp_real_coord F hv hFv hμ ℓ
    have hvℓ_c2 : ContDiff ℝ 2 (fun y ↦ v y ℓ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ℓ).contDiff.comp (hv.of_le (by decide))
    obtain ⟨hb_c2, _, hb_d2⟩ := deriv_deriv_add_mul hvℓ_c2 (contDiff_const (c := dt)) hm_c2
    rw [mvfderiv_real_apply,
      show NormedSpace.fromTangentSpace x (1 : TangentSpace 𝓘(ℝ, ℝ) x) = 1 from rfl, one_smul,
      laplaceBeltrami_real_eq_deriv_deriv hb_c2 x, hb_d2 x, hm_d2 x,
      deriv_proj_eq hv_d1 ℓ, deriv_proj_eq hv_d2 ℓ]
    simp only [deriv_const', zero_mul, mul_zero]; ring
  dsimp only [μT] at hterm
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

end OneDimEllipticStructure

/-! ### 4. Compact-manifold counterexamples on the unit circle $S^1$ -/

section CircleCounterexample

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S1 := sphere (0 : E2) 1

private def ellipseLinearMap : E2 →L[ℝ] E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) 0, (2 : ℝ) • EuclideanSpace.proj 1])

private lemma ellipseLinearMap_apply (y : E2) : ellipseLinearMap y = !₂[y 0, 2 * y 1] := by
  ext i; fin_cases i <;> simp [ellipseLinearMap]

/-- Smooth non-arclength ellipse embedding $p \mapsto (p_0, 2 p_1)$ of $S^1$ into $\mathbb{R}^2$. -/
def ellipseOnCircle (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p : E2) 0, 2 * (p : E2) 1]

/-- Explicit defining formula for `ellipseOnCircle`. -/
theorem ellipseOnCircle_def :
    ellipseOnCircle = fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, 2 * (p : EuclideanSpace ℝ (Fin 2)) 1] := by rfl

/-- Pointwise evaluation of `ellipseOnCircle`. -/
@[simp, grind =]
theorem ellipseOnCircle_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ellipseOnCircle p =
      !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, 2 * (p : EuclideanSpace ℝ (Fin 2)) 1] := by rfl

private lemma ellipseOnCircle_eq_comp :
    ellipseOnCircle = ellipseLinearMap ∘ (Subtype.val : S1 → E2) :=
  funext fun p ↦ (ellipseLinearMap_apply p).symm

/-- `ellipseOnCircle` is $C^\infty$ smooth on $S^1$. -/
theorem contMDiff_ellipseOnCircle :
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ellipseOnCircle := by
  rw [ellipseOnCircle_eq_comp]
  exact ellipseLinearMap.contMDiff.comp (contMDiff_coe_sphere (n := 1))

/-- `ellipseOnCircle` is an immersion at every point of $S^1$. -/
theorem injective_mvfderiv_ellipseOnCircle (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Function.Injective (mvfderiv (𝓡 1) ellipseOnCircle p) := by
  intro X₁ X₂ hX
  have hmd := (contMDiff_coe_sphere (n := 1) (m := 1) p).mdifferentiableAt one_ne_zero
  rw [ellipseOnCircle_eq_comp, ellipseLinearMap.mvfderiv_comp_apply hmd,
    ellipseLinearMap.mvfderiv_comp_apply hmd] at hX
  have hinjE : Function.Injective ellipseLinearMap := fun y₁ y₂ hy ↦ by
    rw [ellipseLinearMap_apply, ellipseLinearMap_apply] at hy
    ext i; fin_cases i
    · simpa using congr_arg (fun z : E2 ↦ z 0) hy
    · have h1 : 2 * y₁ 1 = 2 * y₂ 1 := congr_arg (fun z : E2 ↦ z 1) hy
      change y₁ 1 = y₂ 1; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    rw [TauCeti.norm_tangentSpace_sphere, map_sub, sub_eq_zero.mpr (hinjE hX), norm_zero]))

/-- Global smooth unit tangent vector field on $S^1 \subset \mathbb{R}^2$ pushing forward to
$(-p_1, p_0)$ at each $p \in S^1$. -/
def circleUnitTangent (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : TangentSpace (𝓡 1) p :=
  (p : E2) 0 • mgradient (𝓡 1) (fun q : S1 ↦ inner ℝ (!₂[0, 1] : E2) (q : E2)) p -
    (p : E2) 1 • mgradient (𝓡 1) (fun q : S1 ↦ inner ℝ (!₂[1, 0] : E2) (q : E2)) p

/-- Explicit defining formula for `circleUnitTangent`. -/
theorem circleUnitTangent_def (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleUnitTangent p =
      (p : EuclideanSpace ℝ (Fin 2)) 0 •
          mgradient (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            inner ℝ !₂[0, 1] (q : EuclideanSpace ℝ (Fin 2))) p -
        (p : EuclideanSpace ℝ (Fin 2)) 1 •
          mgradient (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            inner ℝ !₂[1, 0] (q : EuclideanSpace ℝ (Fin 2))) p := by rfl

/-- `circleUnitTangent` is a smooth ($C^\infty$) vector field on $S^1$. -/
theorem contMDiff_circleUnitTangent :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞ (T% circleUnitTangent) := by
  have hc (i : Fin 2) : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun p : S1 ↦ (p : E2) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp (contMDiff_coe_sphere (n := 1))
  have hg (a : E2) : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (T% (mgradient (𝓡 1) (fun q : S1 ↦ inner ℝ a (q : E2)))) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞)
      ((innerSL ℝ a).contMDiff.comp (contMDiff_coe_sphere (n := 1)))
  exact ((hc 0).smul_section (hg !₂[0, 1])).sub_section ((hc 1).smul_section (hg !₂[1, 0]))

private lemma mvfderiv_coe_circleUnitTangent (p : S1) :
    mvfderiv (𝓡 1) (Subtype.val : S1 → E2) p (circleUnitTangent p) =
      !₂[-(p : E2) 1, (p : E2) 0] := by
  rw [circleUnitTangent_def, map_sub, map_smul, map_smul,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere,
    TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
  ext i; fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring

private lemma laplaceBeltrami_linear_sphere (L : E2 →L[ℝ] ℝ) (p : S1) :
    laplaceBeltrami (𝓡 1) (fun q : S1 ↦ L q) p = -L p := by
  have hfd : fderiv ℝ (L : E2 → ℝ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hΔ : Δ (L : E2 → ℝ) (p : E2) = 0 := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ E2)
      (by rw [hfd]; exact differentiableAt_const L), hfd]; simp
  simpa [Function.comp_def] using
    TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero (n := 1) (ℓ := 1)
      L.contDiff.contDiffAt (fun t _ ↦ by rw [pow_one, ← smul_eq_mul, ← L.map_smul]) hΔ

private def circleDiagPoint : S1 :=
  ⟨!₂[(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num⟩

private lemma sq_inv_sqrt_two : (Real.sqrt 2)⁻¹ ^ 2 = (1 : ℝ) / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma mvfderiv_ellipseOnCircle_circleUnitTangent (q : S1) :
    mvfderiv (𝓡 1) ellipseOnCircle q (circleUnitTangent q) = !₂[-(q : E2) 1, 2 * (q : E2) 0] := by
  have hmd := (contMDiff_coe_sphere (n := 1) (m := 1) q).mdifferentiableAt one_ne_zero
  rw [ellipseOnCircle_eq_comp, ellipseLinearMap.mvfderiv_comp_apply hmd,
    mvfderiv_coe_circleUnitTangent, ellipseLinearMap_apply]; simp

private lemma ellipseOnCircle_diag_evals :
    mvfderiv (𝓡 1) (fun y ↦ ellipseOnCircle y 0) circleDiagPoint
        (circleUnitTangent circleDiagPoint) = -(Real.sqrt 2)⁻¹ ∧
      mvfderiv (𝓡 1) (fun y ↦ ellipseOnCircle y 1) circleDiagPoint
        (circleUnitTangent circleDiagPoint) = 2 * (Real.sqrt 2)⁻¹ ∧
      laplaceBeltrami (𝓡 1) (fun y ↦ ellipseOnCircle y 0) circleDiagPoint = -(Real.sqrt 2)⁻¹ ∧
      laplaceBeltrami (𝓡 1) (fun y ↦ ellipseOnCircle y 1) circleDiagPoint =
        -2 * (Real.sqrt 2)⁻¹ := by
  have hmd := (contMDiff_ellipseOnCircle circleDiagPoint).mdifferentiableAt (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).mvfderiv_comp_apply hmd
      (circleUnitTangent circleDiagPoint)
    rw [mvfderiv_ellipseOnCircle_circleUnitTangent] at hc
    simpa [Function.comp_def, circleDiagPoint] using hc
  · have hc := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).mvfderiv_comp_apply hmd
      (circleUnitTangent circleDiagPoint)
    rw [mvfderiv_ellipseOnCircle_circleUnitTangent] at hc
    simpa [Function.comp_def, circleDiagPoint] using hc
  · simpa [ellipseOnCircle_apply, circleDiagPoint] using
      laplaceBeltrami_linear_sphere (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) circleDiagPoint
  · simpa [ellipseOnCircle_apply, circleDiagPoint, neg_mul] using laplaceBeltrami_linear_sphere
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) circleDiagPoint

/-- Initial-data inconsistency of the energy-based phase condition on $S^1$: `ellipseOnCircle` is
$C^\infty$ smooth and immersive everywhere, yet `energyPhaseConstraint` does not vanish on
$TS^1$. -/
theorem exists_energyPhaseConstraint_ellipseOnCircle_ne_zero :
    ∃ z : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      energyPhaseConstraint (𝓡 1) ellipseOnCircle z ≠ 0 := by
  refine ⟨TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) circleDiagPoint
    (circleUnitTangent circleDiagPoint), ?_⟩
  obtain ⟨hd0, hd1, hL0, hL1⟩ := ellipseOnCircle_diag_evals
  rw [energyPhaseConstraint_apply, Fin.sum_univ_two, hd0, hd1, hL0, hL1]
  intro h0; linarith [show (-3 : ℝ) / 2 = 0 by
    calc (-3 : ℝ) / 2 = -(Real.sqrt 2)⁻¹ * -(Real.sqrt 2)⁻¹ +
          2 * (Real.sqrt 2)⁻¹ * (-2 * (Real.sqrt 2)⁻¹) := by
            ring_nf; rw [sq_inv_sqrt_two]; norm_num
      _ = 0 := h0]

/-- Compact-manifold counterexample on $S^1$ showing that when `energyPhaseConstraint` fails to
vanish, `energyPhaseHiddenFunc` genuinely depends on the first-order derivative of $\mu$ at a
point $p_0$ where $\varphi(p_0) = 0$, $\mu_2(p_0) = 0$, and $(\Delta_{S^1} \varphi)(p_0) = 0$. -/
theorem exists_smooth_vectorField_energyPhaseHiddenFunc_drift_ne :
    ∃ (p₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
      (μ₂ : (q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → TangentSpace (𝓡 1) q),
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ φ ∧ ContMDiff (𝓡 1) (𝓡 1).tangent ∞ (T% μ₂) ∧
      (∀ q, μ₂ q = φ q • circleUnitTangent q) ∧
      φ p₀ = 0 ∧ μ₂ p₀ = 0 ∧ laplaceBeltrami (𝓡 1) φ p₀ = 0 ∧
      energyPhaseHiddenFunc (𝓡 1) 0 ellipseOnCircle μ₂
          (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) p₀ (circleUnitTangent p₀)) ≠
        energyPhaseHiddenFunc (𝓡 1) 0 ellipseOnCircle 0
          (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) p₀ (circleUnitTangent p₀)) := by
  let p₀ := circleDiagPoint
  let Lφ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) - EuclideanSpace.proj (0 : Fin 2)
  let φ : S1 → ℝ := fun q ↦ Lφ q
  let μ₂ : (q : S1) → TangentSpace (𝓡 1) q := fun q ↦ φ q • circleUnitTangent q
  have hφ_smooth : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ φ := Lφ.contMDiff.comp (contMDiff_coe_sphere (n := 1))
  have hφ0 : φ p₀ = 0 := by simp [φ, Lφ, p₀, circleDiagPoint]
  have hΔφ0 : laplaceBeltrami (𝓡 1) φ p₀ = 0 := by
    rw [laplaceBeltrami_linear_sphere Lφ p₀, show Lφ p₀ = φ p₀ from rfl, hφ0, neg_zero]
  refine ⟨p₀, φ, μ₂, hφ_smooth, hφ_smooth.smul_section contMDiff_circleUnitTangent,
    fun _ ↦ rfl, hφ0, by simp [μ₂, hφ0], hΔφ0, ?_⟩
  have hrhs : energyPhaseHiddenFunc (𝓡 1) 0 ellipseOnCircle 0
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) p₀ (circleUnitTangent p₀)) = 0 := by
    have hmod0 (ℓ : Fin 2) :
        (fun y ↦ modifiedEvolutionOp (𝓡 1) 0 ellipseOnCircle 0 y ℓ) = fun _ ↦ 0 := by
      ext y; simp only [modifiedEvolutionOp_apply, Pi.zero_apply, map_zero, add_zero]; rfl
    rw [energyPhaseHiddenFunc_apply, Fin.sum_univ_two, hmod0 0, hmod0 1]
    simp only [mvfderiv_const, zero_apply, zero_mul, zero_add]
    rw [show (fun _ : S1 ↦ (0 : ℝ)) = 0 from rfl,
      TauCeti.Manifold.laplaceBeltrami_zero, mul_zero, mul_zero, add_zero]
  rw [hrhs]
  let g₀ : S1 → ℝ := fun q ↦ -((q : E2) 1)
  let g₁ : S1 → ℝ := fun q ↦ 2 * (q : E2) 0
  have hm0 : (fun y ↦ modifiedEvolutionOp (𝓡 1) 0 ellipseOnCircle μ₂ y 0) = φ * g₀ := by
    ext q; simp only [modifiedEvolutionOp_apply, Pi.zero_apply, zero_add, μ₂, map_smul,
      mvfderiv_ellipseOnCircle_circleUnitTangent, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_neg, g₀, Pi.mul_apply]
  have hm1 : (fun y ↦ modifiedEvolutionOp (𝓡 1) 0 ellipseOnCircle μ₂ y 1) = φ * g₁ := by
    ext q; simp only [modifiedEvolutionOp_apply, Pi.zero_apply, zero_add, μ₂, map_smul,
      mvfderiv_ellipseOnCircle_circleUnitTangent, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, g₁, Pi.mul_apply]
  have hφ_d : mvfderiv (𝓡 1) φ p₀ (circleUnitTangent p₀) = 2 * (Real.sqrt 2)⁻¹ := by
    have hc := Lφ.mvfderiv_comp_apply
      ((contMDiff_coe_sphere (n := 1) (m := 1) p₀).mdifferentiableAt one_ne_zero)
      (circleUnitTangent p₀)
    rw [mvfderiv_coe_circleUnitTangent] at hc
    linarith [show mvfderiv (𝓡 1) φ p₀ (circleUnitTangent p₀) =
      (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ by
        simpa [Function.comp_def, φ, Lφ, p₀, circleDiagPoint] using hc]
  have hd_mul (g : S1 → ℝ) (hg : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ g) :
      mvfderiv (𝓡 1) (φ * g) p₀ (circleUnitTangent p₀) = 2 * (Real.sqrt 2)⁻¹ * g p₀ := by
    rw [mvfderiv_mul ((hφ_smooth p₀).mdifferentiableAt (by simp))
      ((hg p₀).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul, hφ_d, hφ0]; ring
  have hgrad_φ :
      mvfderiv (𝓡 1) (Subtype.val : S1 → E2) p₀ (mgradient (𝓡 1) φ p₀) = !₂[-1, 1] := by
    rw [show φ = fun q : S1 ↦ inner ℝ (!₂[-1, 1] : E2) (q : E2) by
        ext q; simp [φ, Lφ, PiLp.inner_apply, Fin.sum_univ_two]; ring,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
    ext i; fin_cases i <;> simp [p₀, circleDiagPoint, PiLp.inner_apply, Fin.sum_univ_two]
  have hΔ_mul (a : E2) : laplaceBeltrami (𝓡 1) (φ * fun q : S1 ↦ inner ℝ a (q : E2)) p₀ =
      2 * (a 1 - a 0) := by
    have hφ_c2 : ContMDiff (𝓡 1) 𝓘(ℝ) 2 φ :=
      Lφ.contMDiff.comp (contMDiff_coe_sphere (n := 1) (m := 2))
    have ha_c : ContMDiff (𝓡 1) 𝓘(ℝ) 2 (fun q : S1 ↦ inner ℝ a (q : E2)) :=
      (innerSL ℝ a).contMDiff.comp (contMDiff_coe_sphere (n := 1) (m := 2))
    rw [TauCeti.Manifold.laplaceBeltrami_mul (𝓡 1) hφ_c2 ha_c p₀, hφ0, hΔφ0, zero_mul, mul_zero,
      zero_add, add_zero, TauCeti.inner_tangentSpace_sphere, hgrad_φ,
      TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]
    simp only [p₀, circleDiagPoint, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hΔm0 : laplaceBeltrami (𝓡 1) (φ * g₀) p₀ = -2 := by
    rw [show g₀ = fun q : S1 ↦ inner ℝ (!₂[0, -1] : E2) (q : E2) by
      ext q; simp [g₀, PiLp.inner_apply, Fin.sum_univ_two], hΔ_mul !₂[0, -1]]; norm_num
  have hΔm1 : laplaceBeltrami (𝓡 1) (φ * g₁) p₀ = -4 := by
    rw [show g₁ = fun q : S1 ↦ inner ℝ (!₂[2, 0] : E2) (q : E2) by
      ext q; simp [g₁, PiLp.inner_apply, Fin.sum_univ_two]; ring, hΔ_mul !₂[2, 0]]; norm_num
  obtain ⟨hd0, hd1, hL0, hL1⟩ := ellipseOnCircle_diag_evals
  have hg₀_c := (-EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.comp
    (contMDiff_coe_sphere (n := 1) (m := ∞))
  have hg₁_c := ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.comp
    (contMDiff_coe_sphere (n := 1) (m := ∞))
  rw [energyPhaseHiddenFunc_apply, Fin.sum_univ_two, hm0, hm1, hd_mul g₀ hg₀_c, hd_mul g₁ hg₁_c,
    hΔm0, hΔm1, hd0, hd1, hL0, hL1,
    show g₀ p₀ = -(Real.sqrt 2)⁻¹ by simp [g₀, p₀, circleDiagPoint],
    show g₁ p₀ = 2 * (Real.sqrt 2)⁻¹ by simp [g₁, p₀, circleDiagPoint]]
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  intro hzero
  have h9 : -9 * (Real.sqrt 2)⁻¹ = 0 := by
    calc -9 * (Real.sqrt 2)⁻¹ = 2 * (Real.sqrt 2)⁻¹ * -(Real.sqrt 2)⁻¹ * -(Real.sqrt 2)⁻¹ +
          -(Real.sqrt 2)⁻¹ * -2 +
          (2 * (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) * (-2 * (Real.sqrt 2)⁻¹) +
            2 * (Real.sqrt 2)⁻¹ * -4) := by
          ring_nf; rw [show (Real.sqrt 2)⁻¹ ^ 3 = (Real.sqrt 2)⁻¹ ^ 2 * (Real.sqrt 2)⁻¹ by ring,
            sq_inv_sqrt_two]; ring
      _ = 0 := hzero
  linarith

end CircleCounterexample

end

end Papers.arxiv_2607_06536
