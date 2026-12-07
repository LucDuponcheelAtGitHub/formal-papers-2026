module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_16481.RadialH10Deriv
public import Papers.arxiv_2609_16481.RadialSobolev
public import Papers.arxiv_2609_16481.RadialSpaces
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
public import TauCeti.Analysis.InnerProductSpace.Variational.Fredholm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Smooth Eigenpair Continuation and Hellmann--Feynman Derivative (`arXiv:2609.16481`)

Smooth (`ContDiff ℝ ⊤`) local continuation of any simple radial eigenpair `(λ_*, E_*)` with
respect to `q ∈ L^p_w(0, R)` (`p > n / 2`) via the Banach-space implicit function theorem and the
variational Fredholm alternative, together with the Hellmann--Feynman eigenvalue derivative and
linearized weak eigenfunction equation, proved under standard Lean axioms from Zhibo Cheng,
Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted
Sturm--Liouville equations: variational selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations & source correspondence (`arXiv:2609.16481v2`)

- Section 2 (`\label{prop:nodal-C1}`, lines 1013--1034): `eigenShiftMu`, `eigenpairMap`,
  `eigenpairMap_eq_zero_iff`, `contDiff_eigenpairMap`, `eigenpairPartialDeriv`,
  `eigenpairPartialDerivEquiv`, `isInvertible_partialDeriv_eigenpairMap`, `lamLocal`,
  `eigPinLocal`, `eigUnitLocal`, `exists_isOpen_contDiffOn_eigenpairLocal`,
  `eventually_unit_eigenpair_eq_local`.
- Section 2 (`\label{lem:eigenvalue-derivative}`,
  lines 1146--1227): `radialEigenvalueDerivL`, `inner_radialValL_fderiv_eigUnitLocal_eq_zero`,
  `hasFDerivAt_lamLocal`, `fderiv_lamLocal_apply`, `hasDerivAt_lamLocal_line`,
  `radialForm_fderiv_eigUnitLocal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Shifted Coercive Form and Bordered Nonlinear Eigenpair Map -/

/-- Spectral shift `μ = C_{1/2}(‖q₀‖ + 1) + 1/2` making the shifted radial form coercive at `q₀`. -/
def eigenShiftMu (n : ℕ) (R : ℝ) (p : ℝ≥0∞) (q₀ : Lp ℝ p (radialMeasure n R)) : ℝ :=
  radialFormBoundConst n R p (1 / 2) (‖q₀‖ + 1) + 1 / 2

/-- Definitional formula for `eigenShiftMu`. -/
theorem eigenShiftMu_def (n : ℕ) (R : ℝ) (p : ℝ≥0∞) (q₀ : Lp ℝ p (radialMeasure n R)) :
    eigenShiftMu n R p q₀ = radialFormBoundConst n R p (1 / 2) (‖q₀‖ + 1) + 1 / 2 := by
  rw [eigenShiftMu]

section NonlinearMap

variable {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
  (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)

/-- Coercivity of the shifted radial form `radialShiftedForm q₀ (eigenShiftMu q₀)`. -/
theorem isCoercive_shiftedAtBase (q₀ : Lp ℝ p (radialMeasure n R)) :
    IsCoercive (radialShiftedForm hn hR hp hpn q₀ (eigenShiftMu n R p q₀)) :=
  isCoercive_radialShiftedForm hn hR hp hpn (by linarith : ‖q₀‖ ≤ ‖q₀‖ + 1)
    (by rw [eigenShiftMu_def])

private lemma solutionOfFunctional_radialMassForm_eq (q₀ : Lp ℝ p (radialMeasure n R))
    (u : RadialH10 n R) :
    (isCoercive_shiftedAtBase hn hR hp hpn q₀).solutionOfFunctional
        (radialMassForm n R (by omega) u) =
      (isCoercive_shiftedAtBase hn hR hp hpn q₀).formPerturbationOperator
        (radialValL n R (by omega)) u := by
  symm
  refine (isCoercive_shiftedAtBase hn hR hp hpn q₀).eq_solutionOfFunctional fun v ↦ ?_
  rw [(isCoercive_shiftedAtBase hn hR hp hpn q₀).apply_formPerturbationOperator,
    radialMassForm_apply]

/-- Bordered nonlinear map `Φ(q, (λ, u))` whose zeros characterize eigenpairs `(λ, u)` of
`radialForm q` normalized by the linear pinning condition `⟪radialValL u, radialValL E₀⟫_ℝ = 1`. -/
def eigenpairMap [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R)) (E₀ : RadialH10 n R)
    (x : Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R)) : ℝ × RadialH10 n R :=
  let hcoerc := isCoercive_shiftedAtBase hn hR hp hpn q₀
  (⟪radialValL n R (by omega) x.2.2, radialValL n R (by omega) E₀⟫_ℝ - 1,
    x.2.2 - hcoerc.solutionOfFunctional
      (radialMassForm n R (by omega) ((x.2.1 + eigenShiftMu n R p q₀) • x.2.2) -
        radialPotentialFormOp hn hR hp hpn (x.1 - q₀) x.2.2))

/-- Evaluation formula for `eigenpairMap`. -/
@[simp, grind =]
theorem eigenpairMap_apply [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R)) (E₀ : RadialH10 n R)
    (q : Lp ℝ p (radialMeasure n R)) (lam : ℝ) (u : RadialH10 n R) :
    eigenpairMap hn hR hp hpn q₀ E₀ (q, (lam, u)) =
      (⟪radialValL n R (by omega) u, radialValL n R (by omega) E₀⟫_ℝ - 1,
        u - (isCoercive_shiftedAtBase hn hR hp hpn q₀).solutionOfFunctional
          (radialMassForm n R (by omega) ((lam + eigenShiftMu n R p q₀) • u) -
            radialPotentialFormOp hn hR hp hpn (q - q₀) u)) := by
  rw [eigenpairMap]

/-- Zeros of `eigenpairMap` are precisely the `E₀`-pinned weak eigenpairs of `radialForm q`. -/
theorem eigenpairMap_eq_zero_iff [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R))
    (E₀ : RadialH10 n R) (q : Lp ℝ p (radialMeasure n R)) (lam : ℝ) (u : RadialH10 n R) :
    eigenpairMap hn hR hp hpn q₀ E₀ (q, (lam, u)) = 0 ↔
      ⟪radialValL n R (by omega) u, radialValL n R (by omega) E₀⟫_ℝ = 1 ∧
      ∀ v : RadialH10 n R, radialForm hn hR hp hpn q u v =
        lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ := by
  let hcoerc := isCoercive_shiftedAtBase hn hR hp hpn q₀
  let ℓ : StrongDual ℝ (RadialH10 n R) :=
    radialMassForm n R (by omega) ((lam + eigenShiftMu n R p q₀) • u) -
      radialPotentialFormOp hn hR hp hpn (q - q₀) u
  rw [eigenpairMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero, sub_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  have hsol : u = hcoerc.solutionOfFunctional ℓ ↔ ∀ v : RadialH10 n R,
      radialShiftedForm hn hR hp hpn q₀ (eigenShiftMu n R p q₀) u v = ℓ v :=
    ⟨fun hu v ↦ by rw [hu, hcoerc.apply_solutionOfFunctional_eq], hcoerc.eq_solutionOfFunctional⟩
  rw [hsol]
  refine forall_congr' fun v ↦ ?_
  have hpot := congrArg (fun B ↦ B u v) (map_sub (radialPotentialFormOp hn hR hp hpn) q q₀)
  simp only [sub_apply, radialPotentialFormOp_apply, radialPotentialForm_apply] at hpot
  simp only [ℓ, sub_apply, radialShiftedForm_apply, radialForm_apply, map_smul, smul_apply,
    smul_eq_mul, radialMassForm_apply, radialPotentialFormOp_apply, radialPotentialForm_apply]
  constructor <;> intro h <;> linarith

/-- At the base point `(q₀, (lam₀, E₀))`, `eigenpairMap` vanishes. -/
theorem eigenpairMap_base [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R)) (lam₀ : ℝ)
    (E₀ : RadialH10 n R) (hnorm : ‖radialValL n R (by omega) E₀‖ = 1)
    (hEig : ∀ v : RadialH10 n R, radialForm hn hR hp hpn q₀ E₀ v =
      lam₀ * ⟪radialValL n R (by omega) E₀, radialValL n R (by omega) v⟫_ℝ) :
    eigenpairMap hn hR hp hpn q₀ E₀ (q₀, (lam₀, E₀)) = 0 := by
  rw [eigenpairMap_eq_zero_iff]
  exact ⟨by rw [real_inner_self_eq_norm_sq, hnorm, one_pow], hEig⟩

/-- `eigenpairMap` is smooth (`ContDiff ℝ k` for every `k : WithTop ℕ∞`, including `⊤`). -/
theorem contDiff_eigenpairMap [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R))
    (E₀ : RadialH10 n R) {k : WithTop ℕ∞} :
    ContDiff ℝ k (eigenpairMap hn hR hp hpn q₀ E₀) := by
  let hcoerc := isCoercive_shiftedAtBase hn hR hp hpn q₀
  have hu : ContDiff ℝ k (fun x : Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R) ↦ x.2.2) :=
    contDiff_snd.snd
  have h1 := (((radialValL n R (by omega)).contDiff.comp hu).inner ℝ
    (contDiff_const (c := radialValL n R (by omega) E₀))).sub (contDiff_const (c := (1 : ℝ)))
  have hmass := (radialMassForm n R (by omega)).contDiff.comp
    ((contDiff_snd.fst.add (contDiff_const (c := eigenShiftMu n R p q₀))).smul hu)
  have hpot1 : ContDiff ℝ k (fun x : Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R) ↦
      radialPotentialFormOp hn hR hp hpn (x.1 - q₀)) :=
    (radialPotentialFormOp hn hR hp hpn).contDiff.comp (contDiff_fst.sub (contDiff_const (c := q₀)))
  exact h1.prodMk
    (hu.sub (hcoerc.solutionOfFunctional.contDiff.comp (hmass.sub (hpot1.clm_apply hu))))

/-! ### 2. Variational Fredholm Invertibility of the Partial Differential -/

private def eigenpairCompactOp (q₀ : Lp ℝ p (radialMeasure n R)) (lam₀ : ℝ) (E₀ : RadialH10 n R) :
    (ℝ × RadialH10 n R) →L[ℝ] (ℝ × RadialH10 n R) :=
  let J := radialValL n R (by omega)
  let K := (isCoercive_shiftedAtBase hn hR hp hpn q₀).formPerturbationOperator J
  let fstL := ContinuousLinearMap.fst ℝ ℝ (RadialH10 n R)
  let sndL := ContinuousLinearMap.snd ℝ ℝ (RadialH10 n R)
  (fstL - (innerSL ℝ (J E₀)).comp (J.comp sndL)).prod
    (((lam₀ + eigenShiftMu n R p q₀) • K).comp sndL + fstL.smulRight (K E₀))

private lemma isCompactOperator_eigenpairCompactOp (q₀ : Lp ℝ p (radialMeasure n R)) (lam₀ : ℝ)
    (E₀ : RadialH10 n R) :
    IsCompactOperator (eigenpairCompactOp hn hR hp hpn q₀ lam₀ E₀) := by
  let hcoerc := isCoercive_shiftedAtBase hn hR hp hpn q₀
  let J := radialValL n R (by omega)
  let K := hcoerc.formPerturbationOperator J
  let fstL := ContinuousLinearMap.fst ℝ ℝ (RadialH10 n R)
  let sndL := ContinuousLinearMap.snd ℝ ℝ (RadialH10 n R)
  let inlL := ContinuousLinearMap.inl ℝ ℝ (RadialH10 n R)
  let inrL := ContinuousLinearMap.inr ℝ ℝ (RadialH10 n R)
  let c₁ := fstL - (innerSL ℝ (J E₀)).comp (J.comp sndL)
  let c₂a := ((lam₀ + eigenShiftMu n R p q₀) • K).comp sndL
  let g : ℝ →L[ℝ] (ℝ × RadialH10 n R) := inrL.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (K E₀))
  have heq : eigenpairCompactOp hn hR hp hpn q₀ lam₀ E₀ =
      inlL.comp c₁ + (inrL.comp c₂a + g.comp fstL) := by
    refine ContinuousLinearMap.ext fun ⟨dlam, du⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [eigenpairCompactOp, c₁, c₂a, g, fstL, sndL, inlL, inrL, J, K]
  rw [heq]
  have hK := hcoerc.isCompactOperator_formPerturbationOperator
    (isCompactOperator_radialValL n R (by omega))
  exact ((isCompactOperator_of_locallyCompactSpace_dom c₁).clm_comp inlL).add
    ((((hK.smul (lam₀ + eigenShiftMu n R p q₀)).comp_clm sndL).clm_comp inrL).add
      ((isCompactOperator_of_locallyCompactSpace_dom fstL).clm_comp g))

/-- Partial Fréchet derivative `D_{(λ, u)} Φ(q₀, (lam₀, E₀))` of `eigenpairMap`. -/
def eigenpairPartialDeriv (q₀ : Lp ℝ p (radialMeasure n R)) (lam₀ : ℝ) (E₀ : RadialH10 n R) :
    (ℝ × RadialH10 n R) →L[ℝ] (ℝ × RadialH10 n R) :=
  1 - eigenpairCompactOp hn hR hp hpn q₀ lam₀ E₀

/-- Explicit action of `eigenpairPartialDeriv` on `(δλ, δu)`. -/
@[simp, grind =]
theorem eigenpairPartialDeriv_apply (q₀ : Lp ℝ p (radialMeasure n R)) (lam₀ : ℝ)
    (E₀ : RadialH10 n R) (dlam : ℝ) (du : RadialH10 n R) :
    eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀ (dlam, du) =
      (⟪radialValL n R (by omega) du, radialValL n R (by omega) E₀⟫_ℝ,
        du - (lam₀ + eigenShiftMu n R p q₀) •
            (isCoercive_shiftedAtBase hn hR hp hpn q₀).formPerturbationOperator
              (radialValL n R (by omega)) du -
          dlam • (isCoercive_shiftedAtBase hn hR hp hpn q₀).formPerturbationOperator
            (radialValL n R (by omega)) E₀) := by
  refine Prod.ext ?_ ?_ <;>
    simp [eigenpairPartialDeriv, eigenpairCompactOp, real_inner_comm, sub_sub]

/-- Partial derivative of `y ↦ eigenpairMap (q₀, y)` at `(lam₀, E₀)`. -/
theorem hasFDerivAt_eigenpairMap_inr [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R))
    (lam₀ : ℝ) (E₀ : RadialH10 n R) :
    HasFDerivAt (fun y : ℝ × RadialH10 n R ↦ eigenpairMap hn hR hp hpn q₀ E₀ (q₀, y))
      (eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀) (lam₀, E₀) := by
  let J := radialValL n R (by omega)
  let K := (isCoercive_shiftedAtBase hn hR hp hpn q₀).formPerturbationOperator J
  let fstL := ContinuousLinearMap.fst ℝ ℝ (RadialH10 n R)
  let sndL := ContinuousLinearMap.snd ℝ ℝ (RadialH10 n R)
  have hfun : (fun y : ℝ × RadialH10 n R ↦ eigenpairMap hn hR hp hpn q₀ E₀ (q₀, y)) =
      fun y : ℝ × RadialH10 n R ↦
        (⟪J E₀, J y.2⟫_ℝ - 1, y.2 - (y.1 + eigenShiftMu n R p q₀) • K y.2) := by
    funext ⟨lam, u⟩
    refine Prod.ext (by simp [eigenpairMap_apply, J, real_inner_comm]) ?_
    rw [eigenpairMap_apply]; dsimp only
    rw [sub_self, map_zero, zero_apply, sub_zero, map_smul, map_smul,
      solutionOfFunctional_radialMassForm_eq]
  rw [hfun]
  have hd1 := (((innerSL ℝ (J E₀)).comp (J.comp sndL)).hasFDerivAt (x := (lam₀, E₀))).sub_const 1
  have hsc := (fstL.hasFDerivAt (x := (lam₀, E₀))).add_const (eigenShiftMu n R p q₀)
  have hd2 := (sndL.hasFDerivAt (x := (lam₀, E₀))).sub
    (hsc.smul ((K.comp sndL).hasFDerivAt (x := (lam₀, E₀))))
  refine (hd1.prodMk hd2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dlam, du⟩ ↦ Prod.ext ?_ ?_)
  · simp [eigenpairPartialDeriv_apply, J, sndL, real_inner_comm]
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.coe_snd', add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', eigenpairPartialDeriv_apply, J, K, fstL, sndL]
    abel

/-- Identification of `fderiv ℝ eigenpairMap (q₀, (lam₀, E₀)) ∘L inr` with
`eigenpairPartialDeriv`. -/
theorem fderiv_eigenpairMap_comp_inr [Fact (1 ≤ p)] (q₀ : Lp ℝ p (radialMeasure n R))
    (lam₀ : ℝ) (E₀ : RadialH10 n R) :
    fderiv ℝ (eigenpairMap hn hR hp hpn q₀ E₀) (q₀, (lam₀, E₀)) ∘L
        ContinuousLinearMap.inr ℝ (Lp ℝ p (radialMeasure n R)) (ℝ × RadialH10 n R) =
      eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀ := by
  have hdiff : DifferentiableAt ℝ (eigenpairMap hn hR hp hpn q₀ E₀) (q₀, (lam₀, E₀)) :=
    (contDiff_eigenpairMap hn hR hp hpn q₀ E₀ (k := 1)).differentiable one_ne_zero _
  exact (hdiff.hasFDerivAt.comp (lam₀, E₀) (hasFDerivAt_prodMk_right q₀ (lam₀, E₀))).unique
    (hasFDerivAt_eigenpairMap_inr hn hR hp hpn q₀ lam₀ E₀)

/-- Continuous linear functional `h ↦ ∫₀ᴿ h(r) E₀(r)² w(r) dr` on `L^p_w(0, R)` representing the
first variation of a simple radial eigenvalue at `(q₀, E₀)`. -/
def radialEigenvalueDerivL [Fact (1 ≤ p)] (E₀ : RadialH10 n R) :
    Lp ℝ p (radialMeasure n R) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ E₀).comp
    ((ContinuousLinearMap.apply ℝ (RadialH10 n R →L[ℝ] ℝ) E₀).comp
      (radialPotentialFormOp hn hR hp hpn))

/-- Integral formula for `radialEigenvalueDerivL` in terms of `radialRep`. -/
@[simp, grind =]
theorem radialEigenvalueDerivL_apply [Fact (1 ≤ p)] (E₀ : RadialH10 n R)
    (h : Lp ℝ p (radialMeasure n R)) :
    radialEigenvalueDerivL hn hR hp hpn E₀ h =
      ∫ r, h r * radialRep n R (by omega) E₀ r ^ 2 ∂(radialMeasure n R) := by
  simp only [radialEigenvalueDerivL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, radialPotentialFormOp_apply, radialPotentialForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [radialRep_ae_eq_radialValL (hn := (by omega : 1 ≤ n)) E₀] with r hr
  rw [← hr, sq]

end NonlinearMap

section SimpleEigenpair

variable {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
  (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
  (q₀ : Lp ℝ p (radialMeasure n R)) (lam₀ : ℝ) (E₀ : RadialH10 n R)
  (hnorm : ‖radialValL n R (by omega) E₀‖ = 1)
  (hEig : ∀ v : RadialH10 n R, radialForm hn hR hp hpn q₀ E₀ v =
    lam₀ * ⟪radialValL n R (by omega) E₀, radialValL n R (by omega) v⟫_ℝ)
  (hsimple : ∀ u : RadialH10 n R,
    (∀ v : RadialH10 n R, radialForm hn hR hp hpn q₀ u v =
      lam₀ * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ) →
    ∃ c : ℝ, u = c • E₀)

include hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple

private lemma ker_eigenpairPartialDeriv_eq_bot {dlam : ℝ} {du : RadialH10 n R}
    (hker : eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀ (dlam, du) = 0) :
    (dlam, du) = 0 := by
  let hcoerc := isCoercive_shiftedAtBase hn hR hp hpn q₀
  let μ := eigenShiftMu n R p q₀
  let J := radialValL n R (by omega)
  have hnorm_sq : ⟪J E₀, J E₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  rw [eigenpairPartialDeriv_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hker
  dsimp only at hker; rw [sub_eq_zero] at hker
  rcases hker with ⟨horth, heq⟩
  have heq' : (1 - (lam₀ + μ) • hcoerc.formPerturbationOperator J :
      RadialH10 n R →L[ℝ] RadialH10 n R) du =
      hcoerc.solutionOfFunctional (dlam • radialMassForm n R (by omega) E₀) := by
    rw [map_smul, solutionOfFunctional_radialMassForm_eq]; simpa [sub_apply, hcoerc, μ, J] using heq
  have hvar := (hcoerc.one_sub_smul_formPerturbationOperator_apply_eq_iff_functional J
    (lam₀ + μ) (dlam • radialMassForm n R (by omega) E₀) du).mp heq'
  have hdlam : dlam = 0 := by
    have hE := hvar E₀
    have hBsymm : radialShiftedForm hn hR hp hpn q₀ μ du E₀ = (lam₀ + μ) * ⟪J du, J E₀⟫_ℝ := by
      rw [radialShiftedForm_symm, radialShiftedForm_apply, hEig du,
        real_inner_comm (radialValL n R (by omega) E₀)]
      dsimp only [J]; ring
    simp only [smul_apply, radialMassForm_apply, smul_eq_mul] at hE
    change radialShiftedForm hn hR hp hpn q₀ μ du E₀ - (lam₀ + μ) * ⟪J du, J E₀⟫_ℝ =
      dlam * ⟪J E₀, J E₀⟫_ℝ at hE
    rw [hBsymm, sub_self, hnorm_sq, mul_one] at hE; exact hE.symm
  have hdu_eig : ∀ v : RadialH10 n R, radialForm hn hR hp hpn q₀ du v = lam₀ * ⟪J du, J v⟫_ℝ := by
    intro v; have hv := hvar v
    simp only [hdlam, zero_smul, zero_apply, radialShiftedForm_apply, μ, J] at hv; linarith
  obtain ⟨c, rfl⟩ := hsimple du hdu_eig
  rw [map_smul, real_inner_smul_left] at horth
  change c * ⟪J E₀, J E₀⟫_ℝ = 0 at horth
  rw [hnorm_sq, mul_one] at horth
  simp [hdlam, horth]

private lemma bijective_eigenpairPartialDeriv :
    Function.Bijective (eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀) := by
  let C := eigenpairCompactOp hn hR hp hpn q₀ lam₀ E₀
  have hC := isCompactOperator_eigenpairCompactOp hn hR hp hpn q₀ lam₀ E₀
  rcases hC.hasEigenvalue_or_mem_resolventSet one_ne_zero with heig | hres
  · exfalso
    obtain ⟨⟨dlam, du⟩, hvec⟩ := heig.exists_hasEigenvector
    have hCx : C (dlam, du) = (dlam, du) := by
      simpa only [C, one_smul, ContinuousLinearMap.coe_coe] using hvec.apply_eq_smul
    have hker : eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀ (dlam, du) = 0 := by
      rw [eigenpairPartialDeriv, sub_apply, one_apply_eq_self, hCx, sub_self]
    exact hvec.2 (ker_eigenpairPartialDeriv_eq_bot hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple hker)
  · refine ContinuousLinearMap.isUnit_iff_bijective.mp ?_
    simpa only [eigenpairPartialDeriv, C, spectrum.mem_resolventSet_iff,
      Algebra.algebraMap_eq_smul_one, one_smul] using hres

/-- **Fredholm invertibility of the bordered simple-eigenvalue differential**: for a simple unit
eigenpair `(lam₀, E₀)` at `q₀`, `eigenpairPartialDeriv` is a Banach-space linear equivalence. -/
def eigenpairPartialDerivEquiv : (ℝ × RadialH10 n R) ≃L[ℝ] (ℝ × RadialH10 n R) :=
  let hbij := bijective_eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  ContinuousLinearEquiv.ofBijective (eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

/-- Coercing `eigenpairPartialDerivEquiv` to a continuous linear map recovers
`eigenpairPartialDeriv`. -/
@[simp, grind =]
theorem coe_eigenpairPartialDerivEquiv :
    (eigenpairPartialDerivEquiv hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple :
      (ℝ × RadialH10 n R) →L[ℝ] (ℝ × RadialH10 n R)) =
      eigenpairPartialDeriv hn hR hp hpn q₀ lam₀ E₀ := by
  rw [eigenpairPartialDerivEquiv, ContinuousLinearEquiv.coe_ofBijective]

variable [Fact (1 ≤ p)]

/-- The partial derivative `fderiv ℝ eigenpairMap (q₀, (lam₀, E₀)) ∘L inr` is invertible. -/
theorem isInvertible_partialDeriv_eigenpairMap :
    (fderiv ℝ (eigenpairMap hn hR hp hpn q₀ E₀) (q₀, (lam₀, E₀)) ∘L
      ContinuousLinearMap.inr ℝ (Lp ℝ p (radialMeasure n R)) (ℝ × RadialH10 n R)).IsInvertible := by
  rw [fderiv_eigenpairMap_comp_inr]
  exact ⟨eigenpairPartialDerivEquiv hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple,
    coe_eigenpairPartialDerivEquiv hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple⟩

/-! ### 3. Smooth Local Eigenpair Continuations (`lamLocal`, `eigPinLocal`, `eigUnitLocal`) -/

/-- Local implicit-function pair `(λ(q), u_pin(q))` solving `eigenpairMap (q, (λ(q), u_pin(q))) = 0`
near `q₀`. -/
def eigenpairPinLocal : Lp ℝ p (radialMeasure n R) → ℝ × RadialH10 n R :=
  ((contDiff_eigenpairMap hn hR hp hpn q₀ E₀ (k := (⊤ : WithTop ℕ∞))).contDiffAt
    (x := (q₀, (lam₀, E₀)))).implicitFunction (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    (isInvertible_partialDeriv_eigenpairMap hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple)

/-- Smooth local eigenvalue continuation `λ(q)` near a simple radial eigenpair `(lam₀, E₀)`. -/
def lamLocal (q : Lp ℝ p (radialMeasure n R)) : ℝ :=
  (eigenpairPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q).1

/-- Smooth local linearly pinned eigenfunction continuation `u_pin(q)` near `q₀`. -/
def eigPinLocal (q : Lp ℝ p (radialMeasure n R)) : RadialH10 n R :=
  (eigenpairPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q).2

/-- Smooth local `L²_w(0, R)`-unit-normalized eigenfunction continuation `E(q)` near `q₀`. -/
def eigUnitLocal (q : Lp ℝ p (radialMeasure n R)) : RadialH10 n R :=
  (‖radialValL n R (by omega) (eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q)‖)⁻¹ •
    eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q

/-- Definitional formula for `eigUnitLocal` in terms of `eigPinLocal`. -/
theorem eigUnitLocal_def (q : Lp ℝ p (radialMeasure n R)) :
    eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q =
      (‖radialValL n R (by omega) (eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q)‖)⁻¹ •
        eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q := by
  rw [eigUnitLocal]

private lemma eigenpairPinLocal_self :
    eigenpairPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q₀ = (lam₀, E₀) :=
  ContDiffAt.implicitFunction_apply_self
    ((contDiff_eigenpairMap hn hR hp hpn q₀ E₀ (k := (⊤ : WithTop ℕ∞))).contDiffAt
      (x := (q₀, (lam₀, E₀)))) (by simp : (⊤ : WithTop ℕ∞) ≠ 0)
    (isInvertible_partialDeriv_eigenpairMap hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple)

/-- Basepoint evaluation `lamLocal q₀ = lam₀`. -/
@[simp, grind =]
theorem lamLocal_self : lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q₀ = lam₀ :=
  congrArg Prod.fst (eigenpairPinLocal_self hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple)

/-- Basepoint evaluation `eigPinLocal q₀ = E₀`. -/
@[simp, grind =]
theorem eigPinLocal_self : eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q₀ = E₀ :=
  congrArg Prod.snd (eigenpairPinLocal_self hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple)

/-- Basepoint evaluation `eigUnitLocal q₀ = E₀`. -/
@[simp, grind =]
theorem eigUnitLocal_self : eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q₀ = E₀ := by
  rw [eigUnitLocal_def, eigPinLocal_self, hnorm, inv_one, one_smul]

/-- **Smooth local continuation of a simple radial eigenpair**: there exists an open neighborhood
`U` of `q₀` in `L^p_w(0, R)` on which `lamLocal`, `eigPinLocal`, and `eigUnitLocal` are
`ContDiffOn ℝ ⊤`, satisfy the weak eigenvalue equation, and preserve unit `L²_w`-norm and positive
alignment with `E₀`. -/
theorem exists_isOpen_contDiffOn_eigenpairLocal :
    ∃ U : Set (Lp ℝ p (radialMeasure n R)), IsOpen U ∧ q₀ ∈ U ∧
      ContDiffOn ℝ ⊤ (lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) U ∧
      ContDiffOn ℝ ⊤ (eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) U ∧
      ContDiffOn ℝ ⊤ (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) U ∧
      (∀ q ∈ U, ⟪radialValL n R (by omega)
        (eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q),
        radialValL n R (by omega) E₀⟫_ℝ = 1) ∧
      (∀ q ∈ U, ∀ v : RadialH10 n R,
        radialForm hn hR hp hpn q (eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q) v =
          lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q *
            ⟪radialValL n R (by omega) (eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q),
              radialValL n R (by omega) v⟫_ℝ) ∧
      (∀ q ∈ U, ‖radialValL n R (by omega)
        (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q)‖ = 1) ∧
      (∀ q ∈ U, 0 < ⟪radialValL n R (by omega)
        (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q),
        radialValL n R (by omega) E₀⟫_ℝ) ∧
      (∀ q ∈ U, ∀ v : RadialH10 n R,
        radialForm hn hR hp hpn q (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q) v =
          lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q *
            ⟪radialValL n R (by omega) (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q),
              radialValL n R (by omega) v⟫_ℝ) := by
  let J := radialValL n R (by omega)
  let pairLoc := eigenpairPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  let lam := lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  let uPin := eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  let uUnit := eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have hi := isInvertible_partialDeriv_eigenpairMap hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  obtain ⟨U₁, hU₁_open, hq₀_U₁, hcd_pair⟩ :=
    (contDiff_eigenpairMap hn hR hp hpn q₀ E₀
      (k := ⊤)).contDiffOn.exists_isOpen_contDiffOn_implicitFunction
      (u := (q₀, (lam₀, E₀))) isOpen_univ (Set.mem_univ _) (by simp : (⊤ : WithTop ℕ∞) ≠ 0) hi
  have hev_eq : ∀ᶠ q in 𝓝 q₀, eigenpairMap hn hR hp hpn q₀ E₀ (q, pairLoc q) = 0 := by
    filter_upwards [ContDiffAt.eventually_apply_implicitFunction (u := (q₀, (lam₀, E₀)))
      ((contDiff_eigenpairMap hn hR hp hpn q₀ E₀ (k := (⊤ : WithTop ℕ∞))).contDiffAt)
      (by simp : (⊤ : WithTop ℕ∞) ≠ 0) hi] with q hq
    exact hq.trans (eigenpairMap_base hn hR hp hpn q₀ lam₀ E₀ hnorm hEig)
  obtain ⟨U₂, hU₂_sub, hU₂_open, hq₀_U₂⟩ := mem_nhds_iff.mp hev_eq
  let U := U₁ ∩ U₂
  have hcd_pair_U : ContDiffOn ℝ ⊤ pairLoc U := hcd_pair.mono inter_subset_left
  have hcd_pin : ContDiffOn ℝ ⊤ uPin U := hcd_pair_U.snd
  have hpin_eq : ∀ q ∈ U, ⟪J (uPin q), J E₀⟫_ℝ = 1 ∧
      ∀ v : RadialH10 n R, radialForm hn hR hp hpn q (uPin q) v = lam q * ⟪J (uPin q), J v⟫_ℝ :=
    fun q hq ↦ (eigenpairMap_eq_zero_iff hn hR hp hpn q₀ E₀ q (lam q) (uPin q)).mp (hU₂_sub hq.2)
  have hpin_pos : ∀ q ∈ U, 0 < ‖J (uPin q)‖ := fun q hq ↦ by
    have h1 : 1 ≤ ‖J (uPin q)‖ := by
      calc (1 : ℝ) = ⟪J (uPin q), J E₀⟫_ℝ := (hpin_eq q hq).1.symm
        _ ≤ ‖J (uPin q)‖ * ‖J E₀‖ := real_inner_le_norm _ _
        _ = ‖J (uPin q)‖ := by rw [hnorm, mul_one]
    linarith
  have hcd_unit : ContDiffOn ℝ ⊤ uUnit U := fun q hq ↦ by
    have hpos := hpin_pos q hq
    exact (((J.contDiff.contDiffAt.comp_contDiffWithinAt q (hcd_pin q hq)).norm ℝ
      (norm_pos_iff.mp hpos)).inv hpos.ne').smul (hcd_pin q hq)
  refine ⟨U, hU₁_open.inter hU₂_open, ⟨hq₀_U₁, hq₀_U₂⟩, hcd_pair_U.fst, hcd_pin, hcd_unit,
    fun q hq ↦ (hpin_eq q hq).1, fun q hq ↦ (hpin_eq q hq).2,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq v ↦ ?_⟩
  · rw [eigUnitLocal_def, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpin_pos q hq)), inv_mul_cancel₀ (hpin_pos q hq).ne']
  · rw [eigUnitLocal_def, map_smul, real_inner_smul_left, (hpin_eq q hq).1, mul_one]
    exact inv_pos.mpr (hpin_pos q hq)
  · rw [eigUnitLocal_def, map_smul, smul_apply, smul_eq_mul, (hpin_eq q hq).2 v, map_smul,
      real_inner_smul_left]
    ring

/-- Pointwise smoothness `ContDiffAt ℝ ⊤` of `lamLocal` at `q₀`. -/
theorem contDiffAt_lamLocal :
    ContDiffAt ℝ ⊤ (lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) q₀ := by
  obtain ⟨U, hU, hq₀, hcd, _⟩ :=
    exists_isOpen_contDiffOn_eigenpairLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  exact hcd.contDiffAt (hU.mem_nhds hq₀)

/-- Pointwise smoothness `ContDiffAt ℝ ⊤` of `eigUnitLocal` at `q₀`. -/
theorem contDiffAt_eigUnitLocal :
    ContDiffAt ℝ ⊤ (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) q₀ := by
  obtain ⟨U, hU, hq₀, _, _, hcd, _⟩ :=
    exists_isOpen_contDiffOn_eigenpairLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  exact hcd.contDiffAt (hU.mem_nhds hq₀)

/-- **Local uniqueness of unit eigenpairs**: near `(q₀, (lam₀, E₀))`, any unit-normalized weak
eigenpair `(lam, u)` of `radialForm q` equals `(lamLocal q, eigUnitLocal q)`. -/
theorem eventually_unit_eigenpair_eq_local :
    ∀ᶠ w : Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R) in 𝓝 (q₀, (lam₀, E₀)),
      ‖radialValL n R (by omega) w.2.2‖ = 1 →
      (∀ v : RadialH10 n R, radialForm hn hR hp hpn w.1 w.2.2 v =
        w.2.1 * ⟪radialValL n R (by omega) w.2.2, radialValL n R (by omega) v⟫_ℝ) →
      w.2.1 = lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple w.1 ∧
      w.2.2 = eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple w.1 := by
  let J := radialValL n R (by omega)
  have hi := isInvertible_partialDeriv_eigenpairMap hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have hev_iff := ContDiffAt.eventually_apply_eq_iff_implicitFunction (u := (q₀, (lam₀, E₀)))
    ((contDiff_eigenpairMap hn hR hp hpn q₀ E₀ (k := (⊤ : WithTop ℕ∞))).contDiffAt)
    (by simp : (⊤ : WithTop ℕ∞) ≠ 0) hi
  let rescale : Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R) →
      Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R) :=
    fun w ↦ (w.1, (w.2.1, (⟪J w.2.2, J E₀⟫_ℝ)⁻¹ • w.2.2))
  have hinner0 : ⟪J E₀, J E₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hresc0 : rescale (q₀, (lam₀, E₀)) = (q₀, (lam₀, E₀)) := by
    dsimp only [rescale]; rw [hinner0, inv_one, one_smul]
  have hcont_inner : ContinuousAt
      (fun w : Lp ℝ p (radialMeasure n R) × (ℝ × RadialH10 n R) ↦ ⟪J w.2.2, J E₀⟫_ℝ)
      (q₀, (lam₀, E₀)) :=
    ((J.continuous.comp (continuous_snd.comp continuous_snd)).inner continuous_const).continuousAt
  have hcont_resc : ContinuousAt rescale (q₀, (lam₀, E₀)) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
      ((hcont_inner.inv₀ (by rw [hinner0]; exact one_ne_zero)).smul continuousAt_snd.snd))
  have hev_pos : ∀ᶠ w in 𝓝 (q₀, (lam₀, E₀)), 0 < ⟪J w.2.2, J E₀⟫_ℝ :=
    hcont_inner.eventually (Ioi_mem_nhds (by dsimp only; rw [hinner0]; exact zero_lt_one))
  have hev_iff' : ∀ᶠ v in 𝓝 (rescale (q₀, (lam₀, E₀))),
      eigenpairMap hn hR hp hpn q₀ E₀ v = eigenpairMap hn hR hp hpn q₀ E₀ (q₀, (lam₀, E₀)) ↔
        eigenpairPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple v.1 = v.2 := by
    rwa [hresc0]
  filter_upwards [hev_pos, hcont_resc.eventually hev_iff'] with ⟨q, lam, u⟩ hpos hiff hu_norm hu_eig
  have hzero : eigenpairMap hn hR hp hpn q₀ E₀ (rescale (q, (lam, u))) = 0 := by
    rw [eigenpairMap_eq_zero_iff]
    refine ⟨?_, fun v ↦ ?_⟩ <;> dsimp only [rescale]
    · rw [map_smul, real_inner_smul_left, inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, smul_apply, smul_eq_mul, hu_eig v, map_smul, real_inner_smul_left]; ring
  have hpair := hiff.mp (hzero.trans (eigenpairMap_base hn hR hp hpn q₀ lam₀ E₀ hnorm hEig).symm)
  have hpin : eigPinLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple q = (⟪J u, J E₀⟫_ℝ)⁻¹ • u :=
    congrArg Prod.snd hpair
  refine ⟨(congrArg Prod.fst hpair).symm, ?_⟩
  rw [eigUnitLocal_def, hpin, map_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-! ### 4. Hellmann--Feynman Eigenvalue Derivative and Linearized Weak Equation -/

/-- Differentiating `‖radialValL (eigUnitLocal q)‖ = 1` at `q₀` yields weighted `L²_w`
orthogonality between `E₀` and `fderiv ℝ eigUnitLocal q₀ h`. -/
theorem inner_radialValL_fderiv_eigUnitLocal_eq_zero (h : Lp ℝ p (radialMeasure n R)) :
    ⟪radialValL n R (by omega) E₀,
      radialValL n R (by omega)
        (fderiv ℝ (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) q₀ h)⟫_ℝ = 0 := by
  let J := radialValL n R (by omega)
  let uUnit := eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  obtain ⟨U, hU_open, hq₀_U, _, _, hcd_unit, _, _, hunit_norm, _⟩ :=
    exists_isOpen_contDiffOn_eigenpairLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have hJu : HasFDerivAt (fun q ↦ J (uUnit q)) (J.comp (fderiv ℝ uUnit q₀)) q₀ :=
    J.hasFDerivAt.comp q₀
      (((hcd_unit.contDiffAt (hU_open.mem_nhds hq₀_U)).differentiableAt (by simp)).hasFDerivAt)
  have hconst_ev : (fun q ↦ ⟪J (uUnit q), J (uUnit q)⟫_ℝ) =ᶠ[𝓝 q₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hq₀_U] with q hq
    rw [real_inner_self_eq_norm_sq, hunit_norm q hq, one_pow]
  have heq := ContinuousLinearMap.ext_iff.mp ((hJu.inner ℝ hJu).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) q₀).congr_of_eventuallyEq hconst_ev)) h
  have hbase : uUnit q₀ = E₀ := eigUnitLocal_self hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  simp only [ContinuousLinearMap.comp_apply, zero_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, hbase] at heq
  rw [real_inner_comm (J E₀) (J (fderiv ℝ uUnit q₀ h))] at heq
  dsimp only [J, uUnit] at heq; linarith

/-- **Hellmann--Feynman eigenvalue derivative**: the Fréchet derivative of `lamLocal` at `q₀` is
`radialEigenvalueDerivL E₀`, i.e., `h ↦ ∫₀ᴿ h(r) E₀(r)² w(r) dr`. -/
theorem hasFDerivAt_lamLocal :
    HasFDerivAt (lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple)
      (radialEigenvalueDerivL hn hR hp hpn E₀) q₀ := by
  let lam := lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  let uUnit := eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  obtain ⟨U, hU_open, hq₀_U, _, _, hcd_unit, _, _, hunit_norm, _, hunit_eig⟩ :=
    exists_isOpen_contDiffOn_eigenpairLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have hDE : HasFDerivAt uUnit (fderiv ℝ uUnit q₀) q₀ :=
    ((hcd_unit.contDiffAt (hU_open.mem_nhds hq₀_U)).differentiableAt (by simp)).hasFDerivAt
  have hd_dir := ((radialDirichletForm n R).hasFDerivAt.comp q₀ hDE).clm_apply hDE
  have hd_pot := (((radialPotentialFormOp hn hR hp hpn).hasFDerivAt (x := q₀)).clm_apply
    hDE).clm_apply hDE
  have hray_ev : lam =ᶠ[𝓝 q₀] ((fun q ↦ radialDirichletForm n R (uUnit q) (uUnit q)) +
      fun q ↦ radialPotentialFormOp hn hR hp hpn q (uUnit q) (uUnit q)) := by
    filter_upwards [hU_open.mem_nhds hq₀_U] with q hq
    have heig_self := hunit_eig q hq (uUnit q)
    rw [real_inner_self_eq_norm_sq, hunit_norm q hq, one_pow, mul_one, radialForm_apply]
      at heig_self
    simpa only [Pi.add_apply, radialPotentialFormOp_apply, radialPotentialForm_apply] using
      heig_self.symm
  refine ((hd_dir.add hd_pot).congr_of_eventuallyEq hray_ev).congr_fderiv ?_
  ext h
  have hbase : uUnit q₀ = E₀ := eigUnitLocal_self hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have htest : radialForm hn hR hp hpn q₀ E₀ (fderiv ℝ uUnit q₀ h) = 0 := by
    rw [hEig (fderiv ℝ uUnit q₀ h),
      inner_radialValL_fderiv_eigUnitLocal_eq_zero hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple h,
      mul_zero]
  have htest_symm : radialForm hn hR hp hpn q₀ (fderiv ℝ uUnit q₀ h) E₀ = 0 := by
    rwa [radialForm_symm]
  rw [radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn] at htest htest_symm
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, radialPotentialFormOp_apply, hbase, radialEigenvalueDerivL,
    ContinuousLinearMap.apply_apply]
  linarith

/-- Explicit formula for `fderiv ℝ lamLocal q₀ h`. -/
theorem fderiv_lamLocal_apply (h : Lp ℝ p (radialMeasure n R)) :
    fderiv ℝ (lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) q₀ h =
      ∫ r, h r * radialRep n R (by omega) E₀ r ^ 2 ∂(radialMeasure n R) := by
  rw [(hasFDerivAt_lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple).fderiv,
    radialEigenvalueDerivL_apply]

/-- Directional line derivative `d/ds λ(q₀ + s h)|_{s = 0} = ∫₀ᴿ h(r) E₀(r)² w(r) dr`. -/
theorem hasDerivAt_lamLocal_line (h : Lp ℝ p (radialMeasure n R)) :
    HasDerivAt (fun s : ℝ ↦ lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple (q₀ + s • h))
      (∫ r, h r * radialRep n R (by omega) E₀ r ^ 2 ∂(radialMeasure n R)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ q₀ + s • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add q₀
  have hf : HasFDerivAt (lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple)
      (radialEigenvalueDerivL hn hR hp hpn E₀) (q₀ + (0 : ℝ) • h) := by
    simpa using hasFDerivAt_lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  exact (hf.comp_hasDerivAt 0 hline).congr_deriv (radialEigenvalueDerivL_apply hn hR hp hpn E₀ h)

/-- **Linearized inhomogeneous weak eigenvalue equation**: for every `h ∈ L^p_w(0, R)`,
`z := fderiv ℝ eigUnitLocal q₀ h` satisfies
`a_{q₀}(z, v) - lam₀ ⟪z, v⟫_w = λ' ⟪E₀, v⟫_w - ∫₀ᴿ h E₀ v w dr` for all `v ∈ H¹_{w,R}(0, R)`. -/
theorem radialForm_fderiv_eigUnitLocal (h : Lp ℝ p (radialMeasure n R)) (v : RadialH10 n R) :
    let z := fderiv ℝ (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) q₀ h
    radialForm hn hR hp hpn q₀ z v -
        lam₀ * ⟪radialValL n R (by omega) z, radialValL n R (by omega) v⟫_ℝ =
      fderiv ℝ (lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple) q₀ h *
          ⟪radialValL n R (by omega) E₀, radialValL n R (by omega) v⟫_ℝ -
        radialPotentialForm hn hR hp hpn h E₀ v := by
  intro z
  let J := radialValL n R (by omega)
  let lam := lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  let uUnit := eigUnitLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  obtain ⟨U, hU_open, hq₀_U, _, _, hcd_unit, _, _, _, _, hunit_eig⟩ :=
    exists_isOpen_contDiffOn_eigenpairLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have hDE : HasFDerivAt uUnit (fderiv ℝ uUnit q₀) q₀ :=
    ((hcd_unit.contDiffAt (hU_open.mem_nhds hq₀_U)).differentiableAt (by simp)).hasFDerivAt
  have hDlam : HasFDerivAt lam (fderiv ℝ lam q₀) q₀ :=
    ((contDiffAt_lamLocal hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple).differentiableAt
      (by simp)).hasFDerivAt
  have hd_lhs1 := ((ContinuousLinearMap.apply ℝ ℝ v).comp
    (radialDirichletForm n R)).hasFDerivAt.comp q₀ hDE
  have hd_pot1 := ((radialPotentialFormOp hn hR hp hpn).hasFDerivAt (x := q₀)).clm_apply hDE
  have hd_lhs2 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q₀ hd_pot1
  have hinner_v : HasFDerivAt (fun q ↦ ⟪J (uUnit q), J v⟫_ℝ)
      (((innerSL ℝ (J v)).comp J).comp (fderiv ℝ uUnit q₀)) q₀ := by
    have hfun : (fun q ↦ ⟪J (uUnit q), J v⟫_ℝ) = fun q ↦ (innerSL ℝ (J v)) (J (uUnit q)) := by
      ext q; simp [real_inner_comm]
    rw [hfun]; exact ((innerSL ℝ (J v)).comp J).hasFDerivAt.comp q₀ hDE
  have hev : ((fun q ↦ radialDirichletForm n R (uUnit q) v) +
      fun q ↦ radialPotentialFormOp hn hR hp hpn q (uUnit q) v) =ᶠ[𝓝 q₀]
        (lam * fun q ↦ ⟪J (uUnit q), J v⟫_ℝ) := by
    filter_upwards [hU_open.mem_nhds hq₀_U] with q hq
    have h1 := hunit_eig q hq v; rw [radialForm_apply] at h1
    simpa only [Pi.add_apply, Pi.mul_apply, radialPotentialFormOp_apply, radialPotentialForm_apply]
      using h1
  have heq := ContinuousLinearMap.ext_iff.mp
    ((hd_lhs1.add hd_lhs2).unique ((hDlam.mul hinner_v).congr_of_eventuallyEq hev)) h
  have hbase_u : uUnit q₀ = E₀ := eigUnitLocal_self hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  have hbase_l : lam q₀ = lam₀ := lamLocal_self hn hR hp hpn q₀ lam₀ E₀ hnorm hEig hsimple
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply, smul_apply, radialPotentialFormOp_apply, innerSL_apply_apply,
    smul_eq_mul, hbase_u, hbase_l] at heq
  rw [real_inner_comm (J (fderiv ℝ uUnit q₀ h)) (J v)] at heq
  rw [radialForm_apply, ← radialPotentialForm_apply hn hR hp hpn]
  dsimp only [J, lam, uUnit] at heq; dsimp only [z]; linarith

end SimpleEigenpair

end Papers.arxiv_2609_16481

end
