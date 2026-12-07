module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Conic KKT Theory, Smooth-to-Conic Reduction, and Complementarity Curves

Establishes the convex and Clarke normal cone characterizations for proper cones, the equivalence
between smooth nonlinear programming (MFCQ, primal-dual KKT solutions, and adjoint state outputs)
and parametric conic programming under RCQ, the repaired joint MFCQ implication together with a
semialgebraic counterexample to the literal omission of inactive multiplier vanishing, and time
differentiation of complementarity along smooth curves for `arXiv:2603.26503` (2026-04-22
snapshot) under standard Lean axioms.

## Main declarations

- `convexNormalCone_properCone_eq`, `clarkeNormalCone_properCone_eq`: normal cone to a proper cone
  via polarity and complementarity.
- `contDiff_toConic_conC`, `hasMFCQ_iff_toConic_hasRCQ`, `mem_primalDualSol_iff_toConic`,
  `asmOutputSet_eq_toConic`, `cea_adjoint_eq_neg_partialGradX`: smooth-to-conic reduction and Céa
  stationarity identity.
- `jointMFCQRepaired_of_hasMFCQ`, `jointRCQ_of_hasRCQ`,
  `exists_smoothStandingAssumptions_not_unrepairedJointMFCQ`: joint constraint qualifications and
  counterexample without inactive complementarity.
- `complementarity_hasDerivAt_eq_zero`, `complementarity_deriv_eq_zero_on`,
  `complementarity_deriv_eq_zero`: vanishing of cross inner products of derivatives along
  complementary curves in a proper cone and its polar.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Remark 2.2 (`paper.tex:404–412`), Equation (2.8) (`paper.tex:464–466`).
  - Lemma 4.2 (`paper.tex:686–689`), Lemma 4.3 (`paper.tex:697–699`), Lemma 4.8
    (`paper.tex:785–789`).

## Formalization notes

- Remark 2.2 (`paper.tex:404–412`) omits the condition $\lambda_i = 0$ for inactive inequality
  indices $i \notin I(x, \theta)$; `jointMFCQRepaired_of_hasMFCQ` proves the repaired joint
  implication and `exists_smoothStandingAssumptions_not_unrepairedJointMFCQ` exhibits a smooth
  semialgebraic counterexample satisfying all standing assumptions where the literal statement
  fails.
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### Normal Cone of a Proper Cone -/

section NormalCone

/-- The convex normal cone to a proper cone `K` at a point `z ∈ K` consists of all polar vectors
orthogonal to `z`. -/
theorem convexNormalCone_properCone_eq {m : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) :
    VariationalAnalysis.convexNormalCone (K : Set (EuclideanSpace ℝ (Fin m))) z =
      {lam ∈ K.polar | ⟪z, lam⟫_ℝ = 0} := by
  ext lam
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_ofPred_eq,
    ProperCone.mem_polar_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun ⟨hpol, hcomp⟩ ↦ ⟨hz, fun y hy ↦ ?_⟩⟩
  · have h0 : 0 ≤ ⟪z, lam⟫_ℝ := by
      have h := hle 0 K.zero_mem; rw [zero_sub, inner_neg_right, real_inner_comm] at h; linarith
    have h2 : ⟪z, lam⟫_ℝ ≤ 0 := by
      have h := hle ((2 : ℝ) • z) (K.smul_mem hz (by norm_num))
      rwa [show (2 : ℝ) • z - z = z by module, real_inner_comm] at h
    refine ⟨fun w hw ↦ ?_, le_antisymm h2 h0⟩
    have h := hle (w + z) (K.add_mem hw hz)
    rwa [add_sub_cancel_right, real_inner_comm] at h
  · rw [inner_sub_right]
    rw [real_inner_comm] at hcomp
    rw [hcomp, sub_zero, real_inner_comm]
    exact hpol y hy

/-- The Clarke normal cone to a proper cone `K` at `z ∈ K` coincides with the polar-complementarity
set `{lam ∈ K.polar | ⟪z, lam⟫_ℝ = 0}`. -/
theorem clarkeNormalCone_properCone_eq {m : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) :
    VariationalAnalysis.clarkeNormalCone (K : Set (EuclideanSpace ℝ (Fin m))) z =
      {lam ∈ K.polar | ⟪z, lam⟫_ℝ = 0} := by
  rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone K.convex hz,
    convexNormalCone_properCone_eq K hz]

end NormalCone

/-! ### Smooth-to-Conic Equivalence and Joint Constraint Qualifications -/

section SmoothToConic

private noncomputable def prodToEuclAdd (m p : ℕ) : (Eucl m × Eucl p) ≃L[ℝ] Eucl (m + p) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl m) (Eucl p)).symm.trans
    (euclAddIso m p).toContinuousLinearEquiv

private lemma prodToEuclAdd_apply {m p : ℕ} (a : Eucl m) (b : Eucl p) :
    prodToEuclAdd m p (a, b) = euclAddIso m p (WithLp.toLp 2 (a, b)) := rfl

private lemma inner_euclAddIso_toLp {m p : ℕ} (a : Eucl m) (b : Eucl p) (ξ : Eucl (m + p)) :
    ⟪euclAddIso m p (WithLp.toLp 2 (a, b)), ξ⟫_ℝ =
      ⟪a, ((euclAddIso m p).symm ξ).fst⟫_ℝ + ⟪b, ((euclAddIso m p).symm ξ).snd⟫_ℝ := by
  conv_lhs => rw [← (euclAddIso m p).apply_symm_apply ξ, LinearIsometryEquiv.inner_map_map]
  exact WithLp.prod_inner_apply (WithLp.toLp 2 (a, b)) ((euclAddIso m p).symm ξ)

/-- If `P.ineqG` and `P.eqH` are `C¹`, then the block constraint map `P.toConic.conC` is `C¹`. -/
theorem contDiff_toConic_conC {n q m p : ℕ} {P : ParamNLP n q m p}
    (hG : ContDiff ℝ 1 P.ineqG) (hH : ContDiff ℝ 1 P.eqH) :
    ContDiff ℝ 1 P.toConic.conC := by
  rw [P.toConic_conC]; exact (prodToEuclAdd m p).contDiff.comp (hG.prodMk hH)

private lemma hasFDerivAt_toConic_conC {n q m p : ℕ} {P : ParamNLP n q m p} {z : JointSpace n q}
    (hG : DifferentiableAt ℝ P.ineqG z) (hH : DifferentiableAt ℝ P.eqH z) :
    HasFDerivAt P.toConic.conC
      ((prodToEuclAdd m p).toContinuousLinearMap.comp
        ((fderiv ℝ P.ineqG z).prod (fderiv ℝ P.eqH z))) z := by
  rw [P.toConic_conC]
  exact (prodToEuclAdd m p).hasFDerivAt.comp z (hG.hasFDerivAt.prodMk hH.hasFDerivAt)

private lemma fderiv_toConic_conC_adjoint {n q m p : ℕ} {P : ParamNLP n q m p} {z : JointSpace n q}
    (hG : DifferentiableAt ℝ P.ineqG z) (hH : DifferentiableAt ℝ P.eqH z) (ξ : Eucl (m + p)) :
    (fderiv ℝ P.toConic.conC z).adjoint ξ =
      (fderiv ℝ P.ineqG z).adjoint (((euclAddIso m p).symm ξ).fst) +
        (fderiv ℝ P.eqH z).adjoint (((euclAddIso m p).symm ξ).snd) := by
  rw [(hasFDerivAt_toConic_conC hG hH).fderiv]
  apply ext_inner_right ℝ; intro d
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, prodToEuclAdd_apply]
  rw [real_inner_comm _ ξ, inner_euclAddIso_toLp,
    real_inner_comm _ (((euclAddIso m p).symm ξ).fst),
    real_inner_comm _ (((euclAddIso m p).symm ξ).snd)]

private lemma partialFDerivX_toConic_conC_adjoint {n q m p : ℕ} {P : ParamNLP n q m p}
    {x : Eucl n} {θ : Eucl q} (hG : DifferentiableAt ℝ P.ineqG (toJoint x θ))
    (hH : DifferentiableAt ℝ P.eqH (toJoint x θ)) (ξ : Eucl (m + p)) :
    (partialFDerivX P.toConic.conC x θ).adjoint ξ =
      (partialFDerivX P.ineqG x θ).adjoint (((euclAddIso m p).symm ξ).fst) +
        (partialFDerivX P.eqH x θ).adjoint (((euclAddIso m p).symm ξ).snd) := by
  have hadj := fderiv_toConic_conC_adjoint hG hH ξ
  rw [fderiv_adjoint_eq_toJoint (hasFDerivAt_toConic_conC hG hH).differentiableAt,
    fderiv_adjoint_eq_toJoint hG, fderiv_adjoint_eq_toJoint hH, ← toJoint_add, toJoint_inj] at hadj
  exact hadj.1

private lemma partialGradX_coord_eq_adjoint_single {n q m : ℕ} {G : JointSpace n q → Eucl m}
    {x : Eucl n} {θ : Eucl q} (hG : DifferentiableAt ℝ G (toJoint x θ)) (i : Fin m) :
    partialGradX (fun z ↦ (G z).ofLp i) x θ =
      (partialFDerivX G x θ).adjoint (EuclideanSpace.single i (1 : ℝ)) := by
  rw [partialGradX_def]
  have hGx : HasFDerivAt (fun x' ↦ G (toJoint x' θ)) (partialFDerivX G x θ) x := by
    rw [partialFDerivX_def]
    exact (hG.comp x (hasFDerivAt_toJoint_left x θ).differentiableAt).hasFDerivAt
  rw [show (fun x' ↦ (G (toJoint x' θ)).ofLp i) =
      fun x' ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (G (toJoint x' θ)) from by
    funext x'; simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]]
  have hf := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x hGx
  have hclm : InnerProductSpace.toDual ℝ (Eucl n)
      ((partialFDerivX G x θ).adjoint (EuclideanSpace.single i (1 : ℝ))) =
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (partialFDerivX G x θ) := by
    ext u
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hclm ▸ hf)).gradient

private lemma partialFDerivX_adjoint_eq_sum_partialGradX {n q m : ℕ} {G : JointSpace n q → Eucl m}
    {x : Eucl n} {θ : Eucl q} (hG : DifferentiableAt ℝ G (toJoint x θ)) (lam : Eucl m) :
    (partialFDerivX G x θ).adjoint lam =
      ∑ i : Fin m, lam.ofLp i • partialGradX (fun z ↦ (G z).ofLp i) x θ := by
  conv_lhs => rw [show lam = ∑ i : Fin m, lam.ofLp i • EuclideanSpace.single i (1 : ℝ) from by
    ext j; simp [Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, partialGradX_coord_eq_adjoint_single hG i]

private lemma inner_nonpos_nonneg_eq_zero_iff {m : ℕ} {g lam : Eucl m}
    (hg : ∀ i : Fin m, g.ofLp i ≤ 0) (hlam : ∀ i : Fin m, 0 ≤ lam.ofLp i) :
    ⟪g, lam⟫_ℝ = 0 ↔ ∀ i : Fin m, g.ofLp i ≠ 0 → lam.ofLp i = 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (hg i)]
  refine ⟨fun h i hgi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    simp only [RCLike.inner_apply, conj_trivial, mul_eq_zero] at hi
    exact hi.resolve_right hgi
  · simp only [RCLike.inner_apply, conj_trivial, mul_eq_zero]
    exact if hgi : g.ofLp i = 0 then Or.inr hgi else Or.inl (h i hgi)

/-- Equivalence between the Mangasarian–Fromovitz constraint qualification for a `C¹` nonlinear
program `P` and Robinson's constraint qualification for its conic reformulation `P.toConic`. -/
theorem hasMFCQ_iff_toConic_hasRCQ {n q m p : ℕ} {P : ParamNLP n q m p}
    (hG : ContDiff ℝ 1 P.ineqG) (hH : ContDiff ℝ 1 P.eqH)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin q)) :
    P.HasMFCQ x θ ↔ P.toConic.HasRCQ x θ := by
  have hGd := (hG.differentiable one_ne_zero) (toJoint x θ)
  have hHd := (hH.differentiable one_ne_zero) (toJoint x θ)
  have hfeas_iff : P.IsFeasible x θ ↔ P.toConic.conC (toJoint x θ) ∈ P.toConic.coneK := by
    rw [← P.mem_feasibleSet_iff, ← P.toConic_feasibleSet, ParamConicProgram.mem_feasibleSet_iff]
  rw [ParamNLP.hasMFCQ_iff, ParamConicProgram.hasRCQ_iff]
  constructor
  · rintro ⟨hfeas, hmfcq⟩
    refine ⟨hfeas_iff.mp hfeas, fun ξ hξ_pol hcomp hadj ↦ ?_⟩
    set lam : Eucl m := ((euclAddIso m p).symm ξ).fst
    set mu : Eucl p := ((euclAddIso m p).symm ξ).snd
    have hlam_nn : ∀ i : Fin m, 0 ≤ lam.ofLp i := fun i ↦ by
      rw [P.toConic_coneK, mem_coneOrthantEq_polar_iff] at hξ_pol; simpa [lam] using hξ_pol i
    obtain ⟨hG_le, hH0⟩ := P.isFeasible_iff.mp hfeas
    have hcompG : ⟪P.ineqG (toJoint x θ), lam⟫_ℝ = 0 := by
      rwa [P.toConic_conC, inner_euclAddIso_toLp, hH0, inner_zero_left, add_zero] at hcomp
    have hinact : ∀ i : Fin m, i ∉ P.activeSet x θ → lam.ofLp i = 0 := fun i hi ↦
      (inner_nonpos_nonneg_eq_zero_iff hG_le hlam_nn).mp hcompG i
        (by simpa [ParamNLP.mem_activeSet_iff] using hi)
    rw [partialFDerivX_toConic_conC_adjoint hGd hHd,
      partialFDerivX_adjoint_eq_sum_partialGradX hGd] at hadj
    have hsum_eq : (∑ i : Fin m, lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ) =
        ∑ i : Fin m, by
          classical
          exact if i ∈ P.activeSet x θ then
            lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        classical by_cases hi : i ∈ P.activeSet x θ <;> simp [hi, hinact i]
    rw [hsum_eq] at hadj
    obtain ⟨hmu0, hact0⟩ := hmfcq lam mu (fun i _ ↦ hlam_nn i) hadj
    have hlam0 : lam = 0 := by
      ext i; by_cases hi : i ∈ P.activeSet x θ <;> simp [hact0 i, hinact i, hi]
    exact (euclAddIso m p).symm.injective
      (((WithLp.ofLp_injective 2) (Prod.ext hlam0 hmu0)).trans (map_zero _).symm)
  · rintro ⟨hcon, hrcq⟩
    have hfeas := hfeas_iff.mpr hcon
    refine ⟨hfeas, fun lam mu hlam_act hsum ↦ ?_⟩
    classical
    let lam' : Eucl m := (euclToFin m).symm fun i ↦ if i ∈ P.activeSet x θ then lam.ofLp i else 0
    let ξ : Eucl (m + p) := euclAddIso m p (WithLp.toLp 2 (lam', mu))
    have hξ_symm : (euclAddIso m p).symm ξ = WithLp.toLp 2 (lam', mu) :=
      (euclAddIso m p).symm_apply_apply _
    have hlam'_nn : ∀ i : Fin m, 0 ≤ lam'.ofLp i := fun i ↦ by
      dsimp only [lam']; rw [euclToFin_symm_apply]
      split_ifs with hi
      · exact hlam_act i hi
      · exact le_rfl
    have hξ_pol : ξ ∈ P.toConic.coneK.polar := by
      rw [P.toConic_coneK, mem_coneOrthantEq_polar_iff]; intro i; simpa [ξ] using hlam'_nn i
    obtain ⟨hG_le, hH0⟩ := P.isFeasible_iff.mp hfeas
    have hcomp : ⟪P.toConic.conC (toJoint x θ), ξ⟫_ℝ = 0 := by
      rw [P.toConic_conC, inner_euclAddIso_toLp, hξ_symm, hH0, inner_zero_left, add_zero]
      refine (inner_nonpos_nonneg_eq_zero_iff hG_le hlam'_nn).mpr fun i hi ↦ ?_
      have hni : i ∉ P.activeSet x θ := by rwa [ParamNLP.mem_activeSet_iff]
      dsimp only [lam']; rw [euclToFin_symm_apply]; simp [hni]
    have hadj : (partialFDerivX P.toConic.conC x θ).adjoint ξ = 0 := by
      rw [partialFDerivX_toConic_conC_adjoint hGd hHd, hξ_symm]
      change (partialFDerivX P.ineqG x θ).adjoint lam' + (partialFDerivX P.eqH x θ).adjoint mu = 0
      rw [partialFDerivX_adjoint_eq_sum_partialGradX hGd]
      convert hsum using 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [lam']; rw [euclToFin_symm_apply]; split_ifs <;> simp
    have hpair0 : WithLp.toLp 2 (lam', mu) = 0 := by
      rw [← hξ_symm, hrcq ξ hξ_pol hcomp hadj, map_zero]
    have hlam'0 : lam' = 0 := congrArg Prod.fst (congrArg WithLp.ofLp hpair0)
    refine ⟨congrArg Prod.snd (congrArg WithLp.ofLp hpair0), fun i hi ↦ ?_⟩
    have hi0 := congrArg (fun z : Eucl m ↦ z.ofLp i) hlam'0
    dsimp only [lam'] at hi0
    rw [euclToFin_symm_apply] at hi0
    simp only [hi, ↓reduceIte] at hi0
    exact hi0

/-- Equivalence between smooth primal-dual KKT solutions of `P` and conic primal-dual solutions of
`P.toConic` relative to the singleton gradient field `{gradient P.objF ·}`. -/
theorem mem_primalDualSol_iff_toConic {n q m p : ℕ} {P : ParamNLP n q m p}
    (hF : ContDiff ℝ 1 P.objF) (hG : ContDiff ℝ 1 P.ineqG) (hH : ContDiff ℝ 1 P.eqH)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin q)} :
    (x, lam, mu) ∈ P.primalDualSol θ ↔
      WithLp.toLp 2 (x, euclAddIso m p (WithLp.toLp 2 (lam, mu))) ∈
        P.toConic.primalDualSol (fun z ↦ {gradient P.objF z}) θ := by
  have hFd := (hF.differentiable one_ne_zero) (toJoint x θ)
  have hGd := (hG.differentiable one_ne_zero) (toJoint x θ)
  have hHd := (hH.differentiable one_ne_zero) (toJoint x θ)
  have hpfield : partialField (fun z ↦ {gradient P.objF z}) x θ = {partialGradX P.objF x θ} := by
    ext v; rw [mem_partialField_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rw [Set.mem_singleton_iff, gradient_eq_toJoint hFd, toJoint_inj] at hw; exact hw.1
    · subst hv; exact ⟨partialGradTheta P.objF x θ,
        by rw [Set.mem_singleton_iff, gradient_eq_toJoint hFd]⟩
  set ξ : Eucl (m + p) := euclAddIso m p (WithLp.toLp 2 (lam, mu))
  have hξ_symm : (euclAddIso m p).symm ξ = WithLp.toLp 2 (lam, mu) :=
    (euclAddIso m p).symm_apply_apply _
  rw [ParamNLP.mem_primalDualSol_iff, ParamConicProgram.mem_primalDualSol_iff]
  change (x ∈ P.primalSol θ ∧ (∀ i : Fin m, 0 ≤ lam.ofLp i) ∧
      ⟪P.ineqG (toJoint x θ), lam⟫_ℝ = 0 ∧
      partialGradX P.objF x θ + (partialFDerivX P.ineqG x θ).adjoint lam +
        (partialFDerivX P.eqH x θ).adjoint mu = 0) ↔
    x ∈ P.toConic.primalSol θ ∧ ξ ∈ P.toConic.multMap (fun z ↦ {gradient P.objF z}) x θ
  rw [P.toConic_primalSol, ParamConicProgram.mem_multMap_iff, P.toConic_coneK,
    mem_coneOrthantEq_polar_iff, hpfield, convexHull_singleton, Set.singleton_add_singleton,
    Set.mem_singleton_iff, partialFDerivX_toConic_conC_adjoint hGd hHd, hξ_symm]
  refine and_congr_right fun hx_sol ↦ ?_
  have hH0 : P.eqH (toJoint x θ) = 0 := (P.isFeasible_iff.mp (P.mem_primalSol_iff.mp hx_sol).1).2
  have hpol_iff : (∀ i : Fin m, 0 ≤ ξ.ofLp (Fin.castAdd p i)) ↔ ∀ i : Fin m, 0 ≤ lam.ofLp i :=
    forall_congr' fun i ↦ by simp [ξ]
  have hcomp_iff :
      ⟪ξ, P.toConic.conC (toJoint x θ)⟫_ℝ = 0 ↔ ⟪P.ineqG (toJoint x θ), lam⟫_ℝ = 0 := by
    rw [real_inner_comm, P.toConic_conC, inner_euclAddIso_toLp, hξ_symm, hH0,
      inner_zero_left, add_zero]; rfl
  rw [hpol_iff, hcomp_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  change partialGradX P.objF x θ + (partialFDerivX P.ineqG x θ).adjoint lam +
      (partialFDerivX P.eqH x θ).adjoint mu = 0 ↔
    0 = partialGradX P.objF x θ +
      ((partialFDerivX P.ineqG x θ).adjoint lam + (partialFDerivX P.eqH x θ).adjoint mu)
  rw [add_assoc, eq_comm]

/-- For a `C¹` nonlinear program `P`, the smooth adjoint state output set coincides with the conic
adjoint state output set of `P.toConic` relative to `{gradient P.objF ·}`. -/
theorem asmOutputSet_eq_toConic {n q m p : ℕ} {P : ParamNLP n q m p}
    (hF : ContDiff ℝ 1 P.objF) (hG : ContDiff ℝ 1 P.ineqG) (hH : ContDiff ℝ 1 P.eqH)
    (θ : EuclideanSpace ℝ (Fin q)) :
    P.asmOutputSet θ = P.toConic.asmOutputSet (fun z ↦ {gradient P.objF z}) θ := by
  ext u
  rw [ParamNLP.mem_asmOutputSet_iff, ParamConicProgram.mem_asmOutputSet_iff]
  constructor
  · rintro ⟨x, lam, mu, hpd, rfl⟩
    have hFd := (hF.differentiable one_ne_zero) (toJoint x θ)
    have hGd := (hG.differentiable one_ne_zero) (toJoint x θ)
    have hHd := (hH.differentiable one_ne_zero) (toJoint x θ)
    refine ⟨x, euclAddIso m p (WithLp.toLp 2 (lam, mu)),
      (mem_primalDualSol_iff_toConic hF hG hH).mp hpd, ?_⟩
    rw [convexHull_singleton, Set.singleton_add_singleton, Set.mem_singleton_iff,
      gradient_eq_toJoint hFd, fderiv_toConic_conC_adjoint hGd hHd,
      (euclAddIso m p).symm_apply_apply]
    change toJoint 0 (P.asmMap x lam mu θ) =
      toJoint (partialGradX P.objF x θ) (partialGradTheta P.objF x θ) +
        ((fderiv ℝ P.ineqG (toJoint x θ)).adjoint lam +
          (fderiv ℝ P.eqH (toJoint x θ)).adjoint mu)
    rw [fderiv_adjoint_eq_toJoint hGd, fderiv_adjoint_eq_toJoint hHd, ← toJoint_add, ← toJoint_add,
      ← add_assoc, ← add_assoc, (ParamNLP.mem_primalDualSol_iff.mp hpd).2.2.2, ← P.asmMap_def]
  · rintro ⟨x, ξ, hpd_con, hu⟩
    have hFd := (hF.differentiable one_ne_zero) (toJoint x θ)
    have hGd := (hG.differentiable one_ne_zero) (toJoint x θ)
    have hHd := (hH.differentiable one_ne_zero) (toJoint x θ)
    set lam : Eucl m := ((euclAddIso m p).symm ξ).fst
    set mu : Eucl p := ((euclAddIso m p).symm ξ).snd
    have hpd : (x, lam, mu) ∈ P.primalDualSol θ := by
      rw [mem_primalDualSol_iff_toConic hF hG hH]
      have hξ_eq : euclAddIso m p (WithLp.toLp 2 (lam, mu)) = ξ :=
        (euclAddIso m p).apply_symm_apply ξ
      simpa only [hξ_eq] using hpd_con
    refine ⟨x, lam, mu, hpd, ?_⟩
    rw [convexHull_singleton, Set.singleton_add_singleton, Set.mem_singleton_iff,
      gradient_eq_toJoint hFd, fderiv_toConic_conC_adjoint hGd hHd,
      fderiv_adjoint_eq_toJoint hGd, fderiv_adjoint_eq_toJoint hHd,
      ← toJoint_add, ← toJoint_add, toJoint_inj] at hu
    rw [P.asmMap_def, add_assoc]; exact hu.2

/-- Céa's stationarity identity for any smooth primal-dual KKT tuple `(x, lam, mu)`. -/
theorem cea_adjoint_eq_neg_partialGradX {n q m p : ℕ} {P : ParamNLP n q m p}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin q)}
    (hpd : (x, lam, mu) ∈ P.primalDualSol θ) :
    (partialFDerivX P.ineqG x θ).adjoint lam + (partialFDerivX P.eqH x θ).adjoint mu =
      -partialGradX P.objF x θ := by
  have hstat := (ParamNLP.mem_primalDualSol_iff.mp hpd).2.2.2
  rw [add_assoc] at hstat; exact eq_neg_of_add_eq_zero_right hstat

/-- If MFCQ holds at `(x, θ)` for `C¹` constraints `P.ineqG` and `P.eqH`, then the repaired joint
MFCQ holds at `(x, θ)`. -/
theorem jointMFCQRepaired_of_hasMFCQ {n q m p : ℕ} {P : ParamNLP n q m p}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    (hG : ContDiff ℝ 1 P.ineqG) (hH : ContDiff ℝ 1 P.eqH) (hmfcq : P.HasMFCQ x θ) :
    P.JointMFCQRepaired x θ := by
  rw [ParamNLP.jointMFCQRepaired_def]
  intro lam mu hact_nn hinact hadj
  have hGd := (hG.differentiable one_ne_zero) (toJoint x θ)
  have hHd := (hH.differentiable one_ne_zero) (toJoint x θ)
  rw [fderiv_adjoint_eq_toJoint hGd, fderiv_adjoint_eq_toJoint hHd, ← toJoint_add,
    ← toJoint_zero, toJoint_inj] at hadj
  have hxadj := hadj.1
  rw [partialFDerivX_adjoint_eq_sum_partialGradX hGd] at hxadj
  have hsum_eq : (∑ i : Fin m, lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ) =
      ∑ i : Fin m, by
        classical
        exact if i ∈ P.activeSet x θ then
          lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x θ else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      classical by_cases hi : i ∈ P.activeSet x θ <;> simp [hi, hinact i]
  rw [hsum_eq] at hxadj
  obtain ⟨hmu0, hact0⟩ := (ParamNLP.hasMFCQ_iff.mp hmfcq).2 lam mu hact_nn hxadj
  refine ⟨hmu0, ?_⟩
  ext i; by_cases hi : i ∈ P.activeSet x θ <;> simp [hact0 i, hinact i, hi]

/-- Robinson's constraint qualification in `x` implies the joint `(x, θ)` Robinson constraint
qualification for any `C¹` conic constraint map. -/
theorem jointRCQ_of_hasRCQ {n q m : ℕ} {P : ParamConicProgram n q m}
    {x : EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin q)}
    (hC : ContDiff ℝ 1 P.conC) (hrcq : P.HasRCQ x θ) :
    ∀ lam ∈ P.coneK.polar, ⟪P.conC (toJoint x θ), lam⟫_ℝ = 0 →
      (fderiv ℝ P.conC (toJoint x θ)).adjoint lam = 0 → lam = 0 := by
  intro lam hpol hcomp hadj
  rw [fderiv_adjoint_eq_toJoint ((hC.differentiable one_ne_zero) (toJoint x θ)), ← toJoint_zero,
    toJoint_inj] at hadj
  exact (ParamConicProgram.hasRCQ_iff.mp hrcq).2 lam hpol hcomp hadj.1

private noncomputable def unrepairedCounterexNLP : ParamNLP 1 1 1 1 where
  objF := fun _ ↦ 0
  ineqG := fun z ↦ EuclideanSpace.single 0 (-(z.fst.ofLp 0) + z.snd.ofLp 0 - 1)
  eqH := fun z ↦ EuclideanSpace.single 0 (z.fst.ofLp 0 - z.snd.ofLp 0)

private lemma jointToFin_one_one_apply_zero (z : JointSpace 1 1) :
    jointToFin 1 1 z 0 = z.fst.ofLp 0 := by
  conv_lhs => rw [← toJoint_fst_snd z]
  have happ := congrFun (jointToFin_toJoint z.fst z.snd) (Fin.castAdd 1 (0 : Fin 1))
  rwa [Fin.append_left] at happ

private lemma jointToFin_one_one_apply_one (z : JointSpace 1 1) :
    jointToFin 1 1 z 1 = z.snd.ofLp 0 := by
  conv_lhs => rw [← toJoint_fst_snd z]
  have happ := congrFun (jointToFin_toJoint z.fst z.snd) (Fin.natAdd 1 (0 : Fin 1))
  rwa [Fin.append_right] at happ

private lemma jointToFin_symm_one_one_fst (v : Fin (1 + 1) → ℝ) :
    (((jointToFin 1 1).symm v).fst).ofLp 0 = v 0 := by
  rw [← jointToFin_one_one_apply_zero, ContinuousLinearEquiv.apply_symm_apply]

private lemma jointToFin_symm_one_one_snd (v : Fin (1 + 1) → ℝ) :
    (((jointToFin 1 1).symm v).snd).ofLp 0 = v 1 := by
  rw [← jointToFin_one_one_apply_one, ContinuousLinearEquiv.apply_symm_apply]

/-- Concrete smooth semialgebraic nonlinear program satisfying all standing assumptions and MFCQ at
`(0, 0)` for which the literal statement `UnrepairedJointMFCQ` (omitting `λ_i = 0` on inactive
inequality constraints) fails. -/
theorem exists_smoothStandingAssumptions_not_unrepairedJointMFCQ :
    ∃ P : ParamNLP 1 1 1 1,
      SmoothStandingAssumptions P ∧ P.HasMFCQ 0 0 ∧ ¬ P.UnrepairedJointMFCQ 0 0 := by
  set P := unrepairedCounterexNLP
  set O := Real.semialgebraicOMinimalStructure
  have hfeas_eq : ∀ (θ x : Eucl 1), P.IsFeasible x θ ↔ x = θ := fun θ x ↦ by
    rw [ParamNLP.isFeasible_iff]
    refine ⟨fun ⟨_, hH0⟩ ↦ ?_, fun h ↦ ?_⟩
    · ext i; fin_cases i
      have h0 := congrArg (fun w : Eucl 1 ↦ w.ofLp 0) hH0
      change x.ofLp 0 - θ.ofLp 0 = 0 at h0
      exact sub_eq_zero.mp h0
    · subst h
      exact ⟨fun i ↦ by fin_cases i; simp [P, unrepairedCounterexNLP],
        by ext i; fin_cases i; simp [P, unrepairedCounterexNLP]⟩
  have hmfcq_all : ∀ θ x, P.IsFeasible x θ → P.HasMFCQ x θ := fun θ x hfeas ↦ by
    have hxθ : x = θ := (hfeas_eq θ x).mp hfeas
    subst hxθ; rw [ParamNLP.hasMFCQ_iff]
    refine ⟨hfeas, fun lam mu _ hsum ↦ ?_⟩
    have hno_act : ∀ i : Fin 1, i ∉ P.activeSet x x := fun i hi ↦ by
      fin_cases i; rw [ParamNLP.mem_activeSet_iff] at hi; simp [P, unrepairedCounterexNLP] at hi
    classical
    have hsum0 : (∑ i : Fin 1,
        if i ∈ P.activeSet x x then
          lam.ofLp i • partialGradX (fun z ↦ (P.ineqG z).ofLp i) x x else (0 : Eucl 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [hno_act i, ↓reduceIte]
    rw [hsum0, zero_add] at hsum
    have hfderivH : partialFDerivX P.eqH x x = ContinuousLinearMap.id ℝ (Eucl 1) := by
      rw [partialFDerivX_def, show (fun x' ↦ P.eqH (toJoint x' x)) = fun x' ↦ x' - x from by
        funext x'; ext i; fin_cases i; simp [P, unrepairedCounterexNLP]]
      exact ((hasFDerivAt_id x).sub_const x).fderiv
    rw [hfderivH, ContinuousLinearMap.adjoint_id] at hsum
    exact ⟨hsum, fun i hi ↦ (hno_act i hi).elim⟩
  refine ⟨P, ?_, hmfcq_all 0 0 ((hfeas_eq 0 0).mpr rfl), ?_⟩
  · let π0 : JointSpace 1 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 2)).comp (jointToFin 1 1).toContinuousLinearMap
    let π1 : JointSpace 1 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (1 : Fin 2)).comp (jointToFin 1 1).toContinuousLinearMap
    have hproj_fst : ContDiff ℝ 1 (fun z : JointSpace 1 1 ↦ z.fst.ofLp 0) := by
      rw [show (fun z : JointSpace 1 1 ↦ z.fst.ofLp 0) = π0 from
        funext fun z ↦ (jointToFin_one_one_apply_zero z).symm]; exact π0.contDiff
    have hproj_snd : ContDiff ℝ 1 (fun z : JointSpace 1 1 ↦ z.snd.ofLp 0) := by
      rw [show (fun z : JointSpace 1 1 ↦ z.snd.ofLp 0) = π1 from
        funext fun z ↦ (jointToFin_one_one_apply_one z).symm]; exact π1.contDiff
    have hsingle : ContDiff ℝ 1 (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
      rw [show (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
          fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from by
        funext r; ext i; fin_cases i; simp]; exact contDiff_id.smul contDiff_const
    have hU : O.IsDefinable (Set.univ : Set (Fin (1 + 1) → ℝ)) :=
      Real.OMinimalStructure.IsDefinable.univ O (1 + 1)
    have hG_def : IsDefinableMapIn O (jointToFin 1 1) (euclToFin 1) P.ineqG := by
      rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
      refine ⟨hU, fun i ↦ ?_⟩; fin_cases i
      exact (((Real.OMinimalStructure.IsDefinableFun.proj hU 0).neg.add
        (Real.OMinimalStructure.IsDefinableFun.proj hU 1)).sub
        (Real.OMinimalStructure.IsDefinableFun.const hU 1)).congr fun v _ ↦ by
        simp [P, unrepairedCounterexNLP, jointToFin_symm_one_one_fst, jointToFin_symm_one_one_snd]
    have hH_def : IsDefinableMapIn O (jointToFin 1 1) (euclToFin 1) P.eqH := by
      rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
      refine ⟨hU, fun i ↦ ?_⟩; fin_cases i
      exact ((Real.OMinimalStructure.IsDefinableFun.proj hU 0).sub
        (Real.OMinimalStructure.IsDefinableFun.proj hU 1)).congr fun v _ ↦ by
        simp [P, unrepairedCounterexNLP, jointToFin_symm_one_one_fst, jointToFin_symm_one_one_snd]
    have hsol_eq : ∀ θ, P.primalSol θ = {θ} := fun θ ↦ by
      ext x; rw [ParamNLP.mem_primalSol_iff, Set.mem_singleton_iff, hfeas_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ le_rfl⟩⟩
    have hloc_bdd : IsLocallyBoundedMap P.primalSol := by
      rw [isLocallyBoundedMap_iff]; intro θ
      refine ⟨Metric.ball θ 1, Metric.ball_mem_nhds θ zero_lt_one, ‖θ‖ + 1, by positivity,
        fun θ' hθ' v hv ↦ ?_⟩
      rw [hsol_eq θ', Set.mem_singleton_iff] at hv; subst hv
      rw [Metric.mem_ball, dist_eq_norm] at hθ'
      have htri := norm_add_le (v - θ) θ; rw [sub_add_cancel] at htri; linarith
    rw [smoothStandingAssumptions_iff, smoothStandingAssumptionsGen_iff]
    exact ⟨contDiff_const, hsingle.comp ((hproj_fst.neg.add hproj_snd).sub contDiff_const),
      hsingle.comp (hproj_fst.sub hproj_snd),
      isDefinableFunIn_iff.mpr (Real.OMinimalStructure.IsDefinableFun.const hU 0),
      hG_def, hH_def, hmfcq_all,
      fun θ ↦ by rw [hsol_eq θ]; exact Set.singleton_nonempty θ, hloc_bdd⟩
  · let zero1 : Eucl 1 := 0
    let e1 : Eucl 1 := EuclideanSpace.single 0 (1 : ℝ)
    rw [ParamNLP.unrepairedJointMFCQ_def]; intro hunrep
    have hno_act : ∀ i ∈ P.activeSet zero1 zero1, 0 ≤ e1.ofLp i := fun i hi ↦ by
      fin_cases i; rw [ParamNLP.mem_activeSet_iff] at hi
      simp [P, unrepairedCounterexNLP, zero1] at hi
    let L : JointSpace 1 1 →L[ℝ] Eucl 1 :=
      (ContinuousLinearMap.fst ℝ (Eucl 1) (Eucl 1) -
        ContinuousLinearMap.snd ℝ (Eucl 1) (Eucl 1)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl 1) (Eucl 1)).toContinuousLinearMap
    have hfH : fderiv ℝ P.eqH (toJoint zero1 zero1) = L := by
      rw [show P.eqH = L from by funext z; ext i; fin_cases i; simp [P, unrepairedCounterexNLP, L]]
      exact L.fderiv
    have hfG : fderiv ℝ P.ineqG (toJoint zero1 zero1) = -L := by
      rw [show P.ineqG = fun z ↦ -L z - e1 from by
        funext z; ext i; fin_cases i; simp [P, unrepairedCounterexNLP, L, e1]; ring]
      exact (L.hasFDerivAt.neg.sub_const e1).fderiv
    have hadj0 : (fderiv ℝ P.ineqG (toJoint zero1 zero1)).adjoint e1 +
        (fderiv ℝ P.eqH (toJoint zero1 zero1)).adjoint e1 = 0 := by
      rw [hfG, hfH, map_neg, neg_apply, neg_add_cancel]
    have h := congrArg (fun w : Eucl 1 ↦ w.ofLp 0) (hunrep e1 e1 hno_act hadj0).1
    simp [e1] at h

end SmoothToConic

/-! ### Complementarity Along Differentiable Curves -/

section ComplementarityCurves

/-- Local `HasDerivAt` version of curve complementarity: if `z s ∈ K` and `lam s ∈ N_K(z s)` on a
neighborhood `U ∈ 𝓝 t`, and `z`, `lam` have derivatives `z'`, `lam'` at `t`, then both cross inner
products `⟪lam', z t⟫_ℝ` and `⟪lam t, z'⟫_ℝ` vanish. -/
theorem complementarity_hasDerivAt_eq_zero {m : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    {z lam : ℝ → EuclideanSpace ℝ (Fin m)} {U : Set ℝ} {t : ℝ}
    {z' lam' : EuclideanSpace ℝ (Fin m)} (hU : U ∈ 𝓝 t)
    (hmem : ∀ s ∈ U, z s ∈ K ∧ lam s ∈ K.polar ∧
      lam s ∈ VariationalAnalysis.convexNormalCone (K : Set (EuclideanSpace ℝ (Fin m))) (z s))
    (hz' : HasDerivAt z z' t) (hlam' : HasDerivAt lam lam' t) :
    ⟪lam', z t⟫_ℝ = 0 ∧ ⟪lam t, z'⟫_ℝ = 0 := by
  obtain ⟨hzt, hlamt, hnormt⟩ := hmem t (mem_of_mem_nhds hU)
  rw [convexNormalCone_properCone_eq K hzt, Set.mem_ofPred_eq] at hnormt
  have hcomp_t : ⟪lam t, z t⟫_ℝ = 0 := by rw [real_inner_comm, hnormt.2]
  refine ⟨?_, ?_⟩
  · have hd : HasDerivAt (fun s ↦ ⟪lam s, z t⟫_ℝ) ⟪lam', z t⟫_ℝ t := by
      simpa using hlam'.inner ℝ (hasDerivAt_const t (z t))
    have hmax : IsLocalMax (fun s ↦ ⟪lam s, z t⟫_ℝ) t := by
      filter_upwards [hU] with s hs
      change ⟪lam s, z t⟫_ℝ ≤ ⟪lam t, z t⟫_ℝ
      rw [hcomp_t, real_inner_comm]
      exact ProperCone.mem_polar_iff.mp (hmem s hs).2.1 (z t) hzt
    exact IsLocalMax.hasDerivAt_eq_zero hmax hd
  · have hd : HasDerivAt (fun s ↦ ⟪lam t, z s⟫_ℝ) ⟪lam t, z'⟫_ℝ t := by
      simpa using (hasDerivAt_const t (lam t)).inner ℝ hz'
    have hmax : IsLocalMax (fun s ↦ ⟪lam t, z s⟫_ℝ) t := by
      filter_upwards [hU] with s hs
      change ⟪lam t, z s⟫_ℝ ≤ ⟪lam t, z t⟫_ℝ
      rw [hcomp_t, real_inner_comm]
      exact ProperCone.mem_polar_iff.mp hlamt (z s) (hmem s hs).1
    exact IsLocalMax.hasDerivAt_eq_zero hmax hd

/-- Open-set `C¹` version of curve complementarity on an open subset `U ⊆ ℝ`. -/
theorem complementarity_deriv_eq_zero_on {m : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    {z lam : ℝ → EuclideanSpace ℝ (Fin m)} {U : Set ℝ} (hU : IsOpen U)
    (hz_diff : ContDiffOn ℝ 1 z U) (hlam_diff : ContDiffOn ℝ 1 lam U)
    (hmem : ∀ s ∈ U, z s ∈ K ∧ lam s ∈ K.polar ∧
      lam s ∈ VariationalAnalysis.convexNormalCone (K : Set (EuclideanSpace ℝ (Fin m))) (z s))
    {t : ℝ} (ht : t ∈ U) :
    ⟪deriv lam t, z t⟫_ℝ = 0 ∧ ⟪lam t, deriv z t⟫_ℝ = 0 :=
  complementarity_hasDerivAt_eq_zero K (hU.mem_nhds ht) hmem
    (((hz_diff.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht)).hasDerivAt)
    (((hlam_diff.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht)).hasDerivAt)

/-- Global `C¹` complementarity along curves: if `z : ℝ → K` and `lam : ℝ → K.polar` are `C¹` with
`lam t ∈ N_K(z t)` for all `t`, then `⟪deriv lam t, z t⟫_ℝ = 0` and `⟪lam t, deriv z t⟫_ℝ = 0`. -/
theorem complementarity_deriv_eq_zero {m : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)))
    {z lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz_diff : ContDiff ℝ 1 z) (hlam_diff : ContDiff ℝ 1 lam)
    (hK : ∀ t, z t ∈ K) (hpol : ∀ t, lam t ∈ K.polar)
    (hnorm : ∀ t,
      lam t ∈ VariationalAnalysis.convexNormalCone (K : Set (EuclideanSpace ℝ (Fin m))) (z t))
    (t : ℝ) :
    ⟪deriv lam t, z t⟫_ℝ = 0 ∧ ⟪lam t, deriv z t⟫_ℝ = 0 :=
  complementarity_deriv_eq_zero_on K isOpen_univ hz_diff.contDiffOn hlam_diff.contDiffOn
    (fun s _ ↦ ⟨hK s, hpol s, hnorm s⟩) (Set.mem_univ t)

end ComplementarityCurves

/-- Subsequence extraction from a `Filter.Frequently` predicate starting at index `N`. -/
theorem exists_strictMono_of_frequently {P : ℕ → Prop} (h : ∃ᶠ k in atTop, P k) (N : ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, N ≤ ψ j ∧ P (ψ j) := by
  rw [Filter.frequently_atTop] at h
  choose g hg_ge hg_P using fun m ↦ h (max m N)
  refine ⟨Nat.rec (g 0) fun _ prev ↦ g (prev + 1),
    strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ N).trans (hg_ge _)),
    fun j ↦ ?_⟩
  cases j with
  | zero => exact ⟨(le_max_right 0 N).trans (hg_ge 0), hg_P 0⟩
  | succ j => exact ⟨(le_max_right _ N).trans (hg_ge _), hg_P _⟩

/-- Continuity of the canonical product-to-`JointSpace` embedding. -/
theorem continuous_toJoint {n q : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin q) ↦
      toJoint p.1 p.2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).symm.continuous

/-- Joint continuity of the partial Fréchet derivative adjoint `(partialFDerivX C x θ).adjoint w`
for a `C¹` mapping `C : JointSpace n q → EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_partialFDerivX_adjoint {n q m : ℕ}
    {C : JointSpace n q → EuclideanSpace ℝ (Fin m)} (hC : ContDiff ℝ 1 C) :
    Continuous (fun p :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m) ↦
      (partialFDerivX C p.1 p.2.1).adjoint p.2.2) := by
  rw [show (fun p : Eucl n × Eucl q × Eucl m ↦ (partialFDerivX C p.1 p.2.1).adjoint p.2.2) =
      fun p ↦ ((fderiv ℝ C (toJoint p.1 p.2.1)).adjoint p.2.2).fst from funext fun ⟨x, θ, w⟩ ↦ by
    rw [fderiv_adjoint_eq_toJoint ((hC.differentiable one_ne_zero) (toJoint x θ)), toJoint_fst]]
  have hfst : Continuous (fun z : JointSpace n q ↦ z.fst) :=
    (ContinuousLinearMap.fst ℝ (Eucl n) (Eucl q)).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Eucl n) (Eucl q)).continuous
  have hadj := ContinuousLinearMap.adjoint.continuous.comp (hC.continuous_fderiv one_ne_zero)
  have hjoint : Continuous (fun p : Eucl n × Eucl q × Eucl m ↦ toJoint p.1 p.2.1) :=
    continuous_toJoint.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact hfst.comp (isBoundedBilinearMap_apply.continuous.comp
    ((hadj.comp hjoint).prodMk (continuous_snd.comp continuous_snd)))

end Papers.arxiv_2603_26503
