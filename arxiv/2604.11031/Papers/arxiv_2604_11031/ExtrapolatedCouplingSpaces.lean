module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.CoupledSemigroup

import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.LinearPMap.SmulSub
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

/-!
# Extrapolated Coupling Spaces $Z$, $Z_{-1, A}$, and $Z_{-1, \mathcal{A}}$

Formalization of the first half of Section 4 of `arXiv:2604.11031v1` (eqs. `(4.3a)`–`(4.8)`):
the general extrapolated Yosida limit operator `extrapLimitOp`, the Greiner
domain Banach space $Z = D(\tilde{A})$ (`GreinerDomain`) and its spectral-parameter independence
(`greinerNorm_equiv`),
and the extrapolated Greiner Banach spaces $Z_{-1, A}$ (`ZExtrapolatedUncoupled`) and
$Z_{-1, \mathcal{A}}$ (`ZExtrapolatedCoupled`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11031.extrapLimitApprox`, `Papers.arxiv_2604_11031.extrapLimitOp`
* `Papers.arxiv_2604_11031.coupledShift`, `Papers.arxiv_2604_11031.GreinerDomain`,
  `Papers.arxiv_2604_11031.greinerNorm_equiv`
* `Papers.arxiv_2604_11031.greinerToBaseCLM`, `Papers.arxiv_2604_11031.greinerTraceGCLM`,
  `Papers.arxiv_2604_11031.greinerCouplingPCLM`, `Papers.arxiv_2604_11031.greinerTildeACLM`
* `Papers.arxiv_2604_11031.ZExtrapolated`, `Papers.arxiv_2604_11031.ZExtrapolatedUncoupled`,
  `Papers.arxiv_2604_11031.ZExtrapolatedCoupled`

## Source correspondence

* `Yassine_ISS.tex`, Section 4 (eqs. `(4.3a)`–`(4.8)`).

## Formalization notes

None in this module (see `CoupledBoundaryControl.lean` for the `(4.16)` $W_{-1, A}$ analysis).
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

section ExtrapolatedResolventHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma resolventEquiv_sub_eq (S : StronglyContinuousSemigroup X) {μ ν : ℝ}
    (hμ : μ ∈ S.generator.resolventSet) (hν : ν ∈ S.generator.resolventSet)
    (z : ExtrapolationSpace S) :
    ExtrapolationSpace.resolventEquiv S μ hμ z =
      ExtrapolationSpace.resolventEquiv S ν hν z +
        (ν - μ) • S.generator.resolvent μ (ExtrapolationSpace.resolventEquiv S ν hν z) := by
  have hfun : (ExtrapolationSpace.resolventEquiv S μ hμ).toContinuousLinearMap =
      (ExtrapolationSpace.resolventEquiv S ν hν).toContinuousLinearMap +
        (ν - μ) • (S.generator.resolvent μ).comp
          (ExtrapolationSpace.resolventEquiv S ν hν).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext <| congrFun <|
      (ExtrapolationSpace.denseRange_embed S).equalizer (by fun_prop) (by fun_prop) <|
        funext fun x ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ExtrapolationSpace.resolventEquiv_embed, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    exact eq_add_of_sub_eq' (LinearPMap.resolvent_sub_resolvent_apply hμ hν x)
  exact congrArg (fun L : ExtrapolationSpace S →L[ℝ] X ↦ L z) hfun

theorem resolvent_comm_resolventEquiv (S : StronglyContinuousSemigroup X) {μ ν : ℝ}
    (hμ : μ ∈ S.generator.resolventSet) (hν : ν ∈ S.generator.resolventSet)
    (z : ExtrapolationSpace S) :
    S.generator.resolvent μ (ExtrapolationSpace.resolventEquiv S ν hν z) =
      S.generator.resolvent ν (ExtrapolationSpace.resolventEquiv S μ hμ z) := by
  have hfun : (S.generator.resolvent μ).comp
        (ExtrapolationSpace.resolventEquiv S ν hν).toContinuousLinearMap =
      (S.generator.resolvent ν).comp
        (ExtrapolationSpace.resolventEquiv S μ hμ).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext <| congrFun <|
      (ExtrapolationSpace.denseRange_embed S).equalizer (by fun_prop) (by fun_prop) <|
        funext fun x ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ExtrapolationSpace.resolventEquiv_embed]
    exact congrArg (fun L : X →L[ℝ] X ↦ L x) (LinearPMap.resolvent_comm hμ hν)
  exact congrArg (fun L : ExtrapolationSpace S →L[ℝ] X ↦ L z) hfun

theorem tendsto_smul_resolvent_atTop_base (S : StronglyContinuousSemigroup X) (x : X) :
    Tendsto (fun μ : ℝ ↦ μ • S.generator.resolvent μ x) atTop (𝓝 x) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  refine (S.tendsto_smul_resolventFun_apply hb x).congr' ?_
  filter_upwards [eventually_gt_atTop ω] with μ hμ
  rw [S.generator_resolvent_eq hb hμ, S.resolventFun_of_lt hb hμ]

private lemma mem_extrapolated_domain_iff (S : StronglyContinuousSemigroup X) (D : Submodule ℝ X)
    (hD : ∀ {a : ℝ}, a ∈ S.generator.resolventSet → ∀ x : X, S.generator.resolvent a x ∈ D)
    {s μ : ℝ} (hs : s ∈ S.generator.resolventSet) (hμ : μ ∈ S.generator.resolventSet)
    (z : ExtrapolationSpace S) :
    ExtrapolationSpace.resolventEquiv S s hs z ∈ D ↔
      ExtrapolationSpace.resolventEquiv S μ hμ z ∈ D := by
  constructor <;> intro hz
  · rw [resolventEquiv_sub_eq S hμ hs z]
    exact D.add_mem hz (D.smul_mem _ (hD hμ _))
  · rw [resolventEquiv_sub_eq S hs hμ z]
    exact D.add_mem hz (D.smul_mem _ (hD hs _))

/-- Approximant $\lambda \mapsto \mathrm{embed}_{S_2}(\lambda R(\lambda, S_{1,-1}) z)$ used to
define the identification operators $J^A$ and $J^{\mathcal{A}}$. -/
def extrapLimitApprox (S₁ S₂ : StronglyContinuousSemigroup X) (sb₁ : EReal)
    (hmem₁ : ∀ {lam : ℝ}, sb₁ < (lam : EReal) → lam ∈ S₁.generator.resolventSet)
    (z : ExtrapolationSpace S₁) (lam : ℝ) : ExtrapolationSpace S₂ := by
  classical
  exact if hlam : sb₁ < (lam : EReal) then
    ExtrapolationSpace.embed S₂ (lam • ExtrapolationSpace.resolventEquiv S₁ lam (hmem₁ hlam) z)
  else 0

theorem extrapLimitApprox_of_lt (S₁ S₂ : StronglyContinuousSemigroup X) (sb₁ : EReal)
    (hmem₁ : ∀ {lam : ℝ}, sb₁ < (lam : EReal) → lam ∈ S₁.generator.resolventSet)
    (z : ExtrapolationSpace S₁) {lam : ℝ} (hlam : sb₁ < (lam : EReal)) :
    extrapLimitApprox S₁ S₂ sb₁ hmem₁ z lam =
      ExtrapolationSpace.embed S₂
        (lam • ExtrapolationSpace.resolventEquiv S₁ lam (hmem₁ hlam) z) := by
  classical simp [extrapLimitApprox, hlam]

/-- Identification operator $z \mapsto \lim_{\lambda \to +\infty} \mathrm{embed}_{S_2}(\lambda
R(\lambda, S_{1,-1}) z)$ as a `LinearPMap` between extrapolation spaces. -/
def extrapLimitOp (S₁ S₂ : StronglyContinuousSemigroup X) (sb₁ : EReal)
    (hmem₁ : ∀ {lam : ℝ}, sb₁ < (lam : EReal) → lam ∈ S₁.generator.resolventSet) :
    ExtrapolationSpace S₁ →ₗ.[ℝ] ExtrapolationSpace S₂ where
  domain :=
    { carrier := {z | ∃ w : ExtrapolationSpace S₂,
        Tendsto (extrapLimitApprox S₁ S₂ sb₁ hmem₁ z) atTop (𝓝 w)}
      zero_mem' := ⟨0, tendsto_const_nhds.congr fun lam ↦ by
        classical dsimp [extrapLimitApprox]; split_ifs <;> simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
        refine ⟨w₁ + w₂, (hw₁.add hw₂).congr fun lam ↦ ?_⟩
        classical dsimp [extrapLimitApprox]; split_ifs <;> simp [map_add, smul_add]
      smul_mem' := by
        rintro c z ⟨w, hw⟩
        refine ⟨c • w, (tendsto_const_nhds.smul hw).congr fun lam ↦ ?_⟩
        classical dsimp [extrapLimitApprox]
        by_cases hlam : sb₁ < (lam : EReal)
        · rw [dite_eq_left hlam, dite_eq_left hlam, map_smul, map_smul, map_smul, map_smul,
            smul_comm]
        · simp [hlam] }
  toFun :=
    { toFun := fun z ↦ z.2.choose
      map_add' := fun z₁ z₂ ↦ tendsto_nhds_unique (z₁ + z₂).2.choose_spec <|
        (z₁.2.choose_spec.add z₂.2.choose_spec).congr fun lam ↦ by
          classical dsimp [extrapLimitApprox]; split_ifs <;> simp [map_add, smul_add]
      map_smul' := fun c z ↦ tendsto_nhds_unique (c • z).2.choose_spec <|
        (tendsto_const_nhds.smul z.2.choose_spec).congr fun lam ↦ by
          classical dsimp [extrapLimitApprox]
          by_cases hlam : sb₁ < (lam : EReal)
          · rw [dite_eq_left hlam, dite_eq_left hlam, map_smul, map_smul, map_smul, map_smul,
              smul_comm]
          · simp [hlam] }

theorem extrapLimitOp_tendsto {S₁ S₂ : StronglyContinuousSemigroup X} {sb₁ : EReal}
    {hmem₁ : ∀ {lam : ℝ}, sb₁ < (lam : EReal) → lam ∈ S₁.generator.resolventSet}
    (z : (extrapLimitOp S₁ S₂ sb₁ hmem₁).domain) :
    Tendsto (extrapLimitApprox S₁ S₂ sb₁ hmem₁ z.1) atTop (𝓝 (extrapLimitOp S₁ S₂ sb₁ hmem₁ z)) :=
  z.2.choose_spec

theorem extrapLimitOp_eq_of_tendsto {S₁ S₂ : StronglyContinuousSemigroup X} {sb₁ : EReal}
    {hmem₁ : ∀ {lam : ℝ}, sb₁ < (lam : EReal) → lam ∈ S₁.generator.resolventSet}
    {z : ExtrapolationSpace S₁} {w : ExtrapolationSpace S₂}
    (hw : Tendsto (extrapLimitApprox S₁ S₂ sb₁ hmem₁ z) atTop (𝓝 w)) :
    ∃ hz : z ∈ (extrapLimitOp S₁ S₂ sb₁ hmem₁).domain,
      extrapLimitOp S₁ S₂ sb₁ hmem₁ ⟨z, hz⟩ = w :=
  ⟨⟨w, hw⟩, tendsto_nhds_unique (extrapLimitOp_tendsto ⟨z, ⟨w, hw⟩⟩) hw⟩

theorem extrapLimitOp_embed {S₁ S₂ : StronglyContinuousSemigroup X} {sb₁ : EReal}
    {hmem₁ : ∀ {lam : ℝ}, sb₁ < (lam : EReal) → lam ∈ S₁.generator.resolventSet}
    (hb : ∀ᶠ lam : ℝ in atTop, sb₁ < (lam : EReal)) (x : X) :
    ∃ hx : ExtrapolationSpace.embed S₁ x ∈ (extrapLimitOp S₁ S₂ sb₁ hmem₁).domain,
      extrapLimitOp S₁ S₂ sb₁ hmem₁ ⟨ExtrapolationSpace.embed S₁ x, hx⟩ =
        ExtrapolationSpace.embed S₂ x := by
  refine extrapLimitOp_eq_of_tendsto ?_
  have ht := ((ExtrapolationSpace.embed S₂).continuous.tendsto x).comp
    (tendsto_smul_resolvent_atTop_base S₁ x)
  refine ht.congr' ?_
  filter_upwards [hb] with lam hlam
  classical dsimp [extrapLimitApprox, Function.comp_def]
  rw [dite_eq_left hlam, ExtrapolationSpace.resolventEquiv_embed]

end ExtrapolatedResolventHelpers

section ExtrapolatedCouplingSpaces

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
  {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}

/-! ### 1. Canonical Shift and Greiner Domain Banach Space $Z = D(\tilde{A})$ -/

/-- Canonical common spectral shift
$s = \max(\lambda_0, \lambda_1) + 1 > s(\mathcal{A}) \ge s(A)$. -/
def coupledShift (hca : BoundaryCouplingAssumptions tildeA G P) : ℝ :=
  max hca.lambda0 hca.lambda1 + 1

theorem spectralBound_kerOp_lt_coupledShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    spectralBound (kerOp tildeA G) < (coupledShift hca : EReal) :=
  lt_trans hca.spectralBound_lt_lambda0 (EReal.coe_lt_coe_iff.mpr (by
    dsimp [coupledShift]; linarith [le_max_left hca.lambda0 hca.lambda1]))

theorem lambda1_le_coupledShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    hca.lambda1 ≤ coupledShift hca := by
  dsimp [coupledShift]; linarith [le_max_right hca.lambda0 hca.lambda1]

theorem gelfandRadius_pdCLM_coupledShift_lt_one
    (hca : BoundaryCouplingAssumptions tildeA G P) :
    gelfandRadius (hca.pdCLM (coupledShift hca) (spectralBound_kerOp_lt_coupledShift hca)) < 1 :=
  hca.gelfandRadius_pdCLM_lt_one_of_le (lambda1_le_coupledShift hca)

theorem spectralBound_coupledOp_lt_coupledShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    spectralBound (coupledOp tildeA G P) < (coupledShift hca : EReal) :=
  (hca.spectralBound_coupledOp_lt_iff (coupledShift hca)).mpr
    ⟨spectralBound_kerOp_lt_coupledShift hca, gelfandRadius_pdCLM_coupledShift_lt_one hca⟩

/-- Identification of the coupled semigroup generator with `kerOp tildeA (G - P)`. -/
theorem coupledSemigroup_generator_eq_kerOp (hca : BoundaryCouplingAssumptions tildeA G P) :
    hca.coupledSemigroup.generator = kerOp tildeA (G - P) :=
  hca.coupledSemigroup_generator.trans (coupledOp_def tildeA G P)

theorem invOneSub_pdCLM_identities (hca : BoundaryCouplingAssumptions tildeA G P) {s : ℝ}
    (hs_A : spectralBound (kerOp tildeA G) < (s : EReal))
    (hr : gelfandRadius (hca.pdCLM s hs_A) < 1) (v : Y) :
    (invOneSub (hca.pdCLM s hs_A) v - hca.pdCLM s hs_A (invOneSub (hca.pdCLM s hs_A) v) = v) ∧
      (invOneSub (hca.pdCLM s hs_A) (v - hca.pdCLM s hs_A v) = v) ∧
      (v + hca.pdCLM s hs_A (invOneSub (hca.pdCLM s hs_A) v) = invOneSub (hca.pdCLM s hs_A) v) ∧
      (v + invOneSub (hca.pdCLM s hs_A) (hca.pdCLM s hs_A v) = invOneSub (hca.pdCLM s hs_A) v) := by
  have hu := isUnit_one_sub_and_inv_nonneg_of_gelfandRadius_lt_one
    (fun _ hy ↦ hca.pdCLM_nonneg hs_A hy) hr
  have h1 : invOneSub (hca.pdCLM s hs_A) v - hca.pdCLM s hs_A (invOneSub (hca.pdCLM s hs_A) v) =
      v := congrArg (fun L : Y →L[ℝ] Y ↦ L v) hu.2.1
  have h2 : invOneSub (hca.pdCLM s hs_A) (v - hca.pdCLM s hs_A v) = v :=
    congrArg (fun L : Y →L[ℝ] Y ↦ L v) hu.2.2.1
  have h3 : v + hca.pdCLM s hs_A (invOneSub (hca.pdCLM s hs_A) v) =
      invOneSub (hca.pdCLM s hs_A) v := by rw [add_comm]; exact (eq_add_of_sub_eq' h1).symm
  have hcomm : invOneSub (hca.pdCLM s hs_A) (hca.pdCLM s hs_A v) =
      hca.pdCLM s hs_A (invOneSub (hca.pdCLM s hs_A) v) := by
    rw [map_sub] at h2; exact sub_right_inj.mp (h2.trans h1.symm)
  exact ⟨h1, h2, h3, by rw [hcomm, h3]⟩

theorem coupledResolvent_toDomain_eq (hca : BoundaryCouplingAssumptions tildeA G P) {lam : ℝ}
    (hlam_C : spectralBound (coupledOp tildeA G P) < (lam : EReal)) (x : X) :
    (⟨(coupledOp tildeA G P).resolvent lam x,
      (mem_coupledOp_domain_iff tildeA G P).mp
        (LinearPMap.resolvent_mem_domain
          ((hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hlam_C).1)
          x) |>.1⟩ : tildeA.domain) =
      ⟨(kerOp tildeA G).resolvent lam x,
        (mem_kerOp_domain_iff tildeA G).mp
          (LinearPMap.resolvent_mem_domain
            (hca.mem_resolventSet_kerOp ((hca.spectralBound_coupledOp_lt_iff lam).mp hlam_C).1)
            x) |>.1⟩ +
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G lam
        (hca.mem_resolventSet_kerOp ((hca.spectralBound_coupledOp_lt_iff lam).mp hlam_C).1)
        (invOneSub (hca.pdCLM lam ((hca.spectralBound_coupledOp_lt_iff lam).mp hlam_C).1)
          (hca.prCLM lam ((hca.spectralBound_coupledOp_lt_iff lam).mp hlam_C).1 x)) := by
  obtain ⟨hlam_A, hr⟩ := (hca.spectralBound_coupledOp_lt_iff lam).mp hlam_C
  exact Subtype.ext (congrArg (fun L : X →L[ℝ] X ↦ L x) (hca.resolvent_coupledOp hlam_A hr))

/-- The Greiner domain Banach space $Z = D(\tilde{A})$ equipped with the norm induced by
$z \mapsto ((\lambda_0 I - \tilde{A}) z, G z) \in L^2(X \times Y)$, which is equivalent to the
infimum norm on $Z := D(\tilde{A})$ (Section 4) and independent of $\lambda_0 > s(A)$. -/
@[ext]
structure GreinerDomain (hca : BoundaryCouplingAssumptions tildeA G P) where
  /-- Underlying element of `tildeA.domain`. -/
  toDomain : tildeA.domain

namespace GreinerDomain

variable {hca : BoundaryCouplingAssumptions tildeA G P}

/-- Underlying bijection `GreinerDomain hca ≃ tildeA.domain`. -/
@[expose] def toDomainEquiv (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca ≃ tildeA.domain where
  toFun := GreinerDomain.toDomain
  invFun := GreinerDomain.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (GreinerDomain hca) := (toDomainEquiv hca).addCommGroup
instance instModule : Module ℝ (GreinerDomain hca) := (toDomainEquiv hca).addEquiv.module ℝ

@[simp] theorem toDomain_zero : (0 : GreinerDomain hca).toDomain = 0 := by rfl
@[simp] theorem toDomain_add (a b : GreinerDomain hca) :
    (a + b).toDomain = a.toDomain + b.toDomain := by rfl
@[simp] theorem toDomain_neg (a : GreinerDomain hca) : (-a).toDomain = -a.toDomain := by rfl
@[simp] theorem toDomain_sub (a b : GreinerDomain hca) :
    (a - b).toDomain = a.toDomain - b.toDomain := by rfl
@[simp] theorem toDomain_smul (c : ℝ) (a : GreinerDomain hca) :
    (c • a).toDomain = c • a.toDomain := by rfl

/-- Linear isomorphism $z \mapsto ((\mu I - \tilde{A}) z, G z)$ between `GreinerDomain hca` and
`WithLp 2 (X × Y)` for any $\mu > s(A)$. -/
@[expose] def decompEquivAt (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    GreinerDomain hca ≃ₗ[ℝ] WithLp 2 (X × Y) where
  toFun z := WithLp.toLp 2 (μ • (z.toDomain : X) - tildeA z.toDomain, G z.toDomain)
  invFun p :=
    let hμ_res := hca.mem_resolventSet_kerOp hμ
    ⟨⟨(kerOp tildeA G).resolvent μ p.fst,
        (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res p.fst) |>.1⟩ +
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res p.snd⟩
  map_add' a b := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp only [toDomain_add, Submodule.coe_add, tildeA.map_add, smul_add, WithLp.ofLp_add,
        Prod.fst_add]
      abel
    · simp only [toDomain_add, G.map_add, WithLp.ofLp_add, Prod.snd_add]
  map_smul' c a := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp only [toDomain_smul, SetLike.val_smul, tildeA.map_smul, RingHom.id_apply,
        WithLp.ofLp_smul, Prod.smul_fst, smul_sub]
      rw [smul_comm]
    · simp only [toDomain_smul, G.map_smul, RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_snd]
  left_inv z := by
    apply GreinerDomain.ext; apply Subtype.ext
    have hμ_res := hca.mem_resolventSet_kerOp hμ
    let d := dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res (G z.toDomain)
    let w : tildeA.domain := z.toDomain - d
    have hw_ker : (w : X) ∈ (kerOp tildeA G).domain := (mem_kerOp_domain_iff tildeA G).mpr
      ⟨w.2, by change G (z.toDomain - d) = 0; rw [G.map_sub, gamma_dirichletLinearMapOfResolvent,
        sub_self]⟩
    have hcalc : μ • (z.toDomain : X) - tildeA z.toDomain =
        μ • (w : X) - kerOp tildeA G ⟨w.1, hw_ker⟩ := by
      rw [kerOp_apply, show (⟨w.1, _⟩ : tildeA.domain) = z.toDomain - d from Subtype.ext rfl,
        tildeA.map_sub, tildeA_dirichletLinearMapOfResolvent,
        show (w : X) = (z.toDomain : X) - (d : X) from rfl, smul_sub]
      abel
    change (kerOp tildeA G).resolvent μ (μ • (z.toDomain : X) - tildeA z.toDomain) + (d : X) = _
    rw [hcalc, LinearPMap.resolvent_smul_sub_apply hμ_res ⟨w.1, hw_ker⟩]
    exact sub_add_cancel (z.toDomain : X) (d : X)
  right_inv p := by
    apply WithLp.ofLp_injective 2
    have hμ_res := hca.mem_resolventSet_kerOp hμ
    have hx_mem := (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res p.fst)
    let x : tildeA.domain := ⟨(kerOp tildeA G).resolvent μ p.fst, hx_mem.1⟩
    let d := dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res p.snd
    apply Prod.ext
    · change μ • ((x : X) + (d : X)) - tildeA (x + d) = p.fst
      rw [smul_add, tildeA.map_add, tildeA_dirichletLinearMapOfResolvent]
      have hres := LinearPMap.smul_sub_apply_resolvent hμ_res p.fst
      rw [show kerOp tildeA G ⟨x.1, _⟩ = tildeA x from rfl] at hres
      change μ • (x : X) + μ • (d : X) - (tildeA x + μ • (d : X)) = p.fst
      rw [← hres]; abel
    · change G (x + d) = p.snd
      rw [G.map_add, hx_mem.2, zero_add, gamma_dirichletLinearMapOfResolvent]

/-- Canonical linear equivalence `GreinerDomain hca ≃ₗ[ℝ] WithLp 2 (X × Y)` at `hca.lambda0`. -/
@[expose] def decompEquiv (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca ≃ₗ[ℝ] WithLp 2 (X × Y) :=
  decompEquivAt hca hca.lambda0 hca.spectralBound_lt_lambda0

instance instNormedAddCommGroup : NormedAddCommGroup (GreinerDomain hca) :=
  NormedAddCommGroup.induced (GreinerDomain hca) (WithLp 2 (X × Y))
    (decompEquiv hca) (decompEquiv hca).injective

instance instNormedSpace : NormedSpace ℝ (GreinerDomain hca) :=
  NormedSpace.induced ℝ (GreinerDomain hca) (WithLp 2 (X × Y)) (decompEquiv hca)

/-- Canonical linear isometry equivalence `GreinerDomain hca ≃ₗᵢ[ℝ] WithLp 2 (X × Y)`. -/
@[expose] def decompLi (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca ≃ₗᵢ[ℝ] WithLp 2 (X × Y) where
  toLinearEquiv := decompEquiv hca
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (GreinerDomain hca) :=
  ((decompLi hca).isometry.isUniformInducing.completeSpace_congr
    (decompLi hca).surjective).mpr inferInstance

theorem norm_eq (z : GreinerDomain hca) :
    ‖z‖ = Real.sqrt (‖hca.lambda0 • (z.toDomain : X) - tildeA z.toDomain‖ ^ 2 +
      ‖G z.toDomain‖ ^ 2) := by
  change ‖decompEquiv hca z‖ = _; rw [WithLp.prod_norm_eq_of_L2]; rfl

end GreinerDomain

/-- Canonical linear equivalence `GreinerDomain hca ≃ₗ[ℝ] WithLp 2 (X × Y)`. -/
abbrev greinerDecompEquiv (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca ≃ₗ[ℝ] WithLp 2 (X × Y) :=
  GreinerDomain.decompEquiv hca

/-- Continuous inclusion `GreinerDomain hca →L[ℝ] X` sending `z` to `(z.toDomain : X)`. -/
def greinerToBaseCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca →L[ℝ] X :=
  let h0 := hca.spectralBound_lt_lambda0
  (((kerOp tildeA G).resolvent hca.lambda0).comp (WithLp.fstL 2 ℝ X Y) +
      (hca.dirichletCLM hca.lambda0 h0).comp (WithLp.sndL 2 ℝ X Y)).comp
    (GreinerDomain.decompLi hca).toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =]
theorem greinerToBaseCLM_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : GreinerDomain hca) : greinerToBaseCLM hca z = (z.toDomain : X) :=
  congrArg (fun u : GreinerDomain hca ↦ (u.toDomain : X))
    ((GreinerDomain.decompEquiv hca).symm_apply_apply z)

theorem greinerToBaseCLM_injective (hca : BoundaryCouplingAssumptions tildeA G P) :
    Function.Injective (greinerToBaseCLM hca) := fun _ _ h ↦
  GreinerDomain.ext (Subtype.ext (by simpa only [greinerToBaseCLM_apply hca] using h))

/-- Bounded boundary trace operator `G : GreinerDomain hca →L[ℝ] Y`. -/
@[expose] def greinerTraceGCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca →L[ℝ] Y :=
  (WithLp.sndL 2 ℝ X Y).comp
    (GreinerDomain.decompLi hca).toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =]
theorem greinerTraceGCLM_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : GreinerDomain hca) : greinerTraceGCLM hca z = G z.toDomain := by rfl

/-- Bounded coupling operator `P : GreinerDomain hca →L[ℝ] Y`, realized via
$P z = P R(\lambda_0, A)(\lambda_0 I - \tilde{A}) z + P D_{\lambda_0} G z$. -/
def greinerCouplingPCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca →L[ℝ] Y :=
  let h0 := hca.spectralBound_lt_lambda0
  ((hca.prCLM hca.lambda0 h0).comp (WithLp.fstL 2 ℝ X Y) +
      (hca.pdCLM hca.lambda0 h0).comp (WithLp.sndL 2 ℝ X Y)).comp
    (GreinerDomain.decompLi hca).toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =]
theorem greinerCouplingPCLM_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : GreinerDomain hca) : greinerCouplingPCLM hca z = P z.toDomain := by
  have hdom : z.toDomain = ((GreinerDomain.decompEquiv hca).symm
      (GreinerDomain.decompEquiv hca z)).toDomain :=
    congrArg GreinerDomain.toDomain ((GreinerDomain.decompEquiv hca).symm_apply_apply z).symm
  conv_rhs => rw [hdom]
  change hca.prCLM hca.lambda0 hca.spectralBound_lt_lambda0
        (hca.lambda0 • (z.toDomain : X) - tildeA z.toDomain) +
      hca.pdCLM hca.lambda0 hca.spectralBound_lt_lambda0 (G z.toDomain) = P (_ + _)
  rw [P.map_add]; rfl

/-- Bounded maximal operator $\tilde{A} : Z \toL[\mathbb{R}] X$ on `GreinerDomain hca`. -/
def greinerTildeACLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    GreinerDomain hca →L[ℝ] X :=
  hca.lambda0 • greinerToBaseCLM hca -
    (WithLp.fstL 2 ℝ X Y).comp
      (GreinerDomain.decompLi hca).toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =]
theorem greinerTildeACLM_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : GreinerDomain hca) : greinerTildeACLM hca z = tildeA z.toDomain := by
  change hca.lambda0 • greinerToBaseCLM hca z -
      (hca.lambda0 • (z.toDomain : X) - tildeA z.toDomain) = tildeA z.toDomain
  rw [greinerToBaseCLM_apply]; abel

/-- Continuous embedding of the graph space $X_1 = \mathrm{graph}(A)$ into $Z = D(\tilde{A})$. -/
def kerDomainToGreinerCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    (kerOp tildeA G).graph →L[ℝ] GreinerDomain hca :=
  (GreinerDomain.decompLi hca).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      ((LinearPMap.graphSmulSub (kerOp tildeA G) hca.lambda0).prod 0))

@[grind =]
theorem kerDomainToGreinerCLM_toBase (hca : BoundaryCouplingAssumptions tildeA G P)
    (g : (kerOp tildeA G).graph) :
    greinerToBaseCLM hca (kerDomainToGreinerCLM hca g) = (g : X × X).1 := by
  obtain ⟨x, hx1, hx2⟩ := (kerOp tildeA G).mem_graph_iff.mp g.2
  simp only [greinerToBaseCLM, kerDomainToGreinerCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, add_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply, zero_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, LinearPMap.graphSmulSub_apply]
  rw [map_zero, add_zero, ← hx1, ← hx2]
  exact LinearPMap.resolvent_smul_sub_apply
    (hca.mem_resolventSet_kerOp hca.spectralBound_lt_lambda0) x

/-- Continuous linear isomorphism `GreinerDomain hca ≃L[ℝ] WithLp 2 (X × Y)` at any $\mu > s(A)$. -/
def GreinerDomain.decompCLEAt (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    GreinerDomain hca ≃L[ℝ] WithLp 2 (X × Y) where
  toLinearEquiv := GreinerDomain.decompEquivAt hca μ hμ
  continuous_toFun := by
    let f : GreinerDomain hca →L[ℝ] WithLp 2 (X × Y) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
        ((μ • greinerToBaseCLM hca - greinerTildeACLM hca).prod (greinerTraceGCLM hca))
    convert f.continuous using 1
    ext z : 1; apply WithLp.ofLp_injective 2; apply Prod.ext
    · change μ • (z.toDomain : X) - tildeA z.toDomain =
        μ • greinerToBaseCLM hca z - greinerTildeACLM hca z
      rw [greinerToBaseCLM_apply, greinerTildeACLM_apply]
    · rfl
  continuous_invFun := by
    let g_base : WithLp 2 (X × Y) →L[ℝ] X :=
      ((kerOp tildeA G).resolvent μ).comp (WithLp.fstL 2 ℝ X Y) +
        (hca.dirichletCLM μ hμ).comp (WithLp.sndL 2 ℝ X Y)
    let g_prod : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
        (((hca.lambda0 - μ) • g_base + WithLp.fstL 2 ℝ X Y).prod (WithLp.sndL 2 ℝ X Y))
    let g : WithLp 2 (X × Y) →L[ℝ] GreinerDomain hca :=
      (GreinerDomain.decompLi hca).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp g_prod
    convert g.continuous using 1
    ext p : 1; apply (GreinerDomain.decompLi hca).injective
    have hgp : GreinerDomain.decompLi hca (g p) = g_prod p := by
      simp only [g, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
    rw [hgp]
    have hp := (GreinerDomain.decompEquivAt hca μ hμ).apply_symm_apply p
    have hp1 : μ • (((GreinerDomain.decompEquivAt hca μ hμ).symm p).toDomain : X) -
        tildeA ((GreinerDomain.decompEquivAt hca μ hμ).symm p).toDomain = p.fst :=
      congrArg Prod.fst (congrArg (WithLp.ofLp (p := 2)) hp)
    have hp2 : G ((GreinerDomain.decompEquivAt hca μ hμ).symm p).toDomain = p.snd :=
      congrArg Prod.snd (congrArg (WithLp.ofLp (p := 2)) hp)
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change hca.lambda0 • (((GreinerDomain.decompEquivAt hca μ hμ).symm p).toDomain : X) -
          tildeA ((GreinerDomain.decompEquivAt hca μ hμ).symm p).toDomain =
        (hca.lambda0 - μ) • g_base p + p.fst
      have hgb : g_base p = (((GreinerDomain.decompEquivAt hca μ hμ).symm p).toDomain : X) := rfl
      rw [hgb, ← hp1, sub_smul]; abel
    · exact hp2

/-- Norm equivalence of `GreinerDomain hca` decompositions across any two spectral parameters
$\mu, \nu > s(A)$ (independence of $\lambda \in \rho(A)$ for the $Z$-norm in Section 4). -/
theorem greinerNorm_equiv (hca : BoundaryCouplingAssumptions tildeA G P) {μ ν : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hν : spectralBound (kerOp tildeA G) < (ν : EReal)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : GreinerDomain hca,
      c * ‖GreinerDomain.decompEquivAt hca ν hν z‖ ≤
          ‖GreinerDomain.decompEquivAt hca μ hμ z‖ ∧
        ‖GreinerDomain.decompEquivAt hca μ hμ z‖ ≤
          C * ‖GreinerDomain.decompEquivAt hca ν hν z‖ := by
  let E := (GreinerDomain.decompCLEAt hca ν hν).symm.trans (GreinerDomain.decompCLEAt hca μ hμ)
  let C : ℝ := ‖E.toContinuousLinearMap‖ + 1
  let D : ℝ := ‖E.symm.toContinuousLinearMap‖ + 1
  refine ⟨D⁻¹, C, inv_pos.mpr (by positivity), by positivity, fun z ↦ ?_⟩
  have hE_z : E (GreinerDomain.decompEquivAt hca ν hν z) =
      GreinerDomain.decompEquivAt hca μ hμ z :=
    congrArg (GreinerDomain.decompCLEAt hca μ hμ)
      ((GreinerDomain.decompCLEAt hca ν hν).symm_apply_apply z)
  have hE_inv : E.symm (GreinerDomain.decompEquivAt hca μ hμ z) =
      GreinerDomain.decompEquivAt hca ν hν z := by rw [← hE_z, E.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ (show 0 < D by positivity), ← hE_inv]
    exact (E.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg _))
  · rw [← hE_z]
    exact (E.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))

/-- Continuous Dirichlet operator $D_\mu : Y \toL[\mathbb{R}] Z$ into `GreinerDomain hca` for
$\mu > s(A)$. -/
def dirichletToGreinerCLM (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    Y →L[ℝ] GreinerDomain hca :=
  (GreinerDomain.decompLi hca).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (((hca.lambda0 - μ) • hca.dirichletCLM μ hμ).prod (ContinuousLinearMap.id ℝ Y)))

@[simp, grind =]
theorem dirichletToGreinerCLM_toDomain (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (y : Y) :
    (dirichletToGreinerCLM hca μ hμ y).toDomain =
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
        (hca.mem_resolventSet_kerOp hμ) y := by
  have hμ_res := hca.mem_resolventSet_kerOp hμ
  let d := dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res y
  have heq : GreinerDomain.decompEquiv hca ⟨d⟩ =
      WithLp.toLp 2 ((hca.lambda0 - μ) • hca.dirichletCLM μ hμ y, y) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change hca.lambda0 • (d : X) - tildeA d = (hca.lambda0 - μ) • (d : X)
      rw [tildeA_dirichletLinearMapOfResolvent, sub_smul]
    · exact gamma_dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res y
  have h := congrArg (GreinerDomain.decompEquiv hca).symm heq
  rw [(GreinerDomain.decompEquiv hca).symm_apply_apply] at h
  exact congrArg GreinerDomain.toDomain h.symm

@[grind =]
theorem greinerToBaseCLM_dirichletToGreinerCLM (hca : BoundaryCouplingAssumptions tildeA G P)
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (y : Y) :
    greinerToBaseCLM hca (dirichletToGreinerCLM hca μ hμ y) = hca.dirichletCLM μ hμ y := by
  rw [greinerToBaseCLM_apply hca, dirichletToGreinerCLM_toDomain hca]; rfl

/-- Continuous lift of the uncoupled resolvent $R(\mu, A) : X \toL[\mathbb{R}] Z$ for
$\mu > s(A)$. -/
def resolventToGreinerCLM (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ) :
    X →L[ℝ] GreinerDomain hca :=
  (GreinerDomain.decompLi hca).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ X + (hca.lambda0 - μ) • (kerOp tildeA G).resolvent μ).prod 0))

@[grind =]
theorem greinerToBaseCLM_resolventToGreinerCLM (hca : BoundaryCouplingAssumptions tildeA G P)
    (μ : ℝ) (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) (x : X) :
    greinerToBaseCLM hca (resolventToGreinerCLM hca μ x) = (kerOp tildeA G).resolvent μ x := by
  have hμ_res := hca.mem_resolventSet_kerOp hμ
  have hx_mem := (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res x)
  let z : GreinerDomain hca := ⟨⟨(kerOp tildeA G).resolvent μ x, hx_mem.1⟩⟩
  have hdecomp : GreinerDomain.decompEquiv hca z =
      WithLp.toLp 2 (x + (hca.lambda0 - μ) • (kerOp tildeA G).resolvent μ x, 0) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change hca.lambda0 • (kerOp tildeA G).resolvent μ x - tildeA z.toDomain = _
      have hres := LinearPMap.apply_resolvent hμ_res x
      rw [show kerOp tildeA G ⟨_, _⟩ = tildeA z.toDomain from rfl] at hres
      rw [hres, sub_smul]; abel_nf
    · exact hx_mem.2
  have h := congrArg (GreinerDomain.decompEquiv hca).symm hdecomp
  rw [(GreinerDomain.decompEquiv hca).symm_apply_apply] at h
  have hz_eq : resolventToGreinerCLM hca μ x = z := h.symm
  rw [hz_eq, greinerToBaseCLM_apply]

/-- Continuous lift of the coupled resolvent $R(\mu, \mathcal{A}) : X \toL[\mathbb{R}] Z$ for
$\mu > s(\mathcal{A})$. -/
def coupledResolventToGreinerCLM (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) :
    X →L[ℝ] GreinerDomain hca :=
  have hμ_A := ((hca.spectralBound_coupledOp_lt_iff μ).mp hμ).1
  resolventToGreinerCLM hca μ +
    (dirichletToGreinerCLM hca μ hμ_A).comp
      ((invOneSub (hca.pdCLM μ hμ_A)).comp (hca.prCLM μ hμ_A))

@[grind =]
theorem greinerToBaseCLM_coupledResolventToGreinerCLM
    (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ)
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) (x : X) :
    greinerToBaseCLM hca (coupledResolventToGreinerCLM hca μ hμ x) =
      (coupledOp tildeA G P).resolvent μ x := by
  obtain ⟨hμ_A, hr⟩ := (hca.spectralBound_coupledOp_lt_iff μ).mp hμ
  rw [coupledResolventToGreinerCLM, add_apply, map_add,
    greinerToBaseCLM_resolventToGreinerCLM hca μ hμ_A, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, greinerToBaseCLM_dirichletToGreinerCLM,
    hca.resolvent_coupledOp hμ_A hr]
  rfl

/-! ### 2. Extrapolated Spaces $Z_{-1, A}$ and $Z_{-1, \mathcal{A}}$ -/

/-- Polymorphic extrapolated Greiner space $\{z \in X_{-1, S} : R(s, S_{-1}) z \in D(\tilde{A})\}$
normed via $\|z\| := \|R(s, S_{-1}) z\|_Z$. -/
@[ext]
structure ZExtrapolated (hca : BoundaryCouplingAssumptions tildeA G P)
    (S : StronglyContinuousSemigroup X) (s : ℝ) (hs : s ∈ S.generator.resolventSet) where
  /-- Underlying extrapolated vector in `ExtrapolationSpace S`. -/
  val : ExtrapolationSpace S
  /-- Membership of $R(s, S_{-1}) z$ in `tildeA.domain`. -/
  mem_domain : ExtrapolationSpace.resolventEquiv S s hs val ∈ tildeA.domain

namespace ZExtrapolated

variable {hca : BoundaryCouplingAssumptions tildeA G P}
  {S : StronglyContinuousSemigroup X} {s : ℝ} {hs : s ∈ S.generator.resolventSet}

/-- Underlying bijection `ZExtrapolated hca S s hs ≃ GreinerDomain hca`. -/
@[expose] def toGreinerEquiv (hca : BoundaryCouplingAssumptions tildeA G P)
    (S : StronglyContinuousSemigroup X) (s : ℝ) (hs : s ∈ S.generator.resolventSet) :
    ZExtrapolated hca S s hs ≃ GreinerDomain hca where
  toFun z := ⟨⟨_, z.mem_domain⟩⟩
  invFun w :=
    let e := ExtrapolationSpace.resolventEquiv S s hs
    ⟨e.symm (w.toDomain : X), by rw [e.apply_symm_apply]; exact w.toDomain.2⟩
  left_inv z := ZExtrapolated.ext <|
    (ExtrapolationSpace.resolventEquiv S s hs).symm_apply_apply z.val
  right_inv w := GreinerDomain.ext <| Subtype.ext <|
    (ExtrapolationSpace.resolventEquiv S s hs).apply_symm_apply (w.toDomain : X)

instance instAddCommGroup : AddCommGroup (ZExtrapolated hca S s hs) :=
  (toGreinerEquiv hca S s hs).addCommGroup

instance instModule : Module ℝ (ZExtrapolated hca S s hs) :=
  (toGreinerEquiv hca S s hs).addEquiv.module ℝ

/-- Underlying linear equivalence `ZExtrapolated hca S s hs ≃ₗ[ℝ] GreinerDomain hca`. -/
@[expose] def toGreinerLinearEquiv (hca : BoundaryCouplingAssumptions tildeA G P)
    (S : StronglyContinuousSemigroup X) (s : ℝ) (hs : s ∈ S.generator.resolventSet) :
    ZExtrapolated hca S s hs ≃ₗ[ℝ] GreinerDomain hca :=
  (toGreinerEquiv hca S s hs).addEquiv.linearEquiv ℝ

instance instNormedAddCommGroup : NormedAddCommGroup (ZExtrapolated hca S s hs) :=
  NormedAddCommGroup.induced (ZExtrapolated hca S s hs) (GreinerDomain hca)
    (toGreinerLinearEquiv hca S s hs) (toGreinerLinearEquiv hca S s hs).injective

instance instNormedSpace : NormedSpace ℝ (ZExtrapolated hca S s hs) :=
  NormedSpace.induced ℝ (ZExtrapolated hca S s hs) (GreinerDomain hca)
    (toGreinerLinearEquiv hca S s hs)

/-- Canonical linear isometry equivalence $R(s, S_{-1}) : Z_{-1, S} \simeq_{\mathrm{li}} Z$. -/
@[expose] def resolventToGreinerLi (hca : BoundaryCouplingAssumptions tildeA G P)
    (S : StronglyContinuousSemigroup X) (s : ℝ) (hs : s ∈ S.generator.resolventSet) :
    ZExtrapolated hca S s hs ≃ₗᵢ[ℝ] GreinerDomain hca where
  toLinearEquiv := toGreinerLinearEquiv hca S s hs
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (ZExtrapolated hca S s hs) :=
  ((resolventToGreinerLi hca S s hs).isometry.isUniformInducing.completeSpace_congr
    (resolventToGreinerLi hca S s hs).surjective).mpr inferInstance

theorem norm_eq (z : ZExtrapolated hca S s hs) :
    ‖z‖ = ‖resolventToGreinerLi hca S s hs z‖ := by rfl

@[simp]
theorem val_resolventToGreinerLi_symm (w : GreinerDomain hca) :
    ExtrapolationSpace.resolventEquiv S s hs ((resolventToGreinerLi hca S s hs).symm w).val =
      (w.toDomain : X) :=
  (ExtrapolationSpace.resolventEquiv S s hs).apply_symm_apply (w.toDomain : X)

@[simp]
theorem resolventToGreinerLi_toDomain_val (z : ZExtrapolated hca S s hs) :
    ((resolventToGreinerLi hca S s hs z).toDomain : X) =
      ExtrapolationSpace.resolventEquiv S s hs z.val := by rfl

/-- Continuous inclusion `ZExtrapolated hca S s hs →L[ℝ] ExtrapolationSpace S`. -/
def toBaseCLM (hca : BoundaryCouplingAssumptions tildeA G P) (S : StronglyContinuousSemigroup X)
    (s : ℝ) (hs : s ∈ S.generator.resolventSet) :
    ZExtrapolated hca S s hs →L[ℝ] ExtrapolationSpace S :=
  (ExtrapolationSpace.resolventEquiv S s hs).symm.toContinuousLinearMap.comp
    ((greinerToBaseCLM hca).comp
      (resolventToGreinerLi hca S s hs).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem toBaseCLM_apply (z : ZExtrapolated hca S s hs) : toBaseCLM hca S s hs z = z.val := by
  apply (ExtrapolationSpace.resolventEquiv S s hs).injective
  simp only [toBaseCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, greinerToBaseCLM_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, resolventToGreinerLi_toDomain_val]

end ZExtrapolated

/-- Extrapolated Greiner space $Z_{-1, A} = \{z \in X_{-1, A} : R(s, A_{-1}) z \in D(\tilde{A})\}$
(eq. `(4.8)`). -/
abbrev ZExtrapolatedUncoupled (hca : BoundaryCouplingAssumptions tildeA G P) :=
  ZExtrapolated hca hca.uncoupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca))

/-- Extrapolated Greiner space $Z_{-1, \mathcal{A}} = \{z \in X_{-1, \mathcal{A}} :
R(s, \mathcal{A}_{-1}) z \in D(\tilde{A})\}$. -/
abbrev ZExtrapolatedCoupled (hca : BoundaryCouplingAssumptions tildeA G P) :=
  ZExtrapolated hca hca.coupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))

/-- Independence of `ZExtrapolatedUncoupled` from the spectral parameter $\mu > s(A)$. -/
theorem mem_ZExtrapolatedUncoupled_iff (hca : BoundaryCouplingAssumptions tildeA G P) {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (z : ExtrapolationSpace hca.uncoupledSemigroup) :
    ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup (coupledShift hca)
        (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca)) z ∈
        tildeA.domain ↔
      ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup μ
        (hca.mem_resolventSet_uncoupled hμ) z ∈ tildeA.domain :=
  mem_extrapolated_domain_iff hca.uncoupledSemigroup tildeA.domain
    (fun ha x ↦ by
      have hm := LinearPMap.resolvent_mem_domain ha x
      rw [hca.uncoupledSemigroup_generator, mem_kerOp_domain_iff] at hm
      simpa only [hca.uncoupledSemigroup_generator] using hm.1)
    (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca))
    (hca.mem_resolventSet_uncoupled hμ) z

/-- Independence of `ZExtrapolatedCoupled` from the spectral parameter $\mu > s(\mathcal{A})$. -/
theorem mem_ZExtrapolatedCoupled_iff (hca : BoundaryCouplingAssumptions tildeA G P) {μ : ℝ}
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal))
    (z : ExtrapolationSpace hca.coupledSemigroup) :
    ExtrapolationSpace.resolventEquiv hca.coupledSemigroup (coupledShift hca)
        (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca)) z ∈
        tildeA.domain ↔
      ExtrapolationSpace.resolventEquiv hca.coupledSemigroup μ
        (hca.mem_resolventSet_coupled hμ) z ∈ tildeA.domain :=
  mem_extrapolated_domain_iff hca.coupledSemigroup tildeA.domain
    (fun ha x ↦ by
      have hm := LinearPMap.resolvent_mem_domain ha x
      rw [hca.coupledSemigroup_generator, mem_coupledOp_domain_iff] at hm
      simpa only [hca.coupledSemigroup_generator] using hm.1)
    (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))
    (hca.mem_resolventSet_coupled hμ) z

/-- Continuous embedding `X →L[ℝ] ZExtrapolatedUncoupled hca` lifting `embed_A`. -/
def embedToZExtrapolatedUncoupledCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    X →L[ℝ] ZExtrapolatedUncoupled hca :=
  (ZExtrapolated.resolventToGreinerLi hca hca.uncoupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca))).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (resolventToGreinerCLM hca (coupledShift hca))

@[simp, grind =]
theorem embedToZExtrapolatedUncoupledCLM_val (hca : BoundaryCouplingAssumptions tildeA G P)
    (x : X) :
    (embedToZExtrapolatedUncoupledCLM hca x).val =
      ExtrapolationSpace.embed hca.uncoupledSemigroup x := by
  have hs := hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca)
  apply (ExtrapolationSpace.resolventEquiv hca.uncoupledSemigroup (coupledShift hca) hs).injective
  rw [ExtrapolationSpace.resolventEquiv_embed, embedToZExtrapolatedUncoupledCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ZExtrapolated.val_resolventToGreinerLi_symm,
    ← greinerToBaseCLM_apply, greinerToBaseCLM_resolventToGreinerCLM hca _
      (spectralBound_kerOp_lt_coupledShift hca), hca.uncoupledSemigroup_generator]

/-- Continuous inclusion `ZExtrapolatedUncoupled hca →L[ℝ] ExtrapolationSpace _`. -/
def zExtrapolatedUncoupledToBaseCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    ZExtrapolatedUncoupled hca →L[ℝ] ExtrapolationSpace hca.uncoupledSemigroup :=
  ZExtrapolated.toBaseCLM hca hca.uncoupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_uncoupled (spectralBound_kerOp_lt_coupledShift hca))

@[simp, grind =]
theorem zExtrapolatedUncoupledToBaseCLM_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedUncoupled hca) : zExtrapolatedUncoupledToBaseCLM hca z = z.val :=
  (ZExtrapolated.toBaseCLM_apply z : zExtrapolatedUncoupledToBaseCLM hca z = z.val)

/-- Continuous embedding `X →L[ℝ] ZExtrapolatedCoupled hca` lifting `embed_𝒜`. -/
def embedToZExtrapolatedCoupledCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    X →L[ℝ] ZExtrapolatedCoupled hca :=
  (ZExtrapolated.resolventToGreinerLi hca hca.coupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))).symm
    |>.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (coupledResolventToGreinerCLM hca (coupledShift hca)
        (spectralBound_coupledOp_lt_coupledShift hca))

@[simp, grind =]
theorem embedToZExtrapolatedCoupledCLM_val (hca : BoundaryCouplingAssumptions tildeA G P) (x : X) :
    (embedToZExtrapolatedCoupledCLM hca x).val =
      ExtrapolationSpace.embed hca.coupledSemigroup x := by
  have hs := hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca)
  apply (ExtrapolationSpace.resolventEquiv hca.coupledSemigroup (coupledShift hca) hs).injective
  rw [ExtrapolationSpace.resolventEquiv_embed, embedToZExtrapolatedCoupledCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ZExtrapolated.val_resolventToGreinerLi_symm,
    ← greinerToBaseCLM_apply, greinerToBaseCLM_coupledResolventToGreinerCLM,
    hca.coupledSemigroup_generator]

/-- Continuous inclusion `ZExtrapolatedCoupled hca →L[ℝ] ExtrapolationSpace _`. -/
def zExtrapolatedCoupledToBaseCLM (hca : BoundaryCouplingAssumptions tildeA G P) :
    ZExtrapolatedCoupled hca →L[ℝ] ExtrapolationSpace hca.coupledSemigroup :=
  ZExtrapolated.toBaseCLM hca hca.coupledSemigroup (coupledShift hca)
    (hca.mem_resolventSet_coupled (spectralBound_coupledOp_lt_coupledShift hca))

@[simp, grind =]
theorem zExtrapolatedCoupledToBaseCLM_apply (hca : BoundaryCouplingAssumptions tildeA G P)
    (z : ZExtrapolatedCoupled hca) : zExtrapolatedCoupledToBaseCLM hca z = z.val :=
  (ZExtrapolated.toBaseCLM_apply z : zExtrapolatedCoupledToBaseCLM hca z = z.val)

end ExtrapolatedCouplingSpaces

end Papers.arxiv_2604_11031

end

