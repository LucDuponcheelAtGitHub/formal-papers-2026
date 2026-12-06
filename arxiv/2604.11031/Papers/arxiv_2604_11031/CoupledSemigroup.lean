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

public import Papers.arxiv_2604_11031.BoundaryPerturbation

import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain

/-!
# Coupled Resolvent Formula, Coupled Semigroup, and Spectral Equivalence

This module proves Section 4 of `arXiv:2604.11031v1` under standard Lean axioms: the explicit
coupled resolvent formula
$R(\lambda, \mathcal{A}) = R(\lambda, A) + D_\lambda (I - P D_\lambda)^{-1} P R(\lambda, A)$,
Dini regularity $\lambda P R(\lambda, A) x \to P x$ on $D(\tilde{A})$, density of
$D(\mathcal{A})$, generation and domination of the coupled positive semigroup
$\mathcal{T} \ge T \ge 0$, and the spectral equivalence
$s(\mathcal{A}) < \mu \iff s(A) < \mu \wedge r(P D_\mu) < 1$ (including
$\omega_0(\mathcal{T}) < 0 \iff s(A) < 0 \wedge r(P D_0) < 1$).

## Main declarations

- **Resolvent & Dini regularity**: `resolvent_coupledOp`, `norm_dirichletCLM_le`,
  `tendsto_norm_dirichletCLM_zero`, `tendsto_pdCLMOfBase_zero`, `tendsto_pdCLM_zero`,
  `tendsto_P_mul_resolvent_of_isPositive`, `tendsto_P_mul_resolvent`.
- **Coupled semigroup & domination**: `dense_coupledOp_domain`, `coupledSemigroup`,
  `uncoupledSemigroup_le_coupledSemigroup`, `spectralBound_uncoupled_le_coupledOp`.
- **Spectral equivalence**: `spectralBound_coupledOp_lt_iff`,
  `spectralBound_coupledOp_lt_iff_of_lt`, `coupledSemigroup_growthBound_lt_zero_iff`.

## Source correspondence

Reference: `Yassine_ISS.tex`, Section 4, eq. `(4.2)` and Lemma 4.1.

## Formalization notes

None beyond the standing Assumption `(A1)` refinement recorded in `BoundaryPerturbation.lean`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory TauCeti.Semigroups
open scoped NNReal ENNReal

namespace Papers.arxiv_2604_11031

section PosExpHelpers

private lemma pow_nonneg_of_nonneg_op {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] {T : X →L[ℝ] X} (hT : ∀ x : X, 0 ≤ x → 0 ≤ T x) :
    ∀ (k : ℕ) {x : X}, 0 ≤ x → 0 ≤ (T ^ k) x := fun k ↦ by
  induction k with
  | zero => intro x hx; simpa [ContinuousLinearMap.one_def] using hx
  | succ k ih =>
    intro x hx; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact hT _ (ih hx)

private lemma pow_mono_of_nonneg_op {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] {S T : X →L[ℝ] X}
    (hS : ∀ x : X, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : X, 0 ≤ x → S x ≤ T x) :
    ∀ (k : ℕ) {x : X}, 0 ≤ x → 0 ≤ (S ^ k) x ∧ (S ^ k) x ≤ (T ^ k) x := by
  have hT_mono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using (hS _ hab).trans (hST _ hab)
  intro k
  induction k with
  | zero => intro x hx; exact ⟨hx, le_rfl⟩
  | succ k ih =>
    intro x hx
    obtain ⟨hSk_nn, hSk_le⟩ := ih hx
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact ⟨hS _ hSk_nn, (hST _ hSk_nn).trans (hT_mono hSk_le)⟩

private lemma exp_smul_one_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) :
    NormedSpace.exp (c • (1 : X →L[ℝ] X)) = Real.exp c • (1 : X →L[ℝ] X) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have h := NormedSpace.map_exp (algebraMap ℝ (X →L[ℝ] X))
    (continuous_algebraMap ℝ (X →L[ℝ] X)) c
  rw [Real.exp_eq_exp_ℝ]
  simpa [Algebra.algebraMap_eq_smul_one] using h.symm

private lemma exp_mono_of_nonneg_op {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    {S T : X →L[ℝ] X} (hS : ∀ x : X, 0 ≤ x → 0 ≤ S x) (hST : ∀ x : X, 0 ≤ x → S x ≤ T x)
    {x : X} (hx : 0 ≤ x) :
    0 ≤ NormedSpace.exp S x ∧ NormedSpace.exp S x ≤ NormedSpace.exp T x := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hsum : ∀ U : X →L[ℝ] X,
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, (k.factorial : ℚ)⁻¹ • U ^ k) x)
        atTop (𝓝 (NormedSpace.exp U x)) := fun U ↦ by
    have hs : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • (U ^ k) : X →L[ℝ] X))
        (NormedSpace.exp U) := by
      rw [NormedSpace.exp_eq_tsum ℚ]; exact (NormedSpace.expSeries_summable' U).hasSum
    exact ((ContinuousLinearMap.apply ℝ X x).continuous.tendsto _).comp hs.tendsto_sum_nat
  have h0_le : 0 ≤ NormedSpace.exp S x := by
    refine isClosed_nonneg.mem_of_tendsto (hsum S) (Eventually.of_forall fun N ↦ ?_)
    rw [sum_apply]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [show ((k.factorial : ℚ)⁻¹ • S ^ k) x = (k.factorial : ℝ)⁻¹ • (S ^ k) x by
      rw [← Rat.cast_smul_eq_qsmul ℝ, smul_apply]; push_cast; rfl]
    exact smul_nonneg (by positivity) (pow_nonneg_of_nonneg_op hS k hx)
  refine ⟨h0_le, sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto ((hsum T).sub (hsum S))
    (Eventually.of_forall fun N ↦ ?_))⟩
  rw [sum_apply, sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [show ((k.factorial : ℚ)⁻¹ • T ^ k) x - ((k.factorial : ℚ)⁻¹ • S ^ k) x =
      (k.factorial : ℝ)⁻¹ • ((T ^ k) x - (S ^ k) x) by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ,
      smul_apply, smul_apply, smul_sub]
    push_cast; rfl]
  exact smul_nonneg (by positivity) (sub_nonneg.mpr (pow_mono_of_nonneg_op hS hST k hx).2)

end PosExpHelpers

section CoupledResolventAndSemigroup

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

omit [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
private lemma tendsto_smul_gen_resolvent (S : StronglyContinuousSemigroup X) (x : X) :
    Tendsto (fun μ : ℝ ↦ μ • S.generator.resolvent μ x) atTop (𝓝 x) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  refine (S.tendsto_smul_resolventFun_apply hb x).congr' ?_
  filter_upwards [eventually_gt_atTop ω] with μ hμ
  rw [S.generator_resolvent_eq hb hμ, S.resolventFun_of_lt hb hμ]

private theorem pdCLMOfBase_antitone {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (hP : ∀ z : tildeA.domain, 0 ≤ (z : X) → 0 ≤ P z)
    {μ ν : ℝ} (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hμν : μ ≤ ν) {y : Y} (hy : 0 ≤ y) :
    0 ≤ pdCLMOfBase hres hsurj hD_ev hP ν
          (lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)) y ∧
      pdCLMOfBase hres hsurj hD_ev hP ν
          (lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)) y ≤
        pdCLMOfBase hres hsurj hD_ev hP μ hμ y := by
  have hν := lt_of_lt_of_le hμ (EReal.coe_le_coe_iff.mpr hμν)
  refine ⟨hP _ (dirichlet_nonneg_of_base hres hsurj hD_ev hν y hy), ?_⟩
  rw [← sub_nonneg, pdCLMOfBase_apply, pdCLMOfBase_apply, ← P.map_sub]
  refine hP _ ?_
  rw [Submodule.coe_sub, sub_nonneg, ← sub_nonneg,
    dirichletLinearMapOfResolvent_sub tildeA G hsurj
      (hres.mem_resolventSet_and_resolvent_nonneg hμ).1
      (hres.mem_resolventSet_and_resolvent_nonneg hν).1 y]
  exact smul_nonneg (sub_nonneg.mpr hμν)
    ((hres.mem_resolventSet_and_resolvent_nonneg hμ).2 _
      (dirichlet_nonneg_of_base hres hsurj hD_ev hν y hy))

/-- Strong convergence $P D_\mu y \to 0$ in norm as $\mu \to +\infty$ under resolvent
positivity of $A = \tilde{A}|_{\ker G}$, $P \ge 0$, `(A2)`, and `(A4)` (without `(A1)` or
`(A3)`). -/
theorem tendsto_pdCLMOfBase_zero {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (hres : IsResolventPositive (kerOp tildeA G)) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (hP : ∀ z : tildeA.domain, 0 ≤ (z : X) → 0 ≤ P z)
    (hweak : ∀ (y : Y) (y' : StrongDual ℝ Y),
      Tendsto (fun μ : ℝ ↦ y' (P (dirichletMapFun tildeA G hsurj μ y))) atTop (𝓝 0))
    (y : Y) :
    Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then pdCLMOfBase hres hsurj hD_ev hP μ hμ y else 0) atTop (𝓝 0) := by
  have hnonneg_case : ∀ v : Y, 0 ≤ v →
      Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
        then pdCLMOfBase hres hsurj hD_ev hP μ hμ v else 0) atTop (𝓝 0) := by
    intro v hv
    obtain ⟨lam₂, hlam₂_sb⟩ : ∃ lam₂ : ℝ, spectralBound (kerOp tildeA G) < (lam₂ : EReal) := by
      cases hsb : spectralBound (kerOp tildeA G) with
      | bot => exact ⟨0, hsb ▸ EReal.bot_lt_coe 0⟩
      | coe s => exact ⟨s + 1, hsb ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one s)⟩
      | top =>
        obtain ⟨ω, hω⟩ := (isResolventPositive_iff _).mp hres
        have hle : spectralBound (kerOp tildeA G) ≤ (ω : EReal) := by
          rw [spectralBound_def, sSup_le_iff]
          rintro _ ⟨μ, hμ, rfl⟩
          rw [EReal.coe_le_coe_iff]
          by_contra hlt
          push Not at hlt
          exact (LinearPMap.mem_spectrum_iff _ μ).mp hμ (hω μ hlt).1
        exact absurd (hsb ▸ hle) (not_le_of_gt (EReal.coe_lt_top ω))
    let f : ℝ → Y := fun μ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then pdCLMOfBase hres hsurj hD_ev hP μ hμ v else 0
    refine tendsto_zero_of_antitone_tendsto_weak_zero (lam₀ := lam₂)
      (fun μ hμ ↦ by
        have hμ_sb := lt_of_lt_of_le hlam₂_sb (EReal.coe_le_coe_iff.mpr hμ)
        rw [dite_eq_left hμ_sb]
        exact hP _ (dirichlet_nonneg_of_base hres hsurj hD_ev hμ_sb v hv))
      (fun μ₁ h₁ μ₂ h₂ h₁₂ ↦ by
        have h₁_sb := lt_of_lt_of_le hlam₂_sb (EReal.coe_le_coe_iff.mpr h₁)
        have h₂_sb := lt_of_lt_of_le hlam₂_sb (EReal.coe_le_coe_iff.mpr h₂)
        rw [dite_eq_left h₁_sb, dite_eq_left h₂_sb]
        exact (pdCLMOfBase_antitone hres hsurj hD_ev hP h₁_sb h₁₂ hv).2)
      (fun y' ↦ (hweak v y').congr' (by
        filter_upwards [eventually_ge_atTop lam₂] with μ hμ
        have hμ_sb := lt_of_lt_of_le hlam₂_sb (EReal.coe_le_coe_iff.mpr hμ)
        rw [dirichletMapFun_of_mem_resolventSet _ _ _
          (hres.mem_resolventSet_and_resolvent_nonneg hμ_sb).1]
        rw [dite_eq_left hμ_sb, pdCLMOfBase_apply]))
  have hpos := hnonneg_case y⁺ (posPart_nonneg y)
  have hneg := hnonneg_case y⁻ (negPart_nonneg y)
  simpa only [sub_zero] using (hpos.sub hneg).congr fun μ ↦ by
    by_cases hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
    · rw [dite_eq_left hμ, dite_eq_left hμ, dite_eq_left hμ, ← map_sub, posPart_sub_negPart]
    · simp [hμ]

/-- **Lemma 4.1**: Let $A := \tilde{A}|_{\ker G}$ generate a positive
$C_0$-semigroup $T$ on $X$ with $P \ge 0$, `(A2)` (`G` surjective and `D_λ ≥ 0` eventually), and
`(A4)` (`P D_λ y → 0` weakly). Then for every $z \in D(\tilde{A})$,
$\lim_{\lambda \to +\infty} \lambda P R(\lambda, A) z = P z$ in norm in $Y$ (stated without
assuming `(A1)`'s resolvent lower bound or `(A3)`'s spectral-radius bound). -/
theorem tendsto_P_mul_resolvent_of_isPositive {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
    (T : StronglyContinuousSemigroup X) (hgen : T.generator = kerOp tildeA G)
    (hT : T.IsPositive) (hsurj : Function.Surjective G)
    (hD_ev : ∃ μ₂ : ℝ, ∀ μ : ℝ, μ₂ ≤ μ → ∃ hμ : μ ∈ (kerOp tildeA G).resolventSet,
      ∀ y : Y, 0 ≤ y → 0 ≤ (dirichletLinearMapOfResolvent tildeA G hsurj μ hμ y : X))
    (hP : ∀ z : tildeA.domain, 0 ≤ (z : X) → 0 ≤ P z)
    (hweak : ∀ (y : Y) (y' : StrongDual ℝ Y),
      Tendsto (fun μ : ℝ ↦ y' (P (dirichletMapFun tildeA G hsurj μ y))) atTop (𝓝 0))
    (z : tildeA.domain) :
    Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then μ • P ⟨(kerOp tildeA G).resolvent μ (z : X),
        (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain
          ((hgen ▸ isResolventPositive_generator_of_isPositive hT
            ).mem_resolventSet_and_resolvent_nonneg hμ).1 (z : X)) |>.1⟩
      else 0) atTop (𝓝 (P z)) := by
  have hres : IsResolventPositive (kerOp tildeA G) :=
    hgen ▸ isResolventPositive_generator_of_isPositive hT
  let ν : ℝ := max T.canonicalGrowthOmega 0 + 1
  have hν_sb : spectralBound (kerOp tildeA G) < (ν : EReal) := by
    have h1 : spectralBound (kerOp tildeA G) ≤ (T.canonicalGrowthOmega : EReal) := by
      rw [← hgen]
      exact T.spectralBound_generator_le_growthBound.trans
        (StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound T.canonicalGrowthBound)
    exact lt_of_le_of_lt h1
      (EReal.coe_lt_coe_iff.mpr (by dsimp [ν]; linarith [le_max_left T.canonicalGrowthOmega 0]))
  have hν_res := (hres.mem_resolventSet_and_resolvent_nonneg hν_sb).1
  let prOp : ∀ μ : ℝ, spectralBound (kerOp tildeA G) < (μ : EReal) → X →L[ℝ] Y :=
    fun μ hμ ↦
      let hμ_res := (hres.mem_resolventSet_and_resolvent_nonneg hμ).1
      let R_toDom : X →ₗ[ℝ] tildeA.domain :=
        { toFun := fun x ↦ ⟨(kerOp tildeA G).resolvent μ x,
            (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res x) |>.1⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext ((kerOp tildeA G).resolvent μ |>.map_add x₁ x₂)
          map_smul' := fun c x ↦ Subtype.ext ((kerOp tildeA G).resolvent μ |>.map_smul c x) }
      { toLinearMap := P.comp R_toDom
        cont := LinearMap.continuous_of_nonneg (P.comp R_toDom) fun _ hx ↦
          hP _ ((hres.mem_resolventSet_and_resolvent_nonneg hμ).2 _ hx) }
  let dν : tildeA.domain := dirichletLinearMapOfResolvent tildeA G hsurj ν hν_res (G z)
  let x_ker : tildeA.domain := z - dν
  have hx_ker_mem : (x_ker : X) ∈ (kerOp tildeA G).domain := by
    rw [mem_kerOp_domain_iff]; refine ⟨x_ker.2, ?_⟩
    change G (z - dν) = 0; rw [G.map_sub, gamma_dirichletLinearMapOfResolvent, sub_self]
  let w : X := ν • (x_ker : X) - kerOp tildeA G ⟨x_ker.1, hx_ker_mem⟩
  have hx_res : (x_ker : X) = (kerOp tildeA G).resolvent ν w :=
    (LinearPMap.resolvent_smul_sub_apply hν_res ⟨x_ker.1, hx_ker_mem⟩).symm
  have hpart1 : Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then μ • prOp μ hμ (x_ker : X) else 0) atTop (𝓝 (P x_ker)) := by
    have hpr_tend := ((prOp ν hν_sb).continuous.tendsto w).comp (tendsto_smul_gen_resolvent T w)
    have hpr_w : prOp ν hν_sb w = P x_ker := by
      dsimp [prOp]; congr 1; exact Subtype.ext hx_res.symm
    rw [hpr_w] at hpr_tend
    refine hpr_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (max ν 0)] with μ hμ
    have hμ_sb := lt_trans hν_sb (EReal.coe_lt_coe_iff.mpr ((le_max_left ν 0).trans_lt hμ))
    dsimp only [Function.comp_def]; rw [dite_eq_left hμ_sb, map_smul]; congr 1
    dsimp only [prOp, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply]
    congr 1; apply Subtype.ext
    change (kerOp tildeA G).resolvent ν (T.generator.resolvent μ w) =
      (kerOp tildeA G).resolvent μ (x_ker : X)
    rw [show T.generator.resolvent μ w = (kerOp tildeA G).resolvent μ w from by rw [hgen], hx_res]
    exact congrArg (fun L : X →L[ℝ] X ↦ L w)
      (LinearPMap.resolvent_comm hν_res (hres.mem_resolventSet_and_resolvent_nonneg hμ_sb).1)
  have hpart2 : Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then μ • prOp μ hμ (dν : X) else 0) atTop (𝓝 (P dν)) := by
    have hratio : Tendsto (fun μ : ℝ ↦ μ / (μ - ν)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun μ : ℝ ↦ (1 : ℝ) / (1 - ν / μ)) atTop (𝓝 (1 / (1 - 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
      rw [sub_zero, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (max ν 0)] with μ hμ
      have hμ_pos : 0 < μ := (le_max_right ν 0).trans_lt hμ
      have hsub_ne : μ - ν ≠ 0 := sub_ne_zero.mpr ((le_max_left ν 0).trans_lt hμ).ne'
      field_simp [hμ_pos.ne', hsub_ne]
    have hsub_pd : Tendsto (fun μ : ℝ ↦ pdCLMOfBase hres hsurj hD_ev hP ν hν_sb (G z) -
        (if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
          then pdCLMOfBase hres hsurj hD_ev hP μ hμ (G z) else 0))
        atTop (𝓝 (pdCLMOfBase hres hsurj hD_ev hP ν hν_sb (G z) - 0)) :=
      tendsto_const_nhds.sub (tendsto_pdCLMOfBase_zero hres hsurj hD_ev hP hweak (G z))
    rw [sub_zero] at hsub_pd
    have hlim := hratio.smul hsub_pd
    rw [one_smul, show pdCLMOfBase hres hsurj hD_ev hP ν hν_sb (G z) = P dν from rfl] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (max ν 0)] with μ hμ
    have hμ_sb := lt_trans hν_sb (EReal.coe_lt_coe_iff.mpr ((le_max_left ν 0).trans_lt hμ))
    have hμ_res := (hres.mem_resolventSet_and_resolvent_nonneg hμ_sb).1
    have hsub_ne : μ - ν ≠ 0 := sub_ne_zero.mpr ((le_max_left ν 0).trans_lt hμ).ne'
    rw [dite_eq_left hμ_sb, dite_eq_left hμ_sb]
    have hdir := dirichletLinearMapOfResolvent_sub tildeA G hsurj hμ_res hν_res (G z)
    have hdom_eq : dν - dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res (G z) =
        (μ - ν) • ⟨(kerOp tildeA G).resolvent μ (dν : X),
          (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res _) |>.1⟩ :=
      Subtype.ext (by
        calc (dν : X) - _ = -((dirichletLinearMapOfResolvent tildeA G hsurj μ hμ_res
              (G z) : X) - (dν : X)) := by abel
          _ = -((ν - μ) • (kerOp tildeA G).resolvent μ (dν : X)) := by rw [hdir]
          _ = (μ - ν) • (kerOp tildeA G).resolvent μ (dν : X) := by rw [← neg_smul, neg_sub])
    have hP_eq : pdCLMOfBase hres hsurj hD_ev hP ν hν_sb (G z) -
        pdCLMOfBase hres hsurj hD_ev hP μ hμ_sb (G z) =
        (μ - ν) • prOp μ hμ_sb (dν : X) := by
      rw [pdCLMOfBase_apply, pdCLMOfBase_apply, ← P.map_sub, hdom_eq, P.map_smul]; rfl
    rw [show P dν = pdCLMOfBase hres hsurj hD_ev hP ν hν_sb (G z) from rfl, hP_eq, smul_smul,
      div_mul_cancel₀ _ hsub_ne]
  rw [show P z = P x_ker + P dν from by rw [← P.map_add, sub_add_cancel]]
  refine (hpart1.add hpart2).congr' ?_
  filter_upwards [eventually_gt_atTop (max ν 0)] with μ hμ
  have hμ_sb := lt_trans hν_sb (EReal.coe_lt_coe_iff.mpr ((le_max_left ν 0).trans_lt hμ))
  rw [dite_eq_left hμ_sb, dite_eq_left hμ_sb, dite_eq_left hμ_sb, ← smul_add,
    ← (prOp μ hμ_sb).map_add]
  congr 1; simp [x_ker]; rfl

namespace BoundaryCouplingAssumptions

variable {tildeA : X →ₗ.[ℝ] X} {G P : tildeA.domain →ₗ[ℝ] Y}
  (hca : BoundaryCouplingAssumptions tildeA G P)

private def coupledResolventCandidate (μ : ℝ)
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) : X →L[ℝ] X :=
  (kerOp tildeA G).resolvent μ +
    (hca.dirichletCLM μ hμ).comp ((invOneSub (hca.pdCLM μ hμ)).comp (hca.prCLM μ hμ))

private lemma isResolventAt_coupledOp {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hr : gelfandRadius (hca.pdCLM μ hμ) < 1) :
    LinearPMap.IsResolventAt (coupledOp tildeA G P) μ
      (hca.coupledResolventCandidate μ hμ) := by
  have hμ_res := hca.mem_resolventSet_kerOp hμ
  have hunit := isUnit_one_sub_and_inv_nonneg_of_gelfandRadius_lt_one
    (fun _ hy ↦ hca.pdCLM_nonneg hμ hy) hr
  have hright_inv : ∀ v : Y,
      invOneSub (hca.pdCLM μ hμ) v - hca.pdCLM μ hμ (invOneSub (hca.pdCLM μ hμ) v) = v :=
    fun v ↦ congrArg (fun L : Y →L[ℝ] Y ↦ L v) hunit.2.1
  have hleft_inv : ∀ v : Y,
      invOneSub (hca.pdCLM μ hμ) (v - hca.pdCLM μ hμ v) = v :=
    fun v ↦ congrArg (fun L : Y →L[ℝ] Y ↦ L v) hunit.2.2.1
  have hdom : ∀ z : X,
      hca.coupledResolventCandidate μ hμ z ∈ (coupledOp tildeA G P).domain := by
    intro z
    rw [mem_coupledOp_domain_iff]
    let x₁ := (kerOp tildeA G).resolvent μ z
    have hx₁_mem := (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res z)
    let y : Y := invOneSub (hca.pdCLM μ hμ) (hca.prCLM μ hμ z)
    let d : tildeA.domain := dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res y
    have hsum_mem : hca.coupledResolventCandidate μ hμ z ∈ tildeA.domain :=
      tildeA.domain.add_mem hx₁_mem.1 d.2
    refine ⟨hsum_mem, ?_⟩
    have hsplit : (⟨hca.coupledResolventCandidate μ hμ z, hsum_mem⟩ : tildeA.domain) =
        ⟨x₁, hx₁_mem.1⟩ + d := rfl
    rw [hsplit, G.map_add, P.map_add, hx₁_mem.2, zero_add, gamma_dirichletLinearMapOfResolvent]
    change y = hca.prCLM μ hμ z + hca.pdCLM μ hμ y
    exact (eq_add_of_sub_eq' (hright_inv (hca.prCLM μ hμ z))).trans (add_comm _ _)
  refine ⟨hdom, fun z ↦ ?_, fun w ↦ ?_⟩
  · let x₁ := (kerOp tildeA G).resolvent μ z
    have hx₁_mem := (mem_kerOp_domain_iff tildeA G).mp (LinearPMap.resolvent_mem_domain hμ_res z)
    let y : Y := invOneSub (hca.pdCLM μ hμ) (hca.prCLM μ hμ z)
    let d : tildeA.domain := dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res y
    have hsplit : (⟨hca.coupledResolventCandidate μ hμ z, (mem_coupledOp_domain_iff tildeA G P).mp
        (hdom z) |>.1⟩ : tildeA.domain) = ⟨x₁, hx₁_mem.1⟩ + d := rfl
    rw [coupledOp_apply, hsplit, tildeA.map_add, tildeA_dirichletLinearMapOfResolvent]
    have hAz : tildeA ⟨x₁, hx₁_mem.1⟩ = μ • x₁ - z := by
      have h1 := LinearPMap.apply_resolvent hμ_res z
      have h2 : kerOp tildeA G ⟨x₁, LinearPMap.resolvent_mem_domain hμ_res z⟩ =
          tildeA ⟨x₁, hx₁_mem.1⟩ := rfl
      rwa [h2] at h1
    rw [hAz]
    change μ • (x₁ + (d : X)) - ((μ • x₁ - z) + μ • (d : X)) = z
    rw [smul_add]; abel
  · obtain ⟨hw_tilde, hGP⟩ := (mem_coupledOp_domain_iff tildeA G P).mp w.2
    let w_t : tildeA.domain := ⟨w.1, hw_tilde⟩
    let d : tildeA.domain :=
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ hμ_res (G w_t)
    let w₀ : tildeA.domain := w_t - d
    have hw₀_ker : (w₀ : X) ∈ (kerOp tildeA G).domain := by
      rw [mem_kerOp_domain_iff]
      refine ⟨w₀.2, ?_⟩
      change G (w_t - d) = 0
      rw [G.map_sub, gamma_dirichletLinearMapOfResolvent, sub_self]
    have hAw₀ : kerOp tildeA G ⟨w₀.1, hw₀_ker⟩ = tildeA w_t - μ • (d : X) := by
      rw [kerOp_apply]
      have heq : (⟨w₀.1, (mem_kerOp_domain_iff tildeA G).mp hw₀_ker |>.1⟩ : tildeA.domain) =
          w_t - d := Subtype.ext rfl
      rw [heq, tildeA.map_sub, tildeA_dirichletLinearMapOfResolvent]
    let v : X := μ • (w : X) - coupledOp tildeA G P w
    have hv_eq : v = μ • (w₀ : X) - kerOp tildeA G ⟨w₀.1, hw₀_ker⟩ := by
      dsimp [v]; rw [coupledOp_apply, hAw₀]
      have hw₀_val : (w₀ : X) = (w : X) - (d : X) := rfl
      have hsub : (⟨w.1, (mem_coupledOp_domain_iff tildeA G P).mp w.2 |>.1⟩ : tildeA.domain) =
          w_t := Subtype.ext rfl
      rw [hw₀_val, smul_sub, hsub]; abel
    have hRv : (kerOp tildeA G).resolvent μ v = (w : X) - (d : X) := by
      rw [hv_eq, LinearPMap.resolvent_smul_sub_apply hμ_res ⟨w₀.1, hw₀_ker⟩]; rfl
    have hPRv : hca.prCLM μ hμ v = G w_t - hca.pdCLM μ hμ (G w_t) := by
      rw [prCLM_apply]
      have hsub_dom : (⟨(kerOp tildeA G).resolvent μ v,
          (mem_kerOp_domain_iff tildeA G).mp
            (LinearPMap.resolvent_mem_domain hμ_res v) |>.1⟩ : tildeA.domain) = w_t - d :=
        Subtype.ext hRv
      rw [hsub_dom, P.map_sub, ← hGP]; rfl
    change (kerOp tildeA G).resolvent μ v +
      hca.dirichletCLM μ hμ (invOneSub (hca.pdCLM μ hμ) (hca.prCLM μ hμ v)) = (w : X)
    rw [hRv, hPRv, hleft_inv (G w_t)]
    exact sub_add_cancel (w : X) (d : X)

theorem mem_resolventSet_coupledOp {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hr : gelfandRadius (hca.pdCLM μ hμ) < 1) :
    μ ∈ (coupledOp tildeA G P).resolventSet :=
  (hca.isResolventAt_coupledOp hμ hr).mem_resolventSet

/-- **Explicit coupled resolvent formula `(4.2)`**:
$R(\mu, \mathcal{A}) = R(\mu, A) + D_\mu (I - P D_\mu)^{-1} P R(\mu, A)$. -/
theorem resolvent_coupledOp {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hr : gelfandRadius (hca.pdCLM μ hμ) < 1) :
    (coupledOp tildeA G P).resolvent μ =
      (kerOp tildeA G).resolvent μ +
        (hca.dirichletCLM μ hμ).comp ((invOneSub (hca.pdCLM μ hμ)).comp (hca.prCLM μ hμ)) :=
  LinearPMap.resolvent_eq_of_isResolventAt (hca.isResolventAt_coupledOp hμ hr)

theorem resolvent_coupledOp_nonneg_and_le {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hr : gelfandRadius (hca.pdCLM μ hμ) < 1) {x : X} (hx : 0 ≤ x) :
    0 ≤ (kerOp tildeA G).resolvent μ x ∧
      (kerOp tildeA G).resolvent μ x ≤ (coupledOp tildeA G P).resolvent μ x := by
  refine ⟨hca.resolvent_kerOp_nonneg hμ hx, ?_⟩
  rw [hca.resolvent_coupledOp hμ hr, add_apply, le_add_iff_nonneg_right]
  exact hca.dirichletCLM_nonneg hμ
    (invOneSub_nonneg_of_gelfandRadius_lt_one (fun _ hy ↦ hca.pdCLM_nonneg hμ hy) hr _
      (hca.prCLM_nonneg hμ hx))

/-- Operator norm decay $\Vert D_\mu \Vert \le \Vert D_{\lambda_0}\Vert / (c (\mu - \lambda_0))$
for $\mu > \lambda_0$. -/
theorem norm_dirichletCLM_le {μ : ℝ} (hμ : hca.lambda0 < μ) :
    ‖hca.dirichletCLM μ (lt_of_lt_of_le hca.spectralBound_lt_lambda0
      (EReal.coe_le_coe_iff.mpr hμ.le))‖ ≤
      ‖hca.dirichletCLM hca.lambda0 hca.spectralBound_lt_lambda0‖ /
        (hca.resolventLowerConst * (μ - hca.lambda0)) := by
  have hμ_sb := lt_of_lt_of_le hca.spectralBound_lt_lambda0 (EReal.coe_le_coe_iff.mpr hμ.le)
  have hc := hca.resolventLowerConst_pos
  have hsub_pos : 0 < μ - hca.lambda0 := sub_pos.mpr hμ
  refine opNorm_le_of_nonneg (hca.dirichletCLM μ hμ_sb)
    (fun _ hy ↦ hca.dirichletCLM_nonneg hμ_sb hy) (by positivity) fun y hy ↦ ?_
  have hDμ_nn := hca.dirichletCLM_nonneg hμ_sb hy
  have hsub := dirichletLinearMapOfResolvent_sub tildeA G hca.surjective_G
    (hca.mem_resolventSet_kerOp hca.spectralBound_lt_lambda0)
    (hca.mem_resolventSet_kerOp hμ_sb) y
  have hle_D0 : (μ - hca.lambda0) • (kerOp tildeA G).resolvent hca.lambda0
      (hca.dirichletCLM μ hμ_sb y) ≤
      hca.dirichletCLM hca.lambda0 hca.spectralBound_lt_lambda0 y := by
    rw [dirichletCLM_apply, dirichletCLM_apply, ← hsub, sub_le_self_iff]; exact hDμ_nn
  have hnn_term : 0 ≤ (μ - hca.lambda0) •
      (kerOp tildeA G).resolvent hca.lambda0 (hca.dirichletCLM μ hμ_sb y) :=
    smul_nonneg hsub_pos.le (hca.resolvent_kerOp_nonneg hca.spectralBound_lt_lambda0 hDμ_nn)
  have hnorm_le := (norm_le_norm_of_nonneg_of_le hnn_term hle_D0).trans
    ((hca.dirichletCLM hca.lambda0 hca.spectralBound_lt_lambda0).le_opNorm y)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsub_pos] at hnorm_le
  have hprod : hca.resolventLowerConst * (μ - hca.lambda0) * ‖hca.dirichletCLM μ hμ_sb y‖ ≤
      ‖hca.dirichletCLM hca.lambda0 hca.spectralBound_lt_lambda0‖ * ‖y‖ := by
    calc hca.resolventLowerConst * (μ - hca.lambda0) * ‖hca.dirichletCLM μ hμ_sb y‖
        = (μ - hca.lambda0) * (hca.resolventLowerConst * ‖hca.dirichletCLM μ hμ_sb y‖) := by ring
      _ ≤ (μ - hca.lambda0) * ‖(kerOp tildeA G).resolvent hca.lambda0
            (hca.dirichletCLM μ hμ_sb y)‖ :=
          mul_le_mul_of_nonneg_left (hca.resolvent_lower_bound_lambda0 _ hDμ_nn) hsub_pos.le
      _ ≤ ‖hca.dirichletCLM hca.lambda0 hca.spectralBound_lt_lambda0‖ * ‖y‖ := hnorm_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hsub_pos)]; linarith

theorem tendsto_norm_dirichletCLM_zero :
    Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then ‖hca.dirichletCLM μ hμ‖ else 0) atTop (𝓝 0) := by
  have hlim : Tendsto (fun μ : ℝ ↦
      ‖hca.dirichletCLM hca.lambda0 hca.spectralBound_lt_lambda0‖ /
        (hca.resolventLowerConst * (μ - hca.lambda0))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop hca.resolventLowerConst_pos
        (tendsto_id.atTop_add tendsto_const_nhds))
  refine squeeze_zero' (Eventually.of_forall fun μ ↦ by split_ifs <;> positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop hca.lambda0] with μ hμ
  have hμ_sb := lt_of_lt_of_le hca.spectralBound_lt_lambda0 (EReal.coe_le_coe_iff.mpr hμ.le)
  rw [dite_eq_left hμ_sb]; exact hca.norm_dirichletCLM_le hμ

theorem tendsto_pdCLM_zero (y : Y) :
    Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then hca.pdCLM μ hμ y else 0) atTop (𝓝 0) :=
  tendsto_pdCLMOfBase_zero hca.resolventPositive_ker hca.surjective_G
    hca.dirichlet_nonneg_eventually hca.P_nonneg hca.weak_tendsto_PD_zero y

/-- **Lemma 4.1**: `BoundaryCouplingAssumptions` wrapper around
`tendsto_P_mul_resolvent_of_isPositive`: for every $z \in D(\tilde{A})$,
$\lim_{\lambda \to +\infty} \lambda P R(\lambda, A) z = P z$ in norm in $Y$. -/
theorem tendsto_P_mul_resolvent (z : tildeA.domain) :
    Tendsto (fun μ : ℝ ↦ if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      then μ • hca.prCLM μ hμ (z : X) else 0) atTop (𝓝 (P z)) :=
  (tendsto_P_mul_resolvent_of_isPositive hca.uncoupledSemigroup hca.uncoupledSemigroup_generator
    hca.uncoupledSemigroup_isPositive hca.surjective_G hca.dirichlet_nonneg_eventually
    hca.P_nonneg hca.weak_tendsto_PD_zero z).congr fun μ ↦ by
      by_cases hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
      · rw [dite_eq_left hμ, dite_eq_left hμ]; rfl
      · simp [hμ]

/-- Density of $D(\mathcal{A}) = \{x \in D(\tilde{A}) : G x = P x\}$ in $X$. -/
theorem dense_coupledOp_domain (hca : BoundaryCouplingAssumptions tildeA G P) :
    Dense ((coupledOp tildeA G P).domain : Set X) := by
  have hsub : ((kerOp tildeA G).domain : Set X) ⊆
      closure ((coupledOp tildeA G P).domain : Set X) := by
    intro x hx
    let z : tildeA.domain := ⟨x, (mem_kerOp_domain_iff tildeA G).mp hx |>.1⟩
    let lam₁ : ℝ := max hca.lambda0 hca.lambda1 + 1
    have hlam₁_gt0 : hca.lambda0 < lam₁ := by
      dsimp [lam₁]; linarith [le_max_left hca.lambda0 hca.lambda1]
    have hlam₁_ge1 : hca.lambda1 ≤ lam₁ := by
      dsimp [lam₁]; linarith [le_max_right hca.lambda0 hca.lambda1]
    have hlam₁_sb := lt_trans hca.spectralBound_lt_lambda0 (EReal.coe_lt_coe_iff.mpr hlam₁_gt0)
    have htend_tail_norm : Tendsto (fun μ : ℝ ↦
        (if hμ : spectralBound (kerOp tildeA G) < (μ : EReal) then ‖hca.dirichletCLM μ hμ‖ else 0) *
          (‖invOneSub (hca.pdCLM lam₁ hlam₁_sb)‖ *
            ‖if hμ : spectralBound (kerOp tildeA G) < (μ : EReal)
              then μ • hca.prCLM μ hμ x else 0‖)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hca.tendsto_norm_dirichletCLM_zero.mul
        (tendsto_const_nhds.mul (hca.tendsto_P_mul_resolvent z).norm)
    have htend_tail : Tendsto (fun μ : ℝ ↦ if hμ : lam₁ ≤ μ
        then (hca.dirichletCLM μ (lt_of_lt_of_le hlam₁_sb (EReal.coe_le_coe_iff.mpr hμ)))
          (invOneSub (hca.pdCLM μ (lt_of_lt_of_le hlam₁_sb (EReal.coe_le_coe_iff.mpr hμ)))
            (μ • hca.prCLM μ (lt_of_lt_of_le hlam₁_sb (EReal.coe_le_coe_iff.mpr hμ)) x))
        else 0) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_tail_norm
      filter_upwards [eventually_ge_atTop lam₁] with μ hμ
      have hμ_sb := lt_of_lt_of_le hlam₁_sb (EReal.coe_le_coe_iff.mpr hμ)
      have hinv_le := (norm_invOneSub_mono_of_nonneg (fun _ hy ↦ hca.pdCLM_nonneg hμ_sb hy)
        (fun _ hy ↦ (hca.pdCLM_antitone hlam₁_sb hμ hy).2)
        (hca.gelfandRadius_pdCLM_lt_one_of_le hlam₁_ge1)).2
      rw [dite_eq_left hμ, sub_zero, dite_eq_left hμ_sb, dite_eq_left hμ_sb]
      calc ‖hca.dirichletCLM μ hμ_sb (invOneSub (hca.pdCLM μ hμ_sb) (μ • hca.prCLM μ hμ_sb x))‖
          ≤ ‖hca.dirichletCLM μ hμ_sb‖ *
              (‖invOneSub (hca.pdCLM μ hμ_sb)‖ * ‖μ • hca.prCLM μ hμ_sb x‖) :=
            ((hca.dirichletCLM μ hμ_sb).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left
                ((invOneSub (hca.pdCLM μ hμ_sb)).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖hca.dirichletCLM μ hμ_sb‖ *
              (‖invOneSub (hca.pdCLM lam₁ hlam₁_sb)‖ * ‖μ • hca.prCLM μ hμ_sb x‖) := by gcongr
    have htend_res : Tendsto (fun μ : ℝ ↦ μ • (coupledOp tildeA G P).resolvent μ x)
        atTop (𝓝 x) := by
      simpa only [add_zero] using
        ((tendsto_smul_gen_resolvent hca.uncoupledSemigroup x).add htend_tail).congr' (by
          filter_upwards [eventually_ge_atTop lam₁] with μ hμ
          have hμ_sb := lt_of_lt_of_le hlam₁_sb (EReal.coe_le_coe_iff.mpr hμ)
          have hr_lt := hca.gelfandRadius_pdCLM_lt_one_of_le (hlam₁_ge1.trans hμ)
          rw [dite_eq_left hμ, hca.resolvent_coupledOp hμ_sb hr_lt, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_add, map_smul,
            map_smul, hca.uncoupledSemigroup_generator])
    refine mem_closure_of_tendsto htend_res ?_
    filter_upwards [eventually_ge_atTop lam₁] with μ hμ
    have hμ_sb := lt_of_lt_of_le hlam₁_sb (EReal.coe_le_coe_iff.mpr hμ)
    exact (coupledOp tildeA G P).domain.smul_mem μ (LinearPMap.resolvent_mem_domain
      (hca.mem_resolventSet_coupledOp hμ_sb (hca.gelfandRadius_pdCLM_lt_one_of_le
        (hlam₁_ge1.trans hμ))) x)
  exact fun x ↦ closure_minimal hsub isClosed_closure (hca.dense_ker x)

private def safeShift (hca : BoundaryCouplingAssumptions tildeA G P) : ℝ :=
  max hca.lambda0 hca.lambda1 + 1

private lemma spectralBound_lt_safeShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    spectralBound (kerOp tildeA G) < (hca.safeShift : EReal) :=
  lt_trans hca.spectralBound_lt_lambda0 (EReal.coe_lt_coe_iff.mpr (by
    dsimp [safeShift]; linarith [le_max_left hca.lambda0 hca.lambda1]))

private lemma lambda1_le_safeShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    hca.lambda1 ≤ hca.safeShift := by
  dsimp [safeShift]; linarith [le_max_right hca.lambda0 hca.lambda1]

private lemma coupled_ray_nonneg_from_safeShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∀ μ : ℝ, hca.safeShift ≤ μ →
      μ ∈ (coupledOp tildeA G P).resolventSet ∧
        ∀ x : X, 0 ≤ x → 0 ≤ (coupledOp tildeA G P).resolvent μ x := fun μ hμ ↦ by
  have hμ_sb := lt_of_lt_of_le hca.spectralBound_lt_safeShift (EReal.coe_le_coe_iff.mpr hμ)
  have hr := hca.gelfandRadius_pdCLM_lt_one_of_le (hca.lambda1_le_safeShift.trans hμ)
  exact ⟨hca.mem_resolventSet_coupledOp hμ_sb hr,
    fun x hx ↦ (hca.resolvent_coupledOp_nonneg_and_le hμ_sb hr hx).1.trans
      (hca.resolvent_coupledOp_nonneg_and_le hμ_sb hr hx).2⟩

private lemma exists_coupled_lower_bound_safeShift (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ x : X, 0 ≤ x → c₀ * ‖x‖ ≤ ‖(coupledOp tildeA G P).resolvent hca.safeShift x‖ := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_resolvent_lower_bound_of_spectralBound_lt
    hca.resolventPositive_ker hca.spectralBound_lt_lambda0 hca.resolventLowerConst_pos
    hca.resolvent_lower_bound_lambda0 hca.spectralBound_lt_safeShift
  refine ⟨c₀, hc₀, fun x hx ↦ ?_⟩
  have hle := hca.resolvent_coupledOp_nonneg_and_le hca.spectralBound_lt_safeShift
    (hca.gelfandRadius_pdCLM_lt_one_of_le hca.lambda1_le_safeShift) hx
  exact (hlow x hx).trans (norm_le_norm_of_nonneg_of_le hle.1 hle.2)

theorem coupled_exists (hca : BoundaryCouplingAssumptions tildeA G P) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = coupledOp tildeA G P ∧ T.IsPositive ∧
      (T.growthBound : EReal) = spectralBound (coupledOp tildeA G P) ∧
      HasSpectrumDeterminedGrowth T ∧
      ∀ S : StronglyContinuousSemigroup X, S.generator = coupledOp tildeA G P → S = T :=
  arendt_positive_semigroup_of_resolvent_lower_bound hca.dense_coupledOp_domain
    hca.coupled_ray_nonneg_from_safeShift
    hca.exists_coupled_lower_bound_safeShift.choose_spec.1
    hca.exists_coupled_lower_bound_safeShift.choose_spec.2

/-- Positive `C₀`-semigroup $\mathcal{T}$ generated by $\mathcal{A} = \tilde{A}|_{\ker(G - P)}$
via Arendt's theorem. -/
def coupledSemigroup : StronglyContinuousSemigroup X := hca.coupled_exists.choose

theorem coupledSemigroup_generator :
    hca.coupledSemigroup.generator = coupledOp tildeA G P :=
  hca.coupled_exists.choose_spec.1

theorem coupledSemigroup_isPositive : hca.coupledSemigroup.IsPositive :=
  hca.coupled_exists.choose_spec.2.1

theorem coupledSemigroup_growthBound :
    (hca.coupledSemigroup.growthBound : EReal) = spectralBound (coupledOp tildeA G P) :=
  hca.coupled_exists.choose_spec.2.2.1

theorem coupledSemigroup_hasSpectrumDeterminedGrowth :
    HasSpectrumDeterminedGrowth hca.coupledSemigroup :=
  hca.coupled_exists.choose_spec.2.2.2.1

theorem coupledSemigroup_eq {S : StronglyContinuousSemigroup X}
    (hS : S.generator = coupledOp tildeA G P) : S = hca.coupledSemigroup :=
  hca.coupled_exists.choose_spec.2.2.2.2 S hS

theorem coupledOp_isResolventPositive (hca : BoundaryCouplingAssumptions tildeA G P) :
    IsResolventPositive (coupledOp tildeA G P) :=
  hca.coupledSemigroup_generator ▸
    isResolventPositive_generator_of_isPositive hca.coupledSemigroup_isPositive

theorem mem_resolventSet_coupled {μ : ℝ}
    (hμ : spectralBound (coupledOp tildeA G P) < (μ : EReal)) :
    μ ∈ hca.coupledSemigroup.generator.resolventSet :=
  hca.coupledSemigroup_generator.symm ▸
    (hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hμ).1

/-- Semigroup domination $0 \le T(t) x \le \mathcal{T}(t) x$ for all $t \ge 0$ and $x \in X_+$. -/
theorem uncoupledSemigroup_le_coupledSemigroup (t : ℝ) {x : X} (hx : 0 ≤ x) :
    0 ≤ hca.uncoupledSemigroup.realOperator t x ∧
      hca.uncoupledSemigroup.realOperator t x ≤ hca.coupledSemigroup.realOperator t x := by
  refine ⟨hca.uncoupledSemigroup_isPositive.realOperator_nonneg t hx, ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [hca.uncoupledSemigroup.realOperator_of_nonpos ht,
      hca.coupledSemigroup.realOperator_of_nonpos ht]
  obtain ⟨ω₁, M₁, hb₁⟩ := hca.uncoupledSemigroup.existsGrowthBound
  obtain ⟨ω₂, M₂, hb₂⟩ := hca.coupledSemigroup.existsGrowthBound
  let ω : ℝ := max (max ω₁ ω₂) hca.safeShift
  have hbA : hca.uncoupledSemigroup.HasGrowthBound ω M₁ :=
    hb₁.mono_omega ((le_max_left ω₁ ω₂).trans (le_max_left _ _))
  have hbC : hca.coupledSemigroup.HasGrowthBound ω M₂ :=
    hb₂.mono_omega ((le_max_right ω₁ ω₂).trans (le_max_left _ _))
  have hT_ray : ∀ lam : ℝ, ω < lam → lam ∈ (kerOp tildeA G).resolventSet := fun lam hlam ↦
    hca.mem_resolventSet_kerOp (lt_trans hca.spectralBound_lt_safeShift
      (EReal.coe_lt_coe_iff.mpr ((le_max_right _ _).trans_lt hlam)))
  have hC_ray : ∀ lam : ℝ, ω < lam → lam ∈ (coupledOp tildeA G P).resolventSet := fun lam hlam ↦
    (hca.coupled_ray_nonneg_from_safeShift lam ((le_max_right _ _).trans hlam.le)).1
  have hpow_A : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, ω < lam →
      ‖(kerOp tildeA G).resolvent lam ^ n‖ ≤ M₁ / (lam - ω) ^ n := fun n _ lam hlam ↦ by
    simpa only [hca.uncoupledSemigroup_generator] using
      hca.uncoupledSemigroup.norm_generator_resolvent_pow_le hbA hlam n
  have hpow_C : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, ω < lam →
      ‖(coupledOp tildeA G P).resolvent lam ^ n‖ ≤ M₂ / (lam - ω) ^ n := fun n _ lam hlam ↦ by
    simpa only [hca.coupledSemigroup_generator] using
      hca.coupledSemigroup.norm_generator_resolvent_pow_le hbC hlam n
  have hS_A : hilleYosidaSemigroup hbA.one_le hT_ray hpow_A hca.dense_ker =
      hca.uncoupledSemigroup := hca.uncoupledSemigroup_eq (hilleYosidaSemigroup_generator _ _ _ _)
  have hS_C : hilleYosidaSemigroup hbC.one_le hC_ray hpow_C hca.dense_coupledOp_domain =
      hca.coupledSemigroup := hca.coupledSemigroup_eq (hilleYosidaSemigroup_generator _ _ _ _)
  let tnn : ℝ≥0 := Real.toNNReal t
  have hdiff := (tendsto_hilleYosidaSemigroup hbC.one_le hC_ray hpow_C
      hca.dense_coupledOp_domain tnn x).sub
    (tendsto_hilleYosidaSemigroup hbA.one_le hT_ray hpow_A hca.dense_ker tnn x)
  rw [hS_A, hS_C, ← hca.uncoupledSemigroup.realOperator_def,
    ← hca.coupledSemigroup.realOperator_def] at hdiff
  refine sub_nonneg.mp (isClosed_nonneg.mem_of_tendsto hdiff ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  refine sub_nonneg.mpr ?_
  rw [exp_yosidaApproximation, exp_yosidaApproximation,
    TauCeti.LinearPMap.resolvent_subScalar (hT_ray (lam + ω) (by linarith)),
    TauCeti.LinearPMap.resolvent_subScalar (hC_ray (lam + ω) (by linarith))]
  have hlamω_sb := lt_trans hca.spectralBound_lt_safeShift
    (EReal.coe_lt_coe_iff.mpr ((le_max_right _ _).trans_lt (by linarith : ω < lam + ω)))
  have hr_lamω := hca.gelfandRadius_pdCLM_lt_one_of_le
    (hca.lambda1_le_safeShift.trans ((le_max_right _ _).trans (by linarith : ω ≤ lam + ω)))
  have hexp_scalar : ∀ (U : X →L[ℝ] X) (y : X),
      (NormedSpace.exp ((-(t * lam)) • (1 : X →L[ℝ] X)) * U) y =
        Real.exp (-(t * lam)) • U y := fun U y ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      exp_smul_one_clm, smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have htnn : (tnn : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [htnn, hexp_scalar, hexp_scalar]
  refine smul_le_smul_of_nonneg_left
    (smul_le_smul_of_nonneg_left (exp_mono_of_nonneg_op ?_ ?_ hx).2 (Real.exp_pos _).le)
    (Real.exp_pos _).le
  · intro (y : X) hy
    exact smul_nonneg (mul_nonneg ht.le (pow_nonneg hlam.le 2))
      (hca.resolvent_coupledOp_nonneg_and_le hlamω_sb hr_lamω hy).1
  · intro (y : X) hy
    exact smul_le_smul_of_nonneg_left
      (hca.resolvent_coupledOp_nonneg_and_le hlamω_sb hr_lamω hy).2
      (mul_nonneg ht.le (pow_nonneg hlam.le 2))

theorem spectralBound_uncoupled_le_coupledOp (hca : BoundaryCouplingAssumptions tildeA G P) :
    spectralBound (kerOp tildeA G) ≤ spectralBound (coupledOp tildeA G P) := by
  rw [← hca.uncoupledSemigroup_growthBound, ← hca.coupledSemigroup_growthBound]
  nth_rw 2 [StronglyContinuousSemigroup.growthBound_def]
  rw [le_sInf_iff]
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  exact StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound
    (hca.uncoupledSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦
      (opNorm_mono_of_nonneg
        (fun _ hx ↦ hca.uncoupledSemigroup_isPositive.realOperator_nonneg t hx)
        (fun _ hx ↦ (hca.uncoupledSemigroup_le_coupledSemigroup t hx).2)).trans (hb.bound t ht))

private lemma norm_pdCLM_sub_le {μ₁ μ ν : ℝ}
    (hμ₁ : spectralBound (kerOp tildeA G) < (μ₁ : EReal)) (hμ₁μ : μ₁ ≤ μ) (hμ₁ν : μ₁ ≤ ν) :
    ‖hca.pdCLM ν (lt_of_lt_of_le hμ₁ (EReal.coe_le_coe_iff.mpr hμ₁ν)) -
        hca.pdCLM μ (lt_of_lt_of_le hμ₁ (EReal.coe_le_coe_iff.mpr hμ₁μ))‖ ≤
      |μ - ν| * ‖hca.prCLM μ (lt_of_lt_of_le hμ₁ (EReal.coe_le_coe_iff.mpr hμ₁μ))‖ *
        ‖hca.dirichletCLM μ₁ hμ₁‖ := by
  have hμ := lt_of_lt_of_le hμ₁ (EReal.coe_le_coe_iff.mpr hμ₁μ)
  have hν := lt_of_lt_of_le hμ₁ (EReal.coe_le_coe_iff.mpr hμ₁ν)
  have hDν_norm : ‖hca.dirichletCLM ν hν‖ ≤ ‖hca.dirichletCLM μ₁ hμ₁‖ :=
    opNorm_mono_of_nonneg (fun _ hy ↦ hca.dirichletCLM_nonneg hν hy)
      fun _ hy ↦ (hca.dirichletCLM_antitone hμ₁ hμ₁ν hy).2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [sub_apply, pdCLM_apply, pdCLM_apply, ← P.map_sub]
  have hdir := dirichletLinearMapOfResolvent_sub tildeA G hca.surjective_G
    (hca.mem_resolventSet_kerOp hμ) (hca.mem_resolventSet_kerOp hν) y
  have hdir' : dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν
        (hca.mem_resolventSet_kerOp hν) y -
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
        (hca.mem_resolventSet_kerOp hμ) y =
      (μ - ν) • ⟨(kerOp tildeA G).resolvent μ (hca.dirichletCLM ν hν y),
        (mem_kerOp_domain_iff tildeA G).mp
          (LinearPMap.resolvent_mem_domain (hca.mem_resolventSet_kerOp hμ) _) |>.1⟩ :=
    Subtype.ext (by
      rw [Submodule.coe_sub, show ((dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν
          (hca.mem_resolventSet_kerOp hν) y : X) - _) =
        -((dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
            (hca.mem_resolventSet_kerOp hμ) y : X) -
          (dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν
            (hca.mem_resolventSet_kerOp hν) y : X)) from by abel, hdir, ← neg_smul, neg_sub]
      rfl)
  rw [hdir', P.map_smul, norm_smul, Real.norm_eq_abs]
  change |μ - ν| * ‖hca.prCLM μ hμ (hca.dirichletCLM ν hν y)‖ ≤ _
  calc |μ - ν| * ‖hca.prCLM μ hμ (hca.dirichletCLM ν hν y)‖
      ≤ |μ - ν| * (‖hca.prCLM μ hμ‖ * (‖hca.dirichletCLM ν hν‖ * ‖y‖)) := by
        gcongr; exact ((hca.prCLM μ hμ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hca.dirichletCLM ν hν).le_opNorm y) (norm_nonneg _))
    _ ≤ |μ - ν| * (‖hca.prCLM μ hμ‖ * (‖hca.dirichletCLM μ₁ hμ₁‖ * ‖y‖)) := by gcongr
    _ = |μ - ν| * ‖hca.prCLM μ hμ‖ * ‖hca.dirichletCLM μ₁ hμ₁‖ * ‖y‖ := by ring

private lemma exists_lt_gelfandRadius_pdCLM_lt_one {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal))
    (hr : gelfandRadius (hca.pdCLM μ hμ) < 1) :
    ∃ μ' : ℝ, μ' < μ ∧ ∃ hμ' : spectralBound (kerOp tildeA G) < (μ' : EReal),
      gelfandRadius (hca.pdCLM μ' hμ') < 1 := by
  have hlt_pow : ∀ᶠ n : ℕ in atTop, ‖hca.pdCLM μ hμ ^ n‖ ^ (n : ℝ)⁻¹ < 1 :=
    (tendsto_gelfandRadius (hca.pdCLM μ hμ)).eventually_lt_const hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlt_pow.and (eventually_ge_atTop 1))
  obtain ⟨hN_lt, hN_ge⟩ := hN N le_rfl
  have hN_ne : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN_ge
  have hnorm_lt : ‖hca.pdCLM μ hμ ^ N‖ < 1 := by
    have hpow := Real.rpow_lt_rpow (by positivity) hN_lt (Nat.cast_pos.mpr hN_ge)
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_ne),
      Real.rpow_one, Real.one_rpow] at hpow
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_pow N).norm.continuousAt (x := hca.pdCLM μ hμ))
    (1 - ‖hca.pdCLM μ hμ ^ N‖) (sub_pos.mpr hnorm_lt)
  obtain ⟨μ₁, hμ₁_lt, hμ₁_sb⟩ : ∃ μ₁ : ℝ,
      μ₁ < μ ∧ spectralBound (kerOp tildeA G) < (μ₁ : EReal) := by
    induction hsb : spectralBound (kerOp tildeA G) with
    | bot => exact ⟨μ - 1, sub_one_lt μ, EReal.bot_lt_coe _⟩
    | top => exact False.elim (not_lt_of_ge (hsb ▸ le_top) hμ)
    | coe s =>
      have hs_lt : s < μ := EReal.coe_lt_coe_iff.mp (hsb ▸ hμ)
      exact ⟨(s + μ) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  let K : ℝ := ‖hca.prCLM μ hμ‖ * ‖hca.dirichletCLM μ₁ hμ₁_sb‖ + 1
  let ε : ℝ := min ((μ - μ₁) / 2) (δ / (2 * K))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ_pos (by positivity))
  let μ' : ℝ := μ - ε
  have hμ₁_le_μ' : μ₁ ≤ μ' := by
    dsimp [μ', ε]; linarith [min_le_left ((μ - μ₁) / 2) (δ / (2 * K))]
  have hμ'_sb := lt_of_lt_of_le hμ₁_sb (EReal.coe_le_coe_iff.mpr hμ₁_le_μ')
  refine ⟨μ', by dsimp [μ']; linarith, hμ'_sb, ?_⟩
  have hdist_lt : dist (hca.pdCLM μ' hμ'_sb) (hca.pdCLM μ hμ) < δ := by
    rw [dist_eq_norm]
    refine (hca.norm_pdCLM_sub_le hμ₁_sb hμ₁_lt.le hμ₁_le_μ').trans_lt ?_
    rw [show |μ - μ'| = ε by dsimp [μ']; rw [sub_sub_cancel, abs_of_pos hε_pos]]
    calc ε * ‖hca.prCLM μ hμ‖ * ‖hca.dirichletCLM μ₁ hμ₁_sb‖
        ≤ ε * K := by dsimp [K]; nlinarith [hε_pos.le]
      _ ≤ (δ / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = δ / 2 := by field_simp [show K ≠ 0 by positivity]
      _ < δ := half_lt_self hδ_pos
  have hnorm_N : ‖hca.pdCLM μ' hμ'_sb ^ N‖ < 1 := by
    have h := hδ hdist_lt; rw [Real.dist_eq] at h
    linarith [le_abs_self (‖hca.pdCLM μ' hμ'_sb ^ N‖ - ‖hca.pdCLM μ hμ ^ N‖)]
  exact (gelfandRadius_le_norm_pow (hca.pdCLM μ' hμ'_sb) hN_ne).trans_lt
    (Real.rpow_lt_one (norm_nonneg _) hnorm_N (inv_pos.mpr (Nat.cast_pos.mpr hN_ge)))

private lemma gelfandRadius_pdCLM_lt_one_of_spectralBound_coupledOp_lt {μ : ℝ}
    (hμ_C : spectralBound (coupledOp tildeA G P) < (μ : EReal))
    (hμ_A : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    gelfandRadius (hca.pdCLM μ hμ_A) < 1 := by
  let T_op : Y →L[ℝ] Y := hca.pdCLM μ hμ_A
  have hT_nn : ∀ y : Y, 0 ≤ y → 0 ≤ T_op y := fun _ hy ↦ hca.pdCLM_nonneg hμ_A hy
  let ν : ℝ := max (μ + 1) hca.lambda1
  have hμ_lt_ν : μ < ν := by dsimp [ν]; linarith [le_max_left (μ + 1) hca.lambda1]
  have hν_A := lt_trans hμ_A (EReal.coe_lt_coe_iff.mpr hμ_lt_ν)
  have hν_resA := hca.mem_resolventSet_kerOp hν_A
  have hμ_resC := (hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hμ_C).1
  have hRμ_nn := (hca.coupledOp_isResolventPositive.mem_resolventSet_and_resolvent_nonneg hμ_C).2
  let invν : Y →L[ℝ] Y := invOneSub (hca.pdCLM ν hν_A)
  have hunitν := isUnit_one_sub_and_inv_nonneg_of_gelfandRadius_lt_one
    (fun _ hy ↦ hca.pdCLM_nonneg hν_A hy) (hca.gelfandRadius_pdCLM_lt_one_of_le (le_max_right _ _))
  let u_ν_dom : Y →ₗ[ℝ] tildeA.domain :=
    (dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν hν_resA).comp invν.toLinearMap
  have hu_ν_nn : ∀ v : Y, 0 ≤ v → 0 ≤ (u_ν_dom v : X) := fun v hv ↦
    hca.dirichletCLM_nonneg hν_A (hunitν.2.2.2 v hv)
  have hu_ν_GP : ∀ v : Y, G (u_ν_dom v) - P (u_ν_dom v) = v := fun v ↦ by
    change G (dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν hν_resA (invν v)) -
      P (dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν hν_resA (invν v)) = v
    rw [gamma_dirichletLinearMapOfResolvent]; exact congrArg (fun L : Y →L[ℝ] Y ↦ L v) hunitν.2.1
  let RμC_dom : X →ₗ[ℝ] tildeA.domain :=
    { toFun := fun x ↦ ⟨(coupledOp tildeA G P).resolvent μ x,
        (mem_coupledOp_domain_iff tildeA G P).mp (LinearPMap.resolvent_mem_domain hμ_resC x) |>.1⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext ((coupledOp tildeA G P).resolvent μ |>.map_add x₁ x₂)
      map_smul' := fun c x ↦ Subtype.ext ((coupledOp tildeA G P).resolvent μ |>.map_smul c x) }
  let M0_dom : Y →ₗ[ℝ] tildeA.domain :=
    u_ν_dom + (ν - μ) • (RμC_dom.comp (tildeA.domain.subtype.comp u_ν_dom))
  let L_pos : Y →ₗ[ℝ] Y := P.comp M0_dom
  obtain ⟨C_L, hC_L_nn, hC_L⟩ := LinearMap.exists_norm_apply_le_of_nonneg L_pos fun y hy ↦
    hca.P_nonneg _ (add_nonneg (hu_ν_nn y hy)
      (smul_nonneg (sub_nonneg.mpr hμ_lt_ν.le) (hRμ_nn _ (hu_ν_nn y hy))))
  refine gelfandRadius_lt_one_of_partialSums_bdd hT_nn ⟨1 + C_L, fun N ↦ ?_⟩
  refine opNorm_le_of_nonneg (∑ k ∈ Finset.range N, T_op ^ k)
    (fun y hy ↦ by
      rw [sum_apply]; exact Finset.sum_nonneg fun k _ ↦ pow_nonneg_of_nonneg_op hT_nn k hy)
    (by linarith) fun y hy ↦ ?_
  cases N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_apply, norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg y)
  | succ m =>
    let z_m : tildeA.domain := ∑ k ∈ Finset.range m,
      dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
        (hca.mem_resolventSet_kerOp hμ_A) ((T_op ^ k) y)
    have hz_m_GP : G z_m - P z_m = y - (T_op ^ m) y := by
      have htele : ∀ k : ℕ, G (∑ j ∈ Finset.range k,
          dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
            (hca.mem_resolventSet_kerOp hμ_A) ((T_op ^ j) y)) -
          P (∑ j ∈ Finset.range k,
            dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
              (hca.mem_resolventSet_kerOp hμ_A) ((T_op ^ j) y)) = y - (T_op ^ k) y := fun k ↦ by
        induction k with
        | zero => simp [ContinuousLinearMap.one_def]
        | succ k ih =>
          rw [Finset.sum_range_succ, G.map_add, P.map_add, gamma_dirichletLinearMapOfResolvent]
          have hP_term : P (dirichletLinearMapOfResolvent tildeA G hca.surjective_G μ
              (hca.mem_resolventSet_kerOp hμ_A) ((T_op ^ k) y)) = (T_op ^ (k + 1)) y := by
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; rfl
          rw [hP_term, show (G (∑ j ∈ Finset.range k, _) + (T_op ^ k) y) -
              (P (∑ j ∈ Finset.range k, _) + (T_op ^ (k + 1)) y) =
            (G (∑ j ∈ Finset.range k, _) - P (∑ j ∈ Finset.range k, _)) +
              ((T_op ^ k) y - (T_op ^ (k + 1)) y) by abel, ih]; abel
      exact htele m
    have hz_m_tildeA : tildeA z_m = μ • (z_m : X) := by
      dsimp [z_m]
      rw [show tildeA (∑ k ∈ Finset.range m, _) = ∑ k ∈ Finset.range m, tildeA _ from
        map_sum tildeA.toFun _ _, Submodule.coe_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ tildeA_dirichletLinearMapOfResolvent tildeA G
        hca.surjective_G μ (hca.mem_resolventSet_kerOp hμ_A) ((T_op ^ k) y)
    let diff_v : Y := y - (T_op ^ m) y
    let w_m : tildeA.domain := z_m - u_ν_dom diff_v
    have hw_m_domC : (w_m : X) ∈ (coupledOp tildeA G P).domain := by
      rw [mem_coupledOp_domain_iff]
      refine ⟨w_m.2, sub_eq_zero.mp ?_⟩
      change G (z_m - u_ν_dom diff_v) - P (z_m - u_ν_dom diff_v) = 0
      rw [G.map_sub, P.map_sub,
        show (G z_m - G (u_ν_dom diff_v)) - (P z_m - P (u_ν_dom diff_v)) =
          (G z_m - P z_m) - (G (u_ν_dom diff_v) - P (u_ν_dom diff_v)) by abel,
        hz_m_GP, hu_ν_GP diff_v, sub_self]
    have hres_w : μ • (w_m : X) - coupledOp tildeA G P ⟨w_m.1, hw_m_domC⟩ =
        (ν - μ) • (u_ν_dom diff_v : X) := by
      rw [coupledOp_apply]
      have hw_sub : (⟨w_m.1, (mem_coupledOp_domain_iff tildeA G P).mp hw_m_domC |>.1⟩ :
          tildeA.domain) = z_m - u_ν_dom diff_v := Subtype.ext rfl
      have hu_ν_tildeA : tildeA (u_ν_dom diff_v) = ν • (u_ν_dom diff_v : X) :=
        tildeA_dirichletLinearMapOfResolvent tildeA G hca.surjective_G ν hν_resA (invν diff_v)
      rw [hw_sub, tildeA.map_sub, hz_m_tildeA, hu_ν_tildeA,
        show (w_m : X) = (z_m : X) - (u_ν_dom diff_v : X) from rfl, smul_sub, sub_smul]; abel
    have hR_apply := LinearPMap.resolvent_smul_sub_apply hμ_resC ⟨w_m.1, hw_m_domC⟩
    rw [hres_w, map_smul] at hR_apply
    have hz_eq : (z_m : X) = (u_ν_dom diff_v : X) +
        (ν - μ) • (coupledOp tildeA G P).resolvent μ (u_ν_dom diff_v : X) :=
      eq_add_of_sub_eq' hR_apply.symm
    have hM0_sub_z : 0 ≤ (M0_dom y : X) - (z_m : X) := by
      have heq_sub : (M0_dom y : X) - (z_m : X) =
          (u_ν_dom ((T_op ^ m) y) : X) +
            (ν - μ) • (coupledOp tildeA G P).resolvent μ (u_ν_dom ((T_op ^ m) y) : X) := by
        rw [hz_eq]
        change ((u_ν_dom y : X) + (ν - μ) • (coupledOp tildeA G P).resolvent μ (u_ν_dom y : X)) -
            ((u_ν_dom (y - (T_op ^ m) y) : X) +
              (ν - μ) • (coupledOp tildeA G P).resolvent μ (u_ν_dom (y - (T_op ^ m) y) : X)) = _
        rw [u_ν_dom.map_sub, Submodule.coe_sub, map_sub, smul_sub]; abel
      rw [heq_sub]
      have hTm_nn : 0 ≤ (T_op ^ m) y := pow_nonneg_of_nonneg_op hT_nn m hy
      exact add_nonneg (hu_ν_nn _ hTm_nn)
        (smul_nonneg (sub_nonneg.mpr hμ_lt_ν.le) (hRμ_nn _ (hu_ν_nn _ hTm_nn)))
    have hP_z_le : P z_m ≤ L_pos y := by
      rw [← sub_nonneg, show L_pos y - P z_m = P (M0_dom y - z_m) from (P.map_sub _ _).symm]
      exact hca.P_nonneg _ hM0_sub_z
    have hsum_eq : (∑ k ∈ Finset.range (m + 1), T_op ^ k) y = y + P z_m := by
      rw [sum_apply, Finset.sum_range_succ', pow_zero, one_apply_eq_self, add_comm]
      congr 1; dsimp [z_m]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]; rfl
    have hsum_nn : 0 ≤ (∑ k ∈ Finset.range (m + 1), T_op ^ k) y := by
      rw [sum_apply]; exact Finset.sum_nonneg fun k _ ↦ pow_nonneg_of_nonneg_op hT_nn k hy
    calc ‖(∑ k ∈ Finset.range (m + 1), T_op ^ k) y‖
        ≤ ‖y + L_pos y‖ :=
          norm_le_norm_of_nonneg_of_le hsum_nn (hsum_eq ▸ add_le_add_right hP_z_le y)
      _ ≤ ‖y‖ + ‖L_pos y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + C_L * ‖y‖ := add_le_add_right (hC_L y) _
      _ = (1 + C_L) * ‖y‖ := by ring

/-- **Spectral equivalence (El Gantouh 2024, Theorem 1 / eq. `(4.2)` characterization)**:
$s(\mathcal{A}) < \mu \iff s(A) < \mu \wedge r(P D_\mu) < 1$. -/
theorem spectralBound_coupledOp_lt_iff (hca : BoundaryCouplingAssumptions tildeA G P) (μ : ℝ) :
    spectralBound (coupledOp tildeA G P) < (μ : EReal) ↔
      ∃ hμ : spectralBound (kerOp tildeA G) < (μ : EReal),
        gelfandRadius (hca.pdCLM μ hμ) < 1 := by
  refine ⟨fun hμ_C ↦ ?_, fun ⟨hμ_A, hr⟩ ↦ ?_⟩
  · have hμ_A := lt_of_le_of_lt hca.spectralBound_uncoupled_le_coupledOp hμ_C
    exact ⟨hμ_A, hca.gelfandRadius_pdCLM_lt_one_of_spectralBound_coupledOp_lt hμ_C hμ_A⟩
  · obtain ⟨μ', hμ'_lt, hμ'_A, hr'⟩ := hca.exists_lt_gelfandRadius_pdCLM_lt_one hμ_A hr
    have hle_μ' : spectralBound (coupledOp tildeA G P) ≤ (μ' : EReal) := by
      rw [spectralBound_def, sSup_le_iff]
      rintro _ ⟨ν, hν_spec, rfl⟩
      rw [EReal.coe_le_coe_iff]
      by_contra hlt; push Not at hlt
      have hν_A := lt_trans hμ'_A (EReal.coe_lt_coe_iff.mpr hlt)
      have hrν : gelfandRadius (hca.pdCLM ν hν_A) < 1 :=
        (gelfandRadius_mono_of_nonneg (fun _ hy ↦ hca.pdCLM_nonneg hν_A hy)
          fun _ hy ↦ (hca.pdCLM_antitone hμ'_A hlt.le hy).2).trans_lt hr'
      exact (LinearPMap.mem_spectrum_iff _ ν).mp hν_spec (hca.mem_resolventSet_coupledOp hν_A hrν)
    exact lt_of_le_of_lt hle_μ' (EReal.coe_lt_coe_iff.mpr hμ'_lt)

/-- Fixed-$\mu$ spectral equivalence for $\mu > s(A)$:
$s(\mathcal{A}) < \mu \iff r(P D_\mu) < 1$. -/
theorem spectralBound_coupledOp_lt_iff_of_lt {μ : ℝ}
    (hμ : spectralBound (kerOp tildeA G) < (μ : EReal)) :
    spectralBound (coupledOp tildeA G P) < (μ : EReal) ↔
      gelfandRadius (hca.pdCLM μ hμ) < 1 :=
  (hca.spectralBound_coupledOp_lt_iff μ).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ, h⟩⟩

/-- **Stability characterization (El Gantouh 2024, Theorem 2)**:
$\omega_0(\mathcal{T}) < 0 \iff s(A) < 0 \wedge r(P D_0) < 1$. -/
theorem coupledSemigroup_growthBound_lt_zero_iff :
    hca.coupledSemigroup.growthBound < 0 ↔
      ∃ h0 : spectralBound (kerOp tildeA G) < (0 : EReal),
        gelfandRadius (hca.pdCLM 0 h0) < 1 := by
  have h1 : hca.coupledSemigroup.growthBound < 0 ↔
      spectralBound (coupledOp tildeA G P) < (0 : EReal) := by
    rw [hca.coupledSemigroup_growthBound]
  exact h1.trans (hca.spectralBound_coupledOp_lt_iff 0)

end BoundaryCouplingAssumptions
end CoupledResolventAndSemigroup

end Papers.arxiv_2604_11031

end
