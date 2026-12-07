module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_20008.FlowMatching
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Single-Particle Flow Matching, Gradient Equivalence, and GW-CFM Baseline

This module formalizes single-particle conditional flow matching (`\label{eq:particle CFM}`,
Theorem 5.5 `\label{thm:particle loss}` and Symmetry Remark, Appendix A.9) and the GW-CFM /
FGW-CFM linear-displacement conditional flow matching baseline (Appendix B.7, `\label{app:GW-CFM}`,
Eq. (82) `\label{eq:CFM app}`) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang, *Dynamic
Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard Lean
axioms.

## Main declarations

* `particleMarginalLoss`, `particleCFMLoss`, `particleVarianceConst`,
  `integral_inner_particleMarginalVelocity_eq`,
  `integral_inner_particleMarginalVelocity_of_continuous_bounded`,
  `particleCFMLoss_eq_particleMarginalLoss_add_const_of_particleMarginalVelocity`,
  `isMinOn_particleCFMLoss_of_particleMarginalVelocity`,
  `fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss_of_particleMarginalVelocity`,
  `gradient_particleCFMLoss_eq_gradient_particleMarginalLoss_of_particleMarginalVelocity`,
  `particleCFMLoss₂`, `particleCFMLoss_convex_combo_eq`:
  single-particle CFM losses, projection identity, Fréchet derivative and gradient equivalence for
  `particleMarginalVelocity` on `particleMarginalFlow`, and symmetric affine combinations.
* `displacementCFMLoss`, `displacementMarginalFlow`, `displacementMarginalVelocity`,
  `displacementVarianceConst`, `displacementCFMLoss_eq_particleMarginalLoss_add_const`,
  `isMinOn_displacementCFMLoss`, `displacementCFMLoss_eq_particleCFMLoss_of_fst`:
  linear displacement conditional flow matching objective (GW-CFM / FGW-CFM baseline) and its
  variance decomposition.

## Source correspondence

* Section 5.2 & Appendix A.9 (Eq. (22) `\label{eq:particle CFM}`, Theorem 5.5
  `\label{thm:particle loss}`, Symmetry Remark, Eqs. (71)–(72)) ↔ `particleMarginalLoss`,
  `particleCFMLoss`, `integral_inner_particleMarginalVelocity_eq`,
  `particleCFMLoss_eq_particleMarginalLoss_add_const_of_particleMarginalVelocity`,
  `fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss_of_particleMarginalVelocity`,
  `gradient_particleCFMLoss_eq_gradient_particleMarginalLoss_of_particleMarginalVelocity`,
  `particleCFMLoss₂`, `particleCFMLoss_convex_combo_eq`.
* Appendix B.7 (`\label{app:GW-CFM}`, Eq. (82) `\label{eq:CFM app}`) ↔ `displacementCFMLoss`,
  `displacementMarginalFlow`, `displacementMarginalVelocity`,
  `displacementCFMLoss_eq_particleMarginalLoss_add_const`, `isMinOn_displacementCFMLoss`,
  `displacementCFMLoss_eq_particleCFMLoss_of_fst`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_20008

/-! ### Section 5.2 & Appendix A.9: Single-Particle Flow Matching and Gradient Equivalence -/

section ParticleFlowMatching

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Single-particle marginal flow matching loss $\mathcal{L}_M(\bm{\theta})$. -/
@[expose]
def particleMarginalLoss (ρ : ℝ → Measure E) (v_marg v_θ : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ a, ‖v_θ t a - v_marg t a‖ ^ 2 ∂(ρ t)

@[grind =]
theorem particleMarginalLoss_def (ρ : ℝ → Measure E) (v_marg v_θ : ℝ → E → E) :
    particleMarginalLoss ρ v_marg v_θ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ a, ‖v_θ t a - v_marg t a‖ ^ 2 ∂(ρ t) := rfl

/-- `particleMarginalLoss` is always non-negative. -/
theorem particleMarginalLoss_nonneg (ρ : ℝ → Measure E) (v_marg v_θ : ℝ → E → E) :
    0 ≤ particleMarginalLoss ρ v_marg v_θ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `particleMarginalLoss` vanishes at `v_θ = v_marg`. -/
@[simp]
theorem particleMarginalLoss_self (ρ : ℝ → Measure E) (v_marg : ℝ → E → E) :
    particleMarginalLoss ρ v_marg v_marg = 0 := by simp [particleMarginalLoss_def]

/-- Single-particle conditional flow matching loss $\mathcal{L}_C(\bm{\theta})$. -/
@[expose]
def particleCFMLoss [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x : (E × E) × (E × E) → ℝ → E) (v_θ : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖v_θ t (x ω t) - deriv (x ω) t‖ ^ 2 ∂q

@[grind =]
theorem particleCFMLoss_def [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x : (E × E) × (E × E) → ℝ → E) (v_θ : ℝ → E → E) :
    particleCFMLoss q x v_θ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖v_θ t (x ω t) - deriv (x ω) t‖ ^ 2 ∂q := rfl

/-- The $\bm{\theta}$-independent conditional velocity variance constant for single-particle flow
matching. -/
@[expose]
def particleVarianceConst [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (v_marg : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ((∫ ω, ‖deriv (x ω) t‖ ^ 2 ∂q) -
    ∫ a, ‖v_marg t a‖ ^ 2 ∂(particleMarginalFlow (pairMarginalFlow q x y) t))

@[grind =]
theorem particleVarianceConst_def [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (v_marg : ℝ → E → E) :
    particleVarianceConst q x y v_marg = ∫ t in Ioo (0 : ℝ) 1, ((∫ ω, ‖deriv (x ω) t‖ ^ 2 ∂q) -
      ∫ a, ‖v_marg t a‖ ^ 2 ∂(particleMarginalFlow (pairMarginalFlow q x y) t)) := rfl

/-- **Single-Particle Inner-Product Projection Identity for `particleMarginalVelocity`**:
for any `AEStronglyMeasurable` field `v : E → E` such that `(p ↦ ⟪v p.1, u₁ t p⟫)` is
`π t`-integrable, integrating `⟪v x, particleMarginalVelocity π u₁ t x⟫` against
`particleMarginalFlow π t` equals integrating `⟪v p.1, u₁ t p⟫` against `π t`. -/
theorem integral_inner_particleMarginalVelocity_eq [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    {u₁ : ℝ → E × E → E} {v : E → E} (t : ℝ)
    (hv : AEStronglyMeasurable v (particleMarginalFlow π t))
    (hu₁ : Integrable (u₁ t) (π t))
    (h_inner : Integrable (fun p : E × E ↦ inner ℝ (v p.1) (u₁ t p)) (π t)) :
    ∫ x, inner ℝ (v x) (particleMarginalVelocity π u₁ t x) ∂(particleMarginalFlow π t) =
      ∫ p, inner ℝ (v p.1) (u₁ t p) ∂(π t) := by
  have hm : MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance ≤
      (inferInstance : MeasurableSpace (E × E)) := measurable_fst.comap_le
  have hvm : StronglyMeasurable (particleMarginalVelocity π u₁ t) :=
    (measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib
  rw [particleMarginalFlow_def, Measure.fst, integral_map measurable_fst.aemeasurable
    (continuous_inner.comp_aestronglyMeasurable (hv.prodMk hvm.aestronglyMeasurable))]
  have hqmp : QuasiMeasurePreserving (Prod.fst : E × E → E) (π t) (particleMarginalFlow π t) :=
    ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hv_mFst : AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance]
      (fun p : E × E ↦ v p.1) (π t) :=
    ⟨fun p ↦ (hv.mk v) p.1, hv.stronglyMeasurable_mk.comp_measurable (comap_measurable _),
      hqmp.ae_eq_comp hv.ae_eq_mk⟩
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ (E := E))
    hv_mFst h_inner hu₁
  have hfn : (fun p : E × E ↦ (innerSL ℝ (E := E) (v p.1)) (u₁ t p)) =
      fun p : E × E ↦ inner ℝ (v p.1) (u₁ t p) := funext fun p ↦ innerSL_apply_apply ℝ _ _
  rw [hfn] at hpull
  have hae2 : (fun p : E × E ↦ inner ℝ (v p.1) (particleMarginalVelocity π u₁ t p.1)) =ᵐ[π t]
      (π t)[fun p : E × E ↦ inner ℝ (v p.1) (u₁ t p) |
        MeasurableSpace.comap Prod.fst inferInstance] := by
    filter_upwards [particleMarginalVelocity_comp_fst_ae_eq_condExp π t hu₁, hpull] with p hp₁ hp₂
    rw [hp₁, hp₂, innerSL_apply_apply ℝ]
  rw [integral_congr_ae hae2, integral_condExp hm]

/-- Specialization of `integral_clm_particleMarginalVelocity_eq` to `L x := innerSL ℝ (v x)` for a
continuous bounded vector field `v : E → E`. -/
theorem integral_inner_particleMarginalVelocity_of_continuous_bounded
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    {u₁ : ℝ → E × E → E} {v : E → E} (t : ℝ) (hu₁ : Integrable (u₁ t) (π t))
    (hv : Continuous v) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C) :
    ∫ x, inner ℝ (v x) (particleMarginalVelocity π u₁ t x) ∂(particleMarginalFlow π t) =
      ∫ p, inner ℝ (v p.1) (u₁ t p) ∂(π t) := by
  let L : E → E →L[ℝ] ℝ := fun x ↦ innerSL ℝ (v x)
  have hLC (x : E) : ‖L x‖ ≤ C := by simpa [L, innerSL_apply_norm] using hC x
  simpa [L, innerSL_apply_apply] using
    integral_clm_particleMarginalVelocity_eq π t hu₁ ((innerSL ℝ).continuous.comp hv) hLC

private def particleJointVelocity [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x : (E × E) × (E × E) → ℝ → E) (t : ℝ) (a : E) : E :=
  ∫ w : E, w ∂(ProbabilityTheory.condDistrib
    (fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1)
    (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, x r.2 r.1))
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, a))

private lemma stronglyMeasurable_particleJointVelocity [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (q : Measure ((E × E) × (E × E)))
    [IsFiniteMeasure q] (x : (E × E) × (E × E) → ℝ → E) :
    StronglyMeasurable (Function.uncurry (particleJointVelocity q x)) :=
  (measurable_snd (α := ℝ × E)).stronglyMeasurable.integral_condDistrib

private lemma particleJointVelocity_ae_eq_condExp [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (q : Measure ((E × E) × (E × E)))
    [IsFiniteMeasure q] {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hx_int : Integrable (fun r ↦ deriv (x r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (fun r ↦ particleJointVelocity q x r.1 (x r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ deriv (x r.2) r.1 |
        MeasurableSpace.comap (fun r ↦ (r.1, x r.2 r.1)) inferInstance] :=
  (ProbabilityTheory.condExp_ae_eq_integral_condDistrib'
    (measurable_fst.prodMk (hxy.1.comp measurable_swap)) hx_int).symm

/-- For a.e. `t ∈ (0, 1)`, `particleMarginalVelocity (pairMarginalFlow q x y)
(pairMarginalVelocity₁ q x y) t` agrees `ρ_t`-a.e. with `particleJointVelocity q x t`. -/
private lemma ae_particleMarginalVelocity_eq_condDistrib
    [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hx_int : Integrable (fun r ↦ deriv (x r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y) t
        =ᵐ[particleMarginalFlow (pairMarginalFlow q x y) t] particleJointVelocity q x t := by
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν := μT.prod q
  let G₁ : ℝ × ((E × E) × (E × E)) → ℝ × E := fun r ↦ (r.1, x r.2 r.1)
  let G₂ : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  have hG₁ : Measurable G₁ := measurable_fst.prodMk (hxy.1.comp measurable_swap)
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hm₁₂ : MeasurableSpace.comap G₁ inferInstance ≤ MeasurableSpace.comap G₂ inferInstance := by
    change MeasurableSpace.comap ((fun z : ℝ × (E × E) ↦ (z.1, z.2.1)) ∘ G₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst.prodMk measurable_snd.fst).comap_le
  have hm₂ : MeasurableSpace.comap G₂ inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ((E × E) × (E × E)))) := hG₂.comap_le
  have hm₁ := hm₁₂.trans hm₂
  have hu₁_cond := (ae_eq_condExp_pairMarginalVelocity q hxy hx_int hy_int).1
  have hvj_cond := particleJointVelocity_ae_eq_condExp q hxy hx_int
  have hu₁_sm := stronglyMeasurable_pairMarginalVelocity₁ q x y
  have hvj_sm := stronglyMeasurable_particleJointVelocity q x
  have hu₁_int : Integrable (fun r ↦ pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1)) ν :=
    integrable_condExp.congr hu₁_cond.symm
  have hvj_int : Integrable (fun r ↦ particleJointVelocity q x r.1 (x r.2 r.1)) ν :=
    integrable_condExp.congr hvj_cond.symm
  have hu₁_slice : ∀ᵐ t ∂μT,
      Integrable (pairMarginalVelocity₁ q x y t) (pairMarginalFlow q x y t) := by
    filter_upwards [hu₁_int.prod_right_ae] with t ht; rw [pairMarginalFlow_def]
    exact (integrable_map_measure
      (hu₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      ((hxy.1.prodMk hxy.2.1).comp measurable_prodMk_right).aemeasurable).2 ht
  have hvj_slice : ∀ᵐ t ∂μT, Integrable (particleJointVelocity q x t)
      (particleMarginalFlow (pairMarginalFlow q x y) t) := by
    filter_upwards [hvj_int.prod_right_ae] with t ht
    rw [particleMarginalFlow_pairMarginalFlow q hxy t]
    exact (integrable_map_measure
      (hvj_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (hxy.1.comp measurable_prodMk_right).aemeasurable).2 ht
  let ρ := particleMarginalFlow (pairMarginalFlow q x y)
  let vm := particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)
  let vj := particleJointVelocity q x
  have hvm_slice : ∀ᵐ t ∂μT, Integrable (vm t) (ρ t) := by
    filter_upwards [hu₁_slice] with t ht
    exact ⟨((measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.2 ((lintegral_enorm_particleMarginalVelocity_le _ t ht).trans_lt
        ht.2)⟩
  have h_set_eq : ∀ A : Set E, MeasurableSet A → ∀ᵐ t ∂μT,
      (∫ a in A, vm t a ∂(ρ t)) = ∫ a in A, vj t a ∂(ρ t) := by
    intro A hA
    let S_A : Set (ℝ × ((E × E) × (E × E))) := G₁ ⁻¹' (univ ×ˢ A)
    have hSA : MeasurableSet S_A := hG₁ (MeasurableSet.univ.prod hA)
    let f_u : ℝ × ((E × E) × (E × E)) → E :=
      S_A.indicator fun r ↦ pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1)
    let f_j : ℝ × ((E × E) × (E × E)) → E := S_A.indicator fun r ↦ vj r.1 (x r.2 r.1)
    have h_ae_Fu_Fj : (fun t ↦ ∫ ω, f_u (t, ω) ∂q) =ᵐ[μT] fun t ↦ ∫ ω, f_j (t, ω) ∂q := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (hu₁_int.indicator hSA).integral_prod_left (hvj_int.indicator hSA).integral_prod_left
        fun B hB _ ↦ ?_
      have hB_u : ∫ t in B, (∫ ω, f_u (t, ω) ∂q) ∂μT = ∫ r in B ×ˢ univ, f_u r ∂ν := by
        simpa using (setIntegral_prod f_u ((hu₁_int.indicator hSA).integrableOn
          (s := B ×ˢ univ))).symm
      have hB_j : ∫ t in B, (∫ ω, f_j (t, ω) ∂q) ∂μT = ∫ r in B ×ˢ univ, f_j r ∂ν := by
        simpa using (setIntegral_prod f_j ((hvj_int.indicator hSA).integrableOn
          (s := B ×ˢ univ))).symm
      have h_inter : (B ×ˢ univ) ∩ S_A = G₁ ⁻¹' (B ×ˢ A) := by ext r; simp [S_A, G₁]
      have hBA_m1 : MeasurableSet[MeasurableSpace.comap G₁ inferInstance] (G₁ ⁻¹' (B ×ˢ A)) :=
        ⟨B ×ˢ A, hB.prod hA, rfl⟩
      rw [hB_u, hB_j, setIntegral_indicator hSA, setIntegral_indicator hSA, h_inter,
        setIntegral_congr_ae (hm₁ _ hBA_m1) (hu₁_cond.mono fun r hr _ ↦ hr),
        setIntegral_condExp hm₂ hx_int (hm₁₂ _ hBA_m1),
        setIntegral_congr_ae (hm₁ _ hBA_m1) (hvj_cond.mono fun r hr _ ↦ hr),
        setIntegral_condExp hm₁ hx_int hBA_m1]
    filter_upwards [hu₁_slice, h_ae_Fu_Fj] with t hu₁t hFuFj
    have hxt : Measurable fun ω : (E × E) × (E × E) ↦ x ω t :=
      hxy.1.comp measurable_prodMk_right
    have hΓt : Measurable fun ω : (E × E) × (E × E) ↦ (x ω t, y ω t) :=
      (hxy.1.prodMk hxy.2.1).comp measurable_prodMk_right
    have hvm : StronglyMeasurable (vm t) :=
      (measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib
    have hFu_eq : ∫ ω, f_u (t, ω) ∂q = ∫ a in A, vm t a ∂(ρ t) := by
      have h_ind : (fun ω ↦ f_u (t, ω)) = ((fun ω ↦ x ω t) ⁻¹' A).indicator
          (fun ω ↦ pairMarginalVelocity₁ q x y t (x ω t, y ω t)) := by
        ext ω; by_cases h : x ω t ∈ A <;> simp [f_u, S_A, G₁, h]
      rw [h_ind, integral_indicator (hxt hA)]
      calc ∫ ω in (fun ω ↦ x ω t) ⁻¹' A, pairMarginalVelocity₁ q x y t (x ω t, y ω t) ∂q
          = ∫ p in Prod.fst ⁻¹' A, pairMarginalVelocity₁ q x y t p ∂(pairMarginalFlow q x y t) := by
            rw [pairMarginalFlow_def]
            exact (setIntegral_map (measurable_fst hA)
              (hu₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
              hΓt.aemeasurable).symm
        _ = ∫ p in Prod.fst ⁻¹' A, vm t p.1 ∂(pairMarginalFlow q x y t) := by
            rw [← setIntegral_condExp measurable_fst.comap_le hu₁t ⟨A, hA, rfl⟩]
            exact setIntegral_congr_ae (measurable_fst hA)
              ((particleMarginalVelocity_comp_fst_ae_eq_condExp _ t hu₁t).symm.mono fun _ h _ ↦ h)
        _ = ∫ a in A, vm t a ∂(ρ t) := by
            dsimp only [ρ]; rw [particleMarginalFlow_def, Measure.fst]
            exact (setIntegral_map hA hvm.aestronglyMeasurable measurable_fst.aemeasurable).symm
    have hFj_eq : ∫ ω, f_j (t, ω) ∂q = ∫ a in A, vj t a ∂(ρ t) := by
      have h_ind : (fun ω ↦ f_j (t, ω)) =
          ((fun ω ↦ x ω t) ⁻¹' A).indicator (fun ω ↦ vj t (x ω t)) := by
        ext ω; by_cases h : x ω t ∈ A <;> simp [f_j, S_A, G₁, h]
      dsimp only [ρ]; rw [h_ind, integral_indicator (hxt hA),
        particleMarginalFlow_pairMarginalFlow q hxy t]
      exact (setIntegral_map hA
        (hvj_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable hxt.aemeasurable).symm
    rw [← hFu_eq, ← hFj_eq, hFuFj]
  let ℬ := TopologicalSpace.countableBasis E
  let 𝒜 : Set (Set E) := sInter '' {F : Set (Set E) | F.Finite ∧ F ⊆ ℬ}
  have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := by
    rintro _ ⟨F, ⟨hFf, hFB⟩, rfl⟩
    exact (hFf.isOpen_sInter fun U hU ↦
      TopologicalSpace.isOpen_of_mem_countableBasis (hFB hU)).measurableSet
  have h𝒜_pi : IsPiSystem 𝒜 := by
    rintro _ ⟨F₁, ⟨hF₁f, hF₁B⟩, rfl⟩ _ ⟨F₂, ⟨hF₂f, hF₂B⟩, rfl⟩ _
    exact ⟨F₁ ∪ F₂, ⟨hF₁f.union hF₂f, union_subset hF₁B hF₂B⟩, sInter_union F₁ F₂⟩
  have h𝒜_gen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom 𝒜 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le h𝒜_meas)
    rw [BorelSpace.measurable_eq (α := E),
      borel_eq_generateFrom_of_subbasis (TopologicalSpace.eq_generateFrom_countableBasis E)]
    exact MeasurableSpace.generateFrom_mono fun U hU ↦
      ⟨{U}, ⟨finite_singleton U, singleton_subset_iff.2 hU⟩, sInter_singleton U⟩
  have h_ae_𝒜 : ∀ᵐ t ∂μT, ∀ A ∈ 𝒜, (∫ a in A, vm t a ∂(ρ t)) = ∫ a in A, vj t a ∂(ρ t) :=
    (ae_ball_iff ((countable_ofPred_finite_subset
      (TopologicalSpace.countable_countableBasis E)).image _)).2 fun A hA ↦
      h_set_eq A (h𝒜_meas A hA)
  filter_upwards [hvm_slice, hvj_slice, h_ae_𝒜] with t hvm_t hvj_t h_eq_𝒜
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hvm_t hvj_t fun s hs _ ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter h𝒜_gen h𝒜_pi with
  | empty => simp
  | basic A hA => exact h_eq_𝒜 A hA
  | compl s hs ih =>
    have huniv : (∫ a, vm t a ∂(ρ t)) = ∫ a, vj t a ∂(ρ t) := by
      simpa using h_eq_𝒜 univ ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩
    rw [setIntegral_compl hs hvm_t, setIntegral_compl hs hvj_t, huniv, ih (measure_lt_top _ _)]
  | iUnion f hdisj hf ih =>
    rw [integral_iUnion hf hdisj hvm_t.integrableOn, integral_iUnion hf hdisj hvj_t.integrableOn]
    exact tsum_congr fun i ↦ ih i (measure_lt_top _ _)

/-- **Single-Particle Conditional vs Marginal Loss Expansion for `particleMarginalVelocity`**:
directly for `particleMarginalFlow (pairMarginalFlow q x y)` and
`particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)` without any
assumed projection identity,
$\mathcal{L}_C(\bm{\theta}) = \mathcal{L}_M(\bm{\theta}) + C_{\mathrm{particle}}$. -/
theorem particleCFMLoss_eq_particleMarginalLoss_add_const_of_particleMarginalVelocity
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    {v_θ : ℝ → E → E} (hv_meas : Measurable (Function.uncurry v_θ))
    (hx_sq : Integrable (fun r ↦ ‖deriv (x r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hv_sq : Integrable (fun r ↦ ‖v_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    particleCFMLoss q x v_θ =
      particleMarginalLoss (particleMarginalFlow (pairMarginalFlow q x y))
          (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)) v_θ +
        particleVarianceConst q x y
          (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)) := by
  have hdx_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1 :=
    (measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1).comp measurable_swap
  have hx_int := integrable_of_norm_sq_integrable hdx_m.aestronglyMeasurable hx_sq
  have hae_v := ae_particleMarginalVelocity_eq_condDistrib q hxy hx_int hy_int
  let ρ := particleMarginalFlow (pairMarginalFlow q x y)
  let vm := particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)
  let vj := particleJointVelocity q x
  have hml : particleMarginalLoss ρ vm v_θ = particleMarginalLoss ρ vj v_θ := by
    rw [particleMarginalLoss_def, particleMarginalLoss_def]
    refine integral_congr_ae (hae_v.mono fun t ht ↦ ?_)
    exact integral_congr_ae (ht.mono fun a ha ↦ by dsimp only [vm, vj] at ha ⊢; rw [ha])
  have hvc : particleVarianceConst q x y vm = particleVarianceConst q x y vj := by
    rw [particleVarianceConst_def, particleVarianceConst_def]
    refine integral_congr_ae (hae_v.mono fun t ht ↦ ?_)
    have heq : (∫ a, ‖vm t a‖ ^ 2 ∂(ρ t)) = ∫ a, ‖vj t a‖ ^ 2 ∂(ρ t) :=
      integral_congr_ae (ht.mono fun a ha ↦ by dsimp only [vm, vj] at ha ⊢; rw [ha])
    dsimp only; rw [heq]
  rw [show particleMarginalLoss ρ _ v_θ = particleMarginalLoss ρ vm v_θ from rfl,
    show particleVarianceConst q x y _ = particleVarianceConst q x y vm from rfl,
    hml, hvc, particleCFMLoss_def, particleMarginalLoss_def, particleVarianceConst_def]
  dsimp only [ρ, vj]
  simp_rw [particleMarginalFlow_pairMarginalFlow q hxy]
  exact integral_cfm_eq_marginal_add_const_of_condExp q x hxy.1 hv_meas
    (stronglyMeasurable_particleJointVelocity q x)
    (u_target := fun t ω ↦ deriv (x ω) t)
    hdx_m.aestronglyMeasurable hx_sq hv_sq
    (particleJointVelocity_ae_eq_condExp q hxy hx_int)

/-- **Minimality of `particleMarginalVelocity` for `particleCFMLoss`**:
`particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)` achieves the
minimum `particleVarianceConst` of `particleCFMLoss q x` over all measurable square-integrable
single-particle velocity fields `v_θ`. -/
theorem isMinOn_particleCFMLoss_of_particleMarginalVelocity
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (v_θ : ℝ → E → E) (hv_meas : Measurable (Function.uncurry v_θ))
    (hx_sq : Integrable (fun r ↦ ‖deriv (x r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hv_sq : Integrable (fun r ↦ ‖v_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    particleCFMLoss q x
        (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)) ≤
        particleCFMLoss q x v_θ ∧
      particleCFMLoss q x
        (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)) =
        particleVarianceConst q x y
          (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)) := by
  have hdx_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1 :=
    (measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1).comp measurable_swap
  have hx_int := integrable_of_norm_sq_integrable hdx_m.aestronglyMeasurable hx_sq
  have hvj_sm := stronglyMeasurable_particleJointVelocity q x
  have hvj_sq := integrable_norm_sq_of_ae_eq_condExp
    (particleJointVelocity_ae_eq_condExp q hxy hx_int)
    (hvj_sm.comp_measurable
      (measurable_fst.prodMk (hxy.1.comp measurable_swap))).aestronglyMeasurable hx_sq
  have hae_v := ae_particleMarginalVelocity_eq_condDistrib q hxy hx_int hy_int
  let ρ := particleMarginalFlow (pairMarginalFlow q x y)
  let vm := particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)
  let vj := particleJointVelocity q x
  have h_cf_marg : particleCFMLoss q x vm = particleCFMLoss q x vj := by
    rw [particleCFMLoss_def, particleCFMLoss_def]
    refine integral_congr_ae (hae_v.mono fun t ht ↦ ?_)
    rw [particleMarginalFlow_pairMarginalFlow q hxy t] at ht
    exact integral_congr_ae ((ae_of_ae_map (hxy.1.comp measurable_prodMk_right).aemeasurable
      ht).mono fun ω h ↦ by
        dsimp only [vm, vj, Function.comp_apply, Function.uncurry_apply_pair] at h ⊢; rw [h])
  have h_zero : particleMarginalLoss ρ vm vj = 0 := by
    rw [particleMarginalLoss_def]
    have h0 : (fun t ↦ ∫ a, ‖vj t a - vm t a‖ ^ 2 ∂(ρ t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_v] with t ht
      have hsub0 : (fun a ↦ ‖vj t a - vm t a‖ ^ 2) =ᵐ[ρ t] fun _ ↦ (0 : ℝ) :=
        ht.mono fun a ha ↦ by
          dsimp only [vm, vj] at ha ⊢; rw [ha, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae hsub0, integral_zero]
    rw [integral_congr_ae h0, integral_zero]
  have hself : particleCFMLoss q x vm = particleVarianceConst q x y vm := by
    rw [h_cf_marg, particleCFMLoss_eq_particleMarginalLoss_add_const_of_particleMarginalVelocity
      q hxy hvj_sm.measurable hx_sq hy_int hvj_sq, h_zero, zero_add]
  refine ⟨?_, hself⟩
  rw [hself, particleCFMLoss_eq_particleMarginalLoss_add_const_of_particleMarginalVelocity
    q hxy hv_meas hx_sq hy_int hv_sq]
  linarith [particleMarginalLoss_nonneg ρ vm v_θ]

private theorem fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss [NormedSpace ℝ E]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (q : Measure ((E × E) × (E × E))) (x : (E × E) × (E × E) → ℝ → E)
    (ρ : ℝ → Measure E) (v_marg : ℝ → E → E) (v_param : Θ → ℝ → E → E) {C : ℝ}
    (h_eq : ∀ θ', particleCFMLoss q x (v_param θ') =
      particleMarginalLoss ρ v_marg (v_param θ') + C) (θ : Θ) :
    fderiv ℝ (fun θ' ↦ particleCFMLoss q x (v_param θ')) θ =
      fderiv ℝ (fun θ' ↦ particleMarginalLoss ρ v_marg (v_param θ')) θ := by
  rw [funext h_eq, fderiv_add_const]

private theorem gradient_particleCFMLoss_eq_gradient_particleMarginalLoss [NormedSpace ℝ E]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (q : Measure ((E × E) × (E × E))) (x : (E × E) × (E × E) → ℝ → E)
    (ρ : ℝ → Measure E) (v_marg : ℝ → E → E) (v_param : Θ → ℝ → E → E) {C : ℝ}
    (h_eq : ∀ θ', particleCFMLoss q x (v_param θ') =
      particleMarginalLoss ρ v_marg (v_param θ') + C) (θ : Θ) :
    gradient (fun θ' ↦ particleCFMLoss q x (v_param θ')) θ =
      gradient (fun θ' ↦ particleMarginalLoss ρ v_marg (v_param θ')) θ := by
  unfold gradient
  rw [fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss q x ρ v_marg v_param h_eq]

/-- **Fréchet Derivative Equivalence for `particleMarginalVelocity`**: directly for
`particleMarginalFlow (pairMarginalFlow q x y)` and
`particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)` without any
assumed projection or loss-equivalence identity. -/
theorem fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss_of_particleMarginalVelocity
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (v_param : Θ → ℝ → E → E) (hv_meas : ∀ θ', Measurable (Function.uncurry (v_param θ')))
    (hx_sq : Integrable (fun r ↦ ‖deriv (x r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hv_sq : ∀ θ', Integrable (fun r ↦ ‖v_param θ' r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) (θ : Θ) :
    fderiv ℝ (fun θ' ↦ particleCFMLoss q x (v_param θ')) θ =
      fderiv ℝ (fun θ' ↦ particleMarginalLoss (particleMarginalFlow (pairMarginalFlow q x y))
        (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y))
        (v_param θ')) θ :=
  fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss q x
    (particleMarginalFlow (pairMarginalFlow q x y))
    (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)) v_param
    (fun θ' ↦ particleCFMLoss_eq_particleMarginalLoss_add_const_of_particleMarginalVelocity
      q hxy (hv_meas θ') hx_sq hy_int (hv_sq θ')) θ

/-- **Gradient Equivalence $\nabla_{\bm{\theta}} \mathcal{L}_M(\bm{\theta}) =
\nabla_{\bm{\theta}} \mathcal{L}_C(\bm{\theta})$ for `particleMarginalVelocity`**: directly for
`particleMarginalFlow (pairMarginalFlow q x y)` and
`particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y)` without any
assumed projection or loss-equivalence identity. -/
theorem gradient_particleCFMLoss_eq_gradient_particleMarginalLoss_of_particleMarginalVelocity
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (v_param : Θ → ℝ → E → E) (hv_meas : ∀ θ', Measurable (Function.uncurry (v_param θ')))
    (hx_sq : Integrable (fun r ↦ ‖deriv (x r.2) r.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hv_sq : ∀ θ', Integrable (fun r ↦ ‖v_param θ' r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) (θ : Θ) :
    gradient (fun θ' ↦ particleCFMLoss q x (v_param θ')) θ =
      gradient (fun θ' ↦ particleMarginalLoss (particleMarginalFlow (pairMarginalFlow q x y))
        (particleMarginalVelocity (pairMarginalFlow q x y) (pairMarginalVelocity₁ q x y))
        (v_param θ')) θ := by
  unfold gradient
  rw [fderiv_particleCFMLoss_eq_fderiv_particleMarginalLoss_of_particleMarginalVelocity
    q hxy v_param hv_meas hx_sq hy_int hv_sq θ]

/-- Second-particle conditional flow matching loss. -/
@[expose]
def particleCFMLoss₂ [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (y : (E × E) × (E × E) → ℝ → E) (v_θ : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖v_θ t (y ω t) - deriv (y ω) t‖ ^ 2 ∂q

@[grind =]
theorem particleCFMLoss₂_def [NormedSpace ℝ E] (q : Measure ((E × E) × (E × E)))
    (y : (E × E) × (E × E) → ℝ → E) (v_θ : ℝ → E → E) :
    particleCFMLoss₂ q y v_θ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖v_θ t (y ω t) - deriv (y ω) t‖ ^ 2 ∂q := rfl

/-- **Symmetry of First- and Second-Particle Conditional Losses**: if `q.map Prod.swap = q` and
`y (Prod.swap ω) = x ω`, then `particleCFMLoss₂ q y v_θ = particleCFMLoss q x v_θ` and any
affine combination equals `particleCFMLoss q x v_θ`. -/
theorem particleCFMLoss_convex_combo_eq [NormedSpace ℝ E]
    (q : Measure ((E × E) × (E × E))) (hq_symm : q.map Prod.swap = q)
    {x y : (E × E) × (E × E) → ℝ → E}
    (hxy_symm : ∀ ω, y (Prod.swap ω) = x ω) (v_θ : ℝ → E → E)
    (hint : ∀ t ∈ Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun ω ↦ ‖v_θ t (y ω t) - deriv (y ω) t‖ ^ 2) q) (α : ℝ) :
    particleCFMLoss₂ q y v_θ = particleCFMLoss q x v_θ ∧
      (1 - α) * particleCFMLoss q x v_θ + α * particleCFMLoss₂ q y v_θ =
        particleCFMLoss q x v_θ := by
  have heq : particleCFMLoss₂ q y v_θ = particleCFMLoss q x v_θ := by
    rw [particleCFMLoss₂_def, particleCFMLoss_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hmap := integral_map measurable_swap.aemeasurable (by rw [hq_symm]; exact hint t ht)
    rw [hq_symm] at hmap; rw [hmap]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hxy_symm ω])
  exact ⟨heq, by rw [heq]; ring⟩

end ParticleFlowMatching

/-! ### Appendix B.7: GW-CFM / FGW-CFM Linear-Displacement Baseline -/

section DisplacementBaselineCFM

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **Linear-Displacement Conditional Flow Matching Loss** for the GW-CFM / FGW-CFM baselines
using a coupling `γ` on `E × E` and linear displacement interpolation
`x_t = (1 - t) • x₀ + t • x₁` with velocity `x₁ - x₀`. -/
@[expose]
def displacementCFMLoss [NormedSpace ℝ E] (γ : Measure (E × E)) (v_θ : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ p : E × E, ‖v_θ t (travellingDirac p.1 p.2 t) - (p.2 - p.1)‖ ^ 2 ∂γ

@[grind =]
theorem displacementCFMLoss_def [NormedSpace ℝ E] (γ : Measure (E × E)) (v_θ : ℝ → E → E) :
    displacementCFMLoss γ v_θ =
      ∫ t in Ioo (0 : ℝ) 1,
        ∫ p : E × E, ‖v_θ t (travellingDirac p.1 p.2 t) - (p.2 - p.1)‖ ^ 2 ∂γ := rfl

/-- Marginal probability flow induced by a coupling `γ` along linear displacement paths
`travellingDirac`. -/
@[expose]
def displacementMarginalFlow [NormedSpace ℝ E] (γ : Measure (E × E)) (t : ℝ) : Measure E :=
  γ.map (fun p : E × E ↦ travellingDirac p.1 p.2 t)

@[grind =]
theorem displacementMarginalFlow_def [NormedSpace ℝ E] (γ : Measure (E × E)) (t : ℝ) :
    displacementMarginalFlow γ t = γ.map (fun p : E × E ↦ travellingDirac p.1 p.2 t) := rfl

/-- Canonical marginal velocity field of the displacement baseline obtained by conditioning
`p.2 - p.1` on `(t, travellingDirac p.1 p.2 t)`. -/
@[expose]
def displacementMarginalVelocity [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (γ : Measure (E × E)) [IsFiniteMeasure γ] (t : ℝ) (x : E) : E :=
  ∫ w : E, w ∂(ProbabilityTheory.condDistrib
    (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1)
    (fun r : ℝ × (E × E) ↦ (r.1, travellingDirac r.2.1 r.2.2 r.1))
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ) (t, x))

/-- Conditional variance constant for the displacement CFM baseline loss. -/
@[expose]
def displacementVarianceConst [NormedSpace ℝ E] (γ : Measure (E × E)) (v_marg : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ((∫ p : E × E, ‖p.2 - p.1‖ ^ 2 ∂γ) -
    ∫ a, ‖v_marg t a‖ ^ 2 ∂(displacementMarginalFlow γ t))

@[grind =]
theorem displacementVarianceConst_def [NormedSpace ℝ E] (γ : Measure (E × E))
    (v_marg : ℝ → E → E) :
    displacementVarianceConst γ v_marg = ∫ t in Ioo (0 : ℝ) 1,
      ((∫ p : E × E, ‖p.2 - p.1‖ ^ 2 ∂γ) -
        ∫ a, ‖v_marg t a‖ ^ 2 ∂(displacementMarginalFlow γ t)) := rfl

private lemma stronglyMeasurable_displacementMarginalVelocity [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (γ : Measure (E × E)) [IsFiniteMeasure γ] :
    StronglyMeasurable (Function.uncurry (displacementMarginalVelocity γ)) :=
  (measurable_snd (α := ℝ × E)).stronglyMeasurable.integral_condDistrib

private lemma displacementMarginalVelocity_ae_eq_condExp [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (γ : Measure (E × E)) [IsFiniteMeasure γ]
    (hγ_int : Integrable (fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ)) :
    (fun r : ℝ × (E × E) ↦ displacementMarginalVelocity γ r.1 (travellingDirac r.2.1 r.2.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod γ]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ)[fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1 |
        MeasurableSpace.comap (fun r : ℝ × (E × E) ↦ (r.1, travellingDirac r.2.1 r.2.2 r.1))
          inferInstance] := by
  have hG : Measurable fun r : ℝ × (E × E) ↦ (r.1, travellingDirac r.2.1 r.2.2 r.1) :=
    measurable_fst.prodMk (Continuous.measurable (by
      change Continuous fun r : ℝ × (E × E) ↦ (1 - r.1) • r.2.1 + r.1 • r.2.2; fun_prop))
  exact (ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hG hγ_int).symm

/-- **Displacement Baseline Loss Decomposition**:
$\mathcal{L}_{\mathrm{CFM}}(\bm{\theta}) =
\mathcal{L}_M(\bm{\theta}) + C_{\mathrm{disp}}$. -/
theorem displacementCFMLoss_eq_particleMarginalLoss_add_const [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (γ : Measure (E × E)) [IsFiniteMeasure γ]
    {v_θ : ℝ → E → E} (hv_meas : Measurable (Function.uncurry v_θ))
    (hdiff_sq : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ)
    (hv_sq : Integrable (fun r : ℝ × (E × E) ↦ ‖v_θ r.1 (travellingDirac r.2.1 r.2.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ)) :
    displacementCFMLoss γ v_θ =
      particleMarginalLoss (displacementMarginalFlow γ) (displacementMarginalVelocity γ) v_θ +
        displacementVarianceConst γ (displacementMarginalVelocity γ) := by
  have hdisp_cont : Continuous fun p : (E × E) × ℝ ↦ travellingDirac p.1.1 p.1.2 p.2 := by
    change Continuous fun p : (E × E) × ℝ ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2; fun_prop
  have hdiff_cont : Continuous fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1 := by fun_prop
  have hdiff_prod_sq : Integrable (fun r : ℝ × (E × E) ↦ ‖r.2.2 - r.2.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ) :=
    hdiff_sq.comp_snd (μ := volume.restrict (Ioo (0 : ℝ) 1))
  have hdiff_int := integrable_of_norm_sq_integrable hdiff_cont.aestronglyMeasurable hdiff_prod_sq
  rw [displacementCFMLoss_def, particleMarginalLoss_def, displacementVarianceConst_def]
  simp_rw [displacementMarginalFlow_def]
  exact integral_cfm_eq_marginal_add_const_of_condExp γ
    (fun p t ↦ travellingDirac p.1 p.2 t) hdisp_cont.measurable hv_meas
    (stronglyMeasurable_displacementMarginalVelocity γ)
    (u_target := fun _ p ↦ p.2 - p.1)
    hdiff_cont.aestronglyMeasurable hdiff_prod_sq hv_sq
    (displacementMarginalVelocity_ae_eq_condExp γ hdiff_int)

/-- **Minimality of `displacementMarginalVelocity` for `displacementCFMLoss`**: the conditional
expectation velocity field minimizes `displacementCFMLoss γ`. -/
theorem isMinOn_displacementCFMLoss [InnerProductSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (γ : Measure (E × E)) [IsFiniteMeasure γ]
    (v_θ : ℝ → E → E) (hv_meas : Measurable (Function.uncurry v_θ))
    (hdiff_sq : Integrable (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2) γ)
    (hv_sq : Integrable (fun r : ℝ × (E × E) ↦ ‖v_θ r.1 (travellingDirac r.2.1 r.2.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ)) :
    displacementCFMLoss γ (displacementMarginalVelocity γ) ≤ displacementCFMLoss γ v_θ ∧
      displacementCFMLoss γ (displacementMarginalVelocity γ) =
        displacementVarianceConst γ (displacementMarginalVelocity γ) := by
  have hdisp_cont : Continuous fun r : ℝ × (E × E) ↦
      (r.1, travellingDirac r.2.1 r.2.2 r.1) := by
    change Continuous fun r : ℝ × (E × E) ↦ (r.1, (1 - r.1) • r.2.1 + r.1 • r.2.2); fun_prop
  have hdiff_cont : Continuous fun r : ℝ × (E × E) ↦ r.2.2 - r.2.1 := by fun_prop
  have hdiff_prod_sq : Integrable (fun r : ℝ × (E × E) ↦ ‖r.2.2 - r.2.1‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod γ) :=
    hdiff_sq.comp_snd (μ := volume.restrict (Ioo (0 : ℝ) 1))
  have hdiff_int := integrable_of_norm_sq_integrable hdiff_cont.aestronglyMeasurable hdiff_prod_sq
  have hvm_sm := stronglyMeasurable_displacementMarginalVelocity γ
  have hvm_sq := integrable_norm_sq_of_ae_eq_condExp
    (displacementMarginalVelocity_ae_eq_condExp γ hdiff_int)
    (hvm_sm.comp_measurable hdisp_cont.measurable).aestronglyMeasurable hdiff_prod_sq
  have hself : displacementCFMLoss γ (displacementMarginalVelocity γ) =
      displacementVarianceConst γ (displacementMarginalVelocity γ) := by
    rw [displacementCFMLoss_eq_particleMarginalLoss_add_const γ hvm_sm.measurable hdiff_sq hvm_sq,
      particleMarginalLoss_self, zero_add]
  refine ⟨?_, hself⟩
  rw [hself, displacementCFMLoss_eq_particleMarginalLoss_add_const γ hv_meas hdiff_sq hv_sq]
  linarith [particleMarginalLoss_nonneg (displacementMarginalFlow γ)
    (displacementMarginalVelocity γ) v_θ]

/-- When a two-particle plan `q` has first marginal `q.fst = γ` (for example `q = γ.prod γ` with a
probability coupling `γ`) and `x` is the travelling-Dirac family on `ω.1`, `particleCFMLoss q x`
reduces identically to `displacementCFMLoss γ`. -/
theorem displacementCFMLoss_eq_particleCFMLoss_of_fst [NormedSpace ℝ E]
    (q : Measure ((E × E) × (E × E))) (γ : Measure (E × E)) (hfst : q.fst = γ)
    (v_θ : ℝ → E → E)
    (hint : ∀ t ∈ Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun p : E × E ↦ ‖v_θ t (travellingDirac p.1 p.2 t) - (p.2 - p.1)‖ ^ 2)
        γ) :
    displacementCFMLoss γ v_θ =
      particleCFMLoss q (fun ω : (E × E) × (E × E) ↦ travellingDirac ω.1.1 ω.1.2) v_θ := by
  rw [displacementCFMLoss_def, particleCFMLoss_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hfst' : q.map Prod.fst = γ := hfst
  rw [← hfst', integral_map measurable_fst.aemeasurable (by rw [hfst']; exact hint t ht)]
  simp only [deriv_travellingDirac]

end DisplacementBaselineCFM

end Papers.arxiv_2609_20008
