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

public import Papers.arxiv_2604_11031.KineticNetworkISS

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Kinetic Transport Networks: Pointwise Transmission Formula and Examples 5.1 & 5.2

This module formalizes the pointwise almost-everywhere series representation of the network
transmission operator $\Lambda$ for countable index sets `J` together with the two illustrative
delay-measure examples at the end of Section 5 of `arXiv:2604.11031v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Universal $\lambda = 0$ Stieltjes evaluation & `[Countable J]` transmission formula**:
   `stieltjesExpCLM_zero`, `routingCLM_coeFn_of_countable`,
   `routingXiCLM_zero_coeFn_of_countable`, `transmissionOp_coeFn_of_sub_eq_smul_id`, and
   `transmissionOp_coeFn_tsum_of_sub_eq_smul_id`.
2. **Example 5.1 (Dirac delay measures $d\eta_j(\theta) = \delta_{-r_j}(\theta)\,d\theta$)**:
   `diracDelayEta`, `delayMeasureAssumptions_diracDelayEta`,
   `isPositiveStieltjesFamily_diracDelayEta`, `eVariationOn_diracDelayEta_eq`,
   `varSup_diracDelayEta_eq_one`, `stieltjesExpCLM_diracDelayEta_zero`,
   `transmissionOp_diracDelayEta_coeFn`, `norm_transmissionOp_diracDelayEta_le`, and
   `example51_isExpLpISS`.
3. **Example 5.2 (Exponential delay measures $d\eta_j(\theta) = e^{\vartheta_j \theta}\,d\theta$)**:
   `expDelayEta`, `delayMeasureAssumptions_expDelayEta`,
   `isPositiveStieltjesFamily_expDelayEta`, `eVariationOn_expDelayEta_eq`,
   `varSup_expDelayEta_le_rSup`, `stieltjesExpCLM_expDelayEta_zero`,
   `transmissionOp_expDelayEta_coeFn`, `norm_transmissionOp_expDelayEta_le_of_mass_conservation`,
   `example52_isExpLpISS`, and `example52_iss_estimate`.

## Main declarations

* `Papers.arxiv_2604_11031.stieltjesExpCLM_zero`
* `Papers.arxiv_2604_11031.transmissionOp_coeFn_of_sub_eq_smul_id`
* `Papers.arxiv_2604_11031.diracDelayEta`,
  `Papers.arxiv_2604_11031.example51_isExpLpISS`
* `Papers.arxiv_2604_11031.expDelayEta`,
  `Papers.arxiv_2604_11031.example52_isExpLpISS`,
  `Papers.arxiv_2604_11031.example52_iss_estimate`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (lines
  1169–1202, Examples 5.1 & 5.2).

## Formalization notes

* In `Yassine_ISS.tex` Examples 5.1 & 5.2 (`lines 1177, 1195`), the componentwise displays
  write $\beta_j(v, v')$ and $g(v')$ instead of $\beta_i(v, v')$ and $g_j(v')$, and Example 5.2
  places the $i$-th delay factor $\vartheta_i^{-1}(1 - e^{-\vartheta_i r_i})$ with index $j$
  outside the sum over $j \in J$. `transmissionOp_diracDelayEta_coeFn` and
  `transmissionOp_expDelayEta_coeFn` state the exact componentwise formulas matching
  $\Lambda = L e_0 \circ \mathcal{F} \Xi_0$ (eq. `(5.10)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Private Helpers -/

private lemma nontrivial_velocitySpace {vmin vmax : ℝ} (hv : vmin < vmax) :
    Nontrivial (VelocitySpace vmin vmax) := by
  have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 (velocityMeasure vmin vmax) := memLp_const 1
  refine ⟨⟨hmem.toLp _, 0, fun h0 ↦ ?_⟩⟩
  have hnorm : ‖hmem.toLp _‖ = vmax - vmin := by
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable,
      velocityMeasure_def, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_one, one_mul,
      ENNReal.toReal_ofReal (sub_pos.mpr hv).le]
  have h0' : ‖(0 : VelocitySpace vmin vmax)‖ = 0 := norm_zero
  rw [h0, h0'] at hnorm
  linarith [sub_pos.mpr hv]

private lemma summable_routing_norm {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hM : HasColumnL1Bound M) (h : JunctionSpace J vmin vmax) (i : J) :
    Summable (fun j : J ↦ ‖M i j • h j‖) := by
  rw [hasColumnL1Bound_def] at hM
  obtain ⟨C, _, hC⟩ := hM
  have hh : Summable (fun j : J ↦ ‖h j‖) := by
    simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hh.mul_left C)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (((hC j).1.le_tsum i fun k _ ↦ abs_nonneg (M k j)).trans (hC j).2) (norm_nonneg (h j))

private lemma summable_routing_terms {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hM : HasColumnL1Bound M) (h : JunctionSpace J vmin vmax) (i : J) :
    Summable (fun j : J ↦ M i j • h j) :=
  Summable.of_norm (summable_routing_norm hM h i)

/-! ### 2. Universal $\lambda = 0$ Stieltjes Identity & Countable Transmission Formula -/

section CountableTransmission

/-- At $\lambda = 0$, the Stieltjes Laplace transform `stieltjesExpCLM η r j 0` reduces to the
total increment `η j 0 - η j (-(r j))`. -/
theorem stieltjesExpCLM_zero {J : Type*} {vmin vmax : ℝ}
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    {r : J → ℝ} (hr : ∀ j : J, 0 < r j) (hη : DelayMeasureAssumptions r vmin vmax η)
    (j : J) :
    stieltjesExpCLM η r j 0 = η j 0 - η j (-(r j)) := by
  have : IsFiniteMeasure (delayVectorMeasure η r j).variation :=
    instIsFiniteMeasureVariationDelayVectorMeasure η r j
  rw [stieltjesExpCLM_def]
  have hcongr :
      (∫ᵛ θ in Set.Icc (-(r j)) 0, Real.exp ((0 : ℝ) * θ) ∂•(delayVectorMeasure η r j)) =
        ∫ᵛ _ in Set.Icc (-(r j)) 0, (1 : ℝ) ∂•(delayVectorMeasure η r j) :=
    VectorMeasure.setIntegral_congr_fun fun _ _ ↦ by simp
  rw [hcongr, VectorMeasure.setIntegral_const, lsmul_apply, one_smul,
    delayVectorMeasure_Icc_zero hr hη j ⟨le_rfl, neg_nonpos.mpr (hr j).le⟩]

/-- Pointwise a.e. series formula for `routingCLM` when `[Countable J]`. -/
theorem routingCLM_coeFn_of_countable {J : Type*} [Countable J] {vmin vmax : ℝ}
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (h : JunctionSpace J vmin vmax) (i : J) :
    (routingCLM vmin vmax M hM h i : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ∑' j : J, M i j * h j v := by
  have hs_norm : Summable (fun j : J ↦ ‖M i j • h j‖) := summable_routing_norm hM h i
  have htsum_enorm : (∑' j : J, ‖M i j • h j‖ₑ) ≠ ⊤ :=
    tsum_eNorm_ne_top_iff_summable_norm.mpr hs_norm
  have hcoe : (⇑(∑' j : J, M i j • h j : VelocitySpace vmin vmax) : ℝ → ℝ)
      =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ∑' j : J, ((M i j • h j : VelocitySpace vmin vmax) : ℝ → ℝ) v :=
    Lp.coeFn_tsum htsum_enorm
  have hsmul : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ j : J, ((M i j • h j : VelocitySpace vmin vmax) : ℝ → ℝ) v = M i j * h j v :=
    ae_all_iff.mpr fun j ↦ (Lp.coeFn_smul (M i j) (h j)).mono fun v hv ↦ by
      rw [hv, Pi.smul_apply, smul_eq_mul]
  rw [routingCLM_apply]
  filter_upwards [hcoe, hsmul] with v hv1 hv2
  rw [hv1]
  exact tsum_congr hv2

/-- Pointwise a.e. series formula for `routingXiCLM ... 0` when `[Countable J]`. -/
theorem routingXiCLM_zero_coeFn_of_countable {J : Type*} [Countable J] {l : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j)
    (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (g : JunctionSpace J vmin vmax) (i : J) :
    (routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g i : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ∑' j : J,
        M i j * (Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v) / v) * g j v) := by
  rw [routingXiCLM_apply]
  have hxi : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ j : J, (xiEndCLM hvmin hl hl_bdd hcoeff 0 g j : ℝ → ℝ) v =
        Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v) / v) * g j v :=
    ae_all_iff.mpr fun j ↦ (xiEndCLM_coeFn hvmin hl hl_bdd hcoeff 0 g j).mono fun v hv ↦ by
      simpa only [zero_add] using hv
  filter_upwards [routingCLM_coeFn_of_countable hM (xiEndCLM hvmin hl hl_bdd hcoeff 0 g) i, hxi]
    with v hv1 hv2
  rw [hv1]
  exact tsum_congr fun j ↦ by rw [hv2 j]

/-- Pointwise a.e. formula for `(transmissionOp ... g i)` when `[Countable J]` and each
Stieltjes increment `η j 0 - η j (-r j)` is a scalar multiple `c j • id` (covering both
Example 5.1 with `c j = 1` and Example 5.2 with `c j = (1 - exp (-ϑ j * r j)) / ϑ j`). -/
theorem transmissionOp_coeFn_of_sub_eq_smul_id {J : Type*} [Countable J] {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {c : J → ℝ}
    (hc : ∀ j : J, η j 0 - η j (-(r j)) =
      c j • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax))
    (g : JunctionSpace J vmin vmax) (i : J) :
    (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM g i : ℝ → ℝ)
      =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ c i * (v⁻¹ * ∫ v', β i (v, v') * (v' *
        ∑' j : J, M i j * (Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v') / v') * g j v'))
        ∂(velocityMeasure vmin vmax)) := by
  let w : VelocitySpace vmin vmax :=
    scatterCLM hvmin hv hcoeff.β_memLp_top i (routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g i)
  have htrans :
      transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM g i = c i • w := by
    rw [transmissionOp_apply, stieltjesExpCLM_zero hr hη i, hc i, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, invVelCLM_fluxScatterCLM_apply]
  have hrxi := routingXiCLM_zero_coeFn_of_countable hvmin hl hl_bdd hcoeff hM g i
  rw [htrans]
  filter_upwards [Lp.coeFn_smul (c i) w,
    scatterCLM_coeFn hvmin hv hcoeff.β_memLp_top i (routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g i)]
    with v hsm hsc
  rw [hsm, Pi.smul_apply, smul_eq_mul, hsc]
  congr 2
  refine integral_congr_ae (hrxi.mono fun v' hv' ↦ ?_)
  dsimp only
  rw [hv']

/-- Outer-sum pointwise a.e. formula for `(transmissionOp ... g i)` when `[Countable J]` and
`η j 0 - η j (-r j) = c j • id`. -/
theorem transmissionOp_coeFn_tsum_of_sub_eq_smul_id {J : Type*} [Countable J] {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {c : J → ℝ}
    (hc : ∀ j : J, η j 0 - η j (-(r j)) =
      c j • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax))
    (g : JunctionSpace J vmin vmax) (i : J) :
    (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM g i : ℝ → ℝ)
      =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ c i * ∑' j : J, M i j * (v⁻¹ * ∫ v', β i (v, v') * (v' *
        (Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v') / v') * g j v'))
        ∂(velocityMeasure vmin vmax)) := by
  let S := scatterCLM hvmin hv hcoeff.β_memLp_top i
  let xi := xiEndCLM hvmin hl hl_bdd hcoeff 0 g
  have hs_norm : Summable (fun j : J ↦ ‖M i j • xi j‖) := summable_routing_norm hM xi i
  have hs : Summable (fun j : J ↦ M i j • xi j) := Summable.of_norm hs_norm
  have hS_tsum : S (routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g i) =
      ∑' j : J, M i j • S (xi j) := by
    rw [routingXiCLM_apply, routingCLM_apply, S.map_tsum hs]
    exact tsum_congr fun j ↦ map_smul S (M i j) (xi j)
  have hS_norm : Summable (fun j : J ↦ ‖M i j • S (xi j)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hs_norm.mul_left ‖S‖)
    rw [norm_smul, norm_smul]
    calc ‖M i j‖ * ‖S (xi j)‖
        ≤ ‖M i j‖ * (‖S‖ * ‖xi j‖) :=
          mul_le_mul_of_nonneg_left (S.le_opNorm (xi j)) (norm_nonneg _)
      _ = ‖S‖ * (‖M i j‖ * ‖xi j‖) := by ring
  have htsum_enorm : (∑' j : J, ‖M i j • S (xi j)‖ₑ) ≠ ⊤ :=
    tsum_eNorm_ne_top_iff_summable_norm.mpr hS_norm
  have hcoe : (⇑(∑' j : J, M i j • S (xi j) : VelocitySpace vmin vmax) : ℝ → ℝ)
      =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ∑' j : J, ((M i j • S (xi j) : VelocitySpace vmin vmax) : ℝ → ℝ) v :=
    Lp.coeFn_tsum htsum_enorm
  have hterm : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ j : J, ((M i j • S (xi j) : VelocitySpace vmin vmax) : ℝ → ℝ) v =
        M i j * (v⁻¹ * ∫ v', β i (v, v') * (v' *
          (Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v') / v') * g j v'))
          ∂(velocityMeasure vmin vmax)) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [Lp.coeFn_smul (M i j) (S (xi j)),
      scatterCLM_coeFn hvmin hv hcoeff.β_memLp_top i (xi j)] with v hsm hsc
    rw [hsm, Pi.smul_apply, smul_eq_mul, hsc]
    congr 2
    refine integral_congr_ae ((xiEndCLM_coeFn hvmin hl hl_bdd hcoeff 0 g j).mono fun v' hv' ↦ ?_)
    have hv'' : (xi j : ℝ → ℝ) v' =
        Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v') / v') * g j v' := by
      simpa only [xi, zero_add] using hv'
    exact congrArg (fun z ↦ β i (v, v') * (v' * z)) hv''
  have htrans :
      transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM g i =
        c i • (∑' j : J, M i j • S (xi j)) := by
    rw [transmissionOp_apply, stieltjesExpCLM_zero hr hη i, hc i, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, invVelCLM_fluxScatterCLM_apply, ← hS_tsum]
  rw [htrans]
  filter_upwards [Lp.coeFn_smul (c i) (∑' j : J, M i j • S (xi j)), hcoe, hterm]
    with v hsm hc1 ht1
  rw [hsm, Pi.smul_apply, smul_eq_mul, hc1]
  exact congrArg (c i * ·) (tsum_congr ht1)

end CountableTransmission

/-! ### 3. Example 5.1: Dirac Delay Measures (`d\eta_j(\theta) = \delta_{-r_j}(\theta)\,d\theta`)
-/

section Example51

/-- Left-continuous cumulative operator-valued Stieltjes function
$\eta_j(\theta) := \mathbf{1}_{(-r_j, 0]}(\theta) I_V$ representing the Dirac mass
$d\eta_j(\theta) = \delta_{-r_j}(\theta)\,d\theta$ at $-r_j$ (Example 5.1). -/
@[expose] def diracDelayEta {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) (j : J) (θ : ℝ) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  if θ ≤ -(r j) then 0 else ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)

/-- Definitional unfolding of `diracDelayEta`. -/
theorem diracDelayEta_def {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) (j : J) (θ : ℝ) :
    diracDelayEta vmin vmax r j θ =
      if θ ≤ -(r j) then 0 else ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := rfl

private lemma edist_diracDelayEta_le {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) (j : J)
    {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) :
    edist (diracDelayEta vmin vmax r j θ₁) (diracDelayEta vmin vmax r j θ₂) ≤
      if θ₁ ≤ -(r j) ∧ -(r j) < θ₂ then 1 else 0 := by
  dsimp only [diracDelayEta]
  by_cases h1 : θ₁ ≤ -(r j)
  · by_cases h2 : θ₂ ≤ -(r j)
    · simp [h1, h2]
    · have h2' : -(r j) < θ₂ := lt_of_not_ge h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2'⟩), edist_zero_left]
      exact ENNReal.coe_le_one_iff.mpr (NNReal.coe_le_one.mp norm_id_le)
  · have h2 : ¬ (θ₂ ≤ -(r j)) := not_le.mpr ((lt_of_not_ge h1).trans_le h12)
    simp [h1, h2]

/-- Total variation upper bound `eVariationOn (diracDelayEta vmin vmax r j) (Icc (-r j) 0) ≤ 1`. -/
theorem eVariationOn_diracDelayEta_le {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) (j : J) :
    eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0) ≤ 1 := by
  simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
  rintro n u ⟨hu, -⟩
  have hcard :
      (∑ i ∈ Finset.range n, (if u i ≤ -(r j) ∧ -(r j) < u (i + 1) then (1 : ℝ≥0∞) else 0)) ≤
        1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      split_ifs with hk
      · have hzero :
            (∑ i ∈ Finset.range k,
              (if u i ≤ -(r j) ∧ -(r j) < u (i + 1) then (1 : ℝ≥0∞) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hle : u (i + 1) ≤ u k := hu (Nat.succ_le_of_lt hi)
          split_ifs with hhi
          · linarith [hk.1, hhi.2]
          · rfl
        rw [hzero, zero_add]
      · rw [add_zero]
        exact ih
  have hsum_le :
      (∑ i ∈ Finset.range n,
          edist (diracDelayEta vmin vmax r j (u (i + 1))) (diracDelayEta vmin vmax r j (u i))) ≤
        ∑ i ∈ Finset.range n, (if u i ≤ -(r j) ∧ -(r j) < u (i + 1) then (1 : ℝ≥0∞) else 0) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [edist_comm]
      exact edist_diracDelayEta_le vmin vmax r j (hu (Nat.le_succ i))
  exact hsum_le.trans hcard

/-- Exact total variation `eVariationOn (diracDelayEta vmin vmax r j) (Icc (-r j) 0) = 1`
when `vmin < vmax` and `0 < r j`. -/
theorem eVariationOn_diracDelayEta_eq {J : Type*} {vmin vmax : ℝ} (hv : vmin < vmax)
    {r : J → ℝ} (hr : ∀ j : J, 0 < r j) (j : J) :
    eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0) = 1 ∧
      (eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0)).toReal = 1 := by
  have hnt := nontrivial_velocitySpace hv
  have h1 : eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0) = 1 := by
    refine le_antisymm (eVariationOn_diracDelayEta_le vmin vmax r j) ?_
    have hmem1 : -(r j) ∈ Set.Icc (-(r j)) 0 := ⟨le_rfl, neg_nonpos.mpr (hr j).le⟩
    have hmem2 : (0 : ℝ) ∈ Set.Icc (-(r j)) 0 := ⟨neg_nonpos.mpr (hr j).le, le_rfl⟩
    have hlb := eVariationOn.edist_le (diracDelayEta vmin vmax r j) hmem1 hmem2
    have h0 : diracDelayEta vmin vmax r j (-(r j)) = 0 := by
      rw [diracDelayEta_def]
      exact ite_eq_left_of_eq_true _ _ (eq_true le_rfl)
    have h0' : diracDelayEta vmin vmax r j 0 =
        ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := by
      rw [diracDelayEta_def]
      exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr (neg_lt_zero.mpr (hr j))))
    rw [h0, h0', edist_zero_left] at hlb
    have hid : (‖ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)‖₊ : ℝ≥0∞) = 1 := by
      exact_mod_cast (NNReal.coe_inj.mp (by rw [coe_nnNorm, ContinuousLinearMap.norm_id]; rfl))
    rwa [hid] at hlb
  exact ⟨h1, by rw [h1, ENNReal.toReal_one]⟩

/-- `diracDelayEta` satisfies `DelayMeasureAssumptions`. -/
theorem delayMeasureAssumptions_diracDelayEta {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) :
    DelayMeasureAssumptions r vmin vmax (diracDelayEta vmin vmax r) where
  bv j := ((eVariationOn_diracDelayEta_le vmin vmax r j).trans_lt ENNReal.one_lt_top).ne
  left_continuous j θ₀ hθ₀ := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hθ₀.1] with θ hθ
    rw [diracDelayEta_def, diracDelayEta_def]
    split_ifs with h1 h2
    · rfl
    · linarith [hθ₀.1]
    · linarith [hθ.1]
    · rfl

/-- `diracDelayEta` defines a positive operator-valued Stieltjes family. -/
theorem isPositiveStieltjesFamily_diracDelayEta {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) :
    IsPositiveStieltjesFamily (diracDelayEta vmin vmax r) r := by
  rw [isPositiveStieltjesFamily_def]
  intro j θ₁ θ₂ _ h12 _ w hw
  rw [sub_apply, diracDelayEta_def, diracDelayEta_def]
  split_ifs with h1 h2
  · rw [zero_apply, sub_self]
  · exfalso; exact h2 (h12.trans h1)
  · rw [ContinuousLinearMap.id_apply, zero_apply, sub_zero]
    exact hw
  · rw [ContinuousLinearMap.id_apply, sub_self]

/-- Uniform variation boundedness and `varSup` for `diracDelayEta`. -/
theorem varSup_diracDelayEta_le_one {J : Type*} (vmin vmax : ℝ) (r : J → ℝ) :
    BddAbove (Set.range fun j : J ↦
      (eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0)).toReal) ∧
      varSup (diracDelayEta vmin vmax r) r ≤ 1 := by
  have hle : ∀ j : J,
      (eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0)).toReal ≤ 1 := fun j ↦ by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (eVariationOn_diracDelayEta_le vmin vmax r j)
  refine ⟨⟨1, by rintro _ ⟨j, rfl⟩; exact hle j⟩, ?_⟩
  rw [varSup_def]
  exact Real.iSup_le hle zero_le_one

/-- Exact identity `varSup (diracDelayEta vmin vmax r) r = 1` when `[Nonempty J]`, `vmin < vmax`,
and `0 < r j`. -/
theorem varSup_diracDelayEta_eq_one {J : Type*} [Nonempty J] {vmin vmax : ℝ} (hv : vmin < vmax)
    {r : J → ℝ} (hr : ∀ j : J, 0 < r j) :
    varSup (diracDelayEta vmin vmax r) r = 1 := by
  have heq : (fun j : J ↦
      (eVariationOn (diracDelayEta vmin vmax r j) (Set.Icc (-(r j)) 0)).toReal) = fun _ ↦ 1 :=
    funext fun j ↦ (eVariationOn_diracDelayEta_eq hv hr j).2
  rw [varSup_def, heq, ciSup_const]

/-- At $\lambda = 0$, the Dirac delay Stieltjes operator is the identity on $V$. -/
theorem stieltjesExpCLM_diracDelayEta_zero {J : Type*} (vmin vmax : ℝ) {r : J → ℝ}
    (hr : ∀ j : J, 0 < r j) (j : J) :
    stieltjesExpCLM (diracDelayEta vmin vmax r) r j 0 =
      ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := by
  rw [stieltjesExpCLM_zero hr (delayMeasureAssumptions_diracDelayEta vmin vmax r) j,
    diracDelayEta_def, diracDelayEta_def]
  split_ifs with h1 h2
  · linarith [hr j]
  · linarith [hr j]
  · rw [sub_zero]
  · linarith

/-- **Example 5.1 transmission formula (eq. `(5.10)` with $d\eta_j = \delta_{-r_j}$)**:
pointwise a.e. expression for $(\Lambda g)_i(v)$ for countable `J`. -/
theorem transmissionOp_diracDelayEta_coeFn {J : Type*} [Countable J] {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (g : JunctionSpace J vmin vmax) (i : J) :
    (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
        (delayMeasureAssumptions_diracDelayEta vmin vmax r)
        (varSup_diracDelayEta_le_one vmin vmax r).1 hM g i : ℝ → ℝ)
      =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ v⁻¹ * ∫ v', β i (v, v') * (v' *
        ∑' j : J, M i j * (Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v') / v') * g j v'))
        ∂(velocityMeasure vmin vmax) := by
  have hc : ∀ j : J, diracDelayEta vmin vmax r j 0 - diracDelayEta vmin vmax r j (-(r j)) =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := fun j ↦ by
    rw [diracDelayEta_def, diracDelayEta_def]
    split_ifs with h1 h2
    · linarith [hr j]
    · linarith [hr j]
    · rw [sub_zero, one_smul]
    · linarith
  filter_upwards [transmissionOp_coeFn_of_sub_eq_smul_id hvmin hv hl hl_bdd hr hr_bdd hcoeff
    hβ_bdd (delayMeasureAssumptions_diracDelayEta vmin vmax r)
    (varSup_diracDelayEta_le_one vmin vmax r).1 hM hc g i] with v hv_eq
  rw [hv_eq, one_mul]

/-- **Example 5.1 norm bound on $\Lambda$**:
$\|\Lambda\| \le \bar{\beta} v_{\max} \ln(v_{\max}/v_{\min}) e^{\bar{\gamma}\bar{l}/v_{\min}}
\|M\|$. -/
theorem norm_transmissionOp_diracDelayEta_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂) :
    ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
        (delayMeasureAssumptions_diracDelayEta vmin vmax r)
        (varSup_diracDelayEta_le_one vmin vmax r).1 hM‖ ≤
      betaSup vmin vmax β * vmax * Real.log (vmax / vmin) *
        Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M := by
  have hη := delayMeasureAssumptions_diracDelayEta vmin vmax r
  have hvar := (varSup_diracDelayEta_le_one vmin vmax r).1
  let B_sc : ℝ := betaSup vmin vmax β * vmax * Real.log (vmax / vmin)
  let B_rx : ℝ := Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M
  have hBsc_nn : 0 ≤ B_sc := by
    rcases isEmpty_or_nonempty J with _ | hJ
    · have : betaSup vmin vmax β = 0 := by simp [betaSup_def]
      simp [B_sc, this]
    · exact mul_nonneg (mul_nonneg
        (le_trans ENNReal.toReal_nonneg (le_betaSup hβ_bdd hJ.some)) (hvmin.le.trans hv))
        (Real.log_nonneg ((one_le_div hvmin).mpr hv))
  have hBrx_nn : 0 ≤ B_rx := mul_nonneg (Real.exp_nonneg _) (colNormSup_nonneg M hM)
  have hR0 : ‖routingXiCLM hvmin hl hl_bdd hcoeff hM 0‖ ≤ B_rx := by
    simpa [B_rx] using norm_routingXiCLM_le_of_bounds hvmin hl hl_bdd hcoeff hq_bounds hM le_rfl
  refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBsc_nn hBrx_nn) fun g ↦ ?_).trans_eq
    (by dsimp [B_sc, B_rx]; ring)
  let h := routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g
  have hh_sum : HasSum (fun j : J ↦ ‖h j‖) ‖h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h
  have hd_sum : HasSum
      (fun j : J ↦ ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g j‖)
      ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g)
  have hstep :
      ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g‖ ≤
        B_sc * ‖h‖ := by
    refine hasSum_le_of_le hd_sum (hh_sum.mul_left B_sc) fun j ↦ ?_
    rw [transmissionOp_apply, stieltjesExpCLM_diracDelayEta_zero vmin vmax hr j,
      ContinuousLinearMap.id_apply, invVelCLM_fluxScatterCLM_apply]
    exact ((scatterCLM hvmin hv hcoeff.β_memLp_top j).le_opNorm (h j)).trans
      (mul_le_mul_of_nonneg_right (norm_scatterCLM_le hvmin hv hcoeff.β_memLp_top hβ_bdd j)
        (norm_nonneg (h j)))
  calc ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g‖
      ≤ B_sc * ‖h‖ := hstep
    _ ≤ B_sc * (B_rx * ‖g‖) :=
        mul_le_mul_of_nonneg_left (((routingXiCLM hvmin hl hl_bdd hcoeff hM 0).le_opNorm g).trans
          (mul_le_mul_of_nonneg_right hR0 (norm_nonneg g))) hBsc_nn
    _ = B_sc * B_rx * ‖g‖ := by ring

/-- **Example 5.1 exponential $L^p$-ISS sufficiency**: whenever
$\bar{\beta} v_{\max} \ln(v_{\max}/v_{\min}) e^{\bar{\gamma}\bar{l}/v_{\min}} \|M\| < 1$,
we have $r(\Lambda) < 1$ and the Dirac-delay kinetic transport network is exponentially $L^p$-ISS
for every $p \in [1, \infty]$. -/
theorem example51_isExpLpISS {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hsmall : betaSup vmin vmax β * vmax * Real.log (vmax / vmin) *
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M < 1) :
    let hη := delayMeasureAssumptions_diracDelayEta vmin vmax r
    let hη_pos := isPositiveStieltjesFamily_diracDelayEta vmin vmax r
    let hvar := (varSup_diracDelayEta_le_one vmin vmax r).1
    gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkInputK vmin vmax M hM) p := by
  intro hη hη_pos hvar
  have hr_lt :
      gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 :=
    (gelfandRadius_le_norm _).trans_lt
      ((norm_transmissionOp_diracDelayEta_le hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hM
        hq_bounds).trans_lt hsmall)
  exact ⟨hr_lt, fun p _ ↦
    (network_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar hM
      hM_pos p).mpr hr_lt⟩

end Example51

/-! ### 4. Example 5.2: Exponential Delay Measures -/

section Example52

/-- Cumulative operator-valued Stieltjes function
$\eta_j(\theta) := \vartheta_j^{-1} e^{\vartheta_j \theta} I_V$ ($\vartheta_j \neq 0$)
representing the exponential delay measure $d\eta_j(\theta) = e^{\vartheta_j \theta}\,d\theta$
(Example 5.2). -/
@[expose] def expDelayEta {J : Type*} (vmin vmax : ℝ) (ϑ : J → ℝ) (j : J) (θ : ℝ) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  (Real.exp (ϑ j * θ) / ϑ j) • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)

/-- Definitional unfolding of `expDelayEta`. -/
theorem expDelayEta_def {J : Type*} (vmin vmax : ℝ) (ϑ : J → ℝ) (j : J) (θ : ℝ) :
    expDelayEta vmin vmax ϑ j θ =
      (Real.exp (ϑ j * θ) / ϑ j) • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := rfl

private lemma exp_div_mono {c : ℝ} (hc : c ≠ 0) {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) :
    Real.exp (c * θ₁) / c ≤ Real.exp (c * θ₂) / c := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := neg_pos.mpr hc_neg
    rw [show Real.exp (c * θ₁) / c = -(Real.exp (c * θ₁) / (-c)) by ring,
      show Real.exp (c * θ₂) / c = -(Real.exp (c * θ₂) / (-c)) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h12 hc_neg.le)) hpos.le)
  · exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 hc_pos.le)) hc_pos.le

/-- Total variation upper bound on `expDelayEta` for any `ϑ j ≠ 0`. -/
theorem eVariationOn_expDelayEta_le {J : Type*} (vmin vmax : ℝ) (r : J → ℝ)
    {ϑ : J → ℝ} (hϑ : ∀ j : J, ϑ j ≠ 0) (j : J) :
    eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0) ≤
      ENNReal.ofReal ((1 - Real.exp (-ϑ j * r j)) / ϑ j) := by
  have hid_enorm : ‖ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm]
    exact ENNReal.coe_le_one_iff.mpr
      (NNReal.coe_le_one.mp (ContinuousLinearMap.norm_id_le : ‖_‖ ≤ 1))
  have h_edist : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
      edist (expDelayEta vmin vmax ϑ j θ₁) (expDelayEta vmin vmax ϑ j θ₂) ≤
        ENNReal.ofReal (Real.exp (ϑ j * θ₂) / ϑ j - Real.exp (ϑ j * θ₁) / ϑ j) := by
    intro θ₁ θ₂ h12
    rw [edist_comm, eDist_eq_eNorm_sub, expDelayEta_def, expDelayEta_def, ← sub_smul, eNorm_smul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr (exp_div_mono (hϑ j) h12))]
    exact mul_le_of_le_one_right zero_le hid_enorm
  simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
  rintro n u ⟨hu, hu_mem⟩
  have htele : ∀ k : ℕ,
      (∑ i ∈ Finset.range k,
        edist (expDelayEta vmin vmax ϑ j (u (i + 1))) (expDelayEta vmin vmax ϑ j (u i))) ≤
        ENNReal.ofReal (Real.exp (ϑ j * u k) / ϑ j - Real.exp (ϑ j * u 0) / ϑ j) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, edist_comm (expDelayEta vmin vmax ϑ j (u (k + 1)))]
      refine (add_le_add ih (h_edist (u k) (u (k + 1)) (hu (Nat.le_succ k)))).trans_eq ?_
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (exp_div_mono (hϑ j) (hu (Nat.zero_le k))))
        (sub_nonneg.mpr (exp_div_mono (hϑ j) (hu (Nat.le_succ k))))]
      congr 1; simp only [Nat.succ_eq_add_one]; ring
  refine (htele n).trans (ENNReal.ofReal_le_ofReal ?_)
  have h_hi : Real.exp (ϑ j * u n) / ϑ j ≤ 1 / ϑ j := by
    simpa [mul_zero, Real.exp_zero] using exp_div_mono (hϑ j) (hu_mem n).2
  have h_lo : Real.exp (-ϑ j * r j) / ϑ j ≤ Real.exp (ϑ j * u 0) / ϑ j := by
    simpa [mul_neg] using exp_div_mono (hϑ j) (hu_mem 0).1
  linarith [show (1 - Real.exp (-ϑ j * r j)) / ϑ j = 1 / ϑ j - Real.exp (-ϑ j * r j) / ϑ j by ring]

/-- Exact total variation
`eVariationOn (expDelayEta vmin vmax ϑ j) (Icc (-r j) 0) =`
`ENNReal.ofReal ((1 - exp (-ϑ j * r j)) / ϑ j)` when `vmin < vmax`, `0 ≤ r j`, and `ϑ j ≠ 0`. -/
theorem eVariationOn_expDelayEta_eq {J : Type*} {vmin vmax : ℝ} (hv : vmin < vmax)
    {r : J → ℝ} (hr : ∀ j : J, 0 ≤ r j) {ϑ : J → ℝ} (hϑ : ∀ j : J, ϑ j ≠ 0) (j : J) :
    eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0) =
        ENNReal.ofReal ((1 - Real.exp (-ϑ j * r j)) / ϑ j) ∧
      (eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0)).toReal =
        (1 - Real.exp (-ϑ j * r j)) / ϑ j := by
  have hnt := nontrivial_velocitySpace hv
  have hdiff_nn : 0 ≤ (1 - Real.exp (-ϑ j * r j)) / ϑ j := by
    have h1 := exp_div_mono (hϑ j) (neg_nonpos.mpr (hr j))
    simpa [mul_zero, Real.exp_zero, mul_neg, sub_div] using sub_nonneg.mpr h1
  have h1 : eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0) =
      ENNReal.ofReal ((1 - Real.exp (-ϑ j * r j)) / ϑ j) := by
    refine le_antisymm (eVariationOn_expDelayEta_le vmin vmax r hϑ j) ?_
    have hmem1 : -(r j) ∈ Set.Icc (-(r j)) 0 := ⟨le_rfl, neg_nonpos.mpr (hr j)⟩
    have hmem2 : (0 : ℝ) ∈ Set.Icc (-(r j)) 0 := ⟨neg_nonpos.mpr (hr j), le_rfl⟩
    have hlb := eVariationOn.edist_le (expDelayEta vmin vmax ϑ j) hmem1 hmem2
    rw [edist_comm, eDist_eq_eNorm_sub, expDelayEta_def, expDelayEta_def, ← sub_smul, eNorm_smul]
      at hlb
    have hid : ‖ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm]
      exact_mod_cast (NNReal.coe_inj.mp (by rw [coe_nnNorm, ContinuousLinearMap.norm_id]; rfl))
    have hsub_eq : Real.exp (ϑ j * 0) / ϑ j - Real.exp (ϑ j * (-(r j))) / ϑ j =
        (1 - Real.exp (-ϑ j * r j)) / ϑ j := by
      rw [mul_zero, Real.exp_zero, mul_neg, neg_mul, sub_div]
    rw [hid, mul_one, hsub_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hdiff_nn] at hlb
    exact hlb
  exact ⟨h1, by rw [h1, ENNReal.toReal_ofReal hdiff_nn]⟩

/-- `expDelayEta` satisfies `DelayMeasureAssumptions` whenever `ϑ j ≠ 0`. -/
theorem delayMeasureAssumptions_expDelayEta {J : Type*} (vmin vmax : ℝ) (r : J → ℝ)
    {ϑ : J → ℝ} (hϑ : ∀ j : J, ϑ j ≠ 0) :
    DelayMeasureAssumptions r vmin vmax (expDelayEta vmin vmax ϑ) where
  bv j := ((eVariationOn_expDelayEta_le vmin vmax r hϑ j).trans_lt ENNReal.ofReal_lt_top).ne
  left_continuous j _ _ :=
    (Continuous.continuousAt (by
      change Continuous fun θ : ℝ ↦
        (Real.exp (ϑ j * θ) / ϑ j) • ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax)
      fun_prop)).continuousWithinAt

/-- `expDelayEta` defines a positive operator-valued Stieltjes family whenever `ϑ j ≠ 0`. -/
theorem isPositiveStieltjesFamily_expDelayEta {J : Type*} (vmin vmax : ℝ) (r : J → ℝ)
    {ϑ : J → ℝ} (hϑ : ∀ j : J, ϑ j ≠ 0) :
    IsPositiveStieltjesFamily (expDelayEta vmin vmax ϑ) r := by
  rw [isPositiveStieltjesFamily_def]
  intro j θ₁ θ₂ _ h12 _ w hw
  rw [sub_apply, expDelayEta_def, expDelayEta_def, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr (exp_div_mono (hϑ j) h12)) hw

/-- For `0 < ϑ_j` and `0 ≤ r_j`, `(1 - exp (-ϑ_j * r_j)) / ϑ_j ≤ r_j`. -/
theorem one_sub_exp_div_le_self {ϑ r : ℝ} (hϑ : 0 < ϑ) :
    (1 - Real.exp (-ϑ * r)) / ϑ ≤ r := by
  rw [div_le_iff₀ hϑ]
  have h1 := Real.add_one_le_exp (-ϑ * r)
  linarith

/-- Uniform variation boundedness and `varSup (expDelayEta vmin vmax ϑ) r ≤ rSup r` when
`0 < ϑ j` for all `j` and `r` is bounded above. -/
theorem varSup_expDelayEta_le_rSup {J : Type*} (vmin vmax : ℝ) {r : J → ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, 0 < ϑ j) :
    BddAbove (Set.range fun j : J ↦
      (eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0)).toReal) ∧
      varSup (expDelayEta vmin vmax ϑ) r ≤ rSup r := by
  have hle : ∀ j : J,
      (eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0)).toReal ≤ r j := fun j ↦ by
    have hdiff_nn : 0 ≤ (1 - Real.exp (-ϑ j * r j)) / ϑ j := by
      have h1 := exp_div_mono (hϑ j).ne' (neg_nonpos.mpr (hr j))
      simpa [mul_zero, Real.exp_zero, mul_neg, sub_div] using sub_nonneg.mpr h1
    have h1 : (eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0)).toReal ≤
        (1 - Real.exp (-ϑ j * r j)) / ϑ j := by
      simpa only [ENNReal.toReal_ofReal hdiff_nn] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eVariationOn_expDelayEta_le vmin vmax r (fun k ↦ (hϑ k).ne') j)
    exact h1.trans (one_sub_exp_div_le_self (hϑ j))
  obtain ⟨R, hR⟩ := hr_bdd
  have hbdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0)).toReal) :=
    ⟨R, by rintro _ ⟨j, rfl⟩; exact (hle j).trans (hR ⟨j, rfl⟩)⟩
  refine ⟨hbdd, ?_⟩
  rcases isEmpty_or_nonempty J with _ | hJ
  · simp [varSup_def, rSup_def]
  · rw [varSup_def]
    exact ciSup_le fun j ↦ (hle j).trans (le_rSup ⟨R, hR⟩ j)

/-- At $\lambda = 0$, the exponential delay Stieltjes operator equals
`((1 - exp (-ϑ j * r j)) / ϑ j) • id`. -/
theorem stieltjesExpCLM_expDelayEta_zero {J : Type*} (vmin vmax : ℝ) {r : J → ℝ}
    (hr : ∀ j : J, 0 < r j) {ϑ : J → ℝ} (hϑ : ∀ j : J, ϑ j ≠ 0) (j : J) :
    stieltjesExpCLM (expDelayEta vmin vmax ϑ) r j 0 =
      ((1 - Real.exp (-ϑ j * r j)) / ϑ j) •
        ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := by
  rw [stieltjesExpCLM_zero hr (delayMeasureAssumptions_expDelayEta vmin vmax r hϑ) j,
    expDelayEta_def, expDelayEta_def, ← sub_smul,
    mul_zero, Real.exp_zero, mul_neg, neg_mul, sub_div]

/-- **Example 5.2 transmission formula
(eq. `(5.10)` with $d\eta_j = e^{\vartheta_j \theta}$)**:
pointwise a.e. expression for $(\Lambda g)_i(v)$ for countable `J`. -/
theorem transmissionOp_expDelayEta_coeFn {J : Type*} [Countable J] {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, ϑ j ≠ 0)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (expDelayEta vmin vmax ϑ j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (g : JunctionSpace J vmin vmax) (i : J) :
    (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
        (delayMeasureAssumptions_expDelayEta vmin vmax r hϑ)
        hvar_bdd hM g i : ℝ → ℝ)
      =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ ((1 - Real.exp (-ϑ i * r i)) / ϑ i) * (v⁻¹ * ∫ v', β i (v, v') * (v' *
        ∑' j : J, M i j * (Real.exp (-∫ y in Set.Ioc 0 (l j), q j (y, v') / v') * g j v'))
        ∂(velocityMeasure vmin vmax)) := by
  have hc : ∀ j : J, expDelayEta vmin vmax ϑ j 0 - expDelayEta vmin vmax ϑ j (-(r j)) =
      ((1 - Real.exp (-ϑ j * r j)) / ϑ j) •
        ContinuousLinearMap.id ℝ (VelocitySpace vmin vmax) := fun j ↦ by
    rw [expDelayEta_def, expDelayEta_def, ← sub_smul, mul_zero, Real.exp_zero, mul_neg, neg_mul,
      sub_div]
  exact transmissionOp_coeFn_of_sub_eq_smul_id hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
    (delayMeasureAssumptions_expDelayEta vmin vmax r hϑ) hvar_bdd hM hc g i

/-- **Example 5.2 mass-conservative norm bound on $\Lambda$**:
$\|\Lambda\| \le \bar{r} \frac{v_{\max}}{v_{\min}} e^{\bar{\gamma}\bar{l}/v_{\min}} \|M\|$. -/
theorem norm_transmissionOp_expDelayEta_le_of_mass_conservation {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, 0 < ϑ j)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1) :
    ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
        (delayMeasureAssumptions_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne'))
        (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).1 hM‖ ≤
      rSup r * (vmax / vmin) * Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M := by
  have hη := delayMeasureAssumptions_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
  have hvar := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).1
  have hr_sup_nn : 0 ≤ rSup r := by rw [rSup_def]; exact Real.iSup_nonneg fun k ↦ (hr k).le
  have hvratio_nn : 0 ≤ vmax / vmin := div_nonneg (hvmin.le.trans hv) hvmin.le
  let B_L : ℝ := rSup r * (vmax / vmin)
  let B_rx : ℝ := Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M
  have hBL_nn : 0 ≤ B_L := mul_nonneg hr_sup_nn hvratio_nn
  have hBrx_nn : 0 ≤ B_rx := mul_nonneg (Real.exp_nonneg _) (colNormSup_nonneg M hM)
  have hR0 : ‖routingXiCLM hvmin hl hl_bdd hcoeff hM 0‖ ≤ B_rx := by
    simpa [B_rx] using norm_routingXiCLM_le_of_bounds hvmin hl hl_bdd hcoeff hq_bounds hM le_rfl
  refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBL_nn hBrx_nn) fun g ↦ ?_).trans_eq
    (by dsimp [B_L, B_rx]; ring)
  let h := routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g
  have hh_sum : HasSum (fun j : J ↦ ‖h j‖) ‖h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h
  have hd_sum : HasSum
      (fun j : J ↦ ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g j‖)
      ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g)
  have hstep :
      ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g‖ ≤
        B_L * ‖h‖ := by
    refine hasSum_le_of_le hd_sum (hh_sum.mul_left B_L) fun j ↦ ?_
    have hcoeff_nn : 0 ≤ (1 - Real.exp (-ϑ j * r j)) / ϑ j := by
      have h1 := exp_div_mono (hϑ j).ne' (neg_nonpos.mpr (hr j).le)
      simpa [mul_zero, Real.exp_zero, mul_neg, sub_div] using sub_nonneg.mpr h1
    have hcoeff_le : (1 - Real.exp (-ϑ j * r j)) / ϑ j ≤ rSup r :=
      (one_sub_exp_div_le_self (hϑ j)).trans (le_rSup hr_bdd j)
    have hsc_le : ‖scatterCLM hvmin hv hcoeff.β_memLp_top j‖ ≤ vmax / vmin :=
      norm_scatterCLM_le_of_mass_conservation hvmin hv hcoeff.β_memLp_top hcoeff.β_nonneg j
        (hmass j)
    rw [transmissionOp_apply, stieltjesExpCLM_expDelayEta_zero vmin vmax hr (fun k ↦ (hϑ k).ne') j,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, invVelCLM_fluxScatterCLM_apply,
      norm_smul, Real.norm_of_nonneg hcoeff_nn]
    calc ((1 - Real.exp (-ϑ j * r j)) / ϑ j) * ‖scatterCLM hvmin hv hcoeff.β_memLp_top j (h j)‖
        ≤ rSup r * (‖scatterCLM hvmin hv hcoeff.β_memLp_top j‖ * ‖h j‖) :=
          mul_le_mul hcoeff_le ((scatterCLM hvmin hv hcoeff.β_memLp_top j).le_opNorm (h j))
            (norm_nonneg _) hr_sup_nn
      _ ≤ rSup r * ((vmax / vmin) * ‖h j‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc_le (norm_nonneg (h j)))
            hr_sup_nn
      _ = B_L * ‖h j‖ := by dsimp [B_L]; ring
  calc ‖transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM g‖
      ≤ B_L * ‖h‖ := hstep
    _ ≤ B_L * (B_rx * ‖g‖) :=
        mul_le_mul_of_nonneg_left (((routingXiCLM hvmin hl hl_bdd hcoeff hM 0).le_opNorm g).trans
          (mul_le_mul_of_nonneg_right hR0 (norm_nonneg g))) hBL_nn
    _ = B_L * B_rx * ‖g‖ := by ring

/-- **Example 5.2 exponential $L^p$-ISS sufficiency**: under mass conservation and
$\bar{r} \frac{v_{\max}}{v_{\min}} e^{\bar{\gamma}\bar{l}/v_{\min}} \|M\| < 1$, we have
$r(\Lambda) < 1$ and exponential $L^p$-ISS for all $p \in [1, \infty]$. -/
theorem example52_isExpLpISS {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, 0 < ϑ j)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hsmall : rSup r * (vmax / vmin) *
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M < 1) :
    let hη := delayMeasureAssumptions_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hη_pos := isPositiveStieltjesFamily_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hvar := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).1
    gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkInputK vmin vmax M hM) p := by
  intro hη hη_pos hvar
  have hr_lt :
      gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 :=
    (gelfandRadius_le_norm _).trans_lt
      ((norm_transmissionOp_expDelayEta_le_of_mass_conservation hvmin hv hl hl_bdd hr hr_bdd
        hcoeff hβ_bdd hϑ hM hq_bounds hmass).trans_lt hsmall)
  exact ⟨hr_lt, fun p _ ↦
    (network_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar hM
      hM_pos p).mpr hr_lt⟩

/-- **Example 5.2 explicit ISS gain estimate**: when
$\|M\| < e^{-\bar{\gamma}\bar{l}/v_{\min}}$ and $\bar{r} < v_{\min}/v_{\max}$, the Corollary 5.1
small-gain condition $C < 1$ holds and yields explicit exponential $L^p$ and $L^\infty$ ISS
estimates across all $p \in [1, \infty]$. -/
theorem example52_iss_estimate {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, 0 < ϑ j)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hM_lt : colNormSup M < Real.exp (-(lSup l * max |γ₁| |γ₂| / vmin)))
    (hr_lt : rSup r < vmin / vmax) :
    let hη := delayMeasureAssumptions_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hη_pos := isPositiveStieltjesFamily_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hvar := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).1
    let C := max ((vmax / vmin) * varSup (expDelayEta vmin vmax ϑ) r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    C < 1 ∧
      ∃ N a : ℝ, 0 < N ∧ 0 < a ∧
        (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f₀ : EdgeSpace J l vmin vmax)
            (φ₀ : HistorySpace J r vmin vmax) (u : Lp (JunctionSpace J vmin vmax) p posRayMeasure)
            {t : ℝ}, 0 ≤ t →
          ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar hM
              hM_pos p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (colNormSup M * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖) ∧
        (∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
            (u : Lp (JunctionSpace J vmin vmax) ⊤ posRayMeasure) {t : ℝ}, 0 ≤ t →
          ‖networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar
              hM hM_pos ⊤ f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (N * colNormSup M * max vmax 1 / (a * (1 - C))) * ‖u‖) := by
  intro hη hη_pos hvar C
  have hvmax_pos : 0 < vmax := hvmin.trans_le hv
  have h1 : (vmax / vmin) * varSup (expDelayEta vmin vmax ϑ) r < 1 := by
    have hvar_le := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).2
    calc (vmax / vmin) * varSup (expDelayEta vmin vmax ϑ) r
        ≤ (vmax / vmin) * rSup r := mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ < (vmax / vmin) * (vmin / vmax) := mul_lt_mul_of_pos_left hr_lt (by positivity)
      _ = 1 := by field_simp [hvmin.ne', hvmax_pos.ne']
  have h2 : Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M < 1 := by
    calc Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M
        < Real.exp (lSup l * max |γ₁| |γ₂| / vmin) *
            Real.exp (-(lSup l * max |γ₁| |γ₂| / vmin)) :=
          mul_lt_mul_of_pos_left hM_lt (Real.exp_pos _)
      _ = Real.exp (lSup l * max |γ₁| |γ₂| / vmin + -(lSup l * max |γ₁| |γ₂| / vmin)) :=
          (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hC_lt : C < 1 := max_lt h1 h2
  obtain ⟨_, _, _, N, a, hN, ha, _, hLp, hLinf⟩ :=
    network_iss_of_mass_conservation hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar hM hM_pos hq_bounds hmass hC_lt
  exact ⟨hC_lt, N, a, hN, ha, fun p _ f₀ φ₀ u t ht ↦ (hLp p f₀ φ₀ u ht).2, hLinf⟩

end Example52

end Papers.arxiv_2604_11031

end
