module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.MultivariateLaplace
public import Papers.arxiv_2603_26460.FisherInformation
public import Papers.arxiv_2603_26460.MLEAndConsistency

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Laplace Tail Separation and Marginal-Likelihood Asymptotics (`arXiv:2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of Kass--Tierney--Kadane
uniform tail separation (Lemma A.3 (iv)), master moving-phase multivariate Laplace asymptotics for
`phase3` and `phase2`, and almost-sure Laplace asymptotic expansions of the observational and mixed
marginal likelihoods (Eq. (30) and Eq. (44), `uai2026-template.tex:765, 920`) in `arXiv:2603.26460`.

## Main declarations

- **Coordinate-prior transport**: `integrableOn_paramDomain3_of_prod`,
  `integrableOn_paramDomain3_swap12_of_prod`, `integrableOn_paramDomain2_of_prod`,
  `continuousAt_paramDomain3_of_prod`, `continuousAt_paramDomain3_swap12_of_prod`,
  `continuousAt_paramDomain2_of_prod`, `setIntegral_paramDomain3_swap12`.
- **Uniform tail separation (Lemma A.3 (iv))**: `eventually_tail_phase3`,
  `eventually_tail_phase2`, `ae_eventually_tail_obsLogLik_S1`, `ae_eventually_tail_obsLogLik_S2`,
  `ae_eventually_tail_obsLogLik_S3`.
- **Master moving-phase Laplace asymptotics**: `tendsto_laplace_phase3`, `tendsto_laplace_phase2`.
- **MLE limit points**: `obsMLE1Lim`, `obsMLE2Lim`, `obsMLE3Lim`, `mixMLE1Lim`, `mixMLE2Lim`,
  `mixMLE3Lim`, and variance positivity `*_pos`.
- **Observational & mixed marginal-likelihood asymptotics**:
  `ae_tendsto_obsMarginalLik_laplace_S1`, `ae_tendsto_obsMarginalLik_laplace_S2`,
  `ae_tendsto_obsMarginalLik_laplace_S3`, `ae_tendsto_mixMarginalLik_laplace_S1`,
  `ae_tendsto_mixMarginalLik_laplace_S2`, `ae_tendsto_mixMarginalLik_laplace_S3`, and almost-sure
  eventual positivity `ae_eventually_obsMarginalLik_S*_pos`, `ae_eventually_mixMarginalLik_S*_pos`.

## Source correspondence

Corresponds to `arXiv:2603.26460`, Appendix A (Lemma A.3 (iv), `uai2026-template.tex:551–559`),
Appendices B--C (Eq. (30), `uai2026-template.tex:765`), and Appendices D and F (Eq. (44),
`uai2026-template.tex:920`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability Asymptotics
open scoped BigOperators Matrix NNReal ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_26460

/-! ### 1. Coordinate-Prior Transport Helpers -/

private lemma toVec3_coords (θ : EuclideanSpace ℝ (Fin 3)) : toVec3 (θ 0, θ 1, θ 2) = θ := by
  ext i; fin_cases i <;> simp

private lemma toVec2_coords (θ : EuclideanSpace ℝ (Fin 2)) : toVec2 (θ 0, θ 1) = θ := by
  ext i; fin_cases i <;> simp

private lemma tendsto_swap23 {f : ℕ → ℝ × ℝ × ℝ} {c₀ : ℝ × ℝ × ℝ} (hf : Tendsto f atTop (𝓝 c₀)) :
    Tendsto (fun n ↦ ((f n).1, (f n).2.2, (f n).2.1)) atTop (𝓝 (c₀.1, c₀.2.2, c₀.2.1)) := by
  rw [nhds_prod_eq, nhds_prod_eq]
  exact (continuous_fst.continuousAt.tendsto.comp hf).prodMk
    (((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hf).prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hf))

/-- Integrability on `paramDomain3Prod` transports to `paramDomain3` via `(θ 0, θ 1, θ 2)`. -/
theorem integrableOn_paramDomain3_of_prod {p : ℝ × ℝ × ℝ → ℝ}
    (hp : IntegrableOn p paramDomain3Prod volume) :
    IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 1, θ 2)) paramDomain3 volume := by
  have hp' : IntegrableOn p paramDomain3Prod
      (volume.map Asymptotics.euclideanFinThreeProdEquiv) := by
    rwa [Asymptotics.volume_preserving_euclideanFinThreeProdEquiv.map_eq]
  have hcomp :=
    Asymptotics.euclideanFinThreeProdEquiv.measurableEmbedding.integrableOn_map_iff.mp hp'
  rw [preimage_euclideanFinThreeProdEquiv_paramDomain3Prod] at hcomp
  exact hcomp.congr_fun (fun θ _ ↦ by simp [Function.comp_apply]) measurableSet_paramDomain3

private lemma preimage_swap12Vec3_paramDomain3 : swap12Vec3 ⁻¹' paramDomain3 = paramDomain3 := by
  ext θ; exact swap12Vec3_mem_paramDomain3

/-- Change-of-variables invariance of set integrals on `paramDomain3` under `swap12Vec3`. -/
theorem setIntegral_paramDomain3_swap12 (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ θ in paramDomain3, f (swap12Vec3 θ) = ∫ θ in paramDomain3, f θ := by
  have hme : MeasurableEmbedding swap12Vec3 := by
    simpa [LinearIsometryEquiv.coe_toHomeomorph] using swap12Vec3.toHomeomorph.measurableEmbedding
  conv_rhs => rw [← swap12Vec3.measurePreserving.map_eq]
  rw [hme.setIntegral_map f paramDomain3, preimage_swap12Vec3_paramDomain3]

/-- Integrability on `paramDomain3Prod` transports to swapped coordinates `(θ 0, θ 2, θ 1)`. -/
theorem integrableOn_paramDomain3_swap12_of_prod {p : ℝ × ℝ × ℝ → ℝ}
    (hp : IntegrableOn p paramDomain3Prod volume) :
    IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 2, θ 1)) paramDomain3 volume := by
  have hg : IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 1, θ 2)) paramDomain3
      (volume.map swap12Vec3) := by
    rw [swap12Vec3.measurePreserving.map_eq]; exact integrableOn_paramDomain3_of_prod hp
  have hme : MeasurableEmbedding swap12Vec3 := by
    simpa [LinearIsometryEquiv.coe_toHomeomorph] using swap12Vec3.toHomeomorph.measurableEmbedding
  have hcomp := hme.integrableOn_map_iff.mp hg
  rw [preimage_swap12Vec3_paramDomain3] at hcomp
  exact hcomp.congr_fun (fun θ _ ↦ by simp [Function.comp_apply]) measurableSet_paramDomain3

/-- Integrability on `paramDomain2Prod` transports to `paramDomain2` via `(θ 0, θ 1)`. -/
theorem integrableOn_paramDomain2_of_prod {p : ℝ × ℝ → ℝ}
    (hp : IntegrableOn p paramDomain2Prod volume) :
    IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ p (θ 0, θ 1)) paramDomain2 volume := by
  have hp' : IntegrableOn p paramDomain2Prod
      (volume.map Asymptotics.euclideanFinTwoProdEquiv) := by
    rwa [Asymptotics.volume_preserving_euclideanFinTwoProdEquiv.map_eq]
  have hcomp :=
    Asymptotics.euclideanFinTwoProdEquiv.measurableEmbedding.integrableOn_map_iff.mp hp'
  rw [preimage_euclideanFinTwoProdEquiv_paramDomain2Prod] at hcomp
  exact hcomp.congr_fun (fun θ _ ↦ by simp [Function.comp_apply]) measurableSet_paramDomain2

/-- Continuity of `p` at `c₀` transports to `fun θ ↦ p (θ 0, θ 1, θ 2)` at `toVec3 c₀`. -/
theorem continuousAt_paramDomain3_of_prod {p : ℝ × ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ × ℝ}
    (hp : ContinuousAt p c₀) :
    ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 1, θ 2)) (toVec3 c₀) := by
  have hcoord : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 0, θ 1, θ 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)
  have hpt : (toVec3 c₀ 0, toVec3 c₀ 1, toVec3 c₀ 2) = c₀ := by rcases c₀ with ⟨a, b, d⟩; simp
  change ContinuousAt (p ∘ fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 0, θ 1, θ 2)) (toVec3 c₀)
  exact ContinuousAt.comp (by rwa [hpt]) hcoord.continuousAt

/-- Continuity of `p` at `c₀` transports to `fun θ ↦ p (θ 0, θ 2, θ 1)` at the swapped point. -/
theorem continuousAt_paramDomain3_swap12_of_prod {p : ℝ × ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ × ℝ}
    (hp : ContinuousAt p c₀) :
    ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p (θ 0, θ 2, θ 1))
      (toVec3 (c₀.1, c₀.2.2, c₀.2.1)) := by
  have hcoord : Continuous (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 0, θ 2, θ 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hpt : (toVec3 (c₀.1, c₀.2.2, c₀.2.1) 0, toVec3 (c₀.1, c₀.2.2, c₀.2.1) 2,
      toVec3 (c₀.1, c₀.2.2, c₀.2.1) 1) = c₀ := by rcases c₀ with ⟨a, b, d⟩; simp
  change ContinuousAt (p ∘ fun θ : EuclideanSpace ℝ (Fin 3) ↦ (θ 0, θ 2, θ 1))
    (toVec3 (c₀.1, c₀.2.2, c₀.2.1))
  exact ContinuousAt.comp (by rwa [hpt]) hcoord.continuousAt

/-- Continuity of `p` at `c₀` transports to `fun θ ↦ p (θ 0, θ 1)` at `toVec2 c₀`. -/
theorem continuousAt_paramDomain2_of_prod {p : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hp : ContinuousAt p c₀) :
    ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ p (θ 0, θ 1)) (toVec2 c₀) := by
  have hcoord : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  have hpt : (toVec2 c₀ 0, toVec2 c₀ 1) = c₀ := by rcases c₀ with ⟨a, b⟩; simp
  change ContinuousAt (p ∘ fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0, θ 1)) (toVec2 c₀)
  exact ContinuousAt.comp (by rwa [hpt]) hcoord.continuousAt

/-! ### 2. Laplace Regularity Condition (iv): Uniform Tail Separation -/

private lemma phase3_outK_phi_ge {β₀ β M_phi u_s u_l C_hi c_lo L l c θ : ℝ}
    (hβ₀ : 0 < β₀) (hb : β₀ / 2 ≤ β) (hu_s0 : 0 < u_s) (hu_s1 : u_s < 1) (hu_l1 : 1 < u_l)
    (hL : L = C_hi / u_s) (hl : l = c_lo / u_l) (hM : 2 / β₀ ≤ M_phi)
    (hsM : M_phi < phi u_s) (hlM : M_phi < phi u_l) (hc_lo : c_lo ≤ c) (hc_hi : c ≤ C_hi)
    (hc_pos : 0 < c) (hθ_pos : 0 < θ) (hout : L < θ ∨ θ < l) : 1 ≤ β * phi (c / θ) := by
  have hbm : 1 ≤ β * M_phi := by
    have := mul_le_mul hb hM (by positivity) (by linarith)
    have h2b : β₀ / 2 * (2 / β₀) = 1 := by field_simp [hβ₀.ne']
    linarith
  have hphi : M_phi ≤ phi (c / θ) := by
    rcases hout with hLθ | hθl
    · have hratio : c / θ ≤ u_s := (div_le_iff₀ hθ_pos).mpr <| by
        have hEq : u_s * L = C_hi := by rw [hL]; field_simp [hu_s0.ne']
        exact hc_hi.trans (hEq ▸ mul_le_mul_of_nonneg_left hLθ.le hu_s0.le)
      exact (phi_strictAntiOn.antitoneOn ⟨div_pos hc_pos hθ_pos, hratio.trans hu_s1.le⟩
        ⟨hu_s0, hu_s1.le⟩ hratio).trans' hsM.le
    · have hratio : u_l ≤ c / θ := (le_div_iff₀ hθ_pos).mpr <| by
        have hEq : u_l * l = c_lo := by rw [hl]; field_simp [(lt_trans zero_lt_one hu_l1).ne']
        exact ((mul_le_mul_of_nonneg_left hθl.le (lt_trans zero_lt_one hu_l1).le).trans
          hEq.le).trans hc_lo
      exact (phi_strictMonoOn.monotoneOn hu_l1.le (hu_l1.le.trans hratio) hratio).trans' hlM.le
  exact hbm.trans (mul_le_mul_of_nonneg_left hphi (by linarith))

private lemma phase3_quad_unif {α₀ l W c0 cn θ0 θ1 δ₃ : ℝ} (hα₀ : 0 < α₀) (hl : 0 < l)
    (hδ₃ : 0 < δ₃) (hθ1 : l ≤ θ1) (hθ0 : |θ0| ≤ W)
    (hd : |cn - c0| ≤ min 1 (δ₃ / ((α₀ / 2) * (2 * W + 2 * |c0| + 1) / (2 * l) + 1))) :
    |((α₀ / 2) * (θ0 - cn) ^ 2 / θ1 - (α₀ / 2) * (θ0 - c0) ^ 2 / θ1) / 2| ≤ δ₃ := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hθ0; have hθ1_pos : 0 < θ1 := lt_of_lt_of_le hl hθ1
  have hbd1 : |cn - c0| ≤ 1 := hd.trans (min_le_left _ _)
  have hbd2 : |cn| ≤ |c0| + 1 := by linarith [abs_sub_abs_le_abs_sub cn c0]
  have hnum : |(θ0 - cn) ^ 2 - (θ0 - c0) ^ 2| ≤ (2 * W + 2 * |c0| + 1) * |cn - c0| := by
    rw [show (θ0 - cn) ^ 2 - (θ0 - c0) ^ 2 = -(2 * θ0 - cn - c0) * (cn - c0) by ring,
      abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [abs_sub (2 * θ0 - cn) c0, abs_sub (2 * θ0) cn,
      show |2 * θ0| = 2 * |θ0| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  have hC_pos : 0 < (α₀ / 2) * (2 * W + 2 * |c0| + 1) / (2 * l) + 1 := by positivity
  rw [show ((α₀ / 2) * (θ0 - cn) ^ 2 / θ1 - (α₀ / 2) * (θ0 - c0) ^ 2 / θ1) / 2 =
      (α₀ / 2) * ((θ0 - cn) ^ 2 - (θ0 - c0) ^ 2) / (2 * θ1) by ring,
    abs_div, abs_mul, abs_of_pos (half_pos hα₀), abs_of_pos (mul_pos two_pos hθ1_pos)]
  calc (α₀ / 2) * |(θ0 - cn) ^ 2 - (θ0 - c0) ^ 2| / (2 * θ1)
      ≤ (α₀ / 2) * ((2 * W + 2 * |c0| + 1) * |cn - c0|) / (2 * l) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
          (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith))
    _ ≤ ((α₀ / 2) * (2 * W + 2 * |c0| + 1) / (2 * l) + 1) * |cn - c0| := by
        rw [show (α₀ / 2) * ((2 * W + 2 * |c0| + 1) * |cn - c0|) / (2 * l) =
          ((α₀ / 2) * (2 * W + 2 * |c0| + 1) / (2 * l)) * |cn - c0| by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ δ₃ := (mul_le_mul_of_nonneg_left (hd.trans (min_le_right _ _)) hC_pos.le).trans_eq
        (by field_simp [hC_pos.ne'])

private lemma phase3_phi_unif {β₀ l cn c0 θ1 δ₃ : ℝ} (hβ₀ : 0 < β₀) (hl : 0 < l)
    (hcn : 0 < cn) (hc0 : 0 < c0) (hθ1 : l ≤ θ1)
    (hbd : (β₀ / 4) * (|cn - c0| / l + |Real.log cn - Real.log c0|) ≤ δ₃) :
    |((β₀ / 2) * (phi (cn / θ1) - phi (c0 / θ1))) / 2| ≤ δ₃ := by
  have hθ1_pos : 0 < θ1 := lt_of_lt_of_le hl hθ1
  rw [phi_div_sub_phi_div hcn hc0 hθ1_pos,
    show ((β₀ / 2) * ((cn - c0) / θ1 - (Real.log cn - Real.log c0))) / 2 =
      (β₀ / 4) * ((cn - c0) / θ1 - (Real.log cn - Real.log c0)) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < β₀ / 4)]
  have hdiv : |(cn - c0) / θ1| ≤ |cn - c0| / l := by
    rw [abs_div, abs_of_pos hθ1_pos]; exact div_le_div_of_nonneg_left (abs_nonneg _) hl hθ1
  exact (mul_le_mul_of_nonneg_left
    ((abs_sub ((cn - c0) / θ1) (Real.log cn - Real.log c0)).trans (add_le_add hdiv le_rfl))
    (by positivity)).trans hbd

private lemma tendsto_phi_diff_bound {c : ℕ → ℝ} {c0 : ℝ} (β₀ l : ℝ) (hc0 : 0 < c0)
    (hc : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun n ↦ (β₀ / 4) * (|c n - c0| / l + |Real.log (c n) - Real.log c0|)) atTop
      (𝓝 0) := by
  have hsub0 := (hc.sub (tendsto_const_nhds (x := c0))).norm; rw [sub_self, norm_zero] at hsub0
  have hlog0 := (((Real.continuousAt_log hc0.ne').tendsto.comp hc).sub
    (tendsto_const_nhds (x := Real.log c0))).norm; rw [sub_self, norm_zero] at hlog0
  simpa [Real.norm_eq_abs] using tendsto_const_nhds.mul ((hsub0.div_const l).add hlog0)

private lemma phase3_outK_bound {α₀ β₀ γ₀ u_s u_l M_phi L l W : ℝ} {c₀ : ℝ × ℝ × ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀) (hc1 : 0 < c₀.2.1) (hc2 : 0 < c₀.2.2)
    (hu_s0 : 0 < u_s) (hu_s1 : u_s < 1) (hu_l1 : 1 < u_l) (hM1 : 1 ≤ M_phi)
    (hMb : 2 / β₀ ≤ M_phi) (hMg : 2 / γ₀ ≤ M_phi) (hsM : M_phi < phi u_s) (hlM : M_phi < phi u_l)
    (hL : L = max (2 * c₀.2.1) (2 * c₀.2.2) / u_s) (hl : l = min (c₀.2.1 / 2) (c₀.2.2 / 2) / u_l)
    (hW : W = |c₀.1| + 1 + Real.sqrt (2 * L / (α₀ / 2) * M_phi) + 1)
    {α β γ : ℕ → ℝ} {c : ℕ → ℝ × ℝ × ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hβ : Tendsto β atTop (𝓝 β₀)) (hγ : Tendsto γ atTop (𝓝 γ₀)) (hc : Tendsto c atTop (𝓝 c₀)) :
    ∀ᶠ n in atTop,
      ∀ θ ∈ paramDomain3 \ {θ | |θ 0| ≤ W ∧ l ≤ θ 1 ∧ θ 1 ≤ L ∧ l ≤ θ 2 ∧ θ 2 ≤ L},
        (1 / 2 : ℝ) ≤ phase3 (α n) (β n) (γ n) (c n) θ := by
  have hL_pos : 0 < L := by rw [hL]; exact div_pos (lt_max_of_lt_left (by positivity)) hu_s0
  have hc1_ev : ∀ᶠ n in atTop, |(c n).1 - c₀.1| ≤ 1 :=
    ((continuous_fst.continuousAt.tendsto.comp hc).eventually
      (Metric.ball_mem_nhds c₀.1 zero_lt_one)).mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
  filter_upwards [hα.eventually (Ici_mem_nhds (half_lt_self hα₀)),
    hβ.eventually (Ici_mem_nhds (half_lt_self hβ₀)),
    hγ.eventually (Ici_mem_nhds (half_lt_self hγ₀)), hc1_ev,
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc).eventually
      (Icc_mem_nhds (half_lt_self hc1) (lt_mul_of_one_lt_left hc1 one_lt_two)),
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hc).eventually
      (Icc_mem_nhds (half_lt_self hc2) (lt_mul_of_one_lt_left hc2 one_lt_two))]
    with n ha hb hg h1 ⟨h21l, h21u⟩ ⟨h22l, h22u⟩ θ ⟨hθ_dom, hθ_notK⟩
  rw [mem_paramDomain3] at hθ_dom
  have hc_pos1 : 0 < (c n).2.1 := lt_of_lt_of_le (half_pos hc1) h21l
  have hc_pos2 : 0 < (c n).2.2 := lt_of_lt_of_le (half_pos hc2) h22l
  have hp1 : 0 ≤ α n * (θ 0 - (c n).1) ^ 2 / θ 1 :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hθ_dom.1.le
  have hp2 : 0 ≤ β n * phi ((c n).2.1 / θ 1) :=
    mul_nonneg (by linarith) (phi_nonneg (div_pos hc_pos1 hθ_dom.1))
  have hp3 : 0 ≤ γ n * phi ((c n).2.2 / θ 2) :=
    mul_nonneg (by linarith) (phi_nonneg (div_pos hc_pos2 hθ_dom.2))
  by_cases h1out : L < θ 1 ∨ θ 1 < l
  · have hge := phase3_outK_phi_ge hβ₀ hb hu_s0 hu_s1 hu_l1 hL hl hMb hsM hlM
      ((min_le_left _ _).trans h21l) (h21u.trans (le_max_left _ _)) hc_pos1 hθ_dom.1 h1out
    dsimp only [Function.comp_apply] at hge; rw [phase3_def]; linarith
  · by_cases h2out : L < θ 2 ∨ θ 2 < l
    · have hge := phase3_outK_phi_ge hγ₀ hg hu_s0 hu_s1 hu_l1 hL hl hMg hsM hlM
        ((min_le_right _ _).trans h22l) (h22u.trans (le_max_right _ _)) hc_pos2 hθ_dom.2 h2out
      dsimp only [Function.comp_apply] at hge; rw [phase3_def]; linarith
    · push Not at h1out h2out
      have hW_lt : W < |θ 0| := by
        by_contra hle; push Not at hle; exact hθ_notK ⟨hle, h1out.2, h1out.1, h2out.2, h2out.1⟩
      have hcn1_abs : |(c n).1| ≤ |c₀.1| + 1 := by linarith [abs_sub_abs_le_abs_sub (c n).1 c₀.1]
      have hdiff : Real.sqrt (2 * L / (α₀ / 2) * M_phi) ≤ |θ 0 - (c n).1| := by
        have := abs_sub_abs_le_abs_sub (θ 0) ((c n).1); rw [hW] at hW_lt; linarith
      have hsq : 2 * L / (α₀ / 2) * M_phi ≤ (θ 0 - (c n).1) ^ 2 := by
        rw [← sq_abs (θ 0 - (c n).1),
          ← Real.sq_sqrt (by positivity : 0 ≤ 2 * L / (α₀ / 2) * M_phi)]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * L / (α₀ / 2) * M_phi)]) hdiff
      have hm1 : 2 * L / (α₀ / 2) ≤ (θ 0 - (c n).1) ^ 2 :=
        le_trans (le_mul_of_one_le_right (by positivity) hM1) hsq
      have hm2 : (α₀ / 2) * (θ 0 - (c n).1) ^ 2 / L ≤ α n * (θ 0 - (c n).1) ^ 2 / θ 1 :=
        (div_le_div_of_nonneg_left (by positivity) hθ_dom.1 h1out.1).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) hθ_dom.1.le)
      have hm3 : 2 ≤ (α₀ / 2) * (θ 0 - (c n).1) ^ 2 / L := by
        rw [le_div_iff₀ hL_pos]
        have := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ α₀ / 2)
        have hcancel : (α₀ / 2) * (2 * L / (α₀ / 2)) = 2 * L := by field_simp [hα₀.ne']
        linarith
      rw [phase3_def]; linarith

private lemma eventually_tail_phase3_det {α₀ β₀ γ₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hγ₀ : 0 < γ₀) {c₀ : ℝ × ℝ × ℝ} (hc1 : 0 < c₀.2.1) (hc2 : 0 < c₀.2.2)
    {r : ℝ} (hr : 0 < r) :
    ∃ m₀ > 0, ∀ (α β γ : ℕ → ℝ) (c : ℕ → ℝ × ℝ × ℝ),
      Tendsto α atTop (𝓝 α₀) → Tendsto β atTop (𝓝 β₀) → Tendsto γ atTop (𝓝 γ₀) →
      Tendsto c atTop (𝓝 c₀) → ∀ᶠ n in atTop, ∀ θ ∈ paramDomain3 \ Metric.ball (toVec3 c₀) r,
        m₀ ≤ phase3 (α n) (β n) (γ n) (c n) θ := by
  set M_phi := max (2 / β₀) (2 / γ₀) + 1
  have hM1 : 1 ≤ M_phi := le_add_of_nonneg_of_le (by positivity) le_rfl
  obtain ⟨u_small, hu_s0, hu_s1, hu_sM⟩ := exists_phi_gt_Ioo_zero_one M_phi
  obtain ⟨u_large, hu_l1, hu_lM⟩ := exists_phi_gt_one_lt M_phi
  set L := max (2 * c₀.2.1) (2 * c₀.2.2) / u_small
  set l := min (c₀.2.1 / 2) (c₀.2.2 / 2) / u_large
  have hl_pos : 0 < l := div_pos (lt_min (half_pos hc1) (half_pos hc2)) (lt_trans zero_lt_one hu_l1)
  set W := |c₀.1| + 1 + Real.sqrt (2 * L / (α₀ / 2) * M_phi) + 1
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {θ | |θ 0| ≤ W ∧ l ≤ θ 1 ∧ θ 1 ≤ L ∧ l ≤ θ 2 ∧ θ 2 ≤ L}
  have hK_compact : IsCompact K := by
    have him : K = toVec3 '' (Set.Icc (-W) W ×ˢ Set.Icc l L ×ˢ Set.Icc l L) := by
      ext θ; constructor
      · rintro ⟨h0, h1l, h1L, h2l, h2L⟩
        refine ⟨(θ 0, θ 1, θ 2), ⟨abs_le.mp h0, ⟨h1l, h1L⟩, ⟨h2l, h2L⟩⟩, ?_⟩
        ext i; fin_cases i <;> simp
      · rintro ⟨⟨a, b, d⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩, rfl⟩
        exact ⟨by simpa using abs_le.mpr ⟨ha1, ha2⟩, by simpa using hb1, by simpa using hb2,
          by simpa using hd1, by simpa using hd2⟩
    rw [him]; exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_toVec3
  have hK_sub : K ⊆ paramDomain3 := fun θ ⟨_, h1, _, h2, _⟩ ↦ by
    rw [mem_paramDomain3]; exact ⟨lt_of_lt_of_le hl_pos h1, lt_of_lt_of_le hl_pos h2⟩
  have hout_K : ∀ (α β γ : ℕ → ℝ) (c : ℕ → ℝ × ℝ × ℝ), Tendsto α atTop (𝓝 α₀) →
      Tendsto β atTop (𝓝 β₀) → Tendsto γ atTop (𝓝 γ₀) → Tendsto c atTop (𝓝 c₀) →
      ∀ᶠ n in atTop, ∀ θ ∈ paramDomain3 \ K, (1 / 2 : ℝ) ≤ phase3 (α n) (β n) (γ n) (c n) θ :=
    fun α β γ c hα hβ hγ hc ↦ phase3_outK_bound hα₀ hβ₀ hγ₀ hc1 hc2 hu_s0 hu_s1 hu_l1 hM1
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
      hu_sM hu_lM rfl rfl rfl hα hβ hγ hc
  by_cases hne : (K \ Metric.ball (toVec3 c₀) r).Nonempty
  · let f_lim : EuclideanSpace ℝ (Fin 3) → ℝ := phase3 (α₀ / 2) (β₀ / 2) (γ₀ / 2) c₀
    have hf_cont : ContinuousOn f_lim K := fun θ hθ ↦ by
      have h1 : θ 1 ≠ 0 := (lt_of_lt_of_le hl_pos hθ.2.1).ne'
      have h2 : θ 2 ≠ 0 := (lt_of_lt_of_le hl_pos hθ.2.2.2.1).ne'
      have hp1 : c₀.2.1 / θ 1 ≠ 0 := (div_pos hc1 (lt_of_lt_of_le hl_pos hθ.2.1)).ne'
      have hp2 : c₀.2.2 / θ 2 ≠ 0 := (div_pos hc2 (lt_of_lt_of_le hl_pos hθ.2.2.2.1)).ne'
      rw [show f_lim = fun θ ↦ ((α₀ / 2) * (θ 0 - c₀.1) ^ 2 / θ 1 +
          (β₀ / 2) * (c₀.2.1 / θ 1 - 1 - Real.log (c₀.2.1 / θ 1)) +
          (γ₀ / 2) * (c₀.2.2 / θ 2 - 1 - Real.log (c₀.2.2 / θ 2))) / 2 from
        funext fun _ ↦ by simp only [f_lim, phase3_def, phi_def]; ring]
      fun_prop (disch := assumption)
    obtain ⟨θ_min, hθ_min_mem, hθ_min_isMin⟩ :=
      (hK_compact.diff Metric.isOpen_ball).exists_isMinOn hne (hf_cont.mono Set.sdiff_subset)
    have hf_pos : 0 < f_lim θ_min := by
      have hnn := phase3_nonneg (half_pos hα₀).le (half_pos hβ₀).le (half_pos hγ₀).le hc1 hc2
        (hK_sub hθ_min_mem.1)
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hθ_min_mem.2 ?_)
      rw [(phase3_eq_zero_iff (half_pos hα₀) (half_pos hβ₀) (half_pos hγ₀) hc1 hc2
        (hK_sub hθ_min_mem.1)).mp h0]
      exact Metric.mem_ball_self hr
    set δ₀ := f_lim θ_min / 2; have hδ₀ : 0 < δ₀ := half_pos hf_pos
    set η_c := min 1 (δ₀ / 3 / ((α₀ / 2) * (2 * W + 2 * |c₀.1| + 1) / (2 * l) + 1))
    have hη_c : 0 < η_c := lt_min zero_lt_one (by positivity)
    refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀, fun α β γ c hα hβ hγ hc ↦ ?_⟩
    have hc_21 := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc
    have hc_22 := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hc
    have ha_ev := hα.eventually (Ici_mem_nhds (half_lt_self hα₀))
    have hb_ev := hβ.eventually (Ici_mem_nhds (half_lt_self hβ₀))
    have hg_ev := hγ.eventually (Ici_mem_nhds (half_lt_self hγ₀))
    have hc21_ev := hc_21.eventually (Ici_mem_nhds (half_lt_self hc1))
    have hc22_ev := hc_22.eventually (Ici_mem_nhds (half_lt_self hc2))
    have h_d1 : ∀ᶠ n in atTop, |(c n).1 - c₀.1| ≤ η_c :=
      ((continuous_fst.continuousAt.tendsto.comp hc).eventually
        (Metric.ball_mem_nhds c₀.1 hη_c)).mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
    have h_unif : ∀ᶠ n in atTop, ∀ θ ∈ K,
        |phase3 (α₀ / 2) (β₀ / 2) (γ₀ / 2) (c n) θ - f_lim θ| ≤ δ₀ := by
      filter_upwards [hc21_ev, hc22_ev, h_d1,
        (tendsto_phi_diff_bound β₀ l hc1 hc_21).eventually
          (Iic_mem_nhds (by positivity : (0 : ℝ) < δ₀ / 3)),
        (tendsto_phi_diff_bound γ₀ l hc2 hc_22).eventually
          (Iic_mem_nhds (by positivity : (0 : ℝ) < δ₀ / 3))]
        with n h21l h22l hd1 hl1 hl2 θ ⟨h0, h1l, _, h2l, _⟩
      have hq := phase3_quad_unif hα₀ hl_pos (by positivity : 0 < δ₀ / 3) h1l h0 hd1
      have hp1 := phase3_phi_unif hβ₀ hl_pos (lt_of_lt_of_le (half_pos hc1) h21l) hc1 h1l hl1
      have hp2 := phase3_phi_unif hγ₀ hl_pos (lt_of_lt_of_le (half_pos hc2) h22l) hc2 h2l hl2
      dsimp only [Function.comp_apply] at hp1 hp2
      rw [show phase3 (α₀ / 2) (β₀ / 2) (γ₀ / 2) (c n) θ - f_lim θ =
          ((α₀ / 2) * (θ 0 - (c n).1) ^ 2 / θ 1 - (α₀ / 2) * (θ 0 - c₀.1) ^ 2 / θ 1) / 2 +
          ((β₀ / 2) * (phi ((c n).2.1 / θ 1) - phi (c₀.2.1 / θ 1))) / 2 +
          ((γ₀ / 2) * (phi ((c n).2.2 / θ 2) - phi (c₀.2.2 / θ 2))) / 2 by
        simp only [f_lim, phase3_def]; ring]
      linarith [abs_add_three (((α₀ / 2) * (θ 0 - (c n).1) ^ 2 / θ 1 -
        (α₀ / 2) * (θ 0 - c₀.1) ^ 2 / θ 1) / 2)
        (((β₀ / 2) * (phi ((c n).2.1 / θ 1) - phi (c₀.2.1 / θ 1))) / 2)
        (((γ₀ / 2) * (phi ((c n).2.2 / θ 2) - phi (c₀.2.2 / θ 2))) / 2)]
    filter_upwards [hout_K α β γ c hα hβ hγ hc, ha_ev, hb_ev, hg_ev, hc21_ev, hc22_ev, h_unif]
      with n hout ha hb hg h21l h22l hunif θ ⟨hθ_dom, hθ_notB⟩
    by_cases hθK : θ ∈ K
    · have h_mono : phase3 (α₀ / 2) (β₀ / 2) (γ₀ / 2) (c n) θ ≤
          phase3 (α n) (β n) (γ n) (c n) θ := by
        rw [phase3_def, phase3_def]
        have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha (sq_nonneg (θ 0 - (c n).1)))
          (lt_of_lt_of_le hl_pos hθK.2.1).le
        have h2 := mul_le_mul_of_nonneg_right hb
          (phi_nonneg (div_pos (lt_of_lt_of_le (half_pos hc1) h21l)
            (lt_of_lt_of_le hl_pos hθK.2.1)))
        have h3 := mul_le_mul_of_nonneg_right hg
          (phi_nonneg (div_pos (lt_of_lt_of_le (half_pos hc2) h22l)
            (lt_of_lt_of_le hl_pos hθK.2.2.2.1)))
        dsimp only [Function.comp_apply] at h2 h3; linarith
      have hmin_le := hθ_min_isMin ⟨hθK, hθ_notB⟩; change f_lim θ_min ≤ f_lim θ at hmin_le
      have hdiff := (abs_le.mp (hunif θ hθK)).1
      exact (min_le_right _ _).trans (by dsimp [δ₀] at *; linarith)
    · exact (min_le_left _ _).trans (hout θ ⟨hθ_dom, hθK⟩)
  · refine ⟨1 / 2, by positivity, fun α β γ c hα hβ hγ hc ↦ ?_⟩
    filter_upwards [hout_K α β γ c hα hβ hγ hc] with n hn θ hθ
    exact hn θ ⟨hθ.1, fun hK ↦ hne ⟨θ, ⟨hK, hθ.2⟩⟩⟩

/-- Uniform tail separation for `phase3` outside `Metric.ball (toVec3 c₀) r` when
`(α_n, β_n, γ_n, c_n) → (α₀, β₀, γ₀, c₀)` with positive limit weights and variances. -/
theorem eventually_tail_phase3 {α β γ : ℕ → ℝ} {α₀ β₀ γ₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hα : Tendsto α atTop (𝓝 α₀)) (hβ : Tendsto β atTop (𝓝 β₀)) (hγ : Tendsto γ atTop (𝓝 γ₀))
    {c : ℕ → ℝ × ℝ × ℝ} {c₀ : ℝ × ℝ × ℝ} (hc1 : 0 < c₀.2.1) (hc2 : 0 < c₀.2.2)
    (hc : Tendsto c atTop (𝓝 c₀)) {r : ℝ} (hr : 0 < r) :
    ∃ m₀ > 0, ∀ᶠ n in atTop, ∀ θ ∈ paramDomain3 \ Metric.ball (toVec3 c₀) r,
      m₀ ≤ phase3 (α n) (β n) (γ n) (c n) θ := by
  obtain ⟨m₀, hm₀, h⟩ := eventually_tail_phase3_det hα₀ hβ₀ hγ₀ hc1 hc2 hr
  exact ⟨m₀, hm₀, h α β γ c hα hβ hγ hc⟩

private lemma eventually_tail_phase2_det {β₀ γ₀ : ℝ} (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    {c₀ : ℝ × ℝ} (hc1 : 0 < c₀.1) (hc2 : 0 < c₀.2) {r : ℝ} (hr : 0 < r) :
    ∃ m₀ > 0, ∀ (β γ : ℕ → ℝ) (c : ℕ → ℝ × ℝ),
      Tendsto β atTop (𝓝 β₀) → Tendsto γ atTop (𝓝 γ₀) → Tendsto c atTop (𝓝 c₀) →
      ∀ᶠ n in atTop, ∀ θ ∈ paramDomain2 \ Metric.ball (toVec2 c₀) r,
        m₀ ≤ phase2 (β n) (γ n) (c n) θ := by
  let c3₀ : ℝ × ℝ × ℝ := (0, c₀.1, c₀.2)
  obtain ⟨m₀, hm₀, h⟩ := eventually_tail_phase3_det one_pos hβ₀ hγ₀ hc1 hc2 hr (c₀ := c3₀)
  refine ⟨m₀, hm₀, fun β γ c hβ hγ hc ↦ ?_⟩
  let c3 : ℕ → ℝ × ℝ × ℝ := fun n ↦ (0, (c n).1, (c n).2)
  have hc3 : Tendsto c3 atTop (𝓝 c3₀) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact tendsto_const_nhds.prodMk ((continuous_fst.continuousAt.tendsto.comp hc).prodMk
      (continuous_snd.continuousAt.tendsto.comp hc))
  refine (h (fun _ ↦ 1) β γ c3 tendsto_const_nhds hβ hγ hc3).mono fun n hn θ ⟨hθ_dom, hθ_notB⟩ ↦ ?_
  let θ3 : EuclideanSpace ℝ (Fin 3) := toVec3 (0, θ 0, θ 1)
  have hθ3_dom : θ3 ∈ paramDomain3 := by
    rw [mem_paramDomain3]; rw [mem_paramDomain2] at hθ_dom; simpa [θ3] using hθ_dom
  have hθ3_dist : ‖θ3 - toVec3 c3₀‖ = ‖θ - toVec2 c₀‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [θ3, c3₀]
  have hθ3_notB : θ3 ∉ Metric.ball (toVec3 c3₀) r := by
    rw [Metric.mem_ball, dist_eq_norm, hθ3_dist]
    simpa [Metric.mem_ball, dist_eq_norm] using hθ_notB
  simpa [phase3_def, phase2_def, θ3, c3] using hn θ3 ⟨hθ3_dom, hθ3_notB⟩

/-- Uniform tail separation for `phase2` outside `Metric.ball (toVec2 c₀) r` when
`(β_n, γ_n, c_n) → (β₀, γ₀, c₀)` with positive limit weights and variances. -/
theorem eventually_tail_phase2 {β γ : ℕ → ℝ} {β₀ γ₀ : ℝ} (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hβ : Tendsto β atTop (𝓝 β₀)) (hγ : Tendsto γ atTop (𝓝 γ₀))
    {c : ℕ → ℝ × ℝ} {c₀ : ℝ × ℝ} (hc1 : 0 < c₀.1) (hc2 : 0 < c₀.2)
    (hc : Tendsto c atTop (𝓝 c₀)) {r : ℝ} (hr : 0 < r) :
    ∃ m₀ > 0, ∀ᶠ n in atTop, ∀ θ ∈ paramDomain2 \ Metric.ball (toVec2 c₀) r,
      m₀ ≤ phase2 (β n) (γ n) (c n) θ := by
  obtain ⟨m₀, hm₀, h⟩ := eventually_tail_phase2_det hβ₀ hγ₀ hc1 hc2 hr
  exact ⟨m₀, hm₀, h β γ c hβ hγ hc⟩

private lemma tendsto_phase3_self_lim {c : ℕ → ℝ × ℝ × ℝ} {c₀ : ℝ × ℝ × ℝ}
    (hc1 : 0 < c₀.2.1) (hc2 : 0 < c₀.2.2) (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n ↦ phase3 (c n).2.2 1 1 (c n) (toVec3 c₀)) atTop (𝓝 0) := by
  let v₀ := toVec3 c₀
  have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ phase3 p.2.2 1 1 p v₀) c₀ := by
    have h1 : v₀ 1 ≠ 0 := by simp [v₀, hc1.ne']
    have h2 : v₀ 2 ≠ 0 := by simp [v₀, hc2.ne']
    have hp1 : c₀.2.1 / v₀ 1 ≠ 0 := by simp [v₀, hc1.ne']
    have hp2 : c₀.2.2 / v₀ 2 ≠ 0 := by simp [v₀, hc2.ne']
    rw [show (fun p : ℝ × ℝ × ℝ ↦ phase3 p.2.2 1 1 p v₀) = fun p ↦
        (p.2.2 * (v₀ 0 - p.1) ^ 2 / v₀ 1 + (p.2.1 / v₀ 1 - 1 - Real.log (p.2.1 / v₀ 1)) +
          (p.2.2 / v₀ 2 - 1 - Real.log (p.2.2 / v₀ 2))) / 2 from
      funext fun _ ↦ by simp only [phase3_def, phi_def]; ring]
    fun_prop (disch := assumption)
  have hval : phase3 c₀.2.2 1 1 c₀ v₀ = 0 := phase3_self hc1.ne' hc2.ne'
  exact (hval ▸ hcont.tendsto).comp hc

/-- Laplace regularity condition (iv) for `obsLogLik .S1`:
under `obsProductLaw .S1 w τ₁Sq τ₂Sq`, outside any ball `B_δ(θ₀)`,
`n⁻¹ (ℓ_n(θ) - ℓ_n(θ₀))` is eventually uniformly bounded below zero almost surely. -/
theorem ae_eventually_tail_obsLogLik_S1 (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ > 0, ∀ᵐ x ∂obsProductLaw .S1 w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      ∀ θ ∈ paramDomain3 \ Metric.ball (toVec3 (w, τ₁Sq, τ₂Sq)) δ,
        (n : ℝ)⁻¹ * (obsLogLik .S1 (θ 0) (θ 1) (θ 2) x n -
          obsLogLik .S1 w τ₁Sq τ₂Sq x n) ≤ -m₀ := by
  obtain ⟨m₀, hm₀, htail⟩ :=
    eventually_tail_phase3_det hτ₂ one_pos one_pos hτ₁ hτ₂ (c₀ := (w, τ₁Sq, τ₂Sq)) hδ
  refine ⟨m₀ / 2, half_pos hm₀, ?_⟩
  filter_upwards [ae_tendsto_obsMLE1 .S1 w hτ₁ hτ₂, ae_det_pos_obsSuffStats .S1 w hτ₁ hτ₂]
    with x hmle hdet
  have hmle' : Tendsto (obsMLE1 x) atTop (𝓝 (w, τ₁Sq, τ₂Sq)) := hmle
  have h22 := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hmle'
  have h_phase_ev := htail (fun n ↦ (obsMLE1 x n).2.2) (fun _ ↦ 1) (fun _ ↦ 1) (obsMLE1 x)
    h22 tendsto_const_nhds tendsto_const_nhds hmle'
  have h0_lim := tendsto_phase3_self_lim hτ₁ hτ₂ hmle'
  filter_upwards [eventually_gt_atTop 0, hdet, h_phase_ev,
    h0_lim.eventually (Iic_mem_nhds (half_pos hm₀))] with n hn0 hdn htail_n h0_n θ hθ
  obtain ⟨hθ1, hθ2⟩ := (mem_paramDomain3 θ).mp hθ.1
  have heq1 := obsLogLik_S1_sub_MLE_eq hθ1 hθ2 hn0 hdn (w := θ 0)
  have heq0 := obsLogLik_S1_sub_MLE_eq hτ₁ hτ₂ hn0 hdn (w := w)
  rw [toVec3_coords] at heq1
  have htail_θ := htail_n θ hθ; linarith

/-- Laplace regularity condition (iv) for `obsLogLik .S2`:
under `obsProductLaw .S2 w τ₁Sq τ₂Sq`, outside any ball `B_δ(θ₀)`,
`n⁻¹ (ℓ_n(θ) - ℓ_n(θ₀))` is eventually uniformly bounded below zero almost surely. -/
theorem ae_eventually_tail_obsLogLik_S2 (w : ℝ) {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ > 0, ∀ᵐ x ∂obsProductLaw .S2 w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      ∀ θ ∈ paramDomain3 \ Metric.ball (toVec3 (w, τ₁Sq, τ₂Sq)) δ,
        (n : ℝ)⁻¹ * (obsLogLik .S2 (θ 0) (θ 1) (θ 2) x n -
          obsLogLik .S2 w τ₁Sq τ₂Sq x n) ≤ -m₀ := by
  let c₀' : ℝ × ℝ × ℝ := (w, τ₂Sq, τ₁Sq)
  obtain ⟨m₀, hm₀, htail⟩ := eventually_tail_phase3_det hτ₁ one_pos one_pos hτ₂ hτ₁ (c₀ := c₀') hδ
  refine ⟨m₀ / 2, half_pos hm₀, ?_⟩
  filter_upwards [ae_tendsto_obsMLE2 .S2 w hτ₁ hτ₂, ae_det_pos_obsSuffStats .S2 w hτ₁ hτ₂]
    with x hmle hdet
  have hmle' : Tendsto (obsMLE2 x) atTop (𝓝 (w, τ₁Sq, τ₂Sq)) := hmle
  let c : ℕ → ℝ × ℝ × ℝ := fun n ↦ ((obsMLE2 x n).1, (obsMLE2 x n).2.2, (obsMLE2 x n).2.1)
  have hc : Tendsto c atTop (𝓝 c₀') := tendsto_swap23 hmle'
  have h21 := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hmle'
  have h_phase_ev := htail (fun n ↦ (obsMLE2 x n).2.1) (fun _ ↦ 1) (fun _ ↦ 1) c
    h21 tendsto_const_nhds tendsto_const_nhds hc
  let v₀ := swap12Vec3 (toVec3 (w, τ₁Sq, τ₂Sq))
  have hc_eq : toVec3 c₀' = v₀ := by ext i; fin_cases i <;> simp [c₀', v₀]
  have h0_lim : Tendsto (fun n ↦ phase3 (obsMLE2 x n).2.1 1 1 (c n) v₀) atTop (𝓝 0) := by
    rw [← hc_eq]; exact tendsto_phase3_self_lim hτ₂ hτ₁ hc
  filter_upwards [eventually_gt_atTop 0, hdet, h_phase_ev,
    h0_lim.eventually (Iic_mem_nhds (half_pos hm₀))] with n hn0 hdn htail_n h0_n θ hθ
  obtain ⟨hθ1, hθ2⟩ := (mem_paramDomain3 θ).mp hθ.1
  have heq1 := obsLogLik_S2_sub_MLE_eq hθ1 hθ2 hn0 hdn (w := θ 0)
  have heq0 := obsLogLik_S2_sub_MLE_eq hτ₁ hτ₂ hn0 hdn (w := w)
  rw [toVec3_coords] at heq1
  have hsw_dom : swap12Vec3 θ ∈ paramDomain3 := swap12Vec3_mem_paramDomain3.mpr hθ.1
  have hsw_notB : swap12Vec3 θ ∉ Metric.ball (toVec3 c₀') δ := by
    rw [Metric.mem_ball, dist_eq_norm, hc_eq, ← map_sub, swap12Vec3.norm_map]
    simpa [Metric.mem_ball, dist_eq_norm] using hθ.2
  have htail_θ := htail_n (swap12Vec3 θ) ⟨hsw_dom, hsw_notB⟩; linarith

/-- Laplace regularity condition (iv) for `obsLogLik .S3`:
under `obsProductLaw .S3 0 τ₁Sq τ₂Sq`, outside any ball `B_δ(θ₀)`,
`n⁻¹ (ℓ_n(θ) - ℓ_n(θ₀))` is eventually uniformly bounded below zero almost surely. -/
theorem ae_eventually_tail_obsLogLik_S3 {τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ > 0, ∀ᵐ x ∂obsProductLaw .S3 0 τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      ∀ θ ∈ paramDomain2 \ Metric.ball (toVec2 (τ₁Sq, τ₂Sq)) δ,
        (n : ℝ)⁻¹ * (obsLogLik .S3 0 (θ 0) (θ 1) x n -
          obsLogLik .S3 0 τ₁Sq τ₂Sq x n) ≤ -m₀ := by
  obtain ⟨m₀, hm₀, htail⟩ :=
    eventually_tail_phase2_det one_pos one_pos hτ₁ hτ₂ (c₀ := (τ₁Sq, τ₂Sq)) hδ
  refine ⟨m₀ / 2, half_pos hm₀, ?_⟩
  filter_upwards [ae_tendsto_obsMLE3 .S3 0 hτ₁ hτ₂, ae_det_pos_obsSuffStats .S3 0 hτ₁ hτ₂]
    with x hmle hdet
  have hmle' : Tendsto (obsMLE3 x) atTop (𝓝 (τ₁Sq, τ₂Sq)) := by simpa [obsCov_S3] using hmle
  have h_phase_ev := htail (fun _ ↦ 1) (fun _ ↦ 1) (obsMLE3 x)
    tendsto_const_nhds tendsto_const_nhds hmle'
  let v₀ := toVec2 (τ₁Sq, τ₂Sq)
  have h0_lim : Tendsto (fun n ↦ phase2 1 1 (obsMLE3 x n) v₀) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun c : ℝ × ℝ ↦ phase2 1 1 c v₀) (τ₁Sq, τ₂Sq) := by
      have h1 : v₀ 0 ≠ 0 := by simp [v₀, hτ₁.ne']
      have h2 : v₀ 1 ≠ 0 := by simp [v₀, hτ₂.ne']
      have hp1 : τ₁Sq / v₀ 0 ≠ 0 := by simp [v₀, hτ₁.ne']
      have hp2 : τ₂Sq / v₀ 1 ≠ 0 := by simp [v₀, hτ₂.ne']
      rw [show (fun c : ℝ × ℝ ↦ phase2 1 1 c v₀) = fun c ↦
          ((c.1 / v₀ 0 - 1 - Real.log (c.1 / v₀ 0)) +
            (c.2 / v₀ 1 - 1 - Real.log (c.2 / v₀ 1))) / 2 from
        funext fun _ ↦ by simp only [phase2_def, phi_def]; ring]
      fun_prop (disch := assumption)
    exact ((phase2_self hτ₁.ne' hτ₂.ne' : phase2 1 1 (τ₁Sq, τ₂Sq) v₀ = 0) ▸ hcont.tendsto).comp
      hmle'
  filter_upwards [eventually_gt_atTop 0, hdet, h_phase_ev,
    h0_lim.eventually (Iic_mem_nhds (half_pos hm₀))] with n hn0 hdn htail_n h0_n θ hθ
  obtain ⟨hθ0, hθ1⟩ := (mem_paramDomain2 θ).mp hθ.1
  have heq1 := obsLogLik_S3_sub_MLE_eq hθ0 hθ1 hn0 hdn (w := 0)
  have heq0 := obsLogLik_S3_sub_MLE_eq hτ₁ hτ₂ hn0 hdn (w := 0)
  rw [toVec2_coords] at heq1
  have htail_θ := htail_n θ hθ; linarith

/-! ### 3. Master Moving-Phase Laplace Theorems for `phase3` and `phase2` -/

private lemma measurable_phase3 (α β γ : ℝ) (c : ℝ × ℝ × ℝ) : Measurable (phase3 α β γ c) := by
  have hi (i : Fin 3) : Measurable fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hphi (s : ℝ) (i : Fin 3) :
      Measurable fun θ : EuclideanSpace ℝ (Fin 3) ↦ s / θ i - 1 - Real.log (s / θ i) :=
    ((measurable_const.div (hi i)).sub measurable_const).sub
      (Real.measurable_log.comp (measurable_const.div (hi i)))
  rw [show phase3 α β γ c = fun θ ↦ (1 / 2 : ℝ) * (α * (θ 0 - c.1) ^ 2 / θ 1 +
      β * (c.2.1 / θ 1 - 1 - Real.log (c.2.1 / θ 1)) +
      γ * (c.2.2 / θ 2 - 1 - Real.log (c.2.2 / θ 2))) from by ext θ; simp [phase3_def, phi_def]]
  exact measurable_const.mul (((((measurable_const.mul ((hi 0 |>.sub measurable_const).pow_const
    2)).div (hi 1)).add (measurable_const.mul (hphi c.2.1 1))).add
      (measurable_const.mul (hphi c.2.2 2))))

private lemma measurable_phase2 (β γ : ℝ) (c : ℝ × ℝ) : Measurable (phase2 β γ c) := by
  have hi (i : Fin 2) : Measurable fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hphi (s : ℝ) (i : Fin 2) :
      Measurable fun θ : EuclideanSpace ℝ (Fin 2) ↦ s / θ i - 1 - Real.log (s / θ i) :=
    ((measurable_const.div (hi i)).sub measurable_const).sub
      (Real.measurable_log.comp (measurable_const.div (hi i)))
  rw [show phase2 β γ c = fun θ ↦ (1 / 2 : ℝ) * (β * (c.1 / θ 0 - 1 - Real.log (c.1 / θ 0)) +
      γ * (c.2 / θ 1 - 1 - Real.log (c.2 / θ 1))) from by ext θ; simp [phase2_def, phi_def]]
  exact measurable_const.mul ((measurable_const.mul (hphi c.1 0)).add
    (measurable_const.mul (hphi c.2 1)))

private lemma mul_phi_div_ge_sq {β β₀ c c₀ θ : ℝ} (hβ₀ : 0 < β₀) (hc₀ : 0 < c₀)
    (hβ : β₀ / 2 ≤ β) (hc_pos : 0 < c) (hc_hi : c ≤ 2 * c₀)
    (hθ_lo : c₀ / 2 ≤ θ) (hθ_hi : θ ≤ 2 * c₀) :
    (β₀ / (64 * c₀ ^ 2)) * (θ - c) ^ 2 ≤ β * phi (c / θ) := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le (half_pos hc₀) hθ_lo
  have hrat_hi : c / θ ≤ 4 := by rw [div_le_iff₀ hθ_pos]; linarith
  have hphi := phi_ge_mul_sq_sub_one (div_pos hc_pos hθ_pos) (by norm_num : (1 : ℝ) ≤ 4) hrat_hi
  have hsq : ((c / θ) - 1) ^ 2 = (θ - c) ^ 2 / θ ^ 2 := by field_simp [hθ_pos.ne']; ring
  have hθ_sq : θ ^ 2 ≤ 4 * c₀ ^ 2 := by nlinarith [show 0 ≤ 2 * c₀ by positivity]
  have hdiv_ge : (θ - c) ^ 2 / (4 * c₀ ^ 2) ≤ (θ - c) ^ 2 / θ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hθ_pos) hθ_sq
  have hphi' : (1 / (32 * c₀ ^ 2)) * (θ - c) ^ 2 ≤ phi (c / θ) := by
    calc (1 / (32 * c₀ ^ 2)) * (θ - c) ^ 2
        = (1 / (2 * 4)) * ((θ - c) ^ 2 / (4 * c₀ ^ 2)) := by ring
      _ ≤ (1 / (2 * 4)) * ((θ - c) ^ 2 / θ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
      _ = (1 / (2 * 4)) * (c / θ - 1) ^ 2 := by rw [hsq]
      _ ≤ phi (c / θ) := hphi
  calc (β₀ / (64 * c₀ ^ 2)) * (θ - c) ^ 2
      = (β₀ / 2) * ((1 / (32 * c₀ ^ 2)) * (θ - c) ^ 2) := by ring
    _ ≤ β * phi (c / θ) := mul_le_mul hβ hphi' (by positivity) (by linarith)

private lemma tendsto_mul_phi_div_shift {t c_seq : ℕ → ℝ} {c_lim : ℝ} (hc_lim : 0 < c_lim)
    (ht : Tendsto t atTop atTop) (hc : Tendsto c_seq atTop (𝓝 c_lim)) (v : ℝ) :
    Tendsto (fun k ↦ t k * phi (c_seq k / (c_seq k + (Real.sqrt (t k))⁻¹ * v)))
      atTop (𝓝 (v ^ 2 / (2 * c_lim ^ 2))) := by
  have ht_pos : ∀ᶠ k in atTop, 0 < t k := ht (eventually_gt_atTop 0)
  have hsqrt_inv : Tendsto (fun k ↦ (Real.sqrt (t k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
  set d : ℕ → ℝ := fun k ↦ c_seq k + (Real.sqrt (t k))⁻¹ * v
  have hd : Tendsto d atTop (𝓝 c_lim) := by simpa [d] using hc.add (hsqrt_inv.mul_const v)
  have hd_pos : ∀ᶠ k in atTop, 0 < d k := hd (Ioi_mem_nhds hc_lim)
  set u : ℕ → ℝ := fun k ↦ c_seq k / d k
  have hu : Tendsto u atTop (𝓝 1) := by
    rw [show (1 : ℝ) = c_lim / c_lim from (div_self hc_lim.ne').symm]
    exact hc.div hd hc_lim.ne'
  have hu_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ u k :=
    hu (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hu_sub : ∀ {k : ℕ}, 0 < d k → u k - 1 = -((Real.sqrt (t k))⁻¹ * v) / d k := fun {k} hdk ↦ by
    dsimp only [u]; rw [div_sub_one hdk.ne']; dsimp only [d]; ring
  have hquad_lim : Tendsto (fun k ↦ t k * ((u k - 1) ^ 2 / 2)) atTop
      (𝓝 (v ^ 2 / (2 * c_lim ^ 2))) := by
    have hlim0 : Tendsto (fun k ↦ v ^ 2 / (2 * (d k) ^ 2)) atTop
        (𝓝 (v ^ 2 / (2 * c_lim ^ 2))) :=
      tendsto_const_nhds.div ((hd.pow 2).const_mul 2) (by positivity)
    refine hlim0.congr' ((ht_pos.and hd_pos).mono fun k ⟨htk, hdk⟩ ↦ ?_)
    dsimp only
    rw [hu_sub hdk, div_pow, neg_sq, mul_pow, inv_pow, Real.sq_sqrt htk.le]
    field_simp [htk.ne', hdk.ne']
  have hrem_lim : Tendsto (fun k ↦ t k * (phi (u k) - (u k - 1) ^ 2 / 2)) atTop (𝓝 0) := by
    have hupper_lim : Tendsto (fun k ↦ (2 / 3 : ℝ) * |v| ^ 3 / (d k) ^ 3 *
        (Real.sqrt (t k))⁻¹) atTop (𝓝 0) := by
      have hd3 : Tendsto (fun k ↦ (2 / 3 : ℝ) * |v| ^ 3 / (d k) ^ 3) atTop
          (𝓝 ((2 / 3 : ℝ) * |v| ^ 3 / c_lim ^ 3)) :=
        tendsto_const_nhds.div (hd.pow 3) (by positivity)
      simpa using hd3.mul hsqrt_inv
    have hbound : ∀ᶠ k in atTop,
        ‖t k * (phi (u k) - (u k - 1) ^ 2 / 2)‖ ≤
          (2 / 3 : ℝ) * |v| ^ 3 / (d k) ^ 3 * (Real.sqrt (t k))⁻¹ := by
      filter_upwards [ht_pos, hd_pos, hu_half] with k htk hdk huk
      have hphi3 := abs_phi_sub_half_sq_div (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) huk
      have hsub_abs : |u k - 1| = (Real.sqrt (t k))⁻¹ * |v| / d k := by
        rw [hu_sub hdk, abs_div, abs_neg, abs_mul, abs_of_pos hdk,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos htk]
      calc t k * |phi (u k) - (u k - 1) ^ 2 / 2|
          ≤ t k * (|u k - 1| ^ 3 / (3 * (1 / 2))) :=
            mul_le_mul_of_nonneg_left hphi3 htk.le
        _ = (2 / 3 : ℝ) * |v| ^ 3 / (d k) ^ 3 * (Real.sqrt (t k))⁻¹ := by
            rw [hsub_abs, div_pow, mul_pow, pow_succ (Real.sqrt (t k))⁻¹ 2,
              inv_pow, Real.sq_sqrt htk.le]
            field_simp [htk.ne', hdk.ne']
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  have hsum := hrem_lim.add hquad_lim
  rw [zero_add] at hsum
  exact hsum.congr fun k ↦ by dsimp only [u, d]; ring

/-- **Master 3-parameter moving-phase Laplace approximation**: for diverging scale `t_k → +∞`,
positive-limit weights `(α_k, β_k, γ_k) → (α₀, β₀, γ₀)`, minimizers `c_k → c₀` in
`ℝ × (0, ∞)²`, and an `L¹(paramDomain3)` amplitude `g` continuous at `toVec3 c₀`,
`t_k^(3/2) ∫_{paramDomain3} exp(-t_k phase3(α_k, β_k, γ_k, c_k, θ)) g(θ) dθ` converges to
`(2π)^(3/2) det(diag(α₀ / c₀.2.1, β₀ / (2 c₀.2.1²), γ₀ / (2 c₀.2.2²)))^(-1/2) g(toVec3 c₀)`. -/
theorem tendsto_laplace_phase3 {t α β γ : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {α₀ β₀ γ₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hα : Tendsto α atTop (𝓝 α₀)) (hβ : Tendsto β atTop (𝓝 β₀)) (hγ : Tendsto γ atTop (𝓝 γ₀))
    {c : ℕ → ℝ × ℝ × ℝ} {c₀ : ℝ × ℝ × ℝ} (hc1 : 0 < c₀.2.1) (hc2 : 0 < c₀.2.2)
    (hc : Tendsto c atTop (𝓝 c₀)) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_int : IntegrableOn g paramDomain3 volume) (hg_cont : ContinuousAt g (toVec3 c₀)) :
    Tendsto (fun k ↦ t k ^ ((3 : ℝ) / 2) *
        ∫ θ in paramDomain3, Real.exp (-t k * phase3 (α k) (β k) (γ k) (c k) θ) * g θ)
      atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (Matrix.diagonal
          ![α₀ / c₀.2.1, β₀ / (2 * c₀.2.1 ^ 2), γ₀ / (2 * c₀.2.2 ^ 2)]).det ^ (-(1 : ℝ) / 2) *
        g (toVec3 c₀))) := by
  set θ₀ : EuclideanSpace ℝ (Fin 3) := toVec3 c₀
  set r : ℝ := min (c₀.2.1 / 2) (c₀.2.2 / 2)
  have hr : 0 < r := lt_min (half_pos hc1) (half_pos hc2)
  have hball_bounds : ∀ θ ∈ Metric.ball θ₀ r,
      c₀.2.1 / 2 ≤ θ 1 ∧ θ 1 ≤ 2 * c₀.2.1 ∧ c₀.2.2 / 2 ≤ θ 2 ∧ θ 2 ≤ 2 * c₀.2.2 := by
    intro θ hθ
    have hnorm : ‖θ - θ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hθ
    have hsq : (θ 0 - c₀.1) ^ 2 + (θ 1 - c₀.2.1) ^ 2 + (θ 2 - c₀.2.2) ^ 2 < r ^ 2 := by
      have h1 : ‖θ - θ₀‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (θ - θ₀)]) hnorm
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        show ‖(θ - θ₀) 0‖ ^ 2 = (θ 0 - c₀.1) ^ 2 by simp [θ₀, Real.norm_eq_abs],
        show ‖(θ - θ₀) 1‖ ^ 2 = (θ 1 - c₀.2.1) ^ 2 by simp [θ₀, Real.norm_eq_abs],
        show ‖(θ - θ₀) 2‖ ^ 2 = (θ 2 - c₀.2.2) ^ 2 by simp [θ₀, Real.norm_eq_abs]] at h1
    have h1_abs : |θ 1 - c₀.2.1| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp <| by
      rw [sq_abs]; linarith [sq_nonneg (θ 0 - c₀.1), sq_nonneg (θ 2 - c₀.2.2)]
    have h2_abs : |θ 2 - c₀.2.2| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp <| by
      rw [sq_abs]; linarith [sq_nonneg (θ 0 - c₀.1), sq_nonneg (θ 1 - c₀.2.1)]
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1_abs; obtain ⟨h2a, h2b⟩ := abs_le.mp h2_abs
    exact ⟨by linarith [min_le_left (c₀.2.1 / 2) (c₀.2.2 / 2)],
      by linarith [min_le_left (c₀.2.1 / 2) (c₀.2.2 / 2)],
      by linarith [min_le_right (c₀.2.1 / 2) (c₀.2.2 / 2)],
      by linarith [min_le_right (c₀.2.1 / 2) (c₀.2.2 / 2)]⟩
  have hball : Metric.ball θ₀ r ⊆ paramDomain3 := fun θ hθ ↦ by
    obtain ⟨h1l, _, h2l, _⟩ := hball_bounds θ hθ; rw [mem_paramDomain3]
    exact ⟨lt_of_lt_of_le (half_pos hc1) h1l, lt_of_lt_of_le (half_pos hc2) h2l⟩
  set c' : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ toVec3 (c k)
  have hc' : Tendsto c' atTop (𝓝 θ₀) := continuous_toVec3.continuousAt.tendsto.comp hc
  set ψ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun k θ ↦ phase3 (α k) (β k) (γ k) (c k) θ
  have hψ_meas : ∀ k, AEStronglyMeasurable (ψ k) (volume.restrict paramDomain3) :=
    fun k ↦ (measurable_phase3 (α k) (β k) (γ k) (c k)).aestronglyMeasurable
  set H₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![α₀ / c₀.2.1, β₀ / (2 * c₀.2.1 ^ 2), γ₀ / (2 * c₀.2.2 ^ 2)]
  have hH₀ : H₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity
  have hc_21 := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc
  have hc_22 := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hc
  have hc_pos_ev : ∀ᶠ k in atTop, 0 < (c k).2.1 ∧ 0 < (c k).2.2 :=
    (hc_21.eventually (Ioi_mem_nhds hc1)).and (hc_22.eventually (Ioi_mem_nhds hc2))
  have hψ_self_ev : ∀ᶠ k in atTop, ψ k (c' k) = 0 :=
    hc_pos_ev.mono fun k ⟨hk1, hk2⟩ ↦ phase3_self hk1.ne' hk2.ne'
  have h_nonneg : ∀ᶠ k in atTop, ∀ θ ∈ paramDomain3, 0 ≤ ψ k θ - ψ k (c' k) := by
    filter_upwards [hα.eventually (Ici_mem_nhds hα₀), hβ.eventually (Ici_mem_nhds hβ₀),
      hγ.eventually (Ici_mem_nhds hγ₀), hc_pos_ev, hψ_self_ev]
      with k hαk hβk hγk ⟨hk1, hk2⟩ hself θ hθ
    rw [hself, sub_zero]; exact phase3_nonneg hαk hβk hγk hk1 hk2 hθ
  have h_tail : ∃ m₀ > 0, ∀ᶠ k in atTop,
      ∀ θ ∈ paramDomain3 \ Metric.ball θ₀ r, m₀ ≤ ψ k θ - ψ k (c' k) := by
    obtain ⟨m₀, hm₀, htail0⟩ := eventually_tail_phase3 hα₀ hβ₀ hγ₀ hα hβ hγ hc1 hc2 hc hr
    exact ⟨m₀, hm₀, (htail0.and hψ_self_ev).mono fun k ⟨htk, hself⟩ θ hθ ↦ by
      rw [hself, sub_zero]; exact htk θ hθ⟩
  have h_quad : ∃ κ > 0, ∀ᶠ k in atTop,
      ∀ θ ∈ Metric.ball θ₀ r, κ * ‖θ - c' k‖ ^ 2 ≤ ψ k θ - ψ k (c' k) := by
    set a0 := α₀ / (4 * c₀.2.1); set b1 := β₀ / (64 * c₀.2.1 ^ 2); set b2 := γ₀ / (64 * c₀.2.2 ^ 2)
    set κ : ℝ := (1 / 2) * min a0 (min b1 b2)
    refine ⟨κ, by positivity, ?_⟩
    filter_upwards [hα.eventually (Ici_mem_nhds (half_lt_self hα₀)),
      hβ.eventually (Ici_mem_nhds (half_lt_self hβ₀)),
      hγ.eventually (Ici_mem_nhds (half_lt_self hγ₀)),
      hc_21.eventually (Icc_mem_nhds (half_lt_self hc1) (lt_mul_of_one_lt_left hc1 one_lt_two)),
      hc_22.eventually (Icc_mem_nhds (half_lt_self hc2) (lt_mul_of_one_lt_left hc2 one_lt_two)),
      hψ_self_ev] with k hαk hβk hγk ⟨hc1l, hc1u⟩ ⟨hc2l, hc2u⟩ hself θ hθ
    obtain ⟨h1l, h1u, h2l, h2u⟩ := hball_bounds θ hθ
    have hθ1_pos : 0 < θ 1 := lt_of_lt_of_le (half_pos hc1) h1l
    have hq0 : a0 * (θ 0 - (c k).1) ^ 2 ≤ α k * (θ 0 - (c k).1) ^ 2 / θ 1 :=
      calc a0 * (θ 0 - (c k).1) ^ 2 = (α₀ / 2) * (θ 0 - (c k).1) ^ 2 / (2 * c₀.2.1) := by
            dsimp [a0]; ring
        _ ≤ (α₀ / 2) * (θ 0 - (c k).1) ^ 2 / θ 1 :=
            div_le_div_of_nonneg_left (by positivity) hθ1_pos h1u
        _ ≤ α k * (θ 0 - (c k).1) ^ 2 / θ 1 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαk (sq_nonneg _)) hθ1_pos.le
    have hq1 := mul_phi_div_ge_sq hβ₀ hc1 hβk (lt_of_lt_of_le (half_pos hc1) hc1l) hc1u h1l h1u
    have hq2 := mul_phi_div_ge_sq hγ₀ hc2 hγk (lt_of_lt_of_le (half_pos hc2) hc2l) hc2u h2l h2u
    dsimp only [Function.comp_apply] at hq1 hq2
    have hnorm_eq : ‖θ - c' k‖ ^ 2 =
        (θ 0 - (c k).1) ^ 2 + (θ 1 - (c k).2.1) ^ 2 + (θ 2 - (c k).2.2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [c', Real.norm_eq_abs]
    have hκ0 : 2 * κ ≤ a0 := by dsimp [κ]; linarith [min_le_left a0 (min b1 b2)]
    have hκ1 : 2 * κ ≤ b1 := by
      dsimp [κ]; linarith [(min_le_right a0 (min b1 b2)).trans (min_le_left b1 b2)]
    have hκ2 : 2 * κ ≤ b2 := by
      dsimp [κ]; linarith [(min_le_right a0 (min b1 b2)).trans (min_le_right b1 b2)]
    rw [hself, sub_zero, hnorm_eq]; dsimp only [ψ]; rw [phase3_def]
    nlinarith [sq_nonneg (θ 0 - (c k).1), sq_nonneg (θ 1 - (c k).2.1),
      sq_nonneg (θ 2 - (c k).2.2)]
  have h_lim : ∀ u : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun k ↦ t k * (ψ k (c' k + (Real.sqrt (t k))⁻¹ • u) - ψ k (c' k)))
        atTop (𝓝 (⟪u, H₀.toEuclideanLin u⟫ / 2)) := by
    intro u
    have ht_pos : ∀ᶠ k in atTop, 0 < t k := ht.eventually_gt_atTop 0
    have hsqrt_inv : Tendsto (fun k ↦ (Real.sqrt (t k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    have hd1 : Tendsto (fun k ↦ (c k).2.1 + (Real.sqrt (t k))⁻¹ * u 1) atTop (𝓝 c₀.2.1) := by
      simpa using hc_21.add (hsqrt_inv.mul_const (u 1))
    have hl0 := (hα.mul_const ((u 0) ^ 2)).div hd1 hc1.ne'
    have hl1 := hβ.mul (tendsto_mul_phi_div_shift hc1 ht hc_21 (u 1))
    have hl2 := hγ.mul (tendsto_mul_phi_div_shift hc2 ht hc_22 (u 2))
    have hinner : ⟪u, H₀.toEuclideanLin u⟫ / 2 = (1 / 2 : ℝ) * (α₀ * (u 0) ^ 2 / c₀.2.1 +
        β₀ * ((u 1) ^ 2 / (2 * c₀.2.1 ^ 2)) + γ₀ * ((u 2) ^ 2 / (2 * c₀.2.2 ^ 2))) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [H₀, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; ring
    rw [hinner]
    refine (((hl0.add hl1).add hl2).const_mul (1 / 2 : ℝ)).congr'
      ((ht_pos.and hψ_self_ev).mono fun k ⟨htk, hself⟩ ↦ ?_)
    dsimp only; rw [hself, sub_zero]; dsimp only [ψ, c']; rw [phase3_def]
    simp only [Function.comp_apply, Pi.div_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toVec3_apply_zero, toVec3_apply_one, toVec3_apply_two, add_sub_cancel_left]
    have hsq0 : (u 0) ^ 2 = t k * (((Real.sqrt (t k))⁻¹ * u 0) ^ 2) := by
      rw [mul_pow, inv_pow, Real.sq_sqrt htk.le, ← mul_assoc, mul_inv_cancel₀ htk.ne', one_mul]
    conv_lhs => rw [hsq0]
    ring
  have hlap := tendsto_rpow_mul_exp_mul_setIntegral_laplace measurableSet_paramDomain3 hr hball
    hc' ht hψ_meas hg_int hg_cont hH₀ h_nonneg h_tail h_quad h_lim
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hlap
  exact hlap.congr' (hψ_self_ev.mono fun k hself ↦ by simp [hself, ψ])

/-- **Master 2-parameter moving-phase Laplace approximation**: for diverging scale `t_k → +∞`,
positive-limit weights `(β_k, γ_k) → (β₀, γ₀)`, minimizers `c_k → c₀` in `(0, ∞)²`, and an
`L¹(paramDomain2)` amplitude `g` continuous at `toVec2 c₀`,
`t_k ∫_{paramDomain2} exp(-t_k phase2(β_k, γ_k, c_k, θ)) g(θ) dθ` converges to
`(2π) det(diag(β₀ / (2 c₀.1²), γ₀ / (2 c₀.2²)))^(-1/2) g(toVec2 c₀)`. -/
theorem tendsto_laplace_phase2 {t β γ : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {β₀ γ₀ : ℝ} (hβ₀ : 0 < β₀) (hγ₀ : 0 < γ₀)
    (hβ : Tendsto β atTop (𝓝 β₀)) (hγ : Tendsto γ atTop (𝓝 γ₀))
    {c : ℕ → ℝ × ℝ} {c₀ : ℝ × ℝ} (hc1 : 0 < c₀.1) (hc2 : 0 < c₀.2) (hc : Tendsto c atTop (𝓝 c₀))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_int : IntegrableOn g paramDomain2 volume) (hg_cont : ContinuousAt g (toVec2 c₀)) :
    Tendsto (fun k ↦ t k *
        ∫ θ in paramDomain2, Real.exp (-t k * phase2 (β k) (γ k) (c k) θ) * g θ)
      atTop (𝓝 ((2 * Real.pi) *
        (Matrix.diagonal ![β₀ / (2 * c₀.1 ^ 2), γ₀ / (2 * c₀.2 ^ 2)]).det ^ (-(1 : ℝ) / 2) *
        g (toVec2 c₀))) := by
  set θ₀ : EuclideanSpace ℝ (Fin 2) := toVec2 c₀
  set r : ℝ := min (c₀.1 / 2) (c₀.2 / 2)
  have hr : 0 < r := lt_min (half_pos hc1) (half_pos hc2)
  have hball_bounds : ∀ θ ∈ Metric.ball θ₀ r,
      c₀.1 / 2 ≤ θ 0 ∧ θ 0 ≤ 2 * c₀.1 ∧ c₀.2 / 2 ≤ θ 1 ∧ θ 1 ≤ 2 * c₀.2 := by
    intro θ hθ
    have hnorm : ‖θ - θ₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hθ
    have hsq : (θ 0 - c₀.1) ^ 2 + (θ 1 - c₀.2) ^ 2 < r ^ 2 := by
      have h1 : ‖θ - θ₀‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (θ - θ₀)]) hnorm
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        show ‖(θ - θ₀) 0‖ ^ 2 = (θ 0 - c₀.1) ^ 2 by simp [θ₀, Real.norm_eq_abs],
        show ‖(θ - θ₀) 1‖ ^ 2 = (θ 1 - c₀.2) ^ 2 by simp [θ₀, Real.norm_eq_abs]] at h1
    have h0_abs : |θ 0 - c₀.1| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp <| by
      rw [sq_abs]; linarith [sq_nonneg (θ 1 - c₀.2)]
    have h1_abs : |θ 1 - c₀.2| ≤ r := (sq_le_sq₀ (abs_nonneg _) hr.le).mp <| by
      rw [sq_abs]; linarith [sq_nonneg (θ 0 - c₀.1)]
    obtain ⟨h0a, h0b⟩ := abs_le.mp h0_abs; obtain ⟨h1a, h1b⟩ := abs_le.mp h1_abs
    exact ⟨by linarith [min_le_left (c₀.1 / 2) (c₀.2 / 2)],
      by linarith [min_le_left (c₀.1 / 2) (c₀.2 / 2)],
      by linarith [min_le_right (c₀.1 / 2) (c₀.2 / 2)],
      by linarith [min_le_right (c₀.1 / 2) (c₀.2 / 2)]⟩
  have hball : Metric.ball θ₀ r ⊆ paramDomain2 := fun θ hθ ↦ by
    obtain ⟨h0l, _, h1l, _⟩ := hball_bounds θ hθ; rw [mem_paramDomain2]
    exact ⟨lt_of_lt_of_le (half_pos hc1) h0l, lt_of_lt_of_le (half_pos hc2) h1l⟩
  set c' : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ toVec2 (c k)
  have hc' : Tendsto c' atTop (𝓝 θ₀) := continuous_toVec2.continuousAt.tendsto.comp hc
  set ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k θ ↦ phase2 (β k) (γ k) (c k) θ
  have hψ_meas : ∀ k, AEStronglyMeasurable (ψ k) (volume.restrict paramDomain2) :=
    fun k ↦ (measurable_phase2 (β k) (γ k) (c k)).aestronglyMeasurable
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![β₀ / (2 * c₀.1 ^ 2), γ₀ / (2 * c₀.2 ^ 2)]
  have hH₀ : H₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> positivity
  have hc_1 := continuous_fst.continuousAt.tendsto.comp hc
  have hc_2 := continuous_snd.continuousAt.tendsto.comp hc
  have hc_pos_ev : ∀ᶠ k in atTop, 0 < (c k).1 ∧ 0 < (c k).2 :=
    (hc_1.eventually (Ioi_mem_nhds hc1)).and (hc_2.eventually (Ioi_mem_nhds hc2))
  have hψ_self_ev : ∀ᶠ k in atTop, ψ k (c' k) = 0 :=
    hc_pos_ev.mono fun k ⟨hk1, hk2⟩ ↦ phase2_self hk1.ne' hk2.ne'
  have h_nonneg : ∀ᶠ k in atTop, ∀ θ ∈ paramDomain2, 0 ≤ ψ k θ - ψ k (c' k) := by
    filter_upwards [hβ.eventually (Ici_mem_nhds hβ₀), hγ.eventually (Ici_mem_nhds hγ₀),
      hc_pos_ev, hψ_self_ev] with k hβk hγk ⟨hk1, hk2⟩ hself θ hθ
    rw [hself, sub_zero]; exact phase2_nonneg hβk hγk hk1 hk2 hθ
  have h_tail : ∃ m₀ > 0, ∀ᶠ k in atTop,
      ∀ θ ∈ paramDomain2 \ Metric.ball θ₀ r, m₀ ≤ ψ k θ - ψ k (c' k) := by
    obtain ⟨m₀, hm₀, htail0⟩ := eventually_tail_phase2 hβ₀ hγ₀ hβ hγ hc1 hc2 hc hr
    exact ⟨m₀, hm₀, (htail0.and hψ_self_ev).mono fun k ⟨htk, hself⟩ θ hθ ↦ by
      rw [hself, sub_zero]; exact htk θ hθ⟩
  have h_quad : ∃ κ > 0, ∀ᶠ k in atTop,
      ∀ θ ∈ Metric.ball θ₀ r, κ * ‖θ - c' k‖ ^ 2 ≤ ψ k θ - ψ k (c' k) := by
    set κ : ℝ := (1 / 2) * min (β₀ / (64 * c₀.1 ^ 2)) (γ₀ / (64 * c₀.2 ^ 2))
    refine ⟨κ, by positivity, ?_⟩
    filter_upwards [hβ.eventually (Ici_mem_nhds (half_lt_self hβ₀)),
      hγ.eventually (Ici_mem_nhds (half_lt_self hγ₀)),
      hc_1.eventually (Icc_mem_nhds (half_lt_self hc1) (lt_mul_of_one_lt_left hc1 one_lt_two)),
      hc_2.eventually (Icc_mem_nhds (half_lt_self hc2) (lt_mul_of_one_lt_left hc2 one_lt_two)),
      hψ_self_ev] with k hβk hγk ⟨hc1l, hc1u⟩ ⟨hc2l, hc2u⟩ hself θ hθ
    obtain ⟨h0l, h0u, h1l, h1u⟩ := hball_bounds θ hθ
    have hq0 := mul_phi_div_ge_sq hβ₀ hc1 hβk (lt_of_lt_of_le (half_pos hc1) hc1l) hc1u h0l h0u
    have hq1 := mul_phi_div_ge_sq hγ₀ hc2 hγk (lt_of_lt_of_le (half_pos hc2) hc2l) hc2u h1l h1u
    dsimp only [Function.comp_apply] at hq0 hq1
    have hnorm_eq : ‖θ - c' k‖ ^ 2 = (θ 0 - (c k).1) ^ 2 + (θ 1 - (c k).2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c', Real.norm_eq_abs]
    have hκ0 : 2 * κ ≤ β₀ / (64 * c₀.1 ^ 2) := by
      dsimp [κ]; linarith [min_le_left (β₀ / (64 * c₀.1 ^ 2)) (γ₀ / (64 * c₀.2 ^ 2))]
    have hκ1 : 2 * κ ≤ γ₀ / (64 * c₀.2 ^ 2) := by
      dsimp [κ]; linarith [min_le_right (β₀ / (64 * c₀.1 ^ 2)) (γ₀ / (64 * c₀.2 ^ 2))]
    rw [hself, sub_zero, hnorm_eq]; dsimp only [ψ]; rw [phase2_def]
    nlinarith [sq_nonneg (θ 0 - (c k).1), sq_nonneg (θ 1 - (c k).2)]
  have h_lim : ∀ u : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun k ↦ t k * (ψ k (c' k + (Real.sqrt (t k))⁻¹ • u) - ψ k (c' k)))
        atTop (𝓝 (⟪u, H₀.toEuclideanLin u⟫ / 2)) := by
    intro u
    have hl0 := hβ.mul (tendsto_mul_phi_div_shift hc1 ht hc_1 (u 0))
    have hl1 := hγ.mul (tendsto_mul_phi_div_shift hc2 ht hc_2 (u 1))
    have hinner : ⟪u, H₀.toEuclideanLin u⟫ / 2 =
        (1 / 2 : ℝ) * (β₀ * ((u 0) ^ 2 / (2 * c₀.1 ^ 2)) + γ₀ * ((u 1) ^ 2 / (2 * c₀.2 ^ 2))) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [H₀, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; ring
    rw [hinner]
    refine ((hl0.add hl1).const_mul (1 / 2 : ℝ)).congr' (hψ_self_ev.mono fun k hself ↦ ?_)
    dsimp only; rw [hself, sub_zero]; dsimp only [ψ, c']; rw [phase2_def]
    simp only [Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      toVec2_apply_zero, toVec2_apply_one]
    ring
  have hlap := tendsto_rpow_mul_exp_mul_setIntegral_laplace measurableSet_paramDomain2 hr hball
    hc' ht hψ_meas hg_int hg_cont hH₀ h_nonneg h_tail h_quad h_lim
  simp only [Fintype.card_fin, Nat.cast_ofNat, div_self (two_ne_zero' ℝ), Real.rpow_one] at hlap
  exact hlap.congr' (hψ_self_ev.mono fun k hself ↦ by simp [hself, ψ])

/-! ### 4. Observational and Mixed MLE Limit Points -/

/-- Almost-sure limit of `obsMLE1` under generating model `(S, w, τ₁Sq, τ₂Sq)`. -/
@[expose]
def obsMLE1Lim (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) : ℝ × ℝ × ℝ :=
  match S with
  | .S1 => (w, τ₁Sq, τ₂Sq)
  | .S2 => gammaInv (w, τ₁Sq, τ₂Sq)
  | .S3 => (0, τ₁Sq, τ₂Sq)

/-- Almost-sure limit of `obsMLE2` under generating model `(S, w, τ₁Sq, τ₂Sq)`. -/
@[expose]
def obsMLE2Lim (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) : ℝ × ℝ × ℝ :=
  match S with
  | .S1 => gamma (w, τ₁Sq, τ₂Sq)
  | .S2 => (w, τ₁Sq, τ₂Sq)
  | .S3 => (0, τ₁Sq, τ₂Sq)

/-- Almost-sure limit of `obsMLE3` under generating model `(S, w, τ₁Sq, τ₂Sq)`. -/
@[expose]
def obsMLE3Lim (S : CausalStructure) (w τ₁Sq τ₂Sq : ℝ) : ℝ × ℝ :=
  (obsCov S w τ₁Sq τ₂Sq 0 0, obsCov S w τ₁Sq τ₂Sq 1 1)

/-- Almost-sure limit of `mixMLE1` under `(S, w, τ₁Sq, τ₂Sq)` with ratio `η` and target `y`. -/
@[expose]
def mixMLE1Lim (S : CausalStructure) (w τ₁Sq τ₂Sq η y : ℝ) : ℝ × ℝ × ℝ :=
  match S with
  | .S1 => (w, τ₁Sq, τ₂Sq)
  | .S2 =>
      let s2 := η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2
      (η * w * τ₁Sq / s2,
        (η * τ₁Sq * τ₂Sq + η * (1 - η) * w ^ 2 * τ₁Sq ^ 2 + (1 - η) * y ^ 2 * τ₁Sq) / s2,
        w ^ 2 * τ₁Sq + τ₂Sq)
  | .S3 => (0, τ₁Sq, τ₂Sq)

/-- Almost-sure limit of `mixMLE2` under `(S, w, τ₁Sq, τ₂Sq)` with ratio `η` and target `y`. -/
@[expose]
def mixMLE2Lim (S : CausalStructure) (w τ₁Sq τ₂Sq η y : ℝ) : ℝ × ℝ × ℝ :=
  match S with
  | .S1 =>
      (w * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq),
        η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq),
        τ₁Sq * τ₂Sq / (w ^ 2 * τ₂Sq + τ₁Sq))
  | .S2 => (w, τ₁Sq, τ₂Sq)
  | .S3 => (0, τ₁Sq, τ₂Sq)

/-- Almost-sure limit of `mixMLE3` under `(S, w, τ₁Sq, τ₂Sq)` with ratio `η` and target `y`. -/
@[expose]
def mixMLE3Lim (S : CausalStructure) (w τ₁Sq τ₂Sq η y : ℝ) : ℝ × ℝ :=
  match S with
  | .S1 => (η * (w ^ 2 * τ₂Sq + τ₁Sq) + (1 - η) * (w ^ 2 * y ^ 2 + τ₁Sq), τ₂Sq)
  | .S2 => (τ₁Sq, w ^ 2 * τ₁Sq + τ₂Sq)
  | .S3 => (τ₁Sq, τ₂Sq)

private lemma obsCov_diag_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    0 < obsCov S w τ₁Sq τ₂Sq 0 0 ∧ 0 < obsCov S w τ₁Sq τ₂Sq 1 1 := by
  rcases S with _ | _ | _ <;>
    simp only [obsCov_S1, obsCov_S2, obsCov_S3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] <;>
    exact ⟨by positivity, by positivity⟩

/-- Variance coordinates of `obsMLE1Lim` are strictly positive. -/
theorem obsMLE1Lim_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    0 < (obsMLE1Lim S w τ₁Sq τ₂Sq).2.1 ∧ 0 < (obsMLE1Lim S w τ₁Sq τ₂Sq).2.2 :=
  match S with | .S1 => ⟨hτ₁, hτ₂⟩ | .S2 => gammaInv_pos hτ₁ hτ₂ | .S3 => ⟨hτ₁, hτ₂⟩

/-- Variance coordinates of `obsMLE2Lim` are strictly positive. -/
theorem obsMLE2Lim_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    0 < (obsMLE2Lim S w τ₁Sq τ₂Sq).2.1 ∧ 0 < (obsMLE2Lim S w τ₁Sq τ₂Sq).2.2 :=
  match S with | .S1 => gamma_pos hτ₁ hτ₂ | .S2 => ⟨hτ₁, hτ₂⟩ | .S3 => ⟨hτ₁, hτ₂⟩

/-- Both coordinates of `obsMLE3Lim` are strictly positive. -/
theorem obsMLE3Lim_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    0 < (obsMLE3Lim S w τ₁Sq τ₂Sq).1 ∧ 0 < (obsMLE3Lim S w τ₁Sq τ₂Sq).2 :=
  obsCov_diag_pos S w hτ₁ hτ₂

/-- Variance coordinates of `mixMLE1Lim` are strictly positive for `0 < η ≤ 1`. -/
theorem mixMLE1Lim_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (y : ℝ) :
    0 < (mixMLE1Lim S w τ₁Sq τ₂Sq η y).2.1 ∧ 0 < (mixMLE1Lim S w τ₁Sq τ₂Sq η y).2.2 := by
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  cases S <;> dsimp [mixMLE1Lim] <;> exact ⟨by positivity, by positivity⟩

/-- Variance coordinates of `mixMLE2Lim` are strictly positive for `0 < η ≤ 1`. -/
theorem mixMLE2Lim_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (y : ℝ) :
    0 < (mixMLE2Lim S w τ₁Sq τ₂Sq η y).2.1 ∧ 0 < (mixMLE2Lim S w τ₁Sq τ₂Sq η y).2.2 := by
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  cases S <;> dsimp [mixMLE2Lim] <;> exact ⟨by positivity, by positivity⟩

/-- Both coordinates of `mixMLE3Lim` are strictly positive for `0 < η ≤ 1`. -/
theorem mixMLE3Lim_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) (y : ℝ) :
    0 < (mixMLE3Lim S w τ₁Sq τ₂Sq η y).1 ∧ 0 < (mixMLE3Lim S w τ₁Sq τ₂Sq η y).2 := by
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  cases S <;> dsimp [mixMLE3Lim] <;> exact ⟨by positivity, by positivity⟩

/-! ### 5. Observational Marginal-Likelihood Laplace Asymptotics -/

private lemma eventually_pos_of_tendsto_mul {a f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (ha : ∀ᶠ k in atTop, 0 < a k) (hlim : Tendsto (fun k ↦ a k * f k) atTop (𝓝 L)) :
    ∀ᶠ k in atTop, 0 < f k := by
  filter_upwards [ha, hlim (Ioi_mem_nhds hL)] with k hak hfk
  change 0 < a k * f k at hfk; nlinarith

private lemma eventually_pos_laplace3 {t f : ℕ → ℝ} {d p : ℝ}
    (ht : Tendsto t atTop atTop) (hd : 0 < d) (hp : 0 < p) (g : ℕ → ℝ)
    (hlim : Tendsto (fun k ↦ t k ^ ((3 : ℝ) / 2) * Real.exp (g k) * f k) atTop
      (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) * p))) :
    ∀ᶠ k in atTop, 0 < f k := by
  have hL : 0 < (2 * Real.pi) ^ ((3 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) * p :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hd _)) hp
  exact eventually_pos_of_tendsto_mul hL ((ht.eventually_gt_atTop 0).mono fun _ hk ↦
    mul_pos (Real.rpow_pos_of_pos hk _) (Real.exp_pos _)) hlim

private lemma eventually_pos_laplace2 {t f : ℕ → ℝ} {d p : ℝ}
    (ht : Tendsto t atTop atTop) (hd : 0 < d) (hp : 0 < p) (g : ℕ → ℝ)
    (hlim : Tendsto (fun k ↦ t k * Real.exp (g k) * f k) atTop
      (𝓝 ((2 * Real.pi) * d ^ (-(1 : ℝ) / 2) * p))) :
    ∀ᶠ k in atTop, 0 < f k := by
  have hL : 0 < (2 * Real.pi) * d ^ (-(1 : ℝ) / 2) * p :=
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hd _)) hp
  exact eventually_pos_of_tendsto_mul hL ((ht.eventually_gt_atTop 0).mono fun _ hk ↦
    mul_pos hk (Real.exp_pos _)) hlim

/-- **Observational Laplace asymptotic under `S1`** (Eq. (30), `uai2026-template.tex:765`):
`n^(3/2) exp(-ℓ_n(θ̂¹ | S1)) f(D_obs | S1)` converges almost surely to
`(2π)^(3/2) det(I₁(c₀))^(-1/2) π(c₀ | S1)` at `c₀ = obsMLE1Lim S w τ₁Sq τ₂Sq`. -/
theorem ae_tendsto_obsMarginalLik_laplace_S1 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S1) (obsMLE1Lim S w τ₁Sq τ₂Sq)) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n) *
          obsMarginalLik prior12 prior3 x n .S1)
        atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (fisherObs1 (obsMLE1Lim S w τ₁Sq τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
          prior12 .S1 (obsMLE1Lim S w τ₁Sq τ₂Sq))) := by
  set c₀ := obsMLE1Lim S w τ₁Sq τ₂Sq
  obtain ⟨hc1, hc2⟩ := obsMLE1Lim_pos S w hτ₁ hτ₂
  filter_upwards [ae_tendsto_obsMLE1 S w hτ₁ hτ₂, ae_det_pos_obsSuffStats S w hτ₁ hτ₂]
    with x hmle hdet
  have hmle' : Tendsto (obsMLE1 x) atTop (𝓝 c₀) := hmle
  have h22 := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hmle'
  have hlap := tendsto_laplace_phase3 tendsto_natCast_atTop_atTop hc2 one_pos one_pos
    h22 tendsto_const_nhds tendsto_const_nhds hc1 hc2 hmle'
    (integrableOn_paramDomain3_of_prod h_int) (continuousAt_paramDomain3_of_prod h_cont)
  have hval : (toVec3 c₀ 0, toVec3 c₀ 1, toVec3 c₀ 2) = c₀ := by rcases c₀ with ⟨a, b, d⟩; simp
  rw [← fisherObs1_def, hval] at hlap
  refine hlap.congr' (((eventually_gt_atTop 0).and hdet).mono fun n ⟨hn0, hdn⟩ ↦ ?_)
  dsimp only; rw [mul_assoc]; congr 1; rw [obsMarginalLik_S1_eq_exp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ ?_
  obtain ⟨hθ1, hθ2⟩ := (mem_paramDomain3 θ).mp hθ
  have hsub := obsLogLik_S1_sub_MLE_eq hθ1 hθ2 hn0 hdn (w := θ 0); rw [toVec3_coords] at hsub
  have hexp : -obsLogLik .S1 (obsMLE1 x n).1 (obsMLE1 x n).2.1 (obsMLE1 x n).2.2 x n +
      obsLogLik .S1 (θ 0) (θ 1) (θ 2) x n =
      -(n : ℝ) * phase3 (obsMLE1 x n).2.2 1 1 (obsMLE1 x n) θ := by
    rw [← hsub]; field_simp [(Nat.cast_pos.mpr hn0).ne']; ring
  rw [← mul_assoc, ← Real.exp_add, hexp]; rfl

/-- **Observational Laplace asymptotic under `S2`** (Eq. (30), `uai2026-template.tex:765`):
`n^(3/2) exp(-ℓ_n(θ̂² | S2)) f(D_obs | S2)` converges almost surely to
`(2π)^(3/2) det(I₂(c₀))^(-1/2) π(c₀ | S2)` at `c₀ = obsMLE2Lim S w τ₁Sq τ₂Sq`. -/
theorem ae_tendsto_obsMarginalLik_laplace_S2 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S2) (obsMLE2Lim S w τ₁Sq τ₂Sq)) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (-obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n) *
          obsMarginalLik prior12 prior3 x n .S2)
        atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (fisherObs2 (obsMLE2Lim S w τ₁Sq τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
          prior12 .S2 (obsMLE2Lim S w τ₁Sq τ₂Sq))) := by
  set c₀ := obsMLE2Lim S w τ₁Sq τ₂Sq
  obtain ⟨hc1, hc2⟩ := obsMLE2Lim_pos S w hτ₁ hτ₂
  let c₀' : ℝ × ℝ × ℝ := (c₀.1, c₀.2.2, c₀.2.1)
  filter_upwards [ae_tendsto_obsMLE2 S w hτ₁ hτ₂, ae_det_pos_obsSuffStats S w hτ₁ hτ₂]
    with x hmle hdet
  have hmle' : Tendsto (obsMLE2 x) atTop (𝓝 c₀) := hmle
  let c : ℕ → ℝ × ℝ × ℝ := fun n ↦ ((obsMLE2 x n).1, (obsMLE2 x n).2.2, (obsMLE2 x n).2.1)
  have hc : Tendsto c atTop (𝓝 c₀') := tendsto_swap23 hmle'
  have h21 := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hmle'
  have hlap := tendsto_laplace_phase3 tendsto_natCast_atTop_atTop hc1 one_pos one_pos
    h21 tendsto_const_nhds tendsto_const_nhds (c₀ := c₀') hc2 hc1 hc
    (integrableOn_paramDomain3_swap12_of_prod h_int)
    (continuousAt_paramDomain3_swap12_of_prod h_cont)
  have hdet_eq : (Matrix.diagonal
      ![c₀.2.1 / c₀'.2.1, 1 / (2 * c₀'.2.1 ^ 2), 1 / (2 * c₀'.2.2 ^ 2)]).det =
      (fisherObs2 c₀).det := by
    rw [fisherObs2_def, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_three,
      Fin.prod_univ_three]; dsimp [c₀']; ring
  have hval : (toVec3 c₀' 0, toVec3 c₀' 2, toVec3 c₀' 1) = c₀ := by
    rcases c₀ with ⟨a, b, d⟩; simp [c₀']
  rw [hdet_eq, hval] at hlap
  refine hlap.congr' (((eventually_gt_atTop 0).and hdet).mono fun n ⟨hn0, hdn⟩ ↦ ?_)
  dsimp only; rw [mul_assoc]; congr 1
  rw [obsMarginalLik_S2_eq_exp, ← integral_const_mul, ← setIntegral_paramDomain3_swap12]
  refine setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ ?_
  obtain ⟨hθ1, hθ2⟩ := (mem_paramDomain3 θ).mp hθ
  have hsub := obsLogLik_S2_sub_MLE_eq hθ1 hθ2 hn0 hdn (w := θ 0); rw [toVec3_coords] at hsub
  have hexp : -obsLogLik .S2 (obsMLE2 x n).1 (obsMLE2 x n).2.1 (obsMLE2 x n).2.2 x n +
      obsLogLik .S2 (θ 0) (θ 1) (θ 2) x n =
      -(n : ℝ) * phase3 (obsMLE2 x n).2.1 1 1 (c n) (swap12Vec3 θ) := by
    dsimp only [c]; rw [← hsub]; field_simp [(Nat.cast_pos.mpr hn0).ne']; ring
  simp only [swap12Vec3_apply_zero, swap12Vec3_apply_one, swap12Vec3_apply_two]
  rw [← mul_assoc, ← Real.exp_add, hexp]; rfl

/-- **Observational Laplace asymptotic under `S3`** (Eq. (30), `uai2026-template.tex:765`):
`n exp(-ℓ_n(θ̂³ | S3)) f(D_obs | S3)` converges almost surely to
`(2π) det(I₃(c₀))^(-1/2) π(c₀ | S3)` at `c₀ = obsMLE3Lim S w τ₁Sq τ₂Sq`. -/
theorem ae_tendsto_obsMarginalLik_laplace_S3 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn prior3 paramDomain2Prod volume)
    (h_cont : ContinuousAt prior3 (obsMLE3Lim S w τ₁Sq τ₂Sq)) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq,
      Tendsto (fun n : ℕ ↦ (n : ℝ) *
          Real.exp (-obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n) *
          obsMarginalLik prior12 prior3 x n .S3)
        atTop (𝓝 ((2 * Real.pi) * (fisherObs3 (obsMLE3Lim S w τ₁Sq τ₂Sq)).det ^ (-(1 : ℝ) / 2) *
          prior3 (obsMLE3Lim S w τ₁Sq τ₂Sq))) := by
  set c₀ := obsMLE3Lim S w τ₁Sq τ₂Sq
  obtain ⟨hc1, hc2⟩ := obsMLE3Lim_pos S w hτ₁ hτ₂
  filter_upwards [ae_tendsto_obsMLE3 S w hτ₁ hτ₂, ae_det_pos_obsSuffStats S w hτ₁ hτ₂]
    with x hmle hdet
  have hlap := tendsto_laplace_phase2 tendsto_natCast_atTop_atTop one_pos one_pos
    tendsto_const_nhds tendsto_const_nhds hc1 hc2 hmle
    (integrableOn_paramDomain2_of_prod h_int) (continuousAt_paramDomain2_of_prod h_cont)
  have hval : (toVec2 c₀ 0, toVec2 c₀ 1) = c₀ := by rcases c₀ with ⟨a, b⟩; simp
  rw [← fisherObs3_def, hval] at hlap
  refine hlap.congr' (((eventually_gt_atTop 0).and hdet).mono fun n ⟨hn0, hdn⟩ ↦ ?_)
  dsimp only; rw [mul_assoc]; congr 1; rw [obsMarginalLik_S3_eq_exp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_paramDomain2 fun θ hθ ↦ ?_
  obtain ⟨hθ0, hθ1⟩ := (mem_paramDomain2 θ).mp hθ
  have hsub := obsLogLik_S3_sub_MLE_eq hθ0 hθ1 hn0 hdn (w := 0); rw [toVec2_coords] at hsub
  have hexp : -obsLogLik .S3 0 (obsMLE3 x n).1 (obsMLE3 x n).2 x n +
      obsLogLik .S3 0 (θ 0) (θ 1) x n = -(n : ℝ) * phase2 1 1 (obsMLE3 x n) θ := by
    rw [← hsub]; field_simp [(Nat.cast_pos.mpr hn0).ne']; ring
  rw [← mul_assoc, ← Real.exp_add, hexp]

/-- Almost-sure eventual positivity of `obsMarginalLik ... .S1` when `0 < prior12 .S1 c₀`. -/
theorem ae_eventually_obsMarginalLik_S1_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S1) (obsMLE1Lim S w τ₁Sq τ₂Sq))
    (h_pos : 0 < prior12 .S1 (obsMLE1Lim S w τ₁Sq τ₂Sq)) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      0 < obsMarginalLik prior12 prior3 x n .S1 := by
  obtain ⟨hc1, hc2⟩ := obsMLE1Lim_pos S w hτ₁ hτ₂
  exact (ae_tendsto_obsMarginalLik_laplace_S1 S w hτ₁ hτ₂ prior12 prior3 h_int h_cont).mono
    fun _ hlim ↦ eventually_pos_laplace3 tendsto_natCast_atTop_atTop
      (fisherObs1_posDef hc1 hc2).det_pos h_pos _ hlim

/-- Almost-sure eventual positivity of `obsMarginalLik ... .S2` when `0 < prior12 .S2 c₀`. -/
theorem ae_eventually_obsMarginalLik_S2_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S2) (obsMLE2Lim S w τ₁Sq τ₂Sq))
    (h_pos : 0 < prior12 .S2 (obsMLE2Lim S w τ₁Sq τ₂Sq)) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      0 < obsMarginalLik prior12 prior3 x n .S2 := by
  obtain ⟨hc1, hc2⟩ := obsMLE2Lim_pos S w hτ₁ hτ₂
  exact (ae_tendsto_obsMarginalLik_laplace_S2 S w hτ₁ hτ₂ prior12 prior3 h_int h_cont).mono
    fun _ hlim ↦ eventually_pos_laplace3 tendsto_natCast_atTop_atTop
      (fisherObs2_posDef hc1 hc2).det_pos h_pos _ hlim

/-- Almost-sure eventual positivity of `obsMarginalLik ... .S3` when `0 < prior3 c₀`. -/
theorem ae_eventually_obsMarginalLik_S3_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn prior3 paramDomain2Prod volume)
    (h_cont : ContinuousAt prior3 (obsMLE3Lim S w τ₁Sq τ₂Sq))
    (h_pos : 0 < prior3 (obsMLE3Lim S w τ₁Sq τ₂Sq)) :
    ∀ᵐ x ∂obsProductLaw S w τ₁Sq τ₂Sq, ∀ᶠ n : ℕ in atTop,
      0 < obsMarginalLik prior12 prior3 x n .S3 := by
  obtain ⟨hc1, hc2⟩ := obsMLE3Lim_pos S w hτ₁ hτ₂
  exact (ae_tendsto_obsMarginalLik_laplace_S3 S w hτ₁ hτ₂ prior12 prior3 h_int h_cont).mono
    fun _ hlim ↦ eventually_pos_laplace2 tendsto_natCast_atTop_atTop
      (fisherObs3_posDef hc1 hc2).det_pos h_pos _ hlim

/-! ### 6. Mixed Marginal-Likelihood Laplace Asymptotics -/

private lemma ae_det_pos_mixSuffStats (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y, ∀ᶠ k : ℕ in atTop,
      0 < suffS1X ω.1 (n k) * suffS2X ω.1 (n k) - (suffS12X ω.1 (n k)) ^ 2 := by
  rw [mixProductLaw_def]
  have hobs := (measurePreserving_fst (μ := obsProductLaw S w τ₁Sq τ₂Sq)
    (ν := intProductLaw S w τ₁Sq y)).quasiMeasurePreserving.ae
      (ae_det_pos_obsSuffStats S w hτ₁ hτ₂)
  exact hobs.mono fun ω hω ↦ hn.eventually hω

private lemma tendsto_add_natCast_atTop {n : ℕ → ℕ} (m : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ (n k : ℝ) + m k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right (Nat.cast_nonneg (m k)))
    (tendsto_natCast_atTop_atTop.comp hn)

/-- **Mixed Laplace asymptotic under `S1`** (Eq. (44), `uai2026-template.tex:920`):
`(n_k + m_k)^(3/2) exp(-ℓ_{n_k, m_k}(θ̂¹ | S1)) f(D_mix | S1)` converges almost surely to
`(2π)^(3/2) det(fisherMix1 η y c₀)^(-1/2) π(c₀ | S1)` at `c₀ = mixMLE1Lim S w τ₁Sq τ₂Sq η y`. -/
theorem ae_tendsto_mixMarginalLik_laplace_S1 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S1) (mixMLE1Lim S w τ₁Sq τ₂Sq η y)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k : ℕ ↦ ((n k : ℝ) + m k) ^ ((3 : ℝ) / 2) *
          Real.exp (-mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
            (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
            y ω.1 (n k) ω.2 (m k)) *
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1)
        atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (fisherMix1 η y (mixMLE1Lim S w τ₁Sq τ₂Sq η y)).det ^ (-(1 : ℝ) / 2) *
          prior12 .S1 (mixMLE1Lim S w τ₁Sq τ₂Sq η y))) := by
  set c₀ := mixMLE1Lim S w τ₁Sq τ₂Sq η y
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  obtain ⟨hc1, hc2⟩ := mixMLE1Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  have hc₀_22 : c₀.2.2 = obsCov S w τ₁Sq τ₂Sq 1 1 := by
    rcases S with _ | _ | _ <;> simp [c₀, mixMLE1Lim, obsCov_S1, obsCov_S2, obsCov_S3]
  have hα₀ : 0 < η * c₀.2.2 + (1 - η) * y ^ 2 := by positivity
  have ht := tendsto_add_natCast_atTop m hn
  filter_upwards [ae_tendsto_mixMLE1 S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη,
    ae_tendsto_mixSuffStats S w hτ₁.le hτ₂.le y hn hm,
    ae_det_pos_mixSuffStats S w hτ₁ hτ₂ y hn] with ω hmle ⟨_, h2X, _, _, h2Y, _⟩ hdet
  have hmle' : Tendsto (fun k ↦ mixMLE1 ω.1 (n k) ω.2 y (m k)) atTop (𝓝 c₀) := hmle
  have h1m_lim : Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 (1 - η)) := by
    refine (tendsto_const_nhds.sub hη).congr' ((hn.eventually_gt_atTop 0).mono fun k hnk ↦ ?_)
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hN : (n k : ℝ) + m k ≠ 0 := by positivity
    field_simp [hN]; ring
  have hα : Tendsto (fun k ↦ (suffS2X ω.1 (n k) + suffS2Y y (m k)) / ((n k : ℝ) + m k))
      atTop (𝓝 (η * c₀.2.2 + (1 - η) * y ^ 2)) := by
    rw [hc₀_22]
    refine ((hη.mul h2X).add (h1m_lim.mul h2Y)).congr'
      (((hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)).mono fun k ⟨hnk, hmk⟩ ↦ ?_)
    have hn' : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hm' : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk
    have hN : (n k : ℝ) + m k ≠ 0 := by positivity
    field_simp [hn'.ne', hm'.ne', hN]
  have hlap := tendsto_laplace_phase3 ht hα₀ one_pos hη₀ hα tendsto_const_nhds hη
    hc1 hc2 hmle' (integrableOn_paramDomain3_of_prod h_int)
    (continuousAt_paramDomain3_of_prod h_cont)
  have hval : (toVec3 c₀ 0, toVec3 c₀ 1, toVec3 c₀ 2) = c₀ := by rcases c₀ with ⟨a, b, d⟩; simp
  rw [← fisherMix1_eq_diagonal, hval] at hlap
  refine hlap.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hN : (n k : ℝ) + m k ≠ 0 := by positivity
  rw [mul_assoc]; congr 1; rw [mixMarginalLik_S1_eq_exp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ ?_
  obtain ⟨hθ1, hθ2⟩ := (mem_paramDomain3 θ).mp hθ
  have hsub := mixLogLik_S1_sub_MLE_eq (y := y) (y₁ := ω.2) (m := m k) hθ1 hθ2 hnk hdk (w := θ 0)
  rw [toVec3_coords] at hsub
  have hexp : -mixLogLik .S1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).1
      (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.1 (mixMLE1 ω.1 (n k) ω.2 y (m k)).2.2
      y ω.1 (n k) ω.2 (m k) + mixLogLik .S1 (θ 0) (θ 1) (θ 2) y ω.1 (n k) ω.2 (m k) =
      -((n k : ℝ) + m k) * phase3 ((suffS2X ω.1 (n k) + suffS2Y y (m k)) / ((n k : ℝ) + m k))
        1 ((n k : ℝ) / ((n k : ℝ) + m k)) (mixMLE1 ω.1 (n k) ω.2 y (m k)) θ := by
    rw [← hsub]; field_simp [hN]; ring
  rw [← mul_assoc, ← Real.exp_add, hexp]

/-- **Mixed Laplace asymptotic under `S2`** (Eq. (44), `uai2026-template.tex:920`):
`(n_k + m_k)^(3/2) exp(-ℓ_{n_k, m_k}(θ̂² | S2)) f(D_mix | S2)` converges almost surely to
`(2π)^(3/2) det(hessianMix2Lim (η * obsCov S w τ₁Sq τ₂Sq 0 0) η c₀)^(-1/2) π(c₀ | S2)` at
`c₀ = mixMLE2Lim S w τ₁Sq τ₂Sq η y`. -/
theorem ae_tendsto_mixMarginalLik_laplace_S2 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S2) (mixMLE2Lim S w τ₁Sq τ₂Sq η y)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k : ℕ ↦ ((n k : ℝ) + m k) ^ ((3 : ℝ) / 2) *
          Real.exp (-mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
            (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
            y ω.1 (n k) ω.2 (m k)) *
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2)
        atTop (𝓝 ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (hessianMix2Lim (η * obsCov S w τ₁Sq τ₂Sq 0 0) η
            (mixMLE2Lim S w τ₁Sq τ₂Sq η y)).det ^ (-(1 : ℝ) / 2) *
          prior12 .S2 (mixMLE2Lim S w τ₁Sq τ₂Sq η y))) := by
  set c₀ := mixMLE2Lim S w τ₁Sq τ₂Sq η y
  obtain ⟨hc1, hc2⟩ := mixMLE2Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  have hcov0 : 0 < obsCov S w τ₁Sq τ₂Sq 0 0 := (obsCov_diag_pos S w hτ₁ hτ₂).1
  have hα₀ : 0 < η * obsCov S w τ₁Sq τ₂Sq 0 0 := mul_pos hη₀ hcov0
  let c₀' : ℝ × ℝ × ℝ := (c₀.1, c₀.2.2, c₀.2.1)
  have ht := tendsto_add_natCast_atTop m hn
  filter_upwards [ae_tendsto_mixMLE2 S w hτ₁ hτ₂ y hn hm hη,
    ae_tendsto_mixSuffStats S w hτ₁.le hτ₂.le y hn hm,
    ae_det_pos_mixSuffStats S w hτ₁ hτ₂ y hn] with ω hmle ⟨h1X, _, _, _, _, _⟩ hdet
  have hmle' : Tendsto (fun k ↦ mixMLE2 ω.1 (n k) ω.2 (m k)) atTop (𝓝 c₀) := hmle
  let c : ℕ → ℝ × ℝ × ℝ := fun k ↦
    ((mixMLE2 ω.1 (n k) ω.2 (m k)).1, (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2,
      (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1)
  have hc : Tendsto c atTop (𝓝 c₀') := tendsto_swap23 hmle'
  have hα : Tendsto (fun k ↦ suffS1X ω.1 (n k) / ((n k : ℝ) + m k))
      atTop (𝓝 (η * obsCov S w τ₁Sq τ₂Sq 0 0)) := by
    refine (hη.mul h1X).congr' ((hn.eventually_gt_atTop 0).mono fun k hnk ↦ ?_)
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    have hN : (n k : ℝ) + m k ≠ 0 := by positivity
    field_simp [hn_pos.ne', hN]
  have hlap := tendsto_laplace_phase3 ht hα₀ hη₀ one_pos hα hη tendsto_const_nhds
    (c₀ := c₀') hc2 hc1 hc (integrableOn_paramDomain3_swap12_of_prod h_int)
    (continuousAt_paramDomain3_swap12_of_prod h_cont)
  have hdet_eq : (Matrix.diagonal ![(η * obsCov S w τ₁Sq τ₂Sq 0 0) / c₀'.2.1,
      η / (2 * c₀'.2.1 ^ 2), 1 / (2 * c₀'.2.2 ^ 2)]).det =
      (hessianMix2Lim (η * obsCov S w τ₁Sq τ₂Sq 0 0) η c₀).det := by
    rw [hessianMix2Lim_def, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_three,
      Fin.prod_univ_three]; dsimp [c₀']; ring
  have hval : (toVec3 c₀' 0, toVec3 c₀' 2, toVec3 c₀' 1) = c₀ := by
    rcases c₀ with ⟨a, b, d⟩; simp [c₀']
  rw [hdet_eq, hval] at hlap
  refine hlap.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hN : (n k : ℝ) + m k ≠ 0 := by positivity
  rw [mul_assoc]; congr 1
  rw [mixMarginalLik_S2_eq_exp, ← integral_const_mul, ← setIntegral_paramDomain3_swap12]
  refine setIntegral_congr_fun measurableSet_paramDomain3 fun θ hθ ↦ ?_
  obtain ⟨hθ1, hθ2⟩ := (mem_paramDomain3 θ).mp hθ
  have hsub := mixLogLik_S2_sub_MLE_eq (y := y) (y₁ := ω.2) (m := m k) hθ1 hθ2 hnk hdk (w := θ 0)
  rw [toVec3_coords] at hsub
  have hexp : -mixLogLik .S2 (mixMLE2 ω.1 (n k) ω.2 (m k)).1
      (mixMLE2 ω.1 (n k) ω.2 (m k)).2.1 (mixMLE2 ω.1 (n k) ω.2 (m k)).2.2
      y ω.1 (n k) ω.2 (m k) + mixLogLik .S2 (θ 0) (θ 1) (θ 2) y ω.1 (n k) ω.2 (m k) =
      -((n k : ℝ) + m k) * phase3 (suffS1X ω.1 (n k) / ((n k : ℝ) + m k))
        ((n k : ℝ) / ((n k : ℝ) + m k)) 1 (c k) (swap12Vec3 θ) := by
    dsimp only [c]; rw [← hsub]; field_simp [hN]; ring
  simp only [swap12Vec3_apply_zero, swap12Vec3_apply_one, swap12Vec3_apply_two]
  rw [← mul_assoc, ← Real.exp_add, hexp]

/-- **Mixed Laplace asymptotic under `S3`** (Eq. (44), `uai2026-template.tex:920`):
`(n_k + m_k) exp(-ℓ_{n_k, m_k}(θ̂³ | S3)) f(D_mix | S3)` converges almost surely to
`(2π) det(fisherMix3 η c₀)^(-1/2) π(c₀ | S3)` at `c₀ = mixMLE3Lim S w τ₁Sq τ₂Sq η y`. -/
theorem ae_tendsto_mixMarginalLik_laplace_S3 (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn prior3 paramDomain2Prod volume)
    (h_cont : ContinuousAt prior3 (mixMLE3Lim S w τ₁Sq τ₂Sq η y)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y,
      Tendsto (fun k : ℕ ↦ ((n k : ℝ) + m k) *
          Real.exp (-mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1
            (mixMLE3 ω.1 (n k) ω.2 (m k)).2 y ω.1 (n k) ω.2 (m k)) *
          mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3)
        atTop (𝓝 ((2 * Real.pi) *
          (fisherMix3 η (mixMLE3Lim S w τ₁Sq τ₂Sq η y)).det ^ (-(1 : ℝ) / 2) *
          prior3 (mixMLE3Lim S w τ₁Sq τ₂Sq η y))) := by
  set c₀ := mixMLE3Lim S w τ₁Sq τ₂Sq η y
  obtain ⟨hc1, hc2⟩ := mixMLE3Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  have ht := tendsto_add_natCast_atTop m hn
  filter_upwards [ae_tendsto_mixMLE3 S w hτ₁ hτ₂ y hn hm hη,
    ae_det_pos_mixSuffStats S w hτ₁ hτ₂ y hn] with ω hmle hdet
  have hmle' : Tendsto (fun k ↦ mixMLE3 ω.1 (n k) ω.2 (m k)) atTop (𝓝 c₀) := hmle
  have hlap := tendsto_laplace_phase2 ht one_pos hη₀ tendsto_const_nhds hη
    hc1 hc2 hmle' (integrableOn_paramDomain2_of_prod h_int)
    (continuousAt_paramDomain2_of_prod h_cont)
  have hval : (toVec2 c₀ 0, toVec2 c₀ 1) = c₀ := by rcases c₀ with ⟨a, b⟩; simp
  rw [← fisherMix3_eq_diagonal, hval] at hlap
  refine hlap.congr' (((hn.eventually_gt_atTop 0).and hdet).mono fun k ⟨hnk, hdk⟩ ↦ ?_)
  dsimp only
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hN : (n k : ℝ) + m k ≠ 0 := by positivity
  rw [mul_assoc]; congr 1; rw [mixMarginalLik_S3_eq_exp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_paramDomain2 fun θ hθ ↦ ?_
  obtain ⟨hθ0, hθ1⟩ := (mem_paramDomain2 θ).mp hθ
  have hsub := mixLogLik_S3_sub_MLE_eq (w := 0) (y := y) (y₁ := ω.2) (m := m k) hθ0 hθ1 hnk hdk
  rw [toVec2_coords] at hsub
  have hexp : -mixLogLik .S3 0 (mixMLE3 ω.1 (n k) ω.2 (m k)).1
      (mixMLE3 ω.1 (n k) ω.2 (m k)).2 y ω.1 (n k) ω.2 (m k) +
      mixLogLik .S3 0 (θ 0) (θ 1) y ω.1 (n k) ω.2 (m k) =
      -((n k : ℝ) + m k) * phase2 1 ((n k : ℝ) / ((n k : ℝ) + m k))
        (mixMLE3 ω.1 (n k) ω.2 (m k)) θ := by
    rw [← hsub]; field_simp [hN]; ring
  rw [← mul_assoc, ← Real.exp_add, hexp]

/-- Almost-sure eventual positivity of `mixMarginalLik ... .S1` when `0 < prior12 .S1 c₀`. -/
theorem ae_eventually_mixMarginalLik_S1_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S1) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S1) (mixMLE1Lim S w τ₁Sq τ₂Sq η y))
    (h_pos : 0 < prior12 .S1 (mixMLE1Lim S w τ₁Sq τ₂Sq η y)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y, ∀ᶠ k : ℕ in atTop,
      0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S1 := by
  obtain ⟨hc1, hc2⟩ := mixMLE1Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  exact (ae_tendsto_mixMarginalLik_laplace_S1 S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3 h_int
    h_cont).mono fun _ hlim ↦ eventually_pos_laplace3 (tendsto_add_natCast_atTop m hn)
      (fisherMix1_posDef hη₀ hη₁ y hc1 hc2).det_pos h_pos _ hlim

/-- Almost-sure eventual positivity of `mixMarginalLik ... .S2` when `0 < prior12 .S2 c₀`. -/
theorem ae_eventually_mixMarginalLik_S2_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn (prior12 .S2) paramDomain3Prod volume)
    (h_cont : ContinuousAt (prior12 .S2) (mixMLE2Lim S w τ₁Sq τ₂Sq η y))
    (h_pos : 0 < prior12 .S2 (mixMLE2Lim S w τ₁Sq τ₂Sq η y)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y, ∀ᶠ k : ℕ in atTop,
      0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S2 := by
  obtain ⟨hc1, hc2⟩ := mixMLE2Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  have hcov0 : 0 < obsCov S w τ₁Sq τ₂Sq 0 0 := (obsCov_diag_pos S w hτ₁ hτ₂).1
  exact (ae_tendsto_mixMarginalLik_laplace_S2 S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3 h_int
    h_cont).mono fun _ hlim ↦ eventually_pos_laplace3 (tendsto_add_natCast_atTop m hn)
      (hessianMix2Lim_posDef (mul_pos hη₀ hcov0) hη₀ hc1 hc2).det_pos h_pos _ hlim

/-- Almost-sure eventual positivity of `mixMarginalLik ... .S3` when `0 < prior3 c₀`. -/
theorem ae_eventually_mixMarginalLik_S3_pos (S : CausalStructure) (w : ℝ) {τ₁Sq τ₂Sq : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (y : ℝ) {n m : ℕ → ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hη : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + m k)) atTop (𝓝 η))
    (prior12 : CausalStructure → ℝ × ℝ × ℝ → ℝ) (prior3 : ℝ × ℝ → ℝ)
    (h_int : IntegrableOn prior3 paramDomain2Prod volume)
    (h_cont : ContinuousAt prior3 (mixMLE3Lim S w τ₁Sq τ₂Sq η y))
    (h_pos : 0 < prior3 (mixMLE3Lim S w τ₁Sq τ₂Sq η y)) :
    ∀ᵐ ω ∂mixProductLaw S w τ₁Sq τ₂Sq y, ∀ᶠ k : ℕ in atTop,
      0 < mixMarginalLik prior12 prior3 ω.1 (n k) ω.2 y (m k) .S3 := by
  obtain ⟨hc1, hc2⟩ := mixMLE3Lim_pos S w hτ₁ hτ₂ hη₀ hη₁ y
  exact (ae_tendsto_mixMarginalLik_laplace_S3 S w hτ₁ hτ₂ y hη₀ hη₁ hn hm hη prior12 prior3 h_int
    h_cont).mono fun _ hlim ↦ eventually_pos_laplace2 (tendsto_add_natCast_atTop m hn)
      (fisherMix3_posDef hη₀ hc1 hc2).det_pos h_pos _ hlim

end Papers.arxiv_2603_26460

end
