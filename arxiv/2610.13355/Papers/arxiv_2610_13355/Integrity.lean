module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.FullyDiscrete
public import Papers.arxiv_2610_13355.SemiDiscrete
public import Papers.arxiv_2610_13355.KernelBounds
public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous and Discrete Integrity Functions and Corollary 4.5

Formalizes Section 4's continuous and discrete integrity and damage functions
($\gamma_{\mathbf{u}}, d_{\mathbf{u}}$ and $\vec{\gamma}_{\vec{\mathbf{u}}}^{n, N},
\vec{d}_{\vec{\mathbf{u}}}^{n, N}$) and Corollary 4.5 (Convergence of the Integrity Function) from
Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free Discretization
of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage Criterion* (`arXiv:2610.13355`),
verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».contIntegrityRaw`, `Papers.«arxiv-2610.13355».memLp_contIntegrityRaw`,
  `Papers.«arxiv-2610.13355».contIntegrity`, `Papers.«arxiv-2610.13355».contDamage`,
  `Papers.«arxiv-2610.13355».contIntegrity_ae_mem_Icc`,
  `Papers.«arxiv-2610.13355».jointHistStretch_historyShift_zero`: continuous integrity/damage fields
  in $L^\infty(\Omega)$, $[0, 1]$ a.e. bounds, and initial historical-stretch identity.
- `Papers.«arxiv-2610.13355».discrIntegrity`, `Papers.«arxiv-2610.13355».discrDamage`,
  `Papers.«arxiv-2610.13355».discrIntegrity_mem_Icc`: discrete integrity/damage vectors in
  $\mathbb{R}^{I^\kappa}$ and $[0, 1]$ bounds for non-negative, indicator, and partial-area
  weights.
- `Papers.«arxiv-2610.13355».abs_volume_inter_ball_sub_sum_weights_le`,
  `Papers.«arxiv-2610.13355».abs_volume_inter_ball_sub_sum_weights_le_mul`,
  `Papers.«arxiv-2610.13355».sum_weights_elemVol_ge_of_cone`,
  `Papers.«arxiv-2610.13355».abs_inv_volume_sub_inv_sum_weights_le`,
  `Papers.«arxiv-2610.13355».norm_contIntegrity_sub_embed_discrIntegrity_le`: horizon-ball volume
  comparison, interior-cone lower bounds, and cellwise/$L^\infty(\Omega)$ integrity error bounds.
- `Papers.«arxiv-2610.13355».tendsto_integrity_c0`, `Papers.«arxiv-2610.13355».isBigO_integrity_c0`,
  `Papers.«arxiv-2610.13355».tendsto_damage_c0`, `Papers.«arxiv-2610.13355».isBigO_damage_c0`:
  Corollary 4.5 ($C^0([0, T]; L^\infty(\Omega))$ convergence and $\mathcal{O}(1/N_k + \kappa_k)$
  rates).

## Source correspondence

- Continuous and discrete integrity/damage (`eqn:damagefunc`, `eqn:damagefuncdiscr`):
  `cnt/fulldiscr.tex`, lines 257–270.
- Corollary 4.5 (`\label{eqn:convvoldiff}`, `\label{eqn:firstsummandconvinteg}`):
  `cnt/fulldiscr.tex`, lines 272–330.

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Continuous Integrity and Damage Functions -/

section ContinuousIntegrity

/-- Constant function $1$ in the scalar space $L^\infty(\Omega)$. -/
noncomputable def contOne (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : SpatialScalarLp d Ω :=
  (memLp_top_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Explicit `MemLp.toLp` representation of `contOne`. -/
theorem contOne_def (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    contOne d Ω = (memLp_top_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) := by rfl

/-- Almost-everywhere constant representation of `contOne`. -/
theorem contOne_ae_eq (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (contOne d Ω : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
  (memLp_top_const (1 : ℝ)).coeFn_toLp

private theorem stronglyMeasurable_integral_ball {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ x' in Ω ∩ Metric.ball x δ, F (x', x)) := by
  classical
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ x' in Ω ∩ Metric.ball x δ, F (x', x)) =
      fun x ↦ ∫ x' in Ω, if ‖x' - x‖ < δ then F (x', x) else 0 := by
    ext x; rw [← setIntegral_indicator measurableSet_ball]
    simp only [indicator_apply, Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact StronglyMeasurable.integral_prod_right' (ν := volume.restrict Ω)
    (Measurable.ite (measurableSet_lt (continuous_snd.sub continuous_fst).norm.measurable
      measurable_const) (hF.comp measurable_swap) measurable_const).stronglyMeasurable

private theorem essSup_eq_sInf_empty_of_zero {α : Type*} [MeasurableSpace α]
    (g : α → ℝ) (μ : Measure α) (hμ : μ = 0) : essSup g μ = sInf (∅ : Set ℝ) := by
  subst hμ; simp [essSup, limsup, limsSup]

section
variable {T : ℝ} {d : ℕ} (th : StretchThresholds) (δ : ℝ)
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : C(Icc (0 : ℝ) T, SpatialLp d Ω))
  (t : Icc (0 : ℝ) T)

/-- Raw continuous peridynamic integrity field
$\gamma_{\mathbf{u}}(x, t) = \frac{1}{\mathrm{vol}(\Omega \cap B_\delta(x))}
\int_{\Omega \cap B_\delta(x)} \mu(\mathrm{ess\,sup}_{-T \le s \le 0}
\mathcal{S}(\mathbf{u}_t(s), x', x))\,\mathrm{d}x'$ prior to $L^\infty(\Omega)$ projection. -/
noncomputable def contIntegrityRaw (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Measure.real volume (Ω ∩ Metric.ball x δ))⁻¹ *
    ∫ x' in Ω ∩ Metric.ball x δ, damageFunc th (jointHistStretch (historyShift u t) x' x)

/-- Explicit integral formula for `contIntegrityRaw`. -/
theorem contIntegrityRaw_def (x : EuclideanSpace ℝ (Fin d)) :
    contIntegrityRaw th δ Ω u t x = (Measure.real volume (Ω ∩ Metric.ball x δ))⁻¹ *
      ∫ x' in Ω ∩ Metric.ball x δ,
        damageFunc th (jointHistStretch (historyShift u t) x' x) := by rfl

/-- Pointwise non-negativity $0 \le \gamma_{\mathbf{u}}(x, t)$ of `contIntegrityRaw`. -/
theorem contIntegrityRaw_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ contIntegrityRaw th δ Ω u t x :=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ damageFunc_nonneg th _)

/-- Pointwise upper bound $\gamma_{\mathbf{u}}(x, t) \le 1$ of `contIntegrityRaw`. -/
theorem contIntegrityRaw_le_one (x : EuclideanSpace ℝ (Fin d)) :
    contIntegrityRaw th δ Ω u t x ≤ 1 := by
  let S := Ω ∩ Metric.ball x δ
  have hS_fin : volume S ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  by_cases hμ : Measure.real volume S = 0
  · rw [contIntegrityRaw_def, hμ, inv_zero, zero_mul]; exact zero_le_one
  · have hμ_pos : 0 < Measure.real volume S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ)
    by_cases hint : IntegrableOn
        (fun x' ↦ damageFunc th (jointHistStretch (historyShift u t) x' x)) S
    · have hle := (integral_mono hint (integrableOn_const (hs := hS_fin) (hC := ENNReal.coe_ne_top))
        fun _ ↦ damageFunc_le_one th _).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real])
      rw [contIntegrityRaw_def]
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hμ_pos.le)).trans_eq (inv_mul_cancel₀ hμ)
    · rw [contIntegrityRaw_def, integral_undef hint, mul_zero]; exact zero_le_one

/-- Pointwise magnitude bound $|\gamma_{\mathbf{u}}(x, t)| \le 1$ of `contIntegrityRaw`. -/
theorem norm_contIntegrityRaw_le_one (x : EuclideanSpace ℝ (Fin d)) :
    ‖contIntegrityRaw th δ Ω u t x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (contIntegrityRaw_nonneg th δ Ω u t x)]
  exact contIntegrityRaw_le_one th δ Ω u t x

private theorem aestronglyMeasurable_contIntegrityRaw :
    AEStronglyMeasurable (contIntegrityRaw th δ Ω u t) (volume.restrict Ω) := by
  have hvol_sm : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Measure.real volume (Ω ∩ Metric.ball x δ)) :=
    (show (fun x : EuclideanSpace ℝ (Fin d) ↦ Measure.real volume (Ω ∩ Metric.ball x δ)) =
      fun x ↦ ∫ _ in Ω ∩ Metric.ball x δ, (1 : ℝ) from by
        ext x; rw [setIntegral_const, smul_eq_mul, mul_one]) ▸
      stronglyMeasurable_integral_ball Ω δ (F := fun _ ↦ (1 : ℝ)) measurable_const
  have hint_aem : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ x' in Ω ∩ Metric.ball x δ, damageFunc th (jointHistStretch (historyShift u t) x' x))
      (volume.restrict Ω) := by
    rcases eq_or_ne d 0 with rfl | hd
    · exact Subsingleton.measurable.aestronglyMeasurable
    · have : NeZero d := ⟨hd⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [NeZero.pos d])
      by_cases hT : 0 < T
      · refine (stronglyMeasurable_integral_ball Ω δ ((measurable_damageFunc th).comp
          (measurable_essSup_bondStretch_ptw (T := T)
            (jointRepPtw T (historyShift u t)).stronglyMeasurable))).aestronglyMeasurable.congr ?_
        filter_upwards [jointHistStretch_eq_toReal_eLpNorm hT (historyShift u t)] with x hx
        refine integral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hx,
          ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
            (ae_restrict_of_ae (ae_iff.mpr ((show {x' | ¬ x' ≠ x} = {x} by ext y; simp) ▸
              measure_singleton x)))] with x' hx' hne
        exact congrArg (damageFunc th) (hx' hne).1.symm
      · have hconst : ∀ x' x, jointHistStretch (historyShift u t) x' x = sInf (∅ : Set ℝ) := by
          intro x' x; have hTle : T ≤ 0 := le_of_not_gt hT
          have h0 : μTime T = 0 := by
            rw [← Measure.measure_univ_eq_zero, μTime_def, Measure.restrict_apply_univ,
              Real.volume_Icc]
            exact ENNReal.ofReal_eq_zero.mpr (by linarith)
          rw [jointHistStretch_def, essSup_eq_sInf_empty_of_zero _ (μTime T) h0]
        simp_rw [hconst]
        exact (stronglyMeasurable_integral_ball Ω δ
          (F := fun _ ↦ damageFunc th (sInf ∅)) measurable_const).aestronglyMeasurable
  exact hvol_sm.measurable.inv.aestronglyMeasurable.mul hint_aem

/-- Membership of `contIntegrityRaw th δ Ω u t` in $L^\infty(\Omega)$. -/
theorem memLp_contIntegrityRaw :
    MemLp (contIntegrityRaw th δ Ω u t) ⊤ (volume.restrict Ω) :=
  memLp_top_of_bound (aestronglyMeasurable_contIntegrityRaw th δ Ω u t) 1
    (Eventually.of_forall (norm_contIntegrityRaw_le_one th δ Ω u t))

/-- Continuous peridynamic integrity function
$\gamma_{\mathbf{u}}(\cdot, t) \in L^\infty(\Omega)$. -/
noncomputable def contIntegrity : SpatialScalarLp d Ω :=
  (memLp_contIntegrityRaw th δ Ω u t).toLp (contIntegrityRaw th δ Ω u t)

/-- Explicit `MemLp.toLp` representation of `contIntegrity`. -/
theorem contIntegrity_def :
    contIntegrity th δ Ω u t =
      (memLp_contIntegrityRaw th δ Ω u t).toLp (contIntegrityRaw th δ Ω u t) := by rfl

/-- Almost-everywhere representation of `contIntegrity` on $\Omega$. -/
theorem contIntegrity_ae_eq :
    (contIntegrity th δ Ω u t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      contIntegrityRaw th δ Ω u t :=
  (memLp_contIntegrityRaw th δ Ω u t).coeFn_toLp

/-- Almost-everywhere $[0, 1]$ range bound $\gamma_{\mathbf{u}}(x, t) \in [0, 1]$ on $\Omega$. -/
theorem contIntegrity_ae_mem_Icc :
    ∀ᵐ x ∂volume.restrict Ω,
      (contIntegrity th δ Ω u t : EuclideanSpace ℝ (Fin d) → ℝ) x ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [contIntegrity_ae_eq th δ Ω u t] with x hx
  rw [hx]; exact ⟨contIntegrityRaw_nonneg th δ Ω u t x, contIntegrityRaw_le_one th δ Ω u t x⟩

/-- Spatial $L^\infty(\Omega)$ norm bound
$\|\gamma_{\mathbf{u}}(\cdot, t)\|_{L^\infty(\Omega)} \le 1$. -/
theorem norm_contIntegrity_le_one : ‖contIntegrity th δ Ω u t‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [contIntegrity_ae_eq th δ Ω u t] with x hx
  rw [hx]; exact norm_contIntegrityRaw_le_one th δ Ω u t x

/-- Continuous peridynamic damage function
$d_{\mathbf{u}}(\cdot, t) = 1 - \gamma_{\mathbf{u}}(\cdot, t) \in L^\infty(\Omega)$. -/
noncomputable def contDamage : SpatialScalarLp d Ω := contOne d Ω - contIntegrity th δ Ω u t

/-- Explicit difference representation $d_{\mathbf{u}} = 1 - \gamma_{\mathbf{u}}$ of `contDamage`.
-/
theorem contDamage_def :
    contDamage th δ Ω u t = contOne d Ω - contIntegrity th δ Ω u t := by rfl

/-- Almost-everywhere representation of `contDamage` on $\Omega$. -/
theorem contDamage_ae_eq :
    (contDamage th δ Ω u t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ 1 - contIntegrityRaw th δ Ω u t x := by
  filter_upwards [Lp.coeFn_sub (contOne d Ω) (contIntegrity th δ Ω u t),
    contOne_ae_eq d Ω, contIntegrity_ae_eq th δ Ω u t] with x hsub h1 hi
  rw [contDamage_def, hsub, Pi.sub_apply, h1, hi]

/-- Almost-everywhere $[0, 1]$ range bound $d_{\mathbf{u}}(x, t) \in [0, 1]$ on $\Omega$. -/
theorem contDamage_ae_mem_Icc :
    ∀ᵐ x ∂volume.restrict Ω,
      (contDamage th δ Ω u t : EuclideanSpace ℝ (Fin d) → ℝ) x ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [contDamage_ae_eq th δ Ω u t] with x hx
  rw [hx]
  exact ⟨by linarith [contIntegrityRaw_le_one th δ Ω u t x],
    by linarith [contIntegrityRaw_nonneg th δ Ω u t x]⟩

/-- Spatial $L^\infty(\Omega)$ norm bound
$\|d_{\mathbf{u}}(\cdot, t)\|_{L^\infty(\Omega)} \le 1$. -/
theorem norm_contDamage_le_one : ‖contDamage th δ Ω u t‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [contDamage_ae_mem_Icc th δ Ω u t] with x hx
  rw [Real.norm_of_nonneg hx.1]; exact hx.2

/-- Complementarity identity $\gamma_{\mathbf{u}}(\cdot, t) + d_{\mathbf{u}}(\cdot, t) = 1$ in
$L^\infty(\Omega)$. -/
theorem contIntegrity_add_contDamage :
    contIntegrity th δ Ω u t + contDamage th δ Ω u t = contOne d Ω := by
  rw [contDamage_def, add_sub_cancel]

end

/-- Shifts a continuous trajectory $u \in C([0, T], E)$ on $[0, T]$ to $C([-T, 0], E)$ via
$s \mapsto u(s + T)$. -/
def timeShiftToNeg {T : ℝ} {E : Type*} [TopologicalSpace E] (u : C(Icc (0 : ℝ) T, E)) :
    C(Icc (-T) (0 : ℝ), E) where
  toFun s := u ⟨s.1 + T, by linarith [s.2.1], by linarith [s.2.2]⟩
  continuous_toFun := u.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _)

/-- Pointwise evaluation of `timeShiftToNeg`. -/
@[simp]
theorem timeShiftToNeg_apply {T : ℝ} {E : Type*} [TopologicalSpace E]
    (u : C(Icc (0 : ℝ) T, E)) (s : Icc (-T) (0 : ℝ)) :
    timeShiftToNeg u s = u ⟨s.1 + T, by linarith [s.2.1], by linarith [s.2.2]⟩ := by rfl

/-- At $t = 0$ ($0 < T$), `jointHistStretch (historyShift u 0) x' x` agrees almost everywhere on
$\Omega \times \Omega$ with the initial bond stretch $\mathcal{S}(u(0), x', x)$. -/
theorem jointHistStretch_historyShift_zero {T : ℝ} (hT : 0 < T) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (u : C(Icc (0 : ℝ) T, SpatialLp d Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ x' ∂volume.restrict Ω, x' ≠ x →
      jointHistStretch (historyShift u ⟨0, le_rfl, hT.le⟩) x' x =
        bondStretch (u ⟨0, le_rfl, hT.le⟩) x' x := by
  let u₀ := u ⟨0, le_rfl, hT.le⟩
  let H : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) :=
    fun p ↦ (u₀ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) p.2
  have hae : (jointRepCLM T d Ω (historyShift u ⟨0, le_rfl, hT.le⟩) :
      ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =ᵐ[(μTime T).prod (volume.restrict Ω)] H :=
    jointRepCLM_ae_eq_of_slice_ae T (historyShift u ⟨0, le_rfl, hT.le⟩)
      ((AEEqFun.stronglyMeasurable (u₀ : EuclideanSpace ℝ (Fin d) →ₘ[volume.restrict Ω]
        (Fin d → ℝ))).comp_measurable measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun s hs ↦ by
        rw [historyShift_apply_of_le u ⟨0, le_rfl, hT.le⟩ (by simpa using hs.2)])
  have hswap : ∀ᵐ y ∂volume.restrict Ω, ∀ᵐ s ∂μTime T,
      (jointRepCLM T d Ω (historyShift u ⟨0, le_rfl, hT.le⟩) :
        ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (s, y) = H (s, y) :=
    (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hae)).mono
      fun _ hy ↦ hy.mono fun _ hs ↦ hs
  have := neZero_μTime hT
  filter_upwards [hswap] with x hx
  filter_upwards [hswap] with x' hx' _
  rw [jointHistStretch_def, essSup_congr_ae (by
    filter_upwards [hx', hx] with s hs' hs
    rw [bondStretch_def, bondStretch_def, hs', hs] :
    (fun s : ℝ ↦ bondStretch (fun y ↦ (jointRepCLM T d Ω (historyShift u ⟨0, le_rfl, hT.le⟩) :
      ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (s, y)) x' x) =ᵐ[μTime T]
      fun _ ↦ bondStretch u₀ x' x), essSup_const _ (NeZero.ne _)]

end ContinuousIntegrity

/-! ### 2. Discrete Integrity and Damage Functions -/

section DiscreteIntegrity

/-- Scalar embedding of the discrete constant vector $1$ equals `contOne d Ω` in
$L^\infty(\Omega)$. -/
theorem embedScalarOp_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) :
    embedScalarOp hΩ_meas hΩ_bdd hκ o 1 = contOne d Ω := by
  refine Lp.ext ((embedScalarOp_ae_eq hΩ_meas hΩ_bdd hκ o 1).trans
    (EventuallyEq.trans ?_ (contOne_ae_eq d Ω).symm))
  filter_upwards [ae_mem_activeFinset_of_mem hΩ_meas hΩ_bdd hκ o] with x ⟨i, hi⟩
  rw [← discrPiecewise_def (1 : DiscrScalarSpace hΩ_bdd hκ o) x]
  exact discrPiecewise_of_mem (1 : DiscrScalarSpace hΩ_bdd hκ o) hi

section
variable {d : ℕ} (th : StretchThresholds) {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))

/-- Discrete peridynamic integrity vector
$(\vec{\gamma}_{\vec{\mathbf{u}}}^{n, N})_i = (\sum_{j \ne i} w_{ij} V_j)^{-1}
\sum_{j \ne i} w_{ij} V_j \mu(\max_{0 \le k \le n} \mathcal{S}^{ij}(\vec{\mathbf{u}}^{k, N}))
\in \mathbb{R}^{I^\kappa}$. -/
noncomputable def discrIntegrity (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) : DiscrScalarSpace hΩ_bdd hκ o :=
  fun i ↦ (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1)⁻¹ *
    ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 *
      damageFunc th (Finset.sup' (Finset.range (n + 1)) (by simp)
        (fun k ↦ discrStretch (u_seq k) i j))

/-- Explicit coordinate formula for `discrIntegrity`. -/
theorem discrIntegrity_def (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) :
    discrIntegrity th hΩ_bdd hκ o w u_seq n =
      fun i ↦ (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 *
          damageFunc th (Finset.sup' (Finset.range (n + 1)) (by simp)
            (fun k ↦ discrStretch (u_seq k) i j)) := by rfl

/-- Cell-wise evaluation of `discrIntegrity`. -/
@[simp]
theorem discrIntegrity_apply (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrIntegrity th hΩ_bdd hκ o w u_seq n i =
      (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 *
          damageFunc th (Finset.sup' (Finset.range (n + 1)) (by simp)
            (fun k ↦ discrStretch (u_seq k) i j)) := by rfl

/-- Discrete peridynamic damage vector
$\vec{d}_{\vec{\mathbf{u}}}^{n, N} = 1 - \vec{\gamma}_{\vec{\mathbf{u}}}^{n, N} \in
\mathbb{R}^{I^\kappa}$. -/
noncomputable def discrDamage (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) : DiscrScalarSpace hΩ_bdd hκ o :=
  1 - discrIntegrity th hΩ_bdd hκ o w u_seq n

/-- Explicit formula for `discrDamage`. -/
theorem discrDamage_def (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) :
    discrDamage th hΩ_bdd hκ o w u_seq n = 1 - discrIntegrity th hΩ_bdd hκ o w u_seq n := by rfl

/-- Cell-wise evaluation of `discrDamage`. -/
@[simp]
theorem discrDamage_apply (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrDamage th hΩ_bdd hκ o w u_seq n i =
      1 - discrIntegrity th hΩ_bdd hκ o w u_seq n i := by rfl

/-- Componentwise $[0, 1]$ range bound $(\vec{\gamma}_{\vec{\mathbf{u}}}^{n, N})_i \in [0, 1]$
whenever all weights $w_{ij}$ are non-negative. -/
theorem discrIntegrity_mem_Icc {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : ∀ p q, 0 ≤ w p q)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrIntegrity th hΩ_bdd hκ o w u_seq n i ∈ Icc (0 : ℝ) 1 := by
  let W := ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1
  let num := ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 *
    damageFunc th (Finset.sup' (Finset.range (n + 1)) (by simp)
      (fun k ↦ discrStretch (u_seq k) i j))
  have hterm_nn : ∀ j ∈ Finset.univ.erase i, 0 ≤ w i.1 j.1 * elemVol Ω κ o j.1 := fun j _ ↦
    mul_nonneg (hw i.1 j.1) (elemVol_nonneg Ω κ o j.1)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hterm_nn
  refine ⟨mul_nonneg (inv_nonneg.mpr hW_nn) (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hterm_nn j hj) (damageFunc_nonneg th _)), ?_⟩
  by_cases hW0 : W = 0
  · rw [discrIntegrity_apply, show (∑ j ∈ Finset.univ.erase i,
      w i.1 j.1 * elemVol Ω κ o j.1) = W from rfl, hW0, inv_zero, zero_mul]
    exact zero_le_one
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
      mul_le_of_le_one_right (hterm_nn j hj) (damageFunc_le_one th _))
      (inv_nonneg.mpr (lt_of_le_of_ne hW_nn (Ne.symm hW0)).le)).trans_eq (inv_mul_cancel₀ hW0)

/-- Discrete uniform norm bound $\|\vec{\gamma}_{\vec{\mathbf{u}}}^{n, N}\|_\infty \le 1$ for
non-negative weights. -/
theorem norm_discrIntegrity_le_one {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : ∀ p q, 0 ≤ w p q)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) :
    ‖discrIntegrity th hΩ_bdd hκ o w u_seq n‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    have hmem := discrIntegrity_mem_Icc th hΩ_bdd hκ o hw u_seq n i
    rw [Real.norm_of_nonneg hmem.1]; exact hmem.2

/-- Componentwise $[0, 1]$ range bound $(\vec{d}_{\vec{\mathbf{u}}}^{n, N})_i \in [0, 1]$
whenever all weights $w_{ij}$ are non-negative. -/
theorem discrDamage_mem_Icc {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : ∀ p q, 0 ≤ w p q)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrDamage th hΩ_bdd hκ o w u_seq n i ∈ Icc (0 : ℝ) 1 := by
  have hmem := discrIntegrity_mem_Icc th hΩ_bdd hκ o hw u_seq n i
  rw [discrDamage_apply]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Discrete uniform norm bound $\|\vec{d}_{\vec{\mathbf{u}}}^{n, N}\|_\infty \le 1$ for
non-negative weights. -/
theorem norm_discrDamage_le_one {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : ∀ p q, 0 ≤ w p q)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) :
    ‖discrDamage th hΩ_bdd hκ o w u_seq n‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    have hmem := discrDamage_mem_Icc th hΩ_bdd hκ o hw u_seq n i
    rw [Real.norm_of_nonneg hmem.1]; exact hmem.2

/-- Componentwise $[0, 1]$ range bound for `discrIntegrity` with indicator weights. -/
theorem discrIntegrity_mem_Icc_indicatorWeights (δ : ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrIntegrity th hΩ_bdd hκ o (indicatorWeights δ κ o) u_seq n i ∈ Icc (0 : ℝ) 1 :=
  discrIntegrity_mem_Icc th hΩ_bdd hκ o
    (fun p q ↦ (indicatorWeights_bounds_and_symm δ κ o p q).1) u_seq n i

/-- Componentwise $[0, 1]$ range bound for `discrDamage` with indicator weights. -/
theorem discrDamage_mem_Icc_indicatorWeights (δ : ℝ)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrDamage th hΩ_bdd hκ o (indicatorWeights δ κ o) u_seq n i ∈ Icc (0 : ℝ) 1 :=
  discrDamage_mem_Icc th hΩ_bdd hκ o
    (fun p q ↦ (indicatorWeights_bounds_and_symm δ κ o p q).1) u_seq n i

/-- Componentwise $[0, 1]$ range bound for `discrIntegrity` with partial-area weights. -/
theorem discrIntegrity_mem_Icc_of_isPartialAreaWeights {δ : ℝ}
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrIntegrity th hΩ_bdd hκ o w u_seq n i ∈ Icc (0 : ℝ) 1 :=
  discrIntegrity_mem_Icc th hΩ_bdd hκ o hw.nonneg u_seq n i

/-- Componentwise $[0, 1]$ range bound for `discrDamage` with partial-area weights. -/
theorem discrDamage_mem_Icc_of_isPartialAreaWeights {δ : ℝ}
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) (i : ActiveIndex hΩ_bdd hκ o) :
    discrDamage th hΩ_bdd hκ o w u_seq n i ∈ Icc (0 : ℝ) 1 :=
  discrDamage_mem_Icc th hΩ_bdd hκ o hw.nonneg u_seq n i

/-- Compatibility of `embedScalarOp` with discrete damage $1 - \vec{\gamma}$. -/
theorem embedScalarOp_discrDamage (hΩ_meas : MeasurableSet Ω)
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) :
    embedScalarOp hΩ_meas hΩ_bdd hκ o (discrDamage th hΩ_bdd hκ o w u_seq n) =
      contOne d Ω -
        embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n) := by
  rw [discrDamage_def, map_sub, embedScalarOp_one]

end

/-- Expresses the discrete historical stretch supremum in `discrIntegrity` via
`discrSupStretch (interpHistory hT.le (T / N) (n + 1) u_seq)` for $0 \le n \le N$. -/
theorem discrIntegrity_apply_eq_interpHistory {d : ℕ} {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {n : ℕ} (hn : n ≤ N) (th : StretchThresholds) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) :
    discrIntegrity th hΩ_bdd hκ o w u_seq n i =
      (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 *
          damageFunc th (discrSupStretch (interpHistory hT.le (T / N) (n + 1) u_seq) i j) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < T / N := div_pos hT hNpos
  have hnT : (((n + 1) - 1 : ℕ) : ℝ) * (T / N) ≤ T := by
    rw [Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh.le).trans_eq
      (mul_div_cancel₀ T hNpos.ne')
  rw [discrIntegrity_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsup := interpHistory_sup_discrStretch_eq (hκ := hκ) hT.le hh (n + 1) hnT u_seq i j
  rw [max_eq_right (Nat.succ_pos n)] at hsup
  rw [hsup, ← Finset.sup'_eq_csSup_image (Finset.range (n + 1)) (by simp)
    (fun k ↦ discrStretch (u_seq k) i j)]

/-- Equality of $L^\infty(\Omega)$ approximation errors between integrity and damage fields. -/
theorem norm_contDamage_sub_embed_discrDamage_eq {T : ℝ} {d : ℕ} (th : StretchThresholds) (δ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u : C(Icc (0 : ℝ) T, SpatialLp d Ω))
    (t : Icc (0 : ℝ) T) (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (n : ℕ) :
    ‖contDamage th δ Ω u t -
        embedScalarOp hΩ_meas hΩ_bdd hκ o (discrDamage th hΩ_bdd hκ o w u_seq n)‖ =
      ‖contIntegrity th δ Ω u t -
        embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n)‖ := by
  rw [contDamage_def, embedScalarOp_discrDamage,
    show (contOne d Ω - contIntegrity th δ Ω u t) -
      (contOne d Ω - embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n)) =
      -(contIntegrity th δ Ω u t -
        embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n)) by abel,
    norm_neg]

end DiscreteIntegrity

/-! ### 3. Horizon-Ball Volume Comparison and Integrity Error Bounds -/

section VolumeAndIntegrityBounds

private theorem integrableOn_gridElem_of_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (κ : ℝ) (o : EuclideanSpace ℝ (Fin d))
    (j : Fin d → ℤ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (gridElem Ω κ o j)))
    (C : ℝ) (hC : ∀ x', ‖f x'‖ ≤ C) : IntegrableOn f (gridElem Ω κ o j) := by
  have hsub : gridElem Ω κ o j ⊆ Ω := gridElem_def Ω κ o j ▸ inter_subset_left
  exact ((integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne)
    (hC := ENNReal.coe_ne_top) : IntegrableOn (fun _ ↦ C) Ω).mono_set hsub).mono'
    hf (Eventually.of_forall hC)

private theorem embedScalarOp_ae_mem_gridElem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) (u : DiscrScalarSpace hΩ_bdd hκ o)
    (i : ActiveIndex hΩ_bdd hκ o) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      (embedScalarOp hΩ_meas hΩ_bdd hκ o u : EuclideanSpace ℝ (Fin d) → ℝ) x = u i := by
  have hr : (volume.restrict Ω).restrict (gridElem Ω κ o i.1) =
      volume.restrict (gridElem Ω κ o i.1) := by
    rw [Measure.restrict_restrict (measurableSet_gridElem hΩ_meas κ o i.1),
      inter_eq_self_of_subset_left (gridElem_def Ω κ o i.1 ▸ inter_subset_left)]
  have h1 : (embedScalarOp hΩ_meas hΩ_bdd hκ o u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (gridElem Ω κ o i.1)]
      fun x ↦ ∑ j : ActiveIndex hΩ_bdd hκ o, (gridElem Ω κ o j.1).indicator (fun _ ↦ u j) x :=
    hr ▸ ae_restrict_of_ae (embedScalarOp_ae_eq hΩ_meas hΩ_bdd hκ o u)
  filter_upwards [h1, ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1)] with x hx1 hx2
  rw [← discrPiecewise_def u x] at hx1; exact hx1.trans (discrPiecewise_of_mem u hx2)

private theorem setIntegral_activeFinset_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f Ω) :
    (∫ x' in Ω, f x') = ∑ j : ActiveIndex hΩ_bdd hκ o, ∫ x' in gridElem Ω κ o j.1, f x' := by
  let U := ⋃ j ∈ activeFinset hΩ_bdd hκ o, gridElem Ω κ o j
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j
  have hU_sub : U ⊆ Ω := iUnion₂_subset fun j _ ↦ gridElem_def Ω κ o j ▸ inter_subset_left
  have hdiff_null : volume (Ω \ U) = 0 := by
    have hm := (ae_restrict_iff' hΩ_meas).mp (ae_mem_activeFinset_of_mem hΩ_meas hΩ_bdd hκ o)
    rw [ae_iff] at hm
    exact (show Ω \ U = {x | ¬ (x ∈ Ω → ∃ i : ActiveIndex hΩ_bdd hκ o,
      x ∈ gridElem Ω κ o i.1)} by ext x; simp [U]) ▸ hm
  have hunion : U ∪ (Ω \ U) = Ω := union_sdiff_cancel hU_sub
  conv_lhs => rw [← hunion]
  rw [setIntegral_union disjoint_sdiff_self_right
    (hΩ_meas.diff hU_meas) (hf.mono_set hU_sub) (hf.mono_set sdiff_subset),
    setIntegral_measure_zero f hdiff_null, add_zero,
    integral_biUnion_finset (activeFinset hΩ_bdd hκ o)
      (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j)
      (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o hjk)
      (fun j _ ↦ hf.mono_set (gridElem_def Ω κ o j ▸ inter_subset_left)),
    ← Finset.sum_coe_sort (activeFinset hΩ_bdd hκ o) (fun j ↦ ∫ x' in gridElem Ω κ o j, f x')]

private theorem abs_weight_sub_indicator_le_one {d : ℕ} {δ κ : ℝ}
    {o : EuclideanSpace ℝ (Fin d)} {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hw : IsPartialAreaWeights δ κ o w) (p q : Fin d → ℤ) (x x' : EuclideanSpace ℝ (Fin d)) :
    |w p q - (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x'| ≤ 1 := by
  have hw0 := hw.nonneg p q; have hw1 := hw.le_one p q
  have hi0 : 0 ≤ (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x' :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) x'
  have hi1 : (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x' ≤ 1 := by
    by_cases hmem : x' ∈ Metric.ball x δ <;> simp [hmem]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem abs_weight_sub_ball_indicator_le {d : ℕ} {δ κ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ_bdd : Bornology.IsBounded Ω} (hκ : 0 < κ)
    {o : EuclideanSpace ℝ (Fin d)} {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hw : IsPartialAreaWeights δ κ o w) {i j : ActiveIndex hΩ_bdd hκ o}
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1)
    (hx' : x' ∈ gridElem Ω κ o j.1) :
    |w i.1 j.1 - (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x'| ≤
      (Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
        Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)).indicator (fun _ ↦ (1 : ℝ)) x' := by
  classical
  let s := 3 / 2 * Real.sqrt d * κ
  have hxi := norm_sub_gridCenter_le hκ (gridElem_def Ω κ o i.1 ▸ hx).2
  have hxj := norm_sub_gridCenter_le hκ (gridElem_def Ω κ o j.1 ▸ hx').2
  by_cases hx'A : x' ∈ Metric.ball x (δ + s) \ Metric.ball x (δ - s)
  · rw [indicator_of_mem hx'A]; exact abs_weight_sub_indicator_le_one hw i.1 j.1 x x'
  · rw [indicator_of_notMem hx'A]
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, not_and, not_lt] at hx'A
    by_cases hlt : ‖x' - x‖ < δ - s
    · have hball : x' ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp [s] at hlt
        linarith [mul_nonneg (Real.sqrt_nonneg d) hκ.le]
      have htri : ‖gridCenter κ o i.1 - gridCenter κ o j.1‖ ≤
          ‖x - gridCenter κ o i.1‖ + ‖x' - x‖ + ‖x' - gridCenter κ o j.1‖ := by
        rw [show gridCenter κ o i.1 - gridCenter κ o j.1 =
            -(x - gridCenter κ o i.1) - (x' - x) + (x' - gridCenter κ o j.1) by abel]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans_eq (by rw [norm_neg])) le_rfl)
      rw [indicator_of_mem hball,
        hw.one_of_le i.1 j.1 (by dsimp [s] at hlt; linarith), sub_self, abs_zero]
    · push Not at hlt
      have hge : δ + s ≤ ‖x' - x‖ := by
        by_contra hlt_add; push Not at hlt_add; exact hx'A hlt_add hlt
      have hnball : x' ∉ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt]; dsimp [s] at hge
        linarith [mul_nonneg (Real.sqrt_nonneg d) hκ.le]
      have htri : ‖x' - x‖ ≤ ‖gridCenter κ o i.1 - gridCenter κ o j.1‖ +
          ‖x - gridCenter κ o i.1‖ + ‖x' - gridCenter κ o j.1‖ := by
        rw [show x' - x = (gridCenter κ o j.1 - gridCenter κ o i.1) -
            (x - gridCenter κ o i.1) + (x' - gridCenter κ o j.1) by abel]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans_eq (by rw [norm_sub_rev])) le_rfl)
      rw [indicator_of_notMem hnball,
        hw.zero_of_ge i.1 j.1 (by dsimp [s] at hge; linarith), sub_self, abs_zero]

private theorem integrableOn_abs_weight_sub_indicator_mul {d : ℕ} {δ κ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ_bdd : Bornology.IsBounded Ω} (hκ : 0 < κ)
    {o : EuclideanSpace ℝ (Fin d)} {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hw : IsPartialAreaWeights δ κ o w) (i j : ActiveIndex hΩ_bdd hκ o)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IntegrableOn (fun x' ↦ |w i.1 j.1 - (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x'| * c)
      (gridElem Ω κ o j.1) := by
  classical
  refine integrableOn_gridElem_of_bound hΩ_bdd κ o j.1 ((continuous_abs.measurable.comp
    (measurable_const.sub (measurable_const.indicator measurableSet_ball))).mul_const
    c).aestronglyMeasurable.restrict 1 fun x' ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hc0)]
  exact (mul_le_mul_of_nonneg_right (abs_weight_sub_indicator_le_one hw i.1 j.1 x x') hc0).trans_eq
    (one_mul c) |>.trans hc1

private theorem sum_setIntegral_abs_weight_sub_indicator_le {d : ℕ} {δ κ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
    (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridElem Ω κ o i.1) (c : ActiveIndex hΩ_bdd hκ o → ℝ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1) :
    ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
        |w i.1 j.1 - (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x'| * c j ≤
      Measure.real volume (Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
        Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)) := by
  classical
  let Ann := Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
    Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)
  have hAnn_meas : MeasurableSet Ann := measurableSet_ball.diff measurableSet_ball
  have hAnn_int : Integrable (Ann.indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff hAnn_meas).mpr (integrableOn_const
      (hs := ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
      (hC := ENNReal.coe_ne_top))
  refine (Finset.sum_le_sum fun j _ ↦ setIntegral_mono_on
    (integrableOn_abs_weight_sub_indicator_mul hκ hw i j x (c j) (hc j).1 (hc j).2)
    hAnn_int.integrableOn (measurableSet_gridElem hΩ_meas κ o j.1) fun _ hx' ↦
    (mul_le_of_le_one_right (abs_nonneg _) (hc j).2).trans
      (abs_weight_sub_ball_indicator_le hκ hw hx hx')).trans ?_
  rw [sum_erase_activeIndex hΩ_bdd hκ o i
      (fun j ↦ ∫ x' in gridElem Ω κ o j, Ann.indicator (fun _ ↦ (1 : ℝ)) x'),
    ← integral_biUnion_finset _ (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j)
      (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o hjk)
      (fun _ _ ↦ hAnn_int.integrableOn)]
  exact (setIntegral_le_integral hAnn_int
    (Eventually.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one))).trans_eq
    (by rw [integral_indicator hAnn_meas, setIntegral_const, smul_eq_mul, mul_one])

/-- Horizon-ball quadrature volume comparison (`cnt/fulldiscr.tex:289`):
$|\mathrm{vol}(\Omega \cap B_\delta(x)) - \sum_{j \ne i} w_{ij} V_j| \le
\mathrm{vol}(B_{\delta + \frac{3}{2}\sqrt{d}\kappa}(x) \setminus
B_{\delta - \frac{3}{2}\sqrt{d}\kappa}(x)) + \kappa^d$ for all $x \in \Omega_i$. -/
theorem abs_volume_inter_ball_sub_sum_weights_le {d : ℕ} {δ κ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
    (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridElem Ω κ o i.1) :
    |Measure.real volume (Ω ∩ Metric.ball x δ) -
        ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1| ≤
      Measure.real volume (Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
        Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)) + κ ^ d := by
  classical
  let ind : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ))
  have hint_ind : IntegrableOn ind Ω :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := ENNReal.coe_ne_top))).integrableOn
  have hsub_eq : Measure.real volume (Ω ∩ Metric.ball x δ) -
      ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 =
      (∫ x' in gridElem Ω κ o i.1, ind x') +
        ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1, (ind x' - w i.1 j.1) := by
    have hvol : Measure.real volume (Ω ∩ Metric.ball x δ) =
        (∫ x' in gridElem Ω κ o i.1, ind x') +
          ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1, ind x' := by
      have h1 : Measure.real volume (Ω ∩ Metric.ball x δ) =
          ∫ x' in Ω, (Metric.ball x δ).indicator (fun _ ↦ (1 : ℝ)) x' := by
        rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
      have h2 := setIntegral_activeFinset_eq hΩ_meas hΩ_bdd hκ o hint_ind
      rw [h1, h2, ← Finset.add_sum_erase Finset.univ (fun j : ActiveIndex hΩ_bdd hκ o ↦
        ∫ x' in gridElem Ω κ o j.1, ind x') (Finset.mem_univ i)]
    have hw_eq : (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1) =
        ∑ j ∈ Finset.univ.erase i, ∫ _ in gridElem Ω κ o j.1, w i.1 j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_comm, ← elemVol_def]
    rw [hvol, hw_eq, add_sub_assoc, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (integral_sub
      (hint_ind.mono_set (gridElem_def Ω κ o j.1 ▸ inter_subset_left))
      (integrableOn_const (hs := volume_gridElem_ne_top Ω κ o j.1)
        (hC := ENNReal.coe_ne_top))).symm
  have hdiag : |∫ x' in gridElem Ω κ o i.1, ind x'| ≤ κ ^ d := by
    rw [show (∫ x' in gridElem Ω κ o i.1, ind x') =
        Measure.real volume (gridElem Ω κ o i.1 ∩ Metric.ball x δ) from by
        dsimp [ind]; rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
          mul_one],
      abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono inter_subset_left (volume_gridElem_ne_top Ω κ o i.1)).trans
      (by rw [← elemVol_def]; exact elemVol_le_pow Ω hκ o i.1)
  have hoff : |∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1, (ind x' - w i.1 j.1)| ≤
      Measure.real volume (Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
        Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (Eventually.of_forall fun x' ↦ by
        simp only [ind, abs_sub_comm, mul_one]))).trans
      (sum_setIntegral_abs_weight_sub_indicator_le hΩ_meas hΩ_bdd hκ o hw i hx
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)))
  rw [hsub_eq]; exact (abs_add_le _ _).trans (by linarith)

/-- Linear-in-$\kappa$ constant $C_{\mathrm{vol}}$ in the horizon-ball quadrature volume comparison
when $\kappa \le \frac{2\delta}{3\sqrt{d}}$. -/
noncomputable def volApproxConst (d : ℕ) (δ : ℝ) : ℝ :=
  2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
      Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (3 / 2 * Real.sqrt d) +
    (2 * δ / (3 * Real.sqrt d)) ^ (d - 1)

/-- Explicit formula for `volApproxConst`. -/
theorem volApproxConst_def (d : ℕ) (δ : ℝ) :
    volApproxConst d δ = 2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
        Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (3 / 2 * Real.sqrt d) + (2 * δ / (3 * Real.sqrt d)) ^ (d - 1) := by rfl

/-- Strict positivity $0 < C_{\mathrm{vol}}$ for $d \ge 2$ and $\delta > 0$. -/
theorem volApproxConst_pos {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    0 < volApproxConst d δ := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hterm1 : 0 ≤ 2 * (d : ℝ) * (2 * δ) ^ (d - 1) *
      Measure.real volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (3 / 2 * Real.sqrt d) :=
    mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by positivity)
  have hterm2 : 0 < (2 * δ / (3 * Real.sqrt d)) ^ (d - 1) := pow_pos (by positivity) (d - 1)
  rw [volApproxConst_def]; linarith

private theorem volume_ball_diff_add_pow_le {d : ℕ} (hd : 2 ≤ d) {δ κ : ℝ} (hδ : 0 < δ)
    (hκ : 0 < κ) (hκ_le : κ ≤ 2 * δ / (3 * Real.sqrt d)) (x : EuclideanSpace ℝ (Fin d)) :
    Measure.real volume (Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
        Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)) + κ ^ d ≤ volApproxConst d δ * κ := by
  have : NeZero d := ⟨by omega⟩
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hs_le : 3 / 2 * Real.sqrt d * κ ≤ δ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 3 * Real.sqrt d)).mp hκ_le; linarith
  have hann := volume_real_ball_diff_ball_le x hδ (by positivity) hs_le
  have hpow : κ ^ d ≤ (2 * δ / (3 * Real.sqrt d)) ^ (d - 1) * κ := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hd1, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ.le hκ_le (d - 1)) hκ.le
  rw [volApproxConst_def]; exact (add_le_add hann hpow).trans_eq (by ring)

/-- Linear $O(\kappa)$ horizon-ball quadrature volume bound
$|\mathrm{vol}(\Omega \cap B_\delta(x)) - \sum_{j \ne i} w_{ij} V_j| \le C_{\mathrm{vol}} \kappa$
for $d \ge 2$, $\delta > 0$, and $0 < \kappa \le \frac{2\delta}{3\sqrt{d}}$. -/
theorem abs_volume_inter_ball_sub_sum_weights_le_mul {d : ℕ} (hd : 2 ≤ d) {δ κ : ℝ}
    (hδ : 0 < δ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (hκ_le : κ ≤ 2 * δ / (3 * Real.sqrt d))
    (o : EuclideanSpace ℝ (Fin d)) {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hw : IsPartialAreaWeights δ κ o w) (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1) :
    |Measure.real volume (Ω ∩ Metric.ball x δ) -
        ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1| ≤ volApproxConst d δ * κ :=
  (abs_volume_inter_ball_sub_sum_weights_le hΩ_meas hΩ_bdd hκ o hw i hx).trans
    (volume_ball_diff_add_pow_le hd hδ hκ hκ_le x)

/-- Uniform lower bound $\sum_{j \ne i} w_{ij} V_j \ge c_{\mathrm{ICC}} / 2 > 0$ on the discrete
quadrature weight sum once $C_{\mathrm{vol}} \kappa \le c_{\mathrm{ICC}} / 2$. -/
theorem sum_weights_elemVol_ge_of_cone {d : ℕ} (hd : 2 ≤ d) {δ κ c_ICC : ℝ}
    (hδ : 0 < δ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hvol_lo : ∀ y ∈ Ω, c_ICC ≤ Measure.real volume (Ω ∩ Metric.ball y δ))
    (hκ : 0 < κ) (hκ_le : κ ≤ 2 * δ / (3 * Real.sqrt d))
    (hκ_icc : volApproxConst d δ * κ ≤ c_ICC / 2) (o : EuclideanSpace ℝ (Fin d))
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
    (i : ActiveIndex hΩ_bdd hκ o) :
    c_ICC / 2 ≤ ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 := by
  obtain ⟨x, hx⟩ := nonempty_gridElem_of_activeIndex i
  have hlo := hvol_lo x (gridElem_def Ω κ o i.1 ▸ hx).1
  have hdiff := (abs_sub_le_iff.mp
    (abs_volume_inter_ball_sub_sum_weights_le_mul hd hδ hΩ_meas hΩ_bdd hκ hκ_le o hw i hx)).1
  linarith

/-- Linear $O(\kappa)$ inverse-volume approximation bound (`cnt/fulldiscr.tex:293`)
$\left|\mathrm{vol}(\Omega \cap B_\delta(x))^{-1} - (\sum_{j \ne i} w_{ij} V_j)^{-1}\right| \le
\frac{2 C_{\mathrm{vol}}}{c_{\mathrm{ICC}}^2} \kappa$. -/
theorem abs_inv_volume_sub_inv_sum_weights_le {d : ℕ} (hd : 2 ≤ d) {δ κ c_ICC : ℝ}
    (hδ : 0 < δ) (hc_icc : 0 < c_ICC) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hvol_lo : ∀ y ∈ Ω, c_ICC ≤ Measure.real volume (Ω ∩ Metric.ball y δ))
    (hκ : 0 < κ) (hκ_le : κ ≤ 2 * δ / (3 * Real.sqrt d))
    (hκ_icc : volApproxConst d δ * κ ≤ c_ICC / 2) (o : EuclideanSpace ℝ (Fin d))
    {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
    (i : ActiveIndex hΩ_bdd hκ o) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ gridElem Ω κ o i.1) :
    |(Measure.real volume (Ω ∩ Metric.ball x δ))⁻¹ -
        (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1)⁻¹| ≤
      (2 * volApproxConst d δ / c_ICC ^ 2) * κ := by
  let a := Measure.real volume (Ω ∩ Metric.ball x δ)
  let b := ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1
  have ha_lo : c_ICC ≤ a := hvol_lo x (gridElem_def Ω κ o i.1 ▸ hx).1
  have ha_pos : 0 < a := hc_icc.trans_le ha_lo
  have hb_lo := sum_weights_elemVol_ge_of_cone hd hδ hΩ_meas hΩ_bdd hvol_lo hκ hκ_le hκ_icc o hw i
  have hb_pos : 0 < b := (half_pos hc_icc).trans_le hb_lo
  have hdiff := abs_volume_inter_ball_sub_sum_weights_le_mul hd hδ hΩ_meas hΩ_bdd hκ hκ_le o hw i hx
  rw [show |(Measure.real volume (Ω ∩ Metric.ball x δ))⁻¹ -
      (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1)⁻¹| = |a⁻¹ - b⁻¹| from rfl,
    show a⁻¹ - b⁻¹ = (b - a) / (a * b) from by field_simp [ha_pos.ne', hb_pos.ne'],
    abs_div, abs_of_pos (mul_pos ha_pos hb_pos), abs_sub_comm]
  exact ((div_le_div_of_nonneg_right hdiff (mul_pos ha_pos hb_pos).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (volApproxConst_pos hd hδ).le hκ.le)
      (mul_pos hc_icc (half_pos hc_icc))
      (mul_le_mul ha_lo hb_lo (half_pos hc_icc).le ha_pos.le))).trans_eq
    (by field_simp [hc_icc.ne'])

private theorem abs_damageFunc_jointHistStretch_historyShift_sub_discr_le {d : ℕ} {T : ℝ}
    (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (th : StretchThresholds) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : n ≤ N)
    (u_cont : C(Icc (0 : ℝ) T, SpatialLp d Ω)) {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu_lip : ∀ t t' : Icc (0 : ℝ) T, ‖u_cont t - u_cont t'‖ ≤ L_u * |t.1 - t'.1|)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) {i j : ActiveIndex hΩ_bdd hκ o} (hne : i ≠ j) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1), ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
      |damageFunc th (jointHistStretch (historyShift u_cont (gridTime hT.le hN n)) x' x) -
          damageFunc th (Finset.sup' (Finset.range (n + 1)) (by simp)
            (fun k ↦ discrStretch (u_seq k) i j))| ≤
        (Real.sqrt d * constitutiveLipConst th / ‖x' - x‖) *
          (2 * (L_u * (T / N) + Finset.sup' (Finset.range (n + 1)) (by simp)
            (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖)) +
            (th.sPos1 + 2) * ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < T / N := div_pos hT hNpos
  let K := Finset.range (n + 1)
  let e_max := K.sup' (by simp [K])
    (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖)
  let E := L_u * (T / N) + e_max
  have htn_eq : (gridTime hT.le hN n).1 = (n : ℝ) * (T / N) := gridTime_val_of_le hT.le hN hn
  have htn_le : (gridTime hT.le hN n).1 ≤ T := (gridTime hT.le hN n).2.2
  have htn_nn : 0 ≤ (gridTime hT.le hN n).1 := (gridTime hT.le hN n).2.1
  have happrox_at : ∀ k ∈ K, ∀ τ : Icc (0 : ℝ) T, |τ.1 - (gridTime hT.le hN k).1| ≤ T / N →
      ‖embedOp hΩ_meas hΩ_bdd hκ o (u_seq k) - u_cont τ‖ ≤ E := fun k hk τ hdt ↦ by
    have hek := (norm_sub_rev _ _).trans_le (Finset.le_sup' (f := fun l ↦
      ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖) hk)
    have hul : ‖u_cont (gridTime hT.le hN k) - u_cont τ‖ ≤ L_u * (T / N) :=
      (hu_lip _ _).trans (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hdt hL_u)
    linarith [norm_sub_le_norm_sub_add_norm_sub (embedOp hΩ_meas hΩ_bdd hκ o (u_seq k))
      (u_cont (gridTime hT.le hN k)) (u_cont τ)]
  have hge_step : ∀ k ∈ K, ∀ (s : ℝ), -(gridTime hT.le hN n).1 ≤ s → s ≤ 0 →
      |s + (gridTime hT.le hN n).1 - (gridTime hT.le hN k).1| ≤ T / N →
      ∃ hs : s ∈ Icc (-T) 0, ‖embedOp hΩ_meas hΩ_bdd hκ o (u_seq k) -
        historyShift u_cont (gridTime hT.le hN n) ⟨s, hs⟩‖ ≤ E := fun k hk s hs_ge hs_le hdt ↦
    ⟨⟨by linarith, hs_le⟩, by
      rw [historyShift_apply_of_ge u_cont (gridTime hT.le hN n) hs_ge]
      exact happrox_at k hk ⟨s + (gridTime hT.le hN n).1, by linarith, by linarith⟩ hdt⟩
  have hcover : ∀ s : Icc (-T) (0 : ℝ), ∃ k ∈ K,
      ‖embedOp hΩ_meas hΩ_bdd hκ o (u_seq k) -
        historyShift u_cont (gridTime hT.le hN n) s‖ ≤ E := fun s ↦ by
    rcases le_total s.1 (-(gridTime hT.le hN n).1) with hs_le | hs_ge
    · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
      rw [historyShift_apply_of_le u_cont (gridTime hT.le hN n) hs_le]
      exact happrox_at 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)) ⟨0, le_rfl, hT.le⟩
        (by simp [hh.le])
    · let τ := s.1 + (gridTime hT.le hN n).1
      have hτ_nn : 0 ≤ τ := by linarith
      let k := min n ⌊τ / (T / N)⌋₊
      have hk_le_n : k ≤ n := min_le_left _ _
      have hkK : k ∈ K := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_n)
      obtain ⟨_, hbd⟩ := hge_step k hkK s.1 hs_ge s.2.2 (by
        change |τ - (gridTime hT.le hN k).1| ≤ T / N
        rw [gridTime_val_of_le hT.le hN (hk_le_n.trans hn)]
        by_cases hfl : ⌊τ / (T / N)⌋₊ ≤ n
        · dsimp [k]; rw [min_eq_right hfl]
          have hlo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hτ_nn hh.le))
          have hhi := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (τ / (T / N)))
          rw [abs_of_nonneg (by linarith)]; linarith
        · push Not at hfl
          have hτ_eq := le_antisymm (by dsimp [τ]; rw [← htn_eq]; linarith [s.2.2])
            ((le_div_iff₀ hh).mp ((Nat.cast_le.mpr (le_of_lt hfl)).trans
              (Nat.floor_le (div_nonneg hτ_nn hh.le))))
          dsimp [k]; rw [min_eq_left (le_of_lt hfl), hτ_eq, sub_self, abs_zero]; exact hh.le)
      exact ⟨k, hkK, hbd⟩
  have hpos : ∀ k ∈ K, ∃ J : Set ℝ, J ⊆ Icc (-T) (0 : ℝ) ∧ MeasurableSet J ∧
      μTime T J ≠ 0 ∧ ∀ s ∈ J, ∃ hs : s ∈ Icc (-T) (0 : ℝ),
        ‖embedOp hΩ_meas hΩ_bdd hκ o (u_seq k) -
          historyShift u_cont (gridTime hT.le hN n) ⟨s, hs⟩‖ ≤ E := fun k hk ↦ by
    have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htk := gridTime_val_of_le hT.le hN (hk_le_n.trans hn)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · let b₀ := min 0 (-(gridTime hT.le hN n).1 + T / N)
      have hJ_sub : Icc (-T) b₀ ⊆ Icc (-T) 0 := Icc_subset_Icc le_rfl (min_le_left _ _)
      refine ⟨Icc (-T) b₀, hJ_sub, measurableSet_Icc, ?_, fun s hs ↦ ?_⟩
      · have hb₀_gt : -T < b₀ := lt_min (by linarith) (by linarith)
        rw [μTime_def, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hJ_sub,
          Real.volume_Icc]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      · rcases le_total s (-(gridTime hT.le hN n).1) with hs_le | hs_ge
        · exact ⟨hJ_sub hs, by
            rw [historyShift_apply_of_le u_cont (gridTime hT.le hN n) hs_le]
            exact happrox_at 0 hk ⟨0, le_rfl, hT.le⟩ (by simp [hh.le])⟩
        · have hsb := hs.2.trans (min_le_right _ _)
          exact hge_step 0 hk s hs_ge (hJ_sub hs).2 (by
            rw [htk, Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg (by linarith)]; linarith)
    · let a := -(gridTime hT.le hN n).1 + ((k - 1 : ℕ) : ℝ) * (T / N)
      let b := -(gridTime hT.le hN n).1 + (k : ℝ) * (T / N)
      have hkm1 : 0 ≤ ((k - 1 : ℕ) : ℝ) * (T / N) := by positivity
      have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk_le_n
      have hJ_sub : Icc a b ⊆ Icc (-T) 0 :=
        Icc_subset_Icc (by dsimp [a]; linarith) (by dsimp [b]; rw [htn_eq]; nlinarith)
      refine ⟨Icc a b, hJ_sub, measurableSet_Icc, ?_, fun s hs ↦ hge_step k hk s
        (by dsimp [a] at hs; linarith [hs.1]) (hJ_sub hs).2 (by
          have hlo : ((k - 1 : ℕ) : ℝ) * (T / N) ≤ s + (gridTime hT.le hN n).1 := by
            dsimp [a] at hs; linarith [hs.1]
          have hhi : s + (gridTime hT.le hN n).1 ≤ (k : ℝ) * (T / N) := by
            dsimp [b] at hs; linarith [hs.2]
          rw [Nat.cast_pred hk_pos] at hlo; rw [htk, abs_le]; exact ⟨by linarith, by linarith⟩)⟩
      rw [μTime_def, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hJ_sub,
        Real.volume_Icc, show b - a = T / N by dsimp [a, b]; rw [Nat.cast_pred hk_pos]; ring]
      exact (ENNReal.ofReal_pos.mpr hh).ne'
  have hmain := abs_damageFunc_jointHistStretch_sub_le_of_bounds hT hΩ_meas th
    (historyShift u_cont (gridTime hT.le hN n)) hne K (by simp [K]) u_seq E hcover hpos
  have hsup_eq : sSup ((fun k ↦ discrStretch (u_seq k) i j) '' (K : Set ℕ)) =
      Finset.sup' K (by simp [K]) (fun k ↦ discrStretch (u_seq k) i j) :=
    (Finset.sup'_eq_csSup_image K (by simp [K]) (fun k ↦ discrStretch (u_seq k) i j)).symm
  simpa only [hsup_eq] using hmain

/-- Time-step error prefactor in the integrity approximation bound. -/
noncomputable def integrityErrTimeConst (d : ℕ) (δ T : ℝ) (th : StretchThresholds)
    (c_ICC L_u : ℝ) : ℝ :=
  c_ICC⁻¹ * (2 * Real.sqrt d * constitutiveLipConst th *
    (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖ζ‖⁻¹) * L_u * T)

/-- Discrete trajectory error prefactor in the integrity approximation bound. -/
noncomputable def integrityErrDiscrConst (d : ℕ) (δ : ℝ) (th : StretchThresholds)
    (c_ICC : ℝ) : ℝ :=
  c_ICC⁻¹ * (2 * Real.sqrt d * constitutiveLipConst th *
    (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖ζ‖⁻¹))

/-- Spatial mesh-size error prefactor in the integrity approximation bound. -/
noncomputable def integrityErrMeshConst (d : ℕ) (δ : ℝ) (th : StretchThresholds)
    (c_ICC : ℝ) : ℝ :=
  c_ICC⁻¹ * (Real.sqrt d * constitutiveLipConst th * (th.sPos1 + 2) *
    (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖ζ‖⁻¹) + 3 * volApproxConst d δ)

private theorem integrityErrTimeConst_nonneg (d : ℕ) (δ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (th : StretchThresholds) {c_ICC L_u : ℝ} (hc : 0 ≤ c_ICC) (hL : 0 ≤ L_u) :
    0 ≤ integrityErrTimeConst d δ T th c_ICC L_u := by
  have := constitutiveLipConst_pos th; have := setIntegral_ball_zero_inv_norm_nonneg d δ
  dsimp [integrityErrTimeConst]; positivity

private theorem integrityErrDiscrConst_nonneg (d : ℕ) (δ : ℝ) (th : StretchThresholds)
    {c_ICC : ℝ} (hc : 0 ≤ c_ICC) : 0 ≤ integrityErrDiscrConst d δ th c_ICC := by
  have := constitutiveLipConst_pos th; have := setIntegral_ball_zero_inv_norm_nonneg d δ
  dsimp [integrityErrDiscrConst]; positivity

private theorem integrityErrMeshConst_nonneg {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (th : StretchThresholds) {c_ICC : ℝ} (hc : 0 ≤ c_ICC) :
    0 ≤ integrityErrMeshConst d δ th c_ICC := by
  have := constitutiveLipConst_pos th; have := th.sPos1_add_two_pos
  have := setIntegral_ball_zero_inv_norm_nonneg d δ; have := volApproxConst_pos hd hδ
  dsimp [integrityErrMeshConst]; positivity

private theorem abs_inv_mul_sub_inv_mul_le {a b c_ICC : ℝ} (A B : ℝ) (ha : c_ICC ≤ a)
    (hc : 0 < c_ICC) (hb : 0 < b) (hB0 : 0 ≤ b⁻¹ * B) (hB1 : b⁻¹ * B ≤ 1) :
    |a⁻¹ * A - b⁻¹ * B| ≤ c_ICC⁻¹ * (|A - B| + |a - b|) := by
  have ha_pos : 0 < a := hc.trans_le ha
  have hid : a⁻¹ * A - b⁻¹ * B = a⁻¹ * ((A - B) + (b - a) * (b⁻¹ * B)) := by
    field_simp [ha_pos.ne', hb.ne']; ring
  rw [hid, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
  have h1 : |(A - B) + (b - a) * (b⁻¹ * B)| ≤ |A - B| + |a - b| := by
    calc |(A - B) + (b - a) * (b⁻¹ * B)| ≤ |A - B| + |(b - a) * (b⁻¹ * B)| := abs_add_le _ _
      _ = |A - B| + |a - b| * |b⁻¹ * B| := by rw [abs_mul, abs_sub_comm b a]
      _ ≤ |A - B| + |a - b| * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg hB0]; exact hB1) (abs_nonneg _))
      _ = |A - B| + |a - b| := by rw [mul_one]
  exact mul_le_mul (inv_anti₀ hc ha) h1 (abs_nonneg _) (inv_nonneg.mpr hc.le)

private theorem abs_integral_damage_sub_sum_le {d : ℕ} (hd : 2 ≤ d) {δ κ : ℝ} (hδ : 0 < δ)
    (th : StretchThresholds) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hκ : 0 < κ) (hκ_le : κ ≤ 2 * δ / (3 * Real.sqrt d))
    (o : EuclideanSpace ℝ (Fin d)) {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hw : IsPartialAreaWeights δ κ o w) (i : ActiveIndex hΩ_bdd hκ o)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridElem Ω κ o i.1)
    {J_cont : EuclideanSpace ℝ (Fin d) → ℝ} (hJ_aem : AEMeasurable J_cont (volume.restrict Ω))
    (D_disc : ActiveIndex hΩ_bdd hκ o → ℝ) (E : ℝ) (hE_nn : 0 ≤ E)
    (hx_dam : ∀ j ∈ (Finset.univ.erase i : Finset (ActiveIndex hΩ_bdd hκ o)),
      ∀ᵐ x' ∂volume.restrict (gridElem Ω κ o j.1),
        |damageFunc th (J_cont x') - damageFunc th (D_disc j)| ≤
          (Real.sqrt d * constitutiveLipConst th / ‖x' - x‖) * (2 * E + (th.sPos1 + 2) *
            ‖WithLp.ofLp (gridCenter κ o j.1 - gridCenter κ o i.1 - x' + x)‖)) :
    |(∫ x' in Ω ∩ Metric.ball x δ, damageFunc th (J_cont x')) -
        ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 * damageFunc th (D_disc j)| ≤
      (Real.sqrt d * constitutiveLipConst th * (2 * E + (th.sPos1 + 2) * κ)) *
        (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖ζ‖⁻¹) +
        2 * (volApproxConst d δ * κ) := by
  classical
  let D_cont : EuclideanSpace ℝ (Fin d) → ℝ := fun x' ↦ damageFunc th (J_cont x')
  let ind : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball x δ).indicator
  let ind1 : EuclideanSpace ℝ (Fin d) → ℝ := ind (fun _ ↦ (1 : ℝ))
  have hD_meas : AEMeasurable D_cont (volume.restrict Ω) :=
    (continuous_damageFunc th).measurable.comp_aemeasurable hJ_aem
  have h1_int_Ω : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) Ω :=
    integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne) (hC := ENNReal.coe_ne_top)
  have hD_int_Ω : IntegrableOn (ind D_cont) Ω :=
    h1_int_Ω.mono' (hD_meas.indicator measurableSet_ball).aestronglyMeasurable
      (Eventually.of_forall fun x' ↦ by
        dsimp [ind]; rw [indicator_apply]; split_ifs
        · rw [abs_of_nonneg (damageFunc_nonneg th _)]; exact damageFunc_le_one th _
        · simp)
  have hAB_eq : (∫ x' in Ω ∩ Metric.ball x δ, D_cont x') -
      (∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 * damageFunc th (D_disc j)) =
      (∫ x' in gridElem Ω κ o i.1, ind D_cont x') +
        ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
          (ind (fun x' ↦ D_cont x' - damageFunc th (D_disc j)) x' +
            (ind1 x' - w i.1 j.1) * damageFunc th (D_disc j)) := by
    have hA : (∫ x' in Ω ∩ Metric.ball x δ, D_cont x') =
        (∫ x' in gridElem Ω κ o i.1, ind D_cont x') +
          ∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1, ind D_cont x' := by
      rw [← setIntegral_indicator measurableSet_ball,
        setIntegral_activeFinset_eq hΩ_meas hΩ_bdd hκ o hD_int_Ω,
        ← Finset.add_sum_erase Finset.univ (fun j : ActiveIndex hΩ_bdd hκ o ↦
          ∫ x' in gridElem Ω κ o j.1, ind D_cont x') (Finset.mem_univ i)]
    have hB : (∑ j ∈ Finset.univ.erase i,
        w i.1 j.1 * elemVol Ω κ o j.1 * damageFunc th (D_disc j)) =
        ∑ j ∈ Finset.univ.erase i,
          ∫ _ in gridElem Ω κ o j.1, w i.1 j.1 * damageFunc th (D_disc j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [setIntegral_const, smul_eq_mul, ← elemVol_def]; ring
    rw [hA, hB, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← integral_sub (hD_int_Ω.mono_set (gridElem_def Ω κ o j.1 ▸ inter_subset_left))
      (integrableOn_const (hs := volume_gridElem_ne_top Ω κ o j.1) (hC := ENNReal.coe_ne_top))]
    exact integral_congr_ae (Eventually.of_forall fun x' ↦ by
      by_cases hx'B : x' ∈ Metric.ball x δ
      · simp only [ind, ind1, indicator_of_mem hx'B]; ring
      · simp only [ind, ind1, indicator_of_notMem hx'B]; ring)
  have hdiag_le : |∫ x' in gridElem Ω κ o i.1, ind D_cont x'| ≤ κ ^ d := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono_ae
      (hD_int_Ω.mono_set (gridElem_def Ω κ o i.1 ▸ inter_subset_left)).abs
      (h1_int_Ω.mono_set (gridElem_def Ω κ o i.1 ▸ inter_subset_left))
      (Eventually.of_forall fun x' ↦ by
        change |(Metric.ball x δ).indicator D_cont x'| ≤ 1; rw [indicator_apply]; split_ifs
        · rw [abs_of_nonneg (damageFunc_nonneg th _)]; exact damageFunc_le_one th _
        · simp)).trans ?_)
    rw [setIntegral_const, smul_eq_mul, mul_one, ← elemVol_def]; exact elemVol_le_pow Ω hκ o i.1
  let M_err := Real.sqrt d * constitutiveLipConst th * (2 * E + (th.sPos1 + 2) * κ)
  have hM_nn : 0 ≤ M_err := by
    have := constitutiveLipConst_pos th; have := th.sPos1_add_two_pos; positivity
  have hinv_ball_int : Integrable (ind fun x' ↦ M_err * (‖x' - x‖)⁻¹) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((integrableOn_ball_inv_norm hd x δ).const_mul M_err)
  have hint_f1 : ∀ j : ActiveIndex hΩ_bdd hκ o,
      IntegrableOn (ind fun x' ↦ D_cont x' - damageFunc th (D_disc j)) (gridElem Ω κ o j.1) :=
    fun j ↦ integrableOn_gridElem_of_bound hΩ_bdd κ o j.1 (((hD_meas.mono_measure
      (Measure.restrict_mono (gridElem_def Ω κ o j.1 ▸ inter_subset_left) le_rfl)).sub_const
      _).indicator measurableSet_ball).aestronglyMeasurable 1 fun x' ↦ by
      dsimp [ind]; rw [indicator_apply]; split_ifs
      · have := damageFunc_nonneg th (J_cont x'); have := damageFunc_le_one th (J_cont x')
        have := damageFunc_nonneg th (D_disc j); have := damageFunc_le_one th (D_disc j)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · simp
  have hterm2_le : (∑ j ∈ Finset.univ.erase i,
      ∫ x' in gridElem Ω κ o j.1, |ind (fun x' ↦ D_cont x' - damageFunc th (D_disc j)) x'|) ≤
      M_err * ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖ζ‖⁻¹ := by
    refine (Finset.sum_le_sum fun j hj ↦ integral_mono_ae (hint_f1 j).abs
      hinv_ball_int.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o j.1),
        hx_dam j (Finset.mem_coe.mpr hj)] with x' hx' hdam
      by_cases hx'B : x' ∈ Metric.ball x δ
      · simp only [ind, indicator_of_mem hx'B]
        have hgeom := norm_ofLp_gridCenter_sub_le hκ
          (gridElem_def Ω κ o i.1 ▸ hx).2 (gridElem_def Ω κ o j.1 ▸ hx').2
        have hmul := add_le_add (le_refl (2 * E))
          (mul_le_mul_of_nonneg_left hgeom th.sPos1_add_two_pos.le)
        refine hdam.trans ?_
        rw [div_eq_mul_inv, mul_comm (Real.sqrt d * constitutiveLipConst th) (‖x' - x‖)⁻¹,
          mul_assoc, mul_comm (‖x' - x‖)⁻¹ _]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul
          (mul_nonneg (Real.sqrt_nonneg d) (constitutiveLipConst_pos th).le))
          (inv_nonneg.mpr (norm_nonneg _))
      · simp [ind, indicator_of_notMem hx'B]
    · rw [sum_erase_activeIndex hΩ_bdd hκ o i
          (fun j ↦ ∫ x' in gridElem Ω κ o j, ind (fun x' ↦ M_err * (‖x' - x‖)⁻¹) x'),
        ← integral_biUnion_finset _ (fun j _ ↦ measurableSet_gridElem hΩ_meas κ o j)
          (fun j _ k _ hjk ↦ pairwise_disjoint_gridElem Ω hκ o hjk)
          (fun _ _ ↦ hinv_ball_int.integrableOn)]
      exact (setIntegral_le_integral hinv_ball_int (Eventually.of_forall fun x' ↦
        indicator_nonneg (fun _ _ ↦ mul_nonneg hM_nn (inv_nonneg.mpr (norm_nonneg _))) x')).trans_eq
        (by rw [integral_indicator measurableSet_ball, integral_const_mul,
          setIntegral_ball_inv_norm_eq x δ])
  have hterm3_le : (∑ j ∈ Finset.univ.erase i,
      ∫ x' in gridElem Ω κ o j.1, |ind1 x' - w i.1 j.1| * damageFunc th (D_disc j)) ≤
      Measure.real volume (Metric.ball x (δ + 3 / 2 * Real.sqrt d * κ) \
        Metric.ball x (δ - 3 / 2 * Real.sqrt d * κ)) := by
    rw [show (∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, |ind1 x' - w i.1 j.1| * damageFunc th (D_disc j)) =
        ∑ j ∈ Finset.univ.erase i,
          ∫ x' in gridElem Ω κ o j.1, |w i.1 j.1 - ind1 x'| * damageFunc th (D_disc j)
      from Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun x' ↦
        congrArg (· * damageFunc th (D_disc j)) (abs_sub_comm _ _))]
    exact sum_setIntegral_abs_weight_sub_indicator_le hΩ_meas hΩ_bdd hκ o hw i hx
      (fun j ↦ damageFunc th (D_disc j)) (fun j ↦ ⟨damageFunc_nonneg th _, damageFunc_le_one th _⟩)
  have hsplit_sum : |∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
      (ind (fun x' ↦ D_cont x' - damageFunc th (D_disc j)) x' +
        (ind1 x' - w i.1 j.1) * damageFunc th (D_disc j))| ≤
      (∑ j ∈ Finset.univ.erase i, ∫ x' in gridElem Ω κ o j.1,
        |ind (fun x' ↦ D_cont x' - damageFunc th (D_disc j)) x'|) +
      ∑ j ∈ Finset.univ.erase i,
        ∫ x' in gridElem Ω κ o j.1, |ind1 x' - w i.1 j.1| * damageFunc th (D_disc j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ (abs_integral_le_integral_abs).trans ?_
    have hint_f2 : IntegrableOn (fun x' ↦ (ind1 x' - w i.1 j.1) * damageFunc th (D_disc j))
        (gridElem Ω κ o j.1) :=
      integrableOn_gridElem_of_bound hΩ_bdd κ o j.1 (((measurable_const.indicator
        measurableSet_ball).sub measurable_const).mul_const _).aestronglyMeasurable.restrict
        1 fun x' ↦ by
        dsimp [ind1]; rw [abs_mul, abs_of_nonneg (damageFunc_nonneg th _), abs_sub_comm]
        exact (mul_le_mul_of_nonneg_right (abs_weight_sub_indicator_le_one hw i.1 j.1 x x')
          (damageFunc_nonneg th _)).trans_eq (one_mul _) |>.trans (damageFunc_le_one th _)
    have hint_b : IntegrableOn (fun x' ↦ |ind1 x' - w i.1 j.1| * damageFunc th (D_disc j))
        (gridElem Ω κ o j.1) :=
      (integrableOn_abs_weight_sub_indicator_mul hκ hw i j x (damageFunc th (D_disc j))
        (damageFunc_nonneg th _) (damageFunc_le_one th _)).congr_fun
        (fun x' _ ↦ congrArg (· * damageFunc th (D_disc j)) (abs_sub_comm _ _))
        (measurableSet_gridElem hΩ_meas κ o j.1)
    refine (integral_mono_ae (hint_f1 j |>.add hint_f2).abs ((hint_f1 j).abs.add hint_b)
      (Eventually.of_forall fun x' ↦ (abs_add_le _ _).trans_eq (by
        congr 1; rw [abs_mul, abs_of_nonneg (damageFunc_nonneg th _)]))).trans
      (integral_add (hint_f1 j).abs hint_b).le
  have hAnn_le := volume_ball_diff_add_pow_le hd hδ hκ hκ_le x
  have htot := (hAB_eq ▸ abs_add_le _ _).trans
    (add_le_add hdiag_le (hsplit_sum.trans (add_le_add hterm2_le hterm3_le)))
  linarith [mul_nonneg (volApproxConst_pos hd hδ).le hκ.le]

section
variable {d : ℕ} (hd : 2 ≤ d) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (th : StretchThresholds)
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {c_ICC : ℝ} (hc_icc : 0 < c_ICC)
  (hvol_lo : ∀ y ∈ Ω, c_ICC ≤ Measure.real volume (Ω ∩ Metric.ball y δ))
  {κ : ℝ} (hκ : 0 < κ) (hκ_le : κ ≤ 2 * δ / (3 * Real.sqrt d))
  (hκ_icc : volApproxConst d δ * κ ≤ c_ICC / 2) (o : EuclideanSpace ℝ (Fin d))
  {w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hw : IsPartialAreaWeights δ κ o w)
  {N : ℕ} (hN : 1 ≤ N)

include hd hδ hc_icc hvol_lo hκ_le hκ_icc hw

/-- Cellwise almost-everywhere integrity approximation error bound on $\Omega_i$
(`cnt/fulldiscr.tex:298-327`). -/
theorem abs_contIntegrity_sub_discrIntegrity_ae_gridElem {n : ℕ} (hn : n ≤ N)
    (u_cont : C(Icc (0 : ℝ) T, SpatialLp d Ω)) {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu_lip : ∀ t t' : Icc (0 : ℝ) T, ‖u_cont t - u_cont t'‖ ≤ L_u * |t.1 - t'.1|)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) (i : ActiveIndex hΩ_bdd hκ o) :
    ∀ᵐ x ∂volume.restrict (gridElem Ω κ o i.1),
      |(contIntegrity th δ Ω u_cont (gridTime hT.le hN n) : EuclideanSpace ℝ (Fin d) → ℝ) x -
          (embedScalarOp hΩ_meas hΩ_bdd hκ o
            (discrIntegrity th hΩ_bdd hκ o w u_seq n) : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
        integrityErrTimeConst d δ T th c_ICC L_u * (1 / (N : ℝ)) +
          integrityErrDiscrConst d δ th c_ICC * Finset.sup' (Finset.range (n + 1)) (by simp)
            (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖) +
          integrityErrMeshConst d δ th c_ICC * κ := by
  classical
  let t_n := gridTime hT.le hN n
  let e_n := Finset.sup' (Finset.range (n + 1)) (by simp)
    (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖)
  let E := L_u * (T / N) + e_n
  have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg hL_u (by positivity)) ((norm_nonneg _).trans
    (Finset.le_sup' (f := fun l ↦ ‖u_cont (gridTime hT.le hN l) -
      embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖) (Finset.mem_range.mpr (Nat.zero_lt_succ n))))
  have hr_i : volume.restrict (gridElem Ω κ o i.1) ≤ volume.restrict Ω :=
    Measure.restrict_mono (gridElem_def Ω κ o i.1 ▸ inter_subset_left) le_rfl
  have hdamage_all := (ae_ball_iff (Finset.univ.erase i).countable_toSet).mpr fun j hj ↦
    abs_damageFunc_jointHistStretch_historyShift_sub_discr_le hT hΩ_meas hΩ_bdd hκ o th
      hN hn u_cont hL_u hu_lip u_seq (Finset.mem_erase.mp hj).1.symm
  filter_upwards [ae_restrict_mem (measurableSet_gridElem hΩ_meas κ o i.1),
    ae_mono hr_i (contIntegrity_ae_eq th δ Ω u_cont t_n),
    embedScalarOp_ae_mem_gridElem hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n) i,
    ae_mono hr_i (aemeasurable_jointHistStretch_left (historyShift u_cont t_n)),
    hdamage_all] with x hx hx_cont hx_disc hx_aem hx_dam
  rw [hx_cont, hx_disc, contIntegrityRaw_def, discrIntegrity_apply]
  let a := Measure.real volume (Ω ∩ Metric.ball x δ)
  let A := ∫ x' in Ω ∩ Metric.ball x δ,
    damageFunc th (jointHistStretch (historyShift u_cont t_n) x' x)
  let b := ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1
  let D_disc : ActiveIndex hΩ_bdd hκ o → ℝ := fun j ↦
    Finset.sup' (Finset.range (n + 1)) (by simp) (fun k ↦ discrStretch (u_seq k) i j)
  let B := ∑ j ∈ Finset.univ.erase i, w i.1 j.1 * elemVol Ω κ o j.1 * damageFunc th (D_disc j)
  have hb_pos : 0 < b := (half_pos hc_icc).trans_le
    (sum_weights_elemVol_ge_of_cone hd hδ hΩ_meas hΩ_bdd hvol_lo hκ hκ_le hκ_icc o hw i)
  have hmem_Icc := discrIntegrity_mem_Icc_of_isPartialAreaWeights th hΩ_bdd hκ o hw u_seq n i
  rw [discrIntegrity_apply] at hmem_Icc
  have hmain_inv := abs_inv_mul_sub_inv_mul_le A B
    (hvol_lo x (gridElem_def Ω κ o i.1 ▸ hx).1) hc_icc hb_pos hmem_Icc.1 hmem_Icc.2
  have hab_diff :=
    abs_volume_inter_ball_sub_sum_weights_le_mul hd hδ hΩ_meas hΩ_bdd hκ hκ_le o hw i hx
  have hAB_le := abs_integral_damage_sub_sum_le hd hδ th hΩ_meas hΩ_bdd hκ hκ_le o hw i hx
    hx_aem D_disc E hE_nn hx_dam
  calc |a⁻¹ * A - b⁻¹ * B| ≤ c_ICC⁻¹ * (|A - B| + |a - b|) := hmain_inv
    _ ≤ c_ICC⁻¹ * (((Real.sqrt d * constitutiveLipConst th * (2 * E + (th.sPos1 + 2) * κ)) *
          (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, ‖ζ‖⁻¹) +
          2 * (volApproxConst d δ * κ)) + volApproxConst d δ * κ) :=
        mul_le_mul_of_nonneg_left (add_le_add hAB_le hab_diff) (inv_nonneg.mpr hc_icc.le)
    _ = integrityErrTimeConst d δ T th c_ICC L_u * (1 / (N : ℝ)) +
          integrityErrDiscrConst d δ th c_ICC * e_n + integrityErrMeshConst d δ th c_ICC * κ := by
        dsimp [integrityErrTimeConst, integrityErrDiscrConst, integrityErrMeshConst, E]; ring

/-- Spatial $L^\infty(\Omega)$ integrity error bound at time step $t_n^N$ ($0 \le n \le N$). -/
theorem norm_contIntegrity_sub_embed_discrIntegrity_le {n : ℕ} (hn : n ≤ N)
    (u_cont : C(Icc (0 : ℝ) T, SpatialLp d Ω)) {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu_lip : ∀ t t' : Icc (0 : ℝ) T, ‖u_cont t - u_cont t'‖ ≤ L_u * |t.1 - t'.1|)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) :
    ‖contIntegrity th δ Ω u_cont (gridTime hT.le hN n) -
        embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n)‖ ≤
      integrityErrTimeConst d δ T th c_ICC L_u * (1 / (N : ℝ)) +
        integrityErrDiscrConst d δ th c_ICC * Finset.sup' (Finset.range (n + 1)) (by simp)
          (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖) +
        integrityErrMeshConst d δ th c_ICC * κ := by
  let f := contIntegrity th δ Ω u_cont (gridTime hT.le hN n)
  let g := embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq n)
  let RHS := integrityErrTimeConst d δ T th c_ICC L_u * (1 / (N : ℝ)) +
    integrityErrDiscrConst d δ th c_ICC * Finset.sup' (Finset.range (n + 1)) (by simp)
      (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖) +
    integrityErrMeshConst d δ th c_ICC * κ
  have hRHS_nn : 0 ≤ RHS := by
    have := integrityErrTimeConst_nonneg d δ hT.le th hc_icc.le hL_u
    have := integrityErrDiscrConst_nonneg d δ th hc_icc.le
    have := integrityErrMeshConst_nonneg hd hδ th hc_icc.le
    have he_nn := (norm_nonneg _).trans (Finset.le_sup' (f := fun l ↦
      ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    positivity
  refine Lp.norm_top_le_of_ae_bound hRHS_nn ?_
  have hall_i : ∀ᵐ x ∂volume, ∀ i : ActiveIndex hΩ_bdd hκ o, x ∈ gridElem Ω κ o i.1 →
      |(f : EuclideanSpace ℝ (Fin d) → ℝ) x - (g : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ RHS :=
    ae_all_iff.mpr fun i ↦ (ae_restrict_iff' (measurableSet_gridElem hΩ_meas κ o i.1)).mp
      (abs_contIntegrity_sub_discrIntegrity_ae_gridElem hd hT hδ th hΩ_meas hΩ_bdd hc_icc
        hvol_lo hκ hκ_le hκ_icc o hw hN hn u_cont hL_u hu_lip u_seq i)
  filter_upwards [Lp.coeFn_sub f g, ae_mem_activeFinset_of_mem hΩ_meas hΩ_bdd hκ o,
    ae_restrict_of_ae hall_i] with x hsub ⟨i, hxi⟩ hi_bound
  rw [hsub, Pi.sub_apply, Real.norm_eq_abs]; exact hi_bound i hxi

/-- Uniform-in-time $L^\infty(\Omega)$ integrity error bound over all discrete time nodes
$0 \le l \le N$. -/
theorem sup_contIntegrity_sub_embed_discrIntegrity_le
    (u_cont : C(Icc (0 : ℝ) T, SpatialLp d Ω)) {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu_lip : ∀ t t' : Icc (0 : ℝ) T, ‖u_cont t - u_cont t'‖ ≤ L_u * |t.1 - t'.1|)
    (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) :
    Finset.sup' (Finset.range (N + 1)) (by simp) (fun l ↦
        ‖contIntegrity th δ Ω u_cont (gridTime hT.le hN l) -
          embedScalarOp hΩ_meas hΩ_bdd hκ o (discrIntegrity th hΩ_bdd hκ o w u_seq l)‖) ≤
      integrityErrTimeConst d δ T th c_ICC L_u * (1 / (N : ℝ)) +
        integrityErrDiscrConst d δ th c_ICC * Finset.sup' (Finset.range (N + 1)) (by simp)
          (fun l ↦ ‖u_cont (gridTime hT.le hN l) - embedOp hΩ_meas hΩ_bdd hκ o (u_seq l)‖) +
        integrityErrMeshConst d δ th c_ICC * κ := by
  refine Finset.sup'_le _ _ fun l hl ↦ ?_
  have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hbound := norm_contIntegrity_sub_embed_discrIntegrity_le hd hT hδ th hΩ_meas hΩ_bdd hc_icc
    hvol_lo hκ hκ_le hκ_icc o hw hN hlN u_cont hL_u hu_lip u_seq
  have hsup_mono := Finset.sup'_mono (fun m ↦ ‖u_cont (gridTime hT.le hN m) -
    embedOp hΩ_meas hΩ_bdd hκ o (u_seq m)‖) (Finset.range_mono (Nat.succ_le_succ hlN)) (by simp)
  linarith [mul_le_mul_of_nonneg_left hsup_mono (integrityErrDiscrConst_nonneg d δ th hc_icc.le)]

end

end VolumeAndIntegrityBounds

/-! ### 4. Convergence of the Integrity and Damage Functions (Corollary 4.5) -/

section Corollary45

private theorem c2Space_time_lipschitz {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (u : C2Space T E)
    (t t' : Icc (0 : ℝ) T) :
    ‖u.toContinuousMap t - u.toContinuousMap t'‖ ≤ ‖u.derivMap‖ * |t.1 - t'.1| :=
  C1Space.norm_sub_le_of_derivMap_le hT u.toC1Space
    (fun s ↦ ContinuousMap.norm_coe_le_norm u.derivMap s) t t'

private theorem sup_integrity_nonneg {T : ℝ} (hT : 0 < T) {d : ℕ} (th : StretchThresholds)
    (δ : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ) (o : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (u_cont : C(Icc (0 : ℝ) T, SpatialLp d Ω)) (u_seq : ℕ → DiscrSpace hΩ_bdd hκ o) :
    0 ≤ Finset.sup' (Finset.range (N + 1)) (by simp) (fun l ↦ ‖contIntegrity th δ Ω u_cont
      (gridTime hT.le hN l) - embedScalarOp hΩ_meas hΩ_bdd hκ o
      (discrIntegrity th hΩ_bdd hκ o w u_seq l)‖) :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun l ↦ ‖contIntegrity th δ Ω u_cont
    (gridTime hT.le hN l) - embedScalarOp hΩ_meas hΩ_bdd hκ o
    (discrIntegrity th hΩ_bdd hκ o w u_seq l)‖) (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

private theorem eventually_sup_integrity_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {T : ℝ} (hT : 0 < T) (th : StretchThresholds) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {c_ICC : ℝ} (hc_icc : 0 < c_ICC)
    (hvol_lo : ∀ y ∈ Ω, c_ICC ≤ Measure.real volume (Ω ∩ Metric.ball y δ))
    {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k) (hκ_tend : Tendsto κ_seq atTop (nhds 0))
    (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k)
    (w_seq : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (hw : ∀ k, IsPartialAreaWeights δ (κ_seq k) (o_seq k) (w_seq k))
    (u_cont : C2Space T (SpatialLp d Ω))
    (u_full : ∀ k, ℕ → DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)) :
    ∀ᶠ k in atTop, Finset.sup' (Finset.range (N k + 1)) (by simp) (fun l ↦
      ‖contIntegrity th δ Ω u_cont.toContinuousMap (gridTime hT.le (hN_pos k) l) -
        embedScalarOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
          (discrIntegrity th hΩ_bdd (hκ_seq k) (o_seq k) (w_seq k) (u_full k) l)‖) ≤
      integrityErrTimeConst d δ T th c_ICC ‖u_cont.derivMap‖ * (1 / (N k : ℝ)) +
        integrityErrDiscrConst d δ th c_ICC * Finset.sup' (Finset.range (N k + 1)) (by simp)
          (fun l ↦ ‖u_cont (gridTime hT.le (hN_pos k) l) -
            embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u_full k l)‖) +
        integrityErrMeshConst d δ th c_ICC * κ_seq k := by
  have : NeZero d := ⟨by omega⟩
  have := volApproxConst_pos hd hδ
  have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < d))
  filter_upwards [hκ_tend.eventually_le_const (by positivity : 0 < 2 * δ / (3 * Real.sqrt d)),
    hκ_tend.eventually_le_const (by positivity : 0 < c_ICC / (2 * volApproxConst d δ))]
    with k hk1 hk2
  exact sup_contIntegrity_sub_embed_discrIntegrity_le hd hT hδ th hΩ_meas hΩ_bdd hc_icc hvol_lo
    (hκ_seq k) hk1 (by
      have hmul := (le_div_iff₀' (by positivity : 0 < 2 * volApproxConst d δ)).mp hk2; linarith)
    (o_seq k) (hw k) (hN_pos k) u_cont.toContinuousMap (norm_nonneg _)
    (c2Space_time_lipschitz hT u_cont) (u_full k)

variable {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω)
  {T : ℝ} (hT : 0 < T) (th : StretchThresholds)
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {R θ : ℝ} (hcone : Metric.HasInteriorConeCondition R θ Ω)
  {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k) (hκ_tend : Tendsto κ_seq atTop (nhds 0))
  (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k)
  (hN_tendsto : Tendsto N atTop atTop) (w_seq : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
  (hw : ∀ k, IsPartialAreaWeights δ (κ_seq k) (o_seq k) (w_seq k))
  {b_cont : C(Icc (0 : ℝ) T, SpatialLp d Ω)} {u₀_cont v₀_cont : SpatialLp d Ω}
  (b_d : ∀ k, C(Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
  (u₀_d v₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))
  (u_cont : C2Space T (SpatialLp d Ω))
  (hu_cont : IsSecondOrderMemorySol hT.le 1
    (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont)

include hd hω hΩ_meas hcone hκ_tend hN_tendsto hw hu_cont

section
variable
  (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
    atTop (nhds u₀_cont))
  (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
    atTop (nhds v₀_cont))
  (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
    atTop (nhds b_cont))

include hu₀ hv₀ hb

/-- **Corollary 4.5** (Convergence of the Integrity Function, qualitative $C^0([0, T];
L^\infty(\Omega))$ convergence): under interior-cone domain regularity, partial-area quadrature
weights, $N_k \to \infty$, $\kappa_k \to 0^+$, and convergence of discrete initial/forcing data,
$\sup_{0 \le l \le N_k} \|\gamma_{\mathbf{u}}(\cdot, t_l^{N_k}) - \mathcal{K}'_{\kappa_k}
\vec{\gamma}_{\vec{\mathbf{u}}_{\kappa_k}}^{l, N_k}\|_{L^\infty(\Omega)} \to 0$. -/
theorem tendsto_integrity_c0 :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun l ↦
        ‖contIntegrity th δ Ω u_cont.toContinuousMap (gridTime hT.le (hN_pos k) l) -
          embedScalarOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (discrIntegrity th hΩ_bdd (hκ_seq k) (o_seq k) (w_seq k)
              (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
                (hN_pos k) (u₀_d k) (v₀_d k)) l)‖))
      atTop (nhds 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c_ICC, hc_icc, hvol_lo⟩ :=
    exists_volume_inter_ball_ge_of_hasInteriorConeCondition hcone hω.delta_pos
  let u_full := fun k ↦ fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
    (hN_pos k) (u₀_d k) (v₀_d k)
  have he_tend := tendsto_fullDiscrSeq_c0_of_secondOrder hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend
    o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d u_cont hu_cont hu₀ hv₀ hb
  have hinvN_tend : Tendsto (fun k ↦ (1 : ℝ) / (N k : ℝ)) atTop (nhds 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using ((tendsto_const_nhds.mul hinvN_tend).add
      (tendsto_const_nhds.mul he_tend)).add (tendsto_const_nhds.mul hκ_tend))
    (Eventually.of_forall fun k ↦ sup_integrity_nonneg hT th δ hΩ_meas hΩ_bdd (hκ_seq k)
      (o_seq k) (w_seq k) (hN_pos k) u_cont.toContinuousMap (u_full k))
    (eventually_sup_integrity_le hd hω.delta_pos hT th hΩ_meas hΩ_bdd hc_icc hvol_lo
      hκ_seq hκ_tend o_seq N hN_pos w_seq hw u_cont u_full)

/-- **Corollary 4.5** (Damage Function Convergence): uniform-in-time $L^\infty(\Omega)$
convergence of the discrete damage field $d_{\mathbf{u}} - \mathcal{K}'_{\kappa_k}
\vec{d}_{\vec{\mathbf{u}}_{\kappa_k}}^{l, N_k} \to 0$. -/
theorem tendsto_damage_c0 :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun l ↦
        ‖contDamage th δ Ω u_cont.toContinuousMap (gridTime hT.le (hN_pos k) l) -
          embedScalarOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (discrDamage th hΩ_bdd (hκ_seq k) (o_seq k) (w_seq k)
              (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
                (hN_pos k) (u₀_d k) (v₀_d k)) l)‖))
      atTop (nhds 0) := by
  simp_rw [norm_contDamage_sub_embed_discrDamage_eq]
  exact tendsto_integrity_c0 hd hω hT th hΩ_meas hΩ_bdd hcone hκ_seq hκ_tend o_seq N hN_pos
    hN_tendsto w_seq hw b_d u₀_d v₀_d u_cont hu_cont hu₀ hv₀ hb

end

section
variable {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
  (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
    =O[atTop] κ_seq)
  (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
    =O[atTop] κ_seq)
  (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
    =O[atTop] κ_seq)

include hb_lip hu₀_O hv₀_O hb_O

/-- **Corollary 4.5** (Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ Convergence Rate of the
Integrity Function): when the continuum forcing $\mathbf{b}$ is time-Lipschitz and the discrete
initial and forcing data converge at rate $\mathcal{O}(\kappa_k)$,
$\sup_{0 \le l \le N_k} \|\gamma_{\mathbf{u}}(\cdot, t_l^{N_k}) - \mathcal{K}'_{\kappa_k}
\vec{\gamma}_{\vec{\mathbf{u}}_{\kappa_k}}^{l, N_k}\|_{L^\infty(\Omega)} \in
\mathcal{O}(1 / N_k + \kappa_k)$. -/
theorem isBigO_integrity_c0 :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun l ↦
        ‖contIntegrity th δ Ω u_cont.toContinuousMap (gridTime hT.le (hN_pos k) l) -
          embedScalarOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (discrIntegrity th hΩ_bdd (hκ_seq k) (o_seq k) (w_seq k)
              (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
                (hN_pos k) (u₀_d k) (v₀_d k)) l)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c_ICC, hc_icc, hvol_lo⟩ :=
    exists_volume_inter_ball_ge_of_hasInteriorConeCondition hcone hω.delta_pos
  let u_full := fun k ↦ fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
    (hN_pos k) (u₀_d k) (v₀_d k)
  have he_O := isBigO_fullDiscrSeq_c0_of_secondOrder hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend
    o_seq N hN_pos hN_tendsto b_d u₀_d v₀_d u_cont hu_cont hb_lip hu₀_O hv₀_O hb_O
  have hinvN_O : (fun k ↦ 1 / (N k : ℝ)) =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    Asymptotics.isBigO_of_le atTop fun k ↦ (Real.norm_of_nonneg (by positivity)).trans_le
      ((le_add_of_nonneg_right (hκ_seq k).le).trans_eq
        (Real.norm_of_nonneg (add_nonneg (by positivity) (hκ_seq k).le)).symm)
  have hκ_O : κ_seq =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    Asymptotics.isBigO_of_le atTop fun k ↦ (Real.norm_of_nonneg (hκ_seq k).le).trans_le
      ((le_add_of_nonneg_left (by positivity)).trans_eq
        (Real.norm_of_nonneg (add_nonneg (by positivity) (hκ_seq k).le)).symm)
  refine (Asymptotics.IsBigO.of_bound 1 (by
    filter_upwards [eventually_sup_integrity_le hd hω.delta_pos hT th hΩ_meas hΩ_bdd hc_icc
      hvol_lo hκ_seq hκ_tend o_seq N hN_pos w_seq hw u_cont u_full] with k hsup_le
    have hsup_nn := sup_integrity_nonneg hT th δ hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (w_seq k)
      (hN_pos k) u_cont.toContinuousMap (u_full k)
    rw [one_mul, Real.norm_of_nonneg hsup_nn, Real.norm_of_nonneg (hsup_nn.trans hsup_le)]
    exact hsup_le)).trans (((hinvN_O.const_mul_left (integrityErrTimeConst d δ T th c_ICC
    ‖u_cont.derivMap‖)).add (he_O.const_mul_left (integrityErrDiscrConst d δ th c_ICC))).add
    (hκ_O.const_mul_left (integrityErrMeshConst d δ th c_ICC)))

/-- **Corollary 4.5** (Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ Convergence Rate of the
Damage Function): under time-Lipschitz continuum forcing and $\mathcal{O}(\kappa_k)$ input
data convergence,
$\sup_{0 \le l \le N_k} \|d_{\mathbf{u}}(\cdot, t_l^{N_k}) - \mathcal{K}'_{\kappa_k}
\vec{d}_{\vec{\mathbf{u}}_{\kappa_k}}^{l, N_k}\|_{L^\infty(\Omega)} \in
\mathcal{O}(1 / N_k + \kappa_k)$. -/
theorem isBigO_damage_c0 :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun l ↦
        ‖contDamage th δ Ω u_cont.toContinuousMap (gridTime hT.le (hN_pos k) l) -
          embedScalarOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (discrDamage th hΩ_bdd (hκ_seq k) (o_seq k) (w_seq k)
              (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
                (hN_pos k) (u₀_d k) (v₀_d k)) l)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  simp_rw [norm_contDamage_sub_embed_discrDamage_eq]
  exact isBigO_integrity_c0 hd hω hT th hΩ_meas hΩ_bdd hcone hκ_seq hκ_tend o_seq N hN_pos
    hN_tendsto w_seq hw b_d u₀_d v₀_d u_cont hu_cont hb_lip hu₀_O hv₀_O hb_O

end

end Corollary45

end Papers.arxiv_2610_13355
