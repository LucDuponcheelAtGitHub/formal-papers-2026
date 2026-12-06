module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18312.QuenchedDomination
public import Papers.arxiv_2610_18312.Reconstruction
public import Papers.arxiv_2610_18312.SlabSelection
public import Papers.arxiv_2610_18312.StrictSpeed

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Percolation of the Renormalized Model and Main Enhanced Critical Percolation Theorem

Completion of the multi-scale renormalization argument proving percolation of the renormalized
lattice $\mathbb{V}$ and strict positivity of both the annealed survival probability
$\Theta(p_G, \widetilde{p}_c^{\mathrm{site}}, \delta)$ and the almost-sure quenched survival
probability $\mathbb{P}^\xi(|C_0| = \infty)$ for every $p_G > \widetilde{p}_c^{\mathrm{site}}$
and every bad-line density $\delta < 1$:

1. **Percolation of the renormalized model**: combining the critical box-crossing ladder bounds
   (`exists_quenched_ladderEvent_ge`), supercritical double-transport crossing estimates
   (`exists_doubleTransportEvent_gt`), $1$-dependent slab selection
   (`exists_favorable_slab_selection`), geometric run-length identification
   (`map_discardedRun_bernoulliHomMeasure`), quenched first domination
   (`quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath`), second floor-division
   domination (`integral_quenchedDefectBondMeasure_le_scaled`), and the geometric-defect
   oriented bond percolation pillar (`ProbabilityTheory.hilario_sa_sanchis_teixeira_integral_pos`)
   to show `exists_renorm_percolation_pos`.
2. **Main theorem and quenched positivity**: reconstructing infinite clusters on
   $\widetilde{\mathbb{Z}}^2_+$ from `exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin`,
   translating a positive-probability cluster center back to the origin via `shiftCoupling` to prove
   `percolationTheta_pos`, deducing `ae_quenchedMeasure_crit_infinite_pos` via the quenched
   Kolmogorov zero–one law, packaging both in `main_theorem`, and instantiating the assumptions on a
   strictly interior parameter pair in `nonvacuous_intended_domain_main_theorem`.

## Main declarations

- `Papers.arxiv_2610_18312.exists_renorm_percolation_pos`: positive probability of an infinite
  renormalized open path from $(0, 0)$ for all sufficiently large scales $L$.
- `Papers.arxiv_2610_18312.percolationTheta_pos`: strict positivity
  $\Theta(p_G, \widetilde{p}_c^{\mathrm{site}}, \delta) > 0$ for all $p_G >
  \widetilde{p}_c^{\mathrm{site}}$ and $\delta < 1$.
- `Papers.arxiv_2610_18312.ae_quenchedMeasure_crit_infinite_pos`: almost-sure quenched positivity
  $\mathbb{P}^\xi(|C_0| = \infty) > 0$ for all $p_G > \widetilde{p}_c^{\mathrm{site}}$ and
  $\delta < 1$.
- `Papers.arxiv_2610_18312.main_theorem`,
  `Papers.arxiv_2610_18312.nonvacuous_intended_domain_main_theorem`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- `\label{sec:renormperc}`, `\label{prop:renormperc}` (lines 1520–1532, 1695–1908):
  `exists_renorm_percolation_pos`.
- `\label{thm:main}`, `\label{eq:quenched}` (lines 144–157, 1910–1924): `percolationTheta_pos`,
  `ae_quenchedMeasure_crit_infinite_pos`, `main_theorem`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 1: Percolation of the Renormalized Model -/

section RenormalizedPercolation

private lemma exists_scale_ge_for_width_bound {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      1 ≤ L ∧ 3 * ((6 * L : ℕ) : ℝ) ^ (1 - ε) + 4 ≤ 2 * (α * (L : ℝ)) := by
  let f : ℕ → ℝ := fun L ↦ 3 * (6 : ℝ) ^ (1 - ε) * (L : ℝ) ^ (-ε) + 4 / (L : ℝ)
  have hrpow : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun L : ℕ ↦ (4 : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    have h0 : 3 * (6 : ℝ) ^ (1 - ε) * 0 + 0 = 0 := by ring
    have hmul_lim : Tendsto (fun L : ℕ ↦ 3 * (6 : ℝ) ^ (1 - ε) * (L : ℝ) ^ (-ε))
        atTop (𝓝 (3 * (6 : ℝ) ^ (1 - ε) * 0)) := tendsto_const_nhds.mul hrpow
    simpa only [f, h0] using hmul_lim.add hinv
  have hev_lt : ∀ᶠ L : ℕ in atTop, f L < 2 * α := hf_lim (Iio_mem_nhds (by positivity))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (hev_lt.and (eventually_ge_atTop 1))
  refine ⟨L₁, fun L hL ↦ ?_⟩
  obtain ⟨hfL, h1L⟩ := hL₁ L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : ((6 * L : ℕ) : ℝ) ^ (1 - ε) = (6 : ℝ) ^ (1 - ε) * (L : ℝ) ^ (1 - ε) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hL_pos.le]
  have hpow : (L : ℝ) ^ (1 - ε) = (L : ℝ) * (L : ℝ) ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hL_pos, Real.rpow_one]
  have hmul : 3 * ((6 * L : ℕ) : ℝ) ^ (1 - ε) + 4 = (L : ℝ) * f L := by
    rw [hsplit, hpow]
    dsimp [f]
    field_simp [hL_pos.ne']
  refine ⟨h1L, ?_⟩
  calc
    3 * ((6 * L : ℕ) : ℝ) ^ (1 - ε) + 4
      = (L : ℝ) * f L := hmul
    _ ≤ (L : ℝ) * (2 * α) := mul_le_mul_of_nonneg_left hfL.le hL_pos.le
    _ = 2 * (α * (L : ℝ)) := by ring

private lemma map_env_aux_couplingMeasure (δ : unitInterval) :
    (couplingMeasure δ).map (fun ω : CouplingSpace ↦ (ω.1, ω.2.2)) =
      (envMeasure δ).prod uniformAuxMeasure := by
  have heq : (fun ω : CouplingSpace ↦ (ω.1, ω.2.2)) = Prod.map id Prod.snd := rfl
  rw [heq, couplingMeasure_def, ← Measure.map_prod_map _ _ measurable_id measurable_snd,
    Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]

private lemma measurable_quenched_hasInfiniteRenormOpenPath (pG : unitInterval) (β : ℝ) (L : ℕ)
    (w : ℤ) {X : EnvConfig × (ℕ → unitInterval) → (ℕ → Bool)} (hX : Measurable X) :
    Measurable (fun p : EnvConfig × (ℕ → unitInterval) ↦
      (quenchedMeasure pG orientedSiteCritUnit p.1).real
        {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite}) := by
  let S_renorm : Set ((ℕ → Bool) × (EvenLatticeSite → Bool)) :=
    {q | HasInfiniteRenormOpenPath β L w q.1 q.2 originEvenSite}
  have hS_meas : MeasurableSet S_renorm :=
    measurableSet_hasInfiniteRenormOpenPath_prod β L w originEvenSite
  let Φ : (EnvConfig × (ℕ → unitInterval)) × (EvenLatticeSite → unitInterval) →
      (ℕ → Bool) × (EvenLatticeSite → Bool) :=
    fun r ↦ (X r.1, coupledConfig pG orientedSiteCritUnit r.1.1 r.2)
  have hΦ_meas : Measurable Φ :=
    (hX.comp measurable_fst).prodMk
      ((measurable_coupledConfig_uncurry pG orientedSiteCritUnit).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let E_prod := Φ ⁻¹' S_renorm
  have hE_meas : MeasurableSet E_prod := hS_meas.preimage hΦ_meas
  have heq : (fun p : EnvConfig × (ℕ → unitInterval) ↦
      quenchedMeasure pG orientedSiteCritUnit p.1
        {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite}) =
      fun p ↦ uniformSiteMeasure (Prod.mk p ⁻¹' E_prod) := by
    ext p
    let Ep : Set (EvenLatticeSite → Bool) := Prod.mk (X p) ⁻¹' S_renorm
    have hEp_meas : MeasurableSet Ep := hS_meas.preimage (measurable_const.prodMk measurable_id)
    have hpre_p : Prod.mk p ⁻¹' E_prod = coupledConfig pG orientedSiteCritUnit p.1 ⁻¹' Ep := rfl
    rw [hpre_p, ← Measure.map_apply (measurable_coupledConfig _ _ p.1) hEp_meas,
      map_coupledConfig_uniformSiteMeasure]
    rfl
  exact ENNReal.measurable_toReal.comp (heq ▸ measurable_measure_prodMk_left hE_meas)

/-- **Percolation of the renormalized model**: whenever $p_G > \widetilde{p}_c^{\mathrm{site}}$ and
$\delta < 1$, for every sufficiently large scale $L$ there exist a corridor width $w \ge 2$ with
$3w + 4 \le 2\alpha(\delta)L$ and a measurable slab-selection sequence
$X : \mathrm{EnvConfig} \times (\mathbb{N} \to [0, 1]) \to (\mathbb{N} \to \mathrm{Bool})$ with
almost-surely infinitely many retained slabs such that the renormalized model starting at
$(0, 0)$ percolates with strictly positive probability under `couplingMeasure δ`. -/
theorem exists_renorm_percolation_pos {pG : unitInterval} (hpG : orientedSiteCritUnit < pG)
    {δ : unitInterval} (hδ : (δ : ℝ) < 1) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ w : ℤ, 2 ≤ w ∧ 3 * (w : ℝ) + 4 ≤ 2 * (critEdgeSpeed pG δ * (L : ℝ)) ∧
        ∃ X : EnvConfig × (ℕ → unitInterval) → (ℕ → Bool),
          Measurable X ∧
          (∀ᵐ ω ∂couplingMeasure δ, {k : ℕ | X (ω.1, ω.2.2) k = true}.Infinite) ∧
          0 < (couplingMeasure δ).real
            {ω | HasInfiniteRenormOpenPath (critEdgeSpeed pG δ * (L : ℝ)) L w
              (X (ω.1, ω.2.2)) (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1)
              originEvenSite} := by
  have hle : orientedSiteCritUnit ≤ pG := hpG.le
  have hα_pos : 0 < critEdgeSpeed pG δ := critEdgeSpeed_pos hpG hδ
  have hbot : edgeSpeedEReal pG orientedSiteCritUnit δ ≠ ⊥ :=
    critEdgeSpeedEReal_def pG δ ▸ critEdgeSpeedEReal_ne_bot hle δ
  obtain ⟨c, hc0, hc1, hhsst⟩ := ProbabilityTheory.hilario_sa_sanchis_teixeira_integral_pos
  let p_bond : unitInterval := ⟨1 - c, sub_nonneg.mpr hc1.le, sub_le_self 1 hc0.le⟩
  have hp_lt : (p_bond : ℝ) < 1 := sub_lt_self 1 hc0
  have hhsst_pos : 0 < ∫ ζ, (quenchedDefectBondMeasure p_bond ζ).real
      {ω | HasInfiniteOrientedBondRay ω originEvenSite} ∂geometricDefectMeasure c :=
    hhsst p_bond c hc0 le_rfl le_rfl
  obtain ⟨ε, hε0, hε_half, L_lad, hL_lad, hLad_all⟩ := exists_quenched_ladderEvent_ge
  obtain ⟨J₀, hJ₀⟩ := exists_pow_lt_of_lt_one (pow_pos hε0 4) hp_lt
  let J : ℕ := J₀ + 1
  have hJ1 : 1 ≤ J := Nat.le_add_left 1 J₀
  have hJ : (p_bond : ℝ) ^ J ≤ ε ^ 4 :=
    (pow_le_pow_of_le_one p_bond.2.1 p_bond.2.2 (Nat.le_succ J₀)).trans hJ₀.le
  let q : unitInterval :=
    ⟨1 - c ^ J, sub_nonneg.mpr (pow_le_one₀ hc0.le hc1.le), sub_le_self 1 (pow_nonneg hc0.le J)⟩
  have hq_pos : 0 < (q : ℝ) := sub_pos.mpr (pow_lt_one₀ hc0.le hc1 (by omega))
  have hq_lt : (q : ℝ) < 1 := sub_lt_self 1 (pow_pos hc0 J)
  let m_lss : ℝ := min (lssThreshold 2 (q : ℝ)) (lssThreshold renormEdgeDepDeg (p_bond : ℝ))
  have hm_pos : 0 < m_lss :=
    lt_min (lssThreshold_pos 2 hq_lt) (lssThreshold_pos renormEdgeDepDeg hp_lt)
  let ε₀ : ℝ := m_lss ^ 2
  have hε₀_pos : 0 < ε₀ := sq_pos_of_pos hm_pos
  have hsqrt_eq : Real.sqrt ε₀ = m_lss := Real.sqrt_sq hm_pos.le
  have hε₀_lss2 : Real.sqrt ε₀ ≤ lssThreshold 2 (q : ℝ) := hsqrt_eq.symm ▸ min_le_left _ _
  have hε₀_lss_edge : Real.sqrt ε₀ ≤ lssThreshold renormEdgeDepDeg (p_bond : ℝ) :=
    hsqrt_eq.symm ▸ min_le_right _ _
  obtain ⟨L_tr, hL_tr, hTr_all⟩ :=
    exists_doubleTransportEvent_gt (coe_orientedSiteCritUnit.symm ▸ orientedSiteCritProb_pos)
      hle hbot (critEdgeSpeed_def pG δ ▸ hα_pos) hε₀_pos
  obtain ⟨L_w, hL_w⟩ := exists_scale_ge_for_width_bound hα_pos hε0
  let L₀ : ℕ := max 1 (max L_lad (max L_tr L_w))
  refine ⟨L₀, le_max_left 1 _, fun L hL ↦ ?_⟩
  have hL_lad' : L_lad ≤ L := (le_max_left _ _).trans ((le_max_right 1 _).trans hL)
  have hL_tr' : L_tr ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hL))
  have hL_w' : L_w ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hL))
  obtain ⟨hL1, hw_scale⟩ := hL_w L hL_w'
  obtain ⟨w, hw2, _, hw_hi, hLadL⟩ := hLad_all L hL_lad'
  have hwβ : 3 * (w : ℝ) + 4 ≤ 2 * (critEdgeSpeed pG δ * (L : ℝ)) := by
    have hw_mul : 3 * (w : ℝ) ≤ 3 * ((6 * L : ℕ) : ℝ) ^ (1 - ε) := by linarith
    linarith
  let β : ℝ := critEdgeSpeed pG δ * (L : ℝ)
  have hprob : ∀ k : ℕ, 1 - ε₀ < (couplingMeasure δ).real
      {ω | coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1 ∈
        doubleTransportEvent β L (0, ((k * slabHeight L : ℕ) : ℝ))} := fun k ↦ by
    simpa only [β, critEdgeSpeed_def] using
      hTr_all L hL_tr' (0, ((k * slabHeight L : ℕ) : ℝ)) (Nat.cast_nonneg _)
  obtain ⟨X, hX_meas, hX_le, hX_law⟩ :=
    exists_favorable_slab_selection hL1 hε₀_pos hq_lt hε₀_lss2 hprob
  let P_aux : Measure (EnvConfig × (ℕ → unitInterval)) := (envMeasure δ).prod uniformAuxMeasure
  have hm_env_aux : Measurable (fun ω : CouplingSpace ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let InfBool : Set (ℕ → Bool) := {x | {k : ℕ | x k = true}.Infinite}
  have hm_InfBool : MeasurableSet InfBool := measurableSet_infinite_true
  have hX_ae_aux : ∀ᵐ p ∂P_aux, {k : ℕ | X p k = true}.Infinite := by
    rw [ae_iff]
    change P_aux (X ⁻¹' InfBoolᶜ) = 0
    rw [← Measure.map_apply hX_meas hm_InfBool.compl, hX_law]
    exact ae_iff.mp (bernoulliHomMeasure_ae_infinite_true hq_pos)
  have hX_ae_cpl : ∀ᵐ ω ∂couplingMeasure δ, {k : ℕ | X (ω.1, ω.2.2) k = true}.Infinite := by
    rw [ae_iff]
    change couplingMeasure δ ((fun ω : CouplingSpace ↦ (ω.1, ω.2.2)) ⁻¹' (X ⁻¹' InfBoolᶜ)) = 0
    rw [← Measure.map_apply hm_env_aux (hm_InfBool.compl.preimage hX_meas),
      map_env_aux_couplingMeasure δ]
    exact ae_iff.mp hX_ae_aux
  let R : Set (EvenLatticeSite × Bool → Bool) := {ω | HasInfiniteOrientedBondRay ω originEvenSite}
  let g_lhs : EnvConfig × (ℕ → unitInterval) → ℝ := fun p ↦
    (quenchedDefectBondMeasure p_bond (fun n ↦ J * discardedRun (X p) n)).real R
  let g_rhs : EnvConfig × (ℕ → unitInterval) → ℝ := fun p ↦
    (quenchedMeasure pG orientedSiteCritUnit p.1).real
      {η | HasInfiniteRenormOpenPath β L w (X p) η originEvenSite}
  let mulJ : (ℕ → ℕ) → (ℕ → ℕ) := fun κ n ↦ J * κ n
  have hmulJ_meas : Measurable mulJ :=
    Measurable.of_eval fun n ↦
      (measurable_of_countable fun m : ℕ ↦ J * m).comp (measurable_pi_apply n)
  have hg_lhs_meas : Measurable g_lhs :=
    (measurable_quenchedDefectBondMeasure_real_ray p_bond originEvenSite).comp
      (hmulJ_meas.comp (measurable_discardedRun.comp hX_meas))
  have hg_lhs_int : Integrable g_lhs P_aux := by
    refine Integrable.of_bound hg_lhs_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ R) (measure_ne_top _ _)).trans_eq probReal_univ
  have hg_rhs_meas : Measurable g_rhs :=
    measurable_quenched_hasInfiniteRenormOpenPath pG β L w hX_meas
  have hg_rhs_int : Integrable g_rhs P_aux := by
    refine Integrable.of_bound hg_rhs_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have h_ae_le : ∀ᵐ p ∂P_aux, g_lhs p ≤ g_rhs p := by
    filter_upwards [hX_ae_aux] with p hX_inf
    have hfav : ∀ k : ℕ, X p k = true → isFavorableSlab pG β L ε₀ p.1 k = true := fun k hk ↦
      Bool.le_iff_imp.mp (hX_le p k) hk
    have hY_lb : ∀ v : EvenLatticeSite,
        ε ^ (2 * discardedRun (X p) v.1.2) ≤
          (quenchedMeasure pG orientedSiteCritUnit p.1).real (renormVertexOpen β L w (X p) v) :=
      (hLadL hle p.1).2 β (X p)
    have hZ_lb : ∀ v : EvenLatticeSite,
        1 - Real.sqrt ε₀ ≤
          (quenchedMeasure pG orientedSiteCritUnit p.1).real
            (doubleTransportEvent β L (vertexTopMid β L (X p) v)) :=
      quenchedMeasure_real_doubleTransportEvent_vertexTopMid_ge hX_inf hfav
    exact quenchedDefectBondMeasure_le_quenchedMeasure_hasInfiniteRenormOpenPath hL1 hw2 hwβ hX_inf
      hp_lt hε0 hε_half hJ hε₀_pos hε₀_lss_edge hY_lb hZ_lb
  have hmono : ∫ p, g_lhs p ∂P_aux ≤ ∫ p, g_rhs p ∂P_aux :=
    integral_mono_ae hg_lhs_int hg_rhs_int h_ae_le
  have hmap_law : P_aux.map (discardedRun ∘ X) = geometricDefectMeasure (c ^ J) := by
    have h1q : 1 - (q : ℝ) = c ^ J := by dsimp [q]; ring
    rw [← Measure.map_map measurable_discardedRun hX_meas, hX_law,
      map_discardedRun_bernoulliHomMeasure hq_pos, h1q]
  have hmap_int : ∫ p, g_lhs p ∂P_aux =
      ∫ κ, (quenchedDefectBondMeasure p_bond (fun n ↦ J * κ n)).real R
        ∂geometricDefectMeasure (c ^ J) := by
    rw [← hmap_law]
    have hmeas_outer :
        Measurable (fun κ : ℕ → ℕ ↦ (quenchedDefectBondMeasure p_bond (mulJ κ)).real R) :=
      (measurable_quenchedDefectBondMeasure_real_ray p_bond originEvenSite).comp hmulJ_meas
    exact (integral_map (φ := discardedRun ∘ X)
      (measurable_discardedRun.comp hX_meas).aemeasurable
      hmeas_outer.aestronglyMeasurable).symm
  have hpos_rhs : 0 < ∫ p, g_rhs p ∂P_aux := by
    have hsec := integral_quenchedDefectBondMeasure_le_scaled p_bond hc0.le hc1 hJ1
    have hpos_lhs : 0 < ∫ p, g_lhs p ∂P_aux := by
      rw [hmap_int]
      exact lt_of_lt_of_le hhsst_pos hsec
    exact lt_of_lt_of_le hpos_lhs hmono
  refine ⟨w, hw2, hwβ, X, hX_meas, hX_ae_cpl, ?_⟩
  rwa [couplingMeasure_real_hasInfiniteRenormOpenPath_eq_integral pG δ β L w hX_meas]

end RenormalizedPercolation

/-! ### Section 2: Main Percolation Theorem, Quenched Positivity, and Non-Vacuity -/

section MainPercolationTheorem

private lemma hasOrientedSitePath_of_comp_shift {η : EvenLatticeSite → Bool}
    (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) {a y : EvenLatticeSite}
    (h : HasOrientedSitePath (η ∘ shiftEvenSite b m hb) a y) :
    HasOrientedSitePath η (shiftEvenSite b m hb a) (shiftEvenSite b m hb y) := by
  induction h with
  | refl _ => exact .refl _
  | step hs hu _ ih =>
    exact .step ((evenOrientedStep_shiftEvenSite_iff b m hb).mpr hs) hu ih

private lemma exists_preimage_shift_hasOrientedSitePath {η : EvenLatticeSite → Bool}
    (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) {x w : EvenLatticeSite}
    (h : HasOrientedSitePath η x w) :
    ∀ a : EvenLatticeSite, shiftEvenSite b m hb a = x →
      ∃ y : EvenLatticeSite, shiftEvenSite b m hb y = w ∧
        HasOrientedSitePath (η ∘ shiftEvenSite b m hb) a y := by
  induction h with
  | refl x =>
    intro a ha
    exact ⟨a, ha, .refl a⟩
  | @step x u w hs hu hr ih =>
    intro a ha
    have hm_le : m ≤ u.1.2 := by
      have h2 := hs.snd_eq
      have ha2 : x.1.2 = a.1.2 + m := by rw [← ha]; rfl
      omega
    have hev : Even ((u.1.1 - b) + ((u.1.2 - m : ℕ) : ℤ)) := by
      obtain ⟨k₁, hk₁⟩ := u.2
      obtain ⟨k₂, hk₂⟩ := hb
      have hsub : ((u.1.2 - m : ℕ) : ℤ) = (u.1.2 : ℤ) - (m : ℤ) := Int.ofNat_sub hm_le
      exact ⟨k₁ - k₂, by omega⟩
    let a' : EvenLatticeSite := ⟨(u.1.1 - b, u.1.2 - m), hev⟩
    have ha' : shiftEvenSite b m hb a' = u := by
      refine EvenLatticeSite.ext ?_ ?_
      · change u.1.1 - b + b = u.1.1; omega
      · change u.1.2 - m + m = u.1.2; omega
    have hstep' : EvenOrientedStep a a' :=
      (evenOrientedStep_shiftEvenSite_iff b m hb).mp (ha.symm ▸ ha'.symm ▸ hs)
    have hu' : (η ∘ shiftEvenSite b m hb) a' = true := by
      change η (shiftEvenSite b m hb a') = true
      rwa [ha']
    obtain ⟨y, hyw, hy_path⟩ := ih a' ha'
    exact ⟨y, hyw, .step hstep' hu' hy_path⟩

private lemma orientedSiteCluster_shiftEvenSite (η : EvenLatticeSite → Bool) (z : EvenLatticeSite) :
    orientedSiteCluster η z =
      shiftEvenSite z.1.1 z.1.2 z.2 ''
        orientedSiteCluster (η ∘ shiftEvenSite z.1.1 z.1.2 z.2) originEvenSite := by
  ext w
  simp only [mem_orientedSiteCluster_iff, Set.mem_image]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyw⟩ ↦ ?_⟩
  · obtain ⟨y, hyw, hy_path⟩ :=
      exists_preimage_shift_hasOrientedSitePath z.1.1 z.1.2 z.2 h originEvenSite
        (shiftEvenSite_origin z.1.1 z.1.2 z.2)
    exact ⟨y, hy_path, hyw⟩
  · subst hyw
    have h0 : shiftEvenSite z.1.1 z.1.2 z.2 originEvenSite = z :=
      (shiftEvenSite_origin z.1.1 z.1.2 z.2).trans (by ext <;> rfl)
    have hp := hasOrientedSitePath_of_comp_shift z.1.1 z.1.2 z.2 hy
    rwa [h0] at hp

private lemma infinite_orientedSiteCluster_shiftEvenSite_iff (η : EvenLatticeSite → Bool)
    (z : EvenLatticeSite) :
    (orientedSiteCluster η z).Infinite ↔
      (orientedSiteCluster (η ∘ shiftEvenSite z.1.1 z.1.2 z.2) originEvenSite).Infinite := by
  rw [orientedSiteCluster_shiftEvenSite η z,
    Set.infinite_image_iff (shiftEvenSite_injective z.1.1 z.1.2 z.2).injOn]

/-- **Main percolation theorem (annealed positivity)**: for every $p_G >
\widetilde{p}_c^{\mathrm{site}}$ and every bad-line density $\delta < 1$, the annealed percolation
probability $\Theta(p_G, \widetilde{p}_c^{\mathrm{site}}, \delta)$ is strictly positive. -/
theorem percolationTheta_pos {pG : unitInterval} (hpG : orientedSiteCritUnit < pG)
    {δ : unitInterval} (hδ : (δ : ℝ) < 1) :
    0 < percolationTheta pG orientedSiteCritUnit δ := by
  obtain ⟨L₁, hL₁, hren⟩ := exists_renorm_percolation_pos hpG hδ
  obtain ⟨w, hw2, hwβ, X, _, hX_ae, hpos_ren⟩ := hren L₁ le_rfl
  let E_ren : Set CouplingSpace :=
    {ω | HasInfiniteRenormOpenPath (critEdgeSpeed pG δ * (L₁ : ℝ)) L₁ w
      (X (ω.1, ω.2.2)) (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) originEvenSite}
  let E_inf : Set CouplingSpace :=
    {ω | {k : ℕ | X (ω.1, ω.2.2) k = true}.Infinite}
  have hE_inf_compl : couplingMeasure δ E_infᶜ = 0 := ae_iff.mp hX_ae
  have h_inter_ne : couplingMeasure δ (E_ren ∩ E_inf) ≠ 0 := by
    intro h0
    have hsub : E_ren ⊆ (E_ren ∩ E_inf) ∪ E_infᶜ := fun ω hω ↦ by
      by_cases hi : ω ∈ E_inf
      · exact Or.inl ⟨hω, hi⟩
      · exact Or.inr hi
    have hE0 : couplingMeasure δ E_ren = 0 :=
      le_antisymm
        ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [h0, hE_inf_compl,
          add_zero])))
        bot_le
    have hreal0 : (couplingMeasure δ).real E_ren = 0 := by
      rw [measureReal_def, hE0, ENNReal.toReal_zero]
    linarith
  let C_ev : EvenLatticeSite → Set CouplingSpace := fun z ↦
    {ω | (orientedSiteCluster (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) z).Infinite}
  have h_sub_union : E_ren ∩ E_inf ⊆ ⋃ z : EvenLatticeSite, C_ev z := by
    rintro ω ⟨hR, hI⟩
    obtain ⟨z, hz⟩ := exists_infinite_cluster_of_hasInfiniteRenormOpenPath_origin hL₁ hw2 hwβ hI hR
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  have h_union_ne : couplingMeasure δ (⋃ z : EvenLatticeSite, C_ev z) ≠ 0 := fun h0 ↦
    h_inter_ne (measure_mono_null h_sub_union h0)
  have hex_z : ∃ z : EvenLatticeSite, couplingMeasure δ (C_ev z) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h_union_ne (measure_iUnion_null hall)
  obtain ⟨z, hz_ne⟩ := hex_z
  have hz_pos : 0 < (couplingMeasure δ).real (C_ev z) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hz_ne (measure_ne_top _ _)
  have hC0_meas : MeasurableSet (C_ev originEvenSite) :=
    measurableSet_orientedSiteInfEvent.preimage
      (measurable_coupledConfig_coupling pG orientedSiteCritUnit)
  have hCz_pre : C_ev z = shiftCoupling z.1.1 z.1.2 z.2 ⁻¹' C_ev originEvenSite := by
    ext ω
    simp only [C_ev, Set.mem_ofPred_eq, Set.mem_preimage, coupledConfig_shiftCoupling]
    exact infinite_orientedSiteCluster_shiftEvenSite_iff _ z
  have hCz_eq : (couplingMeasure δ).real (C_ev z) =
      percolationTheta pG orientedSiteCritUnit δ := by
    rw [hCz_pre, ← map_measureReal_apply (measurable_shiftCoupling z.1.1 z.1.2 z.2) hC0_meas,
      map_shiftCoupling_couplingMeasure, percolationTheta_def]
  exact hCz_eq ▸ hz_pos

/-- **Quenched positivity of percolation**: for every $p_G > \widetilde{p}_c^{\mathrm{site}}$ and
every bad-line density $\delta < 1$, the quenched survival probability $\mathbb{P}^\xi(|C_0| =
\infty)$ is strictly positive for `envMeasure δ`-almost every environment $\xi$. -/
theorem ae_quenchedMeasure_crit_infinite_pos {pG : unitInterval}
    (hpG : orientedSiteCritUnit < pG) {δ : unitInterval} (hδ : (δ : ℝ) < 1) :
    ∀ᵐ ξ ∂envMeasure δ,
      0 < (quenchedMeasure pG orientedSiteCritUnit ξ).real
        {η | (orientedSiteCluster η originEvenSite).Infinite} :=
  ae_quenched_crit_infinite_pos_of_percolationTheta_pos hpG.le (percolationTheta_pos hpG hδ)

/-- **Combined main theorem**: whenever $p_G > \widetilde{p}_c^{\mathrm{site}}$, both
$\Theta(p_G, \widetilde{p}_c^{\mathrm{site}}, \delta) > 0$ holds for every $\delta < 1$ and the
quenched survival probability $\mathbb{P}^\xi(|C_0| = \infty)$ is strictly positive for almost every
environment $\xi$ whenever $\delta \in (0, 1)$. -/
theorem main_theorem {pG : unitInterval} (hpG : orientedSiteCritUnit < pG) :
    (∀ {δ : unitInterval}, (δ : ℝ) < 1 → 0 < percolationTheta pG orientedSiteCritUnit δ) ∧
      (∀ {δ : unitInterval}, 0 < (δ : ℝ) → (δ : ℝ) < 1 →
        ∀ᵐ ξ ∂envMeasure δ,
          0 < (quenchedMeasure pG orientedSiteCritUnit ξ).real
            {η | (orientedSiteCluster η originEvenSite).Infinite}) :=
  ⟨fun hδ ↦ percolationTheta_pos hpG hδ,
    fun _ hδ ↦ ae_quenchedMeasure_crit_infinite_pos hpG hδ⟩

/-- **Non-vacuity sanity check on a strictly interior parameter pair**: instantiating
$p_G = 2047 / 2048 \in (\widetilde{p}_c^{\mathrm{site}}, 1)$ and $\delta = 1 / 2 \in (0, 1)$
simultaneously satisfies all hypotheses of `main_theorem` and yields strictly positive annealed and
almost-sure quenched percolation probabilities. -/
theorem nonvacuous_intended_domain_main_theorem :
    ∃ pG δ : unitInterval,
      orientedSiteCritUnit < pG ∧ (pG : ℝ) < 1 ∧ 0 < (δ : ℝ) ∧ (δ : ℝ) < 1 ∧
        0 < percolationTheta pG orientedSiteCritUnit δ ∧
        ∀ᵐ ξ ∂envMeasure δ,
          0 < (quenchedMeasure pG orientedSiteCritUnit ξ).real
            {η | (orientedSiteCluster η originEvenSite).Infinite} := by
  let pG : unitInterval := ⟨2047 / 2048, by norm_num, by norm_num⟩
  let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpG : orientedSiteCritUnit < pG := Subtype.coe_lt_coe.mp (by
    rw [coe_orientedSiteCritUnit]
    exact lt_of_le_of_lt orientedSiteCritProb_le (by norm_num))
  have hpG_lt : (pG : ℝ) < 1 := by dsimp [pG]; norm_num
  have hδ0 : 0 < (δ : ℝ) := by dsimp [δ]; norm_num
  have hδ1 : (δ : ℝ) < 1 := by dsimp [δ]; norm_num
  obtain ⟨hΘ, hQ⟩ := main_theorem hpG
  exact ⟨pG, δ, hpG, hpG_lt, hδ0, hδ1, hΘ hδ1, hQ hδ0 hδ1⟩

end MainPercolationTheorem

end Papers.arxiv_2610_18312
