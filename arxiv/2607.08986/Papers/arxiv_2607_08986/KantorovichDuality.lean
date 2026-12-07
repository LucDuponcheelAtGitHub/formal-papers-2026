module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.OptimalTransport
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
public import TauCeti.MeasureTheory.OptimalTransport.Gluing
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Kantorovich–Rubinstein Duality, Gluing Triangle Inequality, and Pushforward Bounds

This module proves the coupling-cost triangle inequality via measure gluing, weak and strong
Kantorovich–Rubinstein duality
(`wasserstein1 = wasserstein1_coupling = TauCeti.wassersteinEDist 1`),
finite-support Kantorovich duality, separation of probability measures on Polish spaces,
pushforward estimates under couplings, and Dirac evaluation from Joseph K. Miller,
*"A Formalization of the Mean-Field Derivation of the Vlasov Equation"* (`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.wassersteinCost_coupling_triangle`: coupling-cost triangle inequality
  via disintegration and measure gluing on standard Borel spaces.
* `Papers.arxiv_2607_08986.wasserstein1_le_wasserstein1_coupling`: weak Kantorovich–Rubinstein
  duality (`dual ≤ primal`).
* `Papers.arxiv_2607_08986.wasserstein1_lt_top`: finiteness of `wasserstein1` under finite
  first moments.
* `Papers.arxiv_2607_08986.finiteRange_transportation_dual` and
  `Papers.arxiv_2607_08986.wassersteinCost_coupling_le_dual_of_finiteRange`: finite-support
  Kantorovich duality and `c`-transform potential folding.
* `Papers.arxiv_2607_08986.wasserstein1_eq_coupling`,
  `Papers.arxiv_2607_08986.wasserstein1_eq_wassersteinEDist_one`, and
  `Papers.arxiv_2607_08986.wasserstein1_eq_zero_iff`: strong Kantorovich–Rubinstein duality on
  standard Borel spaces, identification with `TauCeti.wassersteinEDist 1`, and separation of
  probability measures on Polish spaces.
* `Papers.arxiv_2607_08986.wasserstein1_pushforward_le_of_isCoupling`,
  `Papers.arxiv_2607_08986.wasserstein1_pushforward_le_ofReal_integral_of_isCoupling`, and
  `Papers.arxiv_2607_08986.wasserstein1_pushforward_le_iInf`: pushforward coupling bounds.
* `Papers.arxiv_2607_08986.wasserstein1_dirac_dirac`: exact calculation
  `wasserstein1 (Measure.dirac x) (Measure.dirac y) = edist x y`.

## Source correspondence

* Section 1.3, Definition 1.4 (`\label{def:w1}`): `wasserstein1_le_wasserstein1_coupling`,
  `wasserstein1_eq_coupling`.
* Section 2.1, Table 1 (`\label{tab:lgen}`): `wasserstein1_eq_coupling`,
  `finiteRange_transportation_dual`, `wassersteinCost_coupling_triangle`,
  `wasserstein1_pushforward_le_iInf`.
* Section 3.2 (`\label{ssec:wasserstein}`): `wassersteinCost_coupling_triangle`,
  `wassersteinCost_coupling_le_dual_of_finiteRange`, `wasserstein1_eq_coupling`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_08986

/-! ### Coupling-cost triangle inequality, weak duality, finite duality, and KR duality -/

section GluingAndDuality

/-- **Coupling-cost triangle inequality via measure gluing.** For a jointly measurable cost
`c : α → α → ℝ` satisfying the triangle inequality on a standard Borel space, and a finite
intermediate measure `ρ`, `wassersteinCost_coupling` satisfies the triangle inequality. -/
theorem wassersteinCost_coupling_triangle {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {c : α → α → ℝ} (hc_meas : Measurable (fun z : α × α ↦ c z.1 z.2))
    (hc_tri : ∀ x y z, c x z ≤ c x y + c y z)
    (μ ρ ν : Measure α) [IsFiniteMeasure ρ] :
    wassersteinCost_coupling c μ ν ≤
      wassersteinCost_coupling c μ ρ + wassersteinCost_coupling c ρ ν := by
  simp_rw [wassersteinCost_coupling_def]
  refine ENNReal.le_iInf₂_add_iInf₂ fun π hπ σ hσ ↦ ?_
  have : IsFiniteMeasure σ := hσ.isFiniteMeasure
  obtain ⟨γ, hγπ, hγσ⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π σ
    (hπ.snd_eq.trans hσ.fst_eq.symm)
  rw [Measure.snd] at hγσ
  have hζ : IsCoupling (γ.map (Prod.map id Prod.snd)) μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_snd)]
      have heq : Prod.fst ∘ Prod.map (id : α → α) (Prod.snd : α × α → α) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [heq, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hγπ]
      exact hπ.fst_eq
    · rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
      have heq : Prod.snd ∘ Prod.map (id : α → α) (Prod.snd : α × α → α) =
          Prod.snd ∘ (Prod.snd : α × (α × α) → α × α) := rfl
      rw [heq, ← Measure.map_map measurable_snd measurable_snd, hγσ]
      exact hσ.snd_eq
  have hc' : Measurable (fun z : α × α ↦ ENNReal.ofReal (c z.1 z.2)) := hc_meas.ennreal_ofReal
  have hc₁ : Measurable (fun a : α × α × α ↦
      ENNReal.ofReal (c (Prod.map (id : α → α) (Prod.fst : α × α → α) a).1
        (Prod.map (id : α → α) (Prod.fst : α × α → α) a).2)) :=
    hc'.comp (measurable_id.prodMap (measurable_fst : Measurable (Prod.fst : α × α → α)))
  refine (iInf₂_le (γ.map (Prod.map id Prod.snd)) hζ).trans ?_
  rw [lintegral_map hc' (measurable_id.prodMap measurable_snd),
    ← hγπ, lintegral_map hc' (measurable_id.prodMap measurable_fst),
    ← hγσ, lintegral_map hc' measurable_snd,
    ← lintegral_add_left hc₁]
  refine lintegral_mono fun p ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (hc_tri p.1 p.2.1 p.2.2)).trans ENNReal.ofReal_add_le

/-- **Weak Kantorovich–Rubinstein duality (`dual ≤ primal`).** On any pseudometric space with
measurable open sets, the dual Wasserstein-1 distance is bounded above by the primal coupling
distance `wasserstein1_coupling`, unconditionally for all measures `μ` and `ν`. -/
theorem wasserstein1_le_wasserstein1_coupling {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ ν : Measure α) :
    wasserstein1 μ ν ≤ wasserstein1_coupling μ ν := by
  rw [wasserstein1_eq_iSup_lipschitzWith, wasserstein1_coupling_def]
  refine iSup₂_le fun f hf ↦ le_iInf₂ fun π hπ ↦ ?_
  by_cases hfin : ∫⁻ z, edist z.1 z.2 ∂π = ⊤
  · rw [hfin]
    exact le_top
  have hf_meas : Measurable f := hf.continuous.measurable
  have hg_meas : Measurable (fun z : α × α ↦ f z.1 - f z.2) :=
    (hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)
  have hg_int : Integrable (fun z : α × α ↦ f z.1 - f z.2) π := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) (lt_top_iff_ne_top.mpr hfin)
    rw [Real.eNorm_eq_ofReal_abs, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using hf.dist_le_mul z.1 z.2)
  have hiff : Integrable f μ ↔ Integrable f ν := by
    rw [← hπ.measurePreserving_fst.integrable_comp hf_meas.aestronglyMeasurable,
      ← hπ.measurePreserving_snd.integrable_comp hf_meas.aestronglyMeasurable]
    constructor
    · intro h1
      convert h1.sub hg_int using 1
      ext z
      simp [Function.comp_apply]
    · intro h2
      convert hg_int.add h2 using 1
      ext z
      simp [Function.comp_apply]
  by_cases hμ : Integrable f μ
  · have hν : Integrable f ν := hiff.mp hμ
    have hπ_fst : Integrable (fun z : α × α ↦ f z.1) π := hπ.integrable_comp_fst hμ
    have hπ_snd : Integrable (fun z : α × α ↦ f z.2) π := hπ.integrable_comp_snd hν
    have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ z, (f z.1 - f z.2) ∂π := by
      rw [← hπ.integral_comp_fst hf_meas.aestronglyMeasurable,
        ← hπ.integral_comp_snd hf_meas.aestronglyMeasurable]
      exact (integral_sub hπ_fst hπ_snd).symm
    rw [hdiff]
    refine (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
      (μ := π) (f := fun z : α × α ↦ f z.1 - f z.2)).trans (lintegral_mono fun z ↦ ?_)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.dist_eq] using hf.dist_le_mul z.1 z.2))
  · have hν : ¬ Integrable f ν := fun h ↦ hμ (hiff.mpr h)
    rw [integral_undef hμ, integral_undef hν, sub_self, ENNReal.ofReal_zero]
    exact zero_le

/-- For probability measures with finite first moments on a second-countable pseudometric space
with measurable open sets, `wasserstein1 μ ν` is finite (`< ⊤`). -/
theorem wasserstein1_lt_top {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wasserstein1 μ ν < ⊤ := by
  refine (wasserstein1_le_wasserstein1_coupling μ ν).trans_lt ?_
  rw [wasserstein1_coupling_eq_wassersteinEDist_one, lt_top_iff_ne_top]
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).mp hν

/-- **Finite Kantorovich duality with `c`-transform potential folding.** On a finite type `ι`
with a symmetric ground cost `c : ι → ι → ℝ` satisfying `c i i = 0` and the triangle inequality,
the minimum transport cost over transportation matrices equals the maximum difference of
expectations over `c`-Lipschitz potentials `f : ι → ℝ`. -/
theorem finiteRange_transportation_dual {ι : Type*} [Fintype ι] (c : ι → ι → ℝ)
    (hc_diag : ∀ i, c i i = 0) (hc_symm : ∀ i j, c i j = c j i)
    (hc_tri : ∀ i j k, c i k ≤ c i j + c j k) (μ ν : PMF ι) :
    ∃ (A : TauCeti.TransportMatrix μ ν) (f : ι → ℝ),
      (∀ B : TauCeti.TransportMatrix μ ν,
        A.cost (Function.uncurry c) ≤ B.cost (Function.uncurry c)) ∧
      (∀ i j, |f i - f j| ≤ c i j) ∧
      A.cost (Function.uncurry c) = ∑ i, (μ i).toReal * f i - ∑ j, (ν j).toReal * f j := by
  have : Nonempty ι := ⟨μ.support_nonempty.some⟩
  obtain ⟨A, φ, ψ, hA_min, hfeas, hA_eq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue (Function.uncurry c) μ ν
  set f : ι → ℝ := fun i ↦ ⨅ j, (c i j - ψ j)
  have hbdd (i : ι) : BddBelow (Set.range fun j : ι ↦ c i j - ψ j) :=
    Finite.bddBelow_range (fun j : ι ↦ c i j - ψ j)
  have hf_sub : ∀ i i', f i - f i' ≤ c i i' := fun i i' ↦ by
    rw [sub_le_comm]
    refine le_ciInf fun j ↦ ?_
    have h1 : f i ≤ c i j - ψ j := ciInf_le (hbdd i) j
    have h2 : c i j ≤ c i i' + c i' j := hc_tri i i' j
    linarith
  have hf_lip : ∀ i j, |f i - f j| ≤ c i j := fun i j ↦ by
    rw [abs_le]
    refine ⟨?_, hf_sub i j⟩
    have h := hf_sub j i
    rw [hc_symm j i] at h
    linarith
  have hφ_le : ∀ i, φ i ≤ f i := fun i ↦
    le_ciInf fun j ↦ by
      have := hfeas i j
      simp only [Function.uncurry_apply_pair] at this
      linarith
  have hψ_le : ∀ j, ψ j ≤ -f j := fun j ↦ by
    have h := ciInf_le (hbdd j) j
    change f j ≤ c j j - ψ j at h
    rw [hc_diag j] at h
    linarith
  have hdual_le : TauCeti.finiteDualValue μ ν φ ψ ≤
      ∑ i, (μ i).toReal * f i - ∑ j, (ν j).toReal * f j := by
    have hmono := TauCeti.finiteDualValue_mono (μ := μ) (ν := ν) hφ_le hψ_le
    simpa [TauCeti.finiteDualValue_def, mul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg] using hmono
  have hle_cost : ∑ i, (μ i).toReal * f i - ∑ j, (ν j).toReal * f j ≤
      A.cost (Function.uncurry c) := by
    have hfeas_f : ∀ i j, f i + (-f j) ≤ Function.uncurry c (i, j) := fun i j ↦ by
      simp only [Function.uncurry_apply_pair, ← sub_eq_add_neg]
      exact (le_abs_self _).trans (hf_lip i j)
    simpa [TauCeti.finiteDualValue_def, mul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg] using A.finiteDualValue_le_cost hfeas_f
  refine ⟨A, f, hA_min, hf_lip, le_antisymm ?_ hle_cost⟩
  linarith [hA_eq]

/-- **Duality on finitely supported measures (`primal ≤ dual`).** For probability measures pushed
forward onto a finite set `t : Finset α` by measurable maps `T` and `T'`, the primal coupling
distance `wasserstein1_coupling` is bounded above by the dual `wasserstein1` distance. -/
theorem wassersteinCost_coupling_le_dual_of_finiteRange {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T T' : α → α} (hT : Measurable T) (hT' : Measurable T')
    {t : Finset α} (hTt : ∀ x, T x ∈ t) (hT't : ∀ x, T' x ∈ t) :
    wasserstein1_coupling (μ.map T) (ν.map T') ≤ wasserstein1 (μ.map T) (ν.map T') := by
  classical
  let U : α → (t : Set α) := fun x ↦ ⟨T x, Finset.mem_coe.2 (hTt x)⟩
  let U' : α → (t : Set α) := fun x ↦ ⟨T' x, Finset.mem_coe.2 (hT't x)⟩
  have hμU : (μ.map U).map (↑) = μ.map T :=
    Measure.map_map measurable_subtype_coe hT.subtype_mk
  have hνU : (ν.map U').map (↑) = ν.map T' :=
    Measure.map_map measurable_subtype_coe hT'.subtype_mk
  rw [wasserstein1_coupling_eq_wassersteinEDist_one, wasserstein1_eq_iSup_lipschitzWith]
  have hpush : TauCeti.wassersteinEDist 1 (μ.map T) (ν.map T') ≤
      TauCeti.wassersteinEDist 1 (μ.map U) (ν.map U') := by
    rw [← hμU, ← hνU]
    simpa using TauCeti.wassersteinEDist_map_le_mul measurable_edist measurable_subtype_coe
      isometry_subtype_coe.lipschitzWith (μ.map U) (ν.map U') (p := 1)
  refine hpush.trans ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine iSup₂_le fun g hg ↦ ?_
  have hrestrict :
      (t : Set α).domRestrict (fun x ↦ if h : x ∈ (t : Set α) then g ⟨x, h⟩ else 0) = g :=
    funext fun y ↦ dite_eq_left y.2
  obtain ⟨G, hG, hGg⟩ := LipschitzOnWith.extend_real
    (lipschitzOnWith_iff_restrict.2 (hrestrict ▸ hg))
  have hGt : ∀ y : (t : Set α), G y = g y := fun y ↦ by
    simpa [y.2] using (hGg y.2).symm
  have hint (ρ : Measure (t : Set α)) : ∫ y, g y ∂ρ = ∫ x, G x ∂(ρ.map (↑)) := by
    rw [integral_map measurable_subtype_coe.aemeasurable hG.continuous.aestronglyMeasurable]
    simp only [hGt]
  refine le_iSup₂_of_le G hG (le_of_eq ?_)
  rw [hint, hint, hμU, hνU]

/-- **Strong Kantorovich–Rubinstein duality (`wasserstein1 = wasserstein1_coupling`).**
For probability measures with finite first moments on a second-countable pseudometric space
whose measurable structure is standard Borel and contains the open sets, the dual and primal
Wasserstein-1 distances coincide. -/
theorem wasserstein1_eq_coupling {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] [StandardBorelSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wasserstein1 μ ν = wasserstein1_coupling μ ν := by
  rw [wasserstein1_eq_iSup_lipschitzWith, wasserstein1_coupling_eq_wassersteinEDist_one,
    TauCeti.wassersteinEDist_one_eq_iSup hμ hν]

/-- Identification of the dual `wasserstein1` distance with `TauCeti.wassersteinEDist 1`. -/
theorem wasserstein1_eq_wassersteinEDist_one {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    [StandardBorelSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    wasserstein1 μ ν = TauCeti.wassersteinEDist 1 μ ν :=
  (wasserstein1_eq_coupling μ ν hμ hν).trans (wasserstein1_coupling_eq_wassersteinEDist_one μ ν)

/-- **Separation of probability measures by `wasserstein1`.** On a Polish metric space with its
Borel σ-algebra, the dual Wasserstein-1 distance between two probability measures vanishes if
and only if the measures are equal. -/
theorem wasserstein1_eq_zero_iff {α : Type*} [MetricSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wasserstein1 μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ wasserstein1_self μ⟩
  have htrunc :
      TauCeti.transportCost
        (fun z : α × α ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * 1))) μ ν = 0 := by
    rw [TauCeti.transportCost_truncated_dist_eq_iSup (by simp : μ Set.univ = ν Set.univ)]
    refine nonpos_iff_eq_zero.mp (iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun _ ↦ ?_)
    exact (ofReal_integral_sub_integral_le_wasserstein1 hf).trans_eq h
  have hc_cont : Continuous
      (fun z : α × α ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * 1))) :=
    ENNReal.continuous_ofReal.comp (continuous_dist.min continuous_const)
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ ν hc_cont.lowerSemicontinuous
  have hlint : ∫⁻ z, ENNReal.ofReal (min (dist z.1 z.2) (2 * 1)) ∂π = 0 :=
    hπ.lintegral_eq.trans htrunc
  have hae : (fun z : α × α ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * 1))) =ᵐ[π] 0 :=
    (lintegral_eq_zero_iff hc_cont.measurable).mp hlint
  have hdiag : (Prod.fst : α × α → α) =ᵐ[π] Prod.snd := by
    filter_upwards [hae] with z hz
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, min_le_iff] at hz
    rcases hz with hdist | htwo
    · exact dist_le_zero.mp hdist
    · norm_num at htwo
  rw [← hπ.toIsCoupling.fst_eq, ← hπ.toIsCoupling.snd_eq,
    Measure.fst, Measure.snd, Measure.map_congr hdiag]

end GluingAndDuality

/-! ### Pushforward estimates and Dirac non-vacuity -/

section PushforwardAndDirac

/-- **Coupling pushforward bound for `wasserstein1`.** Given any coupling `π` of `μ` and `ν` and
a.e.-measurable maps `F, G : α → β`, the Wasserstein-1 distance between the pushforward measures
`μ.map F` and `ν.map G` is bounded by `∫⁻ z, edist (F z.1) (G z.2) ∂π`. -/
theorem wasserstein1_pushforward_le_of_isCoupling {α β : Type*} [MeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {μ ν : Measure α} {π : Measure (α × α)} (hπ : IsCoupling π μ ν)
    {F G : α → β} (hF : AEMeasurable F μ) (hG : AEMeasurable G ν) :
    wasserstein1 (Measure.map F μ) (Measure.map G ν) ≤
      ∫⁻ z, edist (F z.1) (G z.2) ∂π := by
  have hFπ : AEMeasurable (fun z : α × α ↦ F z.1) π :=
    hF.comp_quasiMeasurePreserving hπ.measurePreserving_fst.quasiMeasurePreserving
  have hGπ : AEMeasurable (fun z : α × α ↦ G z.2) π :=
    hG.comp_quasiMeasurePreserving hπ.measurePreserving_snd.quasiMeasurePreserving
  calc wasserstein1 (Measure.map F μ) (Measure.map G ν)
      ≤ wasserstein1_coupling (Measure.map F μ) (Measure.map G ν) :=
        wasserstein1_le_wasserstein1_coupling _ _
    _ ≤ ∫⁻ w, edist w.1 w.2 ∂(Measure.map (Prod.map F G) π) := by
        rw [wasserstein1_coupling_def]
        exact iInf₂_le (Measure.map (Prod.map F G) π) (hπ.map₀ hF hG)
    _ ≤ ∫⁻ z, edist (F z.1) (G z.2) ∂π :=
        lintegral_map_le (fun w : β × β ↦ edist w.1 w.2) (hFπ.prodMk hGπ)

/-- **Bochner-integral coupling pushforward bound for `wasserstein1`.** When the pairwise distance
`z ↦ dist (F z.1) (G z.2)` is integrable with respect to a coupling `π` of `μ` and `ν`,
`wasserstein1 (Measure.map F μ) (Measure.map G ν)` is bounded by
`ENNReal.ofReal (∫ z, dist (F z.1) (G z.2) ∂π)`. -/
theorem wasserstein1_pushforward_le_ofReal_integral_of_isCoupling {α β : Type*}
    [MeasurableSpace α] [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {μ ν : Measure α} {π : Measure (α × α)} (hπ : IsCoupling π μ ν)
    {F G : α → β} (hF : AEMeasurable F μ) (hG : AEMeasurable G ν)
    (hint : Integrable (fun z : α × α ↦ dist (F z.1) (G z.2)) π) :
    wasserstein1 (Measure.map F μ) (Measure.map G ν) ≤
      ENNReal.ofReal (∫ z, dist (F z.1) (G z.2) ∂π) := by
  refine (wasserstein1_pushforward_le_of_isCoupling hπ hF hG).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)]
  exact lintegral_congr fun z ↦ edist_dist (F z.1) (G z.2)

/-- **Infimum pushforward bound for `wasserstein1`.** Taking the infimum over all couplings `π`
of `μ` and `ν` bounds `wasserstein1 (Measure.map F μ) (Measure.map G ν)` by the infimum of the
pushed-forward coupling costs. -/
theorem wasserstein1_pushforward_le_iInf {α β : Type*} [MeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ ν : Measure α) {F G : α → β} (hF : AEMeasurable F μ) (hG : AEMeasurable G ν) :
    wasserstein1 (Measure.map F μ) (Measure.map G ν) ≤
      ⨅ (π : Measure (α × α)) (_ : IsCoupling π μ ν), ∫⁻ z, edist (F z.1) (G z.2) ∂π :=
  le_iInf₂ fun _ hπ ↦ wasserstein1_pushforward_le_of_isCoupling hπ hF hG

/-- **Exact value of `wasserstein1` on two Dirac measures.** On any pseudometric space with
measurable open sets, the dual Wasserstein-1 distance between `Measure.dirac x` and
`Measure.dirac y` is `edist x y`. -/
@[simp]
theorem wasserstein1_dirac_dirac {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (x y : α) :
    wasserstein1 (Measure.dirac x) (Measure.dirac y) = edist x y := by
  rw [wasserstein1_eq_iSup_lipschitzWith]
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
  · rw [integral_dirac' f x hf.continuous.measurable.stronglyMeasurable,
      integral_dirac' f y hf.continuous.measurable.stronglyMeasurable, edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.dist_eq] using hf.dist_le_mul x y))
  · have hf : LipschitzWith 1 (fun z : α ↦ dist z y) := LipschitzWith.dist_left y
    refine le_iSup₂_of_le (fun z : α ↦ dist z y) hf ?_
    rw [integral_dirac' (fun z : α ↦ dist z y) x hf.continuous.measurable.stronglyMeasurable,
      integral_dirac' (fun z : α ↦ dist z y) y hf.continuous.measurable.stronglyMeasurable,
      dist_self, sub_zero, edist_dist]

end PushforwardAndDirac

end Papers.arxiv_2607_08986

end
