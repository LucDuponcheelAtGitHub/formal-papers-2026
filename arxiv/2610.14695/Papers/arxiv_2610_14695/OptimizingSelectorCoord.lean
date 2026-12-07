module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_14695.OptimizingSelector

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Coordinate-Drop Specialization and Witness for Optimizing Selectors

This module complements `Papers.arxiv_2610_14695.OptimizingSelector` for Section 9
(Section 9) of Michael Bücker's "The price of a weak shadow variable: inference
under nonignorable missingness as relevance vanishes" (`arXiv:2610.14695v3`):

- **Threshold & non-deterministic outcome bridges**: strict monotonicity of expected threshold
  response `strictMono_selectorResponseProb_threshold`, Lebesgue domination criteria
  `pos_Ioc_of_volume_le_ac` and `volume_ac_gaussianReal`, and sufficient conditions for
  `NonDeterministicOutcome` under full-support domination (`nonDeterministicOutcome_of_prod_ac`)
  and additive independent noise (`nonDeterministicOutcome_of_add_indep_noise`).
- **Coordinate-drop specialization on `Fin p → ℝ`**: `coordDrop`, `coordSplitEquiv`,
  `CoordClassClosedAE`, `coordDroppedSubfamily`, `coordDrop_exclusion_implies_invariant`
  (Proposition 9.1), and `coordDrop_exclusion_iff_invisibility` (Proposition 9.2).
- **Joint intended-domain non-vacuity witness**: `binaryThresholdGaussian_witness` constructs a
  concrete standard-Gaussian binary-threshold model satisfying all assumptions jointly.

All results are proved under standard Lean axioms.

## Source correspondence

- Proposition 9.1: `coordDrop_exclusion_implies_invariant`.
- Proposition 9.2: `coordDrop_exclusion_iff_invisibility`.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory NNReal ENNReal

/-! ### Binary threshold monotonicity and non-deterministic outcome bridges -/

section ThresholdGaussianBridges

/-- Joint measurability of the binary threshold selector
$\eta(t, u) = \mathbf{1}_{\{u \le t\}}$. -/
private theorem measurable_threshold_selector :
    Measurable (Function.uncurry fun t u : ℝ ↦ if u ≤ t then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    measurable_const measurable_const

/-- Strict monotonicity of $g(t) = E_U[\mathbf{1}_{\{U \le t\}}]$ whenever `P.map U` puts
positive measure on every nonempty interval `(a, b]`. -/
theorem strictMono_selectorResponseProb_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (h_supp : ∀ a b : ℝ, a < b → 0 < P.map U (Set.Ioc a b)) :
    StrictMono (selectorResponseProb P (fun t u : ℝ ↦ if u ≤ t then (1 : ℝ) else 0) U) := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  intro a b hab
  simp only [selectorResponseProb_apply]
  have h_eq : ∀ t : ℝ, (∫ u, (if u ≤ t then (1 : ℝ) else 0) ∂(P.map U)) =
      (P.map U).real (Set.Iic t) := fun t ↦ by
    rw [← integral_indicator_one measurableSet_Iic]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [Set.indicator_apply])
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  rw [h_eq a, h_eq b, (Set.Iic_union_Ioc_eq_Iic hab.le).symm,
    measureReal_union hdisj measurableSet_Ioc]
  have hpos : 0 < (P.map U).real (Set.Ioc a b) :=
    ENNReal.toReal_pos (h_supp a b hab).ne' (measure_ne_top (P.map U) (Set.Ioc a b))
  linarith

/-- Any measure dominating Lebesgue measure (`volume ≪ μ`) assigns positive mass to `(a, b]`. -/
theorem pos_Ioc_of_volume_le_ac {μ : Measure ℝ} (hac : volume ≪ μ) {a b : ℝ} (hab : a < b) :
    0 < μ (Set.Ioc a b) := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hv : volume (Set.Ioc a b) = 0 := hac h0
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hv
  exact not_le_of_gt hab hv

/-- Conditional non-determinism holds whenever conditionally on `(Vj, Vrest)` the joint
distribution dominates a product with a reference probability measure `νY`. -/
theorem nonDeterministicOutcome_of_prod_ac {Ω 𝓨 𝓥₁ 𝓥₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → 𝓨} {Vj : Ω → 𝓥₁} {Vrest : Ω → 𝓥₂}
    (hY : Measurable Y) (hVj : Measurable Vj) (hVrest : Measurable Vrest)
    (νY : Measure 𝓨) [IsProbabilityMeasure νY]
    (hac : (P.map (fun ω ↦ (Vj ω, Vrest ω))).prod νY ≪
      P.map (fun ω ↦ ((Vj ω, Vrest ω), Y ω))) :
    NonDeterministicOutcome P Y Vj Vrest := by
  intro φ ψ hφ hψ hae
  have : IsProbabilityMeasure (P.map (fun ω ↦ (Vj ω, Vrest ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hVj.prodMk hVrest).aemeasurable).mpr inferInstance
  let ψs : 𝓨 × 𝓥₂ → ℝ := fun p ↦ Real.sigmoid (ψ p)
  have hψs_sm : StronglyMeasurable ψs :=
    (continuous_sigmoid.measurable.comp hψ).stronglyMeasurable
  let h : 𝓥₂ → ℝ := fun v₂ ↦ ∫ y, ψs (y, v₂) ∂νY
  have hh_meas : Measurable h := hψs_sm.integral_prod_left.measurable
  let g : 𝓥₂ → ℝ := fun v₂ ↦ Real.log (h v₂ / (1 - h v₂))
  refine ⟨g, Real.measurable_log.comp (hh_meas.div (measurable_const.sub hh_meas)), ?_⟩
  have h_map_ae : ∀ᵐ z ∂(P.map (fun ω ↦ ((Vj ω, Vrest ω), Y ω))),
      φ z.1 = ψ (z.2, z.1.2) :=
    (ae_map_iff ((hVj.prodMk hVrest).prodMk hY).aemeasurable
      (measurableSet_eq_fun (hφ.comp measurable_fst)
        (hψ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).mpr hae
  have h_fub : ∀ᵐ v ∂(P.map (fun ω ↦ (Vj ω, Vrest ω))), ∀ᵐ y ∂νY, φ v = ψ (y, v.2) :=
    Measure.ae_ae_of_ae_prod (hac h_map_ae)
  have h_v_eq : ∀ᵐ v ∂(P.map (fun ω ↦ (Vj ω, Vrest ω))), φ v = g v.2 := by
    filter_upwards [h_fub] with v hv
    have hint_eq : ∫ _, Real.sigmoid (φ v) ∂νY = ∫ y, ψs (y, v.2) ∂νY :=
      integral_congr_ae (hv.mono fun y hy ↦ by simp [ψs, hy])
    rw [integral_const, probReal_univ, one_smul] at hint_eq
    simp only [g]
    rw [show h v.2 = Real.sigmoid (φ v) from hint_eq.symm, logit_sigmoid_eq]
  exact ae_of_ae_map (hVj.prodMk hVrest).aemeasurable h_v_eq

/-- Conditional non-determinism holds whenever $Y = m(V_j, V_{\mathrm{rest}}) + \varepsilon$ with
$\varepsilon$ independent of $(V_j, V_{\mathrm{rest}})$ and `volume ≪ P.map ε`. -/
theorem nonDeterministicOutcome_of_add_indep_noise {Ω 𝓥₁ 𝓥₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y ε : Ω → ℝ} {Vj : Ω → 𝓥₁} {Vrest : Ω → 𝓥₂}
    {m : 𝓥₁ × 𝓥₂ → ℝ} (hVj : Measurable Vj) (hVrest : Measurable Vrest) (hε : Measurable ε)
    (hm : Measurable m) (hY_eq : Y = fun ω ↦ m (Vj ω, Vrest ω) + ε ω)
    (hε_indep : ε ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω))) (hε_ac : volume ≪ P.map ε) :
    NonDeterministicOutcome P Y Vj Vrest := by
  have hY : Measurable Y := hY_eq ▸ (hm.comp (hVj.prodMk hVrest)).add hε
  let νY : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure νY := ⟨by simp [νY, Real.volume_Icc]⟩
  refine nonDeterministicOutcome_of_prod_ac hY hVj hVrest νY ?_
  let V : Ω → 𝓥₁ × 𝓥₂ := fun ω ↦ (Vj ω, Vrest ω)
  have hV : Measurable V := hVj.prodMk hVrest
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map ε) :=
    (Measure.isProbabilityMeasure_map_iff hε.aemeasurable).mpr inferInstance
  have h_prod := hε_indep.symm.map_prod_eq_prod_map_map hV.aemeasurable hε.aemeasurable
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  have hs_map : P ((fun ω ↦ (V ω, Y ω)) ⁻¹' s) = 0 := by
    rwa [← Measure.map_apply (hV.prodMk hY) hs]
  let T : (𝓥₁ × 𝓥₂) × ℝ → (𝓥₁ × 𝓥₂) × ℝ := fun p ↦ (p.1, m p.1 + p.2)
  have hT : Measurable T := measurable_fst.prodMk ((hm.comp measurable_fst).add measurable_snd)
  have h_pre : P.map (fun ω ↦ (V ω, ε ω)) (T ⁻¹' s) = 0 := by
    rw [Measure.map_apply (hV.prodMk hε) (hT hs)]
    convert hs_map using 2
    ext ω; simp [T, V, hY_eq]
  rw [h_prod, Measure.prod_apply (hT hs)] at h_pre
  have h_ae_v := (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hT hs))).mp h_pre
  have h_ae_νY : ∀ᵐ v ∂(P.map V), νY (Prod.mk v ⁻¹' s) = 0 := by
    filter_upwards [h_ae_v] with v hv
    have h_shift : volume.map (fun e : ℝ ↦ m v + e) = volume := map_add_left_eq_self volume (m v)
    have hs_v : MeasurableSet (Prod.mk v ⁻¹' s) := measurable_prodMk_left hs
    have hv_vol : volume (Prod.mk v ⁻¹' s) = 0 := by
      rw [← h_shift, Measure.map_apply (measurable_const_add (m v)) hs_v]
      exact hε_ac hv
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq hv_vol) bot_le
  rw [Measure.prod_apply hs]
  exact lintegral_eq_zero_of_ae_eq_zero h_ae_νY

/-- A non-degenerate Gaussian distribution `gaussianReal μ v` (`v ≠ 0`) dominates Lebesgue
measure (`volume ≪ gaussianReal μ v`). -/
theorem volume_ac_gaussianReal {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    volume ≪ gaussianReal μ v := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [gaussianReal_apply μ hv s, setLIntegral_eq_zero_iff hs (measurable_gaussianPDF μ v)] at h0
  rw [← compl_mem_ae_iff]
  exact h0.mono fun x hx hxs ↦ (gaussianPDF_pos μ hv x).ne' (hx hxs)

end ThresholdGaussianBridges

/-! ### Specialization to `Fin p → ℝ` covariates (`coordDrop`) -/

section FinCoordSpecialization

/-- Projection dropping coordinate `j : Fin p` from a covariate vector `v : Fin p → ℝ`. -/
@[expose] def coordDrop {p : ℕ} (j : Fin p) (v : Fin p → ℝ) : {i : Fin p // i ≠ j} → ℝ :=
  fun i ↦ v i.1

/-- Definitional expansion of `coordDrop`. -/
theorem coordDrop_def {p : ℕ} (j : Fin p) : coordDrop j = fun v i ↦ v i.1 := rfl

/-- Pointwise evaluation of `coordDrop`. -/
@[simp, grind =]
theorem coordDrop_apply {p : ℕ} (j : Fin p) (v : Fin p → ℝ) (i : {i : Fin p // i ≠ j}) :
    coordDrop j v i = v i.1 := rfl

/-- Measurability of `coordDrop j`. -/
theorem measurable_coordDrop {p : ℕ} (j : Fin p) : Measurable (coordDrop j) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Measurable equivalence splitting `Fin p → ℝ` at coordinate `j`. -/
@[expose] noncomputable def coordSplitEquiv {p : ℕ} (j : Fin p) :
    (Fin p → ℝ) ≃ᵐ ℝ × ({i : Fin p // i ≠ j} → ℝ) where
  toFun v := (v j, coordDrop j v)
  invFun q i := if h : i = j then q.1 else q.2 ⟨i, h⟩
  left_inv v := funext fun i ↦ by by_cases h : i = j <;> simp [h]
  right_inv q := Prod.ext (by simp) (funext fun i ↦ by simp [i.2])
  measurable_toFun := (measurable_pi_apply j).prodMk (measurable_coordDrop j)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    change Measurable (fun q : ℝ × ({i : Fin p // i ≠ j} → ℝ) ↦
      if h : i = j then q.1 else q.2 ⟨i, h⟩)
    by_cases h : i = j
    · simp only [dite_eq_left h]; exact measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (⟨i, h⟩ : {k : Fin p // k ≠ j})).comp measurable_snd

/-- Almost-sure closure of `ℱ : Set ((Fin p → ℝ) → ℝ)` under dropping coordinate `j`. -/
@[expose] def CoordClassClosedAE {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) (V : Ω → Fin p → ℝ) (j : Fin p) (ℱ : Set ((Fin p → ℝ) → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∀ g : ({i : Fin p // i ≠ j} → ℝ) → ℝ, Measurable g →
    (∀ᵐ ω ∂P, f (V ω) = g (coordDrop j (V ω))) → (fun v ↦ g (coordDrop j v)) ∈ ℱ

/-- Definitional expansion of `CoordClassClosedAE`. -/
theorem coordClassClosedAE_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Measure Ω) (V : Ω → Fin p → ℝ) (j : Fin p) (ℱ : Set ((Fin p → ℝ) → ℝ)) :
    CoordClassClosedAE P V j ℱ ↔
      ∀ f ∈ ℱ, ∀ g : ({i : Fin p // i ≠ j} → ℝ) → ℝ, Measurable g →
        (∀ᵐ ω ∂P, f (V ω) = g (coordDrop j (V ω))) → (fun v ↦ g (coordDrop j v)) ∈ ℱ :=
  Iff.rfl

/-- Subfamily $\mathcal{F}_{-j} \subset \mathcal{F}$ of functions on `Fin p → ℝ` not depending
on coordinate `j`. -/
@[expose] def coordDroppedSubfamily {p : ℕ} (j : Fin p) (ℱ : Set ((Fin p → ℝ) → ℝ)) :
    Set ((Fin p → ℝ) → ℝ) :=
  {f ∈ ℱ | ∃ g : ({i : Fin p // i ≠ j} → ℝ) → ℝ, Measurable g ∧ f = fun v ↦ g (coordDrop j v)}

/-- Membership characterization for `coordDroppedSubfamily`. -/
@[simp, grind =]
theorem mem_coordDroppedSubfamily_iff {p : ℕ} (j : Fin p) (ℱ : Set ((Fin p → ℝ) → ℝ))
    (f : (Fin p → ℝ) → ℝ) :
    f ∈ coordDroppedSubfamily j ℱ ↔
      f ∈ ℱ ∧ ∃ g : ({i : Fin p // i ≠ j} → ℝ) → ℝ,
        Measurable g ∧ f = fun v ↦ g (coordDrop j v) :=
  Iff.rfl

/-- Inclusion `coordDroppedSubfamily j ℱ ⊆ ℱ`. -/
theorem coordDroppedSubfamily_subset {p : ℕ} (j : Fin p) (ℱ : Set ((Fin p → ℝ) → ℝ)) :
    coordDroppedSubfamily j ℱ ⊆ ℱ :=
  fun _ hf ↦ hf.1

/-- Selection by an optimizing scorer (Proposition 9.1) specialized to `V : Ω → Fin p → ℝ`
and coordinate `j : Fin p`. -/
theorem coordDrop_exclusion_implies_invariant
    {Ω 𝓨 𝓤 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓤] {p : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → 𝓨} {V : Ω → Fin p → ℝ} {j : Fin p} {U : Ω → 𝓤}
    {L : 𝓨 → ℝ → ℝ} {ℱ : Set ((Fin p → ℝ) → ℝ)} {fStar : (Fin p → ℝ) → ℝ}
    {η : ℝ → 𝓤 → ℝ} {R : Ω → ℝ}
    (hV : Measurable V) (hU : Measurable U)
    (hYV_drop : Measurable (fun ω ↦ (Y ω, coordDrop j (V ω))))
    (hfStar_meas : Measurable fStar) (hη_meas : Measurable (Function.uncurry η))
    (hR_eq : R = fun ω ↦ η (fStar (V ω)) (U ω)) (hR_int : Integrable R P)
    (hU_indep : U ⟂ᵢ[P] (fun ω ↦ (V ω, Y ω)))
    (hg_mono : StrictMono (selectorResponseProb P η U))
    (hND : NonDeterministicOutcome P Y (fun ω ↦ V ω j) (fun ω ↦ coordDrop j (V ω)))
    (hClosed : CoordClassClosedAE P V j ℱ) (hfStar_min : IsRiskMinimizer P Y V L ℱ fStar)
    (h_excl : ShadowExclusion P Y (fun ω ↦ coordDrop j (V ω)) (fun ω ↦ V ω j) R hYV_drop) :
    (∃ g₀ : ({i : Fin p // i ≠ j} → ℝ) → ℝ, Measurable g₀ ∧
        (fun v ↦ g₀ (coordDrop j v)) ∈ coordDroppedSubfamily j ℱ ∧
        ∀ᵐ ω ∂P, fStar (V ω) = g₀ (coordDrop j (V ω))) ∧
      sInf (expectedRisk P Y V L '' ℱ) =
        sInf (expectedRisk P Y V L '' coordDroppedSubfamily j ℱ) ∧
      expectedRisk P Y V L fStar =
        sInf (expectedRisk P Y V L '' coordDroppedSubfamily j ℱ) := by
  let e := coordSplitEquiv j
  let Vj : Ω → ℝ := fun ω ↦ V ω j
  let Vrest : Ω → ({i : Fin p // i ≠ j} → ℝ) := fun ω ↦ coordDrop j (V ω)
  have hVj : Measurable Vj := (measurable_pi_apply j).comp hV
  have hVrest : Measurable Vrest := (measurable_coordDrop j).comp hV
  let ℱ' : Set ((ℝ × ({i : Fin p // i ≠ j} → ℝ)) → ℝ) := (fun f ↦ f ∘ e.symm) '' ℱ
  let fStar' : ℝ × ({i : Fin p // i ≠ j} → ℝ) → ℝ := fStar ∘ e.symm
  have h_split : ∀ (f : (Fin p → ℝ) → ℝ) (ω : Ω), (f ∘ e.symm) (Vj ω, Vrest ω) = f (V ω) :=
    fun f ω ↦ congrArg f (e.symm_apply_apply (V ω))
  have h_drop_symm : ∀ q : ℝ × ({i : Fin p // i ≠ j} → ℝ), coordDrop j (e.symm q) = q.2 :=
    fun q ↦ funext fun i ↦ by simp [e, coordSplitEquiv, i.2]
  have hR_eq' : R = fun ω ↦ η (fStar' (Vj ω, Vrest ω)) (U ω) :=
    funext fun ω ↦ by rw [hR_eq]; exact congrArg (η · (U ω)) (h_split fStar ω).symm
  let lift : (Fin p → ℝ) × 𝓨 → ℝ × ({i : Fin p // i ≠ j} → ℝ) × 𝓨 :=
    fun q ↦ (q.1 j, coordDrop j q.1, q.2)
  have hlift : Measurable lift := ((measurable_pi_apply j).comp measurable_fst).prodMk
    (((measurable_coordDrop j).comp measurable_fst).prodMk measurable_snd)
  have hClosed' : FunctionClassClosedAE P Vj Vrest ℱ' := by
    rintro _ ⟨f, hf, rfl⟩ g hg h_ae
    have hmem := hClosed f hf g hg (h_ae.mono fun ω hω ↦ (h_split f ω) ▸ hω)
    exact ⟨fun v ↦ g (coordDrop j v), hmem, funext fun q ↦ by simp [h_drop_symm q]⟩
  have hfStar'_min : IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ' fStar' := by
    refine ⟨⟨fStar, hfStar_min.1, rfl⟩, fun _ ⟨f, hf, hfeq⟩ ↦ ?_⟩
    subst hfeq
    have h1 : expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L fStar' = expectedRisk P Y V L fStar :=
      integral_congr_ae (ae_of_all P fun ω ↦ congrArg (L (Y ω)) (h_split fStar ω))
    have h2 : expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L (f ∘ e.symm) =
        expectedRisk P Y V L f :=
      integral_congr_ae (ae_of_all P fun ω ↦ congrArg (L (Y ω)) (h_split f ω))
    rw [h1, h2]; exact hfStar_min.2 f hf
  obtain ⟨⟨g₀, hg₀_meas, _, hg₀_ae⟩, hsInf_eq, hmin_eq⟩ :=
    optimizingSelector_exclusion_implies_invariant hVj hVrest hU hYV_drop
      (hfStar_meas.comp e.symm.measurable) hη_meas hR_eq' hR_int
      (hU_indep.comp measurable_id hlift) hg_mono hND hClosed' hfStar'_min h_excl
  have hg₀_ae' : ∀ᵐ ω ∂P, fStar (V ω) = g₀ (coordDrop j (V ω)) :=
    hg₀_ae.mono fun ω hω ↦ (h_split fStar ω) ▸ hω
  have hg₀_sub : (fun v ↦ g₀ (coordDrop j v)) ∈ coordDroppedSubfamily j ℱ :=
    ⟨hClosed fStar hfStar_min.1 g₀ hg₀_meas hg₀_ae', g₀, hg₀_meas, rfl⟩
  have h_img_eq :
      expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L '' ℱ' = expectedRisk P Y V L '' ℱ := by
    ext r; simp only [Set.mem_image, ℱ']
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, integral_congr_ae (ae_of_all P fun ω ↦ congrArg (L (Y ω)) (h_split f ω).symm)⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f ∘ e.symm, ⟨f, hf, rfl⟩,
        integral_congr_ae (ae_of_all P fun ω ↦ congrArg (L (Y ω)) (h_split f ω))⟩
  have h_sub_img_eq :
      expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L '' droppedCoordSubfamily ℱ' =
        expectedRisk P Y V L '' coordDroppedSubfamily j ℱ := by
    ext r; simp only [Set.mem_image, mem_droppedCoordSubfamily_iff, ℱ']
    constructor
    · rintro ⟨_, ⟨⟨f, hf, hfeq⟩, g, hg, heq⟩, rfl⟩
      have h_ae : ∀ᵐ ω ∂P, f (V ω) = g (coordDrop j (V ω)) := ae_of_all P fun ω ↦
        (h_split f ω) ▸ congrFun (hfeq.trans heq) (Vj ω, Vrest ω)
      refine ⟨fun v ↦ g (coordDrop j v), ⟨hClosed f hf g hg h_ae, g, hg, rfl⟩, ?_⟩
      exact integral_congr_ae (ae_of_all P fun ω ↦
        congrArg (L (Y ω)) (congrFun heq (Vj ω, Vrest ω)).symm)
    · rintro ⟨f, ⟨hf, g, hg, rfl⟩, rfl⟩
      have hmem' : (fun q : ℝ × ({i : Fin p // i ≠ j} → ℝ) ↦ g q.2) ∈ ℱ' :=
        ⟨fun v ↦ g (coordDrop j v), hf, funext fun q ↦ by simp [h_drop_symm q]⟩
      exact ⟨fun q ↦ g q.2, ⟨hmem', g, hg, rfl⟩, rfl⟩
  have hrisk_eq :
      expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L fStar' = expectedRisk P Y V L fStar :=
    integral_congr_ae (ae_of_all P fun ω ↦ congrArg (L (Y ω)) (h_split fStar ω))
  rw [h_img_eq, h_sub_img_eq] at hsInf_eq
  rw [h_sub_img_eq, hrisk_eq] at hmin_eq
  exact ⟨⟨g₀, hg₀_meas, hg₀_sub, hg₀_ae'⟩, hsInf_eq, hmin_eq⟩

/-- **Exclusion and invisibility equivalence** (Proposition 9.2) specialized to
`V : Ω → Fin p → ℝ` and coordinate `j : Fin p`. -/
theorem coordDrop_exclusion_iff_invisibility
    {Ω 𝓨 𝓤 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓤] {p : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → 𝓨} {V : Ω → Fin p → ℝ} {j : Fin p} {U : Ω → 𝓤}
    {L : 𝓨 → ℝ → ℝ} {ℱ : Set ((Fin p → ℝ) → ℝ)} {fStar : (Fin p → ℝ) → ℝ}
    {η : ℝ → 𝓤 → ℝ} {R : Ω → ℝ}
    (hV : Measurable V) (hU : Measurable U)
    (hYV_drop : Measurable (fun ω ↦ (Y ω, coordDrop j (V ω))))
    (hfStar_meas : Measurable fStar) (hη_meas : Measurable (Function.uncurry η))
    (hR_eq : R = fun ω ↦ η (fStar (V ω)) (U ω)) (hR_int : Integrable R P)
    (hU_indep : U ⟂ᵢ[P] (fun ω ↦ (V ω, Y ω)))
    (hg_mono : StrictMono (selectorResponseProb P η U))
    (hND : NonDeterministicOutcome P Y (fun ω ↦ V ω j) (fun ω ↦ coordDrop j (V ω)))
    (hClosed : CoordClassClosedAE P V j ℱ) (hfStar_min : IsRiskMinimizer P Y V L ℱ fStar) :
    ShadowExclusion P Y (fun ω ↦ coordDrop j (V ω)) (fun ω ↦ V ω j) R hYV_drop ↔
      ∃ g₀ : ({i : Fin p // i ≠ j} → ℝ) → ℝ,
        Measurable g₀ ∧ ∀ᵐ ω ∂P, fStar (V ω) = g₀ (coordDrop j (V ω)) := by
  refine ⟨fun h_excl ↦ ?_, fun ⟨g₀, hg₀_meas, hg₀_ae⟩ ↦ ?_⟩
  · obtain ⟨⟨g₀, hg₀_meas, _, hg₀_ae⟩, _⟩ :=
      coordDrop_exclusion_implies_invariant hV hU hYV_drop hfStar_meas hη_meas
        hR_eq hR_int hU_indep hg_mono hND hClosed hfStar_min h_excl
    exact ⟨g₀, hg₀_meas, hg₀_ae⟩
  · let e := coordSplitEquiv j
    let Vj : Ω → ℝ := fun ω ↦ V ω j
    let Vrest : Ω → ({i : Fin p // i ≠ j} → ℝ) := fun ω ↦ coordDrop j (V ω)
    have h_split : ∀ ω : Ω, (fStar ∘ e.symm) (Vj ω, Vrest ω) = fStar (V ω) :=
      fun ω ↦ congrArg fStar (e.symm_apply_apply (V ω))
    have hR_eq' : R = fun ω ↦ η ((fStar ∘ e.symm) (Vj ω, Vrest ω)) (U ω) :=
      funext fun ω ↦ by rw [hR_eq]; exact congrArg (η · (U ω)) (h_split ω).symm
    let lift : (Fin p → ℝ) × 𝓨 → ℝ × ({i : Fin p // i ≠ j} → ℝ) × 𝓨 :=
      fun q ↦ (q.1 j, coordDrop j q.1, q.2)
    have hlift : Measurable lift := ((measurable_pi_apply j).comp measurable_fst).prodMk
      (((measurable_coordDrop j).comp measurable_fst).prodMk measurable_snd)
    exact shadowExclusion_of_ae_eq_dropped ((measurable_pi_apply j).comp hV)
      ((measurable_coordDrop j).comp hV) hU hYV_drop hη_meas hR_eq'
      (hU_indep.comp measurable_id hlift) g₀ hg₀_meas
      (hg₀_ae.mono fun ω hω ↦ (h_split ω) ▸ hω)

end FinCoordSpecialization

/-! ### Non-vacuity witness for binary threshold selector with Gaussian noise -/

section Witness

/-- Joint intended-domain witness confirming non-vacuity of the repaired optimizing-selector
model: on `Ω = ((ℝ × ℝ) × ℝ) × ℝ` with independent standard Gaussian `(Vj, Vrest, ε, U)`, outcome
`Y = 2 * Vrest + ε`, quadratic loss over $L^2$-measurable predictors, and binary threshold
selector `R = 1{2 * Vrest ≥ U}`, `selectorResponseProb` is strictly monotone,
`NonDeterministicOutcome` holds, `fStar(v₁, v₂) = 2 * v₂` minimizes expected squared error, and
`ShadowExclusion` holds. -/
theorem binaryThresholdGaussian_witness :
    let γ : Measure ℝ := gaussianReal 0 1
    let P : Measure (((ℝ × ℝ) × ℝ) × ℝ) := ((γ.prod γ).prod γ).prod γ
    let Vj : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun ω ↦ ω.1.1.1
    let Vrest : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun ω ↦ ω.1.1.2
    let ε : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun ω ↦ ω.1.2
    let U : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun ω ↦ ω.2
    let Y : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun ω ↦ 2 * Vrest ω + ε ω
    let L : ℝ → ℝ → ℝ := fun y t ↦ (y - t) ^ 2
    let ℱ : Set ((ℝ × ℝ) → ℝ) :=
      {f | Measurable f ∧ MemLp (fun ω ↦ f (Vj ω, Vrest ω)) 2 P}
    let η : ℝ → ℝ → ℝ := fun t u ↦ if u ≤ t then 1 else 0
    let fStar : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2
    let R : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ := fun ω ↦ η (fStar (Vj ω, Vrest ω)) (U ω)
    have hYV : Measurable (fun ω ↦ (Y ω, Vrest ω)) :=
      ((measurable_const.mul measurable_fst.fst.snd).add measurable_fst.snd).prodMk
        measurable_fst.fst.snd
    StrictMono (selectorResponseProb P η U) ∧
      NonDeterministicOutcome P Y Vj Vrest ∧
      FunctionClassClosedAE P Vj Vrest ℱ ∧
      IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ fStar ∧
      ShadowExclusion P Y Vrest Vj R hYV := by
  intro γ P Vj Vrest ε U Y L ℱ η fStar R hYV
  have : IsProbabilityMeasure γ := inferInstance
  have : IsProbabilityMeasure ((γ.prod γ).prod γ) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hVj : Measurable Vj := measurable_fst.fst.fst
  have hVrest : Measurable Vrest := measurable_fst.fst.snd
  have hε : Measurable ε := measurable_fst.snd
  have hU : Measurable U := measurable_snd
  have h_U_indep_fst : U ⟂ᵢ[P] Prod.fst :=
    (indepFun_prod (μ := (γ.prod γ).prod γ) (ν := γ) measurable_id measurable_id).symm
  have h_U_indep : U ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω, Y ω)) := by
    let φ : ((ℝ × ℝ) × ℝ) → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.1.2, 2 * q.1.2 + q.2)
    have hφ : Measurable φ := measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk ((measurable_const.mul measurable_fst.snd).add measurable_snd))
    exact h_U_indep_fst.comp measurable_id hφ
  have hε_indep_V : ε ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω)) := by
    have h1 : (fun q : (ℝ × ℝ) × ℝ ↦ q.2) ⟂ᵢ[(γ.prod γ).prod γ] (fun q ↦ q.1) :=
      (indepFun_prod (μ := γ.prod γ) (ν := γ) measurable_id measurable_id).symm
    have hmp : MeasurePreserving Prod.fst P ((γ.prod γ).prod γ) := measurePreserving_fst
    rw [indepFun_iff_map_prod_eq_prod_map_map hε.aemeasurable (hVj.prodMk hVrest).aemeasurable]
    have h_eq :=
      h1.map_prod_eq_prod_map_map measurable_snd.aemeasurable measurable_fst.aemeasurable
    have hmap1 : P.map (fun ω ↦ (ε ω, (Vj ω, Vrest ω))) =
        ((γ.prod γ).prod γ).map (fun q ↦ (q.2, q.1)) := by
      rw [← hmp.map_eq, Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_fst]
      rfl
    have hmap2 : P.map ε = ((γ.prod γ).prod γ).map Prod.snd := by
      rw [← hmp.map_eq, Measure.map_map measurable_snd measurable_fst]; rfl
    have hmap3 : P.map (fun ω ↦ (Vj ω, Vrest ω)) = ((γ.prod γ).prod γ).map Prod.fst := by
      rw [← hmp.map_eq, Measure.map_map measurable_fst measurable_fst]; rfl
    rw [hmap1, hmap2, hmap3, h_eq]
  have h_map_U : P.map U = γ := Measure.map_snd_prod.trans (by simp)
  have h_map_ε : P.map ε = γ := by
    have hmp : MeasurePreserving Prod.fst P ((γ.prod γ).prod γ) := measurePreserving_fst
    rw [show ε = Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map measurable_snd measurable_fst,
      hmp.map_eq]
    exact Measure.map_snd_prod.trans (by simp)
  have h_map_Vrest : P.map Vrest = γ := by
    have h1 : MeasurePreserving Prod.fst P ((γ.prod γ).prod γ) := measurePreserving_fst
    have h2 : MeasurePreserving Prod.fst ((γ.prod γ).prod γ) (γ.prod γ) := measurePreserving_fst
    rw [show Vrest = (Prod.snd ∘ Prod.fst) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_snd.comp measurable_fst) measurable_fst, h1.map_eq,
      ← Measure.map_map measurable_snd measurable_fst, h2.map_eq]
    exact Measure.map_snd_prod.trans (by simp)
  have hg_mono : StrictMono (selectorResponseProb P η U) :=
    strictMono_selectorResponseProb_threshold hU fun a b hab ↦ by
      rw [h_map_U]; exact pos_Ioc_of_volume_le_ac (volume_ac_gaussianReal one_ne_zero) hab
  have hND : NonDeterministicOutcome P Y Vj Vrest :=
    nonDeterministicOutcome_of_add_indep_noise hVj hVrest hε
      (measurable_const.mul measurable_snd) rfl hε_indep_V
      (h_map_ε ▸ volume_ac_gaussianReal one_ne_zero)
  have hClosed : FunctionClassClosedAE P Vj Vrest ℱ := fun f hf g hg h_ae ↦
    ⟨hg.comp measurable_snd, hf.2.ae_eq h_ae⟩
  have hε_mem : MemLp ε 2 P := by
    change MemLp (id ∘ ε) 2 P
    rw [← memLp_map_measure_iff measurable_id.aestronglyMeasurable hε.aemeasurable, h_map_ε]
    exact memLp_id_gaussianReal 2
  have hVrest_mem : MemLp Vrest 2 P := by
    change MemLp (id ∘ Vrest) 2 P
    rw [← memLp_map_measure_iff measurable_id.aestronglyMeasurable hVrest.aemeasurable,
      h_map_Vrest]
    exact memLp_id_gaussianReal 2
  have hfStar_mem : fStar ∈ ℱ := ⟨measurable_const.mul measurable_snd, hVrest_mem.const_mul 2⟩
  have hε_mean : ∫ ω, ε ω ∂P = 0 := by
    rw [show (fun ω ↦ ε ω) = fun ω ↦ id (ε ω) from rfl,
      ← integral_map hε.aemeasurable measurable_id.aestronglyMeasurable, h_map_ε]
    exact integral_id_gaussianReal
  have hmin : IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ fStar := by
    refine ⟨hfStar_mem, fun f hf ↦ ?_⟩
    have hdiff_mem : MemLp (fun ω ↦ 2 * Vrest ω - f (Vj ω, Vrest ω)) 2 P :=
      (hVrest_mem.const_mul 2).sub hf.2
    have hdiff_int : Integrable (fun ω ↦ 2 * Vrest ω - f (Vj ω, Vrest ω)) P :=
      hdiff_mem.integrable one_le_two
    have hε_int : Integrable ε P := hε_mem.integrable one_le_two
    have h_sq_diff : Integrable (fun ω ↦ (2 * Vrest ω - f (Vj ω, Vrest ω)) ^ 2) P :=
      memLp_two_iff_integrable_sq hdiff_mem.aestronglyMeasurable |>.mp hdiff_mem
    have h_sq_ε : Integrable (fun ω ↦ (ε ω) ^ 2) P :=
      memLp_two_iff_integrable_sq hε_mem.aestronglyMeasurable |>.mp hε_mem
    have h_ind_cross : (fun ω ↦ 2 * Vrest ω - f (Vj ω, Vrest ω)) ⟂ᵢ[P] ε :=
      (hε_indep_V.symm).comp
        ((measurable_const.mul measurable_snd).sub hf.1) measurable_id
    have h_cross_int : Integrable (fun ω ↦ (2 * Vrest ω - f (Vj ω, Vrest ω)) * ε ω) P :=
      h_ind_cross.integrable_mul hdiff_int hε_int
    have h_cross_mean : ∫ ω, (2 * Vrest ω - f (Vj ω, Vrest ω)) * ε ω ∂P = 0 := by
      rw [h_ind_cross.integral_fun_mul_eq_mul_integral hdiff_int.aestronglyMeasurable
        hε_int.aestronglyMeasurable, hε_mean, mul_zero]
    have h_expand_f : (fun ω ↦ L (Y ω) (f (Vj ω, Vrest ω))) =
        fun ω ↦ (2 * Vrest ω - f (Vj ω, Vrest ω)) ^ 2 +
          2 * ((2 * Vrest ω - f (Vj ω, Vrest ω)) * ε ω) + (ε ω) ^ 2 := funext fun ω ↦ by
      simp only [L, Y]; ring
    have h_expand_star : (fun ω ↦ L (Y ω) (fStar (Vj ω, Vrest ω))) =
        fun ω ↦ (ε ω) ^ 2 := funext fun ω ↦ by
      simp only [L, Y, fStar]; ring
    have h_sum_int : Integrable (fun ω ↦ (2 * Vrest ω - f (Vj ω, Vrest ω)) ^ 2 +
        2 * ((2 * Vrest ω - f (Vj ω, Vrest ω)) * ε ω)) P :=
      h_sq_diff.add (h_cross_int.const_mul 2)
    simp only [expectedRisk_apply, h_expand_f, h_expand_star]
    rw [integral_add h_sum_int h_sq_ε, integral_add h_sq_diff (h_cross_int.const_mul 2),
      integral_const_mul, h_cross_mean, mul_zero, add_zero]
    have h_nonneg : 0 ≤ ∫ ω, (2 * Vrest ω - f (Vj ω, Vrest ω)) ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg _
    linarith
  have h_excl : ShadowExclusion P Y Vrest Vj R hYV :=
    shadowExclusion_of_ae_eq_dropped hVj hVrest hU hYV measurable_threshold_selector rfl
      h_U_indep (fun v₂ ↦ 2 * v₂) (measurable_const.mul measurable_id)
      (ae_of_all P fun _ ↦ rfl)
  exact ⟨hg_mono, hND, hClosed, hmin, h_excl⟩

end Witness

end Papers.arxiv_2610_14695
