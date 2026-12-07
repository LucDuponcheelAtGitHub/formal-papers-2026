module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2610_05804.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Boundary Line and Surface Profiles and Single-Ancestor Integral Operators

This module formalizes the boundary coordinate-axis and coordinate-quadrant pushforward measures on
`Fin d → ℝ`, the first-order small-mutation-rate line and surface density profiles, the rescaled and
unrescaled single-ancestor boundary integral operators, and the multi-index population moment
scaling identities for Conrad J. Burden, *Multi-type branching diffusions with small mutation rates*
(`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `coordAxisMeasure`, `coordPlaneMeasure`,
  `piSingle_add_apply_left`, `piSingle_add_apply_right`,
  `piSingle_add_apply_of_ne`, `integral_coordAxisMeasure`,
  `integral_coordAxisMeasure_eq`,
  `integral_coordAxisMeasure_of_measurable`,
  `integral_coordAxisMeasure_mul_eval`,
  `integral_coordPlaneMeasure`,
  `integral_coordPlaneMeasure_mul_eval`:
  genuine pushforward measures on `Fin d → ℝ` representing $\mathrm{d}u_i \prod_{l \ne i}
  \delta(u_l)\,\mathrm{d}u_l$ and $\mathrm{d}u_i\,\mathrm{d}u_j \prod_{l \ne i,j}
  \delta(u_l)\,\mathrm{d}u_l$, coordinate evaluation lemmas, and Lebesgue integral identities.
* `ancestralZeroProfile`, `lineParProfile`,
  `linePerpProfile`, `surfaceProfile`:
  first-order boundary density profiles $F_0(u_i)$, $F^{\mathrm{line\text{-}par}}(u_i)$,
  $F_j^{\mathrm{line\text{-}perp}}(u_j)$, and $F_j^{\mathrm{surface}}(u_i, u_j)$.
* `oneAncestorUBoundaryIntegral`,
  `oneAncestorUBoundaryIntegral_eq_setIntegrals`,
  `oneAncestorZBoundaryIntegral`,
  `oneAncestorZBoundaryIntegral_const_one`,
  `oneAncestorZBoundaryIntegral_exp_neg_sum`:
  boundary integral operators for $F(\mathbf{u})$ and
  $f^{\mathrm{1\text{-}ancestor}}(t, \mathbf{z}) = \mu(t)^d F(\mu(t)\mathbf{z})$, mass
  normalization invariance, and Laplace transform rescaling.
* `monomialProd`, `multiIndexDeg`,
  `monomialProd_smul`,
  `monomialProd_piSingle_of_forall_ne_zero`,
  `monomialProd_piSingle_eq_zero_of_ne`,
  `monomialProd_piSingle_add_of_forall_ne_zero`,
  `monomialProd_piSingle_add_eq_zero_of_ne`,
  `oneAncestorXBoundaryMoment`,
  `oneAncestorXBoundaryMoment_eq_exp_mul`,
  `oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul`:
  multi-index monomials $\mathbf{u}^{\mathbf{n}}$, total degree $|n|$, boundary evaluation lemmas,
  and single-ancestor $\mathbf{X}(t)$, $\mathbf{Z}(t)$, and $\mathbf{U}(t)$ moment scaling
  identities.
* `IsUniformPosBounded`, `isUniformPosBounded_of_bounds`, `isUniformPosBounded_const`,
  `isUniformPosBounded_const_analyticOnNhd`, `not_integrableOn_ancestralZero_exp_neg_two`:
  uniform positive lower/upper bounds and measurability for the off-diagonal boundary exponents
  $\lambda_{ij}(u_i)$, non-vacuity on positive analytic constants, and a counterexample showing why
  mere positivity and real analyticity on $(0, \infty)$ do not guarantee integrability of
  `ancestralZeroProfile`.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 4.2 (Theorem 1,
  lines 440–462) & Appendix C (Eq. (41), lines 896–898):
  `coordAxisMeasure`, `coordPlaneMeasure`,
  `ancestralZeroProfile`, `lineParProfile`,
  `linePerpProfile`, `surfaceProfile`,
  `oneAncestorUBoundaryIntegral`,
  `oneAncestorZBoundaryIntegral`,
  `oneAncestorZBoundaryIntegral_exp_neg_sum`,
  `IsUniformPosBounded`, `isUniformPosBounded_of_bounds`,
  `isUniformPosBounded_const`,
  `isUniformPosBounded_const_analyticOnNhd`,
  `not_integrableOn_ancestralZero_exp_neg_two`.
* Section 5 (lines 492–512):
  `monomialProd`, `multiIndexDeg`,
  `oneAncestorXBoundaryMoment`,
  `oneAncestorZBoundaryIntegral_const_one`,
  `oneAncestorXBoundaryMoment_eq_exp_mul`,
  `oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul`.

## Formalization Notes

In `arXiv:2610.05804` Section 4.2 (Theorem 1, line 461), the undetermined boundary exponents
$\lambda_{ij}(u_i) > 0$ are described informally as finite, analytic functions on
$\mathbb{R}_{>0}$. Mere pointwise positivity and real analyticity on $(0, \infty)$ are insufficient
for convergence of the integrals in $F_0(u_i)$ and $F_j^{\mathrm{surface}}(u_i, u_j)$: e.g.
$\lambda_{ij}(u_i) = e^{-2 u_i}$ makes `ancestralZeroProfile` non-integrable on $(0, \infty)$
(`not_integrableOn_ancestralZero_exp_neg_two`), while $\lambda_{ij}(u_i) = u_i$ makes the
surface-profile integral diverge (see `InverseLT.lean`). Consequently, the main inversion and
moment theorems explicitly assume `IsUniformPosBounded lam i` (uniform positive lower and upper
bounds $0 < c_1 \le \lambda_{ij}(u_i) \le c_2$ and measurability on $(0, \infty)$), which is
satisfied by all positive analytic constants (`isUniformPosBounded_const_analyticOnNhd`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2610_05804

open ProbabilityTheory

/-! ## Section 1: Boundary Coordinate-Axis and Coordinate-Quadrant Pushforward Measures -/

section BoundaryMeasures

/-- Pushforward of Lebesgue measure on `(0, ∞)` along `u ↦ Pi.single i u`, representing the
boundary coordinate-axis measure $\mathrm{d}u_i \prod_{l \ne i} \delta(u_l)\,\mathrm{d}u_l$ on
`Fin d → ℝ`. -/
noncomputable def coordAxisMeasure {d : ℕ} (i : Fin d) : Measure (Fin d → ℝ) :=
  (Measure.restrict volume (Set.Ioi (0 : ℝ))).map (fun u : ℝ ↦ Pi.single i u)

/-- Definitional expansion of `coordAxisMeasure`. -/
theorem coordAxisMeasure_def {d : ℕ} (i : Fin d) :
    coordAxisMeasure i =
      (Measure.restrict volume (Set.Ioi (0 : ℝ))).map (fun u : ℝ ↦ Pi.single i u) := by rfl

/-- Pushforward of product Lebesgue measure on `(0, ∞) × (0, ∞)` along
`(u_i, u_j) ↦ Pi.single i u_i + Pi.single j u_j`, representing the boundary coordinate-quadrant
measure $\mathrm{d}u_i\,\mathrm{d}u_j \prod_{l \ne i, j} \delta(u_l)\,\mathrm{d}u_l$ on
`Fin d → ℝ` for `j ≠ i`. -/
noncomputable def coordPlaneMeasure {d : ℕ} (i j : Fin d) : Measure (Fin d → ℝ) :=
  ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
    (Measure.restrict volume (Set.Ioi (0 : ℝ)))).map
    (fun p : ℝ × ℝ ↦ Pi.single i p.1 + Pi.single j p.2)

/-- Definitional expansion of `coordPlaneMeasure`. -/
theorem coordPlaneMeasure_def {d : ℕ} (i j : Fin d) :
    coordPlaneMeasure i j =
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))).map
        (fun p : ℝ × ℝ ↦ Pi.single i p.1 + Pi.single j p.2) := by rfl

/-- First active coordinate of `Pi.single i ui + Pi.single j uj` when `j ≠ i`. -/
theorem piSingle_add_apply_left {d : ℕ} {i j : Fin d} (hij : j ≠ i) (ui uj : ℝ) :
    (Pi.single i ui + Pi.single j uj : Fin d → ℝ) i = ui := by
  simp [Pi.single_eq_of_ne hij.symm]

/-- Second active coordinate of `Pi.single i ui + Pi.single j uj` when `j ≠ i`. -/
theorem piSingle_add_apply_right {d : ℕ} {i j : Fin d} (hij : j ≠ i) (ui uj : ℝ) :
    (Pi.single i ui + Pi.single j uj : Fin d → ℝ) j = uj := by
  simp [Pi.single_eq_of_ne hij]

/-- Off-plane coordinate of `Pi.single i ui + Pi.single j uj` for `k ≠ i` and `k ≠ j`. -/
theorem piSingle_add_apply_of_ne {d : ℕ} {i j k : Fin d} (hki : k ≠ i) (hkj : k ≠ j)
    (ui uj : ℝ) :
    (Pi.single i ui + Pi.single j uj : Fin d → ℝ) k = 0 := by
  simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

private lemma continuous_piSingle {d : ℕ} (i : Fin d) :
    Continuous (fun u : ℝ ↦ (Pi.single i u : Fin d → ℝ)) :=
  continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa using continuous_id'
    · simpa [Pi.single_eq_of_ne hki] using continuous_const

private lemma measurableEmbedding_piSingle {d : ℕ} (i : Fin d) :
    MeasurableEmbedding (fun u : ℝ ↦ (Pi.single i u : Fin d → ℝ)) := by
  have hli : Function.LeftInverse (fun v : Fin d → ℝ ↦ v i) (fun u : ℝ ↦ Pi.single i u) :=
    fun u ↦ by simp
  exact (hli.isClosedEmbedding (continuous_apply i) (continuous_piSingle i)).measurableEmbedding

private lemma measurableEmbedding_piSingle_add {d : ℕ} {i j : Fin d} (hij : j ≠ i) :
    MeasurableEmbedding (fun p : ℝ × ℝ ↦ (Pi.single i p.1 + Pi.single j p.2 : Fin d → ℝ)) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (Pi.single i p.1 + Pi.single j p.2 : Fin d → ℝ)) :=
    ((continuous_piSingle i).comp continuous_fst).add ((continuous_piSingle j).comp continuous_snd)
  have hli : Function.LeftInverse (fun v : Fin d → ℝ ↦ (v i, v j))
      (fun p : ℝ × ℝ ↦ Pi.single i p.1 + Pi.single j p.2) :=
    fun p ↦ Prod.ext (piSingle_add_apply_left hij p.1 p.2) (piSingle_add_apply_right hij p.1 p.2)
  exact (hli.isClosedEmbedding ((continuous_apply i).prodMk (continuous_apply j))
    hcont).measurableEmbedding

/-- Pushforward integral identity for `coordAxisMeasure` under
`AEStronglyMeasurable`. -/
theorem integral_coordAxisMeasure {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (coordAxisMeasure i)) :
    ∫ u, g u ∂(coordAxisMeasure i) = ∫ ui in Set.Ioi (0 : ℝ), g (Pi.single i ui) :=
  integral_map (continuous_piSingle i).measurable.aemeasurable hg

/-- Pushforward integral identity for `coordAxisMeasure` for an arbitrary
integrand `g : (Fin d → ℝ) → ℝ` via the closed embedding `u ↦ Pi.single i u`. -/
theorem integral_coordAxisMeasure_eq {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) :
    ∫ u, g u ∂(coordAxisMeasure i) = ∫ ui in Set.Ioi (0 : ℝ), g (Pi.single i ui) :=
  (measurableEmbedding_piSingle i).integral_map _

/-- Pushforward integral identity for `coordAxisMeasure` when `g` is
`Measurable`. -/
theorem integral_coordAxisMeasure_of_measurable {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ}
    (hg : Measurable g) :
    ∫ u, g u ∂(coordAxisMeasure i) = ∫ ui in Set.Ioi (0 : ℝ), g (Pi.single i ui) :=
  integral_coordAxisMeasure i hg.aestronglyMeasurable

/-- Factored pushforward integral identity along `coordAxisMeasure` for products
`u ↦ w u * p (u i)`. -/
theorem integral_coordAxisMeasure_mul_eval {d : ℕ} (i : Fin d) (w : (Fin d → ℝ) → ℝ)
    (p : ℝ → ℝ) :
    ∫ u, w u * p (u i) ∂(coordAxisMeasure i) =
      ∫ ui in Set.Ioi (0 : ℝ), w (Pi.single i ui) * p ui := by
  rw [integral_coordAxisMeasure_eq]
  simp only [Pi.single_eq_same]

private lemma add_map_restrict_Ioi_ac :
    (((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
      (Measure.restrict volume (Set.Ioi (0 : ℝ)))).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) ≪
      Measure.restrict volume (Set.Ioi (0 : ℝ)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  have hpre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) :=
    hs.preimage continuous_add.measurable
  rw [Measure.map_apply continuous_add.measurable hs, Measure.prod_apply hpre,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
  rw [Measure.restrict_apply (hpre.preimage measurable_prodMk_left)]
  have hsub : Prod.mk a ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) ∩ Set.Ioi (0 : ℝ) ⊆
      (fun b : ℝ ↦ a + b) ⁻¹' (s ∩ Set.Ioi (0 : ℝ)) :=
    fun b hb ↦ ⟨hb.1, add_pos ha hb.2⟩
  have h0 : volume ((fun b : ℝ ↦ a + b) ⁻¹' (s ∩ Set.Ioi (0 : ℝ))) = 0 := by
    rw [measure_preimage_add]
    rwa [Measure.restrict_apply hs] at hs0
  exact measure_mono_null hsub h0

private lemma map_addLeft_restrict_Ioi (a : ℝ) :
    (Measure.restrict volume (Set.Ioi (0 : ℝ))).map (MeasurableEquiv.addLeft a) =
      Measure.restrict volume (Set.Ioi a) := by
  ext t ht
  rw [Measure.map_apply (MeasurableEquiv.addLeft a).measurable ht,
    Measure.restrict_apply (ht.preimage (MeasurableEquiv.addLeft a).measurable),
    Measure.restrict_apply ht]
  have hset : ((MeasurableEquiv.addLeft a : ℝ → ℝ) ⁻¹' t) ∩ Set.Ioi (0 : ℝ) =
      (fun b : ℝ ↦ a + b) ⁻¹' (t ∩ Set.Ioi a) := by
    ext b; simp
  rw [hset, measure_preimage_add]

private lemma aestronglyMeasurable_of_comp_add_prod {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 + p.2))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ))))) :
    AEStronglyMeasurable f (Measure.restrict volume (Set.Ioi (0 : ℝ))) := by
  set μ₀ : Measure ℝ := Measure.restrict volume (Set.Ioi (0 : ℝ))
  have hae : ∀ᵐ a ∂μ₀, AEStronglyMeasurable (fun b : ℝ ↦ f (a + b)) μ₀ := hf.prodMk_left
  have hex : ∀ n : ℕ, ∃ a ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
      AEStronglyMeasurable (fun b : ℝ ↦ f (a + b)) μ₀ := fun n ↦ by
    by_contra! hnot
    have hpos : μ₀ (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hsub : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆
        {a : ℝ | ¬AEStronglyMeasurable (fun b : ℝ ↦ f (a + b)) μ₀} :=
      fun a ha hP ↦ hnot a ha hP
    exact hpos (measure_mono_null hsub (ae_iff.mp hae))
  choose a ha_Ioo ha_meas using hex
  have hUnion : (⋃ n : ℕ, Set.Ioi (a n)) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioi]
    refine ⟨fun ⟨n, hn⟩ ↦ (ha_Ioo n).1.trans hn, fun hx ↦ ?_⟩
    rcases exists_nat_one_div_lt hx with ⟨n, hn⟩
    exact ⟨n, (ha_Ioo n).2.trans hn⟩
  change AEStronglyMeasurable f (Measure.restrict volume (Set.Ioi (0 : ℝ)))
  rw [← hUnion]
  refine AEStronglyMeasurable.iUnion fun n ↦ ?_
  rw [← map_addLeft_restrict_Ioi (a n),
    (MeasurableEquiv.addLeft (a n)).measurableEmbedding.aestronglyMeasurable_map_iff]
  exact ha_meas n

/-- Fubini pushforward integral identity for `coordPlaneMeasure`. -/
theorem integral_coordPlaneMeasure {d : ℕ} (i j : Fin d) {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable (fun p : ℝ × ℝ ↦ g (Pi.single i p.1 + Pi.single j p.2))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ))))) :
    ∫ u, g u ∂(coordPlaneMeasure i j) =
      ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ), g (Pi.single i ui + Pi.single j uj) := by
  by_cases hij : j ≠ i
  · rw [coordPlaneMeasure_def, (measurableEmbedding_piSingle_add hij).integral_map,
      integral_prod _ hg]
  · push Not at hij
    subst j
    set μ₀ : Measure ℝ := Measure.restrict volume (Set.Ioi (0 : ℝ))
    let f : ℝ → ℝ := fun s ↦ g (Pi.single i s)
    have hsingle : (fun p : ℝ × ℝ ↦ (Pi.single i p.1 + Pi.single i p.2 : Fin d → ℝ)) =
        (fun s : ℝ ↦ (Pi.single i s : Fin d → ℝ)) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
      funext fun p ↦ by simp [Pi.single_add]
    have hmap : coordPlaneMeasure i i =
        ((μ₀.prod μ₀).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).map (fun s : ℝ ↦ Pi.single i s) := by
      rw [coordPlaneMeasure_def, hsingle,
        Measure.map_map (continuous_piSingle i).measurable continuous_add.measurable]
    have hf_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (μ₀.prod μ₀) := by
      simpa [f, Pi.single_add] using hg.aestronglyMeasurable
    have hf_ac : AEStronglyMeasurable f ((μ₀.prod μ₀).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
      (aestronglyMeasurable_of_comp_add_prod hf_prod).mono_ac add_map_restrict_Ioi_ac
    rw [hmap, (measurableEmbedding_piSingle i).integral_map,
      integral_map continuous_add.measurable.aemeasurable hf_ac, ← integral_prod _ hg]
    simp only [f, Pi.single_add]

/-- Factored Fubini pushforward integral identity along `coordPlaneMeasure` for
`j ≠ i` and products `u ↦ w u * p (u i) (u j)`. -/
theorem integral_coordPlaneMeasure_mul_eval {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    {w : (Fin d → ℝ) → ℝ} {p : ℝ → ℝ → ℝ}
    (hg : Integrable (fun q : ℝ × ℝ ↦ w (Pi.single i q.1 + Pi.single j q.2) * p q.1 q.2)
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ))))) :
    ∫ u, w u * p (u i) (u j) ∂(coordPlaneMeasure i j) =
      ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        w (Pi.single i ui + Pi.single j uj) * p ui uj := by
  have hg' : Integrable (fun q : ℝ × ℝ ↦
      (fun u : Fin d → ℝ ↦ w u * p (u i) (u j)) (Pi.single i q.1 + Pi.single j q.2))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
    refine hg.congr (Eventually.of_forall fun q ↦ ?_)
    simp only [piSingle_add_apply_left hij, piSingle_add_apply_right hij]
  rw [integral_coordPlaneMeasure i j hg']
  refine setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦
    setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ ?_
  simp only [piSingle_add_apply_left hij, piSingle_add_apply_right hij]

end BoundaryMeasures

/-! ## Section 2: First-Order Line and Surface Density Profiles -/

section DensityProfiles

/-- Leading-order plus regularized ancestral boundary line profile
$F_0(u_i) = e^{-u_i} - \beta(t) u_i e^{-u_i} \sum_{j \ne i} \frac{Q_{ij}}{\lambda_{ij}(u_i)}$. -/
noncomputable def ancestralZeroProfile {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (ui : ℝ) : ℝ :=
  Real.exp (-ui) -
    fellerBeta α t * ui * Real.exp (-ui) * ∑ j ∈ Finset.univ.erase i, Q i j / lam i j ui

/-- Definitional expansion of `ancestralZeroProfile`. -/
theorem ancestralZeroProfile_def {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) :
    ancestralZeroProfile α t Q lam i = fun ui ↦
      Real.exp (-ui) -
        fellerBeta α t * ui * Real.exp (-ui) *
          ∑ j ∈ Finset.univ.erase i, Q i j / lam i j ui := by rfl

@[simp, grind =] theorem ancestralZeroProfile_apply {d : ℕ} (α t : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (ui : ℝ) :
    ancestralZeroProfile α t Q lam i ui =
      Real.exp (-ui) -
        fellerBeta α t * ui * Real.exp (-ui) *
          ∑ j ∈ Finset.univ.erase i, Q i j / lam i j ui := by rfl

/-- Parallel ancestral coordinate-axis line profile
$F^{\mathrm{line\text{-}par}}(u_i) = \frac{1}{2\alpha} Q_{ii}
\bigl(\alpha t (1 - u_i e^{\alpha t}) + (1 - e^{\alpha t}) \gamma_{\mathrm{EM}} u_i\bigr)
e^{-u_i}$. -/
noncomputable def lineParProfile {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (ui : ℝ) : ℝ :=
  (1 / (2 * α)) * Q i i *
    (α * t * (1 - ui * Real.exp (α * t)) +
      (1 - Real.exp (α * t)) * Real.eulerMascheroniConstant * ui) *
    Real.exp (-ui)

/-- Definitional expansion of `lineParProfile`. -/
theorem lineParProfile_def {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    lineParProfile α t Q i = fun ui ↦
      (1 / (2 * α)) * Q i i *
        (α * t * (1 - ui * Real.exp (α * t)) +
          (1 - Real.exp (α * t)) * Real.eulerMascheroniConstant * ui) *
        Real.exp (-ui) := by rfl

@[simp, grind =] theorem lineParProfile_apply {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (ui : ℝ) :
    lineParProfile α t Q i ui =
      (1 / (2 * α)) * Q i i *
        (α * t * (1 - ui * Real.exp (α * t)) +
          (1 - Real.exp (α * t)) * Real.eulerMascheroniConstant * ui) *
        Real.exp (-ui) := by rfl

/-- Perpendicular mutant coordinate-axis line profile
$F_j^{\mathrm{line\text{-}perp}}(u_j) = \frac{1}{2\alpha} Q_{ij}
\bigl(E_1(u_j) - E_1(u_j e^{\alpha t}) e^{(e^{\alpha t} - 1) u_j}\bigr)$. -/
noncomputable def linePerpProfile {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (uj : ℝ) : ℝ :=
  (1 / (2 * α)) * Q i j *
    (Real.expIntegralE1 uj -
      Real.expIntegralE1 (uj * Real.exp (α * t)) * Real.exp ((Real.exp (α * t) - 1) * uj))

/-- Definitional expansion of `linePerpProfile`. -/
theorem linePerpProfile_def {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    linePerpProfile α t Q i j = fun uj ↦
      (1 / (2 * α)) * Q i j *
        (Real.expIntegralE1 uj -
          Real.expIntegralE1 (uj * Real.exp (α * t)) *
            Real.exp ((Real.exp (α * t) - 1) * uj)) := by rfl

@[simp, grind =] theorem linePerpProfile_apply {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (uj : ℝ) :
    linePerpProfile α t Q i j uj =
      (1 / (2 * α)) * Q i j *
        (Real.expIntegralE1 uj -
          Real.expIntegralE1 (uj * Real.exp (α * t)) *
            Real.exp ((Real.exp (α * t) - 1) * uj)) := by rfl

/-- Two-allele segregating quadrant surface profile $F_j^{\mathrm{surface}}(u_i, u_j)$. -/
noncomputable def surfaceProfile {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i j : Fin d) (ui uj : ℝ) : ℝ :=
  (1 / (2 * α)) * Q i j *
    ((Real.exp (α * t) - 1) * uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * ui -
      Real.exp (α * t) * (ui * Real.exp (α * t) - 2) *
        Real.expIntegralE1 (uj * Real.exp (α * t)) * Real.exp ((Real.exp (α * t) - 1) * uj) +
      (ui - 2) * Real.expIntegralE1 uj) *
    Real.exp (-ui)

/-- Definitional expansion of `surfaceProfile`. -/
theorem surfaceProfile_def {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i j : Fin d) :
    surfaceProfile α t θ Q lam i j = fun ui uj ↦
      (1 / (2 * α)) * Q i j *
        ((Real.exp (α * t) - 1) * uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * ui -
          Real.exp (α * t) * (ui * Real.exp (α * t) - 2) *
            Real.expIntegralE1 (uj * Real.exp (α * t)) *
              Real.exp ((Real.exp (α * t) - 1) * uj) +
          (ui - 2) * Real.expIntegralE1 uj) *
        Real.exp (-ui) := by rfl

@[simp, grind =] theorem surfaceProfile_apply {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i j : Fin d) (ui uj : ℝ) :
    surfaceProfile α t θ Q lam i j ui uj =
      (1 / (2 * α)) * Q i j *
        ((Real.exp (α * t) - 1) * uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * ui -
          Real.exp (α * t) * (ui * Real.exp (α * t) - 2) *
            Real.expIntegralE1 (uj * Real.exp (α * t)) *
              Real.exp ((Real.exp (α * t) - 1) * uj) +
          (ui - 2) * Real.expIntegralE1 uj) *
        Real.exp (-ui) := by rfl

end DensityProfiles

/-! ## Section 3: Boundary Integral Operators, Moment Scaling, and Exponent Bounds -/

section BoundaryOperatorsAndMoments

/-- Boundary integral operator pairing a test observable `g : (Fin d → ℝ) → ℝ` against the
first-order rescaled single-ancestor distribution $F(\mathbf{u})$. -/
noncomputable def oneAncestorUBoundaryIntegral {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (g : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ u, g u * ancestralZeroProfile α t Q lam i (u i) ∂(coordAxisMeasure i)) +
    θ * ((∫ u, g u * lineParProfile α t Q i (u i) ∂(coordAxisMeasure i)) +
      ∑ j ∈ Finset.univ.erase i,
        (∫ u, g u * linePerpProfile α t Q i j (u j) ∂(coordAxisMeasure j)) +
      ∑ j ∈ Finset.univ.erase i,
        (∫ u, g u * surfaceProfile α t θ Q lam i j (u i) (u j) ∂(coordPlaneMeasure i j)))

/-- Definitional expansion of `oneAncestorUBoundaryIntegral`. -/
theorem oneAncestorUBoundaryIntegral_def {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (g : (Fin d → ℝ) → ℝ) :
    oneAncestorUBoundaryIntegral α t θ Q lam i g =
      (∫ u, g u * ancestralZeroProfile α t Q lam i (u i) ∂(coordAxisMeasure i)) +
        θ * ((∫ u, g u * lineParProfile α t Q i (u i) ∂(coordAxisMeasure i)) +
          ∑ j ∈ Finset.univ.erase i,
            (∫ u, g u * linePerpProfile α t Q i j (u j) ∂(coordAxisMeasure j)) +
          ∑ j ∈ Finset.univ.erase i,
            (∫ u, g u * surfaceProfile α t θ Q lam i j (u i) (u j)
              ∂(coordPlaneMeasure i j))) := by rfl

/-- Reduction of `oneAncestorUBoundaryIntegral` to 1D and iterated 2D Lebesgue
integrals over `(0, ∞)` when each off-diagonal surface integrand is product-integrable. -/
theorem oneAncestorUBoundaryIntegral_eq_setIntegrals {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    {g : (Fin d → ℝ) → ℝ}
    (hsurf : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
        g (Pi.single i p.1 + Pi.single j p.2) * surfaceProfile α t θ Q lam i j p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ))))) :
    oneAncestorUBoundaryIntegral α t θ Q lam i g =
      (∫ ui in Set.Ioi (0 : ℝ), g (Pi.single i ui) * ancestralZeroProfile α t Q lam i ui) +
        θ * ((∫ ui in Set.Ioi (0 : ℝ), g (Pi.single i ui) * lineParProfile α t Q i ui) +
          ∑ j ∈ Finset.univ.erase i,
            (∫ uj in Set.Ioi (0 : ℝ), g (Pi.single j uj) * linePerpProfile α t Q i j uj) +
          ∑ j ∈ Finset.univ.erase i,
            ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
              g (Pi.single i ui + Pi.single j uj) * surfaceProfile α t θ Q lam i j ui uj) := by
  have hperp : (∑ j ∈ Finset.univ.erase i,
      ∫ u, g u * linePerpProfile α t Q i j (u j) ∂(coordAxisMeasure j)) =
      ∑ j ∈ Finset.univ.erase i,
        ∫ uj in Set.Ioi (0 : ℝ), g (Pi.single j uj) * linePerpProfile α t Q i j uj :=
    Finset.sum_congr rfl fun j _ ↦ integral_coordAxisMeasure_mul_eval j g _
  have hsurf' : (∑ j ∈ Finset.univ.erase i,
      ∫ u, g u * surfaceProfile α t θ Q lam i j (u i) (u j) ∂(coordPlaneMeasure i j)) =
      ∑ j ∈ Finset.univ.erase i,
        ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
          g (Pi.single i ui + Pi.single j uj) * surfaceProfile α t θ Q lam i j ui uj :=
    Finset.sum_congr rfl fun j hj ↦
      integral_coordPlaneMeasure_mul_eval (Finset.ne_of_mem_erase hj) (hsurf j hj)
  rw [oneAncestorUBoundaryIntegral_def, integral_coordAxisMeasure_mul_eval,
    integral_coordAxisMeasure_mul_eval, hperp, hsurf']

/-- Scalar homogeneity of `oneAncestorUBoundaryIntegral`. -/
theorem oneAncestorUBoundaryIntegral_const_mul {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (c : ℝ) (g : (Fin d → ℝ) → ℝ) :
    oneAncestorUBoundaryIntegral α t θ Q lam i (fun u ↦ c * g u) =
      c * oneAncestorUBoundaryIntegral α t θ Q lam i g := by
  simp only [oneAncestorUBoundaryIntegral_def, mul_assoc, integral_const_mul, ← Finset.mul_sum]
  ring

/-- Boundary integral operator for the single-ancestor $\mathbf{Z}(t)$-scale distribution
$f^{\mathrm{1\text{-}ancestor}}(t, \mathbf{z})\,\mathrm{d}^d\mathbf{z} =
\mu(t)^d F(\mu(t)\mathbf{z})\,\mathrm{d}^d\mathbf{z}$. -/
noncomputable def oneAncestorZBoundaryIntegral {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (h : (Fin d → ℝ) → ℝ) : ℝ :=
  oneAncestorUBoundaryIntegral α t θ Q lam i (fun u ↦ h ((fellerMu α t)⁻¹ • u))

/-- Definitional expansion of `oneAncestorZBoundaryIntegral`. -/
theorem oneAncestorZBoundaryIntegral_def {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (h : (Fin d → ℝ) → ℝ) :
    oneAncestorZBoundaryIntegral α t θ Q lam i h =
      oneAncestorUBoundaryIntegral α t θ Q lam i (fun u ↦ h ((fellerMu α t)⁻¹ • u)) := by rfl

/-- Scalar homogeneity of `oneAncestorZBoundaryIntegral`. -/
theorem oneAncestorZBoundaryIntegral_const_mul {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (c : ℝ) (h : (Fin d → ℝ) → ℝ) :
    oneAncestorZBoundaryIntegral α t θ Q lam i (fun z ↦ c * h z) =
      c * oneAncestorZBoundaryIntegral α t θ Q lam i h :=
  oneAncestorUBoundaryIntegral_const_mul α t θ Q lam i c (fun u ↦ h ((fellerMu α t)⁻¹ • u))

/-- Total-mass normalization invariance between `oneAncestorZBoundaryIntegral` and
`oneAncestorUBoundaryIntegral` on the unit observable `fun _ ↦ 1`. -/
theorem oneAncestorZBoundaryIntegral_const_one {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) :
    oneAncestorZBoundaryIntegral α t θ Q lam i (fun _ ↦ 1) =
      oneAncestorUBoundaryIntegral α t θ Q lam i (fun _ ↦ 1) := by rfl

/-- Laplace transform rescaling between $\mathbf{Z}(t)$ and $\mathbf{U}(t) = \mu(t)\mathbf{Z}(t)$
(`s_k = φ_k / \mu(t)`). -/
theorem oneAncestorZBoundaryIntegral_exp_neg_sum {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (φ : Fin d → ℝ) :
    oneAncestorZBoundaryIntegral α t θ Q lam i (fun z ↦ Real.exp (-∑ k, φ k * z k)) =
      oneAncestorUBoundaryIntegral α t θ Q lam i
        (fun u ↦ Real.exp (-∑ k, (φ k / fellerMu α t) * u k)) := by
  rw [oneAncestorZBoundaryIntegral_def]
  congr 1; ext u; congr 1; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Multi-index monomial $\mathbf{u}^{\mathbf{n}} = \prod_{l=1}^d u_l^{n_l}$. -/
def monomialProd {d : ℕ} (n : Fin d → ℕ) (u : Fin d → ℝ) : ℝ :=
  ∏ l : Fin d, (u l) ^ (n l)

/-- Definitional expansion of `monomialProd`. -/
theorem monomialProd_def {d : ℕ} (n : Fin d → ℕ) (u : Fin d → ℝ) :
    monomialProd n u = ∏ l : Fin d, (u l) ^ (n l) := by rfl

@[simp, grind =] theorem monomialProd_zero {d : ℕ} (u : Fin d → ℝ) :
    monomialProd 0 u = 1 := by
  simp [monomialProd_def]

/-- Total degree $|n| = \sum_{l=1}^d n_l$ of a multi-index `n : Fin d → ℕ`. -/
def multiIndexDeg {d : ℕ} (n : Fin d → ℕ) : ℕ :=
  ∑ l : Fin d, n l

/-- Definitional expansion of `multiIndexDeg`. -/
theorem multiIndexDeg_def {d : ℕ} (n : Fin d → ℕ) :
    multiIndexDeg n = ∑ l : Fin d, n l := by rfl

@[simp, grind =] theorem multiIndexDeg_zero {d : ℕ} :
    multiIndexDeg (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexDeg_def]

/-- Homogeneous scaling of `monomialProd` by `c : ℝ`:
`(c • u)^n = c^{|n|} u^n`. -/
theorem monomialProd_smul {d : ℕ} (n : Fin d → ℕ) (c : ℝ) (u : Fin d → ℝ) :
    monomialProd n (c • u) = c ^ multiIndexDeg n * monomialProd n u := by
  simp only [monomialProd_def, multiIndexDeg_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Evaluation of `monomialProd` on `Pi.single i ui` when `n` is supported on
`{i}`. -/
theorem monomialProd_piSingle_of_forall_ne_zero {d : ℕ} {n : Fin d → ℕ} {i : Fin d}
    (hn : ∀ k ≠ i, n k = 0) (ui : ℝ) :
    monomialProd n (Pi.single i ui) = ui ^ (n i) := by
  rw [monomialProd_def, Finset.prod_eq_single i (fun k _ hki ↦ by simp [hn k hki]) (by simp),
    Pi.single_eq_same]

/-- Vanishing of `monomialProd` on `Pi.single i ui` when `n k ≠ 0` for some
`k ≠ i`. -/
theorem monomialProd_piSingle_eq_zero_of_ne {d : ℕ} {n : Fin d → ℕ} {i k : Fin d}
    (hki : k ≠ i) (hnk : n k ≠ 0) (ui : ℝ) :
    monomialProd n (Pi.single i ui) = 0 := by
  rw [monomialProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Pi.single_eq_of_ne hki, hnk])

/-- Evaluation of `monomialProd` on `Pi.single i ui + Pi.single j uj` (`j ≠ i`)
when `n` is supported on `{i, j}`. -/
theorem monomialProd_piSingle_add_of_forall_ne_zero {d : ℕ} {n : Fin d → ℕ} {i j : Fin d}
    (hij : j ≠ i) (hn : ∀ k, k ≠ i → k ≠ j → n k = 0) (ui uj : ℝ) :
    monomialProd n (Pi.single i ui + Pi.single j uj) = ui ^ (n i) * uj ^ (n j) := by
  rw [monomialProd_def, ← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin d)))
    (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hn k hk.1 hk.2]),
    Finset.prod_pair hij.symm, piSingle_add_apply_left hij, piSingle_add_apply_right hij]

/-- Vanishing of `monomialProd` on `Pi.single i ui + Pi.single j uj` when
`n k ≠ 0` for some `k ∉ {i, j}`. -/
theorem monomialProd_piSingle_add_eq_zero_of_ne {d : ℕ} {n : Fin d → ℕ} {i j k : Fin d}
    (hki : k ≠ i) (hkj : k ≠ j) (hnk : n k ≠ 0) (ui uj : ℝ) :
    monomialProd n (Pi.single i ui + Pi.single j uj) = 0 := by
  rw [monomialProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    (by rw [piSingle_add_apply_of_ne hki hkj, zero_pow hnk])

/-- Single-ancestor multi-index moment operator for the unscaled population
$\mathbf{X}(t) = e^{\alpha t}\mathbf{Z}(t)$. -/
noncomputable def oneAncestorXBoundaryMoment {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (n : Fin d → ℕ) : ℝ :=
  oneAncestorZBoundaryIntegral α t θ Q lam i (fun z ↦ monomialProd n (Real.exp (α * t) • z))

/-- Definitional expansion of `oneAncestorXBoundaryMoment`. -/
theorem oneAncestorXBoundaryMoment_def {d : ℕ} (α t θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (n : Fin d → ℕ) :
    oneAncestorXBoundaryMoment α t θ Q lam i n =
      oneAncestorZBoundaryIntegral α t θ Q lam i
        (fun z ↦ monomialProd n (Real.exp (α * t) • z)) := by rfl

/-- Exponential drift scaling between single-ancestor $\mathbf{X}(t)$-moments and
$\mathbf{Z}(t)$-moments via $e^{|n| \alpha t}$. -/
theorem oneAncestorXBoundaryMoment_eq_exp_mul {d : ℕ} (α t θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (n : Fin d → ℕ) :
    oneAncestorXBoundaryMoment α t θ Q lam i n =
      Real.exp ((multiIndexDeg n : ℝ) * α * t) *
        oneAncestorZBoundaryIntegral α t θ Q lam i (monomialProd n) := by
  rw [oneAncestorXBoundaryMoment_def]
  simp_rw [monomialProd_smul]
  rw [oneAncestorZBoundaryIntegral_const_mul, ← Real.exp_nat_mul, mul_assoc]

/-- Feller scale identity between single-ancestor $\mathbf{X}(t)$-moments and
$\mathbf{U}(t)$-moments via $\beta(t)^{|n|}$ for `0 < t`. -/
theorem oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    (θ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    (n : Fin d → ℕ) :
    oneAncestorXBoundaryMoment α t θ Q lam i n =
      (fellerBeta α t) ^ (multiIndexDeg n) *
        oneAncestorUBoundaryIntegral α t θ Q lam i (monomialProd n) := by
  have hscale : Real.exp (α * t) * (fellerMu α t)⁻¹ = fellerBeta α t := by
    rw [fellerMu_inv α ht, ← mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring,
      Real.exp_zero, one_mul]
  rw [oneAncestorXBoundaryMoment_def, oneAncestorZBoundaryIntegral_def]
  have hfun : (fun u : Fin d → ℝ ↦
      monomialProd n (Real.exp (α * t) • ((fellerMu α t)⁻¹ • u))) =
      fun u ↦ (fellerBeta α t) ^ (multiIndexDeg n) * monomialProd n u := by
    ext u
    rw [smul_smul, hscale, monomialProd_smul]
  rw [hfun, oneAncestorUBoundaryIntegral_const_mul]

/-- Uniform positive lower/upper bounds and measurability of the off-diagonal boundary exponents
`u ↦ lam i j u` (`j ≠ i`) on `(0, ∞)`. -/
def IsUniformPosBounded {d : ℕ} (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ j ≠ i, Measurable (lam i j) ∧ ∀ u > 0, lam i j u ∈ Set.Icc c₁ c₂

/-- Definitional expansion of `IsUniformPosBounded`. -/
theorem isUniformPosBounded_def {d : ℕ} (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) :
    IsUniformPosBounded lam i ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ j ≠ i, Measurable (lam i j) ∧ ∀ u > 0, lam i j u ∈ Set.Icc c₁ c₂ := Iff.rfl

@[grind =] theorem isUniformPosBounded_iff {d : ℕ} {lam : Fin d → Fin d → ℝ → ℝ}
    {i : Fin d} :
    IsUniformPosBounded lam i ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ j ≠ i, Measurable (lam i j) ∧ ∀ u > 0, lam i j u ∈ Set.Icc c₁ c₂ := Iff.rfl

/-- Any measurable family of off-diagonal exponents `u ↦ lam i j u` (`j ≠ i`) uniformly bounded
in `[c₁, c₂]` with `0 < c₁ ≤ c₂` on `(0, ∞)` satisfies `IsUniformPosBounded lam i`. -/
theorem isUniformPosBounded_of_bounds {d : ℕ} (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hmeas : ∀ j ≠ i, Measurable (lam i j))
    (hbound : ∀ j ≠ i, ∀ u > 0, lam i j u ∈ Set.Icc c₁ c₂) :
    IsUniformPosBounded lam i :=
  ⟨c₁, c₂, hc₁, hc, fun j hj ↦ ⟨hmeas j hj, hbound j hj⟩⟩

/-- Any positive constant `c > 0` defines a family of off-diagonal exponents satisfying
`IsUniformPosBounded`. -/
theorem isUniformPosBounded_const {d : ℕ} (i : Fin d) {c : ℝ} (hc : 0 < c) :
    IsUniformPosBounded (fun _ _ _ ↦ c) i :=
  ⟨c, c, hc, le_rfl, fun _ _ ↦ ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩⟩

/-- Any positive constant `c > 0` satisfies both `IsUniformPosBounded` and real
analyticity `AnalyticOnNhd ℝ (fun _ : ℝ ↦ c) (Set.Ioi 0)` on `(0, ∞)`. -/
theorem isUniformPosBounded_const_analyticOnNhd {d : ℕ} (i : Fin d) {c : ℝ} (hc : 0 < c) :
    IsUniformPosBounded (fun _ _ _ ↦ c) i ∧ AnalyticOnNhd ℝ (fun _ : ℝ ↦ c) (Set.Ioi 0) :=
  ⟨isUniformPosBounded_const i hc, analyticOnNhd_const⟩

/-- Counterexample showing that pointwise positivity and real analyticity on `(0, ∞)` do not
imply integrability of `ancestralZeroProfile`: for `lam _ _ u = Real.exp (-2 * u)` (strictly
positive and real analytic on `(0, ∞)`), `finTwoAsymmGenerator`, any `α : ℝ`, and `0 < t`, the
ancestral profile `ui ↦ ancestralZeroProfile α t finTwoAsymmGenerator lam 0 ui` fails to be
integrable on `(0, ∞)`. -/
theorem not_integrableOn_ancestralZero_exp_neg_two (α : ℝ) {t : ℝ} (ht : 0 < t) :
    let lam : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ u ↦ Real.exp (-2 * u)
    (∀ i j u, 0 < u → 0 < lam i j u) ∧
      (∀ i j, AnalyticOnNhd ℝ (lam i j) (Set.Ioi 0)) ∧
      ¬ IntegrableOn (fun ui : ℝ ↦ ancestralZeroProfile α t finTwoAsymmGenerator lam 0 ui)
        (Set.Ioi 0) := by
  intro lam
  refine ⟨fun _ _ _ _ ↦ Real.exp_pos _, fun _ _ u _ ↦ ?_, fun hint ↦ ?_⟩
  · simp_rw [lam, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_analytic (-2 * u)).comp (analyticAt_const.mul analyticAt_id)
  · have hexp : IntegrableOn (fun ui : ℝ ↦ Real.exp (-ui)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun u _ ↦ by simp) measurableSet_Ioi
    have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have hbeta_pos : 0 < fellerBeta α t := fellerBeta_pos α ht
    have hdiff_eq : ∀ ui : ℝ,
        ((fellerBeta α t / 3)⁻¹) *
            (Real.exp (-ui) - ancestralZeroProfile α t finTwoAsymmGenerator lam 0 ui) =
          ui * Real.exp ui := fun ui ↦ by
      rw [ancestralZeroProfile_apply, herase, Finset.sum_singleton]
      have hQ01 : finTwoAsymmGenerator 0 1 = 1 / 3 := by simp [finTwoAsymmGenerator_apply]
      rw [hQ01]
      have hexp_ratio : Real.exp (-ui) / Real.exp (-2 * ui) = Real.exp ui := by
        rw [← Real.exp_sub]; congr 1; ring
      dsimp only [lam]
      rw [sub_sub_cancel, show fellerBeta α t * ui * Real.exp (-ui) * (1 / 3 / Real.exp (-2 * ui)) =
        (fellerBeta α t / 3) * (ui * (Real.exp (-ui) / Real.exp (-2 * ui))) by ring, hexp_ratio,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hint_growth : IntegrableOn (fun ui : ℝ ↦ ui * Real.exp ui) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hexp.sub hint).const_mul ((fellerBeta α t / 3)⁻¹))
        (fun ui _ ↦ hdiff_eq ui) measurableSet_Ioi
    have hint_Ici : IntegrableOn (fun ui : ℝ ↦ ui * Real.exp ui) (Set.Ici 1) :=
      hint_growth.mono_set (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici 1) := by
      refine hint_Ici.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ui (hui : 1 ≤ ui)
      have hexp_ge : 1 ≤ Real.exp ui := Real.one_le_exp (by linarith)
      rw [norm_one]
      nlinarith
    have hmeas_lt : volume (Set.Ici (1 : ℝ)) < ⊤ :=
      ((integrableOn_const_iff (C := (1 : ℝ))).mp hconst_int).resolve_left (by simp)
    simp [Real.volume_Ici] at hmeas_lt

end BoundaryOperatorsAndMoments

end Papers.arxiv_2610_05804
