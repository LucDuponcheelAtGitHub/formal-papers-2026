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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_14695.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.PiSystem

/-!
# Relevance and Exclusion Under an Optimizing Selector

This module formalizes Section 9 of Michael Bücker's
"The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`), covering Proposition 9.1 and Proposition 9.2:

- **Covariate exclusion & optimizing selector setup**: covariates split as `(Vj, Vrest)` into
  arbitrary measurable spaces `𝓥₁ × 𝓥₂`, almost-sure closure `FunctionClassClosedAE`, the
  dropped-coordinate subfamily `droppedCoordSubfamily` ($\mathcal{F}_{-j}$), expected risk
  `expectedRisk`, risk minimization `IsRiskMinimizer`, strict-convexity uniqueness, expected
  response probability `selectorResponseProb` $g(t) = E_U[\eta(t, U)]$, and conditional
  non-determinism `NonDeterministicOutcome`.
- **Conditional expectation bridge**: product Fubini conditional expectation
  `condExp_comp_prod_of_indepFun` and conditional-independence collapse
  `condExp_prodMk_eq_of_condIndepFun`.
- **Selection by an optimizing scorer** (Proposition 9.1):
  `optimizingSelector_exclusion_implies_invariant`.
- **Exclusion and invisibility equivalence** (Proposition 9.2):
  `shadowExclusion_of_ae_eq_dropped`, `exclusion_iff_invisibility`.

Coordinate-drop specializations to `Fin p → ℝ`, sufficient criteria for
`NonDeterministicOutcome` and threshold monotonicity, and the Gaussian binary-threshold witness
live in `Papers.arxiv_2610_14695.OptimizingSelectorCoord`.

All results are proved under standard Lean axioms.

## Source correspondence

- Proposition 9.1: `optimizingSelector_exclusion_implies_invariant`.
- Proposition 9.2: `exclusion_iff_invisibility`.
- Compiled-source repairs for binary threshold selectors (`StrictMono g` on `g(t) = E_U[η(t, U)]`)
  and conditional non-determinism (`NonDeterministicOutcome`) are recorded in
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory ENNReal

/-! ### Carriers, function classes, and optimizing-selector definitions -/

section Carriers

/-- Almost-sure closure of `ℱ` under dropping `Vj`: if `f ∈ ℱ` agrees `P`-a.s. with a
measurable function `g (Vrest ω)`, then `fun p ↦ g p.2` lies in `ℱ`. -/
@[expose] def FunctionClassClosedAE {Ω 𝓥₁ 𝓥₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓥₂]
    (P : Measure Ω) (Vj : Ω → 𝓥₁) (Vrest : Ω → 𝓥₂) (ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∀ g : 𝓥₂ → ℝ, Measurable g →
    (∀ᵐ ω ∂P, f (Vj ω, Vrest ω) = g (Vrest ω)) → (fun p : 𝓥₁ × 𝓥₂ ↦ g p.2) ∈ ℱ

/-- Definitional expansion of `FunctionClassClosedAE`. -/
theorem functionClassClosedAE_def {Ω 𝓥₁ 𝓥₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓥₂]
    (P : Measure Ω) (Vj : Ω → 𝓥₁) (Vrest : Ω → 𝓥₂) (ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)) :
    FunctionClassClosedAE P Vj Vrest ℱ ↔
      ∀ f ∈ ℱ, ∀ g : 𝓥₂ → ℝ, Measurable g →
        (∀ᵐ ω ∂P, f (Vj ω, Vrest ω) = g (Vrest ω)) → (fun p : 𝓥₁ × 𝓥₂ ↦ g p.2) ∈ ℱ :=
  Iff.rfl

/-- Subfamily $\mathcal{F}_{-j} \subset \mathcal{F}$ of functions depending measurably only on
the remaining coordinates `Vrest`. -/
@[expose] def droppedCoordSubfamily {𝓥₁ 𝓥₂ : Type*} [MeasurableSpace 𝓥₂]
    (ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)) : Set ((𝓥₁ × 𝓥₂) → ℝ) :=
  {f ∈ ℱ | ∃ g : 𝓥₂ → ℝ, Measurable g ∧ f = fun p ↦ g p.2}

/-- Membership characterization for `droppedCoordSubfamily`. -/
@[simp, grind =]
theorem mem_droppedCoordSubfamily_iff {𝓥₁ 𝓥₂ : Type*} [MeasurableSpace 𝓥₂]
    (ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)) (f : (𝓥₁ × 𝓥₂) → ℝ) :
    f ∈ droppedCoordSubfamily ℱ ↔
      f ∈ ℱ ∧ ∃ g : 𝓥₂ → ℝ, Measurable g ∧ f = fun p ↦ g p.2 :=
  Iff.rfl

/-- Inclusion `droppedCoordSubfamily ℱ ⊆ ℱ`. -/
theorem droppedCoordSubfamily_subset {𝓥₁ 𝓥₂ : Type*} [MeasurableSpace 𝓥₂]
    (ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)) : droppedCoordSubfamily ℱ ⊆ ℱ :=
  fun _ hf ↦ hf.1

/-- Expected risk $E[L(Y, f(V))]$ under measure `P`. -/
@[expose] noncomputable def expectedRisk {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → 𝓨) (V : Ω → 𝓥) (L : 𝓨 → ℝ → ℝ) (f : 𝓥 → ℝ) : ℝ :=
  ∫ ω, L (Y ω) (f (V ω)) ∂P

/-- Definitional expansion of `expectedRisk`. -/
theorem expectedRisk_def {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → 𝓨) (V : Ω → 𝓥) (L : 𝓨 → ℝ → ℝ) :
    expectedRisk P Y V L = fun f ↦ ∫ ω, L (Y ω) (f (V ω)) ∂P :=
  rfl

/-- Pointwise evaluation of `expectedRisk`. -/
@[simp, grind =]
theorem expectedRisk_apply {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → 𝓨) (V : Ω → 𝓥) (L : 𝓨 → ℝ → ℝ) (f : 𝓥 → ℝ) :
    expectedRisk P Y V L f = ∫ ω, L (Y ω) (f (V ω)) ∂P :=
  rfl

/-- `fStar` minimizes expected risk $E[L(Y, f(V))]$ over `ℱ`. -/
@[expose] def IsRiskMinimizer {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → 𝓨) (V : Ω → 𝓥) (L : 𝓨 → ℝ → ℝ)
    (ℱ : Set (𝓥 → ℝ)) (fStar : 𝓥 → ℝ) : Prop :=
  fStar ∈ ℱ ∧ ∀ f ∈ ℱ, expectedRisk P Y V L fStar ≤ expectedRisk P Y V L f

/-- Definitional expansion of `IsRiskMinimizer`. -/
theorem isRiskMinimizer_def {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → 𝓨) (V : Ω → 𝓥) (L : 𝓨 → ℝ → ℝ)
    (ℱ : Set (𝓥 → ℝ)) (fStar : 𝓥 → ℝ) :
    IsRiskMinimizer P Y V L ℱ fStar ↔
      fStar ∈ ℱ ∧ ∀ f ∈ ℱ, expectedRisk P Y V L fStar ≤ expectedRisk P Y V L f :=
  Iff.rfl

/-- A risk minimizer realizes the infimum expected risk over `ℱ`. -/
theorem IsRiskMinimizer.expectedRisk_eq_sInf {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → 𝓨} {V : Ω → 𝓥} {L : 𝓨 → ℝ → ℝ}
    {ℱ : Set (𝓥 → ℝ)} {fStar : 𝓥 → ℝ} (hmin : IsRiskMinimizer P Y V L ℱ fStar) :
    expectedRisk P Y V L fStar = sInf (expectedRisk P Y V L '' ℱ) := by
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨_, fStar, hmin.1, rfl⟩ fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ hmin.2 f hf
  · exact csInf_le ⟨expectedRisk P Y V L fStar, fun _ ⟨f, hf, hfeq⟩ ↦ hfeq ▸ hmin.2 f hf⟩
      ⟨fStar, hmin.1, rfl⟩

/-- **Strict-convexity uniqueness of risk minimizers**: if `L (Y ω) ·` is strictly convex on `ℝ`
for `P`-a.e. `ω` and `ℱ` is convex, any two integrable risk minimizers in `ℱ` agree `P`-a.s. -/
theorem IsRiskMinimizer.ae_eq_of_strictConvex {Ω 𝓨 𝓥 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → 𝓨} {V : Ω → 𝓥} {L : 𝓨 → ℝ → ℝ}
    {ℱ : Set (𝓥 → ℝ)} {f₁ f₂ : 𝓥 → ℝ} (hconv : Convex ℝ ℱ)
    (hL_sc : ∀ᵐ ω ∂P, StrictConvexOn ℝ Set.univ (L (Y ω)))
    (hmin₁ : IsRiskMinimizer P Y V L ℱ f₁) (hmin₂ : IsRiskMinimizer P Y V L ℱ f₂)
    (hint₁ : Integrable (fun ω ↦ L (Y ω) (f₁ (V ω))) P)
    (hint₂ : Integrable (fun ω ↦ L (Y ω) (f₂ (V ω))) P)
    (hint_mid : Integrable
      (fun ω ↦ L (Y ω) (((1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂) (V ω))) P) :
    ∀ᵐ ω ∂P, f₁ (V ω) = f₂ (V ω) := by
  let fMid : 𝓥 → ℝ := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
  have hfMid_mem : fMid ∈ ℱ :=
    hconv hmin₁.1 hmin₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hle_ae : ∀ᵐ ω ∂P, L (Y ω) (fMid (V ω)) ≤
      (1 / 2 : ℝ) * L (Y ω) (f₁ (V ω)) + (1 / 2 : ℝ) * L (Y ω) (f₂ (V ω)) := by
    filter_upwards [hL_sc] with ω hω
    by_cases heq : f₁ (V ω) = f₂ (V ω)
    · have hm : fMid (V ω) = f₁ (V ω) := by
        simp only [fMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq]; ring
      rw [hm, heq]; linarith
    · exact (hω.2 trivial trivial heq (by norm_num) (by norm_num) (by norm_num)).le
  have hint_rhs : Integrable (fun ω ↦ (1 / 2 : ℝ) * L (Y ω) (f₁ (V ω)) +
      (1 / 2 : ℝ) * L (Y ω) (f₂ (V ω))) P :=
    (hint₁.const_mul _).add (hint₂.const_mul _)
  have h_eq_risk : expectedRisk P Y V L f₁ = expectedRisk P Y V L f₂ :=
    le_antisymm (hmin₁.2 f₂ hmin₂.1) (hmin₂.2 f₁ hmin₁.1)
  have h_int_eq : ∫ ω, L (Y ω) (fMid (V ω)) ∂P = ∫ ω, ((1 / 2 : ℝ) * L (Y ω) (f₁ (V ω)) +
      (1 / 2 : ℝ) * L (Y ω) (f₂ (V ω))) ∂P := by
    refine le_antisymm (integral_mono_ae hint_mid hint_rhs hle_ae) ?_
    rw [integral_add (hint₁.const_mul _) (hint₂.const_mul _), integral_const_mul,
      integral_const_mul]
    change (1 / 2 : ℝ) * expectedRisk P Y V L f₁ + (1 / 2 : ℝ) * expectedRisk P Y V L f₂ ≤
      expectedRisk P Y V L fMid
    rw [← h_eq_risk]
    linarith [hmin₁.2 fMid hfMid_mem]
  have hdiff_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * L (Y ω) (f₁ (V ω)) +
      (1 / 2 : ℝ) * L (Y ω) (f₂ (V ω)) - L (Y ω) (fMid (V ω))) P :=
    hint_rhs.sub hint_mid
  have hdiff_zero : ∫ ω, ((1 / 2 : ℝ) * L (Y ω) (f₁ (V ω)) +
      (1 / 2 : ℝ) * L (Y ω) (f₂ (V ω)) - L (Y ω) (fMid (V ω))) ∂P = 0 := by
    rw [integral_sub hint_rhs hint_mid, h_int_eq, sub_self]
  have h_ae_eq := (integral_eq_zero_iff_of_nonneg_ae
    (hle_ae.mono fun _ h ↦ sub_nonneg.mpr h) hdiff_int).mp hdiff_zero
  filter_upwards [hL_sc, h_ae_eq] with ω hsc hω
  by_contra hne
  have hlt : L (Y ω) ((1 / 2 : ℝ) • f₁ (V ω) + (1 / 2 : ℝ) • f₂ (V ω)) <
      (1 / 2 : ℝ) • L (Y ω) (f₁ (V ω)) + (1 / 2 : ℝ) • L (Y ω) (f₂ (V ω)) :=
    hsc.2 trivial trivial hne (by norm_num) (by norm_num) (by norm_num)
  simp only [fMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hlt hω
  linarith

/-- Squared error loss `(y, t) ↦ (y - t) ^ 2` is strictly convex on `ℝ` for every `y : ℝ`. -/
theorem strictConvexOn_sq_loss (y : ℝ) : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ (y - t) ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ hxz a b ha hb hab ↦ ?_⟩
  have hprod : 0 < a * b * (x - z) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxz))
  have ha' : a = 1 - b := by linarith
  simp only [smul_eq_mul]
  have hid : a * (y - x) ^ 2 + b * (y - z) ^ 2 - (y - (a * x + b * z)) ^ 2 =
      a * b * (x - z) ^ 2 := by
    subst ha'; ring
  linarith

/-- Expected response function
$g(t) = E_U[\eta(t, U)] = \int \eta(t, u)\,d(P \circ U^{-1})(u)$. -/
@[expose] noncomputable def selectorResponseProb {Ω 𝓤 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓤] (P : Measure Ω) (η : ℝ → 𝓤 → ℝ) (U : Ω → 𝓤) (t : ℝ) : ℝ :=
  ∫ u, η t u ∂(P.map U)

/-- Definitional expansion of `selectorResponseProb`. -/
theorem selectorResponseProb_def {Ω 𝓤 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓤]
    (P : Measure Ω) (η : ℝ → 𝓤 → ℝ) (U : Ω → 𝓤) :
    selectorResponseProb P η U = fun t ↦ ∫ u, η t u ∂(P.map U) :=
  rfl

/-- Pointwise evaluation of `selectorResponseProb`. -/
@[simp, grind =]
theorem selectorResponseProb_apply {Ω 𝓤 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓤]
    (P : Measure Ω) (η : ℝ → 𝓤 → ℝ) (U : Ω → 𝓤) (t : ℝ) :
    selectorResponseProb P η U t = ∫ u, η t u ∂(P.map U) :=
  rfl

/-- If `η t u` is strictly monotone in `t` for every `u` and integrable under `P.map U`, then
the expected response probability `selectorResponseProb P η U` is strictly monotone. -/
theorem strictMono_selectorResponseProb_of_pointwise {Ω 𝓤 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓤] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : ℝ → 𝓤 → ℝ} {U : Ω → 𝓤} (hU : Measurable U)
    (hη_mono : ∀ u, StrictMono (fun t ↦ η t u))
    (hη_int : ∀ t, Integrable (fun u ↦ η t u) (P.map U)) :
    StrictMono (selectorResponseProb P η U) := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  intro a b hab
  simp only [selectorResponseProb_apply]
  have hdiff_pos : 0 < ∫ u, (η b u - η a u) ∂(P.map U) := by
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ sub_nonneg.mpr (hη_mono u hab).le)
      ((hη_int b).sub (hη_int a))]
    have hsupp : Function.support (fun u ↦ η b u - η a u) = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ sub_ne_zero.mpr (hη_mono u hab).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub (hη_int b) (hη_int a)] at hdiff_pos
  linarith

/-- Conditional measurability bridge (`NonDeterministicOutcome`): any `(Vj, Vrest)`-measurable
function agreeing `P`-a.s. with a `(Y, Vrest)`-measurable function agrees `P`-a.s. with a
`Vrest`-measurable function. -/
@[expose] def NonDeterministicOutcome {Ω 𝓨 𝓥₁ 𝓥₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂]
    (P : Measure Ω) (Y : Ω → 𝓨) (Vj : Ω → 𝓥₁) (Vrest : Ω → 𝓥₂) : Prop :=
  ∀ (φ : 𝓥₁ × 𝓥₂ → ℝ) (ψ : 𝓨 × 𝓥₂ → ℝ),
    Measurable φ → Measurable ψ →
    (∀ᵐ ω ∂P, φ (Vj ω, Vrest ω) = ψ (Y ω, Vrest ω)) →
    ∃ g : 𝓥₂ → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, φ (Vj ω, Vrest ω) = g (Vrest ω)

/-- Definitional expansion of `NonDeterministicOutcome`. -/
theorem nonDeterministicOutcome_def {Ω 𝓨 𝓥₁ 𝓥₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂]
    (P : Measure Ω) (Y : Ω → 𝓨) (Vj : Ω → 𝓥₁) (Vrest : Ω → 𝓥₂) :
    NonDeterministicOutcome P Y Vj Vrest ↔
      ∀ (φ : 𝓥₁ × 𝓥₂ → ℝ) (ψ : 𝓨 × 𝓥₂ → ℝ),
        Measurable φ → Measurable ψ →
        (∀ᵐ ω ∂P, φ (Vj ω, Vrest ω) = ψ (Y ω, Vrest ω)) →
        ∃ g : 𝓥₂ → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, φ (Vj ω, Vrest ω) = g (Vrest ω) :=
  Iff.rfl

end Carriers

/-! ### Measurable left inverse for strictly monotone functions -/

section TechnicalLemmas

/-- Logit recovers the argument of `Real.sigmoid`: `Real.log (σ(t) / (1 - σ(t))) = t`. -/
theorem logit_sigmoid_eq (t : ℝ) :
    Real.log (Real.sigmoid t / (1 - Real.sigmoid t)) = t := by
  have h1 : 1 + Real.exp (-t) ≠ 0 := by positivity
  rw [← expit_def, expit_apply]
  have hsub : 1 - (1 + Real.exp (-t))⁻¹ = Real.exp (-t) * (1 + Real.exp (-t))⁻¹ := by
    field_simp; ring
  have hfrac : (1 + Real.exp (-t))⁻¹ / (Real.exp (-t) * (1 + Real.exp (-t))⁻¹) = Real.exp t := by
    rw [Real.exp_neg]; field_simp
  rw [hsub, hfrac, Real.log_exp]

/-- Measurable left inverse for any `StrictMono` function `g : ℝ → ℝ`. -/
theorem strictMono_exists_measurable_leftInverse {g : ℝ → ℝ} (hg : StrictMono g) :
    ∃ gInv : ℝ → ℝ, Measurable gInv ∧ ∀ t, gInv (g t) = t := by
  let ψ : ℝ → ℝ := fun y ↦ sSup (Real.sigmoid '' {t : ℝ | g t ≤ y})
  have hψ_mono : Monotone ψ := by
    intro y₁ y₂ hy
    by_cases hne : ({t : ℝ | g t ≤ y₁} : Set ℝ).Nonempty
    · refine csSup_le_csSup ⟨1, fun _ ⟨t, _, ht⟩ ↦ ht ▸ (Real.sigmoid_lt_one t).le⟩
        (hne.image Real.sigmoid) (Set.image_mono fun t ht ↦ ht.trans hy)
    · have hempty : Real.sigmoid '' {t : ℝ | g t ≤ y₁} = ∅ := by
        rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]
      dsimp only [ψ]; rw [hempty, Real.sSup_empty]
      by_cases hne₂ : ({t : ℝ | g t ≤ y₂} : Set ℝ).Nonempty
      · obtain ⟨t₂, ht₂⟩ := hne₂
        exact le_csSup_of_le ⟨1, fun _ ⟨t, _, ht⟩ ↦ ht ▸ (Real.sigmoid_lt_one t).le⟩
          ⟨t₂, ht₂, rfl⟩ (Real.sigmoid_pos t₂).le
      · rw [Set.not_nonempty_iff_eq_empty] at hne₂; simp [hne₂]
  let gInv : ℝ → ℝ := fun y ↦ Real.log (ψ y / (1 - ψ y))
  refine ⟨gInv, Real.measurable_log.comp (hψ_mono.measurable.div
    (measurable_const.sub hψ_mono.measurable)), fun t ↦ ?_⟩
  have hset : {s : ℝ | g s ≤ g t} = Set.Iic t := Set.ext fun _ ↦ hg.le_iff_le
  have hψ_val : ψ (g t) = Real.sigmoid t := by
    dsimp only [ψ]; rw [hset]
    refine le_antisymm (csSup_le ((Set.nonempty_Iic (a := t)).image Real.sigmoid) ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩; exact Real.sigmoid_strictMono.monotone hs
    · exact le_csSup ⟨Real.sigmoid t, fun _ ⟨s, hs, h⟩ ↦ h ▸ Real.sigmoid_strictMono.monotone hs⟩
        ⟨t, le_rfl, rfl⟩
  dsimp only [gInv]; rw [hψ_val, logit_sigmoid_eq]

end TechnicalLemmas

/-! ### Conditional expectation invariance under independence and conditional independence -/

section ConditionalExpectationBridge

/-- **Product Fubini conditional expectation**: if `U ⟂ᵢ[P] W` and `F (W ω, U ω)` is integrable,
then $E[F(W, U) \mid W] = \int F(W, u)\,d(P \circ U^{-1})(u)$ almost surely. -/
theorem condExp_comp_prod_of_indepFun {Ω 𝓦 𝓤 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓦] [MeasurableSpace 𝓤] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → 𝓦} {U : Ω → 𝓤} (hW : Measurable W) (hU : Measurable U)
    (hUW : U ⟂ᵢ[P] W) {F : 𝓦 × 𝓤 → ℝ} (hF : Measurable F)
    (hF_int : Integrable (fun ω ↦ F (W ω, U ω)) P) :
    P[fun ω ↦ F (W ω, U ω) | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ ∫ u, F (W ω, u) ∂(P.map U) := by
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have h_prod := hUW.symm.map_prod_eq_prod_map_map hW.aemeasurable hU.aemeasurable
  have hF_prod_int : Integrable F ((P.map W).prod (P.map U)) := by
    rw [← h_prod]
    exact (integrable_map_measure hF.aestronglyMeasurable
      (hW.prodMk hU).aemeasurable).mpr hF_int
  let gF : 𝓦 → ℝ := fun w ↦ ∫ u, F (w, u) ∂(P.map U)
  have hgF_prod_int : Integrable gF (P.map W) := hF_prod_int.integral_prod_left
  have hgF_int : Integrable (fun ω ↦ gF (W ω)) P :=
    (integrable_map_measure hgF_prod_int.aestronglyMeasurable hW.aemeasurable).mp hgF_prod_int
  have hgF_smW : StronglyMeasurable[MeasurableSpace.comap W inferInstance] (fun ω ↦ gF (W ω)) :=
    hF.stronglyMeasurable.integral_prod_right'.comp_measurable (Measurable.of_comap_le le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hW.comap_le hF_int
    (fun s _ _ ↦ hgF_int.integrableOn) ?_ hgF_smW.aestronglyMeasurable).symm
  rintro s ⟨t, ht, rfl⟩ _
  change ∫ ω in W ⁻¹' t, gF (W ω) ∂P = ∫ ω in W ⁻¹' t, F (W ω, U ω) ∂P
  rw [← setIntegral_map ht hgF_prod_int.aestronglyMeasurable hW.aemeasurable,
    show W ⁻¹' t = (fun ω ↦ (W ω, U ω)) ⁻¹' (t ×ˢ Set.univ) by ext; simp,
    ← setIntegral_map (ht.prod MeasurableSet.univ)
      (h_prod ▸ hF_prod_int.aestronglyMeasurable) (hW.prodMk hU).aemeasurable,
    h_prod, setIntegral_prod F hF_prod_int.integrableOn]
  exact setIntegral_congr_fun ht fun _ _ ↦ setIntegral_univ.symm

/-- **Conditional expectation collapse under conditional independence**: if `Z ⟂ᵢ[K, hK; P] R`
and `R : Ω → ℝ` is measurable and integrable, then `P[R | (K, Z)] =ᵐ[P] P[R | K]`. -/
theorem condExp_prodMk_eq_of_condIndepFun {Ω 𝓧 𝓩 : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → 𝓧} {Z : Ω → 𝓩} {R : Ω → ℝ}
    (hK : Measurable K) (hZ : Measurable Z) (hR : Measurable R)
    (hR_int : Integrable R P) (h_ind : Z ⟂ᵢ[K, hK; P] R) :
    P[R | MeasurableSpace.comap (fun ω ↦ (K ω, Z ω)) inferInstance] =ᵐ[P]
      P[R | MeasurableSpace.comap K inferInstance] := by
  let mK : Unit → MeasurableSpace Ω := fun _ ↦ MeasurableSpace.comap K inferInstance
  let mZ : Unit → MeasurableSpace Ω := fun _ ↦ MeasurableSpace.comap Z inferInstance
  let mR : Unit → MeasurableSpace Ω := fun _ ↦ MeasurableSpace.comap R inferInstance
  let mKZ : Unit → MeasurableSpace Ω :=
    fun _ ↦ MeasurableSpace.comap (fun ω ↦ (K ω, Z ω)) inferInstance
  have hmK_le : mK () ≤ mΩ := hK.comap_le
  have hmZ_le : mZ () ≤ mΩ := hZ.comap_le
  have hmR_le : mR () ≤ mΩ := hR.comap_le
  have hmKZ_le : mKZ () ≤ mΩ := (hK.prodMk hZ).comap_le
  have hmKZ_sup : mKZ () = mK () ⊔ mZ () := MeasurableSpace.comap_prodMk K Z
  have hmK_le_KZ : mK () ≤ mKZ () := hmKZ_sup ▸ le_sup_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmKZ_le hR_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hmK_le_KZ).aestronglyMeasurable).symm
  let piSet : Set (Set Ω) :=
    {u : Set Ω | ∃ A B : Set Ω, MeasurableSet[mK ()] A ∧ MeasurableSet[mZ ()] B ∧ u = A ∩ B}
  have hmKZ_gen : mKZ () = MeasurableSpace.generateFrom piSet := by
    rw [hmKZ_sup]
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact fun A hA ↦
        MeasurableSpace.measurableSet_generateFrom ⟨A, Set.univ, hA, .univ, by simp⟩
    · exact fun B hB ↦
        MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, B, .univ, hB, by simp⟩
    · have hle1 : mK () ≤ mK () ⊔ mZ () := le_sup_left
      have hle2 : mZ () ≤ mK () ⊔ mZ () := le_sup_right
      rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (hle1 A hA).inter (hle2 B hB)
  have hπ_inter : IsPiSystem piSet := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.inter_inter_inter_comm A₁ B₁ A₂ B₂⟩
  intro s hs _
  induction s, hs using MeasurableSpace.induction_on_inter hmKZ_gen hπ_inter with
  | empty => simp only [setIntegral_empty]
  | compl t htm ih =>
    have htm' : MeasurableSet t := hmKZ_le t htm
    have htot := integral_condExp hmK_le (f := R) (μ := P)
    have ih' := ih (measure_lt_top P t)
    linarith [integral_add_compl htm' (integrable_condExp (f := R) (m := mK ()) (μ := P)),
      integral_add_compl htm' hR_int]
  | iUnion f hdisj hfm ih =>
    rw [integral_iUnion (fun i ↦ hmKZ_le _ (hfm i)) hdisj integrable_condExp.integrableOn,
      integral_iUnion (fun i ↦ hmKZ_le _ (hfm i)) hdisj hR_int.integrableOn]
    exact congr_arg tsum (funext fun i ↦ ih i (measure_lt_top P (f i)))
  | basic t ht =>
    rcases ht with ⟨A, B, hA, hB, rfl⟩
    have hA' : MeasurableSet A := hmK_le A hA
    have hB' : MeasurableSet B := hmZ_le B hB
    refine MemLp.induction_stronglyMeasurable hmR_le ENNReal.one_ne_top
      (fun f : Ω → ℝ ↦ ∫ ω in A ∩ B, (P[f | mK ()]) ω ∂P = ∫ ω in A ∩ B, f ω ∂P)
      ?_ ?_ ?_ ?_ (memLp_one_iff_integrable.mpr hR_int)
      (Measurable.of_comap_le (m₁ := mR ()) le_rfl).stronglyMeasurable.aestronglyMeasurable
    · intro c C hC _
      have hC' : MeasurableSet C := hmR_le C hC
      have h_ind_eq : C.indicator (fun _ ↦ c) = c • C.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : ω ∈ C <;> simp [hω]
      have h_ce_smul : P[C.indicator (fun _ ↦ c) | mK ()] =ᵐ[P]
          c • P[C.indicator (fun _ ↦ (1 : ℝ)) | mK ()] := h_ind_eq ▸ condExp_smul c _ (mK ())
      rw [setIntegral_congr_ae (hA'.inter hB') (h_ce_smul.mono fun _ h _ ↦ h)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      rw [setIntegral_congr_fun (hA'.inter hB') fun ω _ ↦ congrFun h_ind_eq ω,
        Pi.smul_def, show (∫ ω in A ∩ B, c • C.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
          c * ∫ ω in A ∩ B, C.indicator (fun _ ↦ (1 : ℝ)) ω ∂P from by
          simp_rw [smul_eq_mul, integral_const_mul]]
      congr 1
      let gB : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
      let gC : Ω → ℝ := C.indicator (fun _ ↦ (1 : ℝ))
      have hgB_int : Integrable gB P := (integrable_const (1 : ℝ)).indicator hB'
      have hgB_ce_int : Integrable (gB * P[gC | mK ()]) P :=
        integrable_condExp.bdd_mul (c := 1) hgB_int.aestronglyMeasurable
          (ae_of_all P fun ω ↦ by by_cases hω : ω ∈ B <;> simp [gB, hω])
      have h_lhs_calc : ∫ ω in A ∩ B, (P[gC | mK ()]) ω ∂P =
          ∫ ω in A, (P[gB | mK ()] * P[gC | mK ()]) ω ∂P := by
        rw [← setIntegral_indicator hB']
        rw [setIntegral_congr_fun hA' fun ω _ ↦
            show B.indicator (P[gC | mK ()]) ω = (gB * P[gC | mK ()]) ω by
              by_cases hω : ω ∈ B <;> simp [gB, hω],
          ← setIntegral_condExp hmK_le hgB_ce_int hA]
        exact setIntegral_congr_ae hA'
          ((condExp_mul_of_stronglyMeasurable_right
            (stronglyMeasurable_condExp (m := mK ()) (f := gC) (μ := P))
            hgB_ce_int hgB_int).mono fun _ h _ ↦ h)
      have h_ci := (condIndepFun_iff (mK ()) hmK_le Z R hZ hR P).mp h_ind B C hB hC
      rw [h_lhs_calc, ← setIntegral_congr_ae hA' (h_ci.mono fun _ h _ ↦ h),
        setIntegral_condExp hmK_le ((integrable_const (1 : ℝ)).indicator (hB'.inter hC')) hA,
        ← setIntegral_indicator hB']
      exact setIntegral_congr_fun hA' fun ω _ ↦ by
        by_cases hω : ω ∈ B <;> by_cases hCω : ω ∈ C <;> simp [hω, hCω]
    · intro u v _ hu hv _ _ hu_eq hv_eq
      have hu_int := memLp_one_iff_integrable.mp hu
      have hv_int := memLp_one_iff_integrable.mp hv
      rw [setIntegral_congr_ae (hA'.inter hB')
          ((condExp_add hu_int hv_int (mK ())).mono fun _ h _ ↦ h),
        integral_add' integrable_condExp.integrableOn integrable_condExp.integrableOn,
        hu_eq, hv_eq, ← integral_add' hu_int.integrableOn hv_int.integrableOn]
    · have h_eq_clm :
          (fun f : lpMeas ℝ ℝ (mR ()) 1 P ↦ ∫ ω in A ∩ B, (P[(f : Ω → ℝ) | mK ()]) ω ∂P) =
          fun f : lpMeas ℝ ℝ (mR ()) 1 P ↦
            ∫ ω in A ∩ B, (condExpL1CLM ℝ hmK_le P (f : Ω →₁[P] ℝ)) ω ∂P := funext fun f ↦ by
        have hce := condExp_ae_eq_condExpL1CLM hmK_le (L1.integrable_coeFn (f : Ω →₁[P] ℝ))
        rw [Integrable.toL1_coeFn] at hce
        exact setIntegral_congr_ae (hA'.inter hB') (hce.mono fun _ h _ ↦ h)
      refine isClosed_eq ?_
        ((continuous_setIntegral (A ∩ B)).comp (Submodule.subtypeL _).continuous)
      rw [h_eq_clm]
      exact (continuous_setIntegral (A ∩ B)).comp
        ((condExpL1CLM ℝ hmK_le P).continuous.comp (Submodule.subtypeL _).continuous)
    · intro u v huv _ hu_eq
      rw [← setIntegral_congr_ae (hA'.inter hB') ((condExp_congr_ae huv).mono fun _ h _ ↦ h),
        hu_eq]
      exact setIntegral_congr_ae (hA'.inter hB') (huv.mono fun _ h _ ↦ h)

end ConditionalExpectationBridge

/-! ### Main propositions (Proposition 9.1 and Proposition 9.2) -/

section MainPropositions

/-- **Selection by an optimizing scorer** (Proposition 9.1): if
`R = fun ω ↦ η (fStar (Vj ω, Vrest ω)) (U ω)` is driven by a risk minimizer `fStar` in `ℱ` with
`U ⟂ (Vj, Vrest, Y)` and strictly monotone expected response `g(t) = E_U[η(t, U)]`, then under
exclusion `ShadowExclusion P Y Vrest Vj R hYV`, `NonDeterministicOutcome`, and
`FunctionClassClosedAE`:
1. `fStar (Vj, Vrest)` agrees `P`-a.s. with some `g₀ (Vrest)` in `ℱ_{-j}`;
2. `V_j` achieves zero risk reduction within `ℱ`. -/
theorem optimizingSelector_exclusion_implies_invariant
    {Ω 𝓨 𝓥₁ 𝓥₂ 𝓤 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂] [MeasurableSpace 𝓤]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → 𝓨} {Vj : Ω → 𝓥₁} {Vrest : Ω → 𝓥₂} {U : Ω → 𝓤}
    {L : 𝓨 → ℝ → ℝ} {ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)} {fStar : (𝓥₁ × 𝓥₂) → ℝ}
    {η : ℝ → 𝓤 → ℝ} {R : Ω → ℝ}
    (hVj : Measurable Vj) (hVrest : Measurable Vrest) (hU : Measurable U)
    (hYV : Measurable (fun ω ↦ (Y ω, Vrest ω)))
    (hfStar_meas : Measurable fStar) (hη_meas : Measurable (Function.uncurry η))
    (hR_eq : R = fun ω ↦ η (fStar (Vj ω, Vrest ω)) (U ω)) (hR_int : Integrable R P)
    (hU_indep : U ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω, Y ω)))
    (hg_mono : StrictMono (selectorResponseProb P η U))
    (hND : NonDeterministicOutcome P Y Vj Vrest)
    (hClosed : FunctionClassClosedAE P Vj Vrest ℱ)
    (hfStar_min : IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ fStar)
    (h_excl : ShadowExclusion P Y Vrest Vj R hYV) :
    (∃ g₀ : 𝓥₂ → ℝ, Measurable g₀ ∧
        (fun p : 𝓥₁ × 𝓥₂ ↦ g₀ p.2) ∈ droppedCoordSubfamily ℱ ∧
        ∀ᵐ ω ∂P, fStar (Vj ω, Vrest ω) = g₀ (Vrest ω)) ∧
      sInf (expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L '' ℱ) =
        sInf (expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L '' droppedCoordSubfamily ℱ) ∧
      expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L fStar =
        sInf (expectedRisk P Y (fun ω ↦ (Vj ω, Vrest ω)) L '' droppedCoordSubfamily ℱ) := by
  let V : Ω → 𝓥₁ × 𝓥₂ := fun ω ↦ (Vj ω, Vrest ω)
  let W : Ω → (𝓨 × 𝓥₂) × 𝓥₁ := fun ω ↦ ((Y ω, Vrest ω), Vj ω)
  have hW : Measurable W := hYV.prodMk hVj
  have hR_meas : Measurable R :=
    hR_eq ▸ hη_meas.comp ((hfStar_meas.comp (hVj.prodMk hVrest)).prodMk hU)
  let perm : 𝓥₁ × 𝓥₂ × 𝓨 → (𝓨 × 𝓥₂) × 𝓥₁ := fun q ↦ ((q.2.2, q.2.1), q.1)
  have hperm : Measurable perm :=
    ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd)).prodMk measurable_fst
  let F : ((𝓨 × 𝓥₂) × 𝓥₁) × 𝓤 → ℝ := fun p ↦ η (fStar (p.1.2, p.1.1.2)) p.2
  have hF_meas : Measurable F :=
    hη_meas.comp ((hfStar_meas.comp
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk measurable_snd)
  have hF_eq : (fun ω ↦ F (W ω, U ω)) = R := funext fun ω ↦ by simp [F, W, hR_eq]
  have h_ce_W : P[R | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ selectorResponseProb P η U (fStar (V ω)) := by
    simpa only [hF_eq, selectorResponseProb_apply, W, V] using
      condExp_comp_prod_of_indepFun hW hU (hU_indep.comp measurable_id hperm) hF_meas
        (hF_eq.symm ▸ hR_int)
  have h_ce_collapse := condExp_prodMk_eq_of_condIndepFun hYV hVj hR_meas hR_int
    ((shadowExclusion_iff P Y Vrest Vj R hYV).mp h_excl)
  have h_g_ae_cond := h_ce_W.symm.trans h_ce_collapse
  have h_cond_meas : Measurable[MeasurableSpace.comap (fun ω ↦ (Y ω, Vrest ω)) inferInstance]
      (P[R | MeasurableSpace.comap (fun ω ↦ (Y ω, Vrest ω)) inferInstance]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨hYV_fn, hhYV_meas, hhYV_eq⟩ := h_cond_meas.exists_eq_measurable_comp
  obtain ⟨gInv, hgInv_meas, hgInv_left⟩ := strictMono_exists_measurable_leftInverse hg_mono
  have h_fStar_ae_YV : ∀ᵐ ω ∂P, fStar (Vj ω, Vrest ω) = (gInv ∘ hYV_fn) (Y ω, Vrest ω) := by
    filter_upwards [h_g_ae_cond] with ω hω
    have h1 : selectorResponseProb P η U (fStar (V ω)) = hYV_fn (Y ω, Vrest ω) := by
      simpa [hhYV_eq] using hω
    have h2 := congrArg gInv h1
    dsimp only [Function.comp_apply]
    rwa [hgInv_left] at h2
  obtain ⟨g₀, hg₀_meas, hg₀_ae⟩ :=
    hND fStar (gInv ∘ hYV_fn) hfStar_meas (hgInv_meas.comp hhYV_meas) h_fStar_ae_YV
  have hf₀_sub : (fun p : 𝓥₁ × 𝓥₂ ↦ g₀ p.2) ∈ droppedCoordSubfamily ℱ :=
    ⟨hClosed fStar hfStar_min.1 g₀ hg₀_meas hg₀_ae, g₀, hg₀_meas, rfl⟩
  have hf₀_risk : expectedRisk P Y V L (fun p : 𝓥₁ × 𝓥₂ ↦ g₀ p.2) = expectedRisk P Y V L fStar :=
    integral_congr_ae (hg₀_ae.mono fun ω hω ↦ by simp [V, hω])
  have hf₀_min : IsRiskMinimizer P Y V L (droppedCoordSubfamily ℱ) (fun p ↦ g₀ p.2) :=
    ⟨hf₀_sub, fun f hf ↦ hf₀_risk ▸ hfStar_min.2 f hf.1⟩
  refine ⟨⟨g₀, hg₀_meas, hf₀_sub, hg₀_ae⟩, ?_, ?_⟩
  · rw [← hfStar_min.expectedRisk_eq_sInf, ← hf₀_risk, hf₀_min.expectedRisk_eq_sInf]
  · rw [← hf₀_risk, hf₀_min.expectedRisk_eq_sInf]

/-- **Backward direction of exclusion equivalence**: if `fStar (Vj, Vrest)` agrees `P`-a.s. with
`g₀ (Vrest)` and `U ⟂ (Vj, Vrest, Y)`, then `R = η (fStar (V), U)` satisfies `ShadowExclusion`. -/
theorem shadowExclusion_of_ae_eq_dropped
    {Ω 𝓨 𝓥₁ 𝓥₂ 𝓤 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂] [MeasurableSpace 𝓤]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → 𝓨} {Vj : Ω → 𝓥₁} {Vrest : Ω → 𝓥₂} {U : Ω → 𝓤}
    {fStar : (𝓥₁ × 𝓥₂) → ℝ} {η : ℝ → 𝓤 → ℝ} {R : Ω → ℝ}
    (hVj : Measurable Vj) (hVrest : Measurable Vrest) (hU : Measurable U)
    (hYV : Measurable (fun ω ↦ (Y ω, Vrest ω)))
    (hη_meas : Measurable (Function.uncurry η))
    (hR_eq : R = fun ω ↦ η (fStar (Vj ω, Vrest ω)) (U ω))
    (hU_indep : U ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω, Y ω)))
    (g₀ : 𝓥₂ → ℝ) (hg₀_meas : Measurable g₀)
    (hg₀_ae : ∀ᵐ ω ∂P, fStar (Vj ω, Vrest ω) = g₀ (Vrest ω)) :
    ShadowExclusion P Y Vrest Vj R hYV := by
  classical
  let K : Ω → 𝓨 × 𝓥₂ := fun ω ↦ (Y ω, Vrest ω)
  let R₀ : Ω → ℝ := fun ω ↦ η (g₀ (Vrest ω)) (U ω)
  have hR₀_meas : Measurable R₀ := hη_meas.comp ((hg₀_meas.comp hVrest).prodMk hU)
  have hR_ae : R₀ =ᵐ[P] R := hg₀_ae.mono fun ω hω ↦ by simp [R₀, hR_eq, hω]
  have h_ae_kernel : ∀ᵐ a ∂(P.trim hYV.comap_le),
      R₀ =ᵐ[condExpKernel P (MeasurableSpace.comap K inferInstance) a] R :=
    Measure.ae_ae_of_ae_comp (by rwa [condExpKernel_comp_trim hYV.comap_le])
  rw [shadowExclusion_iff]
  refine Kernel.IndepFun.congr' ?_ (ae_of_all _ fun _ ↦ EventuallyEq.rfl) h_ae_kernel
  let perm : 𝓥₁ × 𝓥₂ × 𝓨 → (𝓨 × 𝓥₂) × 𝓥₁ := fun q ↦ ((q.2.2, q.2.1), q.1)
  have hperm : Measurable perm :=
    ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd)).prodMk measurable_fst
  have hU_KZ : U ⟂ᵢ[P] (fun ω ↦ (K ω, Vj ω)) := hU_indep.comp measurable_id hperm
  change CondIndepFun (MeasurableSpace.comap K inferInstance) hYV.comap_le Vj R₀ P
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hVj hR₀_meas]
  intro s t hs ht
  let A : Set Ω := Vj ⁻¹' s
  let B : Set Ω := R₀ ⁻¹' t
  have hA_meas : MeasurableSet A := hVj hs
  have hB_meas : MeasurableSet B := hR₀_meas ht
  let gA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let gB : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let χ : (𝓨 × 𝓥₂) × 𝓤 → ℝ := fun p ↦ if η (g₀ p.1.2) p.2 ∈ t then (1 : ℝ) else 0
  have h_pred : MeasurableSet {p : (𝓨 × 𝓥₂) × 𝓤 | η (g₀ p.1.2) p.2 ∈ t} :=
    (hη_meas.comp
      ((hg₀_meas.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)) ht
  have hχ_meas : Measurable χ := Measurable.ite h_pred measurable_const measurable_const
  have hgB_eq : gB = fun ω ↦ χ (K ω, U ω) :=
    funext fun ω ↦ by simp [gB, B, R₀, χ, K, Set.indicator_apply]
  have hgB_int : Integrable gB P := (integrable_const (1 : ℝ)).indicator hB_meas
  let hB_fn : 𝓨 × 𝓥₂ → ℝ := fun k ↦ ∫ u, χ (k, u) ∂(P.map U)
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hhB_sm : StronglyMeasurable hB_fn := hχ_meas.stronglyMeasurable.integral_prod_right'
  have hhB_measK : StronglyMeasurable[MeasurableSpace.comap K inferInstance]
      (fun ω ↦ hB_fn (K ω)) :=
    hhB_sm.comp_measurable (Measurable.of_comap_le le_rfl)
  have hB_ce : P[gB | MeasurableSpace.comap K inferInstance] =ᵐ[P] fun ω ↦ hB_fn (K ω) := by
    rw [hgB_eq]
    exact condExp_comp_prod_of_indepFun (W := K) hYV hU
      (hU_KZ.comp measurable_id measurable_fst) hχ_meas (hgB_eq ▸ hgB_int)
  have hA_int : Integrable gA P := (integrable_const (1 : ℝ)).indicator hA_meas
  have hAB_eq : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) = gA * gB := by
    ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [gA, gB, h1, h2]
  have hAB_int : Integrable (gA * gB) P :=
    hAB_eq ▸ (integrable_const (1 : ℝ)).indicator (hA_meas.inter hB_meas)
  have hhB_bdd : ∀ ω, |hB_fn (K ω)| ≤ 1 := fun ω ↦ by
    calc |hB_fn (K ω)| = ‖∫ u, χ (K ω, u) ∂(P.map U)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖χ (K ω, u)‖ ∂(P.map U) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (1 : ℝ) ∂(P.map U) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun u ↦ by dsimp [χ]; split_ifs <;> norm_num)
      _ = 1 := by simp
  have hgA_hB_int : Integrable (fun ω ↦ gA ω * hB_fn (K ω)) P := by
    simpa only [mul_comm] using
      hA_int.bdd_mul (hhB_measK.mono hYV.comap_le).aestronglyMeasurable (ae_of_all _ hhB_bdd)
  have hgA_hB_int' : Integrable (gA * fun ω ↦ hB_fn (K ω)) P := hgA_hB_int
  have hK : Measurable K := hYV
  have h_prod_cond : P[gA * gB | MeasurableSpace.comap K inferInstance] =ᵐ[P]
      P[gA | MeasurableSpace.comap K inferInstance] *
        P[gB | MeasurableSpace.comap K inferInstance] := by
    have h_target_int : Integrable (fun ω ↦
        P[gA | MeasurableSpace.comap K inferInstance] ω *
          P[gB | MeasurableSpace.comap K inferInstance] ω) P := by
      have h_mul : Integrable (fun ω ↦
          P[gB | MeasurableSpace.comap K inferInstance] ω *
            P[gA | MeasurableSpace.comap K inferInstance] ω) P :=
        integrable_condExp.bdd_mul
          (stronglyMeasurable_condExp.mono hYV.comap_le).aestronglyMeasurable
          (hB_ce.mono fun ω hω ↦ by rw [hω, Real.norm_eq_abs]; exact hhB_bdd ω)
      exact h_mul.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hYV.comap_le hAB_int
      (fun _ _ _ ↦ h_target_int.integrableOn) ?_
      (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable).symm
    rintro C ⟨D, hD, rfl⟩ _
    have hC_meas : MeasurableSet (K ⁻¹' D) := hYV hD
    have h_lhs : ∫ ω in K ⁻¹' D,
        (P[gA | MeasurableSpace.comap K inferInstance] ω *
          P[gB | MeasurableSpace.comap K inferInstance] ω) ∂P =
        ∫ ω in K ⁻¹' D, gA ω * hB_fn (K ω) ∂P := by
      have h1 : ∫ ω in K ⁻¹' D,
          (P[gA | MeasurableSpace.comap K inferInstance] ω *
            P[gB | MeasurableSpace.comap K inferInstance] ω) ∂P =
          ∫ ω in K ⁻¹' D,
            (P[gA | MeasurableSpace.comap K inferInstance] ω * hB_fn (K ω)) ∂P :=
        setIntegral_congr_ae hC_meas (hB_ce.mono fun ω hω _ ↦ by rw [hω])
      have h2 : ∀ᵐ ω ∂P, P[gA * fun ω ↦ hB_fn (K ω) |
          MeasurableSpace.comap K inferInstance] ω =
          P[gA | MeasurableSpace.comap K inferInstance] ω * hB_fn (K ω) :=
        (condExp_mul_of_stronglyMeasurable_right hhB_measK hgA_hB_int' hA_int).mono
          fun _ h ↦ h
      rw [h1, ← setIntegral_congr_ae hC_meas (h2.mono fun _ h _ ↦ h),
        setIntegral_condExp hK.comap_le hgA_hB_int' ⟨D, hD, rfl⟩]
      exact setIntegral_congr_fun hC_meas fun _ _ ↦ rfl
    rw [h_lhs]
    let Φ : ((𝓨 × 𝓥₂) × 𝓥₁) × 𝓤 → ℝ :=
      fun q ↦ (if q.1.2 ∈ s then (1 : ℝ) else 0) * χ (q.1.1, q.2)
    have hΦ_meas : Measurable Φ :=
      (Measurable.ite (measurable_snd.comp measurable_fst hs) measurable_const
        measurable_const).mul
        (hχ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hΦ_eq : (fun ω ↦ Φ ((K ω, Vj ω), U ω)) = gA * gB :=
      funext fun ω ↦ by simp [Φ, gA, A, hgB_eq, Set.indicator_apply]
    have hKVj : Measurable (fun ω ↦ (K ω, Vj ω)) := hYV.prodMk hVj
    have hKVjU : Measurable (fun ω ↦ ((K ω, Vj ω), U ω)) := hKVj.prodMk hU
    have : IsProbabilityMeasure (P.map (fun ω ↦ (K ω, Vj ω))) :=
      (Measure.isProbabilityMeasure_map_iff hKVj.aemeasurable).mpr inferInstance
    have h_prod_U :=
      hU_KZ.symm.map_prod_eq_prod_map_map hKVj.aemeasurable hU.aemeasurable
    have hΦ_prod_int : Integrable Φ ((P.map (fun ω ↦ (K ω, Vj ω))).prod (P.map U)) := by
      rw [← h_prod_U]
      refine (integrable_map_measure hΦ_meas.aestronglyMeasurable
        hKVjU.aemeasurable).mpr ?_
      simpa only [Function.comp_def, hΦ_eq] using hAB_int
    have h_rhs : ∫ ω in K ⁻¹' D, (gA * gB) ω ∂P =
        ∫ p in D ×ˢ Set.univ,
          (if p.2 ∈ s then (1 : ℝ) else 0) * hB_fn p.1 ∂(P.map (fun ω ↦ (K ω, Vj ω))) := by
      rw [setIntegral_congr_fun hC_meas fun ω _ ↦ (congrFun hΦ_eq ω).symm,
        show K ⁻¹' D = (fun ω ↦ ((K ω, Vj ω), U ω)) ⁻¹' ((D ×ˢ Set.univ) ×ˢ Set.univ) by
          ext; simp,
        ← setIntegral_map ((hD.prod MeasurableSet.univ).prod MeasurableSet.univ)
          (h_prod_U ▸ hΦ_prod_int.aestronglyMeasurable) hKVjU.aemeasurable,
        h_prod_U, setIntegral_prod Φ hΦ_prod_int.integrableOn]
      refine setIntegral_congr_fun (hD.prod MeasurableSet.univ) fun p _ ↦ ?_
      rw [setIntegral_univ]; dsimp only [Φ, hB_fn]
      convert integral_const_mul (μ := P.map U)
        (if p.2 ∈ s then (1 : ℝ) else 0) (fun u ↦ χ (p.1, u))
    let ψ : (𝓨 × 𝓥₂) × 𝓥₁ → ℝ := fun p ↦ (if p.2 ∈ s then (1 : ℝ) else 0) * hB_fn p.1
    have hψ_meas : Measurable ψ :=
      (Measurable.ite (measurable_snd hs) measurable_const measurable_const).mul
        (hhB_sm.measurable.comp measurable_fst)
    have h_lhs2 : ∫ ω in K ⁻¹' D, gA ω * hB_fn (K ω) ∂P =
        ∫ p in D ×ˢ Set.univ,
          (if p.2 ∈ s then (1 : ℝ) else 0) * hB_fn p.1 ∂(P.map (fun ω ↦ (K ω, Vj ω))) := by
      rw [setIntegral_congr_fun hC_meas fun ω _ ↦
          show (gA ω * hB_fn (K ω)) = ψ (K ω, Vj ω) by
            by_cases hω : Vj ω ∈ s <;> simp [ψ, gA, A, hω],
        show K ⁻¹' D = (fun ω ↦ (K ω, Vj ω)) ⁻¹' (D ×ˢ Set.univ) by ext; simp,
        ← setIntegral_map (hD.prod MeasurableSet.univ) hψ_meas.aestronglyMeasurable
          hKVj.aemeasurable]
    rw [h_rhs, h_lhs2]
  rwa [← hAB_eq] at h_prod_cond

/-- **Exclusion and invisibility are the same thing** (Proposition 9.2):
under the conditions of `optimizingSelector_exclusion_implies_invariant`, `ShadowExclusion`
holds if and only if `fStar (Vj, Vrest)` agrees `P`-a.s. with a measurable function of `Vrest`. -/
theorem exclusion_iff_invisibility
    {Ω 𝓨 𝓥₁ 𝓥₂ 𝓤 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓥₁] [MeasurableSpace 𝓥₂] [MeasurableSpace 𝓤]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → 𝓨} {Vj : Ω → 𝓥₁} {Vrest : Ω → 𝓥₂} {U : Ω → 𝓤}
    {L : 𝓨 → ℝ → ℝ} {ℱ : Set ((𝓥₁ × 𝓥₂) → ℝ)} {fStar : (𝓥₁ × 𝓥₂) → ℝ}
    {η : ℝ → 𝓤 → ℝ} {R : Ω → ℝ}
    (hVj : Measurable Vj) (hVrest : Measurable Vrest) (hU : Measurable U)
    (hYV : Measurable (fun ω ↦ (Y ω, Vrest ω)))
    (hfStar_meas : Measurable fStar) (hη_meas : Measurable (Function.uncurry η))
    (hR_eq : R = fun ω ↦ η (fStar (Vj ω, Vrest ω)) (U ω)) (hR_int : Integrable R P)
    (hU_indep : U ⟂ᵢ[P] (fun ω ↦ (Vj ω, Vrest ω, Y ω)))
    (hg_mono : StrictMono (selectorResponseProb P η U))
    (hND : NonDeterministicOutcome P Y Vj Vrest)
    (hClosed : FunctionClassClosedAE P Vj Vrest ℱ)
    (hfStar_min : IsRiskMinimizer P Y (fun ω ↦ (Vj ω, Vrest ω)) L ℱ fStar) :
    ShadowExclusion P Y Vrest Vj R hYV ↔
      ∃ g₀ : 𝓥₂ → ℝ, Measurable g₀ ∧ ∀ᵐ ω ∂P, fStar (Vj ω, Vrest ω) = g₀ (Vrest ω) := by
  refine ⟨fun h_excl ↦ ?_, fun ⟨g₀, hg₀_meas, hg₀_ae⟩ ↦ ?_⟩
  · obtain ⟨⟨g₀, hg₀_meas, _, hg₀_ae⟩, _⟩ :=
      optimizingSelector_exclusion_implies_invariant hVj hVrest hU hYV hfStar_meas hη_meas
        hR_eq hR_int hU_indep hg_mono hND hClosed hfStar_min h_excl
    exact ⟨g₀, hg₀_meas, hg₀_ae⟩
  · exact shadowExclusion_of_ae_eq_dropped hVj hVrest hU hYV hη_meas hR_eq hU_indep g₀ hg₀_meas
      hg₀_ae

end MainPropositions

end Papers.arxiv_2610_14695
