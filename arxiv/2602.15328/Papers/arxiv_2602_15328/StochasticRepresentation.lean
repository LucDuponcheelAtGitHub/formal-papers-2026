module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, "Non-Stationary
   Covariance Functions for Spatial Data on Linear Networks", arXiv:2602.15328,
   https://arxiv.org/abs/2602.15328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15328.NetworkWitnesses
public import Papers.arxiv_2602_15328.NonstationaryCovariance
public import Papers.arxiv_2602_15328.VectorValuedGRF

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2602_15328.GaussianConvolution

/-!
# Stochastic Representation, Monte Carlo Sum, and Joint Network Witness

Formalizes the elementary non-Gaussian stochastic representation (`\label{prop:stochastic}`,
`\eqref{stochastic}`, `\eqref{eq3}`), its canonical product probability space
realization, the rescaled `J`-term Monte Carlo sum, and a joint intended-domain witness on
`LinearNetwork.triangleNetwork`.

## Main declarations

* `StochIdx`, `StochCodomain`, `stochTuple`, `iIndepFun_stochTuple_iff`: four-factor mutual
  independence equivalence on `(Z, W, ε, α)`.
* `stochasticField`, `stochasticField_of_pos`, `memLp_stochasticField`,
  `integral_stochasticField_eq_zero`, `covariance_stochasticField_eq_nonstationaryKernel`:
  elementary random field, square-integrability, zero mean, and exact non-stationary covariance.
* `StochSpace`, `stochMeasure`, `stochZ`, `stochW`, `stochEps`, `stochAux`,
  `iIndepFun_stochSpace`, `canonicalStochasticField`,
  `canonicalStochasticField_mean_and_covariance`: canonical product probability space realization.
* `monteCarloField`, `memLp_monteCarloField`, `integral_monteCarloField_eq_zero`,
  `covariance_monteCarloField_eq_nonstationaryKernel`, `stochSampleMeasure`,
  `canonicalMonteCarloField`, `canonicalMonteCarloField_mean_and_covariance`: rescaled `J`-term
  Monte Carlo average and covariance preservation for `0 < J`.
* `triangleCrossMatrix`, `posDef_triangleCrossMatrix`,
  `triangleNetwork_joint_nonstationary_witness`: joint non-vacuity witness on `triangleNetwork`.

## Source correspondence

Section 4.1 (`\label{prop:stochastic}`, `\eqref{stochastic}`, lines 468–496) and Appendix B
(`\label{app2}`, `\eqref{eq3}`, lines 724–736) of Alfredo Alegría, *Non-Stationary Covariance
Functions for Spatial Data on Linear Networks* (`arXiv:2602.15328v2`,
`main.tex`).

## Formalization Notes

See `README.md#formalization-notes` for the omitted `∀ᵐ z : ℝ, 0 < g z` full-support
assumption in `\label{prop:stochastic}` / `\eqref{eq3}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_15328

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix LinearNetwork

/-! ### 1. Four-Factor Mutual Independence Index and Product-Law Equivalence -/

/-- Four-element index labeling `(Z, W, ε, A)` in Proposition 4.1. -/
inductive StochIdx : Type | z | w | eps | aux deriving DecidableEq

/-- Finite enumeration `{.z, .w, .eps, .aux}` of `StochIdx`. -/
instance instFintypeStochIdx : Fintype StochIdx where
  elems := {.z, .w, .eps, .aux}
  complete x := by cases x <;> simp

/-- Codomain family for `(Z, W, ε, A)` indexed by `StochIdx`. -/
@[expose] def StochCodomain (L : LinearNetwork) : StochIdx → Type
  | .z => ℝ | .w => Set.Ioi (0 : ℝ) | .eps => ℝ | .aux => AuxSpace L

/-- Canonical measurable-space instances on each fiber of `StochCodomain L`. -/
instance instMeasurableSpaceStochCodomain (L : LinearNetwork) :
    (i : StochIdx) → MeasurableSpace (StochCodomain L i)
  | .z => inferInstanceAs (MeasurableSpace ℝ)
  | .w => inferInstanceAs (MeasurableSpace (Set.Ioi (0 : ℝ)))
  | .eps => inferInstanceAs (MeasurableSpace ℝ)
  | .aux => inferInstanceAs (MeasurableSpace (AuxSpace L))

/-- Dependent tuple packaging `(Z, W, ε, α)` for `ProbabilityTheory.iIndepFun`. -/
def stochTuple {Ω : Type*} (L : LinearNetwork) (Z : Ω → ℝ) (W : Ω → Set.Ioi (0 : ℝ))
    (ε : Ω → ℝ) (α : Ω → AuxSpace L) : (i : StochIdx) → Ω → StochCodomain L i
  | .z => Z | .w => W | .eps => ε | .aux => α

@[simp, grind =] theorem stochTuple_z {Ω : Type*} (L : LinearNetwork) (Z : Ω → ℝ)
    (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ) (α : Ω → AuxSpace L) :
    stochTuple L Z W ε α .z = Z := by rfl

@[simp, grind =] theorem stochTuple_w {Ω : Type*} (L : LinearNetwork) (Z : Ω → ℝ)
    (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ) (α : Ω → AuxSpace L) :
    stochTuple L Z W ε α .w = W := by rfl

@[simp, grind =] theorem stochTuple_eps {Ω : Type*} (L : LinearNetwork) (Z : Ω → ℝ)
    (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ) (α : Ω → AuxSpace L) :
    stochTuple L Z W ε α .eps = ε := by rfl

@[simp, grind =] theorem stochTuple_aux {Ω : Type*} (L : LinearNetwork) (Z : Ω → ℝ)
    (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ) (α : Ω → AuxSpace L) :
    stochTuple L Z W ε α .aux = α := by rfl

private def ofSplit (L : LinearNetwork) (q : ℝ × (ℝ × Set.Ioi (0 : ℝ) × AuxSpace L)) :
    (i : StochIdx) → StochCodomain L i
  | .z => q.2.1 | .w => q.2.2.1 | .eps => q.1 | .aux => q.2.2.2

private def stochMarginalFamily (L : LinearNetwork) (μZ : Measure ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (με : Measure ℝ) (vStar : L.vertices) :
    (i : StochIdx) → Measure (StochCodomain L i)
  | .z => μZ | .w => F | .eps => με | .aux => auxMeasure L vStar

private lemma prod_stochIdx {M : Type*} [CommMonoid M] (f : StochIdx → M) :
    (∏ i : StochIdx, f i) = f .z * (f .w * (f .eps * f .aux)) := by
  change ({StochIdx.z, .w, .eps, .aux} : Finset StochIdx).prod f = _
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]

private lemma measurable_ofSplit (L : LinearNetwork) : Measurable (ofSplit L) :=
  measurable_pi_iff.mpr fun
    | .z => measurable_fst.comp measurable_snd
    | .w => measurable_fst.comp (measurable_snd.comp measurable_snd)
    | .eps => measurable_fst | .aux => measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurePreserving_ofSplit (L : LinearNetwork) (μZ : Measure ℝ)
    [IsProbabilityMeasure μZ] (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F]
    (με : Measure ℝ) [IsProbabilityMeasure με] (vStar : L.vertices) :
    MeasurePreserving (ofSplit L) (με.prod (μZ.prod (F.prod (auxMeasure L vStar))))
      (Measure.pi (stochMarginalFamily L μZ F με vStar)) := by
  have _ : ∀ i, IsProbabilityMeasure (stochMarginalFamily L μZ F με vStar i) := fun
    | .z => ‹IsProbabilityMeasure μZ› | .w => ‹IsProbabilityMeasure F›
    | .eps => ‹IsProbabilityMeasure με› | .aux => instIsProbabilityMeasureAuxMeasure L vStar
  refine ⟨measurable_ofSplit L, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let sE : Set ℝ := s .eps; let sZ : Set ℝ := s .z
  let sW : Set (Set.Ioi (0 : ℝ)) := s .w; let sA : Set (AuxSpace L) := s .aux
  have hpre : ofSplit L ⁻¹' Set.pi Set.univ s = sE ×ˢ (sZ ×ˢ (sW ×ˢ sA)) := by
    ext ⟨e, z, w, u⟩; simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h ↦ ⟨h .eps, h .z, h .w, h .aux⟩, fun ⟨a, b, c, d⟩ i ↦ by cases i <;> assumption⟩
  rw [Measure.map_apply (measurable_ofSplit L) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, prod_stochIdx]
  dsimp [stochMarginalFamily, sE, sZ, sW, sA]
  rw [mul_comm (με (s .eps)), mul_assoc, mul_assoc, mul_comm ((auxMeasure L vStar) (s .aux))]; rfl

/-- Mutual independence of `(Z, W, ε, α)` over `StochIdx` is equivalent to `ε` being independent
of `(Z, W, α)` together with `(Z, W, α)` having joint product law `μZ × F × auxMeasure L vStar`. -/
theorem iIndepFun_stochTuple_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : LinearNetwork) {vStar : L.vertices} {μZ : Measure ℝ}
    {F : Measure (Set.Ioi (0 : ℝ))} {Z : Ω → ℝ} {W : Ω → Set.Ioi (0 : ℝ)} {ε : Ω → ℝ}
    {α : Ω → AuxSpace L} (hZ : HasLaw Z μZ P) (hW : HasLaw W F P) (hε : AEMeasurable ε P)
    (hα : HasLaw α (auxMeasure L vStar) P) :
    iIndepFun (stochTuple L Z W ε α) P ↔
      IndepFun ε (fun ω ↦ (Z ω, W ω, α ω)) P ∧
        HasLaw (fun ω ↦ (Z ω, W ω, α ω)) (μZ.prod (F.prod (auxMeasure L vStar))) P := by
  have _ : IsProbabilityMeasure μZ := hZ.isProbabilityMeasure_iff.mp ‹_›
  have _ : IsProbabilityMeasure F := hW.isProbabilityMeasure_iff.mp ‹_›
  have hε_law : HasLaw ε (P.map ε) P := hasLaw_map hε
  have _ : IsProbabilityMeasure (P.map ε) := hε_law.isProbabilityMeasure_iff.mp ‹_›
  have hmarg : ∀ i, HasLaw (stochTuple L Z W ε α i)
      (stochMarginalFamily L μZ F (P.map ε) vStar i) P :=
    fun | .z => hZ | .w => hW | .eps => hε_law | .aux => hα
  rw [iIndepFun_iff_hasLaw_pi_pi hmarg]; constructor
  · intro hpi
    let toS : ((i : StochIdx) → StochCodomain L i) → ℝ × ℝ × Set.Ioi (0 : ℝ) × AuxSpace L :=
      fun f ↦ (f .eps, (f .z, f .w, f .aux))
    have hto : Measurable toS :=
      (measurable_pi_apply StochIdx.eps).prodMk ((measurable_pi_apply StochIdx.z).prodMk
        ((measurable_pi_apply StochIdx.w).prodMk (measurable_pi_apply StochIdx.aux)))
    have hmp : MeasurePreserving toS (Measure.pi (stochMarginalFamily L μZ F (P.map ε) vStar))
        ((P.map ε).prod (μZ.prod (F.prod (auxMeasure L vStar)))) :=
      ⟨hto, by rw [← (measurePreserving_ofSplit L μZ F (P.map ε) vStar).map_eq,
        Measure.map_map hto (measurable_ofSplit L),
        show toS ∘ ofSplit L = id by ext ⟨e, z, w, u⟩ <;> rfl, Measure.map_id]⟩
    have hsplit := hmp.fun_comp_hasLaw hpi
    have hZWα := (measurePreserving_snd (μ := P.map ε)
      (ν := μZ.prod (F.prod (auxMeasure L vStar)))).fun_comp_hasLaw hsplit
    exact ⟨(indepFun_iff_hasLaw_prodMk_prod hε_law hZWα).mpr hsplit, hZWα⟩
  · rintro ⟨hind, hZWα⟩
    rw [show (fun ω i ↦ stochTuple L Z W ε α i ω) = fun ω ↦ ofSplit L (ε ω, (Z ω, W ω, α ω)) by
      ext ω i; cases i <;> rfl]
    exact (measurePreserving_ofSplit L μZ F (P.map ε) vStar).fun_comp_hasLaw
      (hind.hasLaw_prod hε_law hZWα)

/-! ### 2. Elementary Stochastic Field and Proposition 4.1 -/

/-- Elementary spatial random field of Proposition 4.1 (`\eqref{stochastic}`, `main.tex` line 477):
`X(s) = ε * √(b(s) / g(Z)) * (π / W)^(1/4) * φ(Z; A(s) / √2, a(s) / (4 W))`. -/
def stochasticField {Ω : Type*} (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (Z : Ω → ℝ) (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ) (A : L.Point → Ω → ℝ)
    (s : L.Point) (ω : Ω) : ℝ :=
  ε ω * Real.sqrt (b s / g (Z ω)) * (Real.pi / (W ω).1) ^ (1 / 4 : ℝ) *
    gaussianPDFReal (A s ω / Real.sqrt 2)
      (NNReal.mk (max 0 (a s) / (4 * (W ω).1))
        (div_nonneg (le_max_left 0 (a s)) (mul_nonneg four_pos.le (Set.mem_Ioi.mp (W ω).2).le)))
      (Z ω)

/-- Definitional formula for `stochasticField`. -/
theorem stochasticField_def {Ω : Type*} (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (Z : Ω → ℝ) (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ) (A : L.Point → Ω → ℝ)
    (s : L.Point) (ω : Ω) :
    stochasticField L a b g Z W ε A s ω =
      ε ω * Real.sqrt (b s / g (Z ω)) * (Real.pi / (W ω).1) ^ (1 / 4 : ℝ) *
        gaussianPDFReal (A s ω / Real.sqrt 2)
          (NNReal.mk (max 0 (a s) / (4 * (W ω).1))
            (div_nonneg (le_max_left 0 (a s))
              (mul_nonneg four_pos.le (Set.mem_Ioi.mp (W ω).2).le))) (Z ω) := by rfl

private lemma nnreal_max_div_eq {x : ℝ} (hx : 0 < x) {w : ℝ} (hw : 0 < w) :
    NNReal.mk (max 0 x / (4 * w)) (div_nonneg (le_max_left 0 x) (mul_nonneg four_pos.le hw.le)) =
      NNReal.mk (x / (4 * w)) (div_nonneg hx.le (mul_nonneg four_pos.le hw.le)) :=
  NNReal.coe_injective (by simp [hx.le])

/-- When `0 < a s`, `stochasticField` agrees with the un-clamped normal variance `a s / (4 * W)`. -/
theorem stochasticField_of_pos {Ω : Type*} (L : LinearNetwork) {a : L.Point → ℝ}
    (b : L.Point → ℝ) (g : ℝ → ℝ) (Z : Ω → ℝ) (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ)
    (A : L.Point → Ω → ℝ) {s : L.Point} (ha : 0 < a s) (ω : Ω) :
    stochasticField L a b g Z W ε A s ω =
      ε ω * Real.sqrt (b s / g (Z ω)) * (Real.pi / (W ω).1) ^ (1 / 4 : ℝ) *
        gaussianPDFReal (A s ω / Real.sqrt 2)
          (NNReal.mk (a s / (4 * (W ω).1))
            (div_nonneg ha.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp (W ω).2).le))) (Z ω) := by
  rw [stochasticField_def, nnreal_max_div_eq ha (Set.mem_Ioi.mp (W ω).2)]

private lemma measurable_stochasticField {Ω : Type*} [MeasurableSpace Ω] (L : LinearNetwork)
    (a b : L.Point → ℝ) {g : ℝ → ℝ} {Z : Ω → ℝ} {W : Ω → Set.Ioi (0 : ℝ)} {ε : Ω → ℝ}
    {A : L.Point → Ω → ℝ} {s : L.Point} (hg : Measurable g) (hZ : Measurable Z)
    (hW : Measurable W) (hε : Measurable ε) (hA : Measurable (A s)) :
    Measurable (stochasticField L a b g Z W ε A s) := by
  have hw : Measurable (fun ω : Ω ↦ (W ω).1) := measurable_subtype_coe.comp hW
  have hv : Measurable (fun ω : Ω ↦ NNReal.mk (max 0 (a s) / (4 * (W ω).1))
      (div_nonneg (le_max_left 0 (a s)) (mul_nonneg four_pos.le (Set.mem_Ioi.mp (W ω).2).le))) :=
    Measurable.subtype_mk (measurable_const.div (measurable_const.mul hw))
  exact ((hε.mul (Real.continuous_sqrt.measurable.comp (measurable_const.div (hg.comp hZ)))).mul
    ((measurable_const.div hw).pow_const _)).mul
    (measurable_uncurry_gaussianPDFReal.comp ((hA.div_const _).prodMk (hv.prodMk hZ)))

private def stochFactor (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (s : L.Point) (p : ℝ × Set.Ioi (0 : ℝ) × AuxSpace L) : ℝ :=
  Real.sqrt (b s / g p.1) * (Real.pi / p.2.1.1) ^ (1 / 4 : ℝ) *
    gaussianPDFReal (auxGRF L s p.2.2 / Real.sqrt 2)
      (NNReal.mk (max 0 (a s) / (4 * p.2.1.1))
        (div_nonneg (le_max_left 0 (a s)) (mul_nonneg four_pos.le (Set.mem_Ioi.mp p.2.1.2).le))) p.1

private lemma stochasticField_eq_mul_stochFactor {Ω : Type*} (L : LinearNetwork)
    (a b : L.Point → ℝ) (g : ℝ → ℝ) (Z : Ω → ℝ) (W : Ω → Set.Ioi (0 : ℝ)) (ε : Ω → ℝ)
    (α : Ω → AuxSpace L) (s : L.Point) (ω : Ω) :
    stochasticField L a b g Z W ε (fun r u ↦ auxGRF L r (α u)) s ω =
      ε ω * stochFactor L a b g s (Z ω, W ω, α ω) := by
  rw [stochasticField_def, stochFactor]; ring

private lemma measurable_stochFactor (L : LinearNetwork) (a b : L.Point → ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (s : L.Point) : Measurable (stochFactor L a b g s) := by
  have heq : stochFactor L a b g s = stochasticField L a b g Prod.fst (fun p ↦ p.2.1) (fun _ ↦ 1)
      (fun r p ↦ auxGRF L r p.2.2) s := by
    ext p; dsimp only [stochFactor, stochasticField]; rw [one_mul]
  rw [heq]
  exact measurable_stochasticField L a b hg measurable_fst (measurable_fst.comp measurable_snd)
    measurable_const ((measurable_auxGRF L s).comp (measurable_snd.comp measurable_snd))

private lemma stochFactor_nonneg (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (s : L.Point) (p : ℝ × Set.Ioi (0 : ℝ) × AuxSpace L) : 0 ≤ stochFactor L a b g s p :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (div_nonneg Real.pi_pos.le (Set.mem_Ioi.mp p.2.1.2).le) _))
    (gaussianPDFReal_nonneg _ _ _)

private abbrev auxPDF (L : LinearNetwork) {a : L.Point → ℝ} {s : L.Point} (has : 0 < a s)
    (u : AuxSpace L) (w : Set.Ioi (0 : ℝ)) (z : ℝ) : ℝ :=
  gaussianPDFReal (auxGRF L s u / Real.sqrt 2)
    (NNReal.mk (a s / (4 * w.1))
      (div_nonneg has.le (mul_nonneg four_pos.le (Set.mem_Ioi.mp w.2).le))) z

private abbrev convIntegrand (L : LinearNetwork) {a : L.Point → ℝ} (b : L.Point → ℝ)
    {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (w : Set.Ioi (0 : ℝ)) (u : AuxSpace L) (z : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.sqrt (b s * b t) *
    (auxPDF L has u w z * auxPDF L hat u w z * (w.1) ^ (-(1 / 2 : ℝ)))

private lemma mul_stochFactor_mul_eq_of_pos (L : LinearNetwork) {a b : L.Point → ℝ}
    {g : ℝ → ℝ} {s t : L.Point} (has : 0 < a s) (hat : 0 < a t) (hbs : 0 < b s) (hbt : 0 < b t)
    {z : ℝ} (hgz : 0 < g z) (w : Set.Ioi (0 : ℝ)) (u : AuxSpace L) :
    g z * (stochFactor L a b g s (z, w, u) * stochFactor L a b g t (z, w, u)) =
      convIntegrand L b has hat w u z := by
  have hw := Set.mem_Ioi.mp w.2
  have hamp : g z * (Real.sqrt (b s / g z) * Real.sqrt (b t / g z)) = Real.sqrt (b s * b t) := by
    rw [Real.sqrt_div hbs.le, Real.sqrt_div hbt.le, div_mul_div_comm, ← Real.sqrt_mul hbs.le,
      Real.mul_self_sqrt hgz.le, mul_div_cancel₀ _ hgz.ne']
  have hrpow : (Real.pi / w.1) ^ (1 / 4 : ℝ) * (Real.pi / w.1) ^ (1 / 4 : ℝ) =
      Real.sqrt Real.pi * (w.1) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (div_pos Real.pi_pos hw), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv,
      Real.sqrt_eq_rpow w.1, ← Real.rpow_neg hw.le]
  dsimp only [stochFactor, convIntegrand, auxPDF]
  rw [nnreal_max_div_eq has hw, nnreal_max_div_eq hat hw]
  calc g z * ((Real.sqrt (b s / g z) * (Real.pi / w.1) ^ (1 / 4 : ℝ) * auxPDF L has u w z) *
        (Real.sqrt (b t / g z) * (Real.pi / w.1) ^ (1 / 4 : ℝ) * auxPDF L hat u w z))
      = (g z * (Real.sqrt (b s / g z) * Real.sqrt (b t / g z))) *
          ((Real.pi / w.1) ^ (1 / 4 : ℝ) * (Real.pi / w.1) ^ (1 / 4 : ℝ)) *
          (auxPDF L has u w z * auxPDF L hat u w z) := by ring
    _ = _ := by rw [hamp, hrpow]; ring

private lemma ofReal_integral_convIntegrand_z (L : LinearNetwork) {a : L.Point → ℝ}
    (b : L.Point → ℝ) {s t : L.Point} (has : 0 < a s) (hat : 0 < a t)
    (q : Set.Ioi (0 : ℝ) × AuxSpace L) :
    ENNReal.ofReal (∫ z : ℝ, convIntegrand L b has hat q.1 q.2 z) =
      ∫⁻ z : ℝ, ENNReal.ofReal (convIntegrand L b has hat q.1 q.2 z) :=
  ofReal_integral_eq_lintegral_ofReal
    (((integrable_gaussianPDFReal_mul _ _ _ _).mul_const _).const_mul _)
    (ae_of_all _ fun _ ↦ mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
        (Real.rpow_nonneg q.1.2.le _)))

private lemma lintegral_convIntegrand_eq (L : LinearNetwork) (vStar : L.vertices)
    {a : L.Point → ℝ} (b : L.Point → ℝ) {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {s t : L.Point} (has : 0 < a s) (hat : 0 < a t) :
    (∫⁻ q : Set.Ioi (0 : ℝ) × AuxSpace L,
        ENNReal.ofReal (∫ z : ℝ, convIntegrand L b has hat q.1 q.2 z)
        ∂(F.prod (auxMeasure L vStar))) =
      ENNReal.ofReal (nonstationaryKernel L a b F s t) := by
  let c := Real.sqrt Real.pi * Real.sqrt (b s * b t)
  have hKz : ∀ w u, ∫ z : ℝ, convIntegrand L b has hat w u z =
      c * ((∫ z : ℝ, auxPDF L has u w z * auxPDF L hat u w z) * (w.1) ^ (-(1 / 2 : ℝ))) :=
    fun w u ↦ by dsimp only [convIntegrand, c]; rw [integral_const_mul, integral_mul_const]
  have hnn_int : ∀ u (w : Set.Ioi (0 : ℝ)), 0 ≤
      ((∫ z : ℝ, auxPDF L has u w z * auxPDF L hat u w z) * (w.1) ^ (-(1 / 2 : ℝ))) :=
    fun u w ↦ mul_nonneg (integral_nonneg fun _ ↦
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (Real.rpow_nonneg w.2.le _)
  have hnn : ∀ u (w : Set.Ioi (0 : ℝ)), 0 ≤ c *
      ((∫ z : ℝ, auxPDF L has u w z * auxPDF L hat u w z) * (w.1) ^ (-(1 / 2 : ℝ))) :=
    fun u w ↦ mul_nonneg (by positivity) (hnn_int u w)
  have hprod_meas : Measurable (fun q : Set.Ioi (0 : ℝ) × AuxSpace L ↦
      ENNReal.ofReal (∫ z : ℝ, convIntegrand L b has hat q.1 q.2 z)) := by
    have : Measurable (fun q : Set.Ioi (0 : ℝ) × AuxSpace L ↦ q.1.1) :=
      measurable_subtype_coe.comp measurable_fst
    have : Measurable (fun q : Set.Ioi (0 : ℝ) × AuxSpace L ↦ auxGRF L s q.2) :=
      (measurable_auxGRF L s).comp measurable_snd
    have : Measurable (fun q : Set.Ioi (0 : ℝ) × AuxSpace L ↦ auxGRF L t q.2) :=
      (measurable_auxGRF L t).comp measurable_snd
    rw [show (fun q : Set.Ioi (0 : ℝ) × AuxSpace L ↦
        ENNReal.ofReal (∫ z : ℝ, convIntegrand L b has hat q.1 q.2 z)) =
        fun q ↦ ENNReal.ofReal (c * (((Real.sqrt q.1.1 / Real.sqrt (Real.pi * ((a s + a t) / 2))) *
          Real.exp (-(q.1.1 * (auxGRF L s q.2 - auxGRF L t q.2) ^ 2 /
            (2 * ((a s + a t) / 2))))) * (q.1.1) ^ (-(1 / 2 : ℝ)))) by
      ext ⟨w, u⟩; rw [hKz, integral_gaussianPDFReal_half_div_four_mul _ _ has hat w.2]]
    fun_prop
  rw [lintegral_prod_symm' _ hprod_meas]
  have hu : ∀ u, (∫⁻ w, ENNReal.ofReal (∫ z, convIntegrand L b has hat w u z) ∂F) =
      ENNReal.ofReal (c * ∫ w,
        (∫ z, auxPDF L has u w z * auxPDF L hat u w z) * w.1 ^ (-(1 / 2 : ℝ)) ∂F) := fun u ↦ by
    simp_rw [hKz]; rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((integrable_gaussianPDFReal_mul_Ioi _ _ has hat).const_mul c)
      (ae_of_all _ (hnn u))).symm
  simp_rw [hu]
  rw [(ofReal_integral_eq_lintegral_ofReal
    ((integrable_gaussianPDFReal_sq_prod (measurable_auxGRF L s) (measurable_auxGRF L t)
      has hat).const_mul c) (ae_of_all _ fun u ↦ mul_nonneg (by positivity)
        (integral_nonneg (hnn_int u)))).symm,
    integral_const_mul, ← nonstationaryKernel_eq_expectation_convolution L vStar b F has hat]

private lemma lintegral_stochFactor_mul_iterated (L : LinearNetwork) (vStar : L.vertices)
    (a b : L.Point → ℝ) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] (s t : L.Point) :
    ∫⁻ p : ℝ × Set.Ioi (0 : ℝ) × AuxSpace L,
        ENNReal.ofReal (stochFactor L a b g s p * stochFactor L a b g t p)
        ∂((volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod (F.prod (auxMeasure L vStar))) =
      ∫⁻ q : Set.Ioi (0 : ℝ) × AuxSpace L, (∫⁻ z : ℝ, ENNReal.ofReal (g z) *
        ENNReal.ofReal (stochFactor L a b g s (z, q.1, q.2) *
          stochFactor L a b g t (z, q.1, q.2))) ∂(F.prod (auxMeasure L vStar)) := by
  have hH : Measurable (fun p : ℝ × Set.Ioi (0 : ℝ) × AuxSpace L ↦
      ENNReal.ofReal (stochFactor L a b g s p * stochFactor L a b g t p)) :=
    ((measurable_stochFactor L a b hg_meas s).mul
      (measurable_stochFactor L a b hg_meas t)).ennreal_ofReal
  rw [lintegral_prod_symm' _ hH]
  exact lintegral_congr fun q ↦ lintegral_withDensity_eq_lintegral_mul volume hg_meas.ennreal_ofReal
    (hH.comp (measurable_id.prodMk (measurable_const (a := q))))

private lemma integrable_stochFactor_mul (L : LinearNetwork) (vStar : L.vertices)
    {a b : L.Point → ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g)
    {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {s t : L.Point} (has : 0 < a s) (hat : 0 < a t) (hbs : 0 < b s) (hbt : 0 < b t) :
    Integrable (fun p ↦ stochFactor L a b g s p * stochFactor L a b g t p)
      ((volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod (F.prod (auxMeasure L vStar))) := by
  refine ⟨((measurable_stochFactor L a b hg_meas s).mul
    (measurable_stochFactor L a b hg_meas t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, show (fun p ↦ ENNReal.ofReal
      ‖stochFactor L a b g s p * stochFactor L a b g t p‖) = fun p ↦ ENNReal.ofReal
      (stochFactor L a b g s p * stochFactor L a b g t p) from funext fun p ↦ congrArg
      ENNReal.ofReal (Real.norm_of_nonneg (mul_nonneg (stochFactor_nonneg L a b g s p)
        (stochFactor_nonneg L a b g t p))),
    lintegral_stochFactor_mul_iterated L vStar a b hg_meas F s t]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := nonstationaryKernel L a b F s t))
  rw [← lintegral_convIntegrand_eq L vStar b has hat]
  refine lintegral_mono fun q ↦ ?_
  rw [ofReal_integral_convIntegrand_z L b has hat q]
  refine lintegral_mono fun z ↦ ?_
  rcases le_or_gt (g z) 0 with hgz | hgz
  · rw [ENNReal.ofReal_of_nonpos hgz, zero_mul]; exact zero_le
  · rw [← ENNReal.ofReal_mul hgz.le, mul_stochFactor_mul_eq_of_pos L has hat hbs hbt hgz q.1 q.2]

private lemma integral_stochFactor_mul_eq (L : LinearNetwork) (vStar : L.vertices)
    {a b : L.Point → ℝ} {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ᵐ z : ℝ, 0 < g z)
    {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {s t : L.Point} (has : 0 < a s) (hat : 0 < a t) (hbs : 0 < b s) (hbt : 0 < b t) :
    ∫ p, stochFactor L a b g s p * stochFactor L a b g t p
        ∂((volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod (F.prod (auxMeasure L vStar))) =
      nonstationaryKernel L a b F s t := by
  have hint := integrable_stochFactor_mul L vStar hg_meas has hat hbs hbt (F := F)
  have hnn : ∀ p, 0 ≤ stochFactor L a b g s p * stochFactor L a b g t p := fun p ↦
    mul_nonneg (stochFactor_nonneg L a b g s p) (stochFactor_nonneg L a b g t p)
  have hof : ENNReal.ofReal (∫ p, stochFactor L a b g s p * stochFactor L a b g t p
      ∂((volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod (F.prod (auxMeasure L vStar)))) =
      ENNReal.ofReal (nonstationaryKernel L a b F s t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      lintegral_stochFactor_mul_iterated L vStar a b hg_meas F s t,
      ← lintegral_convIntegrand_eq L vStar b has hat]
    refine lintegral_congr fun q ↦ ?_
    rw [ofReal_integral_convIntegrand_z L b has hat q]
    refine (lintegral_congr_ae (hg_pos.mono fun z hgz ↦ ?_)).symm
    rw [← ENNReal.ofReal_mul hgz.le, mul_stochFactor_mul_eq_of_pos L has hat hbs hbt hgz q.1 q.2]
  have h := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn),
    ENNReal.toReal_ofReal (nonstationaryKernel_nonneg L a b F s t)] at h

/-- Square-integrability (`L²(P)`) of `stochasticField` in Proposition 4.1. -/
theorem memLp_stochasticField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {Z : Ω → ℝ} (hZ : HasLaw Z (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) P)
    {W : Ω → Set.Ioi (0 : ℝ)} (hW : HasLaw W F P) {ε : Ω → ℝ} (hε_lp : MemLp ε 2 P)
    {vStar : L.vertices} {α : Ω → AuxSpace L} (hα : HasLaw α (auxMeasure L vStar) P)
    (hindep : iIndepFun (stochTuple L Z W ε α) P) (s : L.Point) :
    MemLp (stochasticField L a b g Z W ε (fun r ω ↦ auxGRF L r (α ω)) s) 2 P := by
  have _ := hZ.isProbabilityMeasure_iff.mp ‹_›
  obtain ⟨hind_ε, hY_law⟩ := (iIndepFun_stochTuple_iff L hZ hW hε_lp.aemeasurable hα).mp hindep
  have hfac := measurable_stochFactor L a b hg_meas s
  rw [memLp_two_iff_integrable_sq (by
      rw [funext (stochasticField_eq_mul_stochFactor L a b g Z W ε α s)]
      exact hε_lp.aestronglyMeasurable.mul
        (hfac.aestronglyMeasurable.comp_aemeasurable hY_law.aemeasurable)),
    show (fun ω ↦ stochasticField L a b g Z W ε (fun r ω ↦ auxGRF L r (α ω)) s ω ^ 2) =
      fun ω ↦ ε ω ^ 2 *
        (stochFactor L a b g s (Z ω, W ω, α ω) * stochFactor L a b g s (Z ω, W ω, α ω)) by
      ext ω; rw [stochasticField_eq_mul_stochFactor]; ring]
  exact (hind_ε.comp (continuous_pow 2).measurable (hfac.mul hfac)).integrable_mul
    hε_lp.integrable_sq (hY_law.integrable_fun_comp
      (integrable_stochFactor_mul L vStar hg_meas (ha s) (ha s) (hb s) (hb s)))

/-- Zero-mean property (`E[X(s)] = 0`) of `stochasticField` in Proposition 4.1. -/
theorem integral_stochasticField_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {Z : Ω → ℝ} (hZ : HasLaw Z (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) P)
    {W : Ω → Set.Ioi (0 : ℝ)} (hW : HasLaw W F P)
    {ε : Ω → ℝ} (hε_lp : MemLp ε 2 P) (hε_mean : ∫ ω, ε ω ∂P = 0)
    {vStar : L.vertices} {α : Ω → AuxSpace L} (hα : HasLaw α (auxMeasure L vStar) P)
    (hindep : iIndepFun (stochTuple L Z W ε α) P) (s : L.Point) :
    ∫ ω, stochasticField L a b g Z W ε (fun r u ↦ auxGRF L r (α u)) s ω ∂P = 0 := by
  have _ := hZ.isProbabilityMeasure_iff.mp ‹_›
  obtain ⟨hind_ε, hY_law⟩ := (iIndepFun_stochTuple_iff L hZ hW hε_lp.aemeasurable hα).mp hindep
  have hfac_lp2 : MemLp (stochFactor L a b g s) 2
      ((volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod (F.prod (auxMeasure L vStar))) := by
    rw [memLp_two_iff_integrable_sq (measurable_stochFactor L a b hg_meas s).aestronglyMeasurable]
    simpa [sq] using integrable_stochFactor_mul L vStar hg_meas (ha s) (ha s) (hb s) (hb s) (F := F)
  have hf_int : Integrable id (P.map ε) :=
    (integrable_map_measure aestronglyMeasurable_id hε_lp.aemeasurable).mpr
      (hε_lp.integrable one_le_two)
  have hg_int : Integrable (stochFactor L a b g s) (P.map fun ω ↦ (Z ω, W ω, α ω)) := by
    rw [hY_law.map_eq]; exact hfac_lp2.integrable one_le_two
  simp_rw [stochasticField_eq_mul_stochFactor]
  change ∫ ω, (ContinuousLinearMap.mul ℝ ℝ) (id (ε ω))
      (stochFactor L a b g s (Z ω, W ω, α ω)) ∂P = 0
  rw [hind_ε.integral_bilin_comp_comp hε_lp.aemeasurable hY_law.aemeasurable hf_int hg_int
    (ContinuousLinearMap.mul ℝ ℝ)]
  simp [hε_mean]

/-- **Proposition 4.1 (`\label{prop:stochastic}`, Appendix B `\eqref{eq3}`):** the covariance
`cov[X(s), X(t)]` of `stochasticField` equals `nonstationaryKernel L a b F s t`. -/
theorem covariance_stochasticField_eq_nonstationaryKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ z : ℝ, 0 < g z) {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {Z : Ω → ℝ} (hZ : HasLaw Z (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) P)
    {W : Ω → Set.Ioi (0 : ℝ)} (hW : HasLaw W F P)
    {ε : Ω → ℝ} (hε_lp : MemLp ε 2 P) (hε_mean : ∫ ω, ε ω ∂P = 0) (hε_var : Var[ε; P] = 1)
    {vStar : L.vertices} {α : Ω → AuxSpace L} (hα : HasLaw α (auxMeasure L vStar) P)
    (hindep : iIndepFun (stochTuple L Z W ε α) P) (s t : L.Point) :
    cov[stochasticField L a b g Z W ε (fun r ω ↦ auxGRF L r (α ω)) s,
        stochasticField L a b g Z W ε (fun r ω ↦ auxGRF L r (α ω)) t; P] =
      nonstationaryKernel L a b F s t := by
  have _ := hZ.isProbabilityMeasure_iff.mp ‹_›
  rw [covariance_eq_sub (memLp_stochasticField L ha hb hg_meas hZ hW hε_lp hα hindep s)
      (memLp_stochasticField L ha hb hg_meas hZ hW hε_lp hα hindep t),
    integral_stochasticField_eq_zero L ha hb hg_meas hZ hW hε_lp hε_mean hα hindep s,
    integral_stochasticField_eq_zero L ha hb hg_meas hZ hW hε_lp hε_mean hα hindep t,
    zero_mul, sub_zero]
  obtain ⟨hind_ε, hY_law⟩ := (iIndepFun_stochTuple_iff L hZ hW hε_lp.aemeasurable hα).mp hindep
  let H : ℝ × Set.Ioi (0 : ℝ) × AuxSpace L → ℝ :=
    fun p ↦ stochFactor L a b g s p * stochFactor L a b g t p
  have hH : Measurable H :=
    (measurable_stochFactor L a b hg_meas s).mul (measurable_stochFactor L a b hg_meas t)
  have hmul : (stochasticField L a b g Z W ε (fun r u ↦ auxGRF L r (α u)) s *
      stochasticField L a b g Z W ε (fun r u ↦ auxGRF L r (α u)) t) =
      fun ω ↦ (fun x : ℝ ↦ x ^ 2) (ε ω) * H (Z ω, W ω, α ω) := by
    ext ω; dsimp only [Pi.mul_apply, H]
    rw [stochasticField_eq_mul_stochFactor, stochasticField_eq_mul_stochFactor]; ring
  have hε_sq : ∫ ω, (fun x : ℝ ↦ x ^ 2) (ε ω) ∂P = 1 := by
    change ∫ ω, ε ω ^ 2 ∂P = 1
    rw [← variance_of_integral_eq_zero hε_lp.aemeasurable hε_mean, hε_var]
  rw [hmul, hind_ε.integral_fun_comp_mul_comp hε_lp.aemeasurable hY_law.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable hH.aestronglyMeasurable,
    hε_sq, one_mul, show (∫ ω, H (Z ω, W ω, α ω) ∂P) =
      ∫ p, H p ∂((volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod
        (F.prod (auxMeasure L vStar))) from
      hY_law.integral_comp (f := H) hH.aestronglyMeasurable,
    integral_stochFactor_mul_eq L vStar hg_meas hg_pos (ha s) (ha t) (hb s) (hb t)]

/-! ### 3. Canonical Product Probability Space and Rescaled Monte Carlo Sum -/

/-- Canonical product sample space `ℝ × (0, ∞) × ℝ × AuxSpace L` for `(Z, W, ε, A)`. -/
abbrev StochSpace (L : LinearNetwork) : Type := ℝ × Set.Ioi (0 : ℝ) × ℝ × AuxSpace L

/-- Canonical product measure `(volume.withDensity (ENNReal.ofReal ∘ g)) × F × N(0, 1) × auxMeasure`
on `StochSpace L`. -/
def stochMeasure (L : LinearNetwork) (vStar : L.vertices) (g : ℝ → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) : Measure (StochSpace L) :=
  (volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod
    (F.prod ((gaussianReal 0 1).prod (auxMeasure L vStar)))

/-- Definitional formula for `stochMeasure`. -/
theorem stochMeasure_def (L : LinearNetwork) (vStar : L.vertices) (g : ℝ → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) :
    stochMeasure L vStar g F = (volume.withDensity fun z ↦ ENNReal.ofReal (g z)).prod
      (F.prod ((gaussianReal 0 1).prod (auxMeasure L vStar))) := by rfl

/-- First coordinate `Z` on `StochSpace L`. -/
def stochZ (L : LinearNetwork) (ω : StochSpace L) : ℝ := ω.1

/-- Second coordinate `W ∈ (0, ∞)` on `StochSpace L`. -/
def stochW (L : LinearNetwork) (ω : StochSpace L) : Set.Ioi (0 : ℝ) := ω.2.1

/-- Third coordinate `ε ~ N(0, 1)` on `StochSpace L`. -/
def stochEps (L : LinearNetwork) (ω : StochSpace L) : ℝ := ω.2.2.1

/-- Fourth coordinate `α ∈ AuxSpace L` on `StochSpace L`. -/
def stochAux (L : LinearNetwork) (ω : StochSpace L) : AuxSpace L := ω.2.2.2

@[simp, grind =] theorem stochZ_apply (L : LinearNetwork) (ω : StochSpace L) :
    stochZ L ω = ω.1 := by rfl

@[simp, grind =] theorem stochW_apply (L : LinearNetwork) (ω : StochSpace L) :
    stochW L ω = ω.2.1 := by rfl

@[simp, grind =] theorem stochEps_apply (L : LinearNetwork) (ω : StochSpace L) :
    stochEps L ω = ω.2.2.1 := by rfl

@[simp, grind =] theorem stochAux_apply (L : LinearNetwork) (ω : StochSpace L) :
    stochAux L ω = ω.2.2.2 := by rfl

private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1) :
    IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) := by
  have hg_int : Integrable g volume := by by_contra hni; linarith [integral_undef hni]
  exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_one, ENNReal.ofReal_one]⟩

/-- `stochMeasure L vStar g F` is a probability measure. -/
theorem isProbabilityMeasure_stochMeasure (L : LinearNetwork) (vStar : L.vertices)
    {g : ℝ → ℝ} (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (stochMeasure L vStar g F) := by
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_one
  rw [stochMeasure_def]; infer_instance

/-- Marginal law of `stochZ L` under `stochMeasure L vStar g F`. -/
theorem hasLaw_stochZ (L : LinearNetwork) (vStar : L.vertices) {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    HasLaw (stochZ L) (volume.withDensity fun z ↦ ENNReal.ofReal (g z))
      (stochMeasure L vStar g F) := by
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_one
  rw [stochMeasure_def]; exact measurePreserving_fst.hasLaw

/-- Marginal law of `stochW L` under `stochMeasure L vStar g F`. -/
theorem hasLaw_stochW (L : LinearNetwork) (vStar : L.vertices) {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    HasLaw (stochW L) F (stochMeasure L vStar g F) := by
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_one
  rw [stochMeasure_def]; exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw

/-- Standard normal marginal law of `stochEps L` under `stochMeasure L vStar g F`. -/
theorem hasLaw_stochEps (L : LinearNetwork) (vStar : L.vertices) {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    HasLaw (stochEps L) (gaussianReal 0 1) (stochMeasure L vStar g F) := by
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_one
  rw [stochMeasure_def]
  exact (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)).hasLaw

/-- Auxiliary GRF marginal law of `stochAux L` under `stochMeasure L vStar g F`. -/
theorem hasLaw_stochAux (L : LinearNetwork) (vStar : L.vertices) {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    HasLaw (stochAux L) (auxMeasure L vStar) (stochMeasure L vStar g F) := by
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_one
  rw [stochMeasure_def]
  exact (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)).hasLaw

private lemma hasLaw_stochMarginalFamily (L : LinearNetwork) (vStar : L.vertices) {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    ∀ i, HasLaw (stochTuple L (stochZ L) (stochW L) (stochEps L) (stochAux L) i)
      (stochMarginalFamily L (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) F
        (gaussianReal 0 1) vStar i) (stochMeasure L vStar g F)
  | .z => hasLaw_stochZ L vStar hg_nn hg_one F
  | .w => hasLaw_stochW L vStar hg_nn hg_one F
  | .eps => hasLaw_stochEps L vStar hg_nn hg_one F
  | .aux => hasLaw_stochAux L vStar hg_nn hg_one F

/-- Mutual independence of `(stochZ L, stochW L, stochEps L, stochAux L)` under `stochMeasure`. -/
theorem iIndepFun_stochSpace (L : LinearNetwork) (vStar : L.vertices) {g : ℝ → ℝ}
    (hg_nn : 0 ≤ᵐ[volume] g) (hg_one : ∫ z : ℝ, g z = 1)
    (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    iIndepFun (stochTuple L (stochZ L) (stochW L) (stochEps L) (stochAux L))
      (stochMeasure L vStar g F) := by
  let μZ := volume.withDensity fun z ↦ ENNReal.ofReal (g z)
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hg_nn hg_one
  have _ := isProbabilityMeasure_stochMeasure L vStar hg_nn hg_one F
  have _ : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have _ : ∀ i, IsProbabilityMeasure
      (stochMarginalFamily L μZ F (gaussianReal 0 1) vStar i) := fun
    | .z => ‹_› | .w => ‹_› | .eps => ‹_›
    | .aux => instIsProbabilityMeasureAuxMeasure L vStar
  let toPi : StochSpace L → (i : StochIdx) → StochCodomain L i := fun ω i ↦ match i with
    | .z => ω.1 | .w => ω.2.1 | .eps => ω.2.2.1 | .aux => ω.2.2.2
  have hm : Measurable toPi := measurable_pi_iff.mpr fun
    | .z => measurable_fst | .w => measurable_fst.comp measurable_snd
    | .eps => measurable_fst.comp (measurable_snd.comp measurable_snd)
    | .aux => measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hmp : MeasurePreserving toPi (stochMeasure L vStar g F)
      (Measure.pi (stochMarginalFamily L μZ F (gaussianReal 0 1) vStar)) := by
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    let sZ : Set ℝ := s .z; let sW : Set (Set.Ioi (0 : ℝ)) := s .w
    let sE : Set ℝ := s .eps; let sA : Set (AuxSpace L) := s .aux
    have hpre : toPi ⁻¹' Set.pi Set.univ s = sZ ×ˢ (sW ×ˢ (sE ×ˢ sA)) := by
      ext ⟨z, w, e, u⟩; simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h ↦ ⟨h .z, h .w, h .eps, h .aux⟩,
        fun ⟨a, b, c, d⟩ i ↦ by cases i <;> assumption⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, stochMeasure_def,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, prod_stochIdx]; rfl
  rw [iIndepFun_iff_hasLaw_pi_pi (hasLaw_stochMarginalFamily L vStar hg_nn hg_one F),
    show (fun ω i ↦ stochTuple L (stochZ L) (stochW L) (stochEps L) (stochAux L) i ω) = toPi by
      ext ω i; cases i <;> rfl]
  exact hmp.hasLaw

/-- Canonical realization of `stochasticField` on `(StochSpace L, stochMeasure L vStar g F)`. -/
def canonicalStochasticField (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (s : L.Point) (ω : StochSpace L) : ℝ :=
  stochasticField L a b g (stochZ L) (stochW L) (stochEps L)
    (fun r u ↦ auxGRF L r (stochAux L u)) s ω

/-- Definitional formula for `canonicalStochasticField`. -/
theorem canonicalStochasticField_def (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (s : L.Point) (ω : StochSpace L) :
    canonicalStochasticField L a b g s ω =
      stochasticField L a b g (stochZ L) (stochW L) (stochEps L)
        (fun r u ↦ auxGRF L r (stochAux L u)) s ω := by rfl

/-- Concrete instantiation of Proposition 4.1 on `(StochSpace L, stochMeasure L vStar g F)`. -/
theorem canonicalStochasticField_mean_and_covariance (L : LinearNetwork) (vStar : L.vertices)
    {a b : L.Point → ℝ} (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ᵐ z : ℝ, 0 < g z)
    (hg_one : ∫ z : ℝ, g z = 1) (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F] :
    (∀ s, MemLp (canonicalStochasticField L a b g s) 2 (stochMeasure L vStar g F)) ∧
      (∀ s, ∫ ω, canonicalStochasticField L a b g s ω ∂stochMeasure L vStar g F = 0) ∧
      (∀ s t, cov[canonicalStochasticField L a b g s, canonicalStochasticField L a b g t;
        stochMeasure L vStar g F] = nonstationaryKernel L a b F s t) := by
  have hg_nn : 0 ≤ᵐ[volume] g := hg_pos.mono fun _ hz ↦ hz.le
  have _ := isProbabilityMeasure_stochMeasure L vStar hg_nn hg_one F
  have hε := hasLaw_stochEps L vStar hg_nn hg_one F
  have hε_lp := hε.memLp (memLp_id_gaussianReal 2)
  have hε_mean : ∫ ω, stochEps L ω ∂stochMeasure L vStar g F = 0 := by
    rw [hε.integral_eq, integral_id_gaussianReal]
  have hε_var : Var[stochEps L; stochMeasure L vStar g F] = 1 := by
    rw [hε.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hZ := hasLaw_stochZ L vStar hg_nn hg_one F
  have hW := hasLaw_stochW L vStar hg_nn hg_one F
  have hα := hasLaw_stochAux L vStar hg_nn hg_one F
  have hind := iIndepFun_stochSpace L vStar hg_nn hg_one F
  exact ⟨memLp_stochasticField L ha hb hg_meas hZ hW hε_lp hα hind,
    integral_stochasticField_eq_zero L ha hb hg_meas hZ hW hε_lp hε_mean hα hind,
    covariance_stochasticField_eq_nonstationaryKernel L ha hb hg_meas hg_pos hZ hW
      hε_lp hε_mean hε_var hα hind⟩

/-- Rescaled `J`-term Monte Carlo sum (`main.tex` lines 489–491) of elementary random fields:
`X^{(J)}(s) = (1 / √J) * ∑ j : Fin J, X_j(s)`. -/
def monteCarloField {Ω : Type*} (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (J : ℕ) (Z : Fin J → Ω → ℝ) (W : Fin J → Ω → Set.Ioi (0 : ℝ))
    (ε : Fin J → Ω → ℝ) (A : Fin J → L.Point → Ω → ℝ) (s : L.Point) (ω : Ω) : ℝ :=
  (Real.sqrt (J : ℝ))⁻¹ * ∑ j : Fin J, stochasticField L a b g (Z j) (W j) (ε j) (A j) s ω

/-- Definitional formula for `monteCarloField`. -/
theorem monteCarloField_def {Ω : Type*} (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (J : ℕ) (Z : Fin J → Ω → ℝ) (W : Fin J → Ω → Set.Ioi (0 : ℝ))
    (ε : Fin J → Ω → ℝ) (A : Fin J → L.Point → Ω → ℝ) (s : L.Point) (ω : Ω) :
    monteCarloField L a b g J Z W ε A s ω =
      (Real.sqrt (J : ℝ))⁻¹ *
        ∑ j : Fin J, stochasticField L a b g (Z j) (W j) (ε j) (A j) s ω := by rfl

/-- `L²(P)` membership of the `J`-term Monte Carlo sum `monteCarloField`. -/
theorem memLp_monteCarloField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F] {J : ℕ} {Z : Fin J → Ω → ℝ}
    (hZ : ∀ j, HasLaw (Z j) (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) P)
    {W : Fin J → Ω → Set.Ioi (0 : ℝ)} (hW : ∀ j, HasLaw (W j) F P)
    {ε : Fin J → Ω → ℝ} (hε_lp : ∀ j, MemLp (ε j) 2 P)
    {vStar : L.vertices} {α : Fin J → Ω → AuxSpace L}
    (hα : ∀ j, HasLaw (α j) (auxMeasure L vStar) P)
    (hindep : ∀ j, iIndepFun (stochTuple L (Z j) (W j) (ε j) (α j)) P) (s : L.Point) :
    MemLp (monteCarloField L a b g J Z W ε (fun j r ω ↦ auxGRF L r (α j ω)) s) 2 P :=
  (memLp_finsetSum Finset.univ fun j _ ↦
    memLp_stochasticField L ha hb hg_meas (hZ j) (hW j) (hε_lp j) (hα j) (hindep j) s).const_mul _

/-- Zero-mean property (`E[X^{(J)}(s)] = 0`) of the rescaled Monte Carlo sum `monteCarloField`. -/
theorem integral_monteCarloField_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F] {J : ℕ} {Z : Fin J → Ω → ℝ}
    (hZ : ∀ j, HasLaw (Z j) (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) P)
    {W : Fin J → Ω → Set.Ioi (0 : ℝ)} (hW : ∀ j, HasLaw (W j) F P)
    {ε : Fin J → Ω → ℝ} (hε_lp : ∀ j, MemLp (ε j) 2 P) (hε_mean : ∀ j, ∫ ω, ε j ω ∂P = 0)
    {vStar : L.vertices} {α : Fin J → Ω → AuxSpace L}
    (hα : ∀ j, HasLaw (α j) (auxMeasure L vStar) P)
    (hindep : ∀ j, iIndepFun (stochTuple L (Z j) (W j) (ε j) (α j)) P) (s : L.Point) :
    ∫ ω, monteCarloField L a b g J Z W ε (fun j r u ↦ auxGRF L r (α j u)) s ω ∂P = 0 := by
  simp_rw [monteCarloField_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    (memLp_stochasticField L ha hb hg_meas (hZ j) (hW j) (hε_lp j) (hα j) (hindep j) s).integrable
      one_le_two,
    Finset.sum_eq_zero fun j _ ↦ integral_stochasticField_eq_zero L ha hb hg_meas
      (hZ j) (hW j) (hε_lp j) (hε_mean j) (hα j) (hindep j) s, mul_zero]

/-- Exact covariance preservation `cov[X^{(J)}(s), X^{(J)}(t)] = nonstationaryKernel L a b F s t`
of the `J`-term Monte Carlo sum for `0 < J` independent copies (`main.tex` lines 489–491). -/
theorem covariance_monteCarloField_eq_nonstationaryKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : LinearNetwork) {a b : L.Point → ℝ}
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ z : ℝ, 0 < g z) {F : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure F]
    {J : ℕ} (hJ : 0 < J) {Z : Fin J → Ω → ℝ}
    (hZ : ∀ j, HasLaw (Z j) (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) P)
    {W : Fin J → Ω → Set.Ioi (0 : ℝ)} (hW : ∀ j, HasLaw (W j) F P)
    {ε : Fin J → Ω → ℝ} (hε_lp : ∀ j, MemLp (ε j) 2 P)
    (hε_mean : ∀ j, ∫ ω, ε j ω ∂P = 0) (hε_var : ∀ j, Var[ε j; P] = 1)
    {vStar : L.vertices} {α : Fin J → Ω → AuxSpace L}
    (hα : ∀ j, HasLaw (α j) (auxMeasure L vStar) P)
    (hindep : ∀ j, iIndepFun (stochTuple L (Z j) (W j) (ε j) (α j)) P)
    (hcopies : iIndepFun (fun j ω ↦ (Z j ω, W j ω, ε j ω, α j ω)) P) (s t : L.Point) :
    cov[monteCarloField L a b g J Z W ε (fun j r ω ↦ auxGRF L r (α j ω)) s,
        monteCarloField L a b g J Z W ε (fun j r ω ↦ auxGRF L r (α j ω)) t; P] =
      nonstationaryKernel L a b F s t := by
  let X : Fin J → L.Point → Ω → ℝ := fun j r ω ↦
    stochasticField L a b g (Z j) (W j) (ε j) (fun q u ↦ auxGRF L q (α j u)) r ω
  have hX_lp : ∀ r j, MemLp (X j r) 2 P := fun r j ↦
    memLp_stochasticField L ha hb hg_meas (hZ j) (hW j) (hε_lp j) (hα j) (hindep j) r
  have hφ : ∀ r, Measurable (fun p : StochSpace L ↦ stochasticField L a b g (stochZ L)
      (stochW L) (stochEps L) (fun q u ↦ auxGRF L q (stochAux L u)) r p) := fun r ↦
    measurable_stochasticField L a b hg_meas measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      ((measurable_auxGRF L r).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hcomp : ∀ r j, X j r = (fun p : StochSpace L ↦ stochasticField L a b g (stochZ L)
      (stochW L) (stochEps L) (fun q u ↦ auxGRF L q (stochAux L u)) r p) ∘
      fun ω ↦ (Z j ω, W j ω, ε j ω, α j ω) := fun _ _ ↦ rfl
  change cov[fun ω ↦ (Real.sqrt (J : ℝ))⁻¹ * ∑ j : Fin J, X j s ω,
      fun ω ↦ (Real.sqrt (J : ℝ))⁻¹ * ∑ j : Fin J, X j t ω; P] = _
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (hX_lp s) (hX_lp t)]
  have hsum : (∑ i : Fin J, ∑ j : Fin J, cov[X i s, X j t; P]) =
      (J : ℝ) * nonstationaryKernel L a b F s t := by
    have hinner : ∀ i : Fin J, (∑ j : Fin J, cov[X i s, X j t; P]) =
        nonstationaryKernel L a b F s t := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hne ↦ by
          rw [hcomp s i, hcomp t j]
          exact ((hcopies.indepFun hne.symm).comp (hφ s) (hφ t)).covariance_eq_zero
            (hX_lp s i) (hX_lp t j))
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      exact covariance_stochasticField_eq_nonstationaryKernel L ha hb hg_meas hg_pos
        (hZ i) (hW i) (hε_lp i) (hε_mean i) (hε_var i) (hα i) (hindep i) s t
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [hsum, ← mul_assoc, ← mul_assoc, show (Real.sqrt (J : ℝ))⁻¹ * (Real.sqrt (J : ℝ))⁻¹ *
    (J : ℝ) = 1 by rw [← mul_inv, Real.mul_self_sqrt hJ_pos.le, inv_mul_cancel₀ hJ_pos.ne'],
    one_mul]

/-- Canonical `J`-copy i.i.d. product measure on `Fin J → StochSpace L`. -/
def stochSampleMeasure (L : LinearNetwork) (vStar : L.vertices) (g : ℝ → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (J : ℕ) : Measure (Fin J → StochSpace L) :=
  Measure.pi fun _ : Fin J ↦ stochMeasure L vStar g F

/-- Definitional formula for `stochSampleMeasure`. -/
theorem stochSampleMeasure_def (L : LinearNetwork) (vStar : L.vertices) (g : ℝ → ℝ)
    (F : Measure (Set.Ioi (0 : ℝ))) (J : ℕ) :
    stochSampleMeasure L vStar g F J = Measure.pi fun _ : Fin J ↦ stochMeasure L vStar g F := by rfl

/-- Canonical `J`-term Monte Carlo field on `Fin J → StochSpace L`. -/
def canonicalMonteCarloField (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (J : ℕ) (s : L.Point) (ω : Fin J → StochSpace L) : ℝ :=
  monteCarloField L a b g J (fun j u ↦ stochZ L (u j)) (fun j u ↦ stochW L (u j))
    (fun j u ↦ stochEps L (u j)) (fun j r u ↦ auxGRF L r (stochAux L (u j))) s ω

/-- Definitional formula for `canonicalMonteCarloField`. -/
theorem canonicalMonteCarloField_def (L : LinearNetwork) (a b : L.Point → ℝ) (g : ℝ → ℝ)
    (J : ℕ) (s : L.Point) (ω : Fin J → StochSpace L) :
    canonicalMonteCarloField L a b g J s ω =
      monteCarloField L a b g J (fun j u ↦ stochZ L (u j)) (fun j u ↦ stochW L (u j))
        (fun j u ↦ stochEps L (u j)) (fun j r u ↦ auxGRF L r (stochAux L (u j))) s ω := by rfl

/-- Square-integrability, zero mean, and exact `nonstationaryKernel` covariance of
`canonicalMonteCarloField` on `stochSampleMeasure L vStar g F J` for `0 < J`. -/
theorem canonicalMonteCarloField_mean_and_covariance (L : LinearNetwork) (vStar : L.vertices)
    {a b : L.Point → ℝ} (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ᵐ z : ℝ, 0 < g z)
    (hg_one : ∫ z : ℝ, g z = 1) (F : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure F]
    {J : ℕ} (hJ : 0 < J) :
    (∀ s, MemLp (canonicalMonteCarloField L a b g J s) 2 (stochSampleMeasure L vStar g F J)) ∧
      (∀ s, ∫ ω, canonicalMonteCarloField L a b g J s ω ∂stochSampleMeasure L vStar g F J = 0) ∧
      (∀ s t, cov[canonicalMonteCarloField L a b g J s, canonicalMonteCarloField L a b g J t;
        stochSampleMeasure L vStar g F J] = nonstationaryKernel L a b F s t) := by
  have hg_nn : 0 ≤ᵐ[volume] g := hg_pos.mono fun _ hz ↦ hz.le
  have _ := isProbabilityMeasure_stochMeasure L vStar hg_nn hg_one F
  have _ : IsProbabilityMeasure (stochSampleMeasure L vStar g F J) := by
    rw [stochSampleMeasure_def]; infer_instance
  have heval : ∀ j : Fin J, HasLaw (Function.eval j) (stochMeasure L vStar g F)
      (stochSampleMeasure L vStar g F J) := fun j ↦ by
    rw [stochSampleMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin J ↦ stochMeasure L vStar g F) j).hasLaw
  have hZ := fun j : Fin J ↦ (hasLaw_stochZ L vStar hg_nn hg_one F).fun_comp (heval j)
  have hW := fun j : Fin J ↦ (hasLaw_stochW L vStar hg_nn hg_one F).fun_comp (heval j)
  have hε := fun j : Fin J ↦ (hasLaw_stochEps L vStar hg_nn hg_one F).fun_comp (heval j)
  have hα := fun j : Fin J ↦ (hasLaw_stochAux L vStar hg_nn hg_one F).fun_comp (heval j)
  have hε_lp := fun j : Fin J ↦ (hε j).memLp (memLp_id_gaussianReal 2)
  have hε_mean : ∀ j, ∫ u, stochEps L (u j) ∂stochSampleMeasure L vStar g F J = 0 :=
    fun j ↦ by rw [(hε j).integral_eq, integral_id_gaussianReal]
  have hε_var : ∀ j, Var[fun u : Fin J → StochSpace L ↦ stochEps L (u j);
      stochSampleMeasure L vStar g F J] = 1 :=
    fun j ↦ by rw [(hε j).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hpi := (iIndepFun_stochSpace L vStar hg_nn hg_one F).hasLaw_pi
    (hasLaw_stochMarginalFamily L vStar hg_nn hg_one F)
  have hindep : ∀ j : Fin J, iIndepFun
      (stochTuple L (fun u ↦ stochZ L (u j)) (fun u ↦ stochW L (u j))
        (fun u ↦ stochEps L (u j)) (fun u ↦ stochAux L (u j)))
      (stochSampleMeasure L vStar g F J) := fun j ↦ by
    have hmarg_j : ∀ i, HasLaw
        (stochTuple L (fun u : Fin J → StochSpace L ↦ stochZ L (u j)) (fun u ↦ stochW L (u j))
          (fun u ↦ stochEps L (u j)) (fun u ↦ stochAux L (u j)) i)
        (stochMarginalFamily L (volume.withDensity fun z ↦ ENNReal.ofReal (g z)) F
          (gaussianReal 0 1) vStar i) (stochSampleMeasure L vStar g F J) := fun
      | .z => (hasLaw_stochMarginalFamily L vStar hg_nn hg_one F .z).fun_comp (heval j)
      | .w => (hasLaw_stochMarginalFamily L vStar hg_nn hg_one F .w).fun_comp (heval j)
      | .eps => (hasLaw_stochMarginalFamily L vStar hg_nn hg_one F .eps).fun_comp (heval j)
      | .aux => (hasLaw_stochMarginalFamily L vStar hg_nn hg_one F .aux).fun_comp (heval j)
    rw [iIndepFun_iff_hasLaw_pi_pi hmarg_j, show (fun (u : Fin J → StochSpace L) i ↦
        stochTuple L (fun v ↦ stochZ L (v j)) (fun v ↦ stochW L (v j))
          (fun v ↦ stochEps L (v j)) (fun v ↦ stochAux L (v j)) i u) =
        fun u i ↦ stochTuple L (stochZ L) (stochW L) (stochEps L) (stochAux L) i (u j) by
      ext u i; cases i <;> rfl]
    exact hpi.fun_comp (heval j)
  have hcopies : iIndepFun (fun (j : Fin J) (u : Fin J → StochSpace L) ↦
      (stochZ L (u j), stochW L (u j), stochEps L (u j), stochAux L (u j)))
      (stochSampleMeasure L vStar g F J) := by
    rw [stochSampleMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin J ↦ stochMeasure L vStar g F)
      (X := fun _ (ω : StochSpace L) ↦ (stochZ L ω, stochW L ω, stochEps L ω, stochAux L ω))
      fun _ ↦ aemeasurable_id
  exact ⟨memLp_monteCarloField L ha hb hg_meas hZ hW hε_lp hα hindep,
    integral_monteCarloField_eq_zero L ha hb hg_meas hZ hW hε_lp hε_mean hα hindep,
    covariance_monteCarloField_eq_nonstationaryKernel L ha hb hg_meas hg_pos hJ
      hZ hW hε_lp hε_mean hε_var hα hindep hcopies⟩

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness on `triangleNetwork` -/

/-- Strictly positive definite `2 × 2` cross-component covariance matrix `![![2, 1], ![1, 2]]`. -/
def triangleCrossMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional formula for `triangleCrossMatrix`. -/
theorem triangleCrossMatrix_def : triangleCrossMatrix = Matrix.of ![![2, 1], ![1, 2]] := by rfl

/-- `triangleCrossMatrix` is symmetric and strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_triangleCrossMatrix : triangleCrossMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [triangleCrossMatrix])
    fun x hx ↦ ?_
  have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [show star x ⬝ᵥ (triangleCrossMatrix *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, triangleCrossMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; ring]
  rcases hnz with h0 | h1 <;>
    nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **Joint intended-domain non-vacuity witness on `LinearNetwork.triangleNetwork`:**
instantiates simultaneously scalar kernel positive semidefiniteness, the canonical stochastic
representation, `J`-term Monte Carlo covariance preservation (`J > 0`), and matrix-valued
kernel positive semidefiniteness with explicit nonzero colocated correlation. -/
theorem triangleNetwork_joint_nonstationary_witness :
    let L := LinearNetwork.triangleNetwork
    let v₀ : LinearNetwork.triangleNetwork.vertices :=
      ⟨LinearNetwork.pt2 0 0, by simp [LinearNetwork.triangleNetwork_vertices]⟩
    let v₁ : LinearNetwork.triangleNetwork.vertices :=
      ⟨LinearNetwork.pt2 1 0, by simp [LinearNetwork.triangleNetwork_vertices]⟩
    let sStar : L.Point := L.vertex v₀
    let s₁ : L.Point := L.vertex v₁
    let a : L.Point → ℝ := illustrationRange L sStar
    let b : L.Point → ℝ := varianceParam a (illustrationVariance L sStar)
    let F : Measure (Set.Ioi (0 : ℝ)) := expMixingMeasure 1
    let g : ℝ → ℝ := gaussianPDFReal 0 1
    let aVec : Fin 2 → L.Point → ℝ := ![a, fun s ↦ 2 * a s]
    let bVec : Fin 2 → L.Point → ℝ := ![b, b]
    (¬ L.graph.IsTree ∧ a s₁ ≠ a sStar) ∧
      Matrix.PosSemidef (nonstationaryKernel L a b F) ∧
      ((∀ s, ∫ ω, canonicalStochasticField L a b g s ω ∂stochMeasure L v₀ g F = 0) ∧
        ∀ s t, cov[canonicalStochasticField L a b g s, canonicalStochasticField L a b g t;
          stochMeasure L v₀ g F] = nonstationaryKernel L a b F s t) ∧
      (∀ {J : ℕ}, 0 < J → ∀ s t,
        cov[canonicalMonteCarloField L a b g J s, canonicalMonteCarloField L a b g J t;
          stochSampleMeasure L v₀ g F J] = nonstationaryKernel L a b F s t) ∧
      (triangleCrossMatrix.PosDef ∧
        Matrix.PosSemidef (fun p q : L.Point × Fin 2 ↦
          matrixNonstationaryKernel L aVec bVec triangleCrossMatrix F p.1 q.1 p.2 q.2)) ∧
      (∀ s, matrixNonstationaryKernel L aVec bVec triangleCrossMatrix F s s 0 1 /
          Real.sqrt (matrixNonstationaryKernel L aVec bVec triangleCrossMatrix F s s 0 0 *
            matrixNonstationaryKernel L aVec bVec triangleCrossMatrix F s s 1 1) =
        (1 / 2 : ℝ) *
          ((aVec 0 s * aVec 1 s) ^ (1 / 4 : ℝ) / Real.sqrt (crossScaleAvg aVec 0 1 s s))) := by
  intro L v₀ v₁ sStar s₁ a b F g aVec bVec
  have _ : IsProbabilityMeasure F := isProbabilityMeasure_expMixingMeasure one_pos
  have ha : ∀ s, 0 < a s := illustrationRange_pos L sStar
  have hb : ∀ s, 0 < b s := fun s ↦
    varianceParam_pos (illustrationRange_pos L sStar s) (illustrationVariance_pos L sStar s)
  have haVec : ∀ i s, 0 < aVec i s := fun i s ↦ by
    fin_cases i <;> dsimp [aVec] <;> [exact ha s; linarith [ha s]]
  have hbVec : ∀ i s, 0 < bVec i s := fun i s ↦ by fin_cases i <;> exact hb s
  have hg_meas : Measurable g := measurable_gaussianPDFReal 0 1
  have hg_pos : ∀ᵐ z : ℝ, 0 < g z := ae_of_all _ fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero
  have hg_one : ∫ z : ℝ, g z = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have ha_ne : a s₁ ≠ a sStar := by
    dsimp [a]; rw [illustrationRange_self]
    exact fun h ↦ absurd (LinearNetwork.pt2_inj.mp (congrArg Subtype.val
      (L.vertex_injective ((illustrationRange_eq_max_iff L sStar s₁).mp h)))) (by norm_num)
  have hcanon := canonicalStochasticField_mean_and_covariance L v₀ ha hb hg_meas hg_pos hg_one F
  refine ⟨⟨LinearNetwork.triangleNetwork_not_isTree, ha_ne⟩,
    posSemidef_nonstationaryKernel L ha hb F, ⟨hcanon.2.1, hcanon.2.2⟩,
    fun hJ ↦ (canonicalMonteCarloField_mean_and_covariance L v₀ ha hb hg_meas hg_pos hg_one F
      hJ).2.2,
    ⟨posDef_triangleCrossMatrix,
      posSemidef_matrixNonstationaryKernel L haVec hbVec posDef_triangleCrossMatrix.posSemidef F⟩,
    fun s ↦ ?_⟩
  rw [colocatedCorrelation_matrixNonstationaryKernel L (IsProbabilityMeasure.ne_zero F)
    (by simp [triangleCrossMatrix]) (by simp [triangleCrossMatrix])
    (haVec 0 s) (haVec 1 s) (hbVec 0 s) (hbVec 1 s)]
  congr 1
  simp only [triangleCrossMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

end Papers.arxiv_2602_15328

end
