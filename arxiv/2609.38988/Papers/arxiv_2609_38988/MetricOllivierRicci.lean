module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratibha Bhandari, Soumyendu Raha,
   "Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow",
   arXiv:2609.38988v1, https://arxiv.org/abs/2609.38988v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# General Metric-Space and Metric-Graph $(\beta, q)$-Lazy Ollivier–Ricci Curvature

Formalization under standard Lean axioms of general metric-space Ollivier–Ricci curvature and the
metric-graph $(\beta, q)$-lazy random walk from Section 2.2 (`main.tex`, lines 224–247) of
Bhandari–Raha (`arXiv:2609.38988v1`).

## Main declarations

- **General metric-space curvature**: `metricOllivierRicci`, `metricOllivierRicci_def`,
  `metricOllivierRicci_comm_of_measurable_edist`, `metricOllivierRicci_comm`,
  `metricOllivierRicci_le_one`, `metricOllivierRicci_dirac`,
  `metricOllivierRicci_ge_of_wassersteinEDist_le`.
- **Metric-graph $(\beta, q)$-lazy walk & curvature**: `metricLazyWalkSupport`,
  `metricLazyWalkNorm`, `metricLazyWalkNorm_pos`, `metricLazyWalkWeight`,
  `isWeightVec_metricLazyWalkWeight`,
  `metricLazyWalkNorm_eq_degree_mul_exp_neg_one_of_adj_dist_one`,
  `metricLazyWalkWeight_some_eq_of_adj_dist_one`, `metricLazyWalkMeasure`,
  `isProbabilityMeasure_metricLazyWalkMeasure`, `metricLazyWalkMeasure_singleton_self`,
  `metricLazyWalkMeasure_singleton_of_adj`, `metricLazyWalkMeasure_singleton_of_ne_of_not_adj`,
  `metricLazyWalkMeasure_one_left`, `metricGeneralizedOllivierRicci`,
  `metricGeneralizedOllivierRicci_comm`, `metricGeneralizedOllivierRicci_one_left`,
  `wassersteinEDist_metricLazyWalkMeasure_le`, `wassersteinEDist_metricLazyWalkMeasure_ne_top`,
  `metricGeneralizedOllivierRicci_bounds`, `metricGeneralizedOllivierRicci_bounds_of_dist_le`.
- **Non-unit $q$-dependence witness**: `witnessMetricSpace`, `witnessV0`, `witnessV1`,
  `witnessV3`, `witnessMetricGraph`, `witness_metricLazyWalk_q_dependent`.

## Source correspondence

- Section 2.2 (`main.tex`, lines 224–247): general metric-space
  Ollivier–Ricci curvature $\kappa_{xy} = 1 - W(m_x, m_y)/d(x, y)$ and $(\beta, q)$-lazy walk
  $m_x^{\beta, q}$ with exponential weights $\exp(-d(x, x_i)^q)$.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_38988

/-! ### 1. General Metric-Space Ollivier–Ricci Curvature (`main.tex`, lines 224–229) -/

section GeneralMetricSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- General metric-space **Ollivier–Ricci curvature**:
$\kappa_{xy} = 1 - W_1(m_x, m_y) / d(x, y)$. -/
noncomputable def metricOllivierRicci (m : X → Measure X) (x y : X) : ℝ :=
  1 - (TauCeti.wassersteinEDist 1 (m x) (m y)).toReal / dist x y

/-- Definitional equation for `metricOllivierRicci`. -/
theorem metricOllivierRicci_def (m : X → Measure X) (x y : X) :
    metricOllivierRicci m x y =
      1 - (TauCeti.wassersteinEDist 1 (m x) (m y)).toReal / dist x y := by
  rw [metricOllivierRicci]

/-- Symmetry of `metricOllivierRicci` when `edist` is jointly measurable on `X × X`. -/
theorem metricOllivierRicci_comm_of_measurable_edist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (m : X → Measure X) (x y : X) :
    metricOllivierRicci m x y = metricOllivierRicci m y x := by
  simp only [metricOllivierRicci_def, TauCeti.wassersteinEDist_comm hd, dist_comm]

/-- Symmetry of `metricOllivierRicci` on a second-countable metric space with open sets
measurable. -/
theorem metricOllivierRicci_comm [OpensMeasurableSpace X] [SecondCountableTopology X]
    (m : X → Measure X) (x y : X) : metricOllivierRicci m x y = metricOllivierRicci m y x :=
  metricOllivierRicci_comm_of_measurable_edist measurable_edist m x y

/-- For distinct points `x ≠ y`, general metric-space Ollivier–Ricci curvature is at most `1`. -/
theorem metricOllivierRicci_le_one (m : X → Measure X) {x y : X} (hxy : x ≠ y) :
    metricOllivierRicci m x y ≤ 1 := by
  rw [metricOllivierRicci_def]
  linarith [div_nonneg (ENNReal.toReal_nonneg : 0 ≤ (TauCeti.wassersteinEDist 1 (m x) (m y)).toReal)
    (dist_pos.mpr hxy).le]

/-- On Dirac measures at distinct points `x ≠ y`, general metric-space Ollivier–Ricci curvature
vanishes identically. -/
theorem metricOllivierRicci_dirac [MeasurableSingletonClass X] {x y : X} (hxy : x ≠ y) :
    metricOllivierRicci Measure.dirac x y = 0 := by
  rw [metricOllivierRicci_def, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, div_self (dist_ne_zero.mpr hxy), sub_self]

/-- Lower bound on `metricOllivierRicci m x y` from `W₁(m x, m y) ≤ ENNReal.ofReal C` (`0 ≤ C`)
for distinct points `x ≠ y`. -/
theorem metricOllivierRicci_ge_of_wassersteinEDist_le {m : X → Measure X} {x y : X}
    (hxy : x ≠ y) {C : ℝ} (hC : 0 ≤ C)
    (hW : TauCeti.wassersteinEDist 1 (m x) (m y) ≤ ENNReal.ofReal C) :
    1 - C / dist x y ≤ metricOllivierRicci m x y := by
  have hle : (TauCeti.wassersteinEDist 1 (m x) (m y)).toReal ≤ C := by
    simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
  rw [metricOllivierRicci_def]; linarith [div_le_div_of_nonneg_right hle (dist_pos.mpr hxy).le]

end GeneralMetricSpace

/-! ### 2. Metric-Graph $(\beta, q)$-Lazy Random Walk & Curvature (`main.tex`, lines 231–247) -/

section LazyWalkSupport

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Support-point map on `Option (G.neighborFinset x)`: `none ↦ x`, `some y ↦ y.1`. -/
def metricLazyWalkSupport (x : V) : Option (G.neighborFinset x) → V
  | none => x
  | some y => y.1

/-- Evaluation of `metricLazyWalkSupport` at `none`. -/
@[simp, grind =] theorem metricLazyWalkSupport_none (x : V) :
    metricLazyWalkSupport G x none = x := by rw [metricLazyWalkSupport]

/-- Evaluation of `metricLazyWalkSupport` at `some y`. -/
@[simp, grind =] theorem metricLazyWalkSupport_some (x : V) (y : G.neighborFinset x) :
    metricLazyWalkSupport G x (some y) = y.1 := by rw [metricLazyWalkSupport]

end LazyWalkSupport

section MetricGraphWalk

variable {V : Type*} [MetricSpace V] (G : SimpleGraph V) [G.LocallyFinite]

/-- Normalization constant $b = \sum_{z \in N_G(x)} \exp(-d(x, z)^q)$ at vertex `x`. -/
noncomputable def metricLazyWalkNorm (q : ℝ) (x : V) : ℝ :=
  ∑ z ∈ G.neighborFinset x, Real.exp (-(dist x z ^ q))

/-- Definitional equation for `metricLazyWalkNorm`. -/
theorem metricLazyWalkNorm_def (q : ℝ) (x : V) :
    metricLazyWalkNorm G q x = ∑ z ∈ G.neighborFinset x, Real.exp (-(dist x z ^ q)) := by
  rw [metricLazyWalkNorm]

/-- Positivity of `metricLazyWalkNorm G q x` whenever `0 < G.degree x`. -/
theorem metricLazyWalkNorm_pos (q : ℝ) {x : V} (hx : 0 < G.degree x) :
    0 < metricLazyWalkNorm G q x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    (Finset.card_pos.mp (G.card_neighborFinset_eq_degree x ▸ hx))

/-- Weight function of the metric-graph $(\beta, q)$-lazy random walk on
`Option (G.neighborFinset x)`. -/
noncomputable def metricLazyWalkWeight (β q : ℝ) (x : V) : Option (G.neighborFinset x) → ℝ
  | none => β
  | some y => (1 - β) / metricLazyWalkNorm G q x * Real.exp (-(dist x y.1 ^ q))

/-- Definitional equation for `metricLazyWalkWeight` at `none`. -/
@[simp, grind =] theorem metricLazyWalkWeight_none (β q : ℝ) (x : V) :
    metricLazyWalkWeight G β q x none = β := by rw [metricLazyWalkWeight]

/-- Definitional equation for `metricLazyWalkWeight` at `some y`. -/
@[simp, grind =] theorem metricLazyWalkWeight_some (β q : ℝ) (x : V) (y : G.neighborFinset x) :
    metricLazyWalkWeight G β q x (some y) =
      (1 - β) / metricLazyWalkNorm G q x * Real.exp (-(dist x y.1 ^ q)) := by
  rw [metricLazyWalkWeight]

/-- For $\beta \in [0, 1]$ and `0 < G.degree x`, `metricLazyWalkWeight G β q x` is a probability
weight vector (`MeasureTheory.IsWeightVec`). -/
theorem isWeightVec_metricLazyWalkWeight {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x : V}
    (hx : 0 < G.degree x) : MeasureTheory.IsWeightVec (metricLazyWalkWeight G β q x) := by
  rw [MeasureTheory.isWeightVec_iff]
  have hn : 0 < metricLazyWalkNorm G q x := metricLazyWalkNorm_pos G q hx
  refine ⟨fun o ↦ ?_, ?_⟩
  · cases o with
    | none => exact hβ.1
    | some _ => rw [metricLazyWalkWeight_some]
                exact mul_nonneg (div_nonneg (sub_nonneg.mpr hβ.2) hn.le) (Real.exp_pos _).le
  · rw [Fintype.sum_option, metricLazyWalkWeight_none]
    have hs : (∑ y : G.neighborFinset x, metricLazyWalkWeight G β q x (some y)) = 1 - β := by
      simp_rw [metricLazyWalkWeight_some, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort (G.neighborFinset x) (fun z ↦ Real.exp (-(dist x z ^ q))),
        ← metricLazyWalkNorm_def]
      exact div_mul_cancel₀ (1 - β) hn.ne'
    rw [hs]; ring

/-- Equal-distance normalization compatibility: when every edge has length `1`,
`metricLazyWalkNorm G q x = (G.degree x : ℝ) * Real.exp (-1)`. -/
theorem metricLazyWalkNorm_eq_degree_mul_exp_neg_one_of_adj_dist_one
    (hdist : ∀ u v, G.Adj u v → dist u v = 1) (q : ℝ) (x : V) :
    metricLazyWalkNorm G q x = (G.degree x : ℝ) * Real.exp (-1) := by
  rw [metricLazyWalkNorm_def]
  have hterm : ∀ z ∈ G.neighborFinset x, Real.exp (-(dist x z ^ q)) = Real.exp (-1) :=
    fun z hz ↦ by rw [hdist x z ((G.mem_neighborFinset x z).mp hz), Real.one_rpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- Equal-distance weight compatibility: when every edge has length `1`, the neighbor walk weight
simplifies to `(1 - β) / G.degree x`. -/
theorem metricLazyWalkWeight_some_eq_of_adj_dist_one
    (hdist : ∀ u v, G.Adj u v → dist u v = 1) (β q : ℝ) {x : V} (y : G.neighborFinset x) :
    metricLazyWalkWeight G β q x (some y) = (1 - β) / (G.degree x : ℝ) := by
  have hadj : G.Adj x y.1 := (G.mem_neighborFinset x y.1).mp y.2
  have hx : 0 < G.degree x := G.card_neighborFinset_eq_degree x ▸ Finset.card_pos.mpr ⟨y.1, y.2⟩
  rw [metricLazyWalkWeight_some,
    metricLazyWalkNorm_eq_degree_mul_exp_neg_one_of_adj_dist_one G hdist q x,
    hdist x y.1 hadj, Real.one_rpow]
  field_simp [Real.exp_ne_zero (-1), Nat.cast_ne_zero.mpr hx.ne']

/-- The metric-graph $(\beta, q)$-lazy random walk measure at `x`. -/
noncomputable def metricLazyWalkMeasure [MeasurableSpace V] (β q : ℝ) (x : V) : Measure V :=
  MeasureTheory.finiteProbMeasure (metricLazyWalkSupport G x) (metricLazyWalkWeight G β q x)

/-- Definitional equation for `metricLazyWalkMeasure`. -/
theorem metricLazyWalkMeasure_def [MeasurableSpace V] (β q : ℝ) (x : V) :
    metricLazyWalkMeasure G β q x =
      MeasureTheory.finiteProbMeasure (metricLazyWalkSupport G x)
        (metricLazyWalkWeight G β q x) := by rw [metricLazyWalkMeasure]

/-- For $\beta \in [0, 1]$ and `0 < G.degree x`, `metricLazyWalkMeasure G β q x` is a probability
measure on `V`. -/
theorem isProbabilityMeasure_metricLazyWalkMeasure [MeasurableSpace V] {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x : V} (hx : 0 < G.degree x) :
    MeasureTheory.IsProbabilityMeasure (metricLazyWalkMeasure G β q x) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure _
    (isWeightVec_metricLazyWalkWeight G hβ q hx)

/-- Evaluating `metricLazyWalkMeasure G β q x` at `{x}` yields `ENNReal.ofReal β`. -/
theorem metricLazyWalkMeasure_singleton_self [MeasurableSpace V] [MeasurableSingletonClass V]
    (β q : ℝ) (x : V) : metricLazyWalkMeasure G β q x {x} = ENNReal.ofReal β := by
  classical
  rw [metricLazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.sum_option, metricLazyWalkWeight_none,
    Set.indicator_of_mem (rfl : metricLazyWalkSupport G x none ∈ ({x} : Set V)), Pi.one_apply,
    mul_one, Finset.sum_eq_zero, add_zero]
  intro y _
  have hnot : metricLazyWalkSupport G x (some y) ∉ ({x} : Set V) := fun (h : y.1 = x) ↦ by
    have hadj := (G.mem_neighborFinset x y.1).mp y.2; rw [h] at hadj; exact G.loopless.irrefl x hadj
  rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Evaluating `metricLazyWalkMeasure G β q x` at an adjacent singleton `{z}` yields
`ENNReal.ofReal ((1 - β) / metricLazyWalkNorm G q x * Real.exp (-(dist x z ^ q)))`. -/
theorem metricLazyWalkMeasure_singleton_of_adj [MeasurableSpace V] [MeasurableSingletonClass V]
    (β q : ℝ) {x z : V} (hxz : G.Adj x z) :
    metricLazyWalkMeasure G β q x {z} =
      ENNReal.ofReal ((1 - β) / metricLazyWalkNorm G q x * Real.exp (-(dist x z ^ q))) := by
  classical
  have hmem : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
  rw [metricLazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.sum_option, Set.indicator_of_notMem (fun (h : x = z) ↦ hxz.ne h), mul_zero, zero_add,
    Finset.sum_eq_single (⟨z, hmem⟩ : G.neighborFinset x)]
  · rw [Set.indicator_of_mem (rfl : metricLazyWalkSupport G x (some ⟨z, hmem⟩) ∈ ({z} : Set V)),
      Pi.one_apply, mul_one, metricLazyWalkWeight_some]
  · intro y _ hyne
    rw [Set.indicator_of_notMem (fun (h : y.1 = z) ↦ hyne (Subtype.ext h)), mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluating `metricLazyWalkMeasure G β q x` outside `{x}` and `N_G(x)` yields `0`. -/
theorem metricLazyWalkMeasure_singleton_of_ne_of_not_adj [MeasurableSpace V]
    [MeasurableSingletonClass V] (β q : ℝ) {x z : V} (hne : z ≠ x) (hnadj : ¬ G.Adj x z) :
    metricLazyWalkMeasure G β q x {z} = 0 := by
  classical
  rw [metricLazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.sum_option, Set.indicator_of_notMem (fun (h : x = z) ↦ hne h.symm), mul_zero,
    zero_add]
  exact Finset.sum_eq_zero fun y _ ↦ by
    rw [Set.indicator_of_notMem
      (fun (h : y.1 = z) ↦ hnadj (h ▸ (G.mem_neighborFinset x y.1).mp y.2)), mul_zero]

/-- At $\beta = 1$, `metricLazyWalkMeasure G 1 q x = Measure.dirac x`. -/
theorem metricLazyWalkMeasure_one_left [MeasurableSpace V] (q : ℝ) (x : V) :
    metricLazyWalkMeasure G 1 q x = Measure.dirac x := by
  rw [metricLazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_def, Fintype.sum_option,
    metricLazyWalkWeight_none, ENNReal.ofReal_one, one_smul]
  have hz : (∑ y : G.neighborFinset x, ENNReal.ofReal (metricLazyWalkWeight G 1 q x (some y)) •
      Measure.dirac (metricLazyWalkSupport G x (some y))) = 0 := Finset.sum_eq_zero fun y _ ↦ by
    rw [metricLazyWalkWeight_some, sub_self, zero_div, zero_mul, ENNReal.ofReal_zero, zero_smul]
  rw [hz, add_zero]; rfl

/-- Generalized $(\beta, q)$-lazy **Ollivier–Ricci curvature** on a metric graph `(V, G)`:
$\kappa^{\beta, q}(x, y) = 1 - W_1(m_x^{\beta, q}, m_y^{\beta, q}) / d(x, y)$. -/
noncomputable def metricGeneralizedOllivierRicci [MeasurableSpace V] (β q : ℝ) (x y : V) : ℝ :=
  metricOllivierRicci (metricLazyWalkMeasure G β q) x y

/-- Definitional equation for `metricGeneralizedOllivierRicci`. -/
theorem metricGeneralizedOllivierRicci_def [MeasurableSpace V] (β q : ℝ) (x y : V) :
    metricGeneralizedOllivierRicci G β q x y =
      metricOllivierRicci (metricLazyWalkMeasure G β q) x y := by
  rw [metricGeneralizedOllivierRicci]

private lemma finiteProbMeasure_smul_normalized {α X : Type*} [Fintype α] [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : α → X) (w : α → ℝ) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hctop : c ≠ ⊤) (hsu : MeasureTheory.finiteProbMeasure s w Set.univ = c) :
    MeasureTheory.IsWeightVec (fun i ↦ max (w i) 0 / c.toReal) ∧
      MeasureTheory.finiteProbMeasure s w =
        c • MeasureTheory.finiteProbMeasure s (fun i ↦ max (w i) 0 / c.toReal) := by
  have hM : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hcM : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hctop
  have hof : ENNReal.ofReal (∑ i : α, max (w i) 0) = ENNReal.ofReal c.toReal := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (by
      simpa [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, hcM] using hsu)
    rcases le_total 0 (w i) with hi | hi <;> simp [hi]
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.isWeightVec_iff]
    refine ⟨fun i ↦ div_nonneg (le_max_right _ _) hM.le, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq hM.ne']
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      hM.le).mp hof
  · conv_rhs => rw [← hcM]
    rw [MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← ENNReal.ofReal_mul hM.le, ENNReal.toReal_ofReal hM.le,
      mul_div_cancel₀ _ hM.ne']
    rcases le_total 0 (w i) with hi | hi <;> simp [hi]

private lemma wassersteinEDist_finiteProbMeasure_le_symm {α β X : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace X] [MeasurableSingletonClass X]
    [PseudoEMetricSpace X] (sa : α → X) (sb : β → X) {wa : α → ℝ} {wb : β → ℝ}
    (hwa : MeasureTheory.IsWeightVec wa) (hwb : MeasureTheory.IsWeightVec wb) :
    TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sb wb) (MeasureTheory.finiteProbMeasure sa wa) ≤
      TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sa wa) (MeasureTheory.finiteProbMeasure sb wb) := by
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top sa sb hwa hwb
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top sb sa (MeasureTheory.isDiscreteCoupling_symm hW)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq hle
  rw [hWeq]; refine hle.trans_eq ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [edist_comm]

private lemma wassersteinEDist_finiteProbMeasure_comm {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] [MeasurableSingletonClass X] [PseudoEMetricSpace X]
    (sx : ι → X) (wx : ι → ℝ) (sy : κ → X) (wy : κ → ℝ) :
    TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sx wx) (MeasureTheory.finiteProbMeasure sy wy) =
      TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sy wy) (MeasureTheory.finiteProbMeasure sx wx) := by
  let μ := MeasureTheory.finiteProbMeasure sx wx; let ν := MeasureTheory.finiteProbMeasure sy wy
  by_cases hmass : μ Set.univ = ν Set.univ
  · by_cases hc0 : μ Set.univ = 0
    · change TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ
      rw [Measure.measure_univ_eq_zero.mp hc0,
        Measure.measure_univ_eq_zero.mp (hmass.symm.trans hc0)]
    · have hctop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
      obtain ⟨hwx', hμeq⟩ := finiteProbMeasure_smul_normalized sx wx hc0 hctop rfl
      obtain ⟨hwy', hνeq⟩ := finiteProbMeasure_smul_normalized sy wy hc0 hctop hmass.symm
      change TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ; dsimp only [μ, ν]
      rw [hμeq, hνeq, TauCeti.wassersteinEDist_smul hc0 hctop,
        TauCeti.wassersteinEDist_smul hc0 hctop,
        le_antisymm (wassersteinEDist_finiteProbMeasure_le_symm sy sx hwy' hwx')
          (wassersteinEDist_finiteProbMeasure_le_symm sx sy hwx' hwy')]
  · have hno1 : ¬ ∃ π, TauCeti.IsCoupling π μ ν := fun ⟨π, hπ⟩ ↦ hmass <| by
      simpa [Set.univ_prod_univ] using (hπ.measure_prod_univ (s := Set.univ)
        MeasurableSet.univ).symm.trans (hπ.measure_univ_prod (t := Set.univ) MeasurableSet.univ)
    have hno2 : ¬ ∃ π, TauCeti.IsCoupling π ν μ := fun ⟨π, hπ⟩ ↦
      hno1 ⟨π.map Prod.swap, TauCeti.isCoupling_map_swap_iff.mpr hπ⟩
    change TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ
    rw [TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno1,
      TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno2]

/-- Symmetry of generalized metric-graph Ollivier–Ricci curvature when singletons are
measurable. -/
theorem metricGeneralizedOllivierRicci_comm [MeasurableSpace V] [MeasurableSingletonClass V]
    (β q : ℝ) (x y : V) :
    metricGeneralizedOllivierRicci G β q x y = metricGeneralizedOllivierRicci G β q y x := by
  rw [metricGeneralizedOllivierRicci_def, metricGeneralizedOllivierRicci_def,
    metricOllivierRicci_def, metricOllivierRicci_def, metricLazyWalkMeasure_def,
    metricLazyWalkMeasure_def, wassersteinEDist_finiteProbMeasure_comm, dist_comm]

/-- At $\beta = 1$, for distinct vertices `x ≠ y`, generalized metric-graph Ollivier–Ricci
curvature vanishes identically. -/
theorem metricGeneralizedOllivierRicci_one_left [MeasurableSpace V] [MeasurableSingletonClass V]
    (q : ℝ) {x y : V} (hxy : x ≠ y) : metricGeneralizedOllivierRicci G 1 q x y = 0 := by
  rw [metricGeneralizedOllivierRicci_def,
    show metricLazyWalkMeasure G 1 q = fun v ↦ Measure.dirac v from
      funext (metricLazyWalkMeasure_one_left G q), metricOllivierRicci_dirac hxy]

private lemma sum_metricLazyWalkWeight_mul_dist (β q : ℝ) (u : V) :
    ∑ o : Option (G.neighborFinset u),
        metricLazyWalkWeight G β q u o * dist u (metricLazyWalkSupport G u o) =
      (1 - β) / metricLazyWalkNorm G q u *
        ∑ z ∈ G.neighborFinset u, Real.exp (-(dist u z ^ q)) * dist u z := by
  rw [Fintype.sum_option, metricLazyWalkSupport_none, dist_self, mul_zero, zero_add]
  simp_rw [metricLazyWalkSupport_some, metricLazyWalkWeight_some, mul_assoc, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (G.neighborFinset u) fun z ↦ Real.exp (-(dist u z ^ q)) * dist u z

private lemma wassersteinEDist_finiteProbMeasure_le_mul_dist {ι κ X : Type*}
    [Fintype ι] [Fintype κ] [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (sx : ι → X) (sy : κ → X) {wx : ι → ℝ} {wy : κ → ℝ}
    (hwx : MeasureTheory.IsWeightVec wx) (hwy : MeasureTheory.IsWeightVec wy) :
    TauCeti.wassersteinEDist 1
        (MeasureTheory.finiteProbMeasure sx wx) (MeasureTheory.finiteProbMeasure sy wy) ≤
      ENNReal.ofReal (∑ o₁, ∑ o₂, wx o₁ * wy o₂ * dist (sx o₁) (sy o₂)) := by
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top sx sy (MeasureTheory.isDiscreteCoupling_mul hwx hwy)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle; refine hle.trans_eq ?_
  have hnn : ∀ o₁ o₂, 0 ≤ wx o₁ * wy o₂ * dist (sx o₁) (sy o₂) := fun o₁ o₂ ↦
    mul_nonneg (mul_nonneg (hwx.nonneg o₁) (hwy.nonneg o₂)) dist_nonneg
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _)]
  refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hnn o₁ _)]
  exact Finset.sum_congr rfl fun o₂ _ ↦ by
    rw [edist_dist, ← ENNReal.ofReal_mul (mul_nonneg (hwx.nonneg o₁) (hwy.nonneg o₂))]

/-- Product-coupling upper bound on `W₁(m_x^{β, q}, m_y^{β, q})` via `dist x y` and expected
step lengths. -/
theorem wassersteinEDist_metricLazyWalkMeasure_le [MeasurableSpace V]
    [MeasurableSingletonClass V] {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) :
    TauCeti.wassersteinEDist 1
        (metricLazyWalkMeasure G β q x) (metricLazyWalkMeasure G β q y) ≤
      ENNReal.ofReal (dist x y +
        (1 - β) / metricLazyWalkNorm G q x *
          ∑ z ∈ G.neighborFinset x, Real.exp (-(dist x z ^ q)) * dist x z +
        (1 - β) / metricLazyWalkNorm G q y *
          ∑ z ∈ G.neighborFinset y, Real.exp (-(dist y z ^ q)) * dist y z) := by
  let wx := metricLazyWalkWeight G β q x; let wy := metricLazyWalkWeight G β q y
  let sx := metricLazyWalkSupport G x; let sy := metricLazyWalkSupport G y
  have hwx : MeasureTheory.IsWeightVec wx := isWeightVec_metricLazyWalkWeight G hβ q hx
  have hwy : MeasureTheory.IsWeightVec wy := isWeightVec_metricLazyWalkWeight G hβ q hy
  refine (wassersteinEDist_finiteProbMeasure_le_mul_dist sx sy hwx hwy).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc ∑ o₁, ∑ o₂, wx o₁ * wy o₂ * dist (sx o₁) (sy o₂)
      ≤ ∑ o₁, ∑ o₂, ((wx o₁ * dist x (sx o₁)) * wy o₂ + (wx o₁ * wy o₂) * dist x y +
          wx o₁ * (wy o₂ * dist y (sy o₂))) :=
        Finset.sum_le_sum fun o₁ _ ↦ Finset.sum_le_sum fun o₂ _ ↦ by
          have htri : dist (sx o₁) (sy o₂) ≤ dist x (sx o₁) + dist x y + dist y (sy o₂) := by
            rw [dist_comm x]; linarith [dist_triangle (sx o₁) y (sy o₂), dist_triangle (sx o₁) x y]
          exact (mul_le_mul_of_nonneg_left htri
            (mul_nonneg (hwx.nonneg o₁) (hwy.nonneg o₂))).trans_eq (by ring)
    _ = dist x y + (1 - β) / metricLazyWalkNorm G q x *
          ∑ z ∈ G.neighborFinset x, Real.exp (-(dist x z ^ q)) * dist x z +
          (1 - β) / metricLazyWalkNorm G q y *
          ∑ z ∈ G.neighborFinset y, Real.exp (-(dist y z ^ q)) * dist y z := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : (∑ o₁, ∑ o₂, (wx o₁ * dist x (sx o₁)) * wy o₂) =
            ∑ o₁, wx o₁ * dist x (sx o₁) := by simp_rw [← Finset.mul_sum, hwy.sum_eq_one, mul_one]
        have h2 : (∑ o₁, ∑ o₂, (wx o₁ * wy o₂) * dist x y) = dist x y := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hwy.sum_eq_one, mul_one, hwx.sum_eq_one,
            one_mul]
        have h3 : (∑ o₁, ∑ o₂, wx o₁ * (wy o₂ * dist y (sy o₂))) =
            ∑ o₂, wy o₂ * dist y (sy o₂) := by
          rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hwx.sum_eq_one, one_mul]
        rw [h1, h2, h3]; dsimp only [wx, wy, sx, sy]
        rw [sum_metricLazyWalkWeight_mul_dist, sum_metricLazyWalkWeight_mul_dist]; ring

/-- Finiteness of `W₁(m_x^{β, q}, m_y^{β, q})` for positive-degree vertices and
$\beta \in [0, 1]$. -/
theorem wassersteinEDist_metricLazyWalkMeasure_ne_top [MeasurableSpace V]
    [MeasurableSingletonClass V] {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) :
    TauCeti.wassersteinEDist 1
        (metricLazyWalkMeasure G β q x) (metricLazyWalkMeasure G β q y) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (wassersteinEDist_metricLazyWalkMeasure_le G hβ q hx hy)

/-- Guarded metric-graph curvature bounds for `x ≠ y` of positive degree and $\beta \in [0, 1]$:
`-(r_x + r_y) / dist x y ≤ metricGeneralizedOllivierRicci G β q x y ≤ 1`. -/
theorem metricGeneralizedOllivierRicci_bounds [MeasurableSpace V] [MeasurableSingletonClass V]
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x y : V} (hx : 0 < G.degree x)
    (hy : 0 < G.degree y) (hxy : x ≠ y) :
    -(((1 - β) / metricLazyWalkNorm G q x *
          ∑ z ∈ G.neighborFinset x, Real.exp (-(dist x z ^ q)) * dist x z) +
        ((1 - β) / metricLazyWalkNorm G q y *
          ∑ z ∈ G.neighborFinset y, Real.exp (-(dist y z ^ q)) * dist y z)) / dist x y ≤
      metricGeneralizedOllivierRicci G β q x y ∧
    metricGeneralizedOllivierRicci G β q x y ≤ 1 := by
  have hnn : ∀ u, 0 < G.degree u → 0 ≤ (1 - β) / metricLazyWalkNorm G q u *
      ∑ z ∈ G.neighborFinset u, Real.exp (-(dist u z ^ q)) * dist u z := fun u hu ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr hβ.2) (metricLazyWalkNorm_pos G q hu).le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le dist_nonneg)
  have hge := metricOllivierRicci_ge_of_wassersteinEDist_le hxy
    (add_nonneg (add_nonneg dist_nonneg (hnn x hx)) (hnn y hy))
    (wassersteinEDist_metricLazyWalkMeasure_le G hβ q hx hy)
  refine ⟨le_trans ?_ hge, metricOllivierRicci_le_one (metricLazyWalkMeasure G β q) hxy⟩
  apply le_of_eq; field_simp [(dist_pos.mpr hxy).ne']; ring

/-- Corollary: when all neighbor distances at `x` and `y` are at most `R`,
`-2 * R / dist x y ≤ metricGeneralizedOllivierRicci G β q x y ≤ 1`. -/
theorem metricGeneralizedOllivierRicci_bounds_of_dist_le [MeasurableSpace V]
    [MeasurableSingletonClass V] {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (q : ℝ) {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) (hxy : x ≠ y) {R : ℝ}
    (hxR : ∀ z, G.Adj x z → dist x z ≤ R) (hyR : ∀ z, G.Adj y z → dist y z ≤ R) :
    -2 * R / dist x y ≤ metricGeneralizedOllivierRicci G β q x y ∧
      metricGeneralizedOllivierRicci G β q x y ≤ 1 := by
  have hR_nn : 0 ≤ R := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree x ▸ hx)
    exact dist_nonneg.trans (hxR z ((G.mem_neighborFinset x z).mp hz))
  have hstep : ∀ u, 0 < G.degree u → (∀ z, G.Adj u z → dist u z ≤ R) →
      (1 - β) / metricLazyWalkNorm G q u *
        ∑ z ∈ G.neighborFinset u, Real.exp (-(dist u z ^ q)) * dist u z ≤ R := fun u hu huR ↦ by
    have hnorm := metricLazyWalkNorm_pos G q hu
    have hsum : (∑ z ∈ G.neighborFinset u, Real.exp (-(dist u z ^ q)) * dist u z) ≤
        metricLazyWalkNorm G q u * R :=
      (Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left
        (huR z ((G.mem_neighborFinset u z).mp hz)) (Real.exp_pos _).le).trans_eq
        (by rw [← Finset.sum_mul, metricLazyWalkNorm_def])
    calc (1 - β) / metricLazyWalkNorm G q u *
          ∑ z ∈ G.neighborFinset u, Real.exp (-(dist u z ^ q)) * dist u z
        ≤ (1 - β) / metricLazyWalkNorm G q u * (metricLazyWalkNorm G q u * R) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg (sub_nonneg.mpr hβ.2) hnorm.le)
      _ = (1 - β) * R := by field_simp [hnorm.ne']
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right (by linarith [hβ.1]) hR_nn
      _ = R := one_mul R
  obtain ⟨hlow, hhigh⟩ := metricGeneralizedOllivierRicci_bounds G hβ q hx hy hxy
  refine ⟨le_trans ?_ hlow, hhigh⟩
  calc -2 * R / dist x y = -(R + R) / dist x y := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (neg_le_neg (add_le_add (hstep x hx hxR)
        (hstep y hy hyR))) dist_nonneg

end MetricGraphWalk

/-! ### 3. Non-Unit Metric Witness Showing Genuine $q$-Dependence (Section 2.2) -/

section NonUnitMetricWitness

/-- Three-point real metric subspace `{0, 1, 3} ⊆ ℝ` with non-unit edge lengths `1` and `2`. -/
def witnessMetricSpace : Set ℝ := {(0 : ℝ), 1, 3}

/-- Definitional equation for `witnessMetricSpace`. -/
theorem witnessMetricSpace_def : witnessMetricSpace = {(0 : ℝ), 1, 3} := by
  rw [witnessMetricSpace]

/-- Basepoint `0` in `witnessMetricSpace`. -/
def witnessV0 : witnessMetricSpace := ⟨0, by simp [witnessMetricSpace_def]⟩

/-- Real coordinate of `witnessV0`. -/
@[simp, grind =] theorem witnessV0_coe : (witnessV0 : ℝ) = 0 := by rw [witnessV0]

/-- Central vertex `1` in `witnessMetricSpace`. -/
def witnessV1 : witnessMetricSpace := ⟨1, by simp [witnessMetricSpace_def]⟩

/-- Real coordinate of `witnessV1`. -/
@[simp, grind =] theorem witnessV1_coe : (witnessV1 : ℝ) = 1 := by rw [witnessV1]

/-- Far vertex `3` in `witnessMetricSpace`. -/
def witnessV3 : witnessMetricSpace := ⟨3, by simp [witnessMetricSpace_def]⟩

/-- Real coordinate of `witnessV3`. -/
@[simp, grind =] theorem witnessV3_coe : (witnessV3 : ℝ) = 3 := by rw [witnessV3]

/-- Path graph `v₀ — v₁ — v₃` on `witnessMetricSpace`. -/
def witnessMetricGraph : SimpleGraph witnessMetricSpace :=
  SimpleGraph.fromRel fun a b ↦ (a = witnessV0 ∧ b = witnessV1) ∨ (a = witnessV1 ∧ b = witnessV3)

/-- Definitional equation for `witnessMetricGraph`. -/
theorem witnessMetricGraph_def :
    witnessMetricGraph =
      SimpleGraph.fromRel fun a b : witnessMetricSpace ↦
        (a = witnessV0 ∧ b = witnessV1) ∨ (a = witnessV1 ∧ b = witnessV3) := by
  rw [witnessMetricGraph]

/-- Local finiteness of `witnessMetricGraph` on `witnessMetricSpace`. -/
noncomputable instance instLocallyFiniteWitnessMetricGraph : witnessMetricGraph.LocallyFinite :=
  fun _ ↦ by
    classical
    have hfin : Finite witnessMetricSpace := by
      rw [witnessMetricSpace_def]
      exact (((Set.finite_singleton (3 : ℝ)).insert 1).insert 0).to_subtype
    exact Fintype.ofFinite _

private lemma witnessV_ne :
    witnessV0 ≠ witnessV1 ∧ witnessV1 ≠ witnessV3 ∧ witnessV0 ≠ witnessV3 :=
  ⟨by simp [Subtype.ext_iff], by simp [Subtype.ext_iff], by simp [Subtype.ext_iff]⟩

private lemma witnessMetricSpace_eq_cases (v : witnessMetricSpace) :
    v = witnessV0 ∨ v = witnessV1 ∨ v = witnessV3 := by
  have hv : (v : ℝ) ∈ ({(0 : ℝ), 1, 3} : Set ℝ) := witnessMetricSpace_def ▸ v.2
  rcases hv with h | h | h <;> [left; (right; left); (right; right)] <;> exact Subtype.ext h

private lemma witness_adj_v0_iff (z : witnessMetricSpace) :
    witnessMetricGraph.Adj witnessV0 z ↔ z = witnessV1 := by
  rw [witnessMetricGraph_def, SimpleGraph.fromRel_adj]
  rcases witnessMetricSpace_eq_cases z with rfl | rfl | rfl <;>
    simp [witnessV_ne.1, witnessV_ne.2.1, witnessV_ne.2.2, eq_comm]

private lemma witness_adj_v1_iff (z : witnessMetricSpace) :
    witnessMetricGraph.Adj witnessV1 z ↔ z = witnessV0 ∨ z = witnessV3 := by
  rw [witnessMetricGraph_def, SimpleGraph.fromRel_adj]
  rcases witnessMetricSpace_eq_cases z with rfl | rfl | rfl <;>
    simp [witnessV_ne.1, witnessV_ne.2.1, witnessV_ne.2.2, eq_comm]

private lemma witness_neighborFinset_v0 :
    witnessMetricGraph.neighborFinset witnessV0 = {witnessV1} := by
  ext z; rw [SimpleGraph.mem_neighborFinset, witness_adj_v0_iff, Finset.mem_singleton]

private lemma witness_neighborFinset_v1 :
    witnessMetricGraph.neighborFinset witnessV1 = {witnessV0, witnessV3} := by
  ext z
  rw [SimpleGraph.mem_neighborFinset, witness_adj_v1_iff, Finset.mem_insert, Finset.mem_singleton]

private lemma witness_dist_vals :
    dist witnessV0 witnessV1 = 1 ∧ dist witnessV1 witnessV0 = 1 ∧ dist witnessV1 witnessV3 = 2 := by
  simp only [Subtype.dist_eq, witnessV0_coe, witnessV1_coe, witnessV3_coe, Real.dist_eq]; norm_num

private lemma witness_metricLazyWalkNorm_v1 (q : ℝ) :
    metricLazyWalkNorm witnessMetricGraph q witnessV1 = Real.exp (-1) + Real.exp (-(2 ^ q)) := by
  rw [metricLazyWalkNorm_def, witness_neighborFinset_v1, Finset.sum_pair witnessV_ne.2.2,
    witness_dist_vals.2.1, witness_dist_vals.2.2, Real.one_rpow]

private lemma witness_metricLazyWalkMeasure_v0 (q : ℝ) :
    metricLazyWalkMeasure witnessMetricGraph 0 q witnessV0 = Measure.dirac witnessV1 := by
  have hmem : witnessV1 ∈ witnessMetricGraph.neighborFinset witnessV0 :=
    (witnessMetricGraph.mem_neighborFinset _ _).mpr ((witness_adj_v0_iff _).mpr rfl)
  rw [metricLazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_def, Fintype.sum_option,
    metricLazyWalkWeight_none, ENNReal.ofReal_zero, zero_smul, zero_add,
    Finset.sum_eq_single (⟨witnessV1, hmem⟩ : witnessMetricGraph.neighborFinset witnessV0)]
  · rw [metricLazyWalkWeight_some, metricLazyWalkSupport_some, sub_zero, metricLazyWalkNorm_def]
    dsimp only; rw [witness_neighborFinset_v0, Finset.sum_singleton, witness_dist_vals.1,
      Real.one_rpow, div_mul_cancel₀ _ (Real.exp_ne_zero _), ENNReal.ofReal_one, one_smul]
  · intro y _ hyne; exact absurd (Subtype.ext ((witness_adj_v0_iff y.1).mp
      ((witnessMetricGraph.mem_neighborFinset witnessV0 y.1).mp y.2))) hyne
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma witness_expected_cost_coupling (q : ℝ) :
    TauCeti.wassersteinEDist 1 (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV0)
        (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1) =
      ENNReal.ofReal ((Real.exp (-1) + 2 * Real.exp (-(2 ^ q))) /
        (Real.exp (-1) + Real.exp (-(2 ^ q)))) := by
  have hdeg0 : 0 < witnessMetricGraph.degree witnessV0 := by
    rw [← witnessMetricGraph.card_neighborFinset_eq_degree, witness_neighborFinset_v0,
      Finset.card_singleton]; exact Nat.one_pos
  have hdeg1 : 0 < witnessMetricGraph.degree witnessV1 := by
    rw [← witnessMetricGraph.card_neighborFinset_eq_degree, witness_neighborFinset_v1,
      Finset.card_pair witnessV_ne.2.2]; norm_num
  let w0 := metricLazyWalkWeight witnessMetricGraph 0 q witnessV0
  let w1 := metricLazyWalkWeight witnessMetricGraph 0 q witnessV1
  let s0 := metricLazyWalkSupport witnessMetricGraph witnessV0
  let s1 := metricLazyWalkSupport witnessMetricGraph witnessV1
  have hw0 : MeasureTheory.IsWeightVec w0 :=
    isWeightVec_metricLazyWalkWeight witnessMetricGraph ⟨le_rfl, zero_le_one⟩ q hdeg0
  have hw1 : MeasureTheory.IsWeightVec w1 :=
    isWeightVec_metricLazyWalkWeight witnessMetricGraph ⟨le_rfl, zero_le_one⟩ q hdeg1
  let Z := Real.exp (-1) + Real.exp (-(2 ^ q))
  have hZpos : 0 < Z := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hupper : TauCeti.wassersteinEDist 1 (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV0)
      (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1) ≤
      ENNReal.ofReal ((Real.exp (-1) + 2 * Real.exp (-(2 ^ q))) / Z) := by
    refine (wassersteinEDist_finiteProbMeasure_le_mul_dist s0 s1 hw0 hw1).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hterm : ∀ o₁ o₂, w0 o₁ * w1 o₂ * dist (s0 o₁) (s1 o₂) =
        w0 o₁ * (w1 o₂ * dist witnessV1 (s1 o₂)) := fun o₁ o₂ ↦ by
      cases o₁ with
      | none => rw [show w0 none = 0 from rfl, zero_mul, zero_mul, zero_mul]
      | some y => rw [show s0 (some y) = y.1 from rfl, (witness_adj_v0_iff y.1).mp
          ((witnessMetricGraph.mem_neighborFinset witnessV0 y.1).mp y.2)]; ring
    rw [Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦ hterm o₁ o₂,
      Finset.sum_comm (s := Finset.univ)]
    simp_rw [← Finset.sum_mul, hw0.sum_eq_one, one_mul]; dsimp only [w1, s1]
    rw [sum_metricLazyWalkWeight_mul_dist, witness_neighborFinset_v1,
      Finset.sum_pair witnessV_ne.2.2, witness_metricLazyWalkNorm_v1, witness_dist_vals.2.1,
      witness_dist_vals.2.2, Real.one_rpow, sub_zero]
    field_simp [hZpos.ne']; ring
  have hlower : ENNReal.ofReal ((Real.exp (-1) + 2 * Real.exp (-(2 ^ q))) / Z) ≤
      TauCeti.wassersteinEDist 1 (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV0)
        (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1) := by
    let f : witnessMetricSpace → ℝ := fun z ↦ dist witnessV1 z
    have hint1 : Integrable f (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1) :=
      MeasureTheory.integrable_finiteProbMeasure _ _ _
    have hint0 : Integrable f (metricLazyWalkMeasure witnessMetricGraph 0 q witnessV0) := by
      rw [witness_metricLazyWalkMeasure_v0]; exact integrable_dirac eNorm_lt_top
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (LipschitzWith.dist_right witnessV1) hint1 hint0
    have hi0 : ∫ z, f z ∂metricLazyWalkMeasure witnessMetricGraph 0 q witnessV0 = 0 := by
      rw [witness_metricLazyWalkMeasure_v0, integral_dirac]; exact dist_self _
    have hm0 : witnessV0 ∈ witnessMetricGraph.neighborFinset witnessV1 :=
      (witnessMetricGraph.mem_neighborFinset _ _).mpr ((witness_adj_v1_iff _).mpr (Or.inl rfl))
    have hm3 : witnessV3 ∈ witnessMetricGraph.neighborFinset witnessV1 :=
      (witnessMetricGraph.mem_neighborFinset _ _).mpr ((witness_adj_v1_iff _).mpr (Or.inr rfl))
    have huniv : (Finset.univ : Finset (witnessMetricGraph.neighborFinset witnessV1)) =
        {⟨witnessV0, hm0⟩, ⟨witnessV3, hm3⟩} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (witness_adj_v1_iff y.1).mp ((witnessMetricGraph.mem_neighborFinset _ _).mp y.2)
        with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
    have hi1 : ∫ z, f z ∂metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1 =
        (Real.exp (-1) + 2 * Real.exp (-(2 ^ q))) / Z := by
      rw [metricLazyWalkMeasure_def, MeasureTheory.integral_finiteProbMeasure _ hw1.nonneg,
        Fintype.sum_option]; dsimp only [w1, s1]
      rw [metricLazyWalkWeight_none, zero_smul, zero_add, huniv,
        Finset.sum_pair (fun h ↦ witnessV_ne.2.2 (congrArg Subtype.val h))]
      simp only [metricLazyWalkWeight_some, metricLazyWalkSupport_some, sub_zero,
        witness_metricLazyWalkNorm_v1, f, witness_dist_vals.2.1, witness_dist_vals.2.2,
        Real.one_rpow, smul_eq_mul]
      field_simp [hZpos.ne']; ring
    rw [hi1, hi0, sub_zero] at hkr
    exact (wassersteinEDist_finiteProbMeasure_comm s1 w1 s0 w0).symm ▸ hkr
  exact le_antisymm hupper hlower

/-- Genuine $q$-dependence witness on `witnessMetricSpace = {0, 1, 3}` with edges `{v₀, v₁}`
(length `1`) and `{v₁, v₃}` (length `2`), evaluating Dirac curvature, `m_{v₁}^{0, q}({v₀})`, and
`κ^{0, q}(v₀, v₁)` for every `q : ℝ`, and separating `q = 1` from `q = 2`. -/
theorem witness_metricLazyWalk_q_dependent :
    dist witnessV0 witnessV1 = 1 ∧ dist witnessV1 witnessV3 = 2 ∧
    metricOllivierRicci Measure.dirac witnessV0 witnessV1 = 0 ∧
    (∀ q : ℝ, metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1 {witnessV0} =
      ENNReal.ofReal (Real.exp (-1) / (Real.exp (-1) + Real.exp (-(2 ^ q))))) ∧
    (∀ q : ℝ, metricGeneralizedOllivierRicci witnessMetricGraph 0 q witnessV0 witnessV1 =
      -(Real.exp (-(2 ^ q)) / (Real.exp (-1) + Real.exp (-(2 ^ q))))) ∧
    metricLazyWalkMeasure witnessMetricGraph 0 1 witnessV1 ≠
      metricLazyWalkMeasure witnessMetricGraph 0 2 witnessV1 ∧
    metricGeneralizedOllivierRicci witnessMetricGraph 0 1 witnessV0 witnessV1 <
      metricGeneralizedOllivierRicci witnessMetricGraph 0 2 witnessV0 witnessV1 := by
  have hadj10 : witnessMetricGraph.Adj witnessV1 witnessV0 :=
    (witness_adj_v1_iff _).mpr (Or.inl rfl)
  have hmeas : ∀ q : ℝ, metricLazyWalkMeasure witnessMetricGraph 0 q witnessV1 {witnessV0} =
      ENNReal.ofReal (Real.exp (-1) / (Real.exp (-1) + Real.exp (-(2 ^ q)))) := fun q ↦ by
    rw [metricLazyWalkMeasure_singleton_of_adj witnessMetricGraph 0 q hadj10,
      witness_metricLazyWalkNorm_v1, witness_dist_vals.2.1, Real.one_rpow, sub_zero,
      one_div, inv_mul_eq_div]
  have hcurv : ∀ q : ℝ, metricGeneralizedOllivierRicci witnessMetricGraph 0 q witnessV0 witnessV1 =
      -(Real.exp (-(2 ^ q)) / (Real.exp (-1) + Real.exp (-(2 ^ q)))) := fun q ↦ by
    have hZ : 0 < Real.exp (-1) + Real.exp (-(2 ^ q)) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hnum : 0 ≤ (Real.exp (-1) + 2 * Real.exp (-(2 ^ q))) /
        (Real.exp (-1) + Real.exp (-(2 ^ q))) := by positivity
    rw [metricGeneralizedOllivierRicci_def, metricOllivierRicci_def,
      witness_expected_cost_coupling q, ENNReal.toReal_ofReal hnum, witness_dist_vals.1, div_one]
    field_simp [hZ.ne']; ring
  have h1 : 0 < Real.exp (-1) + Real.exp (-(2 ^ (1 : ℝ))) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h2 : 0 < Real.exp (-1) + Real.exp (-(2 ^ (2 : ℝ))) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hmne : metricLazyWalkMeasure witnessMetricGraph 0 1 witnessV1 ≠
      metricLazyWalkMeasure witnessMetricGraph 0 2 witnessV1 := fun heq ↦ by
    have hs := congrArg (fun μ : Measure witnessMetricSpace ↦ μ {witnessV0}) heq
    rw [hmeas 1, hmeas 2] at hs
    have hlt_exp : Real.exp (-(2 ^ (2 : ℝ))) < Real.exp (-(2 ^ (1 : ℝ))) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hlt : Real.exp (-1) / (Real.exp (-1) + Real.exp (-(2 ^ (1 : ℝ)))) <
        Real.exp (-1) / (Real.exp (-1) + Real.exp (-(2 ^ (2 : ℝ)))) :=
      div_lt_div_of_pos_left (Real.exp_pos _) h2 (by linarith)
    linarith [(ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Real.exp_pos _).le h1.le)
      (div_nonneg (Real.exp_pos _).le h2.le)).mp hs]
  have hclt : metricGeneralizedOllivierRicci witnessMetricGraph 0 1 witnessV0 witnessV1 <
      metricGeneralizedOllivierRicci witnessMetricGraph 0 2 witnessV0 witnessV1 := by
    rw [hcurv 1, hcurv 2, neg_lt_neg_iff, div_lt_div_iff₀ h2 h1]
    rw [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_add,
      mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hlt53 : Real.exp (-4 + -1) < Real.exp (-2 + -1) := Real.exp_lt_exp.mpr (by norm_num)
    have heq6 : Real.exp ((-4 : ℝ) + -2) = Real.exp (-2 + -4) := by ring_nf
    linarith
  exact ⟨witness_dist_vals.1, witness_dist_vals.2.2, metricOllivierRicci_dirac witnessV_ne.1,
    hmeas, hcurv, hmne, hclt⟩

end NonUnitMetricWitness

end Papers.arxiv_2609_38988
