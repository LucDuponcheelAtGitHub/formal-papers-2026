module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Sphere.Covering
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.Support

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Common Supporting Directions, Core Definitions, and Elementary Regimes

This module formalizes the foundational pair-counting and measure functionals, support-function
and directional-width infrastructure, the common supporting-direction geodesic-ball lemma, and
the elementary `ε ≥ 1 / 10` and `d = 1` regimes of the main weighted antipode–neighbor inequality
from Samuel Korsky's *Sharp Antipode-Neighbor Bounds in Every Dimension* (`arXiv:2610.14037`).

## Main declarations

- `neighborCount`, `antipodeCount`, `neighborMeasure`, `antipodeMeasure`, `countingMeasure`:
  ordered `ε`-neighbor and `(1 - ε)`-antipode counts on finite point sets, product-measure
  functionals on `EuclideanSpace ℝ (Fin d)`, and finite Dirac sums, together with finiteness,
  support compactness, measure–count bridges, and scaling identities.
- `supportFun`, `directionalWidth`, `supportingCap`: homogeneous support function, directional
  width, and supporting-direction cap on the unit sphere, together with attainment bounds,
  homogeneity, comparison to `ConvexBody.innerSupportFun`, and the diameter bound
  `directionalWidth_le_diam`.
- `supportDeficit_add_eq_directionalWidth`, `supportDeficit_add_le_diam_sub_cos`,
  `angle_ball_subset_supportingCap_inter_neg`: the common supporting-direction lemma showing that
  near-diameter pairs share a geodesic ball of supporting directions.
- `weighted_antipode_neighbor_of_one_tenth_le`, `weighted_antipode_neighbor_dim_one`: elementary
  proofs of the weighted antipode–neighbor estimate in the large-scale regime `1 / 10 ≤ ε < 1`
  and in dimension `d = 1`.

## Source correspondence

Formalizes material from `Antipodes_3.tex` (`arXiv:2610.14037`):
- Section 1 (ordered counts, measure functionals, and counting measure bridge): `neighborCount`,
  `antipodeCount`, `neighborMeasure`, `antipodeMeasure`, `countingMeasure`,
  `neighborMeasure_countingMeasure`, `antipodeMeasure_countingMeasure`.
- Section 5 (supporting directions, width, Lemma `\label{lem:common-directions}`, and the
  `1 / 10 ≤ ε < 1` and `d = 1` cases of Theorem `\label{thm:weighted}`): `supportFun`,
  `directionalWidth`, `supportingCap`, `directionalWidth_le_diam`,
  `supportDeficit_add_eq_directionalWidth`, `supportDeficit_add_le_diam_sub_cos`,
  `angle_ball_subset_supportingCap_inter_neg`, `weighted_antipode_neighbor_of_one_tenth_le`,
  `weighted_antipode_neighbor_dim_one`.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_14037

/-! ### Ordered Pair Counts, Product-Measure Functionals, and Counting Measures -/

section PairCountsAndMeasures

/-- Ordered `ε`-neighbor count $\mathcal{N}_\varepsilon(P)$ of a finite set
$P \subset \mathbb{R}^d$, counting pairs $(x, y) \in P^2$ with $\mathrm{dist}(x, y) \le \varepsilon$
including the diagonal. -/
noncomputable def neighborCount {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) : ℕ :=
  let := Classical.propDecidable
  ((P ×ˢ P).filter fun q ↦ dist q.1 q.2 ≤ ε).card

/-- Definitional unfolding of `neighborCount`. -/
theorem neighborCount_def {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    neighborCount P ε =
      @Finset.card _ (@Finset.filter _ (fun q ↦ dist q.1 q.2 ≤ ε)
        (fun _ ↦ Classical.propDecidable _) (P ×ˢ P)) :=
  (rfl)

/-- Membership and cardinality characterization for `neighborCount`. -/
@[simp, grind =]
theorem neighborCount_eq_card {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    [DecidablePred (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dist q.1 q.2 ≤ ε)] :
    neighborCount P ε = ((P ×ˢ P).filter fun q ↦ dist q.1 q.2 ≤ ε).card := by
  classical
  dsimp only [neighborCount]
  congr 1
  ext q
  simp

/-- Ordered `(1 - ε)`-antipode count $\mathcal{A}_\varepsilon(P)$ of a finite set
$P \subset \mathbb{R}^d$, counting pairs $(x, y) \in P^2$ with
$1 - \varepsilon \le \mathrm{dist}(x, y)$. -/
noncomputable def antipodeCount {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) : ℕ :=
  let := Classical.propDecidable
  ((P ×ˢ P).filter fun q ↦ 1 - ε ≤ dist q.1 q.2).card

/-- Definitional unfolding of `antipodeCount`. -/
theorem antipodeCount_def {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    antipodeCount P ε =
      @Finset.card _ (@Finset.filter _ (fun q ↦ 1 - ε ≤ dist q.1 q.2)
        (fun _ ↦ Classical.propDecidable _) (P ×ˢ P)) :=
  (rfl)

/-- Membership and cardinality characterization for `antipodeCount`. -/
@[simp, grind =]
theorem antipodeCount_eq_card {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    [DecidablePred (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      1 - ε ≤ dist q.1 q.2)] :
    antipodeCount P ε = ((P ×ˢ P).filter fun q ↦ 1 - ε ≤ dist q.1 q.2).card := by
  classical
  dsimp only [antipodeCount]
  congr 1
  ext q
  simp

/-- Ordered `ε`-neighbor measure $\mathcal{N}_\varepsilon(\mu) = (\mu \times \mu)\{(x, y) \mid
\mathrm{dist}(x, y) \le \varepsilon\}$ of a measure $\mu$ on $\mathbb{R}^d$. -/
noncomputable def neighborMeasure {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) : ℝ :=
  (μ.prod μ).real {q | dist q.1 q.2 ≤ ε}

/-- Definitional unfolding of `neighborMeasure`. -/
theorem neighborMeasure_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    neighborMeasure μ ε = (μ.prod μ).real {q | dist q.1 q.2 ≤ ε} :=
  (rfl)

/-- Ordered `(1 - ε)`-antipode measure $\mathcal{A}_\varepsilon(\mu) = (\mu \times \mu)\{(x, y)
\mid 1 - \varepsilon \le \mathrm{dist}(x, y)\}$ of a measure $\mu$ on $\mathbb{R}^d$. -/
noncomputable def antipodeMeasure {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) : ℝ :=
  (μ.prod μ).real {q | 1 - ε ≤ dist q.1 q.2}

/-- Definitional unfolding of `antipodeMeasure`. -/
theorem antipodeMeasure_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    antipodeMeasure μ ε = (μ.prod μ).real {q | 1 - ε ≤ dist q.1 q.2} :=
  (rfl)

/-- Counting measure $\mu_P = \sum_{x \in P} \delta_x$ associated to a finite subset
$P \subset \mathbb{R}^d$. -/
noncomputable def countingMeasure {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ x ∈ P, Measure.dirac x

/-- Definitional unfolding of `countingMeasure`. -/
theorem countingMeasure_def {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    countingMeasure P = ∑ x ∈ P, Measure.dirac x :=
  (rfl)

private lemma countingMeasure_apply {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    countingMeasure P s = ∑ x ∈ P, Measure.dirac x s := by
  classical
  rw [countingMeasure_def]
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The counting measure `countingMeasure P` of a finite point set is a finite measure. -/
instance isFiniteMeasure_countingMeasure {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasure (countingMeasure P) := by
  refine ⟨?_⟩
  rw [countingMeasure_apply]
  exact ENNReal.sum_lt_top.mpr fun x _ ↦ by simp

/-- The topological support of `countingMeasure P` equals `(P : Set (EuclideanSpace ℝ (Fin d)))`. -/
@[simp, grind =]
theorem support_countingMeasure {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (countingMeasure P).support = (P : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [countingMeasure_def]
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdirac : (Measure.dirac a).support = ({a} : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
      constructor
      · intro hx
        by_contra hxa
        have hopen : IsOpen ({a}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
          isClosed_singleton.isOpen_compl
        have hpos := hx ({a}ᶜ) (hopen.mem_nhds hxa)
        simp at hpos
      · rintro rfl U hU
        simp [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    rw [Finset.sum_insert ha, Measure.support_add, hdirac, ih, Finset.coe_insert,
      Set.insert_eq]

/-- The topological support of `countingMeasure P` is compact. -/
theorem isCompact_support_countingMeasure {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    IsCompact (countingMeasure P).support := by
  rw [support_countingMeasure]
  exact P.finite_toSet.isCompact

private lemma prod_countingMeasure_apply {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    ((countingMeasure P).prod (countingMeasure P)) S =
      ∑ q ∈ P ×ˢ P, Measure.dirac q S := by
  classical
  rw [countingMeasure_def]
  have hprod : ∀ Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin d)),
      (∑ x ∈ Q₁, Measure.dirac x).prod (∑ y ∈ Q₂, Measure.dirac y) =
        ∑ q ∈ Q₁ ×ˢ Q₂, Measure.dirac q := by
    intro Q₁ Q₂
    induction Q₁ using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hdirac_sum : (Measure.dirac a).prod (∑ y ∈ Q₂, Measure.dirac y) =
          ∑ y ∈ Q₂, Measure.dirac (a, y) := by
        clear ih
        induction Q₂ using Finset.induction_on with
        | empty => simp
        | insert b t hb ih2 =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb, Measure.prod_add,
            Measure.dirac_prod_dirac, ih2]
      have hnot : Disjoint ({a} ×ˢ Q₂) (s ×ˢ Q₂) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_product, Finset.mem_singleton] at hq1 hq2
        exact ha (hq1.1 ▸ hq2.1)
      rw [Finset.sum_insert ha, Measure.add_prod, hdirac_sum, ih, Finset.insert_eq,
        Finset.union_product, Finset.sum_union hnot]
      congr 1
      have hinj : Function.Injective (fun y : EuclideanSpace ℝ (Fin d) ↦ (a, y)) :=
        fun _ _ h ↦ (Prod.ext_iff.mp h).2
      have hmap : ({a} ×ˢ Q₂ : Finset _) = Q₂.image (fun y ↦ (a, y)) := by
        ext q
        simp [eq_comm]
      rw [hmap, Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  rw [hprod]
  induction (P ×ˢ P) using Finset.induction_on with
  | empty => simp
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq, add_apply, ih]

private lemma measureReal_prod_countingMeasure {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    ((countingMeasure P).prod (countingMeasure P)).real S =
      ((let := Classical.propDecidable; (P ×ˢ P).filter fun q ↦ q ∈ S).card : ℝ) := by
  classical
  rw [measureReal_def, prod_countingMeasure_apply P]
  have hterm : ∀ q ∈ P ×ˢ P, Measure.dirac q S = if q ∈ S then (1 : ℝ≥0∞) else 0 := by
    intro q _
    rw [Measure.dirac_apply' q hS, Set.indicator_apply]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_boole]

/-- For the counting measure $\mu_P$,
$\mathcal{N}_\varepsilon(\mu_P) = \mathcal{N}_\varepsilon(P)$. -/
@[simp, grind =]
theorem neighborMeasure_countingMeasure {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) :
    neighborMeasure (countingMeasure P) ε = (neighborCount P ε : ℝ) := by
  classical
  have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist q.1 q.2 ≤ ε} :=
    (isClosed_le continuous_dist continuous_const).measurableSet
  rw [neighborMeasure_def, measureReal_prod_countingMeasure P hS, neighborCount_eq_card]
  rfl

/-- For the counting measure $\mu_P$,
$\mathcal{A}_\varepsilon(\mu_P) = \mathcal{A}_\varepsilon(P)$. -/
@[simp, grind =]
theorem antipodeMeasure_countingMeasure {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) :
    antipodeMeasure (countingMeasure P) ε = (antipodeCount P ε : ℝ) := by
  classical
  have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      1 - ε ≤ dist q.1 q.2} :=
    (isClosed_le continuous_const continuous_dist).measurableSet
  rw [antipodeMeasure_def, measureReal_prod_countingMeasure P hS, antipodeCount_eq_card]
  rfl

private lemma measureReal_prod_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (c : ℝ≥0∞) (s : Set (α × α)) :
    ((c • μ).prod (c • μ)).real s = c.toReal ^ 2 * (μ.prod μ).real s := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, measureReal_def,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, measureReal_def]
  ring

/-- Quadratic homogeneity of $\mathcal{N}_\varepsilon$ under scaling $\mu$ by an
`ℝ≥0∞`-scalar. -/
theorem neighborMeasure_smul {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {c : ℝ≥0∞} (ε : ℝ) :
    neighborMeasure (c • μ) ε = c.toReal ^ 2 * neighborMeasure μ ε :=
  measureReal_prod_smul μ c _

/-- Quadratic homogeneity of $\mathcal{N}_\varepsilon$ under scaling $\mu$ by a nonnegative real
constant. -/
theorem neighborMeasure_smul_of_nonneg {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [SFinite μ] {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    neighborMeasure (ENNReal.ofReal c • μ) ε = c ^ 2 * neighborMeasure μ ε := by
  rw [neighborMeasure_smul, ENNReal.toReal_ofReal hc]

/-- Quadratic homogeneity of $\mathcal{A}_\varepsilon$ under scaling $\mu$ by an
`ℝ≥0∞`-scalar. -/
theorem antipodeMeasure_smul {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {c : ℝ≥0∞} (ε : ℝ) :
    antipodeMeasure (c • μ) ε = c.toReal ^ 2 * antipodeMeasure μ ε :=
  measureReal_prod_smul μ c _

/-- Quadratic homogeneity of $\mathcal{A}_\varepsilon$ under scaling $\mu$ by a nonnegative real
constant. -/
theorem antipodeMeasure_smul_of_nonneg {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [SFinite μ] {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) :
    antipodeMeasure (ENNReal.ofReal c • μ) ε = c ^ 2 * antipodeMeasure μ ε := by
  rw [antipodeMeasure_smul, ENNReal.toReal_ofReal hc]

end PairCountsAndMeasures

/-! ### Support Functions, Directional Width, and Supporting Caps -/

section SupportAndWidth

/-- Homogeneous support function $H_K(q) = \sup_{y \in K} \langle y, q \rangle$ of a set
$K \subseteq \mathbb{R}^d$ at direction vector $q \in \mathbb{R}^d$. -/
noncomputable def supportFun {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun y ↦ ⟪y, q⟫) '' K)

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) :
    supportFun K q = sSup ((fun y ↦ ⟪y, q⟫) '' K) :=
  (rfl)

/-- Directional width $w_K(u) = H_K(u) + H_K(-u)$ of a set $K \subseteq \mathbb{R}^d$ in
direction $u \in \mathbb{R}^d$. -/
noncomputable def directionalWidth {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  supportFun K u + supportFun K (-u)

/-- Definitional unfolding of `directionalWidth`. -/
theorem directionalWidth_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    directionalWidth K u = supportFun K u + supportFun K (-u) :=
  (rfl)

/-- Supporting-direction cap $\Omega_K(z, \tau) = \{u \in S^{d-1} \mid h_K(u) - \langle z, u
\rangle \le \tau\}$ on the Euclidean unit sphere. -/
def supportingCap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u | supportFun K (u : EuclideanSpace ℝ (Fin d)) -
      ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫ ≤ τ}

/-- Definitional unfolding of `supportingCap`. -/
theorem supportingCap_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    supportingCap K z τ =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        supportFun K (u : EuclideanSpace ℝ (Fin d)) -
          ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫ ≤ τ} :=
  (rfl)

/-- Membership criterion for `supportingCap`. -/
@[simp, grind =]
theorem mem_supportingCap {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ supportingCap K z τ ↔
      supportFun K (u : EuclideanSpace ℝ (Fin d)) -
        ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫ ≤ τ :=
  Iff.rfl

/-- Every point $z \in K$ of a compact set $K \subseteq \mathbb{R}^d$ satisfies
$\langle z, q \rangle \le H_K(q)$. -/
theorem inner_le_supportFun {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ K) (q : EuclideanSpace ℝ (Fin d)) :
    ⟪z, q⟫ ≤ supportFun K q := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, q⟫ :=
    continuous_id.inner continuous_const
  exact le_csSup (hK.image hcont).bddAbove ⟨z, hz, rfl⟩

/-- When $K$ is compact, convex, and nonempty, `supportFun K q` equals
`ConvexBody.innerSupportFun` of the corresponding convex body. -/
theorem supportFun_nonempty_eq_convexBody_innerSupportFun {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_ne : K.Nonempty) (q : EuclideanSpace ℝ (Fin d)) :
    supportFun K q =
      (⟨K, hK_conv, hK_cpt, hK_ne⟩ : ConvexBody (EuclideanSpace ℝ (Fin d))).innerSupportFun q := by
  rw [supportFun_def, ConvexBody.innerSupportFun_def]
  rfl

/-- Positive homogeneity of `supportFun` on compact sets: $H_K(c q) = c \, H_K(q)$ for
$c \ge 0$. -/
theorem supportFun_smul_of_nonneg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (q : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    supportFun K (c • q) = c * supportFun K q := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [supportFun_def]
  · rcases hc.eq_or_lt with rfl | hc_pos
    · obtain ⟨y₀, hy₀⟩ := hKne
      have himg : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, (0 : ℝ) • q⟫) '' K = {(0 : ℝ)} := by
        ext r
        simp only [zero_smul, inner_zero_right, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨y₀, hy₀, hr.symm⟩⟩
      rw [supportFun_def, himg, csSup_singleton, zero_mul]
    · have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, q⟫ :=
        continuous_id.inner continuous_const
      have hbdd : BddAbove ((fun y ↦ ⟪y, q⟫) '' K) := (hK.image hcont).bddAbove
      have hcont_c : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, c • q⟫ :=
        continuous_id.inner continuous_const
      have hbdd_c : BddAbove ((fun y ↦ ⟪y, c • q⟫) '' K) := (hK.image hcont_c).bddAbove
      refine le_antisymm ?_ ?_
      · refine csSup_le (hKne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        dsimp only
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨y, hy, rfl⟩) hc_pos.le
      · rw [← le_inv_mul_iff₀ hc_pos]
        refine csSup_le (hKne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        dsimp only
        rw [le_inv_mul_iff₀ hc_pos, ← real_inner_smul_right]
        exact le_csSup hbdd_c ⟨y, hy, rfl⟩

/-- Directional width along any unit vector is at most the metric diameter:
$w_K(u) \le \mathrm{diam}(K)$ for nonempty compact convex $K \subseteq \mathbb{R}^d$. -/
theorem directionalWidth_le_diam {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    directionalWidth K (u : EuclideanSpace ℝ (Fin d)) ≤ Metric.diam K := by
  let KB : ConvexBody (EuclideanSpace ℝ (Fin d)) := ⟨K, hK_conv, hK_cpt, hK_ne⟩
  let uE : EuclideanSpace ℝ (Fin d) := u
  have hu_norm : ‖uE‖ = 1 := norm_eq_of_mem_sphere u
  obtain ⟨x, hx, hxu⟩ := KB.exists_mem_inner_eq_innerSupportFun uE
  obtain ⟨y, hy, hyu⟩ := KB.exists_mem_inner_eq_innerSupportFun (-uE)
  have hx_eq : ⟪x, uE⟫ = supportFun K uE := by
    rwa [← supportFun_nonempty_eq_convexBody_innerSupportFun hK_conv hK_cpt hK_ne] at hxu
  have hy_eq : ⟪y, -uE⟫ = supportFun K (-uE) := by
    rwa [← supportFun_nonempty_eq_convexBody_innerSupportFun hK_conv hK_cpt hK_ne] at hyu
  rw [directionalWidth_def, ← hx_eq, ← hy_eq, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
  calc
    ⟪x - y, uE⟫ ≤ |⟪x - y, uE⟫| := le_abs_self _
    _ ≤ ‖x - y‖ * ‖uE‖ := abs_real_inner_le_norm (x - y) uE
    _ = dist x y := by rw [hu_norm, mul_one, dist_eq_norm]
    _ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK_cpt.isBounded hx hy

end SupportAndWidth

/-! ### Common Supporting-Direction Lemma (`lem:common-directions`) -/

section CommonDirections

/-- Exact cancellation identity relating the sum of support deficits at $z$ and $w$ along $u$ to
the directional width $w_B(u)$ and the cosine of the angle between $u$ and
$v = (z - w)/\|z - w\|$. -/
theorem supportDeficit_add_eq_directionalWidth {d : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d))) {z w : EuclideanSpace ℝ (Fin d)}
    (hr : 0 < dist z w) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (supportFun B (u : EuclideanSpace ℝ (Fin d)) - ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫) +
        (supportFun B (-(u : EuclideanSpace ℝ (Fin d))) +
          ⟪w, (u : EuclideanSpace ℝ (Fin d))⟫) =
      directionalWidth B (u : EuclideanSpace ℝ (Fin d)) -
        dist z w * Real.cos
          (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
            ((dist z w)⁻¹ • (z - w))) := by
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
  have hv_norm : ‖(dist z w)⁻¹ • (z - w)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm,
      inv_mul_cancel₀ hr.ne']
  have hcos :
      ⟪(u : EuclideanSpace ℝ (Fin d)), (dist z w)⁻¹ • (z - w)⟫ =
        Real.cos (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
          ((dist z w)⁻¹ • (z - w))) :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu_norm hv_norm
  have hinner :
      dist z w * ⟪(u : EuclideanSpace ℝ (Fin d)), (dist z w)⁻¹ • (z - w)⟫ =
        ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫ - ⟪w, (u : EuclideanSpace ℝ (Fin d))⟫ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, real_inner_comm,
      inner_sub_left]
  rw [directionalWidth_def, ← hcos, hinner]
  ring

/-- Upper bound on the sum of support deficits at $z \in B$ and $w \in \mathbb{R}^d$ in terms of
$\Delta - |z - w| \cos \angle(u, v)$, where $\mathrm{diam}(B) \le \Delta$. -/
theorem supportDeficit_add_le_diam_sub_cos {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBcpt : IsCompact B) (hBconv : Convex ℝ B)
    {Δ : ℝ} (hdiam : Metric.diam B ≤ Δ) {z w : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ B) (hr : 0 < dist z w)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (supportFun B (u : EuclideanSpace ℝ (Fin d)) - ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫) +
        (supportFun B (-(u : EuclideanSpace ℝ (Fin d))) +
          ⟪w, (u : EuclideanSpace ℝ (Fin d))⟫) ≤
      Δ - dist z w * Real.cos
        (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
          ((dist z w)⁻¹ • (z - w))) := by
  rw [supportDeficit_add_eq_directionalWidth B hr u]
  exact sub_le_sub_right ((directionalWidth_le_diam hBcpt hBconv ⟨z, hz⟩ u).trans hdiam) _

/-- Common geodesic ball of supporting directions: for $z, w \in B$ with $\mathrm{diam}(B) \le
\Delta$, $r = \mathrm{dist}(z, w) > 0$, $\Delta - r \le \kappa$, and
$\kappa + \Delta \rho^2 / 2 \le \tau$, every unit vector $u \in S^{d-1}$ with
$\angle(u, (z - w)/r) \le \rho$ belongs to $\Omega_B(z, \tau) \cap (-\Omega_B(w, \tau))$. -/
theorem angle_ball_subset_supportingCap_inter_neg {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBcpt : IsCompact B) (hBconv : Convex ℝ B)
    {Δ : ℝ} (hdiam : Metric.diam B ≤ Δ) {z w : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ B) (hw : w ∈ B) (hr : 0 < dist z w) {κ ρ τ : ℝ}
    (hκ : Δ - dist z w ≤ κ) (hτ : κ + Δ * ρ ^ 2 / 2 ≤ τ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
      ((dist z w)⁻¹ • (z - w)) ≤ ρ) :
    u ∈ supportingCap B z τ ∧ (-u) ∈ supportingCap B w τ := by
  let θ : ℝ :=
    InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d)) ((dist z w)⁻¹ • (z - w))
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hcos : 1 - Real.cos θ ≤ ρ ^ 2 / 2 := by
    have htrig : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have hsq : θ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hθ0 hu 2
    linarith
  have hr_le : dist z w ≤ Δ := (Metric.dist_le_diam_of_mem hBcpt.isBounded hz hw).trans hdiam
  have hsum_le :
      (supportFun B (u : EuclideanSpace ℝ (Fin d)) - ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫) +
        (supportFun B (-(u : EuclideanSpace ℝ (Fin d))) +
          ⟪w, (u : EuclideanSpace ℝ (Fin d))⟫) ≤ τ := by
    calc
      (supportFun B (u : EuclideanSpace ℝ (Fin d)) - ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫) +
          (supportFun B (-(u : EuclideanSpace ℝ (Fin d))) +
            ⟪w, (u : EuclideanSpace ℝ (Fin d))⟫)
          ≤ Δ - dist z w * Real.cos θ :=
            supportDeficit_add_le_diam_sub_cos hBcpt hBconv hdiam hz hr u
      _ = (Δ - dist z w) + dist z w * (1 - Real.cos θ) := by ring
      _ ≤ κ + Δ * (ρ ^ 2 / 2) := by
            refine add_le_add hκ ?_
            exact mul_le_mul hr_le hcos (sub_nonneg.mpr (Real.cos_le_one θ))
              (hr.le.trans hr_le)
      _ = κ + Δ * ρ ^ 2 / 2 := by ring
      _ ≤ τ := hτ
  have hz_nonneg :
      0 ≤ supportFun B (u : EuclideanSpace ℝ (Fin d)) - ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫ :=
    sub_nonneg.mpr (inner_le_supportFun hBcpt hz _)
  have hw_nonneg :
      0 ≤ supportFun B (-(u : EuclideanSpace ℝ (Fin d))) +
        ⟪w, (u : EuclideanSpace ℝ (Fin d))⟫ := by
    have hle := inner_le_supportFun hBcpt hw (-(u : EuclideanSpace ℝ (Fin d)))
    rw [inner_neg_right] at hle
    linarith
  rw [mem_supportingCap, mem_supportingCap, coe_neg_sphere, inner_neg_right, sub_neg_eq_add]
  exact ⟨by linarith, by linarith⟩

end CommonDirections

/-! ### Elementary Regimes of the Weighted Bound: `ε ≥ 1 / 10` and `d = 1` -/

section ElementaryRegimes

private noncomputable def gridCellIndex (K : ℕ) (hK : 0 < K) (x₀ : ℝ) (t : ℝ) : Fin K :=
  ⟨min ⌊(K : ℝ) * (t - x₀ + 1) / 2⌋₊ (K - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hK zero_lt_one)⟩

private lemma gridCellIndex_bounds {K : ℕ} (hK : 0 < K) {x₀ t : ℝ}
    (ht₁ : x₀ - 1 ≤ t) (ht₂ : t ≤ x₀ + 1) :
    ((gridCellIndex K hK x₀ t : ℕ) : ℝ) ≤ (K : ℝ) * (t - x₀ + 1) / 2 ∧
      (K : ℝ) * (t - x₀ + 1) / 2 ≤ ((gridCellIndex K hK x₀ t : ℕ) : ℝ) + 1 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hu_nonneg : 0 ≤ (K : ℝ) * (t - x₀ + 1) / 2 := by
    positivity [show 0 ≤ t - x₀ + 1 by linarith]
  have hu_le : (K : ℝ) * (t - x₀ + 1) / 2 ≤ K := by nlinarith
  dsimp only [gridCellIndex]
  rcases le_or_gt ⌊(K : ℝ) * (t - x₀ + 1) / 2⌋₊ (K - 1) with hle | hlt
  · rw [min_eq_left hle]
    exact ⟨Nat.floor_le hu_nonneg, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right hlt.le]
    have hK_le : K ≤ ⌊(K : ℝ) * (t - x₀ + 1) / 2⌋₊ := by omega
    have hK_le_u : (K : ℝ) ≤ (K : ℝ) * (t - x₀ + 1) / 2 :=
      (Nat.cast_le (α := ℝ).2 hK_le).trans (Nat.floor_le hu_nonneg)
    have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ K := Nat.cast_le.2 (Nat.sub_le K 1)
    have hKm1_add : ((K - 1 : ℕ) : ℝ) + 1 = K := by exact_mod_cast Nat.sub_add_cancel hK
    exact ⟨hKm1_le.trans hK_le_u, hKm1_add.symm ▸ hu_le⟩

private lemma abs_sub_le_of_gridCellIndex_eq {K : ℕ} (hK : 0 < K) {x₀ s t : ℝ}
    (hs₁ : x₀ - 1 ≤ s) (hs₂ : s ≤ x₀ + 1) (ht₁ : x₀ - 1 ≤ t) (ht₂ : t ≤ x₀ + 1)
    (heq : gridCellIndex K hK x₀ s = gridCellIndex K hK x₀ t) :
    |s - t| ≤ 2 / (K : ℝ) := by
  have hs := gridCellIndex_bounds hK hs₁ hs₂
  have ht := gridCellIndex_bounds hK ht₁ ht₂
  rw [heq] at hs
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hdiff : |(K : ℝ) * (s - t) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hscaled : (K : ℝ) / 2 * |s - t| ≤ 1 := by
    rwa [show (K : ℝ) * (s - t) / 2 = (K : ℝ) / 2 * (s - t) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) / 2)] at hdiff
  calc
    |s - t| = (2 / (K : ℝ)) * ((K : ℝ) / 2 * |s - t|) := by field_simp
    _ ≤ (2 / (K : ℝ)) * 1 := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = 2 / (K : ℝ) := mul_one _

private lemma measurable_gridCellIndex (K : ℕ) (hK : 0 < K) (x₀ : ℝ) :
    Measurable (gridCellIndex K hK x₀) := by
  refine measurable_to_countable fun t ↦ ?_
  have hfloor : Measurable fun s : ℝ ↦ ⌊(K : ℝ) * (s - x₀ + 1) / 2⌋₊ :=
    Measurable.nat_floor
      ((((measurable_id.sub_const x₀).add_const 1).const_mul (K : ℝ)).div_const 2)
  have hmin : Measurable fun s : ℝ ↦ min ⌊(K : ℝ) * (s - x₀ + 1) / 2⌋₊ (K - 1) :=
    hfloor.min measurable_const
  have hpre : gridCellIndex K hK x₀ ⁻¹' ({gridCellIndex K hK x₀ t} : Set (Fin K)) =
      (fun s : ℝ ↦ min ⌊(K : ℝ) * (s - x₀ + 1) / 2⌋₊ (K - 1)) ⁻¹'
        ({(gridCellIndex K hK x₀ t : ℕ)} : Set ℕ) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, gridCellIndex]
    exact Fin.ext_iff
  rw [hpre]
  exact hmin (measurableSet_singleton _)

private noncomputable def boxGridCell {d : ℕ} (K : ℕ) (hK : 0 < K)
    (x₀ x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin K :=
  fun i ↦ gridCellIndex K hK (x₀ i) (x i)

private lemma measurable_boxGridCell {d : ℕ} (K : ℕ) (hK : 0 < K)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (boxGridCell K hK x₀) :=
  Measurable.of_eval fun i ↦
    (measurable_gridCellIndex K hK (x₀ i)).comp (EuclideanSpace.proj i).continuous.measurable

private lemma dist_le_of_boxGridCell_eq {d : ℕ} {K : ℕ} (hK : 0 < K)
    {x₀ x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall x₀ 1)
    (hy : y ∈ Metric.closedBall x₀ 1)
    (hxy : boxGridCell K hK x₀ x = boxGridCell K hK x₀ y) :
    dist x y ≤ 2 * √(d : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hcoord : ∀ i : Fin d, |x i - y i| ≤ 2 / (K : ℝ) := fun i ↦ by
    have hx_norm : ‖x - x₀‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hy_norm : ‖y - x₀‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hxi : |x i - x₀ i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (x - x₀) i).trans hx_norm
    have hyi : |y i - x₀ i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (y - x₀) i).trans hy_norm
    rw [abs_le] at hxi hyi
    exact abs_sub_le_of_gridCellIndex_eq hK (by linarith) (by linarith)
      (by linarith) (by linarith) (congr_fun hxy i)
  have hsq : dist x y ^ 2 ≤ (d : ℝ) * (2 / (K : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      ∑ i : Fin d, dist (x i) (y i) ^ 2
          = ∑ i : Fin d, (x i - y i) ^ 2 := by simp [Real.dist_eq, sq_abs]
      _ ≤ ∑ _i : Fin d, (2 / (K : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (2 / (K : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrhs_eq : (2 * √(d : ℝ) / (K : ℝ)) ^ 2 = (d : ℝ) * (2 / (K : ℝ)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_pow]
    ring
  rw [← hrhs_eq] at hsq
  exact (sq_le_sq₀ dist_nonneg (by positivity)).1 hsq

/-- Large-scale weighted antipode-neighbor bound (`1 / 10 ≤ ε < 1`): in every dimension `d ≥ 1`,
there exists a constant `c > 0` depending only on `d` such that every compactly supported
probability measure `μ` on `ℝ^d` with `diam (supp μ) ≤ 1` and every `1 / 10 ≤ ε < 1` satisfy
`c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤ neighborMeasure μ ε`. -/
theorem weighted_antipode_neighbor_of_one_tenth_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ c > (0 : ℝ), ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      IsCompact μ.support → Metric.diam μ.support ≤ 1 →
      ∀ {ε : ℝ}, 1 / 10 ≤ ε → ε < 1 →
      c * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε ≤ neighborMeasure μ ε := by
  let K : ℕ := Nat.ceil (20 * √(d : ℝ)) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let M : ℕ := K ^ d
  have hM_pos : 0 < M := pow_pos hK_pos d
  refine ⟨(M : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hM_pos), ?_⟩
  intro μ _ hsupp_cpt hdiam ε hε_low hε_high
  have hsupp_ne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  have hsupp_ball : μ.support ⊆ Metric.closedBall x₀ 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall]
    exact (Metric.dist_le_diam_of_mem hsupp_cpt.isBounded hx hx₀).trans hdiam
  let cell : EuclideanSpace ℝ (Fin d) → (Fin d → Fin K) := boxGridCell K hK_pos x₀
  have hcell_meas : Measurable cell := measurable_boxGridCell K hK_pos x₀
  let part : (Fin d → Fin K) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun idx ↦ μ.support ∩ cell ⁻¹' {idx}
  have hpart_meas : ∀ idx, MeasurableSet (part idx) := fun idx ↦
    Measure.isClosed_support.measurableSet.inter (hcell_meas (measurableSet_singleton idx))
  have hpart_disj : Pairwise (Disjoint on part) := fun idx₁ idx₂ hne ↦ by
    dsimp only [onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hpart_union : (⋃ idx, part idx) = μ.support := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, part]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨cell x, hx, rfl⟩⟩
  have hsum_mass : (∑ idx : Fin d → Fin K, μ.real (part idx)) = 1 := by
    have hmeas_union : μ (⋃ idx, part idx) = ∑' idx, μ (part idx) :=
      measure_iUnion hpart_disj hpart_meas
    rw [hpart_union, tsum_fintype] at hmeas_union
    have hsupp_one : μ μ.support = 1 := by
      have hcompl : μ μ.supportᶜ = 0 := Measure.measure_compl_support
      have hadd := measure_add_measure_compl
        (Measure.isClosed_support (μ := μ)).measurableSet (μ := μ)
      rw [measure_univ, hcompl, add_zero] at hadd
      exact hadd
    have hreal : (∑ idx : Fin d → Fin K, μ (part idx)).toReal = (1 : ℝ≥0∞).toReal := by
      rw [← hmeas_union, hsupp_one]
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), ENNReal.toReal_one] at hreal
    exact hreal
  have hcs : (1 : ℝ) ≤ (M : ℝ) * ∑ idx : Fin d → Fin K, μ.real (part idx) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun idx ↦ μ.real (part idx))
    rw [hsum_mass, one_pow, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at hsq
    exact hsq
  have hM_le : (M : ℝ)⁻¹ ≤ ∑ idx : Fin d → Fin K, μ.real (part idx) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hM_pos), mul_comm]
    exact hcs
  have hcell_diam : ∀ idx, part idx ×ˢ part idx ⊆ {q | dist q.1 q.2 ≤ ε} := by
    intro idx q hq
    have hq1 : q.1 ∈ Metric.closedBall x₀ 1 := hsupp_ball hq.1.1
    have hq2 : q.2 ∈ Metric.closedBall x₀ 1 := hsupp_ball hq.2.1
    have hcell_eq : cell q.1 = cell q.2 := hq.1.2.trans hq.2.2.symm
    have hdist_le := dist_le_of_boxGridCell_eq hK_pos hq1 hq2 hcell_eq
    have hK_ge : 20 * √(d : ℝ) < (K : ℝ) := by
      have hceil : 20 * √(d : ℝ) ≤ (Nat.ceil (20 * √(d : ℝ)) : ℝ) := Nat.le_ceil _
      have hcast : (K : ℝ) = (Nat.ceil (20 * √(d : ℝ)) : ℝ) + 1 := by
        dsimp only [K]; push_cast; rfl
      linarith
    have h20 : 2 * √(d : ℝ) / (K : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hK_pos) (by norm_num : (0 : ℝ) < 10)]
      linarith
    exact hdist_le.trans (h20.trans hε_low)
  have hdisj_prod : Pairwise (Disjoint on fun idx ↦ part idx ×ˢ part idx) := by
    intro idx₁ idx₂ hne
    dsimp only [onFun]
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    exact hne (hq₁.1.2.symm.trans hq₂.1.2)
  have hneighbor_ge : (M : ℝ)⁻¹ ≤ neighborMeasure μ ε := by
    calc
      (M : ℝ)⁻¹ ≤ ∑ idx : Fin d → Fin K, μ.real (part idx) ^ 2 := hM_le
      _ = ∑ idx : Fin d → Fin K, (μ.prod μ).real (part idx ×ˢ part idx) := by
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            rw [measureReal_prod_prod, sq]
      _ = (μ.prod μ).real (⋃ idx, part idx ×ˢ part idx) := by
            rw [measureReal_iUnion_fintype hdisj_prod
              fun idx ↦ (hpart_meas idx).prod (hpart_meas idx)]
      _ ≤ (μ.prod μ).real {q | dist q.1 q.2 ≤ ε} := by
            refine measureReal_mono (Set.iUnion_subset fun idx ↦ hcell_diam idx)
              (measure_ne_top _ _)
      _ = neighborMeasure μ ε := rfl
  have hantipode_le : antipodeMeasure μ ε ≤ 1 := by
    rw [antipodeMeasure_def]
    calc
      (μ.prod μ).real {q | 1 - ε ≤ dist q.1 q.2} ≤ (μ.prod μ).real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      _ = 1 := by rw [← Set.univ_prod_univ, measureReal_prod_prod, probReal_univ, one_mul]
  have hrpow_le : ε ^ (((d : ℝ) - 1) / 2) ≤ 1 := by
    have hexp : 0 ≤ ((d : ℝ) - 1) / 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact Real.rpow_le_one (by linarith) hε_high.le hexp
  have hantipode_nonneg : 0 ≤ antipodeMeasure μ ε := measureReal_nonneg
  calc
    (M : ℝ)⁻¹ * ε ^ (((d : ℝ) - 1) / 2) * antipodeMeasure μ ε
        ≤ (M : ℝ)⁻¹ * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
            hantipode_le hantipode_nonneg (by positivity)
    _ = (M : ℝ)⁻¹ := by ring
    _ ≤ neighborMeasure μ ε := hneighbor_ge

/-- One-dimensional weighted antipode-neighbor bound (`d = 1`): for every compactly supported
probability measure `μ` on `ℝ^1` with `diam (supp μ) ≤ 1` and every `ε : ℝ`,
`(1 / 2 : ℝ) * antipodeMeasure μ ε ≤ neighborMeasure μ ε`. -/
theorem weighted_antipode_neighbor_dim_one :
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ],
      IsCompact μ.support → Metric.diam μ.support ≤ 1 →
      ∀ (ε : ℝ),
      (1 / 2 : ℝ) * antipodeMeasure μ ε ≤ neighborMeasure μ ε := by
  intro μ _ hsupp_cpt hdiam ε
  have hsupp_ne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  let coord : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hcoord_cont : Continuous coord := (EuclideanSpace.proj (0 : Fin 1)).continuous
  let S : Set ℝ := coord '' μ.support
  have hS_cpt : IsCompact S := hsupp_cpt.image hcoord_cont
  have hS_ne : S.Nonempty := hsupp_ne.image coord
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_cpt.isClosed.csInf_mem hS_ne hS_cpt.bddBelow
  have hb_mem : b ∈ S := hS_cpt.isClosed.csSup_mem hS_ne hS_cpt.bddAbove
  obtain ⟨xa, hxa_supp, hxa⟩ := ha_mem
  obtain ⟨xb, hxb_supp, hxb⟩ := hb_mem
  have hab_bounds : ∀ x ∈ μ.support, a ≤ x 0 ∧ x 0 ≤ b := fun x hx ↦
    ⟨csInf_le hS_cpt.bddBelow ⟨x, hx, rfl⟩, le_csSup hS_cpt.bddAbove ⟨x, hx, rfl⟩⟩
  have hdist_fin1 : ∀ x y : EuclideanSpace ℝ (Fin 1), dist x y = |x 0 - y 0| := by
    intro x y
    rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton, Real.dist_eq,
      Real.sqrt_sq_eq_abs]
    simp
  have hba_le : b - a ≤ 1 := by
    have hdist_le : dist xb xa ≤ 1 :=
      (Metric.dist_le_diam_of_mem hsupp_cpt.isBounded hxb_supp hxa_supp).trans hdiam
    have hxa0 : xa 0 = a := hxa
    have hxb0 : xb 0 = b := hxb
    have hab : a ≤ b := (hab_bounds xb hxb_supp).1.trans (le_of_eq hxb0)
    rw [hdist_fin1, hxb0, hxa0, abs_of_nonneg (sub_nonneg.mpr hab)] at hdist_le
    exact hdist_le
  let L : Set (EuclideanSpace ℝ (Fin 1)) := μ.support ∩ {x | x 0 ≤ a + ε}
  let R : Set (EuclideanSpace ℝ (Fin 1)) := μ.support ∩ {x | b - ε ≤ x 0}
  have hsupp_prod_compl : (μ.prod μ) (μ.support ×ˢ μ.support)ᶜ = 0 :=
    Measure.measure_prod_compl_eq_zero Measure.measure_compl_support Measure.measure_compl_support
  have hA_eq :
      antipodeMeasure μ ε =
        (μ.prod μ).real ((μ.support ×ˢ μ.support) ∩ {q | 1 - ε ≤ dist q.1 q.2}) := by
    rw [antipodeMeasure_def]
    refine measureReal_congr ?_
    filter_upwards [ae_iff.mpr hsupp_prod_compl] with q hq
    exact ⟨fun h ↦ ⟨hq, h⟩, fun h ↦ h.2⟩
  have hA_sub :
      (μ.support ×ˢ μ.support) ∩ {q | 1 - ε ≤ dist q.1 q.2} ⊆ (L ×ˢ R) ∪ (R ×ˢ L) := by
    intro q ⟨⟨hq1, hq2⟩, hqdist⟩
    rw [Set.mem_ofPred_eq, hdist_fin1] at hqdist
    have hq1_b := hab_bounds q.1 hq1
    have hq2_b := hab_bounds q.2 hq2
    rcases le_total (q.1 0) (q.2 0) with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub] at hqdist
      have h1L : q.1 0 ≤ a + ε := by linarith [hq2_b.2, hba_le]
      have h2R : b - ε ≤ q.2 0 := by linarith [hq1_b.1, hba_le]
      exact Or.inl ⟨⟨hq1, h1L⟩, ⟨hq2, h2R⟩⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)] at hqdist
      have h1R : b - ε ≤ q.1 0 := by linarith [hq2_b.1, hba_le]
      have h2L : q.2 0 ≤ a + ε := by linarith [hq1_b.2, hba_le]
      exact Or.inr ⟨⟨hq1, h1R⟩, ⟨hq2, h2L⟩⟩
  let l : ℝ := μ.real L
  let r : ℝ := μ.real R
  have hA_le : antipodeMeasure μ ε ≤ 2 * l * r := by
    rw [hA_eq]
    calc
      (μ.prod μ).real ((μ.support ×ˢ μ.support) ∩ {q | 1 - ε ≤ dist q.1 q.2})
          ≤ (μ.prod μ).real ((L ×ˢ R) ∪ (R ×ˢ L)) :=
            measureReal_mono hA_sub (measure_ne_top _ _)
      _ ≤ (μ.prod μ).real (L ×ˢ R) + (μ.prod μ).real (R ×ˢ L) :=
            measureReal_union_le _ _
      _ = l * r + r * l := by rw [measureReal_prod_prod, measureReal_prod_prod]
      _ = 2 * l * r := by ring
  have hL_sub : L ×ˢ L ⊆ {q | dist q.1 q.2 ≤ ε} := by
    intro q ⟨hq1, hq2⟩
    rw [Set.mem_ofPred_eq, hdist_fin1]
    have h1 := hab_bounds q.1 hq1.1
    have h2 := hab_bounds q.2 hq2.1
    have hq1_r : q.1 0 ≤ a + ε := hq1.2
    have hq2_r : q.2 0 ≤ a + ε := hq2.2
    rw [abs_le]
    constructor <;> linarith
  have hR_sub : R ×ˢ R ⊆ {q | dist q.1 q.2 ≤ ε} := by
    intro q ⟨hq1, hq2⟩
    rw [Set.mem_ofPred_eq, hdist_fin1]
    have h1 := hab_bounds q.1 hq1.1
    have h2 := hab_bounds q.2 hq2.1
    have hq1_l : b - ε ≤ q.1 0 := hq1.2
    have hq2_l : b - ε ≤ q.2 0 := hq2.2
    rw [abs_le]
    constructor <;> linarith
  have hN_ge_l : l ^ 2 ≤ neighborMeasure μ ε := by
    rw [sq, ← measureReal_prod_prod, neighborMeasure_def]
    exact measureReal_mono hL_sub (measure_ne_top _ _)
  have hN_ge_r : r ^ 2 ≤ neighborMeasure μ ε := by
    rw [sq, ← measureReal_prod_prod, neighborMeasure_def]
    exact measureReal_mono hR_sub (measure_ne_top _ _)
  have hlr_le : l * r ≤ max (l ^ 2) (r ^ 2) := by
    rcases le_total l r with hlr | hrl
    · have h1 : l * r ≤ r ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hlr measureReal_nonneg
      exact h1.trans (le_max_right _ _)
    · have h1 : l * r ≤ l ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hrl measureReal_nonneg
      exact h1.trans (le_max_left _ _)
  have hmax_le : max (l ^ 2) (r ^ 2) ≤ neighborMeasure μ ε := max_le hN_ge_l hN_ge_r
  linarith

end ElementaryRegimes

end Papers.arxiv_2610_14037
