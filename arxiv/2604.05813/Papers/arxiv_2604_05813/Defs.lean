module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Topology.MetricSpace.Urysohn.Uniqueness
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Tactic.Linarith

/-!
# Universal and Ultrahomogeneous Retractions on the Urysohn Space: Definitions and Topologies

This module formalizes the foundational definitions, retraction triples, Katětov-type one-point
extension properties, and function-space topologies for $1$-Lipschitz retractions on the Urysohn
universal metric space $\mathbb{U}$ (`Metric.CompleteUrysohn`), under standard Lean axioms.

## Main declarations

- `IsLipschitzRetraction`, `retractDist`, `range_eq_fixedPoints_of_retraction`,
  `isClosed_range_of_continuous_retraction`: $1$-Lipschitz retractions $R : X \to X$, closedness
  and fixed-point characterization of retracts, and $D_R(x) = \mathrm{dist}(x, R[X])$.
- `IsRetractionTriple`, `IsUnconstrainedRetractionTriple`, `IsRationalTriple`, `MetricFun`:
  metric retraction triples $((A, d), r, p)$, rational triples, and explicit distance-function
  packaging `MetricFun` for multi-metric amalgamation arguments.
- `IsUniversalRetraction`, `IsUltrahomogeneousRetraction`: universality and ultrahomogeneity of
  $1$-Lipschitz retractions on `Metric.CompleteUrysohn`, with universe-polymorphic elimination
  `IsUniversalRetraction.exists_isometry`.
- `HasOnePointRetractionExt`, `HasApproxRatRetractionExt`: the exact one-point retraction extension
  property $(\mathrm{UR})$ and its rational approximate counterpart $(\mathrm{UR}^\star)$.
- `LipschitzRetraction`, `UniversalRetractionSet`, `FixedRetractSet`, `UniversalFixedRetractSet`,
  `UniversalFixedRetractSubtypeSet`, `UniversalRetractFamily`: $\mathcal{R}(\mathbb{U})$,
  $\mathcal{U}(\mathbb{U})$, fixed-retract slices $\mathcal{R}(\mathbb{U}, F)$ and
  $\mathcal{U}(\mathbb{U}, F)$, and the universal retract family $T$.
- `pointwiseTopology`, `pointwiseRetractTopology`, `uniformTopology`, `subspaceTopology`,
  `basicPointwiseNhds`, `basicRetractNhds`, `basicUniformNhds`: the topologies $\tau_p$,
  $\tau_{pr}$, $\tau_u$ on $\mathcal{R}(\mathbb{U})$ and basic neighborhoods
  $\mathcal{O}(U)_{X,\varepsilon}$, $W(U)_{X,\varepsilon}$, $V(U)_\varepsilon$.

## Source correspondence

`main.tex` (`arXiv:2604.05813v1`):
- Definition 1.1 (lines 435–438): `IsUniversalRetraction`.
- Definition 1.2 (lines 441–458): `IsUltrahomogeneousRetraction`.
- Prose definitions (lines 460–462): `IsRetractionTriple`, `IsUnconstrainedRetractionTriple`,
  `IsRationalTriple`, `retractDist`.
- Condition `(UR)` (lines 465–469, 1128–1129): `HasOnePointRetractionExt`.
- Condition `(UR*)` (lines 471–479, 793–799, 1130–1132):
  `HasApproxRatRetractionExt`.
- Section 1 & Section 4 spaces and topologies (lines 521–537, 1359–1394, 1560):
  `LipschitzRetraction`, `UniversalRetractionSet`, `FixedRetractSet`, `UniversalFixedRetractSet`,
  `UniversalFixedRetractSubtypeSet`, `UniversalRetractFamily`, `pointwiseTopology`,
  `pointwiseRetractTopology`, `uniformTopology`, `subspaceTopology`, `basicPointwiseNhds`,
  `basicRetractNhds`, `basicUniformNhds`.

## Formalization notes

In the prose definition of a retraction triple $((A, d), r, p)$ on line 460 of
`arXiv:2604.05813v1`, Doucha's necessary realizability condition $d(x, r(x)) \le 2 p(x)$ (from
M. Doucha, *Universal and homogeneous structures on the Urysohn and Gurarii spaces*, Israel J.
Math. **218** (2017), no. 1, 299–330) is omitted; without this bound, condition `(UR)` fails for
every $1$-Lipschitz retraction on $\mathbb{U}$. `IsRetractionTriple` includes
`dist x (r x) ≤ 2 * p x`, while `IsUnconstrainedRetractionTriple` records the literal
three-condition prose formulation for the counterexample in
`Papers/arxiv_2604_05813/Equivalences.lean`.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

/-! ### 1-Lipschitz Retractions and Distance to the Retract -/

/-- A self-map `R : X → X` on a pseudometric space is a **$1$-Lipschitz retraction** if `R` is
$1$-Lipschitz and idempotent (`R (R x) = R x` for all `x`). -/
@[expose] def IsLipschitzRetraction {X : Type*} [PseudoMetricSpace X] (R : X → X) : Prop :=
  LipschitzWith 1 R ∧ ∀ x, R (R x) = R x

lemma isLipschitzRetraction_def {X : Type*} [PseudoMetricSpace X] (R : X → X) :
    IsLipschitzRetraction R = (LipschitzWith 1 R ∧ ∀ x, R (R x) = R x) := rfl

@[simp, grind =]
lemma isLipschitzRetraction_iff {X : Type*} [PseudoMetricSpace X] {R : X → X} :
    IsLipschitzRetraction R ↔ LipschitzWith 1 R ∧ ∀ x, R (R x) = R x := Iff.rfl

lemma IsLipschitzRetraction.lipschitz {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : IsLipschitzRetraction R) : LipschitzWith 1 R := hR.1

lemma IsLipschitzRetraction.idem {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : IsLipschitzRetraction R) (x : X) : R (R x) = R x := hR.2 x

lemma IsLipschitzRetraction.continuous {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : IsLipschitzRetraction R) : Continuous R := hR.1.continuous

lemma IsLipschitzRetraction.dist_le {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : IsLipschitzRetraction R) (x y : X) : dist (R x) (R y) ≤ dist x y := by
  simpa using hR.1.dist_le_mul x y

/-- The range of any idempotent map `R : X → X` coincides with its fixed-point set. -/
lemma range_eq_fixedPoints_of_retraction {X : Type*} {R : X → X} (hidem : ∀ x, R (R x) = R x) :
    Set.range R = {x : X | R x = x} := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hidem y, fun hx ↦ ⟨x, hx⟩⟩

/-- The range of any continuous retraction on a Hausdorff space is closed. -/
lemma isClosed_range_of_continuous_retraction {X : Type*} [TopologicalSpace X] [T2Space X]
    {R : X → X} (hcont : Continuous R) (hidem : ∀ x, R (R x) = R x) :
    IsClosed (Set.range R) := by
  rw [range_eq_fixedPoints_of_retraction hidem]; exact isClosed_eq hcont continuous_id

lemma isLipschitzRetraction_id {X : Type*} [PseudoMetricSpace X] :
    IsLipschitzRetraction (id : X → X) := ⟨LipschitzWith.id, fun _ ↦ rfl⟩

lemma isLipschitzRetraction_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    IsLipschitzRetraction (Function.const X c) :=
  ⟨(LipschitzWith.const c).weaken zero_le_one, fun _ ↦ rfl⟩

/-- Distance $D_R(x) = \mathrm{dist}(x, R[X])$ from `x : X` to the range of `R : X → X`. -/
@[expose] noncomputable def retractDist {X : Type*} [PseudoMetricSpace X] (R : X → X) (x : X) :
    ℝ :=
  Metric.infDist x (Set.range R)

lemma retractDist_def {X : Type*} [PseudoMetricSpace X] (R : X → X) (x : X) :
    retractDist R x = Metric.infDist x (Set.range R) := rfl

lemma retractDist_nonneg {X : Type*} [PseudoMetricSpace X] (R : X → X) (x : X) :
    0 ≤ retractDist R x := Metric.infDist_nonneg

lemma lipschitzWith_one_retractDist {X : Type*} [PseudoMetricSpace X] (R : X → X) :
    LipschitzWith 1 (retractDist R) := Metric.lipschitz_infDist_pt (Set.range R)

lemma abs_retractDist_sub_le {X : Type*} [PseudoMetricSpace X] (R : X → X) (x y : X) :
    |retractDist R x - retractDist R y| ≤ dist x y := by
  simpa [Real.dist_eq] using (lipschitzWith_one_retractDist R).dist_le_mul x y

lemma retractDist_le_dist_apply {X : Type*} [PseudoMetricSpace X] (R : X → X) (x y : X) :
    retractDist R x ≤ dist x (R y) := Metric.infDist_le_dist_of_mem (Set.mem_range_self y)

lemma retractDist_eq_zero_of_mem_range {X : Type*} [PseudoMetricSpace X] {R : X → X}
    {x : X} (hx : x ∈ Set.range R) : retractDist R x = 0 := Metric.infDist_zero_of_mem hx

@[simp]
lemma retractDist_apply_self {X : Type*} [PseudoMetricSpace X] (R : X → X) (x : X) :
    retractDist R (R x) = 0 := retractDist_eq_zero_of_mem_range (Set.mem_range_self x)

lemma retractDist_eq_zero_iff_mem_range {X : Type*} [MetricSpace X]
    {R : X → X} (hcont : Continuous R) (hidem : ∀ x, R (R x) = R x) (x : X) :
    retractDist R x = 0 ↔ x ∈ Set.range R := by
  have hne : (Set.range R).Nonempty := ⟨R x, Set.mem_range_self x⟩
  rw [retractDist_def,
    (isClosed_range_of_continuous_retraction hcont hidem).mem_iff_infDist_zero hne]

/-- For every $1$-Lipschitz retraction `R : X → X` on a metric space `X`,
`dist x (R x) ≤ 2 * retractDist R x`. -/
lemma dist_r_le_two_mul_retractDist {X : Type*} [MetricSpace X]
    {R : X → X} (hLip : LipschitzWith 1 R) (hidem : ∀ x, R (R x) = R x) (x : X) :
    dist x (R x) ≤ 2 * retractDist R x := by
  have hne : (Set.range R).Nonempty := ⟨R x, Set.mem_range_self x⟩
  have hhalf : dist x (R x) / 2 ≤ retractDist R x := by
    rw [retractDist_def, Metric.le_infDist hne]
    rintro _ ⟨y, rfl⟩
    have htri : dist x (R x) ≤ dist x (R y) + dist (R y) (R x) := dist_triangle _ _ _
    have hlip := hLip.dist_le_mul (R y) x
    rw [NNReal.coe_one, one_mul, hidem y, dist_comm (R y) x] at hlip
    linarith
  linarith

/-- If a surjective isometry `I : X ≃ᵢ Y` intertwines `T : X → X` and `U : Y → Y` via
`U (I x) = I (T x)`, then `Set.range U = I '' Set.range T`. -/
lemma range_eq_image_of_isometryEquiv_comm {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (I : X ≃ᵢ Y) {U : Y → Y} {T : X → X}
    (hcomm : ∀ x, U (I x) = I (T x)) :
    Set.range U = I '' Set.range T := by
  ext y; constructor
  · rintro ⟨y', rfl⟩
    obtain ⟨x, rfl⟩ := I.surjective y'
    exact ⟨T x, Set.mem_range_self x, (hcomm x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨I x, hcomm x⟩

/-- If a surjective isometry `I : X ≃ᵢ Y` intertwines `T : X → X` and `U : Y → Y` via
`U (I x) = I (T x)`, then `I` automatically intertwines `retractDist T` and `retractDist U`. -/
lemma retractDist_isometry_conj {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (I : X ≃ᵢ Y) {U : Y → Y} {T : X → X} (hcomm : ∀ x, U (I x) = I (T x)) (x : X) :
    retractDist U (I x) = retractDist T x := by
  rw [retractDist_def, retractDist_def, range_eq_image_of_isometryEquiv_comm I hcomm,
    Metric.infDist_image I.isometry]

/-! ### Retraction Triples, Rational Triples, and `MetricFun` -/

/-- A pair `(r, p)` on a metric space `A` forms a **retraction triple** if `r : A → A` is a
$1$-Lipschitz retraction, `p : A → ℝ` is $1$-Lipschitz and nonnegative,
`Set.range r = {x | p x = 0}`, and `dist x (r x) ≤ 2 * p x` for all `x : A`. -/
structure IsRetractionTriple {A : Type*} [MetricSpace A] (r : A → A) (p : A → ℝ) : Prop where
  r_lipschitz : LipschitzWith 1 r
  r_idem : ∀ x, r (r x) = r x
  p_lipschitz : LipschitzWith 1 p
  p_nonneg : ∀ x, 0 ≤ p x
  range_r_eq_zeroSet : Set.range r = {x : A | p x = 0}
  dist_r_le_two_mul_p : ∀ x, dist x (r x) ≤ 2 * p x

lemma IsRetractionTriple.isLipschitzRetraction {A : Type*} [MetricSpace A] {r : A → A} {p : A → ℝ}
    (h : IsRetractionTriple r p) : IsLipschitzRetraction r := ⟨h.r_lipschitz, h.r_idem⟩

lemma IsRetractionTriple.p_eq_zero_iff {A : Type*} [MetricSpace A] {r : A → A} {p : A → ℝ}
    (h : IsRetractionTriple r p) (x : A) : p x = 0 ↔ r x = x := by
  have hmem : x ∈ Set.range r ↔ p x = 0 := by rw [h.range_r_eq_zeroSet]; rfl
  rw [← hmem, range_eq_fixedPoints_of_retraction h.r_idem]; rfl

lemma IsRetractionTriple.p_r_eq_zero {A : Type*} [MetricSpace A] {r : A → A} {p : A → ℝ}
    (h : IsRetractionTriple r p) (x : A) : p (r x) = 0 :=
  (h.p_eq_zero_iff (r x)).mpr (h.r_idem x)

lemma IsRetractionTriple.p_le_dist_r {A : Type*} [MetricSpace A] {r : A → A} {p : A → ℝ}
    (h : IsRetractionTriple r p) (x : A) : p x ≤ dist x (r x) := by
  have h1 := h.p_lipschitz.dist_le_mul x (r x)
  rw [Real.dist_eq, h.p_r_eq_zero x, sub_zero, abs_of_nonneg (h.p_nonneg x)] at h1
  simpa using h1

/-- Every $1$-Lipschitz retraction `R : X → X` on a metric space `X` forms a retraction triple
together with `retractDist R`. -/
theorem isRetractionTriple_retractDist {X : Type*} [MetricSpace X]
    {R : X → X} (hLip : LipschitzWith 1 R) (hidem : ∀ x, R (R x) = R x) :
    IsRetractionTriple R (retractDist R) where
  r_lipschitz := hLip
  r_idem := hidem
  p_lipschitz := lipschitzWith_one_retractDist R
  p_nonneg := retractDist_nonneg R
  range_r_eq_zeroSet := Set.ext fun x ↦
    (retractDist_eq_zero_iff_mem_range hLip.continuous hidem x).symm
  dist_r_le_two_mul_p := dist_r_le_two_mul_retractDist hLip hidem

/-- Restricting a retraction triple `(r, p)` on `B` to an `r`-invariant subset `A ⊆ B` yields a
retraction triple on `A`. -/
lemma IsRetractionTriple.restrict {B : Type*} [MetricSpace B] {r : B → B} {p : B → ℝ}
    (hrp : IsRetractionTriple r p) {A : Set B} (hA : ∀ a ∈ A, r a ∈ A) :
    IsRetractionTriple (fun a : A ↦ (⟨r a.1, hA a.1 a.2⟩ : A)) (fun a : A ↦ p a.1) where
  r_lipschitz := LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ hrp.r_lipschitz.dist_le_mul a₁.1 a₂.1
  r_idem a := Subtype.ext (hrp.r_idem a.1)
  p_lipschitz := LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ hrp.p_lipschitz.dist_le_mul a₁.1 a₂.1
  p_nonneg a := hrp.p_nonneg a.1
  range_r_eq_zeroSet := Set.ext fun a ↦
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ hrp.p_r_eq_zero y.1,
     fun hp0 ↦ ⟨a, Subtype.ext ((hrp.p_eq_zero_iff a.1).mp hp0)⟩⟩
  dist_r_le_two_mul_p a := hrp.dist_r_le_two_mul_p a.1

/-- Literal unconstrained prose triple predicate omitting `dist x (r x) ≤ 2 * p x`, used to
formalize the counterexample showing necessity of Doucha's bound. -/
structure IsUnconstrainedRetractionTriple {A : Type*} [MetricSpace A]
    (r : A → A) (p : A → ℝ) : Prop where
  r_lipschitz : LipschitzWith 1 r
  r_idem : ∀ x, r (r x) = r x
  p_lipschitz : LipschitzWith 1 p
  p_nonneg : ∀ x, 0 ≤ p x
  range_r_eq_zeroSet : Set.range r = {x : A | p x = 0}

lemma IsRetractionTriple.toIsUnconstrainedRetractionTriple {A : Type*} [MetricSpace A]
    {r : A → A} {p : A → ℝ} (h : IsRetractionTriple r p) :
    IsUnconstrainedRetractionTriple r p :=
  ⟨h.r_lipschitz, h.r_idem, h.p_lipschitz, h.p_nonneg, h.range_r_eq_zeroSet⟩

lemma isRetractionTriple_iff_isUnconstrainedRetractionTriple {A : Type*} [MetricSpace A]
    {r : A → A} {p : A → ℝ} :
    IsRetractionTriple r p ↔
      IsUnconstrainedRetractionTriple r p ∧ ∀ x, dist x (r x) ≤ 2 * p x :=
  ⟨fun h ↦ ⟨h.toIsUnconstrainedRetractionTriple, h.dist_r_le_two_mul_p⟩,
   fun ⟨h, hd⟩ ↦ ⟨h.r_lipschitz, h.r_idem, h.p_lipschitz, h.p_nonneg, h.range_r_eq_zeroSet, hd⟩⟩

/-- A retraction triple `(r, p)` on a metric space `A` is **rational** if both the metric on `A`
and the function `p` take values in `ℚ`. -/
@[expose] def IsRationalTriple {A : Type*} [MetricSpace A] (r : A → A) (p : A → ℝ) : Prop :=
  IsRetractionTriple r p ∧ Metric.IsRationalMetric A ∧ ∀ x : A, ∃ q : ℚ, p x = (q : ℝ)

lemma isRationalTriple_def {A : Type*} [MetricSpace A] (r : A → A) (p : A → ℝ) :
    IsRationalTriple r p =
      (IsRetractionTriple r p ∧ Metric.IsRationalMetric A ∧ ∀ x : A, ∃ q : ℚ, p x = (q : ℝ)) :=
  rfl

@[simp, grind =]
lemma isRationalTriple_iff {A : Type*} [MetricSpace A] {r : A → A} {p : A → ℝ} :
    IsRationalTriple r p ↔
      IsRetractionTriple r p ∧ Metric.IsRationalMetric A ∧ ∀ x : A, ∃ q : ℚ, p x = (q : ℝ) :=
  Iff.rfl

/-- Restricting a rational retraction triple `(r', p')` on `B` to an `r'`-invariant subset `A ⊆ B`
automatically yields a rational retraction triple on `A`. -/
lemma IsRationalTriple.restrict {B : Type*} [MetricSpace B] {r' : B → B} {p' : B → ℝ}
    (hrp : IsRationalTriple r' p') {A : Set B} (hA : ∀ a ∈ A, r' a ∈ A) :
    IsRationalTriple (fun a : A ↦ (⟨r' a.1, hA a.1 a.2⟩ : A)) (fun a : A ↦ p' a.1) :=
  ⟨hrp.1.restrict hA, fun a₁ a₂ ↦ hrp.2.1 a₁.1 a₂.1, fun a ↦ hrp.2.2 a.1⟩

/-- Metric structure packaged explicitly via its distance function `d : α → α → ℝ`, convenient when
comparing or amalgamating multiple metrics on the same carrier `α`. -/
@[ext]
structure MetricFun (α : Type*) where
  /-- Underlying distance function. -/
  d : α → α → ℝ
  dist_self : ∀ x, d x x = 0
  eq_of_dist_eq_zero : ∀ {x y}, d x y = 0 → x = y
  dist_comm : ∀ x y, d x y = d y x
  dist_triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace MetricFun

variable {α : Type*}

lemma dist_nonneg (M : MetricFun α) (x y : α) : 0 ≤ M.d x y := by
  have h := M.dist_triangle x y x
  rw [M.dist_self, M.dist_comm y x] at h
  linarith

@[simp, grind =]
lemma dist_eq_zero_iff (M : MetricFun α) {x y : α} : M.d x y = 0 ↔ x = y :=
  ⟨M.eq_of_dist_eq_zero, fun h ↦ h ▸ M.dist_self x⟩

lemma dist_pos_of_ne (M : MetricFun α) {x y : α} (h : x ≠ y) : 0 < M.d x y :=
  lt_of_le_of_ne (M.dist_nonneg x y) fun h0 ↦ h (M.eq_of_dist_eq_zero h0.symm)

/-- Convert a `MetricFun α` into a `MetricSpace α` instance. -/
@[expose, instance_reducible]
noncomputable def toMetricSpace (M : MetricFun α) : MetricSpace α where
  dist := M.d
  dist_self := M.dist_self
  dist_comm := M.dist_comm
  dist_triangle := M.dist_triangle
  eq_of_dist_eq_zero := M.eq_of_dist_eq_zero

lemma toMetricSpace_dist (M : MetricFun α) (x y : α) :
    @dist α M.toMetricSpace.toDist x y = M.d x y := rfl

/-- Package an existing `MetricSpace α` as a `MetricFun α`. -/
@[expose] def ofMetricSpace (α : Type*) [MetricSpace α] : MetricFun α where
  d := dist
  dist_self := _root_.dist_self
  eq_of_dist_eq_zero := _root_.eq_of_dist_eq_zero
  dist_comm := _root_.dist_comm
  dist_triangle := _root_.dist_triangle

@[simp, grind =]
lemma ofMetricSpace_d (α : Type*) [MetricSpace α] (x y : α) :
    (ofMetricSpace α).d x y = dist x y := rfl

/-- A `MetricFun α` is rational if all pairwise distances belong to the image of `ℚ` in `ℝ`. -/
@[expose] def IsRational (M : MetricFun α) : Prop := ∀ x y : α, ∃ q : ℚ, M.d x y = (q : ℝ)

lemma isRational_def (M : MetricFun α) : M.IsRational = ∀ x y : α, ∃ q : ℚ, M.d x y = (q : ℝ) :=
  rfl

@[simp, grind =]
lemma isRational_iff {M : MetricFun α} : M.IsRational ↔ ∀ x y : α, ∃ q : ℚ, M.d x y = (q : ℝ) :=
  Iff.rfl

lemma isRational_ofMetricSpace_iff [MetricSpace α] :
    (ofMetricSpace α).IsRational ↔ Metric.IsRationalMetric α := Iff.rfl

lemma isRational_toMetricSpace_iff (M : MetricFun α) :
    @Metric.IsRationalMetric α M.toMetricSpace.toPseudoMetricSpace ↔ M.IsRational := by rfl

/-- `(r, p)` is a retraction triple with respect to the explicit metric `M : MetricFun α`. -/
structure IsTriple (M : MetricFun α) (r : α → α) (p : α → ℝ) : Prop where
  r_lip : ∀ x y, M.d (r x) (r y) ≤ M.d x y
  r_idem : ∀ x, r (r x) = r x
  p_lip : ∀ x y, |p x - p y| ≤ M.d x y
  p_nonneg : ∀ x, 0 ≤ p x
  p_zero_iff : ∀ x, p x = 0 ↔ r x = x
  dist_r_le_two_mul_p : ∀ x, M.d x (r x) ≤ 2 * p x

lemma IsTriple.p_r_eq_zero {M : MetricFun α} {r : α → α} {p : α → ℝ}
    (h : M.IsTriple r p) (x : α) : p (r x) = 0 :=
  (h.p_zero_iff (r x)).mpr (h.r_idem x)

lemma IsTriple.p_le_dist_r {M : MetricFun α} {r : α → α} {p : α → ℝ}
    (h : M.IsTriple r p) (x : α) : p x ≤ M.d x (r x) := by
  have h1 := h.p_lip x (r x)
  rw [h.p_r_eq_zero x, sub_zero, abs_of_nonneg (h.p_nonneg x)] at h1
  exact h1

lemma isTriple_ofMetricSpace_iff [MetricSpace α] {r : α → α} {p : α → ℝ} :
    (ofMetricSpace α).IsTriple r p ↔ IsRetractionTriple r p := by
  constructor
  · intro h
    refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using h.r_lip x y, h.r_idem,
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using h.p_lip x y,
      h.p_nonneg, ?_, h.dist_r_le_two_mul_p⟩
    ext x; rw [range_eq_fixedPoints_of_retraction h.r_idem]; exact (h.p_zero_iff x).symm
  · intro h
    exact ⟨fun x y ↦ by simpa using h.r_lipschitz.dist_le_mul x y, h.r_idem,
      fun x y ↦ by simpa [Real.dist_eq] using h.p_lipschitz.dist_le_mul x y,
      h.p_nonneg, h.p_eq_zero_iff, h.dist_r_le_two_mul_p⟩

lemma isTriple_toMetricSpace_iff (M : MetricFun α) {r : α → α} {p : α → ℝ} :
    @IsRetractionTriple α M.toMetricSpace r p ↔ M.IsTriple r p := by
  let _ : MetricSpace α := M.toMetricSpace
  have hM : ofMetricSpace α = M := MetricFun.ext rfl
  exact isTriple_ofMetricSpace_iff.symm.trans (by rw [hM])

end MetricFun

/-! ### Universality, Ultrahomogeneity, and Extension Conditions `(UR)` and `(UR*)` -/

/-- A $1$-Lipschitz retraction `U : CompleteUrysohn → CompleteUrysohn` is **universal** if for every
separable metric space `X` and every $1$-Lipschitz retraction `R : X → X`, there exists an isometry
`i : X → CompleteUrysohn` intertwining `R` with `U` and `retractDist R` with `retractDist U`.
Quantifying `X` over `Type` avoids an extra universe parameter; see
`IsUniversalRetraction.exists_isometry` for arbitrary universes. -/
@[expose] def IsUniversalRetraction (U : CompleteUrysohn → CompleteUrysohn) : Prop :=
  IsLipschitzRetraction U ∧
    ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] (R : X → X),
      IsLipschitzRetraction R → ∃ i : X → CompleteUrysohn, Isometry i ∧
        (∀ x : X, i (R x) = U (i x)) ∧ (∀ x : X, retractDist R x = retractDist U (i x))

lemma isUniversalRetraction_def (U : CompleteUrysohn → CompleteUrysohn) :
    IsUniversalRetraction U = (IsLipschitzRetraction U ∧
      ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] (R : X → X),
        IsLipschitzRetraction R → ∃ i : X → CompleteUrysohn, Isometry i ∧
          (∀ x : X, i (R x) = U (i x)) ∧ (∀ x : X, retractDist R x = retractDist U (i x))) := rfl

@[simp, grind =]
lemma isUniversalRetraction_iff {U : CompleteUrysohn → CompleteUrysohn} :
    IsUniversalRetraction U ↔ IsLipschitzRetraction U ∧
      ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] (R : X → X),
        IsLipschitzRetraction R → ∃ i : X → CompleteUrysohn, Isometry i ∧
          (∀ x : X, i (R x) = U (i x)) ∧ (∀ x : X, retractDist R x = retractDist U (i x)) :=
  Iff.rfl

/-- Universe-polymorphic elimination for `IsUniversalRetraction`: every $1$-Lipschitz retraction
on a separable metric space `X : Type*` in any universe embeds isometrically into
`(CompleteUrysohn, U)` preserving both the retraction and the distance to the retract. -/
theorem IsUniversalRetraction.exists_isometry {U : CompleteUrysohn → CompleteUrysohn}
    (hU : IsUniversalRetraction U) (X : Type*) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (R : X → X) (hR : IsLipschitzRetraction R) :
    ∃ i : X → CompleteUrysohn, Isometry i ∧
      (∀ x : X, i (R x) = U (i x)) ∧ (∀ x : X, retractDist R x = retractDist U (i x)) := by
  classical
  obtain ⟨e, he⟩ := CompleteUrysohn.exists_isometry_of_separable X
  let E : X ≃ᵢ Set.range e :=
    { toEquiv := Equiv.ofInjective e he.injective
      isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ he.dist_eq x y }
  have : TopologicalSpace.SeparableSpace (Set.range e) :=
    E.surjective.denseRange.separableSpace E.continuous
  let R' : Set.range e → Set.range e := fun y ↦ E (R (E.symm y))
  have hcommE : ∀ x : X, R' (E x) = E (R x) := fun x ↦ by simp [R']
  have hR' : IsLipschitzRetraction R' :=
    ⟨LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        simpa [R', E.isometry.dist_eq, E.symm.isometry.dist_eq] using
          hR.dist_le (E.symm y₁) (E.symm y₂),
     fun y ↦ by simp [R', hR.idem]⟩
  obtain ⟨j, hj, hjcomm, hjdist⟩ := hU.2 (Set.range e) R' hR'
  refine ⟨fun x ↦ j (E x), hj.comp E.isometry, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hjcomm (E x), hcommE x]
  · rw [← hjdist (E x), retractDist_isometry_conj E hcommE x]

/-- A $1$-Lipschitz retraction `U : CompleteUrysohn → CompleteUrysohn` is **ultrahomogeneous** if
every isometry `i : A₁ ≃ᵢ A₂` between finite subsets `A₁, A₂ ⊆ CompleteUrysohn` (with `A₁`
invariant under `U`) that intertwines `U` and preserves `retractDist U` extends to a surjective
autoisometry `I : CompleteUrysohn ≃ᵢ CompleteUrysohn` commuting with `U` and preserving
`retractDist U`. -/
@[expose] def IsUltrahomogeneousRetraction (U : CompleteUrysohn → CompleteUrysohn) : Prop :=
  IsLipschitzRetraction U ∧
    ∀ (A₁ A₂ : Set CompleteUrysohn), A₁.Finite → A₂.Finite →
      ∀ (hA₁ : ∀ x ∈ A₁, U x ∈ A₁) (i : A₁ ≃ᵢ A₂),
        (∀ x : A₁, (i ⟨U x.1, hA₁ x.1 x.2⟩ : CompleteUrysohn) = U (i x).1) →
        (∀ x : A₁, retractDist U x.1 = retractDist U (i x).1) →
        ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, (∀ x : A₁, I x.1 = (i x).1) ∧
          (∀ x : CompleteUrysohn, I (U x) = U (I x)) ∧
          (∀ x : CompleteUrysohn, retractDist U x = retractDist U (I x))

lemma isUltrahomogeneousRetraction_def (U : CompleteUrysohn → CompleteUrysohn) :
    IsUltrahomogeneousRetraction U = (IsLipschitzRetraction U ∧
      ∀ (A₁ A₂ : Set CompleteUrysohn), A₁.Finite → A₂.Finite →
        ∀ (hA₁ : ∀ x ∈ A₁, U x ∈ A₁) (i : A₁ ≃ᵢ A₂),
          (∀ x : A₁, (i ⟨U x.1, hA₁ x.1 x.2⟩ : CompleteUrysohn) = U (i x).1) →
          (∀ x : A₁, retractDist U x.1 = retractDist U (i x).1) →
          ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, (∀ x : A₁, I x.1 = (i x).1) ∧
            (∀ x : CompleteUrysohn, I (U x) = U (I x)) ∧
            (∀ x : CompleteUrysohn, retractDist U x = retractDist U (I x))) := rfl

@[simp, grind =]
lemma isUltrahomogeneousRetraction_iff {U : CompleteUrysohn → CompleteUrysohn} :
    IsUltrahomogeneousRetraction U ↔ IsLipschitzRetraction U ∧
      ∀ (A₁ A₂ : Set CompleteUrysohn), A₁.Finite → A₂.Finite →
        ∀ (hA₁ : ∀ x ∈ A₁, U x ∈ A₁) (i : A₁ ≃ᵢ A₂),
          (∀ x : A₁, (i ⟨U x.1, hA₁ x.1 x.2⟩ : CompleteUrysohn) = U (i x).1) →
          (∀ x : A₁, retractDist U x.1 = retractDist U (i x).1) →
          ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, (∀ x : A₁, I x.1 = (i x).1) ∧
            (∀ x : CompleteUrysohn, I (U x) = U (I x)) ∧
            (∀ x : CompleteUrysohn, retractDist U x = retractDist U (I x)) := Iff.rfl

/-- Characterization of `IsUltrahomogeneousRetraction` via isometric embeddings
`i : A → CompleteUrysohn` from finite `U`-invariant subsets `A ⊆ CompleteUrysohn`. -/
theorem isUltrahomogeneousRetraction_iff_forall_isometry {U : CompleteUrysohn → CompleteUrysohn} :
    IsUltrahomogeneousRetraction U ↔ IsLipschitzRetraction U ∧
      ∀ (A : Set CompleteUrysohn), A.Finite →
        ∀ (hA : ∀ x ∈ A, U x ∈ A) (i : A → CompleteUrysohn), Isometry i →
          (∀ x : A, i ⟨U x.1, hA x.1 x.2⟩ = U (i x)) →
          (∀ x : A, retractDist U x.1 = retractDist U (i x)) →
          ∃ I : CompleteUrysohn ≃ᵢ CompleteUrysohn, (∀ x : A, I x.1 = i x) ∧
            (∀ x : CompleteUrysohn, I (U x) = U (I x)) ∧
            (∀ x : CompleteUrysohn, retractDist U x = retractDist U (I x)) := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h A hAfin hA i hi hcomm hdist ↦ ?_,
    fun h A₁ A₂ hA₁fin _ hA₁ i hcomm hdist ↦ ?_⟩
  · have : Finite A := hAfin.to_subtype
    let i' : A ≃ᵢ Set.range i :=
      { toEquiv := Equiv.ofInjective i hi.injective
        isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ hi.dist_eq x y }
    exact h A (Set.range i) hAfin (Set.finite_range i) hA i' hcomm hdist
  · exact h A₁ hA₁fin hA₁ (fun x ↦ (i x).1) (isometry_subtype_coe.comp i.isometry) hcomm hdist

private structure FinMetricProxy {B : Type*} (n : ℕ) (e : Fin n ≃ B) : Type where
  idx : Fin n

private instance instFiniteFinMetricProxy {B : Type*} (n : ℕ) (e : Fin n ≃ B) :
    Finite (FinMetricProxy n e) :=
  Finite.of_injective (fun p ↦ p.idx) fun x y h ↦ by cases x; cases y; simp_all

private instance instMetricSpaceFinMetricProxy {B : Type*} [MetricSpace B]
    (n : ℕ) (e : Fin n ≃ B) : MetricSpace (FinMetricProxy n e) :=
  MetricSpace.induced (fun p ↦ e p.idx)
    (fun x y h ↦ by cases x; cases y; simpa using e.injective h) inferInstance

private def finMetricProxyIsometryEquiv {B : Type*} [MetricSpace B]
    (n : ℕ) (e : Fin n ≃ B) : FinMetricProxy n e ≃ᵢ B where
  toFun p := e p.idx
  invFun b := ⟨e.symm b⟩
  left_inv p := by cases p; simp
  right_inv b := e.apply_symm_apply b
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

private lemma isRetractionTriple_pullback_isometryEquiv {B₀ B : Type*} [MetricSpace B₀]
    [MetricSpace B] (E : B₀ ≃ᵢ B) {r : B → B} {p : B → ℝ} (hrp : IsRetractionTriple r p) :
    IsRetractionTriple (fun x ↦ E.symm (r (E x))) (fun x ↦ p (E x)) where
  r_lipschitz := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [E.symm.isometry.dist_eq, E.isometry.dist_eq] using
      hrp.r_lipschitz.dist_le_mul (E x) (E y)
  r_idem x := by simp [hrp.r_idem]
  p_lipschitz := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [E.isometry.dist_eq] using hrp.p_lipschitz.dist_le_mul (E x) (E y)
  p_nonneg x := hrp.p_nonneg (E x)
  range_r_eq_zeroSet := by
    ext x
    change (∃ y, E.symm (r (E y)) = x) ↔ p (E x) = 0
    rw [hrp.p_eq_zero_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, by simp [hx]⟩⟩
    have hEy : r (E y) = E x := by simpa using congrArg E hy
    rw [← hEy, hrp.r_idem]
  dist_r_le_two_mul_p x := by
    have h := hrp.dist_r_le_two_mul_p (E x)
    rwa [← E.symm.isometry.dist_eq, E.symm_apply_apply] at h

/-- **One-point retraction extension property** $(\mathrm{UR})$ for
`U : CompleteUrysohn → CompleteUrysohn`: every isometric embedding `i : A → CompleteUrysohn` of an
`r`-invariant subset `A` of a one-point finite retraction triple extension `B = A ∪ {b}` (`b ∉ A`)
intertwining `(r, p)` with `(U, retractDist U)` extends to an isometric embedding
`i' : B → CompleteUrysohn` intertwining `(r, p)` with `(U, retractDist U)`. -/
@[expose] def HasOnePointRetractionExt (U : CompleteUrysohn → CompleteUrysohn) : Prop :=
  ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
    b ∉ A → A ∪ {b} = Set.univ →
    ∀ (r : B → B) (p : B → ℝ), IsRetractionTriple r p →
      ∀ (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn), Isometry i →
        (∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩) →
        (∀ a : A, retractDist U (i a) = p a.1) →
        ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
          (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x)

lemma hasOnePointRetractionExt_def (U : CompleteUrysohn → CompleteUrysohn) :
    HasOnePointRetractionExt U =
      ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
        b ∉ A → A ∪ {b} = Set.univ →
        ∀ (r : B → B) (p : B → ℝ), IsRetractionTriple r p →
          ∀ (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn), Isometry i →
            (∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩) →
            (∀ a : A, retractDist U (i a) = p a.1) →
            ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
              (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x) := rfl

@[simp, grind =]
lemma hasOnePointRetractionExt_iff {U : CompleteUrysohn → CompleteUrysohn} :
    HasOnePointRetractionExt U ↔
      ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
        b ∉ A → A ∪ {b} = Set.univ →
        ∀ (r : B → B) (p : B → ℝ), IsRetractionTriple r p →
          ∀ (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn), Isometry i →
            (∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩) →
            (∀ a : A, retractDist U (i a) = p a.1) →
            ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
              (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x) := Iff.rfl

/-- Universe-polymorphic elimination for `HasOnePointRetractionExt`, allowing `B : Type*` in any
universe. -/
theorem HasOnePointRetractionExt.exists_extension {U : CompleteUrysohn → CompleteUrysohn}
    (hU : HasOnePointRetractionExt U)
    (B : Type*) [MetricSpace B] [Finite B] (A : Set B) (b : B)
    (hb : b ∉ A) (hB : A ∪ {b} = Set.univ)
    (r : B → B) (p : B → ℝ) (hrp : IsRetractionTriple r p)
    (hA : ∀ a ∈ A, r a ∈ A) (i : A → CompleteUrysohn) (hi : Isometry i)
    (hcomm : ∀ a : A, U (i a) = i ⟨r a.1, hA a.1 a.2⟩)
    (hdist : ∀ a : A, retractDist U (i a) = p a.1) :
    ∃ i' : B → CompleteUrysohn, Isometry i' ∧ (∀ a : A, i' a.1 = i a) ∧
      (∀ x : B, U (i' x) = i' (r x)) ∧ (∀ x : B, retractDist U (i' x) = p x) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let E := finMetricProxyIsometryEquiv (Fintype.card B) (Fintype.equivFin B).symm
  let B₀ := FinMetricProxy (Fintype.card B) (Fintype.equivFin B).symm
  let A₀ : Set B₀ := E ⁻¹' A
  let b₀ : B₀ := E.symm b
  have hb₀ : b₀ ∉ A₀ := by simpa [A₀, b₀] using hb
  have hB₀ : A₀ ∪ {b₀} = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    rcases (hB ▸ Set.mem_univ (E x) : E x ∈ A ∪ {b}) with hxA | hxb
    · exact Or.inl hxA
    · exact Or.inr (Set.mem_singleton_iff.mpr
        (by simpa [b₀] using congrArg E.symm (Set.mem_singleton_iff.mp hxb)))
  let r₀ : B₀ → B₀ := fun x ↦ E.symm (r (E x))
  let p₀ : B₀ → ℝ := fun x ↦ p (E x)
  have hA₀ : ∀ a ∈ A₀, r₀ a ∈ A₀ := fun a ha ↦ by simpa [A₀, r₀] using hA (E a) ha
  let i₀ : A₀ → CompleteUrysohn := fun a ↦ i ⟨E a.1, a.2⟩
  have hi₀ : Isometry i₀ := isometry_iff_dist_eq.mpr fun a₁ a₂ ↦ by
    simpa [i₀, Subtype.dist_eq, E.isometry.dist_eq] using hi.dist_eq ⟨E a₁.1, a₁.2⟩ ⟨E a₂.1, a₂.2⟩
  obtain ⟨j, hj, hjagr, hjcomm, hjdist⟩ := hU B₀ A₀ b₀ hb₀ hB₀ r₀ p₀
    (isRetractionTriple_pullback_isometryEquiv E hrp) hA₀ i₀ hi₀
    (fun a ↦ (hcomm ⟨E a.1, a.2⟩).trans (congrArg i (Subtype.ext (by simp [r₀]))))
    (fun a ↦ hdist ⟨E a.1, a.2⟩)
  refine ⟨fun x ↦ j (E.symm x), hj.comp E.symm.isometry, fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have ha₀ : E.symm a.1 ∈ A₀ := by simp [A₀, a.2]
    exact (hjagr ⟨E.symm a.1, ha₀⟩).trans (congrArg i (Subtype.ext (E.apply_symm_apply a.1)))
  · simpa [r₀] using hjcomm (E.symm x)
  · simpa [p₀] using hjdist (E.symm x)

/-- **Approximate rational one-point extension property** $(\mathrm{UR}^\star)$ for
`U : CompleteUrysohn → CompleteUrysohn`: every $\varepsilon$-intertwining isometric embedding
`i : A → RationalUrysohn` of an `r'`-invariant subset `A` of a finite rational retraction triple
`B = A ∪ {b}` (`b ∉ A`) can be perturbed within $2\varepsilon$ on `A` and extended to an isometric
embedding `i' : B → RationalUrysohn` intertwining `U` within $5\varepsilon$ and `retractDist U`
within $3\varepsilon$. -/
@[expose] def HasApproxRatRetractionExt (U : CompleteUrysohn → CompleteUrysohn) : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
      b ∉ A → A ∪ {b} = Set.univ →
      ∀ (r' : B → B) (p' : B → ℝ),
        IsRationalTriple r' p' →
        ∀ (hA : ∀ a ∈ A, r' a ∈ A) (i : A → RationalUrysohn), Isometry i →
          (∀ a : A, dist (U (CompleteUrysohn.coeRat (i a)))
            (CompleteUrysohn.coeRat (i ⟨r' a.1, hA a.1 a.2⟩)) < ε) →
          (∀ a : A, |retractDist U (CompleteUrysohn.coeRat (i a)) - p' a.1| < ε) →
          ∃ i' : B → RationalUrysohn, Isometry i' ∧
            (∀ a : A, dist (CompleteUrysohn.coeRat (i a))
              (CompleteUrysohn.coeRat (i' a.1)) < 2 * ε) ∧
            (∀ x : B, dist (U (CompleteUrysohn.coeRat (i' x)))
              (CompleteUrysohn.coeRat (i' (r' x))) < 5 * ε) ∧
            (∀ x : B, |retractDist U (CompleteUrysohn.coeRat (i' x)) - p' x| < 3 * ε)

lemma hasApproxRatRetractionExt_def (U : CompleteUrysohn → CompleteUrysohn) :
    HasApproxRatRetractionExt U =
      ∀ {ε : ℝ}, 0 < ε →
        ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
          b ∉ A → A ∪ {b} = Set.univ →
          ∀ (r' : B → B) (p' : B → ℝ), IsRationalTriple r' p' →
            ∀ (hA : ∀ a ∈ A, r' a ∈ A) (i : A → RationalUrysohn), Isometry i →
              (∀ a : A, dist (U (CompleteUrysohn.coeRat (i a)))
                (CompleteUrysohn.coeRat (i ⟨r' a.1, hA a.1 a.2⟩)) < ε) →
              (∀ a : A, |retractDist U (CompleteUrysohn.coeRat (i a)) - p' a.1| < ε) →
              ∃ i' : B → RationalUrysohn, Isometry i' ∧
                (∀ a : A, dist (CompleteUrysohn.coeRat (i a))
                  (CompleteUrysohn.coeRat (i' a.1)) < 2 * ε) ∧
                (∀ x : B, dist (U (CompleteUrysohn.coeRat (i' x)))
                  (CompleteUrysohn.coeRat (i' (r' x))) < 5 * ε) ∧
                (∀ x : B, |retractDist U (CompleteUrysohn.coeRat (i' x)) - p' x| < 3 * ε) := rfl

@[simp, grind =]
lemma hasApproxRatRetractionExt_iff {U : CompleteUrysohn → CompleteUrysohn} :
    HasApproxRatRetractionExt U ↔
      ∀ {ε : ℝ}, 0 < ε →
        ∀ (B : Type) [MetricSpace B] [Finite B] (A : Set B) (b : B),
          b ∉ A → A ∪ {b} = Set.univ →
          ∀ (r' : B → B) (p' : B → ℝ), IsRationalTriple r' p' →
            ∀ (hA : ∀ a ∈ A, r' a ∈ A) (i : A → RationalUrysohn), Isometry i →
              (∀ a : A, dist (U (CompleteUrysohn.coeRat (i a)))
                (CompleteUrysohn.coeRat (i ⟨r' a.1, hA a.1 a.2⟩)) < ε) →
              (∀ a : A, |retractDist U (CompleteUrysohn.coeRat (i a)) - p' a.1| < ε) →
              ∃ i' : B → RationalUrysohn, Isometry i' ∧
                (∀ a : A, dist (CompleteUrysohn.coeRat (i a))
                  (CompleteUrysohn.coeRat (i' a.1)) < 2 * ε) ∧
                (∀ x : B, dist (U (CompleteUrysohn.coeRat (i' x)))
                  (CompleteUrysohn.coeRat (i' (r' x))) < 5 * ε) ∧
                (∀ x : B, |retractDist U (CompleteUrysohn.coeRat (i' x)) - p' x| < 3 * ε) := Iff.rfl

/-- Universe-polymorphic elimination for `HasApproxRatRetractionExt`, allowing `B : Type*` in any
universe. -/
theorem HasApproxRatRetractionExt.exists_extension {U : CompleteUrysohn → CompleteUrysohn}
    (hU : HasApproxRatRetractionExt U) {ε : ℝ} (hε : 0 < ε)
    (B : Type*) [MetricSpace B] [Finite B] (A : Set B) (b : B)
    (hb : b ∉ A) (hB : A ∪ {b} = Set.univ)
    (r' : B → B) (p' : B → ℝ) (hrp : IsRationalTriple r' p')
    (hA : ∀ a ∈ A, r' a ∈ A) (i : A → RationalUrysohn) (hi : Isometry i)
    (hcomm : ∀ a : A, dist (U (CompleteUrysohn.coeRat (i a)))
      (CompleteUrysohn.coeRat (i ⟨r' a.1, hA a.1 a.2⟩)) < ε)
    (hdist : ∀ a : A, |retractDist U (CompleteUrysohn.coeRat (i a)) - p' a.1| < ε) :
    ∃ i' : B → RationalUrysohn, Isometry i' ∧
      (∀ a : A, dist (CompleteUrysohn.coeRat (i a)) (CompleteUrysohn.coeRat (i' a.1)) < 2 * ε) ∧
      (∀ x : B, dist (U (CompleteUrysohn.coeRat (i' x)))
        (CompleteUrysohn.coeRat (i' (r' x))) < 5 * ε) ∧
      (∀ x : B, |retractDist U (CompleteUrysohn.coeRat (i' x)) - p' x| < 3 * ε) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let E := finMetricProxyIsometryEquiv (Fintype.card B) (Fintype.equivFin B).symm
  let B₀ := FinMetricProxy (Fintype.card B) (Fintype.equivFin B).symm
  let A₀ : Set B₀ := E ⁻¹' A
  let b₀ : B₀ := E.symm b
  have hb₀ : b₀ ∉ A₀ := by simpa [A₀, b₀] using hb
  have hB₀ : A₀ ∪ {b₀} = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    rcases (hB ▸ Set.mem_univ (E x) : E x ∈ A ∪ {b}) with hxA | hxb
    · exact Or.inl hxA
    · exact Or.inr (Set.mem_singleton_iff.mpr
        (by simpa [b₀] using congrArg E.symm (Set.mem_singleton_iff.mp hxb)))
  let r₀ : B₀ → B₀ := fun x ↦ E.symm (r' (E x))
  let p₀ : B₀ → ℝ := fun x ↦ p' (E x)
  have hrp₀ : IsRationalTriple r₀ p₀ :=
    ⟨isRetractionTriple_pullback_isometryEquiv E hrp.1,
     fun x y ↦ E.isometry.dist_eq x y ▸ hrp.2.1 (E x) (E y), fun x ↦ hrp.2.2 (E x)⟩
  have hA₀ : ∀ a ∈ A₀, r₀ a ∈ A₀ := fun a ha ↦ by simpa [A₀, r₀] using hA (E a) ha
  let i₀ : A₀ → RationalUrysohn := fun a ↦ i ⟨E a.1, a.2⟩
  have hi₀ : Isometry i₀ := isometry_iff_dist_eq.mpr fun a₁ a₂ ↦ by
    simpa [i₀, Subtype.dist_eq, E.isometry.dist_eq] using hi.dist_eq ⟨E a₁.1, a₁.2⟩ ⟨E a₂.1, a₂.2⟩
  obtain ⟨j, hj, hjnear, hjcomm, hjdist⟩ := hU hε B₀ A₀ b₀ hb₀ hB₀ r₀ p₀ hrp₀ hA₀ i₀ hi₀
    (fun a ↦ by
      have hi_eq : i₀ ⟨r₀ a.1, hA₀ a.1 a.2⟩ = i ⟨r' (E a.1), hA (E a.1) a.2⟩ :=
        congrArg i (Subtype.ext (by simp [r₀]))
      simpa [i₀, hi_eq] using hcomm ⟨E a.1, a.2⟩)
    (fun a ↦ hdist ⟨E a.1, a.2⟩)
  refine ⟨fun x ↦ j (E.symm x), hj.comp E.symm.isometry, fun a ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have ha₀ : E.symm a.1 ∈ A₀ := by simp [A₀, a.2]
    have hi_eq : i₀ ⟨E.symm a.1, ha₀⟩ = i a :=
      congrArg i (Subtype.ext (E.apply_symm_apply a.1))
    simpa [hi_eq] using hjnear ⟨E.symm a.1, ha₀⟩
  · simpa [r₀] using hjcomm (E.symm x)
  · simpa [p₀] using hjdist (E.symm x)

/-! ### The Space $\mathcal{R}(\mathbb{U})$ of 1-Lipschitz Retractions and Its Topologies -/

/-- Bundled carrier $\mathcal{R}(\mathbb{U})$ of $1$-Lipschitz retractions on `CompleteUrysohn`. -/
@[ext]
structure LipschitzRetraction : Type where
  /-- Underlying function `CompleteUrysohn → CompleteUrysohn`. -/
  toFun : CompleteUrysohn → CompleteUrysohn
  lipschitz' : LipschitzWith 1 toFun
  idem' : ∀ x, toFun (toFun x) = toFun x

instance instCoeFunLipschitzRetraction :
    CoeFun LipschitzRetraction (fun _ ↦ CompleteUrysohn → CompleteUrysohn) where
  coe := LipschitzRetraction.toFun

namespace LipschitzRetraction

@[simp]
lemma coe_mk (f : CompleteUrysohn → CompleteUrysohn) (hlip : LipschitzWith 1 f)
    (hidem : ∀ x, f (f x) = f x) :
    ((⟨f, hlip, hidem⟩ : LipschitzRetraction) : CompleteUrysohn → CompleteUrysohn) = f := rfl

@[simp]
lemma coe_inj {R S : LipschitzRetraction} :
    (R : CompleteUrysohn → CompleteUrysohn) = S ↔ R = S :=
  ⟨LipschitzRetraction.ext, congrArg toFun⟩

lemma isLipschitzRetraction (R : LipschitzRetraction) : IsLipschitzRetraction R :=
  ⟨R.lipschitz', R.idem'⟩

lemma lipschitz (R : LipschitzRetraction) : LipschitzWith 1 R := R.lipschitz'

@[simp, grind =]
lemma idem (R : LipschitzRetraction) (x : CompleteUrysohn) : R (R x) = R x := R.idem' x

lemma continuous (R : LipschitzRetraction) : Continuous R := R.lipschitz'.continuous

lemma dist_le (R : LipschitzRetraction) (x y : CompleteUrysohn) : dist (R x) (R y) ≤ dist x y := by
  simpa using R.lipschitz'.dist_le_mul x y

lemma isClosed_range (R : LipschitzRetraction) : IsClosed (Set.range R) :=
  isClosed_range_of_continuous_retraction R.continuous R.idem

lemma isRetractionTriple (R : LipschitzRetraction) : IsRetractionTriple R (retractDist R) :=
  isRetractionTriple_retractDist R.lipschitz R.idem

/-- Identity $1$-Lipschitz retraction on `CompleteUrysohn`. -/
@[expose] def id : LipschitzRetraction := ⟨_root_.id, LipschitzWith.id, fun _ ↦ rfl⟩

@[simp, grind =]
lemma id_apply (x : CompleteUrysohn) : LipschitzRetraction.id x = x := rfl

/-- Constant $1$-Lipschitz retraction onto a point `c : CompleteUrysohn`. -/
@[expose] def const (c : CompleteUrysohn) : LipschitzRetraction :=
  ⟨fun _ ↦ c, (LipschitzWith.const c).weaken zero_le_one, fun _ ↦ rfl⟩

@[simp, grind =]
lemma const_apply (c x : CompleteUrysohn) : LipschitzRetraction.const c x = c := rfl

instance instInhabited : Inhabited LipschitzRetraction := ⟨LipschitzRetraction.id⟩

end LipschitzRetraction

/-- The set $\mathcal{U}(\mathbb{U})$ of universal and ultrahomogeneous $1$-Lipschitz retractions
on `CompleteUrysohn`. -/
@[expose] def UniversalRetractionSet : Set LipschitzRetraction :=
  {U | IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U}

lemma universalRetractionSet_def :
    UniversalRetractionSet =
      {U : LipschitzRetraction | IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U} := rfl

@[simp, grind =]
lemma mem_universalRetractionSet {U : LipschitzRetraction} :
    U ∈ UniversalRetractionSet ↔ IsUniversalRetraction U ∧ IsUltrahomogeneousRetraction U :=
  Iff.rfl

/-- The slice $\mathcal{R}(\mathbb{U}, F)$ of $1$-Lipschitz retractions with prescribed retract
`Set.range R = F`. -/
@[expose] def FixedRetractSet (F : Set CompleteUrysohn) : Set LipschitzRetraction :=
  {R | Set.range R = F}

lemma fixedRetractSet_def (F : Set CompleteUrysohn) :
    FixedRetractSet F = {R : LipschitzRetraction | Set.range R = F} := rfl

@[simp, grind =]
lemma mem_fixedRetractSet {F : Set CompleteUrysohn} {R : LipschitzRetraction} :
    R ∈ FixedRetractSet F ↔ Set.range R = F := Iff.rfl

/-- The set $\mathcal{U}(\mathbb{U}, F) = \mathcal{U}(\mathbb{U}) \cap \mathcal{R}(\mathbb{U}, F)$
of universal, ultrahomogeneous $1$-Lipschitz retractions with retract `F`. -/
@[expose] def UniversalFixedRetractSet (F : Set CompleteUrysohn) : Set LipschitzRetraction :=
  UniversalRetractionSet ∩ FixedRetractSet F

lemma universalFixedRetractSet_def (F : Set CompleteUrysohn) :
    UniversalFixedRetractSet F = UniversalRetractionSet ∩ FixedRetractSet F := rfl

@[simp, grind =]
lemma mem_universalFixedRetractSet {F : Set CompleteUrysohn} {R : LipschitzRetraction} :
    R ∈ UniversalFixedRetractSet F ↔
      (IsUniversalRetraction R ∧ IsUltrahomogeneousRetraction R) ∧ Set.range R = F := Iff.rfl

/-- Subtype subset $\mathcal{U}(\mathbb{U}, F) \subseteq \mathcal{R}(\mathbb{U}, F)$ inside the
subspace `FixedRetractSet F`. -/
@[expose] def UniversalFixedRetractSubtypeSet (F : Set CompleteUrysohn) :
    Set (FixedRetractSet F) :=
  {R | R.1 ∈ UniversalRetractionSet}

lemma universalFixedRetractSubtypeSet_def (F : Set CompleteUrysohn) :
    UniversalFixedRetractSubtypeSet F = {R : FixedRetractSet F | R.1 ∈ UniversalRetractionSet} :=
  rfl

@[simp, grind =]
lemma mem_universalFixedRetractSubtypeSet {F : Set CompleteUrysohn} {R : FixedRetractSet F} :
    R ∈ UniversalFixedRetractSubtypeSet F ↔ R.1 ∈ UniversalRetractionSet := Iff.rfl

/-- The family $T = \{U[\mathbb{U}] : U \in \mathcal{U}(\mathbb{U})\}$ of retracts of universal,
ultrahomogeneous $1$-Lipschitz retractions on `CompleteUrysohn`. -/
@[expose] def UniversalRetractFamily : Set (Set CompleteUrysohn) :=
  {F | ∃ U ∈ UniversalRetractionSet, Set.range U = F}

lemma universalRetractFamily_def :
    UniversalRetractFamily =
      {F : Set CompleteUrysohn | ∃ U ∈ UniversalRetractionSet, Set.range U = F} := rfl

@[simp, grind =]
lemma mem_universalRetractFamily {F : Set CompleteUrysohn} :
    F ∈ UniversalRetractFamily ↔ ∃ U ∈ UniversalRetractionSet, Set.range U = F := Iff.rfl

/-- Pointwise convergence topology $\tau_p$ on `LipschitzRetraction`, induced from the product
topology on `CompleteUrysohn → CompleteUrysohn`. -/
@[expose, instance_reducible]
noncomputable def pointwiseTopology : TopologicalSpace LipschitzRetraction :=
  TopologicalSpace.induced (fun R : LipschitzRetraction ↦ (R : CompleteUrysohn → CompleteUrysohn))
    inferInstance

lemma pointwiseTopology_def :
    pointwiseTopology =
      TopologicalSpace.induced (fun R : LipschitzRetraction ↦ (R : CompleteUrysohn →
        CompleteUrysohn))
        inferInstance := rfl

/-- Pointwise retract convergence topology $\tau_{pr}$ on `LipschitzRetraction`, induced by the
embedding `R ↦ (R, retractDist R)` into `(CompleteUrysohn → CompleteUrysohn) × (CompleteUrysohn →
  ℝ)`. -/
@[expose, instance_reducible]
noncomputable def pointwiseRetractTopology : TopologicalSpace LipschitzRetraction :=
  TopologicalSpace.induced
    (fun R : LipschitzRetraction ↦ ((R : CompleteUrysohn → CompleteUrysohn), retractDist R))
    inferInstance

lemma pointwiseRetractTopology_def :
    pointwiseRetractTopology =
      TopologicalSpace.induced
        (fun R : LipschitzRetraction ↦ ((R : CompleteUrysohn → CompleteUrysohn), retractDist R))
        inferInstance := rfl

/-- Uniform convergence topology $\tau_u$ on `LipschitzRetraction`, induced from
`UniformFun CompleteUrysohn CompleteUrysohn`. -/
@[expose, instance_reducible]
noncomputable def uniformTopology : TopologicalSpace LipschitzRetraction :=
  TopologicalSpace.induced
    (fun R : LipschitzRetraction ↦ UniformFun.ofFun (R : CompleteUrysohn → CompleteUrysohn))
    inferInstance

lemma uniformTopology_def :
    uniformTopology =
      TopologicalSpace.induced
        (fun R : LipschitzRetraction ↦ UniformFun.ofFun (R : CompleteUrysohn → CompleteUrysohn))
        inferInstance := rfl

/-- Subspace topology on `S : Set LipschitzRetraction` induced by a topology `τ` on
`LipschitzRetraction`. -/
@[expose, instance_reducible]
def subspaceTopology (τ : TopologicalSpace LipschitzRetraction) (S : Set LipschitzRetraction) :
    TopologicalSpace S := τ.induced Subtype.val

lemma subspaceTopology_def (τ : TopologicalSpace LipschitzRetraction)
    (S : Set LipschitzRetraction) : subspaceTopology τ S = τ.induced Subtype.val := rfl

/-- Basic open neighborhood $\mathcal{O}(U)_{X,\varepsilon}$ of `U` in the pointwise convergence
topology $\tau_p$. -/
@[expose] def basicPointwiseNhds (U : LipschitzRetraction) (X : Finset CompleteUrysohn)
    (ε : ℝ) : Set LipschitzRetraction :=
  {R | ∀ x ∈ X, dist (R x) (U x) < ε}

lemma basicPointwiseNhds_def (U : LipschitzRetraction) (X : Finset CompleteUrysohn) (ε : ℝ) :
    basicPointwiseNhds U X ε = {R : LipschitzRetraction | ∀ x ∈ X, dist (R x) (U x) < ε} := rfl

@[simp, grind =]
lemma mem_basicPointwiseNhds {U R : LipschitzRetraction} {X : Finset CompleteUrysohn} {ε : ℝ} :
    R ∈ basicPointwiseNhds U X ε ↔ ∀ x ∈ X, dist (R x) (U x) < ε := Iff.rfl

/-- Basic open neighborhood $W(U)_{X,\varepsilon}$ of `U` in the pointwise retract convergence
topology $\tau_{pr}$. -/
@[expose] def basicRetractNhds (U : LipschitzRetraction) (X : Finset CompleteUrysohn) (ε : ℝ) :
    Set LipschitzRetraction :=
  {R | ∀ x ∈ X, dist (R x) (U x) < ε ∧ |retractDist R x - retractDist U x| < ε}

lemma basicRetractNhds_def (U : LipschitzRetraction) (X : Finset CompleteUrysohn) (ε : ℝ) :
    basicRetractNhds U X ε = {R : LipschitzRetraction |
      ∀ x ∈ X, dist (R x) (U x) < ε ∧ |retractDist R x - retractDist U x| < ε} := rfl

@[simp, grind =]
lemma mem_basicRetractNhds {U R : LipschitzRetraction} {X : Finset CompleteUrysohn} {ε : ℝ} :
    R ∈ basicRetractNhds U X ε ↔
      ∀ x ∈ X, dist (R x) (U x) < ε ∧ |retractDist R x - retractDist U x| < ε := Iff.rfl

/-- Basic neighborhood $V(U)_\varepsilon$ of `U` in the uniform convergence topology $\tau_u$. -/
@[expose] def basicUniformNhds (U : LipschitzRetraction) (ε : ℝ) : Set LipschitzRetraction :=
  {R | ∀ x : CompleteUrysohn, dist (R x) (U x) < ε}

lemma basicUniformNhds_def (U : LipschitzRetraction) (ε : ℝ) :
    basicUniformNhds U ε =
      {R : LipschitzRetraction | ∀ x : CompleteUrysohn, dist (R x) (U x) < ε} :=
  rfl

@[simp, grind =]
lemma mem_basicUniformNhds {U R : LipschitzRetraction} {ε : ℝ} :
    R ∈ basicUniformNhds U ε ↔ ∀ x : CompleteUrysohn, dist (R x) (U x) < ε := Iff.rfl

end Papers.arxiv_2604_05813
