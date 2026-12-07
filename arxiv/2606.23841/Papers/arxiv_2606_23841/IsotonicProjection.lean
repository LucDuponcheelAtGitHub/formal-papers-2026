module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Boundary-Fixed Isotonic Regression and Orthogonal Projection onto Monotone Simplices

Euclidean metric projection onto endpoint-pinned monotone control-point sets and its exact
reduction to lower-dimensional bounded isotonic regression:

1. **Constrained isotonic regression sets and squared-error objective**: the bounded isotonic
   polytope `isotonicBoxSet m L U`, the endpoint-pinned isotonic polytope
   `isotonicEndpointBoxSet n L U`, the monotone control-point set `monotoneEndpointSet n L U`,
   their unconditional set equality `isotonicEndpointBoxSet_eq_monotoneEndpointSet`, and the
   squared Euclidean error objective `isotonicSqObj` (`isotonicSqObj_eq_norm_sub_sq`).
2. **Closedness, convexity, compactness, and Cartesian product projection decomposition**:
   topological and geometric permanence of `isotonicBoxSet` and `monotoneEndpointSet`, equivalence
   between `Optimization.metricProj` and `IsMinOn (isotonicSqObj a)` on nonempty closed convex sets
   (`eq_metricProj_iff_isMinOn_isotonicSqObj`), and decoupling of metric projection onto both the
   binary Euclidean product `monotoneEndpointProdSet` (`metricProj_monotoneEndpointProdSet`) and
   indexed `PiLp 2` products (`metricProj_productSet_monotoneEndpointSet`).
3. **Boundary-slicing maps and interior isotonic reduction**: interior coordinate extraction
   `interiorCoords`, endpoint extension `extendEndpoints`, feasible-set correspondence, exact
   three-term decomposition of the squared Euclidean objective (`isotonicSqObj_extendEndpoints`),
   two-way optimality equivalence between `(n + 1)`-variable endpoint-pinned isotonic regression
   and `(n - 1)`-variable bounded isotonic regression
   (`isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff`, `isMinOn_isotonicEndpointBoxSet_iff`),
   and the closed-form projection identity `metricProj_monotoneEndpointSet_eq_extendEndpoints`.
4. **Concrete pooling witness**: non-monotone `Fin 4` benchmark input `(-1, 4/5, 1/5, 2)` whose
   interior adjacent violators pool at `1/2` while boundary coordinates pin to `0` and `1`
   (`metricProj_monotoneEndpointSet_fin3_witness`).

## Main declarations

- `isotonicBoxSet`, `forall_castSucc_le_iff_monotone`, `mem_isotonicBoxSet_succ_iff`,
  `isotonicEndpointBoxSet`, `monotoneEndpointSet`,
  `isotonicEndpointBoxSet_eq_monotoneEndpointSet`, `isotonicSqObj`,
  `isotonicSqObj_eq_norm_sub_sq`.
- `isClosed_isotonicBoxSet`, `convex_isotonicBoxSet`, `isCompact_isotonicBoxSet`,
  `nonempty_isotonicBoxSet`, `isClosed_monotoneEndpointSet`, `convex_monotoneEndpointSet`,
  `isCompact_monotoneEndpointSet`, `nonempty_monotoneEndpointSet`,
  `eq_metricProj_iff_isMinOn_isotonicSqObj`, `isMinOn_isotonicSqObj_metricProj`.
- `monotoneEndpointProdSet`, `isClosed_monotoneEndpointProdSet`,
  `convex_monotoneEndpointProdSet`, `isCompact_monotoneEndpointProdSet`,
  `nonempty_monotoneEndpointProdSet`, `metricProj_monotoneEndpointProdSet`,
  `metricProj_productSet_monotoneEndpointSet`.
- `interiorCoords`, `extendEndpoints`, `interiorCoords_extendEndpoints`,
  `extendEndpoints_interiorCoords`, `interiorCoords_mem_isotonicBoxSet`,
  `extendEndpoints_mem_isotonicEndpointBoxSet_iff`, `isotonicSqObj_extendEndpoints`,
  `isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff`, `isMinOn_isotonicEndpointBoxSet_iff`,
  `metricProj_monotoneEndpointSet_eq_extendEndpoints`,
  `metricProj_isotonicEndpointBoxSet_eq_extendEndpoints`, `metricProj_monotoneEndpointSet_zero`,
  `metricProj_monotoneEndpointSet_last`, `interiorCoords_metricProj_monotoneEndpointSet`,
  `metricProj_monotoneEndpointSet_fin3_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`):

- Section 3.2 (`main.tex:336-347`) and Eq. (5) (`main.tex:247-252`): `monotoneEndpointSet`,
  `monotoneEndpointProdSet`, `metricProj_monotoneEndpointProdSet`,
  `metricProj_productSet_monotoneEndpointSet`.
- Problem (ISO) (`main.tex:350`): `isotonicBoxSet`, `isotonicEndpointBoxSet`,
  `isotonicEndpointBoxSet_eq_monotoneEndpointSet`, `isotonicSqObj`,
  `isotonicSqObj_eq_norm_sub_sq`, `eq_metricProj_iff_isMinOn_isotonicSqObj`.
- Proposition 1 (`main.tex:355-361`) and Eq. (10) (`main.tex:357-359`): `interiorCoords`,
  `extendEndpoints`, `extendEndpoints_mem_isotonicEndpointBoxSet_iff`,
  `interiorCoords_mem_isotonicBoxSet`, `isotonicSqObj_extendEndpoints`,
  `isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff`,
  `isMinOn_isotonicEndpointBoxSet_iff`, `metricProj_monotoneEndpointSet_eq_extendEndpoints`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Optimization
open scoped InnerProductSpace Topology

/-! ### Constrained isotonic regression sets and squared-error objectives -/

section FeasibleSetsAndObjective

/-- Equivalence between adjacent coordinate inequalities `x i.castSucc ≤ x i.succ` and full
monotonicity `i ≤ j → x i ≤ x j` on `EuclideanSpace ℝ (Fin (k + 1))`. -/
theorem forall_castSucc_le_iff_monotone {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (∀ i : Fin k, x i.castSucc ≤ x i.succ) ↔ ∀ i j : Fin (k + 1), i ≤ j → x i ≤ x j :=
  (Fin.monotone_iff_le_succ (f := fun i : Fin (k + 1) ↦ x i)).symm

/-- Bounded isotonic feasible set in `EuclideanSpace ℝ (Fin m)` consisting of vectors with
nondecreasing coordinates all lying in `Set.Icc L U`. -/
@[expose] def isotonicBoxSet (m : ℕ) (L U : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | (∀ i j : Fin m, i ≤ j → x i ≤ x j) ∧ ∀ i : Fin m, x i ∈ Set.Icc L U}

/-- Definitional unfolding of `isotonicBoxSet`. -/
theorem isotonicBoxSet_def (m : ℕ) (L U : ℝ) :
    isotonicBoxSet m L U =
      {x : EuclideanSpace ℝ (Fin m) |
        (∀ i j : Fin m, i ≤ j → x i ≤ x j) ∧ ∀ i : Fin m, x i ∈ Set.Icc L U} := rfl

/-- Membership characterization for `isotonicBoxSet`. -/
@[simp, grind =] theorem mem_isotonicBoxSet_iff {m : ℕ} {L U : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ isotonicBoxSet m L U ↔
      (∀ i j : Fin m, i ≤ j → x i ≤ x j) ∧ ∀ i : Fin m, x i ∈ Set.Icc L U := Iff.rfl

/-- Adjacent-inequality characterization of membership in `isotonicBoxSet (k + 1) L U`. -/
theorem mem_isotonicBoxSet_succ_iff {k : ℕ} {L U : ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))} :
    x ∈ isotonicBoxSet (k + 1) L U ↔
      (∀ i : Fin k, x i.castSucc ≤ x i.succ) ∧ ∀ i : Fin (k + 1), x i ∈ Set.Icc L U := by
  rw [mem_isotonicBoxSet_iff, ← forall_castSucc_le_iff_monotone]

/-- Endpoint-pinned bounded isotonic feasible set in `EuclideanSpace ℝ (Fin (n + 1))`, imposing
the boundary equalities `x 0 = L` and `x (Fin.last n) = U` on `isotonicBoxSet (n + 1) L U`. -/
@[expose]
def isotonicEndpointBoxSet (n : ℕ) (L U : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x ∈ isotonicBoxSet (n + 1) L U | x 0 = L ∧ x (Fin.last n) = U}

/-- Definitional unfolding of `isotonicEndpointBoxSet`. -/
theorem isotonicEndpointBoxSet_def (n : ℕ) (L U : ℝ) :
    isotonicEndpointBoxSet n L U =
      {x ∈ isotonicBoxSet (n + 1) L U | x 0 = L ∧ x (Fin.last n) = U} := rfl

/-- Membership characterization for `isotonicEndpointBoxSet`. -/
@[simp, grind =] theorem mem_isotonicEndpointBoxSet_iff {n : ℕ} {L U : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ isotonicEndpointBoxSet n L U ↔
      x ∈ isotonicBoxSet (n + 1) L U ∧ x 0 = L ∧ x (Fin.last n) = U := Iff.rfl

/-- Monotone control-point set in `EuclideanSpace ℝ (Fin (n + 1))` with pinned endpoints `x 0 = L`,
`x (Fin.last n) = U`, and adjacent ordering `x i.castSucc ≤ x i.succ` for all `i : Fin n`. -/
@[expose]
def monotoneEndpointSet (n : ℕ) (L U : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 = L ∧ x (Fin.last n) = U ∧ ∀ i : Fin n, x i.castSucc ≤ x i.succ}

/-- Definitional unfolding of `monotoneEndpointSet`. -/
theorem monotoneEndpointSet_def (n : ℕ) (L U : ℝ) :
    monotoneEndpointSet n L U =
      {x : EuclideanSpace ℝ (Fin (n + 1)) |
        x 0 = L ∧ x (Fin.last n) = U ∧ ∀ i : Fin n, x i.castSucc ≤ x i.succ} := rfl

/-- Membership characterization for `monotoneEndpointSet`. -/
@[simp, grind =] theorem mem_monotoneEndpointSet_iff {n : ℕ} {L U : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ monotoneEndpointSet n L U ↔
      x 0 = L ∧ x (Fin.last n) = U ∧ ∀ i : Fin n, x i.castSucc ≤ x i.succ := Iff.rfl

/-- Unconditional equality between `isotonicEndpointBoxSet n L U` and `monotoneEndpointSet n L U`:
once `x 0 = L`, `x (Fin.last n) = U`, and `x` is nondecreasing, the box bounds `L ≤ x i ≤ U` hold
automatically for every coordinate `i : Fin (n + 1)`. -/
theorem isotonicEndpointBoxSet_eq_monotoneEndpointSet (n : ℕ) (L U : ℝ) :
    isotonicEndpointBoxSet n L U = monotoneEndpointSet n L U := by
  ext x
  rw [mem_isotonicEndpointBoxSet_iff, mem_isotonicBoxSet_succ_iff, mem_monotoneEndpointSet_iff]
  refine ⟨fun ⟨⟨hmono, _⟩, hx0, hxn⟩ ↦ ⟨hx0, hxn, hmono⟩, fun ⟨hx0, hxn, hadj⟩ ↦ ?_⟩
  have hmono : ∀ i j : Fin (n + 1), i ≤ j → x i ≤ x j :=
    (forall_castSucc_le_iff_monotone x).mp hadj
  refine ⟨⟨hadj, fun i ↦ ⟨?_, ?_⟩⟩, hx0, hxn⟩
  · rw [← hx0]
    exact hmono 0 i (Fin.zero_le i)
  · rw [← hxn]
    exact hmono i (Fin.last n) (Fin.le_last i)

/-- Squared Euclidean error objective `∑ i, (a i - x i) ^ 2` of isotonic regression on
`EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def isotonicSqObj {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, (a i - x i) ^ 2

/-- Definitional unfolding of `isotonicSqObj`. -/
theorem isotonicSqObj_def {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) :
    isotonicSqObj a x = ∑ i : Fin m, (a i - x i) ^ 2 := rfl

/-- Coordinate-sum evaluation of `isotonicSqObj`. -/
@[simp, grind =] theorem isotonicSqObj_apply {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) :
    isotonicSqObj a x = ∑ i : Fin m, (a i - x i) ^ 2 := rfl

/-- The isotonic squared-error objective `isotonicSqObj a x` equals the squared `L²` norm
`‖a - x‖ ^ 2`. -/
theorem isotonicSqObj_eq_norm_sub_sq {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) :
    isotonicSqObj a x = ‖a - x‖ ^ 2 := by
  rw [isotonicSqObj_apply, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

end FeasibleSetsAndObjective

/-! ### Topological, convexity, and metric-projection properties -/

section GeometryAndProjection

/-- `isotonicBoxSet m L U` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_isotonicBoxSet (m : ℕ) (L U : ℝ) : IsClosed (isotonicBoxSet m L U) := by
  have hcoord : ∀ i : Fin m, Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i
  have heq : isotonicBoxSet m L U =
      (⋂ (i : Fin m) (j : Fin m) (_ : i ≤ j), {x | x i ≤ x j}) ∩
        ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) ⁻¹' Set.Icc L U := by
    ext x
    simp [isotonicBoxSet_def]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (hcoord i) (hcoord j)).inter
      (isClosed_iInter fun i ↦ isClosed_Icc.preimage (hcoord i))

/-- `isotonicBoxSet m L U` is convex over `ℝ`. -/
theorem convex_isotonicBoxSet (m : ℕ) (L U : ℝ) : Convex ℝ (isotonicBoxSet m L U) := by
  intro x hx y hy a b ha hb hab
  rw [mem_isotonicBoxSet_iff] at hx hy ⊢
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · change a * x i + b * y i ≤ a * x j + b * y j
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hy.1 i j hij) hb)
  · exact convex_Icc L U (hx.2 i) (hy.2 i) ha hb hab

/-- `isotonicBoxSet m L U` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_isotonicBoxSet (m : ℕ) (L U : ℝ) : IsCompact (isotonicBoxSet m L U) := by
  set M := max |L| |U|
  have hsub : isotonicBoxSet m L U ⊆ Metric.closedBall 0 (Real.sqrt (m * M ^ 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM_nonneg : 0 ≤ (m : ℝ) * M ^ 2 := by positivity
    rw [← Real.sqrt_sq (norm_nonneg x)]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin m, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin m, M ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := hx.2 i
          have habs : |x i| ≤ M := abs_le.mpr
            ⟨by linarith [neg_abs_le L, le_max_left |L| |U|, hxi.1],
             by linarith [le_abs_self U, le_max_right |L| |U|, hxi.2]⟩
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (m : ℝ) * M ^ 2 := by simp
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_isotonicBoxSet m L U)
    (Metric.isBounded_closedBall.subset hsub)

/-- When `L ≤ U`, `isotonicBoxSet m L U` is nonempty (witnessed by the constant vector
with all entries equal to `L`). -/
theorem nonempty_isotonicBoxSet {m : ℕ} {L U : ℝ} (hLU : L ≤ U) :
    (isotonicBoxSet m L U).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin m ↦ L),
    ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, hLU⟩⟩⟩

/-- `monotoneEndpointSet n L U` is closed in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isClosed_monotoneEndpointSet (n : ℕ) (L U : ℝ) : IsClosed (monotoneEndpointSet n L U) := by
  rw [← isotonicEndpointBoxSet_eq_monotoneEndpointSet]
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hn : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x (Fin.last n)) :=
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have heq : isotonicEndpointBoxSet n L U =
      isotonicBoxSet (n + 1) L U ∩ ({x | x 0 = L} ∩ {x | x (Fin.last n) = U}) := rfl
  rw [heq]
  exact (isClosed_isotonicBoxSet (n + 1) L U).inter
    ((isClosed_eq h0 continuous_const).inter (isClosed_eq hn continuous_const))

/-- `monotoneEndpointSet n L U` is convex over `ℝ`. -/
theorem convex_monotoneEndpointSet (n : ℕ) (L U : ℝ) : Convex ℝ (monotoneEndpointSet n L U) := by
  rw [← isotonicEndpointBoxSet_eq_monotoneEndpointSet]
  intro x hx y hy a b ha hb hab
  refine ⟨convex_isotonicBoxSet (n + 1) L U hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · change a * x 0 + b * y 0 = L
    rw [hx.2.1, hy.2.1]
    calc a * L + b * L = (a + b) * L := by ring
      _ = L := by rw [hab, one_mul]
  · change a * x (Fin.last n) + b * y (Fin.last n) = U
    rw [hx.2.2, hy.2.2]
    calc a * U + b * U = (a + b) * U := by ring
      _ = U := by rw [hab, one_mul]

/-- `monotoneEndpointSet n L U` is compact in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isCompact_monotoneEndpointSet (n : ℕ) (L U : ℝ) :
    IsCompact (monotoneEndpointSet n L U) := by
  refine (isCompact_isotonicBoxSet (n + 1) L U).of_isClosed_subset
    (isClosed_monotoneEndpointSet n L U) ?_
  rw [← isotonicEndpointBoxSet_eq_monotoneEndpointSet]
  exact fun _ hx ↦ hx.1

/-- For `1 ≤ n` and `L ≤ U`, `monotoneEndpointSet n L U` is nonempty. -/
theorem nonempty_monotoneEndpointSet {n : ℕ} (hn : 1 ≤ n) {L U : ℝ} (hLU : L ≤ U) :
    (monotoneEndpointSet n L U).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then L else U), ?_⟩
  rw [mem_monotoneEndpointSet_iff]
  have hlast : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hval
    omega
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · change (if (0 : Fin (n + 1)) = 0 then L else U) = L
    exact ite_eq_left rfl
  · change (if (Fin.last n : Fin (n + 1)) = 0 then L else U) = U
    exact ite_eq_right hlast
  · change (if i.castSucc = 0 then L else U) ≤ (if i.succ = 0 then L else U)
    rw [ite_eq_right (Fin.succ_ne_zero i)]
    split_ifs
    · exact hLU
    · exact le_rfl

/-- Characterization of `Optimization.metricProj Ω a` on a nonempty closed convex subset `Ω` of
`EuclideanSpace ℝ (Fin m)` as the unique minimizer of `isotonicSqObj a` over `Ω`. -/
theorem eq_metricProj_iff_isMinOn_isotonicSqObj {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (a x : EuclideanSpace ℝ (Fin m)) :
    x = metricProj Ω a ↔ x ∈ Ω ∧ IsMinOn (isotonicSqObj a) Ω x := by
  rw [eq_metricProj_iff hne hclosed hconv]
  refine ⟨fun ⟨hx, hvi⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨hx, hmin⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · change isotonicSqObj a x ≤ isotonicSqObj a y
    rw [isotonicSqObj_eq_norm_sub_sq, isotonicSqObj_eq_norm_sub_sq,
      show a - y = (a - x) - (y - x) by abel, norm_sub_sq_real (a - x) (y - x)]
    have hle := hvi y hy
    have hnn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    linarith
  · set p := metricProj Ω a
    have hp : p ∈ Ω := metricProj_mem hne hclosed hconv a
    have hp_vi : ⟪a - p, x - p⟫_ℝ ≤ 0 := inner_sub_metricProj_le_zero hne hclosed hconv a hx
    have hmin_p : isotonicSqObj a x ≤ isotonicSqObj a p := hmin hp
    rw [isotonicSqObj_eq_norm_sub_sq, isotonicSqObj_eq_norm_sub_sq,
      show a - x = (a - p) - (x - p) by abel, norm_sub_sq_real (a - p) (x - p)] at hmin_p
    have hsq_nonpos : ‖x - p‖ ^ 2 ≤ 0 := by linarith
    have hnorm_zero : ‖x - p‖ = 0 := by
      nlinarith [norm_nonneg (x - p)]
    have hxp : x = p := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    rw [hxp]
    exact inner_sub_metricProj_le_zero hne hclosed hconv a hy

/-- On a nonempty closed convex set `Ω`, `Optimization.metricProj Ω a` minimizes
`isotonicSqObj a` over `Ω`. -/
theorem isMinOn_isotonicSqObj_metricProj {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (a : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (isotonicSqObj a) Ω (metricProj Ω a) :=
  ((eq_metricProj_iff_isMinOn_isotonicSqObj hne hclosed hconv a (metricProj Ω a)).mp rfl).2

/-! ### Cartesian product projection decomposition -/

/-- Binary `L²` Cartesian product `{p | p.fst ∈ monotoneEndpointSet n Lx Ux ∧
p.snd ∈ monotoneEndpointSet n Lz Uz}` of two endpoint-pinned monotone control-point sets. -/
@[expose]
def monotoneEndpointProdSet (n : ℕ) (Lx Ux Lz Uz : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :=
  {p | p.fst ∈ monotoneEndpointSet n Lx Ux ∧ p.snd ∈ monotoneEndpointSet n Lz Uz}

/-- Definitional unfolding of `monotoneEndpointProdSet`. -/
theorem monotoneEndpointProdSet_def (n : ℕ) (Lx Ux Lz Uz : ℝ) :
    monotoneEndpointProdSet n Lx Ux Lz Uz =
      {p : WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) |
        p.fst ∈ monotoneEndpointSet n Lx Ux ∧ p.snd ∈ monotoneEndpointSet n Lz Uz} := rfl

/-- Membership characterization for `monotoneEndpointProdSet`. -/
@[simp, grind =] theorem mem_monotoneEndpointProdSet_iff {n : ℕ} {Lx Ux Lz Uz : ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))} :
    p ∈ monotoneEndpointProdSet n Lx Ux Lz Uz ↔
      p.fst ∈ monotoneEndpointSet n Lx Ux ∧ p.snd ∈ monotoneEndpointSet n Lz Uz := Iff.rfl

/-- `monotoneEndpointProdSet n Lx Ux Lz Uz` is closed in the `L²` product space. -/
theorem isClosed_monotoneEndpointProdSet (n : ℕ) (Lx Ux Lz Uz : ℝ) :
    IsClosed (monotoneEndpointProdSet n Lx Ux Lz Uz) := by
  have hfst : Continuous (fun p :
      WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦ p.fst) :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))).continuous
  have hsnd : Continuous (fun p :
      WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦ p.snd) :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1)))).continuous
  exact ((isClosed_monotoneEndpointSet n Lx Ux).preimage hfst).inter
    ((isClosed_monotoneEndpointSet n Lz Uz).preimage hsnd)

/-- `monotoneEndpointProdSet n Lx Ux Lz Uz` is convex over `ℝ`. -/
theorem convex_monotoneEndpointProdSet (n : ℕ) (Lx Ux Lz Uz : ℝ) :
    Convex ℝ (monotoneEndpointProdSet n Lx Ux Lz Uz) :=
  fun _ hp _ hq _ _ ha hb hab ↦
    ⟨convex_monotoneEndpointSet n Lx Ux hp.1 hq.1 ha hb hab,
     convex_monotoneEndpointSet n Lz Uz hp.2 hq.2 ha hb hab⟩

/-- `monotoneEndpointProdSet n Lx Ux Lz Uz` is compact in the `L²` product space. -/
theorem isCompact_monotoneEndpointProdSet (n : ℕ) (Lx Ux Lz Uz : ℝ) :
    IsCompact (monotoneEndpointProdSet n Lx Ux Lz Uz) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))
  have heq : monotoneEndpointProdSet n Lx Ux Lz Uz =
      e.symm '' (monotoneEndpointSet n Lx Ux ×ˢ monotoneEndpointSet n Lz Uz) := by
    ext p
    refine ⟨fun hp ↦ ⟨(p.fst, p.snd), hp, rfl⟩, ?_⟩
    rintro ⟨⟨x, z⟩, hxz, rfl⟩
    exact hxz
  rw [heq]
  exact ((isCompact_monotoneEndpointSet n Lx Ux).prod
    (isCompact_monotoneEndpointSet n Lz Uz)).image e.symm.continuous

/-- For `1 ≤ n`, `Lx ≤ Ux`, and `Lz ≤ Uz`, `monotoneEndpointProdSet n Lx Ux Lz Uz` is nonempty. -/
theorem nonempty_monotoneEndpointProdSet {n : ℕ} (hn : 1 ≤ n)
    {Lx Ux Lz Uz : ℝ} (hLxU : Lx ≤ Ux) (hLzU : Lz ≤ Uz) :
    (monotoneEndpointProdSet n Lx Ux Lz Uz).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_monotoneEndpointSet hn hLxU
  obtain ⟨z, hz⟩ := nonempty_monotoneEndpointSet hn hLzU
  exact ⟨WithLp.toLp 2 (x, z), hx, hz⟩

/-- Euclidean metric projection onto `monotoneEndpointProdSet n Lx Ux Lz Uz` decouples into the
componentwise projections onto `monotoneEndpointSet n Lx Ux` and `monotoneEndpointSet n Lz Uz`. -/
theorem metricProj_monotoneEndpointProdSet {n : ℕ} (hn : 1 ≤ n)
    {Lx Ux Lz Uz : ℝ} (hLxU : Lx ≤ Ux) (hLzU : Lz ≤ Uz)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :
    metricProj (monotoneEndpointProdSet n Lx Ux Lz Uz) p =
      WithLp.toLp 2
        (metricProj (monotoneEndpointSet n Lx Ux) p.fst,
         metricProj (monotoneEndpointSet n Lz Uz) p.snd) := by
  symm
  rw [eq_metricProj_iff (nonempty_monotoneEndpointProdSet hn hLxU hLzU)
    (isClosed_monotoneEndpointProdSet n Lx Ux Lz Uz)
    (convex_monotoneEndpointProdSet n Lx Ux Lz Uz)]
  refine ⟨⟨metricProj_mem (nonempty_monotoneEndpointSet hn hLxU)
      (isClosed_monotoneEndpointSet n Lx Ux) (convex_monotoneEndpointSet n Lx Ux) p.fst,
    metricProj_mem (nonempty_monotoneEndpointSet hn hLzU)
      (isClosed_monotoneEndpointSet n Lz Uz) (convex_monotoneEndpointSet n Lz Uz) p.snd⟩,
    fun q hq ↦ ?_⟩
  rw [WithLp.prod_inner_apply]
  exact add_nonpos
    (inner_sub_metricProj_le_zero (nonempty_monotoneEndpointSet hn hLxU)
      (isClosed_monotoneEndpointSet n Lx Ux) (convex_monotoneEndpointSet n Lx Ux) p.fst hq.1)
    (inner_sub_metricProj_le_zero (nonempty_monotoneEndpointSet hn hLzU)
      (isClosed_monotoneEndpointSet n Lz Uz) (convex_monotoneEndpointSet n Lz Uz) p.snd hq.2)

/-- Coordinatewise decoupling of `metricProj` onto an indexed `PiLp 2` product of
`monotoneEndpointSet` factors via `Optimization.metricProj_productSet`. -/
theorem metricProj_productSet_monotoneEndpointSet {ι : Type*} [Fintype ι] {n : ℕ} (hn : 1 ≤ n)
    {L U : ι → ℝ} (hLU : ∀ k, L k ≤ U k)
    (x : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin (n + 1)))) (k : ι) :
    metricProj (productSet (fun j ↦ monotoneEndpointSet n (L j) (U j))) x k =
      metricProj (monotoneEndpointSet n (L k) (U k)) (x k) :=
  metricProj_productSet (fun j ↦ nonempty_monotoneEndpointSet hn (hLU j))
    (fun j ↦ isClosed_monotoneEndpointSet n (L j) (U j))
    (fun j ↦ convex_monotoneEndpointSet n (L j) (U j)) x k

end GeometryAndProjection

/-! ### Boundary-slicing maps and interior isotonic reduction -/

section BoundarySlicingAndReduction

/-- Extraction of the `(n - 1)` interior coordinates `(a 1, ..., a (n - 1))` from a vector
`a : EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose]
def interiorCoords {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 (fun i : Fin (n - 1) ↦ a ⟨i.val + 1, by omega⟩)

/-- Definitional unfolding of `interiorCoords`. -/
theorem interiorCoords_def {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    interiorCoords a = WithLp.toLp 2 (fun i : Fin (n - 1) ↦ a ⟨i.val + 1, by omega⟩) := rfl

/-- Coordinate evaluation of `interiorCoords`. -/
@[simp, grind =] theorem interiorCoords_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n - 1)) :
    interiorCoords a i = a ⟨i.val + 1, by omega⟩ := rfl

/-- Extension of an interior vector `y : EuclideanSpace ℝ (Fin (n - 1))` to
`EuclideanSpace ℝ (Fin (n + 1))` by pinning coordinate `0` to `L` and coordinate `n` to `U`. -/
@[expose]
def extendEndpoints {n : ℕ} (L U : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦
    if h0 : i.val = 0 then L
    else if hn : i.val = n then U
    else y ⟨i.val - 1, by omega⟩)

/-- Definitional unfolding of `extendEndpoints`. -/
theorem extendEndpoints_def {n : ℕ} (L U : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    extendEndpoints L U y =
      WithLp.toLp 2 (fun i : Fin (n + 1) ↦
        if h0 : i.val = 0 then L
        else if hn : i.val = n then U
        else y ⟨i.val - 1, by omega⟩) := rfl

/-- At index `0`, `extendEndpoints L U y` evaluates to `L`. -/
@[simp, grind =] theorem extendEndpoints_zero {n : ℕ} (L U : ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    extendEndpoints L U y 0 = L := by
  simp [extendEndpoints_def]

/-- For `1 ≤ n`, at index `Fin.last n`, `extendEndpoints L U y` evaluates to `U`. -/
@[simp, grind =] theorem extendEndpoints_last {n : ℕ} (hn : 1 ≤ n) (L U : ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    extendEndpoints L U y (Fin.last n) = U := by
  have hne : (n : ℕ) ≠ 0 := by omega
  simp [extendEndpoints_def, hne]

/-- At any interior index `⟨j.val + 1, hj⟩` for `j : Fin (n - 1)`,
`extendEndpoints L U y` evaluates to `y j`. -/
@[simp, grind =] theorem extendEndpoints_interior {n : ℕ} (L U : ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (j : Fin (n - 1)) (hj : j.val + 1 < n + 1) :
    extendEndpoints L U y ⟨j.val + 1, hj⟩ = y j := by
  have hjn : j.val + 1 ≠ n := by omega
  simp [extendEndpoints_def, hjn]

/-- Left-inverse identity: extracting interior coordinates from `extendEndpoints L U y` recovers
`y`. -/
@[simp, grind =] theorem interiorCoords_extendEndpoints {n : ℕ} (L U : ℝ)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    interiorCoords (extendEndpoints L U y) = y := by
  ext j
  simp

/-- Right-inverse identity on boundary-pinned vectors: when `1 ≤ n`, `x 0 = L`, and
`x (Fin.last n) = U`, extending `interiorCoords x` by `(L, U)` recovers `x`. -/
theorem extendEndpoints_interiorCoords {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : x 0 = L) (hxn : x (Fin.last n) = U) :
    extendEndpoints L U (interiorCoords x) = x := by
  ext ⟨i, hi⟩
  by_cases h0 : i = 0
  · subst h0
    simpa using hx0.symm
  · by_cases hin : i = n
    · subst hin
      change extendEndpoints L U (interiorCoords x) (Fin.last i) = x (Fin.last i)
      rw [extendEndpoints_last hn, hxn]
    · have him1 : i - 1 < n - 1 := by omega
      have hidx : (⟨i, hi⟩ : Fin (n + 1)) = ⟨(⟨i - 1, him1⟩ : Fin (n - 1)).val + 1, by omega⟩ := by
        ext
        dsimp
        omega
      rw [hidx, extendEndpoints_interior, interiorCoords_apply]

/-- Restricting any vector in `isotonicEndpointBoxSet n L U` to its interior coordinates produces
a feasible point of `isotonicBoxSet (n - 1) L U`. -/
theorem interiorCoords_mem_isotonicBoxSet {n : ℕ} {L U : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ isotonicEndpointBoxSet n L U) :
    interiorCoords x ∈ isotonicBoxSet (n - 1) L U := by
  rw [mem_isotonicBoxSet_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [interiorCoords_apply, interiorCoords_apply]
    exact hx.1.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hij) 1))
  · rw [interiorCoords_apply]
    exact hx.1.2 ⟨i.val + 1, by omega⟩

/-- Feasible-set correspondence for endpoint extension: for `1 ≤ n` and `L ≤ U`,
`extendEndpoints L U y` belongs to `isotonicEndpointBoxSet n L U` if and only if `y` belongs to
`isotonicBoxSet (n - 1) L U`. -/
theorem extendEndpoints_mem_isotonicEndpointBoxSet_iff {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    (hLU : L ≤ U) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    extendEndpoints L U y ∈ isotonicEndpointBoxSet n L U ↔ y ∈ isotonicBoxSet (n - 1) L U := by
  refine ⟨fun h ↦ ?_, fun hy ↦ ?_⟩
  · simpa using interiorCoords_mem_isotonicBoxSet h
  · rw [isotonicEndpointBoxSet_eq_monotoneEndpointSet, mem_monotoneEndpointSet_iff]
    refine ⟨extendEndpoints_zero L U y, extendEndpoints_last hn L U y, fun i ↦ ?_⟩
    by_cases hi0 : i.val = 0
    · have hcast : i.castSucc = 0 := Fin.ext hi0
      rw [hcast, extendEndpoints_zero]
      by_cases hn1 : n = 1
      · have hsucc : i.succ = Fin.last n := Fin.ext (by simp [Fin.val_succ, hi0, hn1])
        rw [hsucc, extendEndpoints_last hn]
        exact hLU
      · have h0lt : 0 < n - 1 := by omega
        have hsucc : i.succ = ⟨(⟨0, h0lt⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ, hi0])
        rw [hsucc, extendEndpoints_interior]
        exact (hy.2 ⟨0, h0lt⟩).1
    · have him1 : i.val - 1 < n - 1 := by omega
      have hcast : i.castSucc = ⟨(⟨i.val - 1, him1⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcast, extendEndpoints_interior]
      by_cases hisucc : i.val + 1 = n
      · have hsucc : i.succ = Fin.last n := Fin.ext (by simp [Fin.val_succ, hisucc])
        rw [hsucc, extendEndpoints_last hn]
        exact (hy.2 ⟨i.val - 1, him1⟩).2
      · have hi_lt : i.val < n - 1 := by omega
        have hsucc : i.succ = ⟨(⟨i.val, hi_lt⟩ : Fin (n - 1)).val + 1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ])
        rw [hsucc, extendEndpoints_interior]
        exact hy.1 ⟨i.val - 1, him1⟩ ⟨i.val, hi_lt⟩ (Fin.mk_le_mk.mpr (by omega))

/-- Exact three-term decomposition of `isotonicSqObj a (extendEndpoints L U y)` for `1 ≤ n` into
the boundary residuals `(a 0 - L) ^ 2` and `(a (Fin.last n) - U) ^ 2` plus the `(n - 1)`-variable
interior objective `isotonicSqObj (interiorCoords a) y`. -/
theorem isotonicSqObj_extendEndpoints {n : ℕ} (hn : 1 ≤ n) (L U : ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    isotonicSqObj a (extendEndpoints L U y) =
      (a 0 - L) ^ 2 + isotonicSqObj (interiorCoords a) y + (a (Fin.last n) - U) ^ 2 := by
  revert a y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro a y
  have hk1 : 1 ≤ k + 1 := by omega
  rw [isotonicSqObj_apply, isotonicSqObj_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    Fin.castSucc_zero, extendEndpoints_zero, extendEndpoints_last hk1]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_eq : (j.succ.castSucc : Fin (k + 1 + 1)) = ⟨j.val + 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hj_eq, extendEndpoints_interior]
  rfl

/-- Two-way optimality equivalence under `extendEndpoints`: for `1 ≤ n` and `L ≤ U`,
`extendEndpoints L U y` solves the `(n + 1)`-variable endpoint-pinned isotonic regression problem
for `a` if and only if `y` solves the `(n - 1)`-variable bounded isotonic regression problem for
`interiorCoords a`. -/
theorem isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    (hLU : L ≤ U) (a : EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    (extendEndpoints L U y ∈ isotonicEndpointBoxSet n L U ∧
      IsMinOn (isotonicSqObj a) (isotonicEndpointBoxSet n L U) (extendEndpoints L U y)) ↔
    (y ∈ isotonicBoxSet (n - 1) L U ∧
      IsMinOn (isotonicSqObj (interiorCoords a)) (isotonicBoxSet (n - 1) L U) y) := by
  rw [extendEndpoints_mem_isotonicEndpointBoxSet_iff hn hLU y]
  refine and_congr_right fun hy ↦ ⟨fun hmin z hz ↦ ?_, fun hmin x hx ↦ ?_⟩
  · have hzeg : extendEndpoints L U z ∈ isotonicEndpointBoxSet n L U :=
      (extendEndpoints_mem_isotonicEndpointBoxSet_iff hn hLU z).mpr hz
    have hle : isotonicSqObj a (extendEndpoints L U y) ≤
        isotonicSqObj a (extendEndpoints L U z) := hmin hzeg
    rw [isotonicSqObj_extendEndpoints hn L U a y,
      isotonicSqObj_extendEndpoints hn L U a z] at hle
    change isotonicSqObj (interiorCoords a) y ≤ isotonicSqObj (interiorCoords a) z
    linarith
  · have hx_int : interiorCoords x ∈ isotonicBoxSet (n - 1) L U :=
      interiorCoords_mem_isotonicBoxSet hx
    have hx_eq : extendEndpoints L U (interiorCoords x) = x :=
      extendEndpoints_interiorCoords hn hx.2.1 hx.2.2
    have hle : isotonicSqObj (interiorCoords a) y ≤
        isotonicSqObj (interiorCoords a) (interiorCoords x) := hmin hx_int
    change isotonicSqObj a (extendEndpoints L U y) ≤ isotonicSqObj a x
    rw [← hx_eq, isotonicSqObj_extendEndpoints hn L U a y,
      isotonicSqObj_extendEndpoints hn L U a (interiorCoords x)]
    linarith

/-- Full characterization of optimal solutions `x` of the `(n + 1)`-variable endpoint-pinned
isotonic regression problem in terms of endpoint pinning `x 0 = L`, `x (Fin.last n) = U` and
optimality of `interiorCoords x` on `isotonicBoxSet (n - 1) L U`. -/
theorem isMinOn_isotonicEndpointBoxSet_iff {n : ℕ} (hn : 1 ≤ n) {L U : ℝ} (hLU : L ≤ U)
    (a x : EuclideanSpace ℝ (Fin (n + 1))) :
    (x ∈ isotonicEndpointBoxSet n L U ∧
      IsMinOn (isotonicSqObj a) (isotonicEndpointBoxSet n L U) x) ↔
    x 0 = L ∧ x (Fin.last n) = U ∧
      interiorCoords x ∈ isotonicBoxSet (n - 1) L U ∧
      IsMinOn (isotonicSqObj (interiorCoords a)) (isotonicBoxSet (n - 1) L U)
        (interiorCoords x) := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun ⟨hx0, hxn, hint_mem, hint_min⟩ ↦ ?_⟩
  · have hx_eq : extendEndpoints L U (interiorCoords x) = x :=
      extendEndpoints_interiorCoords hn hx.2.1 hx.2.2
    refine ⟨hx.2.1, hx.2.2,
      (isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff hn hLU a (interiorCoords x)).mp ?_⟩
    rwa [hx_eq]
  · have hx_eq : extendEndpoints L U (interiorCoords x) = x :=
      extendEndpoints_interiorCoords hn hx0 hxn
    rw [← hx_eq]
    exact (isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff hn hLU a (interiorCoords x)).mpr
      ⟨hint_mem, hint_min⟩

/-- Orthogonal projection onto `monotoneEndpointSet n L U` equals `extendEndpoints L U` applied to
the `(n - 1)`-variable bounded isotonic projection of `interiorCoords a`. -/
theorem metricProj_monotoneEndpointSet_eq_extendEndpoints {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    (hLU : L ≤ U) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    metricProj (monotoneEndpointSet n L U) a =
      extendEndpoints L U (metricProj (isotonicBoxSet (n - 1) L U) (interiorCoords a)) := by
  set yStar := metricProj (isotonicBoxSet (n - 1) L U) (interiorCoords a)
  have hyStar : yStar ∈ isotonicBoxSet (n - 1) L U ∧
      IsMinOn (isotonicSqObj (interiorCoords a)) (isotonicBoxSet (n - 1) L U) yStar :=
    (eq_metricProj_iff_isMinOn_isotonicSqObj (nonempty_isotonicBoxSet hLU)
      (isClosed_isotonicBoxSet (n - 1) L U) (convex_isotonicBoxSet (n - 1) L U)
      (interiorCoords a) yStar).mp rfl
  have hext : extendEndpoints L U yStar ∈ monotoneEndpointSet n L U ∧
      IsMinOn (isotonicSqObj a) (monotoneEndpointSet n L U) (extendEndpoints L U yStar) := by
    rw [← isotonicEndpointBoxSet_eq_monotoneEndpointSet]
    exact (isMinOn_isotonicEndpointBoxSet_extendEndpoints_iff hn hLU a yStar).mpr hyStar
  exact ((eq_metricProj_iff_isMinOn_isotonicSqObj (nonempty_monotoneEndpointSet hn hLU)
    (isClosed_monotoneEndpointSet n L U) (convex_monotoneEndpointSet n L U) a
    (extendEndpoints L U yStar)).mpr hext).symm

/-- Orthogonal projection onto `isotonicEndpointBoxSet n L U` equals `extendEndpoints L U` applied
to the `(n - 1)`-variable bounded isotonic projection of `interiorCoords a`. -/
theorem metricProj_isotonicEndpointBoxSet_eq_extendEndpoints {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    (hLU : L ≤ U) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    metricProj (isotonicEndpointBoxSet n L U) a =
      extendEndpoints L U (metricProj (isotonicBoxSet (n - 1) L U) (interiorCoords a)) := by
  rw [isotonicEndpointBoxSet_eq_monotoneEndpointSet]
  exact metricProj_monotoneEndpointSet_eq_extendEndpoints hn hLU a

/-- For `1 ≤ n` and `L ≤ U`, the `0`-th coordinate of `metricProj (monotoneEndpointSet n L U) a`
equals `L`. -/
@[simp, grind =] theorem metricProj_monotoneEndpointSet_zero {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    (hLU : L ≤ U) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    metricProj (monotoneEndpointSet n L U) a 0 = L := by
  rw [metricProj_monotoneEndpointSet_eq_extendEndpoints hn hLU a, extendEndpoints_zero]

/-- For `1 ≤ n` and `L ≤ U`, the `Fin.last n` coordinate of
`metricProj (monotoneEndpointSet n L U) a` equals `U`. -/
@[simp, grind =] theorem metricProj_monotoneEndpointSet_last {n : ℕ} (hn : 1 ≤ n) {L U : ℝ}
    (hLU : L ≤ U) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    metricProj (monotoneEndpointSet n L U) a (Fin.last n) = U := by
  rw [metricProj_monotoneEndpointSet_eq_extendEndpoints hn hLU a, extendEndpoints_last hn]

/-- For `1 ≤ n` and `L ≤ U`, extracting interior coordinates from
`metricProj (monotoneEndpointSet n L U) a` yields the `(n - 1)`-variable bounded isotonic
projection of `interiorCoords a`. -/
@[simp, grind =] theorem interiorCoords_metricProj_monotoneEndpointSet {n : ℕ} (hn : 1 ≤ n)
    {L U : ℝ} (hLU : L ≤ U) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    interiorCoords (metricProj (monotoneEndpointSet n L U) a) =
      metricProj (isotonicBoxSet (n - 1) L U) (interiorCoords a) := by
  rw [metricProj_monotoneEndpointSet_eq_extendEndpoints hn hLU a, interiorCoords_extendEndpoints]

end BoundarySlicingAndReduction

/-! ### Concrete pooling witness on `EuclideanSpace ℝ (Fin 4)` -/

section Witness

/-- Concrete non-vacuity witness for `n = 3`, `L = 0`, `U = 1`: on the non-monotone input
`a = (-1, 4/5, 1/5, 2)`, the interior bounded isotonic projection pools the adjacent violators
`(4/5, 1/5)` to `(1/2, 1/2)`, and `metricProj (monotoneEndpointSet 3 0 1) a` equals
`(0, 1/2, 1/2, 1)`. -/
theorem metricProj_monotoneEndpointSet_fin3_witness :
    let a : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(-1 : ℝ), 4 / 5, 1 / 5, 2]
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]
    let xStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2, 1]
    a ∉ monotoneEndpointSet 3 0 1 ∧
      metricProj (isotonicBoxSet 2 0 1) (interiorCoords a) = yStar ∧
      metricProj (monotoneEndpointSet 3 0 1) a = xStar := by
  intro a yStar xStar
  have ha_notMem : a ∉ monotoneEndpointSet 3 0 1 := by
    rw [mem_monotoneEndpointSet_iff]
    intro ha
    have h0 : (-1 : ℝ) = 0 := ha.1
    norm_num at h0
  have hyStar_proj : metricProj (isotonicBoxSet 2 0 1) (interiorCoords a) = yStar := by
    symm
    rw [eq_metricProj_iff (nonempty_isotonicBoxSet (by norm_num : (0 : ℝ) ≤ 1))
      (isClosed_isotonicBoxSet 2 0 1) (convex_isotonicBoxSet 2 0 1)]
    refine ⟨⟨fun i j _ ↦ ?_, fun i ↦ ?_⟩, fun w hw ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [yStar]
    · fin_cases i <;> exact ⟨by norm_num [yStar], by norm_num [yStar]⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hw01 : w 0 ≤ w 1 := hw.1 0 1 (by decide)
      have ha0 : (interiorCoords a - yStar) 0 = 3 / 10 := by norm_num [a, yStar]
      have ha1 : (interiorCoords a - yStar) 1 = -(3 / 10) := by norm_num [a, yStar]
      change (w - yStar) 0 * (interiorCoords a - yStar) 0 +
        (w - yStar) 1 * (interiorCoords a - yStar) 1 ≤ 0
      rw [ha0, ha1]
      change (w 0 - 1 / 2) * (3 / 10) + (w 1 - 1 / 2) * -(3 / 10) ≤ 0
      linarith
  have hxStar_proj : metricProj (monotoneEndpointSet 3 0 1) a = xStar := by
    rw [metricProj_monotoneEndpointSet_eq_extendEndpoints (by decide : 1 ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 1) a, hyStar_proj]
    ext i
    fin_cases i <;> simp [extendEndpoints_def, yStar, xStar]
  exact ⟨ha_notMem, hyStar_proj, hxStar_proj⟩

end Witness

end Papers.arxiv_2606_23841
