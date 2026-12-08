module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. N. Berdinsky, "Algebraic Completeness
   of Feynman Premeasures: The Henstock-Kurzweil Path Integral and Operator Wick Calculus in
   Lean 4", arXiv:2610.37346 (v1), https://arxiv.org/abs/2610.37346v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction

/-!
# Hilbert Cylinders, Coordinate Maps, and Cylindrical Box Divisions

Finite-dimensional cylindrical subsets of a real inner product space `H`, coordinate maps and
orthonormal span bases for finite families of modes, box cylinders, coordinate-hyperplane box
splitting, positive cylindrical gauges, measurable cylindrical partitions, fine box divisions,
and Cousin's existence theorem for fine box divisions.

## Main declarations

- `MeasureTheory.HilbertCylinder`: a cylinder `π_V⁻¹(B)` determined by a finite-dimensional
  direction subspace `V ≤ H` and a base `B ⊆ H`.
- `MeasureTheory.HilbertCylinder.proj`, `MeasureTheory.HilbertCylinder.set`: orthogonal projection
  onto `V` and the underlying subset `π_V⁻¹(B) ⊆ H`.
- `MeasureTheory.HilbertCylinder.spanOf`, `MeasureTheory.HilbertCylinder.coords`,
  `MeasureTheory.HilbertCylinder.embed`, `MeasureTheory.HilbertCylinder.spanBasis`,
  `MeasureTheory.HilbertCylinder.measurePreserving_coordsOn`: span, coordinate map, embedding,
  orthonormal basis, and Lebesgue measure preservation on `span e`.
- `MeasureTheory.HilbertCylinder.cylOfBox`: the cylinder `coords e ⁻¹' I` over a rectangular box.
- `MeasureTheory.boxSplitLower`, `MeasureTheory.boxSplitUpper`,
  `MeasureTheory.disjoint_boxSplit`, `MeasureTheory.union_boxSplit`: coordinate-hyperplane
  splitting of rectangular boxes.
- `MeasureTheory.CylGauge`, `MeasureTheory.IsCylFine`, `MeasureTheory.IsCylPartition`,
  `MeasureTheory.IsCylBoxDivision`, `MeasureTheory.exists_isCylBoxDivision`: cylindrical gauges,
  fineness, partitions, box divisions, and Cousin's existence lemma.
-/

public section

noncomputable section

open BoxIntegral Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace MeasureTheory

section Geometry

/-- A cylindrical subset of a real inner product space `H`, specified by a finite-dimensional
direction subspace `V ≤ H` and a base subset `B ⊆ H`. -/
@[ext]
structure HilbertCylinder (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The finite-dimensional direction subspace. -/
  V : Submodule ℝ H
  /-- Finite-dimensionality of the direction subspace. -/
  finiteDimensional : FiniteDimensional ℝ V
  /-- The base subset in `H`. -/
  B : Set H

attribute [instance] HilbertCylinder.finiteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace HilbertCylinder

/-- Orthogonal projection onto the direction subspace of a cylinder. -/
def proj (c : HilbertCylinder H) : H →L[ℝ] H :=
  c.V.starProjection

/-- Definitional unfolding of `HilbertCylinder.proj`. -/
theorem proj_def (c : HilbertCylinder H) : c.proj = c.V.starProjection :=
  by rfl

@[simp]
theorem proj_apply (c : HilbertCylinder H) (x : H) : c.proj x = c.V.starProjection x :=
  by rfl

/-- The subset `π_V⁻¹(B) ⊆ H` represented by a cylinder. -/
def set (c : HilbertCylinder H) : Set H :=
  c.proj ⁻¹' c.B

/-- Definitional unfolding of `HilbertCylinder.set`. -/
theorem set_def (c : HilbertCylinder H) : c.set = c.proj ⁻¹' c.B :=
  by rfl

@[simp]
theorem mem_set_iff (c : HilbertCylinder H) (x : H) : x ∈ c.set ↔ c.proj x ∈ c.B :=
  by rfl

@[simp]
theorem set_mk (V : Submodule ℝ H) [hV : FiniteDimensional ℝ V] (B : Set H) :
    (⟨V, hV, B⟩ : HilbertCylinder H).set = V.starProjection ⁻¹' B :=
  by rfl

/-- A cylinder is invariant under translations orthogonal to its direction subspace. -/
theorem add_mem_set_of_mem_orthogonal {c : HilbertCylinder H} {x v : H}
    (hx : x ∈ c.set) (hv : v ∈ c.Vᗮ) : x + v ∈ c.set := by
  rw [mem_set_iff, proj_apply, map_add,
    (Submodule.starProjection_apply_eq_zero_iff c.V).2 hv, add_zero]
  exact hx

/-- The finite-dimensional subspace spanned by a finite family of modes `e : Fin k → H`. -/
def spanOf {k : ℕ} (e : Fin k → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range e)

/-- Definitional unfolding of `HilbertCylinder.spanOf`. -/
theorem spanOf_def {k : ℕ} (e : Fin k → H) : spanOf e = Submodule.span ℝ (Set.range e) :=
  by rfl

/-- Finite-dimensionality of `HilbertCylinder.spanOf e`. -/
instance instFiniteDimensionalSpanOf {k : ℕ} (e : Fin k → H) :
    FiniteDimensional ℝ (spanOf e) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range e)

/-- Each basis mode `e i` belongs to `spanOf e`. -/
theorem mem_spanOf_self {k : ℕ} (e : Fin k → H) (i : Fin k) : e i ∈ spanOf e :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The coordinate map `x ↦ (⟪e i, x⟫)ᵢ` associated with a finite family `e : Fin k → H`. -/
def coords {k : ℕ} (e : Fin k → H) (x : H) : Fin k → ℝ :=
  fun i ↦ ⟪e i, x⟫

/-- Definitional unfolding of `HilbertCylinder.coords`. -/
theorem coords_def {k : ℕ} (e : Fin k → H) (x : H) : coords e x = fun i ↦ ⟪e i, x⟫ :=
  by rfl

@[simp]
theorem coords_apply {k : ℕ} (e : Fin k → H) (x : H) (i : Fin k) :
    coords e x i = ⟪e i, x⟫ :=
  by rfl

/-- Continuity of the coordinate map `coords e`. -/
theorem continuous_coords {k : ℕ} (e : Fin k → H) : Continuous (coords e) :=
  continuous_pi fun _ ↦ continuous_const.inner continuous_id

/-- Projecting onto `spanOf e` leaves the `e`-coordinates unchanged. -/
@[simp]
theorem coords_starProjection_spanOf {k : ℕ} (e : Fin k → H) (x : H) :
    coords e ((spanOf e).starProjection x) = coords e x := by
  ext i
  rw [coords_apply, coords_apply]
  have h := Submodule.starProjection_inner_eq_zero (K := spanOf e) x (e i) (mem_spanOf_self e i)
  rw [inner_sub_left, sub_eq_zero] at h
  simpa only [real_inner_comm] using h.symm

/-- Linear synthesis map `y ↦ ∑ i, y i • e i` from `Fin k → ℝ` into `H`. -/
def embed {k : ℕ} (e : Fin k → H) (y : Fin k → ℝ) : H :=
  ∑ i, y i • e i

/-- Definitional unfolding of `HilbertCylinder.embed`. -/
theorem embed_def {k : ℕ} (e : Fin k → H) (y : Fin k → ℝ) : embed e y = ∑ i, y i • e i :=
  by rfl

/-- Every synthesized vector `embed e y` lies in `spanOf e`. -/
theorem embed_mem_spanOf {k : ℕ} (e : Fin k → H) (y : Fin k → ℝ) : embed e y ∈ spanOf e :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_spanOf_self e i)

@[simp]
theorem embed_sub {k : ℕ} (e : Fin k → H) (y z : Fin k → ℝ) :
    embed e (y - z) = embed e y - embed e z := by
  simp only [embed_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

@[simp]
theorem coords_embed {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (y : Fin k → ℝ) :
    coords e (embed e y) = y := by
  ext i
  rw [orthonormal_iff_ite] at he
  simp [embed_def, inner_sum, real_inner_smul_right, he]

/-- Orthogonal projection onto the span of an orthonormal family `e` equals `embed e ∘ coords e`. -/
theorem starProjection_spanOf_eq_embed_coords {k : ℕ} {e : Fin k → H}
    (he : Orthonormal ℝ e) (x : H) :
    (spanOf e).starProjection x = embed e (coords e x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (embed_mem_spanOf e _) ?_
  intro w hw
  rw [spanOf_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc : ⟪embed e (coords e x), e i⟫ = ⟪x, e i⟫ := by
    rw [real_inner_comm, ← coords_apply, coords_embed he, coords_apply, real_inner_comm]
  rw [real_inner_smul_right, inner_sub_left, hc, sub_self, mul_zero]

/-- Squared Euclidean norm of `embed e y` for an orthonormal family `e`. -/
theorem norm_embed_sq {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (y : Fin k → ℝ) :
    ‖embed e y‖ ^ 2 = ∑ i : Fin k, y i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, embed_def, Orthonormal.inner_sum he y y Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- Supremum-norm bound on `y : Fin k → ℝ` by the Hilbert norm of `embed e y`. -/
theorem norm_le_norm_embed {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (y : Fin k → ℝ) :
    ‖y‖ ≤ ‖embed e y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [norm_embed_sq he]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)

/-- Norm bound on `embed e y` in terms of the supremum norm on `Fin k → ℝ` for orthonormal `e`. -/
theorem norm_embed_le_of_orthonormal {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (y : Fin k → ℝ) :
    ‖embed e y‖ ≤ ((k : ℝ) + 1) * ‖y‖ := by
  calc ‖embed e y‖ = ‖∑ i : Fin k, y i • e i‖ := rfl
    _ ≤ ∑ i : Fin k, ‖y i • e i‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, ‖y i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, he.1 i, mul_one]
    _ ≤ ∑ _i : Fin k, ‖y‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm y i
    _ = (k : ℝ) * ‖y‖ := by simp
    _ ≤ ((k : ℝ) + 1) * ‖y‖ := by
      gcongr
      linarith

/-- The family `e`, viewed inside its own linear span. -/
def spanFam {k : ℕ} (e : Fin k → H) : Fin k → spanOf e :=
  fun i ↦ ⟨e i, mem_spanOf_self e i⟩

/-- Definitional unfolding of `HilbertCylinder.spanFam`. -/
theorem spanFam_def {k : ℕ} (e : Fin k → H) :
    spanFam e = fun i ↦ ⟨e i, mem_spanOf_self e i⟩ :=
  by rfl

/-- Orthonormality of `spanFam e` inside `spanOf e` for an orthonormal family `e`. -/
theorem orthonormal_spanFam {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) :
    Orthonormal ℝ (spanFam e) := by
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  simpa [spanFam] using he i j

/-- The vectors `spanFam e` span the top submodule of `spanOf e`. -/
theorem span_spanFam {k : ℕ} (e : Fin k → H) :
    Submodule.span ℝ (Set.range (spanFam e)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  rw [spanOf_def, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨c, by ext; simpa [spanFam] using hc⟩

/-- The orthonormal basis of `spanOf e` formed by an orthonormal family `e`. -/
def spanBasis {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) :
    OrthonormalBasis (Fin k) ℝ (spanOf e) :=
  OrthonormalBasis.mk (orthonormal_spanFam he) (span_spanFam e).ge

@[simp]
theorem spanBasis_apply {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (i : Fin k) :
    ((spanBasis he i : spanOf e) : H) = e i := by
  simp [spanBasis, spanFam]

@[simp]
theorem spanBasis_repr {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (y : spanOf e) (i : Fin k) :
    (spanBasis he).repr y i = coords e (y : H) i := by
  rw [(spanBasis he).repr_apply_apply]
  simp [coords, spanBasis, spanFam]

/-- The span of an orthonormal family of `k` vectors has dimension `k`. -/
theorem finrank_spanOf {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) :
    Module.finrank ℝ (spanOf e) = k := by
  simpa using Module.finrank_eq_card_basis (spanBasis he).toBasis

/-- Parseval's identity on `spanOf e` for an orthonormal family `e`. -/
theorem norm_sq_eq_sum_coords {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (y : spanOf e) :
    ‖y‖ ^ 2 = ∑ i, (coords e (y : H) i) ^ 2 := by
  have h := (spanBasis he).repr.norm_map y
  rw [← h, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spanBasis_repr he y i, Real.norm_eq_abs, sq_abs]

/-- The cylinder `coords e ⁻¹' I` over a rectangular box `I : Box (Fin k)`. -/
def cylOfBox {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) : HilbertCylinder H where
  V := spanOf e
  finiteDimensional := instFiniteDimensionalSpanOf e
  B := coords e ⁻¹' (I : Set (Fin k → ℝ))

/-- Definitional unfolding of `HilbertCylinder.cylOfBox`. -/
theorem cylOfBox_def {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    cylOfBox e I =
      ⟨spanOf e, instFiniteDimensionalSpanOf e, coords e ⁻¹' (I : Set (Fin k → ℝ))⟩ :=
  by rfl

@[simp]
theorem cylOfBox_V {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    (cylOfBox e I).V = spanOf e :=
  by rfl

@[simp]
theorem cylOfBox_B {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    (cylOfBox e I).B = coords e ⁻¹' (I : Set (Fin k → ℝ)) :=
  by rfl

@[simp]
theorem cylOfBox_set {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    (cylOfBox e I).set = coords e ⁻¹' (I : Set (Fin k → ℝ)) := by
  ext x
  simp only [mem_set_iff, proj_apply, cylOfBox_V, cylOfBox_B, Set.mem_preimage,
    coords_starProjection_spanOf]

/-- Injectivity of `cylOfBox e` for an orthonormal family `e`. -/
theorem cylOfBox_injective {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) :
    Function.Injective (cylOfBox e) := by
  intro I J hIJ
  rw [← Box.coe_inj]
  ext y
  have hy : embed e y ∈ (cylOfBox e I).set ↔ embed e y ∈ (cylOfBox e J).set := by rw [hIJ]
  simpa [cylOfBox_set, coords_embed he] using hy

end HilbertCylinder

end Geometry

section BoxSplit

variable {ι : Type*} [DecidableEq ι]

/-- Lower half of a rectangular box `I` cut by the coordinate hyperplane `y i = c`. -/
def boxSplitLower (I : Box ι) (i : ι) (c : ℝ) (hc : I.lower i < c) : Box ι where
  lower := I.lower
  upper := Function.update I.upper i c
  lower_lt_upper j := by
    rcases eq_or_ne j i with rfl | hji
    · simpa using hc
    · simp [hji]

/-- Upper half of a rectangular box `I` cut by the coordinate hyperplane `y i = c`. -/
def boxSplitUpper (I : Box ι) (i : ι) (c : ℝ) (hc : c < I.upper i) : Box ι where
  lower := Function.update I.lower i c
  upper := I.upper
  lower_lt_upper j := by
    rcases eq_or_ne j i with rfl | hji
    · simpa using hc
    · simp [hji]

@[simp]
theorem boxSplitLower_lower (I : Box ι) (i : ι) (c : ℝ) (hc : I.lower i < c) :
    (boxSplitLower I i c hc).lower = I.lower :=
  by rfl

@[simp]
theorem boxSplitLower_upper (I : Box ι) (i : ι) (c : ℝ) (hc : I.lower i < c) :
    (boxSplitLower I i c hc).upper = Function.update I.upper i c :=
  by rfl

@[simp]
theorem boxSplitUpper_lower (I : Box ι) (i : ι) (c : ℝ) (hc : c < I.upper i) :
    (boxSplitUpper I i c hc).lower = Function.update I.lower i c :=
  by rfl

@[simp]
theorem boxSplitUpper_upper (I : Box ι) (i : ι) (c : ℝ) (hc : c < I.upper i) :
    (boxSplitUpper I i c hc).upper = I.upper :=
  by rfl

/-- Inclusion of the lower split subbox inside `I`. -/
theorem boxSplitLower_le {I : Box ι} {i : ι} {c : ℝ} (hc : I.lower i < c) (hc' : c < I.upper i) :
    boxSplitLower I i c hc ≤ I := by
  rw [Box.le_iff_bounds]
  refine ⟨le_rfl, fun j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa using hc'.le
  · simp [hji]

/-- Inclusion of the upper split subbox inside `I`. -/
theorem boxSplitUpper_le {I : Box ι} {i : ι} {c : ℝ} (hc : I.lower i < c) (hc' : c < I.upper i) :
    boxSplitUpper I i c hc' ≤ I := by
  rw [Box.le_iff_bounds]
  refine ⟨fun j ↦ ?_, le_rfl⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa using hc.le
  · simp [hji]

/-- Disjointness of the two subboxes obtained by cutting `I` along `y i = c`. -/
theorem disjoint_boxSplit {I : Box ι} {i : ι} {c : ℝ} (hc : I.lower i < c) (hc' : c < I.upper i) :
    Disjoint (boxSplitLower I i c hc : Set (ι → ℝ)) (boxSplitUpper I i c hc' : Set (ι → ℝ)) := by
  rw [Set.disjoint_left]
  intro y hyL hyU
  have h1 := (Box.mem_coe _).1 hyL i
  have h2 := (Box.mem_coe _).1 hyU i
  simp only [boxSplitLower_lower, boxSplitLower_upper, Function.update_self, Set.mem_Ioc] at h1
  simp only [boxSplitUpper_lower, boxSplitUpper_upper, Function.update_self, Set.mem_Ioc] at h2
  linarith [h1.2, h2.1]

/-- The two subboxes obtained by cutting `I` along `y i = c` cover `I`. -/
theorem union_boxSplit {I : Box ι} {i : ι} {c : ℝ} (hc : I.lower i < c) (hc' : c < I.upper i) :
    (boxSplitLower I i c hc : Set (ι → ℝ)) ∪ (boxSplitUpper I i c hc' : Set (ι → ℝ)) =
      (I : Set (ι → ℝ)) := by
  ext y
  simp only [Set.mem_union, Box.mem_coe, Box.mem_def, boxSplitLower_lower, boxSplitLower_upper,
    boxSplitUpper_lower, boxSplitUpper_upper]
  constructor
  · rintro (hy | hy) j
    · rcases eq_or_ne j i with rfl | hji
      · have hyj := hy j
        simp only [Function.update_self, Set.mem_Ioc] at hyj
        exact ⟨hyj.1, hyj.2.trans hc'.le⟩
      · simpa [hji] using hy j
    · rcases eq_or_ne j i with rfl | hji
      · have hyj := hy j
        simp only [Function.update_self, Set.mem_Ioc] at hyj
        exact ⟨hc.trans_le hyj.1.le, hyj.2⟩
      · simpa [hji] using hy j
  · intro hy
    rcases le_or_gt (y i) c with hyc | hyc
    · refine Or.inl fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, Set.mem_Ioc]
        exact ⟨(hy j).1, hyc⟩
      · simpa [hji] using hy j
    · refine Or.inr fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self, Set.mem_Ioc]
        exact ⟨hyc, (hy j).2⟩
      · simpa [hji] using hy j

end BoxSplit

section Gauges

/-- A strictly positive Henstock–Kurzweil gauge function `δ : H → (0, ∞)`. -/
@[ext]
structure CylGauge (H : Type*) where
  /-- Underlying real-valued radius function. -/
  toFun : H → ℝ
  /-- Strict positivity of the gauge at every point. -/
  pos' : ∀ x : H, 0 < toFun x

/-- Function-coercion instance evaluating a `CylGauge` on points of `H`. -/
instance instCoeFunCylGauge {H : Type*} : CoeFun (CylGauge H) (fun _ ↦ H → ℝ) :=
  ⟨CylGauge.toFun⟩

@[simp]
theorem CylGauge.coe_mk {H : Type*} (f : H → ℝ) (hf : ∀ x, 0 < f x) (x : H) :
    (⟨f, hf⟩ : CylGauge H) x = f x :=
  by rfl

/-- Pointwise strict positivity of a `CylGauge`. -/
theorem CylGauge.pos {H : Type*} (δ : CylGauge H) (x : H) : 0 < δ x :=
  δ.pos' x

/-- Constant gauge with value `r > 0`. -/
def CylGauge.const (H : Type*) (r : ℝ) (hr : 0 < r) : CylGauge H where
  toFun := fun _ ↦ r
  pos' := fun _ ↦ hr

@[simp]
theorem CylGauge.const_apply (H : Type*) (r : ℝ) (hr : 0 < r) (x : H) :
    CylGauge.const H r hr x = r :=
  by rfl

/-- Pointwise minimum of two gauges. -/
def CylGauge.min {H : Type*} (δ₁ δ₂ : CylGauge H) : CylGauge H where
  toFun := fun x ↦ Min.min (δ₁ x) (δ₂ x)
  pos' := fun x ↦ lt_min (δ₁.pos x) (δ₂.pos x)

@[simp]
theorem CylGauge.min_apply {H : Type*} (δ₁ δ₂ : CylGauge H) (x : H) :
    (δ₁.min δ₂) x = Min.min (δ₁ x) (δ₂ x) :=
  by rfl

/-- First projection inequality for `CylGauge.min`. -/
theorem CylGauge.min_le_left {H : Type*} (δ₁ δ₂ : CylGauge H) (x : H) :
    (δ₁.min δ₂) x ≤ δ₁ x :=
  _root_.min_le_left (δ₁ x) (δ₂ x)

/-- Second projection inequality for `CylGauge.min`. -/
theorem CylGauge.min_le_right {H : Type*} (δ₁ δ₂ : CylGauge H) (x : H) :
    (δ₁.min δ₂) x ≤ δ₂ x :=
  _root_.min_le_right (δ₁ x) (δ₂ x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite marked family `S` of `(tag, cell)` pairs is `δ`-fine if every point of each cell
projects within `δ tag` of the tag's projection on that cell's direction subspace. -/
def IsCylFine (δ : CylGauge H) (S : Finset (H × HilbertCylinder H)) : Prop :=
  ∀ p ∈ S, ∀ x ∈ p.2.set, ‖p.2.proj x - p.2.proj p.1‖ < δ p.1

@[simp]
theorem isCylFine_iff (δ : CylGauge H) (S : Finset (H × HilbertCylinder H)) :
    IsCylFine δ S ↔ ∀ p ∈ S, ∀ x ∈ p.2.set, ‖p.2.proj x - p.2.proj p.1‖ < δ p.1 :=
  by rfl

/-- Monotonicity of `IsCylFine` with respect to pointwise gauge comparison. -/
theorem IsCylFine.mono {δ₁ δ₂ : CylGauge H} (h : ∀ x, δ₁ x ≤ δ₂ x)
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylFine δ₁ S) :
    IsCylFine δ₂ S :=
  fun p hp x hx ↦ (hS p hp x hx).trans_le (h p.1)

end Gauges

section MeasurableAndCousin

section MeasurablePart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

/-- A finite partition of a cylinder `C` into pairwise disjoint measurable cylindrical cells. -/
def IsCylPartition (C : HilbertCylinder H) (S : Finset (H × HilbertCylinder H)) : Prop :=
  (∀ p ∈ S, MeasurableSet p.2.set) ∧
    (S : Set (H × HilbertCylinder H)).PairwiseDisjoint (fun p ↦ p.2.set) ∧
    (⋃ p ∈ S, p.2.set) = C.set

@[simp]
theorem isCylPartition_iff (C : HilbertCylinder H) (S : Finset (H × HilbertCylinder H)) :
    IsCylPartition C S ↔
      (∀ p ∈ S, MeasurableSet p.2.set) ∧
      (S : Set (H × HilbertCylinder H)).PairwiseDisjoint (fun p ↦ p.2.set) ∧
      (⋃ p ∈ S, p.2.set) = C.set :=
  by rfl

/-- Measurability of each cell in a cylindrical partition. -/
theorem IsCylPartition.measurableSet {C : HilbertCylinder H} {S : Finset (H × HilbertCylinder H)}
    (hS : IsCylPartition C S) : ∀ p ∈ S, MeasurableSet p.2.set :=
  hS.1

/-- Pairwise disjointness of cells in a cylindrical partition. -/
theorem IsCylPartition.pairwiseDisjoint {C : HilbertCylinder H}
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylPartition C S) :
    (S : Set (H × HilbertCylinder H)).PairwiseDisjoint fun p ↦ p.2.set :=
  hS.2.1

/-- Covering identity for a cylindrical partition. -/
theorem IsCylPartition.iUnion_eq {C : HilbertCylinder H} {S : Finset (H × HilbertCylinder H)}
    (hS : IsCylPartition C S) : (⋃ p ∈ S, p.2.set) = C.set :=
  hS.2.2

/-- Every cell of a cylindrical partition of `C` is contained in `C.set`. -/
theorem IsCylPartition.subset {C : HilbertCylinder H} {S : Finset (H × HilbertCylinder H)}
    (hS : IsCylPartition C S) {p : H × HilbertCylinder H} (hp : p ∈ S) :
    p.2.set ⊆ C.set := by
  rw [← hS.iUnion_eq]
  exact Set.subset_biUnion_of_mem (u := fun q : H × HilbertCylinder H ↦ q.2.set) hp

/-- A finite division of `cylOfBox e I` into cylinders over subboxes `J ≤ I`, each tagged over
the closed subbox `Box.Icc J`. -/
def IsCylBoxDivision {k : ℕ} (e : Fin k → H) (I : Box (Fin k))
    (S : Finset (H × HilbertCylinder H)) : Prop :=
  IsCylPartition (HilbertCylinder.cylOfBox e I) S ∧
    ∀ p ∈ S, ∃ J : Box (Fin k),
      p.2 = HilbertCylinder.cylOfBox e J ∧ J ≤ I ∧ HilbertCylinder.coords e p.1 ∈ Box.Icc J

@[simp]
theorem isCylBoxDivision_iff {k : ℕ} (e : Fin k → H) (I : Box (Fin k))
    (S : Finset (H × HilbertCylinder H)) :
    IsCylBoxDivision e I S ↔
      IsCylPartition (HilbertCylinder.cylOfBox e I) S ∧
      ∀ p ∈ S, ∃ J : Box (Fin k),
        p.2 = HilbertCylinder.cylOfBox e J ∧ J ≤ I ∧ HilbertCylinder.coords e p.1 ∈ Box.Icc J :=
  by rfl

/-- Underlying cylindrical partition of a box division. -/
theorem IsCylBoxDivision.toIsCylPartition {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylBoxDivision e I S) :
    IsCylPartition (HilbertCylinder.cylOfBox e I) S :=
  hS.1

/-- Subbox witnesses for the cells of a cylindrical box division. -/
theorem IsCylBoxDivision.cells {k : ℕ} {e : Fin k → H} {I : Box (Fin k)}
    {S : Finset (H × HilbertCylinder H)} (hS : IsCylBoxDivision e I S) :
    ∀ p ∈ S, ∃ J : Box (Fin k),
      p.2 = HilbertCylinder.cylOfBox e J ∧ J ≤ I ∧ HilbertCylinder.coords e p.1 ∈ Box.Icc J :=
  hS.2

end MeasurablePart

section BorelPart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

/-- Borel measurability of `c.set` when the base `c.B` is measurable. -/
theorem HilbertCylinder.measurableSet_set {c : HilbertCylinder H} (hB : MeasurableSet c.B) :
    MeasurableSet c.set := by
  rw [HilbertCylinder.set_def]
  exact hB.preimage c.proj.continuous.measurable

/-- Borel measurability of the coordinate map `coords e`. -/
theorem HilbertCylinder.measurable_coords {k : ℕ} (e : Fin k → H) :
    Measurable (HilbertCylinder.coords e) :=
  (HilbertCylinder.continuous_coords e).measurable

/-- Borel measurability of any box cylinder `(cylOfBox e I).set`. -/
theorem HilbertCylinder.measurableSet_cylOfBox {k : ℕ} (e : Fin k → H) (I : Box (Fin k)) :
    MeasurableSet (HilbertCylinder.cylOfBox e I).set := by
  rw [HilbertCylinder.cylOfBox_set]
  exact I.measurableSet_coe.preimage (HilbertCylinder.measurable_coords e)

/-- Restricted to `spanOf e`, the coordinate map `coords e` preserves Lebesgue measure. -/
theorem HilbertCylinder.measurePreserving_coordsOn {k : ℕ} {e : Fin k → H}
    (he : Orthonormal ℝ e) :
    MeasurePreserving (fun y : HilbertCylinder.spanOf e ↦ HilbertCylinder.coords e (y : H))
      volume volume := by
  have h : MeasurePreserving
      (fun y : HilbertCylinder.spanOf e ↦
        WithLp.ofLp ((HilbertCylinder.spanBasis he).repr y)) volume volume :=
    (PiLp.volume_preserving_ofLp (Fin k)).comp (HilbertCylinder.spanBasis he).measurePreserving_repr
  have hfun : (fun y : HilbertCylinder.spanOf e ↦ HilbertCylinder.coords e (y : H)) =
      fun y : HilbertCylinder.spanOf e ↦
        WithLp.ofLp ((HilbertCylinder.spanBasis he).repr y) := by
    funext y i
    rw [← HilbertCylinder.spanBasis_repr he y i]
  rwa [hfun]

/-- Cousin's lemma for box divisions of a cylinder: for every orthonormal family `e`, box `I`,
and gauge `δ`, there exists a `δ`-fine box division of `cylOfBox e I`. -/
theorem exists_isCylBoxDivision {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I : Box (Fin k)) (δ : CylGauge H) :
    ∃ S : Finset (H × HilbertCylinder H), IsCylFine δ S ∧ IsCylBoxDivision e I S := by
  classical
  let r : (Fin k → ℝ) → Set.Ioi (0 : ℝ) := fun y ↦
    ⟨δ (HilbertCylinder.embed e y) / (2 * ((k : ℝ) + 1)), by
      have hpos := δ.pos (HilbertCylinder.embed e y)
      exact div_pos hpos (by positivity)⟩
  obtain ⟨π, hPart, hHen, hSub, -, -⟩ :=
    Box.exists_taggedPartition_isHenstock_isSubordinate_homothetic I r
  let f : Box (Fin k) → H × HilbertCylinder H := fun J ↦
    (HilbertCylinder.embed e (π.tag J), HilbertCylinder.cylOfBox e J)
  refine ⟨π.boxes.image f, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hp
    rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage] at hx
    have hxIcc : HilbertCylinder.coords e x ∈ Box.Icc J := Box.coe_subset_Icc hx
    have hdist : dist (HilbertCylinder.coords e x) (π.tag J) ≤ r (π.tag J) :=
      mem_closedBall_iff_norm.1 (hSub J hJ hxIcc)
    have hproj : (HilbertCylinder.cylOfBox e J).proj x -
        (HilbertCylinder.cylOfBox e J).proj (HilbertCylinder.embed e (π.tag J)) =
        HilbertCylinder.embed e (HilbertCylinder.coords e x - π.tag J) := by
      simp only [HilbertCylinder.proj_apply, HilbertCylinder.cylOfBox_V,
        HilbertCylinder.starProjection_spanOf_eq_embed_coords he,
        HilbertCylinder.coords_embed he, HilbertCylinder.embed_sub]
    rw [hproj]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ‖HilbertCylinder.embed e (HilbertCylinder.coords e x - π.tag J)‖
        ≤ ((k : ℝ) + 1) * ‖HilbertCylinder.coords e x - π.tag J‖ :=
          HilbertCylinder.norm_embed_le_of_orthonormal he _
      _ ≤ ((k : ℝ) + 1) * (δ (HilbertCylinder.embed e (π.tag J)) / (2 * ((k : ℝ) + 1))) := by
          gcongr
          simpa [dist_eq_norm] using hdist
      _ = δ (HilbertCylinder.embed e (π.tag J)) / 2 := by
          field_simp
      _ < δ (HilbertCylinder.embed e (π.tag J)) :=
          half_lt_self (δ.pos _)
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨J, -, rfl⟩ := Finset.mem_image.1 hp
      exact HilbertCylinder.measurableSet_cylOfBox e J
    · intro p hp q hq hpq
      obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.1 hq
      have hneJ : J₁ ≠ J₂ := fun h ↦ hpq (by rw [h])
      dsimp only [Function.onFun, f]
      rw [HilbertCylinder.cylOfBox_set, HilbertCylinder.cylOfBox_set]
      exact (π.toPrepartition.disjoint_coe_of_mem hJ₁ hJ₂ hneJ).preimage
        (HilbertCylinder.coords e)
    · ext x
      simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, f]
      constructor
      · rintro ⟨p, ⟨J, hJ, rfl⟩, hxJ⟩
        rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage] at hxJ
        rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage]
        exact π.toPrepartition.le_of_mem hJ hxJ
      · intro hxI
        rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage] at hxI
        have hxU : HilbertCylinder.coords e x ∈ π.iUnion := by
          rw [(TaggedPrepartition.isPartition_iff_iUnion_eq π).1 hPart]
          exact hxI
        obtain ⟨J, hJ, hxJ⟩ := (TaggedPrepartition.mem_iUnion (π := π)).1 hxU
        refine ⟨f J, ⟨J, hJ, rfl⟩, ?_⟩
        rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage]
        exact hxJ
    · intro p hp
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hp
      refine ⟨J, rfl, π.toPrepartition.le_of_mem hJ, ?_⟩
      rw [HilbertCylinder.coords_embed he]
      exact hHen J hJ

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the standard orthonormal basis
and unit square `(0, 1]²`, every positive gauge admits a nonempty fine box division. -/
theorem exists_nonempty_isCylBoxDivision_euclidTwo (δ : CylGauge (EuclideanSpace ℝ (Fin 2))) :
    ∃ (I : Box (Fin 2)) (S : Finset (EuclideanSpace ℝ (Fin 2) ×
        HilbertCylinder (EuclideanSpace ℝ (Fin 2)))),
      S.Nonempty ∧ IsCylFine δ S ∧
        IsCylBoxDivision (EuclideanSpace.basisFun (Fin 2) ℝ) I S := by
  let I : Box (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  have he : Orthonormal ℝ (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  obtain ⟨S, hfine, hdiv⟩ := exists_isCylBoxDivision he I δ
  refine ⟨I, S, ?_, hfine, hdiv⟩
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hcov := hdiv.toIsCylPartition.iUnion_eq
  rw [hEmpty] at hcov
  simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hcov
  obtain ⟨y, hy⟩ := I.nonempty_coe
  have hmem : HilbertCylinder.embed (EuclideanSpace.basisFun (Fin 2) ℝ) y ∈
      (HilbertCylinder.cylOfBox (EuclideanSpace.basisFun (Fin 2) ℝ) I).set := by
    rw [HilbertCylinder.cylOfBox_set, Set.mem_preimage, HilbertCylinder.coords_embed he]
    exact hy
  rw [← hcov] at hmem
  exact Set.notMem_empty _ hmem

end BorelPart

end MeasurableAndCousin

end MeasureTheory
