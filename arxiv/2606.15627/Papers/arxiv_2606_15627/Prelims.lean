module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.MarkerRegions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Preliminaries for Strong Marker Sets on $F(2^{\mathbb{Z}^n})$

This module formalizes the geometric, metric, and descriptive set-theoretic preliminaries from
Gao–Wang (`arXiv:2606.15627`) on the free part `Descriptive.addFreePart Bool (Fin n → ℤ)` of the
Bernoulli shift $F(2^{\mathbb{Z}^n})$:

1. **Euclidean embedding and metric on $\mathbb{Z}^n$**: the canonical embedding `intToEuclid`
   into `EuclideanSpace ℝ (Fin n)`, the Euclidean norm `euclidNorm` and distance `euclidDist`, and
   the $\mathbb{R}_{\ge 0}^\infty$-valued set distance `setEuclidDist` with empty-set guards
   (`le_setEuclidDist_iff`, `setEuclidDist_eq_top_iff`).
2. **Metric equivalence**: exact comparison inequalities between `Descriptive.intVecSupNorm` /
   `Descriptive.intVecSupDist` and `euclidNorm` / `euclidDist`, namely
   $\|x\|_\infty \le \|x\|_2 \le \sqrt{n}\,\|x\|_\infty$.
3. **Euclidean orbit distance**: `orbitEuclidDist` on $F(A^{\mathbb{Z}^n})$ valued in
   $\mathbb{R}_{\ge 0}^\infty$, with shift evaluation, orbit-membership characterization, symmetry,
   triangle inequality, and comparison against the $\ell^\infty$ orbit distance
   `Descriptive.orbitDist`.
4. **Integer rectangle faces and convex hulls**: discrete upper/lower faces `rectUpperFace` and
   `rectLowerFace` of `Combinatorics.Grid.GenIntRect n`, their real convex hulls `rectHull`,
   `rectUpperFaceHull`, and `rectLowerFaceHull`, exact identifications with `convexHull ℝ` and
   hyperplane slices, convex-polyhedron membership (`TauCeti.IsConvexPolyhedron`), and
   face-separation distance.
5. **Gao–Jackson marker lemmas**: the Euclidean basic clopen marker lemma
   `exists_clopen_marker_euclid_bool_intVec` derived from
   `Descriptive.exists_clopen_marker_bool_intVec`, and the marker regions lemma
   `exists_clopen_markerRegions_bool_intVec` exposing both the closed shift-wise clopen equivalence
   relation $E$ and the locally constant shift-equivariant rectangle map `reg`.

## Main declarations

- `Papers.arxiv_2606_15627.intToEuclid`, `Papers.arxiv_2606_15627.euclidNorm`,
  `Papers.arxiv_2606_15627.euclidDist`, `Papers.arxiv_2606_15627.setEuclidDist`,
  `Papers.arxiv_2606_15627.le_setEuclidDist_iff`: Euclidean lattice embedding, norm, point
  distance, and extended set distance in $\mathbb{R}^n$.
- `Papers.arxiv_2606_15627.intVecSupNorm_le_euclidNorm`,
  `Papers.arxiv_2606_15627.euclidNorm_le_sqrt_mul_intVecSupNorm`,
  `Papers.arxiv_2606_15627.intVecSupDist_le_euclidDist`,
  `Papers.arxiv_2606_15627.euclidDist_le_sqrt_mul_intVecSupDist`: exact norm and metric
  equivalences between $\ell^\infty$ and $\ell^2$ on $\mathbb{Z}^n$.
- `Papers.arxiv_2606_15627.orbitEuclidDist`,
  `Papers.arxiv_2606_15627.orbitEuclidDist_freeShift_eq`,
  `Papers.arxiv_2606_15627.orbitEuclidDist_eq_top_iff`,
  `Papers.arxiv_2606_15627.orbitEuclidDist_symm`,
  `Papers.arxiv_2606_15627.orbitEuclidDist_triangle`: extended Euclidean orbit distance on
  $F(A^{\mathbb{Z}^n})$.
- `Papers.arxiv_2606_15627.rectUpperFace`, `Papers.arxiv_2606_15627.rectLowerFace`,
  `Papers.arxiv_2606_15627.rectHull`, `Papers.arxiv_2606_15627.rectUpperFaceHull`,
  `Papers.arxiv_2606_15627.rectLowerFaceHull`,
  `Papers.arxiv_2606_15627.rectHull_eq_convexHull`,
  `Papers.arxiv_2606_15627.rectUpperFaceHull_eq`,
  `Papers.arxiv_2606_15627.rectLowerFaceHull_eq`: discrete faces, real boxes, and convex-hull
  characterizations.
- `Papers.arxiv_2606_15627.exists_clopen_marker_euclid_bool_intVec`: Euclidean basic clopen
  marker lemma.
- `Papers.arxiv_2606_15627.exists_clopen_markerRegions_bool_intVec`: Gao–Jackson marker regions
  lemma with locally constant shift-equivariant `reg` and nondegenerate $n$-dimensional rectangles.

## Source correspondence

- Source paper: `SMLAG.tex` (`arXiv:2606.15627`)
- Lemma 1.1 (`SMLAG.tex:111-121`): `Descriptive.exists_clopen_marker_bool_intVec` (imported from
  `PaperLib.SetTheory.Descriptive.ClopenMarker`), `exists_clopen_marker_euclid_bool_intVec`.
- Section 2 (`SMLAG.tex:206-378`): `intToEuclid`, `euclidNorm`, `euclidDist`, `setEuclidDist`,
  `intVecSupNorm_le_euclidNorm`, `euclidNorm_le_sqrt_mul_intVecSupNorm`, `orbitEuclidDist`,
  `rectUpperFace`, `rectLowerFace`, `rectHull`, `rectUpperFaceHull`, `rectLowerFaceHull`.
- Lemma 2.1 (`SMLAG.tex:363-367`): `exists_clopen_markerRegions_bool_intVec`.
- Lemma 2.2 (`SMLAG.tex:369-378`): `exists_clopen_marker_euclid_bool_intVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Descriptive
open scoped ENNReal

section EuclidEmbedding

/-- Canonical embedding of an integer lattice vector $x \in \mathbb{Z}^n$ into
`EuclideanSpace ℝ (Fin n)`. -/
def intToEuclid {n : ℕ} (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

lemma intToEuclid_def {n : ℕ} (x : Fin n → ℤ) :
    intToEuclid x = WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by unfold intToEuclid; rfl

@[simp, grind =] lemma intToEuclid_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    intToEuclid x i = (x i : ℝ) := by unfold intToEuclid; rfl

@[simp, grind =] lemma intToEuclid_zero (n : ℕ) :
    intToEuclid (0 : Fin n → ℤ) = 0 := by ext i; simp

@[simp, grind =] lemma intToEuclid_add {n : ℕ} (x y : Fin n → ℤ) :
    intToEuclid (x + y) = intToEuclid x + intToEuclid y := by ext i; simp

@[simp, grind =] lemma intToEuclid_sub {n : ℕ} (x y : Fin n → ℤ) :
    intToEuclid (x - y) = intToEuclid x - intToEuclid y := by ext i; simp

@[simp, grind =] lemma intToEuclid_neg {n : ℕ} (x : Fin n → ℤ) :
    intToEuclid (-x) = -intToEuclid x := by ext i; simp

lemma intToEuclid_smul {n : ℕ} (c : ℤ) (x : Fin n → ℤ) :
    intToEuclid (c • x) = (c : ℝ) • intToEuclid x := by ext i; simp

/-- The embedding `intToEuclid` is injective. -/
lemma intToEuclid_injective (n : ℕ) : Function.Injective (intToEuclid (n := n)) := by
  intro x y hxy
  ext i
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hxy

@[simp, grind =] lemma intToEuclid_eq_iff {n : ℕ} {x y : Fin n → ℤ} :
    intToEuclid x = intToEuclid y ↔ x = y :=
  (intToEuclid_injective n).eq_iff

@[simp] lemma intToEuclid_eq_zero_iff {n : ℕ} {v : Fin n → ℤ} :
    intToEuclid v = 0 ↔ v = 0 := by
  rw [← intToEuclid_zero n, intToEuclid_eq_iff]

@[simp, grind =] lemma intToEuclid_stdBasisVec {n : ℕ} (i : Fin n) :
    intToEuclid (Combinatorics.Grid.stdBasisVec n i) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Combinatorics.Grid.stdBasisVec_ne hji, hji]

/-- The Euclidean ($\ell^2$) norm $\|x\|_2 = \sqrt{\sum_i x_i^2}$ on $\mathbb{Z}^n$. -/
noncomputable def euclidNorm {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  ‖intToEuclid x‖

lemma euclidNorm_def {n : ℕ} (x : Fin n → ℤ) :
    euclidNorm x = ‖intToEuclid x‖ := by unfold euclidNorm; rfl

/-- Coordinate sum-of-squares formula for `euclidNorm`. -/
lemma euclidNorm_eq_sqrt_sum {n : ℕ} (x : Fin n → ℤ) :
    euclidNorm x = Real.sqrt (∑ i : Fin n, (x i : ℝ) ^ 2) := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [intToEuclid_apply, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm on $\mathbb{Z}^n$. -/
lemma euclidNorm_sq {n : ℕ} (x : Fin n → ℤ) : euclidNorm x ^ 2 = ∑ i : Fin n, (x i : ℝ) ^ 2 := by
  rw [euclidNorm_def, EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- `euclidNorm` is nonnegative. -/
lemma euclidNorm_nonneg {n : ℕ} (x : Fin n → ℤ) : 0 ≤ euclidNorm x := norm_nonneg _

@[simp, grind =] lemma euclidNorm_zero (n : ℕ) : euclidNorm (0 : Fin n → ℤ) = 0 := by
  simp [euclidNorm_def]

@[simp, grind =] lemma euclidNorm_neg {n : ℕ} (x : Fin n → ℤ) : euclidNorm (-x) = euclidNorm x := by
  simp [euclidNorm_def]

lemma euclidNorm_eq_zero_iff {n : ℕ} {x : Fin n → ℤ} : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_def, norm_eq_zero, ← intToEuclid_zero n, intToEuclid_eq_iff]

/-- Triangle inequality for `euclidNorm`. -/
lemma euclidNorm_add_le {n : ℕ} (x y : Fin n → ℤ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  rw [euclidNorm_def, intToEuclid_add, euclidNorm_def, euclidNorm_def]; exact norm_add_le _ _

@[simp, grind =] lemma euclidNorm_stdBasisVec {n : ℕ} (i : Fin n) :
    euclidNorm (Combinatorics.Grid.stdBasisVec n i) = 1 := by
  rw [euclidNorm_eq_sqrt_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Combinatorics.Grid.stdBasisVec_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The Euclidean ($\ell^2$) distance $\rho(x, y) = \|x - y\|_2$ on $\mathbb{Z}^n$. -/
noncomputable def euclidDist {n : ℕ} (x y : Fin n → ℤ) : ℝ :=
  dist (intToEuclid x) (intToEuclid y)

lemma euclidDist_def {n : ℕ} (x y : Fin n → ℤ) :
    euclidDist x y = dist (intToEuclid x) (intToEuclid y) := by unfold euclidDist; rfl

/-- Reduction of `euclidDist` to `euclidNorm` of the difference. -/
lemma euclidDist_eq_euclidNorm_sub {n : ℕ} (x y : Fin n → ℤ) :
    euclidDist x y = euclidNorm (x - y) := by
  rw [euclidDist_def, dist_eq_norm, ← intToEuclid_sub, euclidNorm_def]

/-- Coordinate sum-of-squares formula for `euclidDist`. -/
lemma euclidDist_eq_sqrt_sum {n : ℕ} (x y : Fin n → ℤ) :
    euclidDist x y = Real.sqrt (∑ i : Fin n, ((x i : ℝ) - (y i : ℝ)) ^ 2) := by
  rw [euclidDist_eq_euclidNorm_sub, euclidNorm_eq_sqrt_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- `euclidDist` is nonnegative. -/
lemma euclidDist_nonneg {n : ℕ} (x y : Fin n → ℤ) : 0 ≤ euclidDist x y := dist_nonneg

@[simp, grind =] lemma euclidDist_self {n : ℕ} (x : Fin n → ℤ) :
    euclidDist x x = 0 := by simp [euclidDist_def]

@[simp, grind =] lemma euclidDist_zero_left {n : ℕ} (x : Fin n → ℤ) :
    euclidDist 0 x = euclidNorm x := by simp [euclidDist_def, euclidNorm_def]

@[simp, grind =] lemma euclidDist_zero_right {n : ℕ} (x : Fin n → ℤ) :
    euclidDist x 0 = euclidNorm x := by simp [euclidDist_def, euclidNorm_def]

/-- Symmetry of `euclidDist`. -/
lemma euclidDist_comm {n : ℕ} (x y : Fin n → ℤ) : euclidDist x y = euclidDist y x :=
  dist_comm _ _

lemma euclidDist_eq_zero_iff {n : ℕ} {x y : Fin n → ℤ} :
    euclidDist x y = 0 ↔ x = y := by
  rw [euclidDist_def, dist_eq_zero, intToEuclid_eq_iff]

/-- Triangle inequality for `euclidDist`. -/
lemma euclidDist_triangle {n : ℕ} (x y z : Fin n → ℤ) :
    euclidDist x z ≤ euclidDist x y + euclidDist y z :=
  dist_triangle _ _ _

@[simp, grind =] lemma euclidDist_add_left {n : ℕ} (t x y : Fin n → ℤ) :
    euclidDist (t + x) (t + y) = euclidDist x y := by
  rw [euclidDist_eq_euclidNorm_sub, add_sub_add_left_eq_sub, ← euclidDist_eq_euclidNorm_sub]

@[simp, grind =] lemma euclidDist_add_right {n : ℕ} (x y t : Fin n → ℤ) :
    euclidDist (x + t) (y + t) = euclidDist x y := by
  rw [euclidDist_eq_euclidNorm_sub, add_sub_add_right_eq_sub, ← euclidDist_eq_euclidNorm_sub]

@[simp, grind =] lemma euclidDist_neg {n : ℕ} (x y : Fin n → ℤ) :
    euclidDist (-x) (-y) = euclidDist x y := by
  rw [euclidDist_eq_euclidNorm_sub, neg_sub_neg, ← euclidDist_eq_euclidNorm_sub,
    euclidDist_comm]

/-- The extended Euclidean distance
$\rho(A, B) = \inf\{\mathrm{edist}(x, y) \mid x \in A, y \in B\}$
between two subsets $A, B \subseteq \mathbb{R}^n$, valued in $\mathbb{R}_{\ge 0}^\infty$ and taking
value $\top$ whenever either set is empty. -/
noncomputable def setEuclidDist {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, edist x y

lemma setEuclidDist_def {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    setEuclidDist A B = ⨅ x ∈ A, ⨅ y ∈ B, edist x y := by unfold setEuclidDist; rfl

lemma le_setEuclidDist_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ≥0∞} :
    r ≤ setEuclidDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, r ≤ edist x y := by
  simp only [setEuclidDist_def, le_iInf_iff]

lemma ofReal_le_setEuclidDist_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    ENNReal.ofReal r ≤ setEuclidDist A B ↔ ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y := by
  rw [le_setEuclidDist_iff]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- Upper bound on `setEuclidDist` witnessed by any points $x \in A$ and $y \in B$. -/
lemma setEuclidDist_le_of_mem {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (hy : y ∈ B) :
    setEuclidDist A B ≤ edist x y := iInf₂_le_of_le x hx (iInf₂_le y hy)

/-- Real-distance upper bound on `setEuclidDist` witnessed by $x \in A$ and $y \in B$. -/
lemma setEuclidDist_le_ofReal_dist_of_mem {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (hy : y ∈ B) :
    setEuclidDist A B ≤ ENNReal.ofReal (dist x y) :=
  (setEuclidDist_le_of_mem hx hy).trans_eq (edist_dist x y)

/-- Symmetry of `setEuclidDist`. -/
lemma setEuclidDist_symm {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    setEuclidDist A B = setEuclidDist B A := by
  refine le_antisymm ?_ ?_ <;>
  · rw [le_setEuclidDist_iff]; intro x hx y hy; rw [edist_comm]; exact setEuclidDist_le_of_mem hy hx

/-- Antitonicity of `setEuclidDist` under set inclusion. -/
lemma setEuclidDist_mono {n : ℕ} {A₁ A₂ B₁ B₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : setEuclidDist A₂ B₂ ≤ setEuclidDist A₁ B₁ :=
  le_setEuclidDist_iff.mpr fun _ hx _ hy ↦ setEuclidDist_le_of_mem (hA hx) (hB hy)

@[simp, grind =] lemma setEuclidDist_eq_top_of_empty_left {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    setEuclidDist (∅ : Set (EuclideanSpace ℝ (Fin n))) B = ⊤ := by simp [setEuclidDist_def]

@[simp, grind =] lemma setEuclidDist_eq_top_of_empty_right {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    setEuclidDist A (∅ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  rw [setEuclidDist_symm, setEuclidDist_eq_top_of_empty_left]

lemma setEuclidDist_eq_top_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} :
    setEuclidDist A B = ⊤ ↔ A = ∅ ∨ B = ∅ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hem
    rw [not_or, ← Ne, ← Ne, ← Set.nonempty_iff_ne_empty, ← Set.nonempty_iff_ne_empty] at hem
    rcases hem with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact edist_ne_top x y (top_le_iff.mp (h ▸ setEuclidDist_le_of_mem hx hy))
  · rintro (rfl | rfl)
    · exact setEuclidDist_eq_top_of_empty_left B
    · exact setEuclidDist_eq_top_of_empty_right A

lemma setEuclidDist_ne_top_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} :
    setEuclidDist A B ≠ ⊤ ↔ A.Nonempty ∧ B.Nonempty := by
  rw [ne_eq, setEuclidDist_eq_top_iff, not_or, Set.nonempty_iff_ne_empty,
    Set.nonempty_iff_ne_empty]

lemma setEuclidDist_lt_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ≥0∞} :
    setEuclidDist A B < r ↔ ∃ x ∈ A, ∃ y ∈ B, edist x y < r := by
  simp only [setEuclidDist_def, iInf_lt_iff, exists_prop]

/-- Two subsets at positive `setEuclidDist` are disjoint. -/
lemma disjoint_of_pos_setEuclidDist {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (h : 0 < setEuclidDist A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun _ hxA hxB ↦
    (not_le_of_gt h) (by simpa only [edist_self] using setEuclidDist_le_of_mem hxA hxB)

/-- Two subsets separated by at least `ENNReal.ofReal r` with `0 < r` are disjoint. -/
lemma disjoint_of_pos_le_setEuclidDist {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hr : 0 < r) (h : ENNReal.ofReal r ≤ setEuclidDist A B) : Disjoint A B :=
  disjoint_of_pos_setEuclidDist ((ENNReal.ofReal_pos.mpr hr).trans_le h)

@[simp, grind =] lemma setEuclidDist_singleton_singleton {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) :
    setEuclidDist {x} {y} = edist x y := by simp [setEuclidDist_def]

lemma ofReal_le_setEuclidDist_image_intToEuclid_iff {n : ℕ} {A B : Set (Fin n → ℤ)} {r : ℝ} :
    ENNReal.ofReal r ≤ setEuclidDist (intToEuclid '' A) (intToEuclid '' B) ↔
      ∀ x ∈ A, ∀ y ∈ B, r ≤ euclidDist x y := by
  rw [ofReal_le_setEuclidDist_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    euclidDist_def]

end EuclidEmbedding

section NormEquivalence

/-- Lower norm comparison on $\mathbb{Z}^n$: $\|x\|_\infty \le \|x\|_2$. -/
theorem intVecSupNorm_le_euclidNorm {n : ℕ} (x : Fin n → ℤ) :
    (intVecSupNorm x : ℝ) ≤ euclidNorm x := by
  cases n with
  | zero => rw [intVecSupNorm_def]; simp [euclidNorm_nonneg]
  | succ m =>
    rw [intVecSupNorm_def]
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (m + 1) ↦ (x j).natAbs)
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hi]
    have hcast : ((x i).natAbs : ℝ) = ‖intToEuclid x i‖ := by
      rw [intToEuclid_apply, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast]
    exact hcast.trans_le (PiLp.norm_apply_le (intToEuclid x) i)

/-- Upper norm comparison on $\mathbb{Z}^n$: $\|x\|_2 \le \sqrt{n}\,\|x\|_\infty$. -/
theorem euclidNorm_le_sqrt_mul_intVecSupNorm {n : ℕ} (x : Fin n → ℤ) :
    euclidNorm x ≤ Real.sqrt n * (intVecSupNorm x : ℝ) := by
  rw [euclidNorm_eq_sqrt_sum]
  have hsum : (∑ i : Fin n, (x i : ℝ) ^ 2) ≤ (n : ℝ) * (intVecSupNorm x : ℝ) ^ 2 := by
    calc (∑ i : Fin n, (x i : ℝ) ^ 2)
        ≤ ∑ _i : Fin n, (intVecSupNorm x : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have habs : |(x i : ℝ)| ≤ (intVecSupNorm x : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            exact Nat.cast_le.mpr (natAbs_le_intVecSupNorm x i)
          rw [← sq_abs (x i : ℝ)]
          exact sq_le_sq' (by linarith [abs_nonneg (x i : ℝ)]) habs
      _ = (n : ℝ) * (intVecSupNorm x : ℝ) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, (x i : ℝ) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * (intVecSupNorm x : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * (intVecSupNorm x : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Lower distance comparison on $\mathbb{Z}^n$: $\rho_\infty(x, y) \le \rho(x, y)$. -/
theorem intVecSupDist_le_euclidDist {n : ℕ} (x y : Fin n → ℤ) :
    (intVecSupDist x y : ℝ) ≤ euclidDist x y := by
  rw [intVecSupDist_def, euclidDist_eq_euclidNorm_sub]; exact intVecSupNorm_le_euclidNorm (x - y)

/-- Upper distance comparison on $\mathbb{Z}^n$: $\rho(x, y) \le \sqrt{n}\,\rho_\infty(x, y)$. -/
theorem euclidDist_le_sqrt_mul_intVecSupDist {n : ℕ} (x y : Fin n → ℤ) :
    euclidDist x y ≤ Real.sqrt n * (intVecSupDist x y : ℝ) := by
  rw [intVecSupDist_def, euclidDist_eq_euclidNorm_sub]
  exact euclidNorm_le_sqrt_mul_intVecSupNorm (x - y)

end NormEquivalence

section OrbitEuclidDist

variable {A : Type*} {n : ℕ}

/-- The Euclidean orbit distance on $F(A^{\mathbb{Z}^n})$ valued in $\mathbb{R}_{\ge 0}^\infty$:
equal to $\mathrm{ENNReal.ofReal}(\|g\|_2)$ when $y = g \cdot x$, and $\top$ when $x, y$ lie in
distinct shift orbits. -/
noncomputable def orbitEuclidDist (x y : addFreePart A (Fin n → ℤ)) : ℝ≥0∞ :=
  ⨅ (g : Fin n → ℤ) (_ : freeShift g x = y), ENNReal.ofReal (euclidNorm g)

lemma orbitEuclidDist_def (x y : addFreePart A (Fin n → ℤ)) :
    orbitEuclidDist x y =
      ⨅ (g : Fin n → ℤ) (_ : freeShift g x = y), ENNReal.ofReal (euclidNorm g) := by
  unfold orbitEuclidDist; rfl

/-- The Euclidean orbit distance from $x$ to its shift $g \cdot x$ equals
$\mathrm{ENNReal.ofReal}(\|g\|_2)$. -/
@[simp, grind =] theorem orbitEuclidDist_freeShift_eq (x : addFreePart A (Fin n → ℤ))
    (g : Fin n → ℤ) :
    orbitEuclidDist x (freeShift g x) = ENNReal.ofReal (euclidNorm g) := by
  rw [orbitEuclidDist_def]
  refine le_antisymm ?_ (le_iInf₂ fun g' hg' ↦ ?_)
  · exact iInf₂_le
      (f := fun g' (_ : freeShift g' x = freeShift g x) ↦ ENNReal.ofReal (euclidNorm g')) g rfl
  · rw [freeShift_eq_iff_eq.mp hg']

/-- The Euclidean orbit distance between $x$ and $y$ is $\top$ iff they lie in distinct orbits. -/
theorem orbitEuclidDist_eq_top_iff {x y : addFreePart A (Fin n → ℤ)} :
    orbitEuclidDist x y = ⊤ ↔ ¬ SameOrbit x y := by
  refine ⟨fun h ⟨g, hg⟩ ↦ ?_, fun h ↦ iInf₂_eq_top.mpr fun g hg ↦ (h ⟨g, hg⟩).elim⟩
  subst hg; rw [orbitEuclidDist_freeShift_eq] at h; exact ENNReal.ofReal_ne_top h

lemma orbitEuclidDist_ne_top_iff {x y : addFreePart A (Fin n → ℤ)} :
    orbitEuclidDist x y ≠ ⊤ ↔ SameOrbit x y := by
  rw [ne_eq, orbitEuclidDist_eq_top_iff, not_not]

@[simp, grind =] theorem orbitEuclidDist_self (x : addFreePart A (Fin n → ℤ)) :
    orbitEuclidDist x x = 0 := by simpa using orbitEuclidDist_freeShift_eq x 0

/-- Symmetry of `orbitEuclidDist`. -/
theorem orbitEuclidDist_symm (x y : addFreePart A (Fin n → ℤ)) :
    orbitEuclidDist x y = orbitEuclidDist y x := by
  by_cases h : SameOrbit x y
  · rcases h with ⟨g, rfl⟩
    let z : addFreePart A (Fin n → ℤ) := freeShift g x
    have hrhs : orbitEuclidDist z x = ENNReal.ofReal (euclidNorm (-g)) := by
      simpa [z] using orbitEuclidDist_freeShift_eq z (-g)
    change orbitEuclidDist x z = orbitEuclidDist z x
    rw [orbitEuclidDist_freeShift_eq, hrhs, euclidNorm_neg]
  · rw [orbitEuclidDist_eq_top_iff.mpr h, orbitEuclidDist_eq_top_iff.mpr fun hyx ↦ h hyx.symm]

/-- Triangle inequality for `orbitEuclidDist`. -/
theorem orbitEuclidDist_triangle (x y z : addFreePart A (Fin n → ℤ)) :
    orbitEuclidDist x z ≤ orbitEuclidDist x y + orbitEuclidDist y z := by
  by_cases hxy : SameOrbit x y
  · by_cases hyz : SameOrbit y z
    · rcases hxy with ⟨g₁, rfl⟩; rcases hyz with ⟨g₂, rfl⟩
      have h1 := orbitEuclidDist_freeShift_eq x g₁
      have h2 := orbitEuclidDist_freeShift_eq (freeShift g₁ x) g₂
      have h3 : orbitEuclidDist x (freeShift g₂ (freeShift g₁ x)) =
          ENNReal.ofReal (euclidNorm (g₂ + g₁)) := by
        rw [← freeShift_add, orbitEuclidDist_freeShift_eq]
      rw [h1, h2, h3, ← ENNReal.ofReal_add (euclidNorm_nonneg g₁) (euclidNorm_nonneg g₂)]
      exact ENNReal.ofReal_le_ofReal (add_comm (euclidNorm g₁) (euclidNorm g₂) ▸
        euclidNorm_add_le g₂ g₁)
    · rw [orbitEuclidDist_eq_top_iff.mpr hyz, add_top]; exact le_top
  · rw [orbitEuclidDist_eq_top_iff.mpr hxy, top_add]; exact le_top

lemma orbitEuclidDist_eq_zero_iff {x y : addFreePart A (Fin n → ℤ)} :
    orbitEuclidDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ orbitEuclidDist_self x⟩
  have hne : orbitEuclidDist x y ≠ ⊤ := by simp [h]
  rcases orbitEuclidDist_ne_top_iff.mp hne with ⟨g, rfl⟩
  rw [orbitEuclidDist_freeShift_eq, ENNReal.ofReal_eq_zero] at h
  rw [euclidNorm_eq_zero_iff.mp (le_antisymm h (euclidNorm_nonneg g)), freeShift_zero]

/-- On a single orbit, `orbitEuclidDist` agrees with `euclidDist`. -/
theorem orbitEuclidDist_freeShift_freeShift (x : addFreePart A (Fin n → ℤ))
    (g₁ g₂ : Fin n → ℤ) :
    orbitEuclidDist (freeShift g₁ x) (freeShift g₂ x) = ENNReal.ofReal (euclidDist g₁ g₂) := by
  have h : freeShift g₂ x = freeShift (g₂ - g₁) (freeShift g₁ x) := by
    rw [← freeShift_add, sub_add_cancel]
  rw [h, orbitEuclidDist_freeShift_eq, euclidDist_comm, euclidDist_eq_euclidNorm_sub]

/-- Lower bound transfer from $\ell^\infty$ orbit distance to Euclidean orbit distance. -/
theorem le_orbitEuclidDist_of_le_orbitDist {d : ℕ} {x y : addFreePart A (Fin n → ℤ)}
    (h : (d : ℕ∞) ≤ orbitDist x y) : (d : ℝ≥0∞) ≤ orbitEuclidDist x y := by
  by_cases horb : SameOrbit x y
  · rcases horb with ⟨g, rfl⟩
    rw [orbitDist_freeShift_eq, Nat.cast_le] at h
    rw [orbitEuclidDist_freeShift_eq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr h).trans (intVecSupNorm_le_euclidNorm g))
  · rw [orbitEuclidDist_eq_top_iff.mpr horb]; exact le_top

/-- Strict upper bound transfer from $\ell^\infty$ orbit distance to Euclidean orbit distance for
$n \ge 1$ and $d \ge 1$. -/
theorem orbitEuclidDist_lt_of_orbitDist_lt {d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {x y : addFreePart A (Fin n → ℤ)} (h : orbitDist x y < d) :
    orbitEuclidDist x y < ENNReal.ofReal (Real.sqrt n * d) := by
  rcases exists_freeShift_eq_and_intVecSupNorm_lt_of_orbitDist_lt h with ⟨g, rfl, hg⟩
  rw [Nat.cast_lt] at hg
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [orbitEuclidDist_freeShift_eq,
    ENNReal.ofReal_lt_ofReal_iff (mul_pos hsqrt (Nat.cast_pos.mpr hd))]
  exact (euclidNorm_le_sqrt_mul_intVecSupNorm g).trans_lt
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hg) hsqrt)

end OrbitEuclidDist

section RectFacesAndHulls

/-- The upper face $F_i^+(R) = \{x \in R \mid x + \mathbf{e}_i \notin R\}$ of a generalized
integer rectangle $R$ in direction $i$. -/
def rectUpperFace {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    Set (Fin n → ℤ) :=
  {x ∈ R.toSet | x + Combinatorics.Grid.stdBasisVec n i ∉ R.toSet}

lemma rectUpperFace_def {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFace R i = {x ∈ R.toSet | x + Combinatorics.Grid.stdBasisVec n i ∉ R.toSet} := by
  unfold rectUpperFace; rfl

lemma mem_rectUpperFace_iff_notMem {n : ℕ} {R : Combinatorics.Grid.GenIntRect n} {i : Fin n}
    {x : Fin n → ℤ} :
    x ∈ rectUpperFace R i ↔ x ∈ R.toSet ∧ x + Combinatorics.Grid.stdBasisVec n i ∉ R.toSet :=
  Iff.rfl

@[simp, grind =] lemma mem_rectUpperFace_iff {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {i : Fin n} {x : Fin n → ℤ} :
    x ∈ rectUpperFace R i ↔ x ∈ R.toSet ∧ x i = R.upper i := by
  rw [mem_rectUpperFace_iff_notMem]
  refine and_congr_right fun hx ↦ ?_
  rw [Combinatorics.Grid.GenIntRect.mem_toSet, not_forall]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hxi ↦ ⟨i, fun hi ↦ ?_⟩⟩
  · by_cases hji : j = i
    · subst hji; have hxj := hx j
      simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_self] at hj; omega
    · simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_ne hji, add_zero] at hj
      exact (hj (hx j)).elim
  · have hi2 := hi.2
    simp only [Pi.add_apply, Combinatorics.Grid.stdBasisVec_self, hxi] at hi2; omega

/-- Set equality characterizing `rectUpperFace` via $x_i = R.\mathrm{upper}_i$. -/
lemma rectUpperFace_eq {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFace R i = {x ∈ R.toSet | x i = R.upper i} := by ext x; simp

/-- Realization of `rectUpperFace` as an updated generalized integer rectangle. -/
lemma rectUpperFace_eq_updateCoord {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFace R i = (R.updateCoord i (R.upper i) (R.upper i) le_rfl).toSet := by
  ext x
  rw [mem_rectUpperFace_iff, Combinatorics.Grid.GenIntRect.mem_updateCoord_toSet_iff]
  refine ⟨fun ⟨hx, hxi⟩ ↦ ⟨⟨hxi.ge, hxi.le⟩, fun j _ ↦ hx j⟩,
    fun ⟨hxi, hrest⟩ ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · by_cases hji : j = i
    · subst hji; exact ⟨(R.le j).trans hxi.1, hxi.2⟩
    · exact hrest j hji
  · omega

/-- Every upper face of $R$ is a subset of $R$. -/
lemma rectUpperFace_subset {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFace R i ⊆ R.toSet := fun _ hx ↦ hx.1

/-- Every upper face of a generalized rectangle is nonempty. -/
lemma rectUpperFace_nonempty {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    (rectUpperFace R i).Nonempty :=
  ⟨R.upper, mem_rectUpperFace_iff.mpr ⟨R.upper_mem_toSet, rfl⟩⟩

/-- The lower face $F_i^-(R) = \{x \in R \mid x - \mathbf{e}_i \notin R\}$ of a generalized
integer rectangle $R$ in direction $i$. -/
def rectLowerFace {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    Set (Fin n → ℤ) :=
  {x ∈ R.toSet | x - Combinatorics.Grid.stdBasisVec n i ∉ R.toSet}

lemma rectLowerFace_def {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFace R i = {x ∈ R.toSet | x - Combinatorics.Grid.stdBasisVec n i ∉ R.toSet} := by
  unfold rectLowerFace; rfl

lemma mem_rectLowerFace_iff_notMem {n : ℕ} {R : Combinatorics.Grid.GenIntRect n} {i : Fin n}
    {x : Fin n → ℤ} :
    x ∈ rectLowerFace R i ↔ x ∈ R.toSet ∧ x - Combinatorics.Grid.stdBasisVec n i ∉ R.toSet :=
  Iff.rfl

lemma mem_rectLowerFace_iff_notMem_add_neg {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {i : Fin n} {x : Fin n → ℤ} :
    x ∈ rectLowerFace R i ↔ x ∈ R.toSet ∧ x + -Combinatorics.Grid.stdBasisVec n i ∉ R.toSet := by
  rw [← sub_eq_add_neg, mem_rectLowerFace_iff_notMem]

@[simp, grind =] lemma mem_rectLowerFace_iff {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {i : Fin n} {x : Fin n → ℤ} :
    x ∈ rectLowerFace R i ↔ x ∈ R.toSet ∧ x i = R.lower i := by
  rw [mem_rectLowerFace_iff_notMem]
  refine and_congr_right fun hx ↦ ?_
  rw [Combinatorics.Grid.GenIntRect.mem_toSet, not_forall]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hxi ↦ ⟨i, fun hi ↦ ?_⟩⟩
  · by_cases hji : j = i
    · subst hji; have hxj := hx j
      simp only [Pi.sub_apply, Combinatorics.Grid.stdBasisVec_self] at hj; omega
    · simp only [Pi.sub_apply, Combinatorics.Grid.stdBasisVec_ne hji, sub_zero] at hj
      exact (hj (hx j)).elim
  · have hi1 := hi.1
    simp only [Pi.sub_apply, Combinatorics.Grid.stdBasisVec_self, hxi] at hi1; omega

/-- Set equality characterizing `rectLowerFace` via $x_i = R.\mathrm{lower}_i$. -/
lemma rectLowerFace_eq {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFace R i = {x ∈ R.toSet | x i = R.lower i} := by ext x; simp

/-- Realization of `rectLowerFace` as an updated generalized integer rectangle. -/
lemma rectLowerFace_eq_updateCoord {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFace R i = (R.updateCoord i (R.lower i) (R.lower i) le_rfl).toSet := by
  ext x
  rw [mem_rectLowerFace_iff, Combinatorics.Grid.GenIntRect.mem_updateCoord_toSet_iff]
  refine ⟨fun ⟨hx, hxi⟩ ↦ ⟨⟨hxi.ge, hxi.le⟩, fun j _ ↦ hx j⟩,
    fun ⟨hxi, hrest⟩ ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · by_cases hji : j = i
    · subst hji; exact ⟨hxi.1, hxi.2.trans (R.le j)⟩
    · exact hrest j hji
  · omega

/-- Every lower face of $R$ is a subset of $R$. -/
lemma rectLowerFace_subset {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFace R i ⊆ R.toSet := fun _ hx ↦ hx.1

/-- Every lower face of a generalized rectangle is nonempty. -/
lemma rectLowerFace_nonempty {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    (rectLowerFace R i).Nonempty :=
  ⟨R.lower, mem_rectLowerFace_iff.mpr ⟨R.lower_mem_toSet, rfl⟩⟩

/-- Opposite faces of a nondegenerate rectangle are disjoint. -/
lemma disjoint_rectLowerFace_rectUpperFace {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    (hR : R.IsNondegen) (i : Fin n) :
    Disjoint (rectLowerFace R i) (rectUpperFace R i) := by
  rw [Set.disjoint_left]
  intro x hxL hxU
  have hL := (mem_rectLowerFace_iff.mp hxL).2
  have hU := (mem_rectUpperFace_iff.mp hxU).2
  have hlt := hR i
  omega

/-- The real Euclidean box $\prod_i [R.\mathrm{lower}_i, R.\mathrm{upper}_i] \subseteq \mathbb{R}^n$
associated to a generalized integer rectangle $R$. -/
def rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (R.lower i : ℝ) ≤ x i ∧ x i ≤ (R.upper i : ℝ)}

lemma rectHull_def {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    rectHull R =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, (R.lower i : ℝ) ≤ x i ∧ x i ≤ (R.upper i : ℝ)} := by
  unfold rectHull; rfl

@[simp, grind =] lemma mem_rectHull_iff {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rectHull R ↔ ∀ i : Fin n, (R.lower i : ℝ) ≤ x i ∧ x i ≤ (R.upper i : ℝ) := Iff.rfl

lemma intToEuclid_mem_rectHull_iff {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {x : Fin n → ℤ} :
    intToEuclid x ∈ rectHull R ↔ x ∈ R.toSet := by
  simp only [mem_rectHull_iff, intToEuclid_apply, Int.cast_le,
    Combinatorics.Grid.GenIntRect.mem_toSet]

/-- `rectHull R` is convex in `EuclideanSpace ℝ (Fin n)`. -/
lemma convex_rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) : Convex ℝ (rectHull R) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i; have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have h1 : a * (R.lower i : ℝ) + b * (R.lower i : ℝ) = (R.lower i : ℝ) := by
      linear_combination (R.lower i : ℝ) * hab
    linarith [mul_le_mul_of_nonneg_left hxi.1 ha, mul_le_mul_of_nonneg_left hyi.1 hb]
  · have h2 : a * (R.upper i : ℝ) + b * (R.upper i : ℝ) = (R.upper i : ℝ) := by
      linear_combination (R.upper i : ℝ) * hab
    linarith [mul_le_mul_of_nonneg_left hxi.2 ha, mul_le_mul_of_nonneg_left hyi.2 hb]

/-- `rectHull R` is closed in `EuclideanSpace ℝ (Fin n)`. -/
lemma isClosed_rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    IsClosed (rectHull R) := by
  have heq : rectHull R = (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
      (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (R.lower i : ℝ) (R.upper i : ℝ)) := by
    ext x; simp [Pi.le_def, forall_and]
  exact heq ▸ IsClosed.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc)

/-- `rectHull R` is compact in `EuclideanSpace ℝ (Fin n)`. -/
lemma isCompact_rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    IsCompact (rectHull R) := by
  have heq : rectHull R = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (R.lower i : ℝ) (R.upper i : ℝ)) := by
    ext x; refine ⟨fun hx ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ) x, fun i _ ↦ hx i, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i; exact hy i (Set.mem_univ i)
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- Every generalized rectangle hull is nonempty. -/
lemma nonempty_rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) : (rectHull R).Nonempty :=
  ⟨intToEuclid R.lower, intToEuclid_mem_rectHull_iff.mpr R.lower_mem_toSet⟩

/-- Every `rectHull R` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_rectHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    TauCeti.IsConvexPolyhedron (rectHull R) := by
  have heq : rectHull R =
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.toContinuousAffineMap ⁻¹'
        (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (R.lower i : ℝ) (R.upper i : ℝ)) := by
    ext x; simp [Pi.le_def, forall_and]
  exact heq ▸ (TauCeti.isConvexPolyhedron_pi_Icc (fun i : Fin n ↦ (R.lower i : ℝ))
    (fun i : Fin n ↦ (R.upper i : ℝ))).preimage _

private def insertZeroAffine {n : ℕ} (c : ℝ) :
    EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun v := WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) c (fun j ↦ v j))
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (fun j ↦ v j))
      map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
      map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp }
  map_vadd' := fun _ _ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [add_comm]

private lemma insertZeroAffine_apply {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    insertZeroAffine c v i = Fin.cons (α := fun _ ↦ ℝ) c (fun j ↦ v j) i := rfl

private lemma rectHull_subset_convexHull_corners :
    ∀ {n : ℕ} (R : Combinatorics.Grid.GenIntRect n),
      rectHull R ⊆ convexHull ℝ (intToEuclid '' Set.range R.corner)
  | 0, R => fun x _ ↦ by
    rw [Subsingleton.elim x (intToEuclid (R.corner (fun _ ↦ false)))]
    exact subset_convexHull ℝ _ ⟨R.corner (fun _ ↦ false), ⟨fun _ ↦ false, rfl⟩, rfl⟩
  | n + 1, R => fun x hx ↦ by
    let R' : Combinatorics.Grid.GenIntRect n := R.dropCoord 0
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ x j.succ)
    have hy : y ∈ convexHull ℝ (intToEuclid '' Set.range R'.corner) :=
      rectHull_subset_convexHull_corners R' fun j ↦ by
        simpa only [R', Combinatorics.Grid.GenIntRect.dropCoord_lower,
          Combinatorics.Grid.GenIntRect.dropCoord_upper, Fin.succAbove_zero, y,
          PiLp.toLp_apply] using hx j.succ
    have hslice : ∀ (b : Bool),
        insertZeroAffine (if b then (R.upper 0 : ℝ) else (R.lower 0 : ℝ)) y ∈
          convexHull ℝ (intToEuclid '' Set.range R.corner) := fun b ↦ by
      have hmem : insertZeroAffine (if b then (R.upper 0 : ℝ) else (R.lower 0 : ℝ)) y ∈
          insertZeroAffine (if b then (R.upper 0 : ℝ) else (R.lower 0 : ℝ)) ''
            convexHull ℝ (intToEuclid '' Set.range R'.corner) := ⟨y, hy, rfl⟩
      rw [AffineMap.image_convexHull] at hmem
      refine convexHull_mono ?_ hmem
      rintro _ ⟨_, ⟨_, ⟨m', rfl⟩, rfl⟩, rfl⟩
      refine ⟨R.corner (Fin.cons b m'), ⟨Fin.cons b m', rfl⟩, ?_⟩
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · cases b <;> simp [insertZeroAffine_apply]
      · simp [insertZeroAffine_apply, R']
    have hlow : insertZeroAffine (R.lower 0 : ℝ) y ∈
        convexHull ℝ (intToEuclid '' Set.range R.corner) := hslice false
    have hhigh : insertZeroAffine (R.upper 0 : ℝ) y ∈
        convexHull ℝ (intToEuclid '' Set.range R.corner) := hslice true
    have hx0 := hx 0
    by_cases heq : R.lower 0 = R.upper 0
    · have hx_eq : x = insertZeroAffine (R.lower 0 : ℝ) y := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · have heqR : (R.lower 0 : ℝ) = (R.upper 0 : ℝ) := by exact_mod_cast heq
          simp [insertZeroAffine_apply, le_antisymm (hx0.2.trans heqR.symm.le) hx0.1]
        · simp [insertZeroAffine_apply, y]
      rwa [hx_eq]
    · have hden : (0 : ℝ) < (R.upper 0 : ℝ) - (R.lower 0 : ℝ) :=
        sub_pos.mpr (by exact_mod_cast lt_of_le_of_ne (R.le 0) heq)
      let t : ℝ := (x 0 - (R.lower 0 : ℝ)) / ((R.upper 0 : ℝ) - (R.lower 0 : ℝ))
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx0.1) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hx0.2 _)
      have hx_eq : (1 - t) • insertZeroAffine (R.lower 0 : ℝ) y +
          t • insertZeroAffine (R.upper 0 : ℝ) y = x := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, insertZeroAffine_apply,
            Fin.cons_zero, t]
          field_simp [hden.ne']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, insertZeroAffine_apply,
            Fin.cons_succ, y]
          change (1 - t) * x j.succ + t * x j.succ = x j.succ; ring
      exact hx_eq ▸ (convex_convexHull ℝ _) hlow hhigh (sub_nonneg.mpr ht1) ht0
        (sub_add_cancel 1 t)

/-- `rectHull R` equals the convex hull of the $2^n$ embedded corners of $R$. -/
theorem rectHull_eq_convexHull_corners {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    rectHull R = convexHull ℝ (intToEuclid '' Set.range R.corner) :=
  Subset.antisymm (rectHull_subset_convexHull_corners R) <| convexHull_min
    (by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact intToEuclid_mem_rectHull_iff.mpr (R.corner_mem_toSet m))
    (convex_rectHull R)

/-- `rectHull R` equals the convex hull of `intToEuclid '' R.toSet`. -/
theorem rectHull_eq_convexHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) :
    rectHull R = convexHull ℝ (intToEuclid '' R.toSet) :=
  Subset.antisymm
    (rectHull_eq_convexHull_corners R ▸ convexHull_mono
      (Set.image_mono fun _ ⟨m, hm⟩ ↦ hm ▸ R.corner_mem_toSet m))
    (convexHull_min (fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ intToEuclid_mem_rectHull_iff.mpr hx)
      (convex_rectHull R))

/-- The real convex hull of the upper face `rectUpperFace R i` in $\mathbb{R}^n$. -/
def rectUpperFaceHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (intToEuclid '' rectUpperFace R i)

lemma rectUpperFaceHull_def {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFaceHull R i = convexHull ℝ (intToEuclid '' rectUpperFace R i) := by
  unfold rectUpperFaceHull; rfl

/-- The real convex hull of the lower face `rectLowerFace R i` in $\mathbb{R}^n$. -/
def rectLowerFaceHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (intToEuclid '' rectLowerFace R i)

lemma rectLowerFaceHull_def {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFaceHull R i = convexHull ℝ (intToEuclid '' rectLowerFace R i) := by
  unfold rectLowerFaceHull; rfl

private lemma rectHull_updateCoord_eq {n : ℕ} (R : Combinatorics.Grid.GenIntRect n)
    (i : Fin n) (c : ℤ) (hc : R.lower i ≤ c ∧ c ≤ R.upper i) :
    rectHull (R.updateCoord i c c le_rfl) = {x ∈ rectHull R | x i = (c : ℝ)} := by
  ext x; simp only [mem_rectHull_iff, mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hx, hxi⟩ j ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; have hxj := hx j
      simp only [Combinatorics.Grid.GenIntRect.updateCoord_lower,
        Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_self] at hxj
      exact ⟨(Int.cast_le.mpr hc.1).trans hxj.1, hxj.2.trans (Int.cast_le.mpr hc.2)⟩
    · simpa only [Combinatorics.Grid.GenIntRect.updateCoord_lower,
        Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_of_ne hji] using hx j
  · have hxi' := hx i
    simp only [Combinatorics.Grid.GenIntRect.updateCoord_lower,
      Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_self] at hxi'
    exact le_antisymm hxi'.2 hxi'.1
  · by_cases hji : j = i
    · subst hji
      simp only [Combinatorics.Grid.GenIntRect.updateCoord_lower,
        Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_self]
      exact ⟨hxi.ge, hxi.le⟩
    · simpa only [Combinatorics.Grid.GenIntRect.updateCoord_lower,
        Combinatorics.Grid.GenIntRect.updateCoord_upper, Function.update_of_ne hji] using hx j

/-- The convex hull of an upper face equals the slice `{x ∈ rectHull R | x i = R.upper i}`. -/
theorem rectUpperFaceHull_eq {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFaceHull R i = {x ∈ rectHull R | x i = (R.upper i : ℝ)} := by
  rw [rectUpperFaceHull_def, rectUpperFace_eq_updateCoord, ← rectHull_eq_convexHull]
  exact rectHull_updateCoord_eq R i (R.upper i) ⟨R.le i, le_rfl⟩

/-- The convex hull of a lower face equals the slice `{x ∈ rectHull R | x i = R.lower i}`. -/
theorem rectLowerFaceHull_eq {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFaceHull R i = {x ∈ rectHull R | x i = (R.lower i : ℝ)} := by
  rw [rectLowerFaceHull_def, rectLowerFace_eq_updateCoord, ← rectHull_eq_convexHull]
  exact rectHull_updateCoord_eq R i (R.lower i) ⟨le_rfl, R.le i⟩

@[simp, grind =] lemma mem_rectUpperFaceHull_iff {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rectUpperFaceHull R i ↔ x ∈ rectHull R ∧ x i = (R.upper i : ℝ) := by
  rw [rectUpperFaceHull_eq]; rfl

@[simp, grind =] lemma mem_rectLowerFaceHull_iff {n : ℕ} {R : Combinatorics.Grid.GenIntRect n}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rectLowerFaceHull R i ↔ x ∈ rectHull R ∧ x i = (R.lower i : ℝ) := by
  rw [rectLowerFaceHull_eq]; rfl

/-- Every upper face hull is contained in `rectHull R`. -/
lemma rectUpperFaceHull_subset {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectUpperFaceHull R i ⊆ rectHull R := fun _ hx ↦ (mem_rectUpperFaceHull_iff.mp hx).1

/-- Every lower face hull is contained in `rectHull R`. -/
lemma rectLowerFaceHull_subset {n : ℕ} (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    rectLowerFaceHull R i ⊆ rectHull R := fun _ hx ↦ (mem_rectLowerFaceHull_iff.mp hx).1

/-- Every upper face hull of $R$ is a convex polyhedron. -/
theorem isConvexPolyhedron_rectUpperFaceHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n)
    (i : Fin n) : TauCeti.IsConvexPolyhedron (rectUpperFaceHull R i) := by
  rw [rectUpperFaceHull_def, rectUpperFace_eq_updateCoord, ← rectHull_eq_convexHull]
  exact isConvexPolyhedron_rectHull _

/-- Every lower face hull of $R$ is a convex polyhedron. -/
theorem isConvexPolyhedron_rectLowerFaceHull {n : ℕ} (R : Combinatorics.Grid.GenIntRect n)
    (i : Fin n) : TauCeti.IsConvexPolyhedron (rectLowerFaceHull R i) := by
  rw [rectLowerFaceHull_def, rectLowerFace_eq_updateCoord, ← rectHull_eq_convexHull]
  exact isConvexPolyhedron_rectHull _

/-- Opposite faces of a nondegenerate rectangle hull are disjoint. -/
lemma disjoint_rectLowerFaceHull_rectUpperFaceHull {n : ℕ}
    {R : Combinatorics.Grid.GenIntRect n} (hR : R.IsNondegen) (i : Fin n) :
    Disjoint (rectLowerFaceHull R i) (rectUpperFaceHull R i) := by
  rw [Set.disjoint_left]; intro x hxL hxU
  linarith [(mem_rectLowerFaceHull_iff.mp hxL).2, (mem_rectUpperFaceHull_iff.mp hxU).2,
    Int.cast_lt (R := ℝ).mpr (hR i)]

/-- The Euclidean distance between opposite face hulls of $R$ along coordinate $i$ equals
`R.sideLen i`. -/
theorem setEuclidDist_rectLowerFaceHull_rectUpperFaceHull {n : ℕ}
    (R : Combinatorics.Grid.GenIntRect n) (i : Fin n) :
    setEuclidDist (rectLowerFaceHull R i) (rectUpperFaceHull R i) = (R.sideLen i : ℝ≥0∞) := by
  have hsideR : (R.sideLen i : ℝ) = (R.upper i : ℝ) - (R.lower i : ℝ) := by
    exact_mod_cast R.natCast_sideLen i
  refine le_antisymm ?_ ?_
  · let y : Fin n → ℤ := Function.update R.lower i (R.upper i)
    have hy_mem : y ∈ rectUpperFace R i := mem_rectUpperFace_iff.mpr
      ⟨fun j ↦ by by_cases hji : j = i <;> [subst hji; skip] <;> simp [y, *, R.le j], by simp [y]⟩
    have hxL : intToEuclid R.lower ∈ rectLowerFaceHull R i :=
      subset_convexHull ℝ _ ⟨R.lower, mem_rectLowerFace_iff.mpr ⟨R.lower_mem_toSet, rfl⟩, rfl⟩
    have hyU : intToEuclid y ∈ rectUpperFaceHull R i := subset_convexHull ℝ _ ⟨y, hy_mem, rfl⟩
    have hdist : dist (intToEuclid R.lower) (intToEuclid y) = (R.sideLen i : ℝ) := by
      rw [← euclidDist_def, euclidDist_eq_sqrt_sum, Finset.sum_eq_single i]
      · rw [show ((R.lower i : ℝ) - (y i : ℝ)) ^ 2 = (R.sideLen i : ℝ) ^ 2 by
            simp only [y, Function.update_self, hsideR]; ring,
          Real.sqrt_sq (Nat.cast_nonneg _)]
      · intro j _ hji; simp [y, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact (setEuclidDist_le_of_mem hxL hyU).trans_eq
      (by rw [edist_dist, hdist, ENNReal.ofReal_natCast])
  · rw [← ENNReal.ofReal_natCast, ofReal_le_setEuclidDist_iff]
    intro x hx y hy
    have hxi := (mem_rectLowerFaceHull_iff.mp hx).2
    have hyi := (mem_rectUpperFaceHull_iff.mp hy).2
    have hnonneg : (0 : ℝ) ≤ (R.upper i : ℝ) - (R.lower i : ℝ) :=
      sub_nonneg.mpr (Int.cast_le.mpr (R.le i))
    calc (R.sideLen i : ℝ) = |x i - y i| := by
            rw [hxi, hyi, abs_sub_comm, abs_of_nonneg hnonneg, hsideR]
      _ ≤ dist x y := Real.dist_eq (x i) (y i) ▸ PiLp.dist_apply_le x y i

end RectFacesAndHulls

section BasicMarkersAndRegions

/-- Basic Euclidean clopen marker lemma: for every dimension $n \ge 1$ and integer separation
parameter $d \ge 1$, there exists a clopen set $M \subseteq F(2^{\mathbb{Z}^n})$ whose distinct
same-orbit points have Euclidean orbit distance at least $d$ and such that every point lies at
strict Euclidean orbit distance less than $\sqrt{n}\,d$ from $M$. -/
theorem exists_clopen_marker_euclid_bool_intVec (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ M : Set (addFreePart Bool (Fin n → ℤ)),
      IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ),
        ∃ y ∈ M, orbitEuclidDist x y < ENNReal.ofReal (Real.sqrt n * d)) := by
  obtain ⟨M, hclop, hsep, hcov⟩ := exists_clopen_marker_bool_intVec n d hd
  refine ⟨M, hclop, fun x hx y hy hne horb ↦ ?_, fun x ↦ ?_⟩
  · exact le_orbitEuclidDist_of_le_orbitDist (hsep x hx y hy hne horb)
  · obtain ⟨y, hyM, hy_dist⟩ := hcov x
    exact ⟨y, hyM, orbitEuclidDist_lt_of_orbitDist_lt hn hd hy_dist⟩

/-- Marker regions lemma: for every $n \in \mathbb{N}$ and integer $D \ge 1$, there exist an
equivalence relation $E$ on $F(2^{\mathbb{Z}^n})$ and a locally constant region map
`reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect n` such that:
1. $E$ is closed in $F(2^{\mathbb{Z}^n}) \times F(2^{\mathbb{Z}^n})$, shift-wise clopen, and
   contained in the shift orbit equivalence relation;
2. every `reg x` is a nondegenerate $n$-dimensional integer rectangle containing $0$ with all side
   lengths in $\{D, D + 1\}$;
3. `reg` is shift-equivariant within each class and determines the $E$-equivalence class of $x$
   via $E\,x\,(g \cdot x) \iff g \in (\mathrm{reg}\,x).\mathrm{toSet}$. -/
theorem exists_clopen_markerRegions_bool_intVec (n D : ℕ) (hD : 1 ≤ D) :
    ∃ (E : addFreePart Bool (Fin n → ℤ) → addFreePart Bool (Fin n → ℤ) → Prop)
      (reg : addFreePart Bool (Fin n → ℤ) → Combinatorics.Grid.GenIntRect n),
      Equivalence E ∧
      IsClosed {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) | E p.1 p.2} ∧
      (∀ g : Fin n → ℤ, IsClopen {x : addFreePart Bool (Fin n → ℤ) | E x (freeShift g x)}) ∧
      (∀ x y : addFreePart Bool (Fin n → ℤ), E x y → SameOrbit x y) ∧
      IsLocallyConstant reg ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), (0 : Fin n → ℤ) ∈ (reg x).toSet) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), (reg x).IsNondegen) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ i : Fin n,
        (reg x).sideLen i = D ∨ (reg x).sideLen i = D + 1) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ g ∈ (reg x).toSet,
        (reg (freeShift g x)).lower = (reg x).lower - g ∧
        (reg (freeShift g x)).upper = (reg x).upper - g) ∧
      (∀ x : addFreePart Bool (Fin n → ℤ), ∀ g : Fin n → ℤ,
        E x (freeShift g x) ↔ g ∈ (reg x).toSet) := by
  obtain ⟨reg, hlc, hsideCard, hzero, hshift, hequiv, hclosed, hslice⟩ :=
    exists_clopen_rect_region_map_bool_intVec n (D + 1) (Nat.le_add_left 1 D)
  have hsideLen : ∀ x (i : Fin n), (reg x).sideLen i = D ∨ (reg x).sideLen i = D + 1 := fun x i ↦ by
    have hrel := (reg x).sideCard_eq_sideLen_add_one i
    rcases hsideCard x i with h1 | h2 <;> [left; right] <;> omega
  have hnondegen : ∀ x, (reg x).IsNondegen := fun x ↦
    Combinatorics.Grid.GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by
      rcases hsideLen x i with h1 | h2 <;> omega
  exact ⟨fun x y ↦ ∃ g ∈ (reg x).toSet, freeShift g x = y, reg, hequiv, hclosed, hslice,
    fun _ _ ⟨g, _, hxy⟩ ↦ ⟨g, hxy⟩, hlc, hzero, hnondegen, hsideLen, hshift, fun _ g ↦
      ⟨fun ⟨_, hg', hfg⟩ ↦ (freeShift_eq_iff_eq.mp hfg) ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩⟩

end BasicMarkersAndRegions

section Witnesses

/-- Concrete non-vacuity witness: on $F(2^{\mathbb{Z}^2})$, there exists a clopen Euclidean
$2$-marker $M$ that is both nonempty and co-nonempty. -/
theorem exists_clopen_marker_euclid_bool_intVec_two_two :
    ∃ M : Set (addFreePart Bool (Fin 2 → ℤ)),
      IsClopen M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (2 : ℝ≥0∞) ≤ orbitEuclidDist x y) ∧
      (∀ x : addFreePart Bool (Fin 2 → ℤ),
        ∃ y ∈ M, orbitEuclidDist x y < ENNReal.ofReal (Real.sqrt 2 * 2)) ∧
      M.Nonempty ∧ Mᶜ.Nonempty := by
  obtain ⟨M, hclop, hsep, hcov⟩ :=
    exists_clopen_marker_euclid_bool_intVec 2 2 (by decide) (by decide)
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨y, hyM, _⟩ := hcov x₀
  let e₀ : Fin 2 → ℤ := Combinatorics.Grid.stdBasisVec 2 0
  have hne : y ≠ freeShift e₀ y := fun heq ↦
    Combinatorics.Grid.stdBasisVec_ne_zero (0 : Fin 2) (eq_zero_of_freeShift_eq heq.symm)
  refine ⟨M, hclop, hsep, hcov, ⟨y, hyM⟩, ⟨freeShift e₀ y, fun hmem ↦ ?_⟩⟩
  have hge := hsep y hyM (freeShift e₀ y) hmem hne ⟨e₀, rfl⟩
  rw [orbitEuclidDist_freeShift_eq, euclidNorm_stdBasisVec, ENNReal.ofReal_one] at hge
  norm_num at hge

/-- Sharpness witness: the dimension assumption $1 \le n$ in
`exists_clopen_marker_euclid_bool_intVec` cannot be dropped, because for $n = 0$
we have $\sqrt{0}\,d = 0$, making strict inequality `orbitEuclidDist x y < 0` impossible. -/
theorem not_exists_clopen_marker_euclid_zero_dim (d : ℕ) :
    ¬ ∃ M : Set (addFreePart Bool (Fin 0 → ℤ)),
      ∀ x : addFreePart Bool (Fin 0 → ℤ),
        ∃ y ∈ M, orbitEuclidDist x y < ENNReal.ofReal (Real.sqrt 0 * d) := by
  rintro ⟨M, hcov⟩
  have := nontrivial_addFreePart_bool_intVec 0
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 0 → ℤ)))
  obtain ⟨_, _, hlt⟩ := hcov x; simp at hlt

/-- Concrete non-vacuity witness on $\mathbb{Z}^2$: for $R = [0, 2] \times [1, 4]$, the opposite
face hulls are disjoint and have exact Euclidean set distances $2$ and $3$. -/
theorem exists_genIntRect_faceHull_distances_two_dim :
    ∃ R : Combinatorics.Grid.GenIntRect 2,
      R.IsNondegen ∧
      Disjoint (rectLowerFaceHull R 0) (rectUpperFaceHull R 0) ∧
      Disjoint (rectLowerFaceHull R 1) (rectUpperFaceHull R 1) ∧
      setEuclidDist (rectLowerFaceHull R 0) (rectUpperFaceHull R 0) = 2 ∧
      setEuclidDist (rectLowerFaceHull R 1) (rectUpperFaceHull R 1) = 3 := by
  let R : Combinatorics.Grid.GenIntRect 2 := ⟨![0, 1], ![2, 4], fun i ↦ by fin_cases i <;> decide⟩
  have hnd : R.IsNondegen := fun i ↦ by fin_cases i <;> decide
  have hs0 : R.sideLen 0 = 2 := by decide
  have hs1 : R.sideLen 1 = 3 := by decide
  refine ⟨R, hnd, disjoint_rectLowerFaceHull_rectUpperFaceHull hnd 0,
    disjoint_rectLowerFaceHull_rectUpperFaceHull hnd 1, ?_, ?_⟩
  · rw [setEuclidDist_rectLowerFaceHull_rectUpperFaceHull, hs0]; norm_num
  · rw [setEuclidDist_rectLowerFaceHull_rectUpperFaceHull, hs1]; norm_num

end Witnesses

end Papers.arxiv_2606_15627
