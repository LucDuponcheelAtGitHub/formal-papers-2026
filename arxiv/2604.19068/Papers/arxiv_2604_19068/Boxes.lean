module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Topology

/-!
# Axis-Aligned Interval Boxes in Euclidean Space

Closed axis-aligned interval boxes `IntervalBox n` in `EuclideanSpace ℝ (Fin n)`, built over
`NonemptyInterval ℝ` from `PaperLib.Analysis.IntervalCalculus.Basic`:

1. **Box carrier and pointwise operations**: `IntervalBox n` with `SetLike`, convexity,
   closedness, compactness, coordinatewise Minkowski addition `Add`, scalar scaling `SMul ℝ`,
   centered hypercubes `IntervalBox.centered` (`[-\varepsilon, \varepsilon]^n`), and general
   midpoint-radius boxes `IntervalBox.ofMidRad`.
2. **Metric and measure invariants**: coordinatewise midpoint `IntervalBox.mid`, half-radius
   `IntervalBox.halfRadius`, maximum coordinate width `IntervalBox.width`, Euclidean volume
   `IntervalBox.volume`, and monotonicity under box inclusion.
3. **Intersection, distributivity, and $2^n$-bisection**: `IntervalBox.inter`, Minkowski
   distributivity `IntervalBox.add_inter_add_eq`, closed convex hull containment
   `IntervalBox.closedConvexHull_subset`, and $2^n$-subbox bisection `IntervalBox.splitAt` /
   `IntervalBox.split`.

## Main declarations

* `Papers.«arxiv-2604.19068».IntervalBox`: closed axis-aligned boxes in `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2604.19068».IntervalBox.centered`, `IntervalBox.ofMidRad`, `IntervalBox.mid`,
  `IntervalBox.halfRadius`, `IntervalBox.width`, `IntervalBox.volume`.
* `Papers.«arxiv-2604.19068».IntervalBox.inter`, `IntervalBox.add_inter_add_eq`,
  `IntervalBox.closedConvexHull_subset`.
* `Papers.«arxiv-2604.19068».IntervalBox.splitAt`, `IntervalBox.split`,
  `IntervalBox.iUnion_split_eq`, `IntervalBox.card_split_le`, `IntervalBox.width_splitAt`.

## Source correspondence

* `inc/1-intro.tex` (`Section 1: Introduction`, $\varepsilon$-cover specification):
  boxes $B_0, B_i \in \mathbb{I}\mathbb{R}^n$ and centered hypercubes
  $[-\varepsilon, \varepsilon]^n$.
* `inc/3-overview.tex` (`Section 3: Overview of the End-Cover
  Algorithm`): $2^n$-subbox subdivision $\mathrm{Split}(E_0)$ and maximum width $\mathrm{width}(E)$.
* `inc/5-experiment.tex` (`Section 5: Experiments`,
  volume ratio $\sigma$): box volume $\mathrm{vol}(\cdot)$.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

/-- A closed axis-aligned box in `EuclideanSpace ℝ (Fin n)`, specified by a compact real
interval `NonemptyInterval ℝ` in each coordinate. -/
@[ext]
structure IntervalBox (n : ℕ) where
  /-- Coordinate intervals of the box. -/
  coord : Fin n → NonemptyInterval ℝ

instance {n : ℕ} : DecidableEq (IntervalBox n) := Classical.decEq _

namespace IntervalBox

private lemma coord_subset_coord_of_subset {n : ℕ} {A B : IntervalBox n}
    (h : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ A.coord i} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ B.coord i}) (i : Fin n) :
    (A.coord i : Set ℝ) ⊆ (B.coord i : Set ℝ) := by
  classical
  intro r hr
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j ↦ if j = i then r else (A.coord j).fst
  have hyA : ∀ j, y j ∈ A.coord j := fun j ↦ by
    change (if j = i then r else (A.coord j).fst) ∈ A.coord j
    split_ifs with hji
    · subst hji; exact hr
    · exact left_mem_Icc.mpr (A.coord j).fst_le_snd
  have hyB := h hyA i
  simpa [y] using hyB

instance (n : ℕ) : SetLike (IntervalBox n) (EuclideanSpace ℝ (Fin n)) where
  coe B := {x | ∀ i, x i ∈ B.coord i}
  coe_injective A B h := by
    apply IntervalBox.ext
    funext i
    apply SetLike.coe_injective
    exact subset_antisymm (coord_subset_coord_of_subset h.subset i)
      (coord_subset_coord_of_subset h.superset i)

variable {n : ℕ}

/-- Membership characterization for `IntervalBox`. -/
theorem mem_def (B : IntervalBox n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B ↔ ∀ i, x i ∈ B.coord i := Iff.rfl

@[simp, grind =]
theorem mem_iff (B : IntervalBox n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B ↔ ∀ i, x i ∈ B.coord i := Iff.rfl

/-- Every `IntervalBox` is nonempty. -/
theorem coe_nonempty (B : IntervalBox n) : (B : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨WithLp.toLp 2 fun i ↦ (B.coord i).fst,
    fun i ↦ left_mem_Icc.mpr (B.coord i).fst_le_snd⟩

/-- Every `IntervalBox` is a convex subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_coe (B : IntervalBox n) : Convex ℝ (B : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ (B.coord i : Set ℝ)
  exact (convex_Icc _ _) (hx i) (hy i) ha hb hab

/-- Every `IntervalBox` is a closed subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_coe (B : IntervalBox n) : IsClosed (B : Set (EuclideanSpace ℝ (Fin n))) := by
  have heq : (B : Set (EuclideanSpace ℝ (Fin n))) =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' (B.coord i : Set ℝ) := by
    ext x
    simp [mem_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- The closed convex hull of any subset of an `IntervalBox` remains inside the box. -/
theorem closedConvexHull_subset (B : IntervalBox n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S ⊆ B) : closure (convexHull ℝ S) ⊆ B :=
  B.isClosed_coe.closure_subset_iff.mpr (convexHull_min hS B.convex_coe)

/-- Coordinatewise Minkowski addition of `IntervalBox`es. -/
instance : Add (IntervalBox n) where
  add A B := ⟨fun i ↦ A.coord i + B.coord i⟩

/-- Defining formula for coordinatewise addition of `IntervalBox`es. -/
theorem add_def (A B : IntervalBox n) :
    A + B = ⟨fun i ↦ A.coord i + B.coord i⟩ := rfl

@[simp, grind =]
theorem coord_add (A B : IntervalBox n) (i : Fin n) :
    (A + B).coord i = A.coord i + B.coord i := rfl

/-- Coordinatewise scalar multiplication on `IntervalBox`. -/
instance : SMul ℝ (IntervalBox n) where
  smul c A := ⟨fun i ↦ c • A.coord i⟩

/-- Defining formula for coordinatewise scalar multiplication on `IntervalBox`. -/
theorem smul_def (c : ℝ) (A : IntervalBox n) :
    c • A = ⟨fun i ↦ c • A.coord i⟩ := rfl

@[simp, grind =]
theorem coord_smul (c : ℝ) (A : IntervalBox n) (i : Fin n) :
    (c • A).coord i = c • A.coord i := rfl

@[simp]
theorem coe_add (A B : IntervalBox n) :
    ((A + B : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) = (A : Set _) + (B : Set _) := by
  apply Subset.antisymm
  · intro z hz
    have hcoord : ∀ i : Fin n, ∃ a ∈ A.coord i, ∃ b ∈ B.coord i, a + b = z i := fun i ↦ by
      have hi : z i ∈ (A.coord i : Set ℝ) + (B.coord i : Set ℝ) := by
        have hzi := hz i
        rw [coord_add, ← SetLike.mem_coe, NonemptyInterval.coe_def, NonemptyInterval.fst_add,
          NonemptyInterval.snd_add, ← Set.Icc_add_Icc (A.coord i).fst_le_snd
            (B.coord i).fst_le_snd] at hzi
        exact hzi
      simpa [Set.mem_add] using hi
    choose a ha b hb hab using hcoord
    refine ⟨WithLp.toLp 2 a, ha, WithLp.toLp 2 b, hb, ?_⟩
    ext i
    exact hab i
  · rintro z ⟨x, hx, y, hy, rfl⟩ i
    have hxi := hx i
    have hyi := hy i
    rw [NonemptyInterval.mem_def] at hxi hyi
    rw [coord_add, NonemptyInterval.mem_def, NonemptyInterval.fst_add, NonemptyInterval.snd_add]
    exact ⟨add_le_add hxi.1 hyi.1, add_le_add hxi.2 hyi.2⟩

@[simp]
theorem coe_smul (c : ℝ) (A : IntervalBox n) :
    ((c • A : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) = c • (A : Set _) := by
  apply Subset.antisymm
  · intro z hz
    have hcoord : ∀ i : Fin n, ∃ y ∈ A.coord i, c * y = z i := fun i ↦
      NonemptyInterval.mem_smul_iff.mp (hz i)
    choose y hy hcy using hcoord
    refine ⟨WithLp.toLp 2 y, hy, ?_⟩
    ext i
    exact hcy i
  · rintro z ⟨x, hx, rfl⟩ i
    exact NonemptyInterval.smul_mem_smul (hx i)

/-- The axis-aligned closed cube centered at `q` with coordinate half-width `max r 0`. -/
@[expose] def centered (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) : IntervalBox n where
  coord i := ⟨(q i - max r 0, q i + max r 0), by linarith [le_max_right r 0]⟩

/-- Defining formula for `IntervalBox.centered`. -/
theorem centered_def (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    centered q r = ⟨fun i ↦ ⟨(q i - max r 0, q i + max r 0), by linarith [le_max_right r 0]⟩⟩ :=
  rfl

@[simp, grind =]
theorem fst_coord_centered (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    ((centered q r).coord i).fst = q i - max r 0 := rfl

@[simp, grind =]
theorem snd_coord_centered (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    ((centered q r).coord i).snd = q i + max r 0 := rfl

/-- The axis-aligned closed box centered at `q` with coordinatewise half-radii `max (rad i) 0`. -/
@[expose] def ofMidRad (q : EuclideanSpace ℝ (Fin n)) (rad : Fin n → ℝ) : IntervalBox n where
  coord i := ⟨(q i - max (rad i) 0, q i + max (rad i) 0), by linarith [le_max_right (rad i) 0]⟩

/-- Defining formula for `IntervalBox.ofMidRad`. -/
theorem ofMidRad_def (q : EuclideanSpace ℝ (Fin n)) (rad : Fin n → ℝ) :
    ofMidRad q rad =
      ⟨fun i ↦ ⟨(q i - max (rad i) 0, q i + max (rad i) 0),
        by linarith [le_max_right (rad i) 0]⟩⟩ := rfl

@[simp, grind =]
theorem fst_coord_ofMidRad (q : EuclideanSpace ℝ (Fin n)) (rad : Fin n → ℝ) (i : Fin n) :
    ((ofMidRad q rad).coord i).fst = q i - max (rad i) 0 := rfl

@[simp, grind =]
theorem snd_coord_ofMidRad (q : EuclideanSpace ℝ (Fin n)) (rad : Fin n → ℝ) (i : Fin n) :
    ((ofMidRad q rad).coord i).snd = q i + max (rad i) 0 := rfl

/-- Membership in `centered q r` for nonnegative `r` is coordinatewise distance at most `r`. -/
theorem mem_centered_iff {q x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ centered q r ↔ ∀ i, |x i - q i| ≤ r := by
  simp only [mem_iff, NonemptyInterval.mem_def, fst_coord_centered, snd_coord_centered,
    max_eq_left hr, abs_le]
  exact forall_congr' fun i ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For any real radius `r`, the closed Euclidean ball `Metric.closedBall q r` is contained in
`IntervalBox.centered q r`. -/
theorem closedBall_subset_centered (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Metric.closedBall q r ⊆ (centered q r : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx i
  have hle : |x i - q i| ≤ r := by
    have hcoord : ‖(x - q) i‖ ≤ ‖x - q‖ := PiLp.norm_apply_le (x - q) i
    rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hcoord
    exact hcoord.trans (Metric.mem_closedBall.mp hx)
  have hmax : |x i - q i| ≤ max r 0 := hle.trans (le_max_left r 0)
  rw [abs_le] at hmax
  rw [NonemptyInterval.mem_def, fst_coord_centered, snd_coord_centered]
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `IntervalBox.centered` with respect to radius. -/
theorem centered_mono (q : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    (centered q r₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆ centered q r₂ := by
  intro x hx i
  have hm : max r₁ 0 ≤ max r₂ 0 := max_le_max_right 0 h
  have hi := hx i
  rw [NonemptyInterval.mem_def, fst_coord_centered, snd_coord_centered] at hi ⊢
  exact ⟨by linarith, by linarith⟩

/-- The coordinatewise midpoint of an `IntervalBox`. -/
@[expose] def mid (B : IntervalBox n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((B.coord i).fst + (B.coord i).snd) / 2

/-- Coordinate evaluation of `IntervalBox.mid`. -/
@[simp, grind =]
theorem mid_apply (B : IntervalBox n) (i : Fin n) :
    B.mid i = ((B.coord i).fst + (B.coord i).snd) / 2 := rfl

/-- The midpoint of an `IntervalBox` belongs to the box. -/
theorem mid_mem (B : IntervalBox n) : B.mid ∈ B := fun i ↦ by
  have h := (B.coord i).fst_le_snd
  rw [NonemptyInterval.mem_def, mid_apply]
  exact ⟨by linarith, by linarith⟩

/-- Midpoint of `IntervalBox.ofMidRad q rad` is `q`. -/
@[simp]
theorem mid_ofMidRad (q : EuclideanSpace ℝ (Fin n)) (rad : Fin n → ℝ) :
    (ofMidRad q rad).mid = q := by
  ext i
  simp [mid_apply]

/-- Midpoint of `IntervalBox.centered q r` is `q`. -/
@[simp]
theorem mid_centered (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (centered q r).mid = q := by
  ext i
  simp [mid_apply]

/-- Maximum coordinate half-width of an `IntervalBox` (defaulting to `0` when `n = 0`). -/
@[expose] def halfRadius (B : IntervalBox n) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun i ↦ ((B.coord i).snd - (B.coord i).fst) / 2
  else 0

/-- Defining formula for `IntervalBox.halfRadius`. -/
theorem halfRadius_def (B : IntervalBox n) :
    B.halfRadius =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h fun i ↦ ((B.coord i).snd - (B.coord i).fst) / 2
      else 0 := rfl

/-- Nonnegativity of `IntervalBox.halfRadius`. -/
theorem halfRadius_nonneg (B : IntervalBox n) : 0 ≤ B.halfRadius := by
  unfold halfRadius
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hnn : 0 ≤ ((B.coord i).snd - (B.coord i).fst) / 2 := by
      linarith [(B.coord i).fst_le_snd]
    exact hnn.trans (Finset.le_sup' (fun j ↦ ((B.coord j).snd - (B.coord j).fst) / 2) hi)
  · exact le_rfl

/-- Every coordinate half-width is at most `B.halfRadius`. -/
theorem half_sub_le_halfRadius (B : IntervalBox n) (i : Fin n) :
    ((B.coord i).snd - (B.coord i).fst) / 2 ≤ B.halfRadius := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold halfRadius
  split_ifs
  exact Finset.le_sup' (fun j ↦ ((B.coord j).snd - (B.coord j).fst) / 2) (Finset.mem_univ i)

/-- Every `IntervalBox` is contained in the closed Euclidean ball around `B.mid` of radius
`Real.sqrt n * B.halfRadius`. -/
theorem subset_closedBall_mid (B : IntervalBox n) :
    (B : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.closedBall B.mid (Real.sqrt n * B.halfRadius) := by
  intro x hx
  rw [Metric.mem_closedBall]
  have hsq : dist x B.mid ^ 2 ≤ (Real.sqrt n * B.halfRadius) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : ∀ i : Fin n, dist (x i) (B.mid i) ^ 2 ≤ B.halfRadius ^ 2 := fun i ↦ by
      have hi := hx i
      rw [Real.dist_eq, mid_apply]
      have habs : |x i - ((B.coord i).fst + (B.coord i).snd) / 2| ≤ B.halfRadius := by
        have hle := half_sub_le_halfRadius B i
        rw [abs_le]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin n, dist (x i) (B.mid i) ^ 2
        ≤ ∑ _i : Fin n, B.halfRadius ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * B.halfRadius ^ 2 := by simp
      _ = (Real.sqrt n * B.halfRadius) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hr : 0 ≤ Real.sqrt n * B.halfRadius :=
    mul_nonneg (Real.sqrt_nonneg _) (halfRadius_nonneg B)
  exact (sq_le_sq₀ dist_nonneg hr).mp hsq

/-- Every `IntervalBox` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_coe (B : IntervalBox n) : IsCompact (B : Set (EuclideanSpace ℝ (Fin n))) :=
  (isCompact_closedBall B.mid (Real.sqrt n * B.halfRadius)).of_isClosed_subset
    B.isClosed_coe B.subset_closedBall_mid

/-- Maximum coordinate width of a nonempty-dimension `IntervalBox`. -/
@[expose] def width [NeZero n] (B : IntervalBox n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (B.coord i).snd - (B.coord i).fst

/-- Defining formula for `IntervalBox.width`. -/
theorem width_def [NeZero n] (B : IntervalBox n) :
    B.width = Finset.univ.sup' Finset.univ_nonempty fun i ↦ (B.coord i).snd - (B.coord i).fst :=
  rfl

/-- Nonnegativity of `IntervalBox.width`. -/
theorem width_nonneg [NeZero n] (B : IntervalBox n) : 0 ≤ B.width := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hnn : 0 ≤ (B.coord i₀).snd - (B.coord i₀).fst :=
    sub_nonneg.mpr (B.coord i₀).fst_le_snd
  exact hnn.trans (Finset.le_sup' (fun i ↦ (B.coord i).snd - (B.coord i).fst) (Finset.mem_univ i₀))

/-- Every coordinate width is at most `B.width`. -/
theorem sub_le_width [NeZero n] (B : IntervalBox n) (i : Fin n) :
    (B.coord i).snd - (B.coord i).fst ≤ B.width :=
  Finset.le_sup' (fun j ↦ (B.coord j).snd - (B.coord j).fst) (Finset.mem_univ i)

/-- Relation `B.width = 2 * B.halfRadius` in positive dimension. -/
theorem width_eq_two_mul_halfRadius [NeZero n] (B : IntervalBox n) :
    B.width = 2 * B.halfRadius := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hle := half_sub_le_halfRadius B i
    linarith
  · have hhalf : B.halfRadius ≤ B.width / 2 := by
      unfold halfRadius
      split_ifs
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact div_le_div_of_nonneg_right (sub_le_width B i) (by norm_num)
    linarith

/-- Monotonicity of `IntervalBox.width` under box inclusion. -/
theorem width_mono [NeZero n] {A B : IntervalBox n}
    (h : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ B) : A.width ≤ B.width := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  have hsub : (A.coord i : Set ℝ) ⊆ B.coord i := coord_subset_coord_of_subset h i
  rw [NonemptyInterval.coe_subset_coe, NonemptyInterval.le_def] at hsub
  have hle : (A.coord i).snd - (A.coord i).fst ≤ (B.coord i).snd - (B.coord i).fst := by
    linarith [hsub.1, hsub.2]
  exact hle.trans (sub_le_width B i)

/-- Euclidean volume of an `IntervalBox`: the product of its coordinate widths. -/
@[expose] def volume (B : IntervalBox n) : ℝ :=
  ∏ i : Fin n, ((B.coord i).snd - (B.coord i).fst)

/-- Defining formula for `IntervalBox.volume`. -/
theorem volume_def (B : IntervalBox n) :
    B.volume = ∏ i : Fin n, ((B.coord i).snd - (B.coord i).fst) := rfl

/-- Nonnegativity of `IntervalBox.volume`. -/
theorem volume_nonneg (B : IntervalBox n) : 0 ≤ B.volume :=
  Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (B.coord i).fst_le_snd

/-- Monotonicity of `IntervalBox.volume` under box inclusion. -/
theorem volume_mono {A B : IntervalBox n}
    (h : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ B) : A.volume ≤ B.volume := by
  refine Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (A.coord i).fst_le_snd) fun i _ ↦ ?_
  have hsub : (A.coord i : Set ℝ) ⊆ B.coord i := coord_subset_coord_of_subset h i
  rw [NonemptyInterval.coe_subset_coe, NonemptyInterval.le_def] at hsub
  linarith [hsub.1, hsub.2]

/-- Coordinatewise intersection of two `IntervalBox`es whose set intersection is nonempty. -/
@[expose] def inter (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) : IntervalBox n where
  coord i :=
    ⟨(max (A.coord i).fst (B.coord i).fst, min (A.coord i).snd (B.coord i).snd), by
      obtain ⟨x, hxA, hxB⟩ := h
      exact le_trans (max_le (hxA i).1 (hxB i).1) (le_min (hxA i).2 (hxB i).2)⟩

@[simp, grind =]
theorem fst_coord_inter (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) (i : Fin n) :
    ((inter A B h).coord i).fst = max (A.coord i).fst (B.coord i).fst := rfl

@[simp, grind =]
theorem snd_coord_inter (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) (i : Fin n) :
    ((inter A B h).coord i).snd = min (A.coord i).snd (B.coord i).snd := rfl

@[simp]
theorem coe_inter (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) :
    (inter A B h : Set (EuclideanSpace ℝ (Fin n))) = (A : Set _) ∩ B := by
  ext x
  simp only [SetLike.mem_coe, mem_def, NonemptyInterval.mem_def, fst_coord_inter,
    snd_coord_inter, max_le_iff, le_min_iff, mem_inter_iff]
  exact ⟨fun hx ↦ ⟨fun i ↦ ⟨(hx i).1.1, (hx i).2.1⟩, fun i ↦ ⟨(hx i).1.2, (hx i).2.2⟩⟩,
    fun ⟨hA, hB⟩ i ↦ ⟨⟨(hA i).1, (hB i).1⟩, ⟨(hA i).2, (hB i).2⟩⟩⟩

/-- Membership characterization for `IntervalBox.inter`. -/
theorem mem_inter_iff (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ inter A B h ↔ x ∈ A ∧ x ∈ B := by
  rw [← SetLike.mem_coe, coe_inter]; rfl

/-- Left inclusion for `IntervalBox.inter`. -/
theorem inter_subset_left (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) :
    (inter A B h : Set (EuclideanSpace ℝ (Fin n))) ⊆ A := by
  rw [coe_inter]; exact Set.inter_subset_left

/-- Right inclusion for `IntervalBox.inter`. -/
theorem inter_subset_right (A B : IntervalBox n)
    (h : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty) :
    (inter A B h : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := by
  rw [coe_inter]; exact Set.inter_subset_right

/-- Coordinatewise box distributivity of Minkowski addition over intersection: if `B ∩ R` is
nonempty, then `(A + B) ∩ (A + R) = A + (B ∩ R)`. -/
theorem add_inter_add_eq (A B R : IntervalBox n)
    (h : ((B : Set (EuclideanSpace ℝ (Fin n))) ∩ R).Nonempty) :
    ((A : Set (EuclideanSpace ℝ (Fin n))) + B) ∩
        ((A : Set (EuclideanSpace ℝ (Fin n))) + R) =
      (A : Set (EuclideanSpace ℝ (Fin n))) + ((B : Set _) ∩ R) := by
  obtain ⟨a, ha⟩ := A.coe_nonempty
  rcases h with ⟨y, hyB, hyR⟩
  have hBR : ((B : Set (EuclideanSpace ℝ (Fin n))) ∩ R).Nonempty := ⟨y, hyB, hyR⟩
  have hsum : (((A + B : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) ∩
      ((A + R : IntervalBox n) : Set _)).Nonempty :=
    ⟨a + y, by
      simp only [coe_add]
      exact ⟨⟨a, ha, y, hyB, rfl⟩, ⟨a, ha, y, hyR, rfl⟩⟩⟩
  have hbox : (A + B).inter (A + R) hsum = A + B.inter R hBR := by
    ext i
    · change max ((A.coord i).fst + (B.coord i).fst) ((A.coord i).fst + (R.coord i).fst) =
        (A.coord i).fst + max (B.coord i).fst (R.coord i).fst
      rw [max_add_add_left]
    · change min ((A.coord i).snd + (B.coord i).snd) ((A.coord i).snd + (R.coord i).snd) =
        (A.coord i).snd + min (B.coord i).snd (R.coord i).snd
      rw [min_add_add_left]
  rw [← coe_add, ← coe_add, ← coe_inter _ _ hsum, hbox, coe_add, coe_inter]

/-- One of the $2^n$ bisected subboxes of `B`, selecting the lower (`false`) or upper (`true`)
half-interval in each coordinate `i : Fin n`. -/
@[expose] def splitAt (B : IntervalBox n) (σ : Fin n → Bool) : IntervalBox n where
  coord i :=
    if σ i then
      ⟨(((B.coord i).fst + (B.coord i).snd) / 2, (B.coord i).snd),
        by linarith [(B.coord i).fst_le_snd]⟩
    else
      ⟨((B.coord i).fst, ((B.coord i).fst + (B.coord i).snd) / 2),
        by linarith [(B.coord i).fst_le_snd]⟩

/-- Defining formula for `IntervalBox.splitAt`. -/
theorem splitAt_def (B : IntervalBox n) (σ : Fin n → Bool) :
    B.splitAt σ =
      ⟨fun i ↦
        if σ i then
          ⟨(((B.coord i).fst + (B.coord i).snd) / 2, (B.coord i).snd),
            by linarith [(B.coord i).fst_le_snd]⟩
        else
          ⟨((B.coord i).fst, ((B.coord i).fst + (B.coord i).snd) / 2),
            by linarith [(B.coord i).fst_le_snd]⟩⟩ := rfl

/-- Coordinate interval of `B.splitAt σ` at coordinate `i`. -/
theorem coord_splitAt (B : IntervalBox n) (σ : Fin n → Bool) (i : Fin n) :
    (B.splitAt σ).coord i =
      if σ i then
        ⟨(((B.coord i).fst + (B.coord i).snd) / 2, (B.coord i).snd),
          by linarith [(B.coord i).fst_le_snd]⟩
      else
        ⟨((B.coord i).fst, ((B.coord i).fst + (B.coord i).snd) / 2),
          by linarith [(B.coord i).fst_le_snd]⟩ := rfl

/-- Lower endpoint of the `i`-th coordinate of `B.splitAt σ`. -/
theorem fst_coord_splitAt (B : IntervalBox n) (σ : Fin n → Bool) (i : Fin n) :
    ((B.splitAt σ).coord i).fst =
      if σ i then ((B.coord i).fst + (B.coord i).snd) / 2 else (B.coord i).fst := by
  dsimp [splitAt]
  split_ifs <;> rfl

/-- Upper endpoint of the `i`-th coordinate of `B.splitAt σ`. -/
theorem snd_coord_splitAt (B : IntervalBox n) (σ : Fin n → Bool) (i : Fin n) :
    ((B.splitAt σ).coord i).snd =
      if σ i then (B.coord i).snd else ((B.coord i).fst + (B.coord i).snd) / 2 := by
  dsimp [splitAt]
  split_ifs <;> rfl

/-- Every bisected subbox `B.splitAt σ` is contained in `B`. -/
theorem splitAt_subset (B : IntervalBox n) (σ : Fin n → Bool) :
    (B.splitAt σ : Set (EuclideanSpace ℝ (Fin n))) ⊆ B := by
  intro x hx i
  have hi := hx i
  change x i ∈ (B.splitAt σ).coord i at hi
  dsimp [splitAt] at hi
  split_ifs at hi with hσ
  · exact ⟨by linarith [(B.coord i).fst_le_snd, hi.1], hi.2⟩
  · exact ⟨hi.1, by linarith [(B.coord i).fst_le_snd, hi.2]⟩

/-- The finite collection of all $2^n$ bisected subboxes of `B`. -/
@[expose] def split (B : IntervalBox n) : Finset (IntervalBox n) := by
  classical exact Finset.univ.image B.splitAt

/-- Defining formula for `IntervalBox.split`. -/
theorem split_def (B : IntervalBox n) :
    B.split = by classical exact Finset.univ.image B.splitAt := rfl

@[simp, grind =]
theorem mem_split_iff (B S : IntervalBox n) : S ∈ B.split ↔ ∃ σ, B.splitAt σ = S := by
  unfold split
  simp

/-- Each subbox `B.splitAt σ` belongs to `B.split`. -/
theorem splitAt_mem_split (B : IntervalBox n) (σ : Fin n → Bool) : B.splitAt σ ∈ B.split :=
  (mem_split_iff B (B.splitAt σ)).mpr ⟨σ, rfl⟩

/-- The subboxes in `B.split` cover `B`. -/
theorem iUnion_split_eq (B : IntervalBox n) :
    (⋃ S ∈ B.split, (S : Set (EuclideanSpace ℝ (Fin n)))) = B := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun S hS ↦ ?_
    obtain ⟨σ, rfl⟩ := (mem_split_iff B S).mp hS
    exact splitAt_subset B σ
  · intro x hx
    classical
    let σ : Fin n → Bool := fun i ↦ decide (B.mid i ≤ x i)
    refine mem_iUnion₂.mpr ⟨B.splitAt σ, splitAt_mem_split B σ, fun i ↦ ?_⟩
    dsimp [splitAt]
    split_ifs with hσ
    · have hm : B.mid i ≤ x i := of_decide_eq_true (by simpa [σ] using hσ)
      rw [mid_apply] at hm
      exact ⟨hm, (hx i).2⟩
    · have hm : x i ≤ B.mid i := by
        have hnot : ¬ B.mid i ≤ x i := of_decide_eq_false (by simpa [σ] using hσ)
        linarith
      rw [mid_apply] at hm
      exact ⟨(hx i).1, hm⟩

/-- `B.split` contains at most $2^n$ subboxes. -/
theorem card_split_le (B : IntervalBox n) : B.split.card ≤ 2 ^ n := by
  classical
  unfold split
  calc (Finset.univ.image B.splitAt).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

/-- Each bisected subbox `B.splitAt σ` has half the maximum width of `B`. -/
theorem width_splitAt [NeZero n] (B : IntervalBox n) (σ : Fin n → Bool) :
    (B.splitAt σ).width = B.width / 2 := by
  have hcoord : ∀ i : Fin n,
      ((B.splitAt σ).coord i).snd - ((B.splitAt σ).coord i).fst =
        ((B.coord i).snd - (B.coord i).fst) / 2 := fun i ↦ by
    dsimp [splitAt]
    split_ifs <;> ring
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [hcoord i]
    exact div_le_div_of_nonneg_right (sub_le_width B i) (by norm_num)
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), width_def]
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hle := sub_le_width (B.splitAt σ) i
    rw [hcoord i] at hle
    linarith

end IntervalBox

end

end Papers.arxiv_2604_19068
