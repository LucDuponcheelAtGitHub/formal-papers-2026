module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Manuilov, "On ideals in the
   semilattice of coarse equivalence classes of metrics", arXiv:2606.27816v1,
   https://arxiv.org/abs/2606.27816v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The Lattice of Coarse Equivalence Classes of Uniformly Discrete Metrics

Formalization of Sections 1 and 2 of Vladimir Manuilov, *On ideals in the semilattice of coarse
equivalence classes of metrics* (`corona-metrics.tex`,
lines 107–281):

1. **Uniformly discrete metrics `UniformlyDiscreteMetric X`** ($\mathcal{M}(X)$) and their induced
   `MetricSpace` and `CoarseSpace` structures.
2. **Partial order and join on `UniformlyDiscreteMetric X`**: refinement order `a ≤ b`
   (`b.dist x y ≤ a.dist x y`) and graph-geodesic join `a ⊔ b` via `chainWeight` and `supDist`.
3. **Coarse dominance, coarse equivalence, and quotient lattice `CoarseMetricClass X`**
   ($M(X) = \mathcal{M}(X)/\sim$): control-function and homeomorphism characterizations (including
   superadditive piecewise-linear homeomorphisms), order embedding into `CoarseSpace X`, top
   element `topClass` (`discreteUnitMetric`), and meet (`maxMetric` / `addMetric`).
4. **Smallest element characterization**: uncountable types have no smallest class; proper
   uniformly sparse metrics form the unique minimum class `⟦expTwoMetric e⟧` (inducing
   `CoarseSpace.minConnected X`) iff `Countable X`.
5. **Witnesses, strict chains, and non-distributivity**: `⟦expTwoMetric .refl⟧ < ⊤` on `ℕ`, a
   strictly increasing chain `ℕ → CoarseMetricClass X` for every `[Infinite X]` via ultrametric
   mate-pairs, and failure of distributivity in `CoarseMetricClass X` for every `[Infinite X]`
   via triple-gadget ultrametrics.

## Main declarations

- `CoarseSpace.UniformlyDiscreteMetric`, `CoarseSpace.UniformlyDiscreteMetric.toMetricSpace`,
  `CoarseSpace.UniformlyDiscreteMetric.toCoarseSpace`, `CoarseSpace.chainWeight`,
  `CoarseSpace.supDist`, `CoarseSpace.UniformlyDiscreteMetric.instSemilatticeSup`.
- `CoarseSpace.CoarselyEquiv`, `CoarseSpace.CoarselyDominates`,
  `CoarseSpace.exists_superadditive_homeomorph_of_toCoarseSpace_le`,
  `CoarseSpace.coarselyDominates_iff_toCoarseSpace_le`,
  `CoarseSpace.coarselyDominates_iff_exists_homeomorph`,
  `CoarseSpace.coarselyEquiv_iff_toCoarseSpace_eq`, `CoarseSpace.coarselyEquiv_iff_dom`,
  `CoarseSpace.CoarselyDominates.sup`, `CoarseSpace.CoarselyEquiv.sup`.
- `CoarseSpace.coarseEquivSetoid`, `CoarseSpace.CoarseMetricClass`,
  `CoarseSpace.CoarseMetricClass.toCoarseSpace`,
  `CoarseSpace.CoarseMetricClass.toCoarseSpace_injective`,
  `CoarseSpace.CoarseMetricClass.toCoarseSpace_le_iff`,
  `CoarseSpace.sup_eq_left_iff_exists_homeomorph`, `CoarseSpace.discreteUnitMetric`,
  `CoarseSpace.topClass`, `CoarseSpace.maxMetric`, `CoarseSpace.addMetric`,
  `CoarseSpace.coarselyEquiv_maxMetric_addMetric`,
  `CoarseSpace.instLatticeCoarseMetricClass`, `CoarseSpace.instOrderTopCoarseMetricClass`.
- `CoarseSpace.not_exists_isBot_of_uncountable`, `CoarseSpace.IsProperMetric`,
  `CoarseSpace.IsUniformlySparse`, `CoarseSpace.expTwoMetric`, `CoarseSpace.isBot_expTwoMetric`,
  `CoarseSpace.coarselyEquiv_expTwoMetric_of_isProper_isUniformlySparse`,
  `CoarseSpace.exists_isBot_coarseMetricClass_iff_countable`.
- `CoarseSpace.expTwoMetric_lt_top_nat`,
  `CoarseSpace.exists_strictMono_coarseMetricClass_of_infinite`,
  `CoarseSpace.exists_inf_sup_ne_sup_inf_of_infinite`,
  `CoarseSpace.not_isDistrib_coarseMetricClass_of_infinite`.

## Source correspondence

- `corona-metrics.tex` (Sections 1–2, lines 107–281, `arXiv:2606.27816v1`):
  Lemma 2.1 (`instSemilatticeSup`), Lemma 2.2 (`CoarselyEquiv.sup`), Lemma 2.3
  (`sup_eq_left_iff_exists_homeomorph`), Lemma 2.4 (`instOrderTopCoarseMetricClass`),
  Theorem 2.5 (`exists_isBot_coarseMetricClass_iff_countable`), Lemma 2.6
  (`not_exists_isBot_of_uncountable`), Lemma 2.7 (`isBot_expTwoMetric`), Lemma 2.8
  (`coarselyEquiv_expTwoMetric_of_isProper_isUniformlySparse`), meet (`maxMetric`,
  `addMetric`, `instLatticeCoarseMetricClass`), and non-distributivity (line 280,
  `exists_inf_sup_ne_sup_inf_of_infinite`, `not_isDistrib_coarseMetricClass_of_infinite`).
-/

public section

open Filter Function Set CoarseSpace
open scoped SetRel

namespace Papers.arxiv_2606_27816

namespace CoarseSpace

/-! ### 1. Uniformly discrete metrics -/

/-- A **uniformly discrete metric** on `X` is a metric whose distances between distinct points are
uniformly bounded away from zero by some positive constant `r > 0`. -/
structure UniformlyDiscreteMetric (X : Type*) where
  /-- Distance function between pairs of points. -/
  dist : X → X → ℝ
  /-- Distance from a point to itself is zero. -/
  dist_self : ∀ x, dist x x = 0
  /-- Distance is symmetric. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Distance satisfies the triangle inequality. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Positive uniform lower bound on distances between distinct points. -/
  exists_sep : ∃ r : ℝ, 0 < r ∧ ∀ x y, x ≠ y → r ≤ dist x y

namespace UniformlyDiscreteMetric

variable {X : Type*}

/-- Two uniformly discrete metrics on `X` are equal iff their distance functions agree. -/
@[ext] theorem ext {a b : UniformlyDiscreteMetric X} (h : ∀ x y, a.dist x y = b.dist x y) :
    a = b := by cases a; cases b; congr; ext x y; exact h x y
@[simp] theorem dist_self' (a : UniformlyDiscreteMetric X) (x : X) : a.dist x x = 0 := a.dist_self x
/-- Distance of a uniformly discrete metric is symmetric. -/
theorem dist_comm' (a : UniformlyDiscreteMetric X) (x y : X) : a.dist x y = a.dist y x :=
  a.dist_comm x y
@[simp, bound] theorem dist_nonneg (a : UniformlyDiscreteMetric X) (x y : X) :
    0 ≤ a.dist x y := by linarith [a.dist_self x, a.dist_triangle x y x, a.dist_comm y x]
/-- Distinct points have positive distance, so zero distance implies equality. -/
theorem eq_of_dist_eq_zero (a : UniformlyDiscreteMetric X) {x y : X} (h : a.dist x y = 0) :
    x = y := by by_contra hne; obtain ⟨r, _, hsep⟩ := a.exists_sep; linarith [hsep x y hne]
@[simp] theorem dist_eq_zero_iff (a : UniformlyDiscreteMetric X) {x y : X} :
    a.dist x y = 0 ↔ x = y := ⟨a.eq_of_dist_eq_zero, fun h ↦ h ▸ a.dist_self x⟩

/-- The `MetricSpace` induced by a uniformly discrete metric `a` on `X`, carrying the discrete
topology `⊥` and having `a.dist` as its definitional distance function. -/
@[expose, instance_reducible] def toMetricSpace (a : UniformlyDiscreteMetric X) :
    MetricSpace X :=
  @MetricSpace.ofDistTopology X ⊥ a.dist a.dist_self a.dist_comm a.dist_triangle
    (fun s ↦ ⟨fun _ x hx ↦ let ⟨r, hr, hsep⟩ := a.exists_sep
        ⟨r, hr, fun y hy ↦ (by by_contra hne; exact (hsep x y hne).not_gt hy : x = y) ▸ hx⟩,
      fun _ ↦ by let _ : TopologicalSpace X := ⊥; have : DiscreteTopology X := ⟨rfl⟩
                 exact isOpen_discrete s⟩)
    fun _ _ h ↦ a.eq_of_dist_eq_zero h

/-- The bounded metric `CoarseSpace` induced by a uniformly discrete metric `a`. -/
@[expose, instance_reducible] def toCoarseSpace (a : UniformlyDiscreteMetric X) :
    CoarseSpace X :=
  @CoarseSpace.ofPseudoMetricSpace X a.toMetricSpace.toPseudoMetricSpace
@[simp] theorem toMetricSpace_dist (a : UniformlyDiscreteMetric X) (x y : X) :
    @Dist.dist X a.toMetricSpace.toDist x y = a.dist x y := rfl
/-- Controlled relations in `a.toCoarseSpace` are relations of bounded `a.dist`-diameter. -/
theorem isControlled_toCoarseSpace_iff (a : UniformlyDiscreteMetric X)
    {E : SetRel X X} :
    @IsControlled X a.toCoarseSpace E ↔ ∃ R ≥ 0, ∀ p ∈ E, a.dist p.1 p.2 ≤ R :=
  @CoarseSpace.isControlled_ofPseudoMetricSpace_iff X a.toMetricSpace.toPseudoMetricSpace E

end UniformlyDiscreteMetric
/-! ### 2. Partial order and join semilattice on `UniformlyDiscreteMetric X` -/
section JoinSemilattice

variable {X : Type*}

/-- Total edge weight along a finite chain `x :: l ++ [y]` with respect to step cost `w`. -/
@[expose, nolint defsWithUnderscore] def chainWeight (w : X → X → ℝ) (x : X) : List X → X → ℝ
  | [], y => w x y
  | z :: l, y => w x z + chainWeight w z l y
@[simp] theorem chainWeight_nil (w : X → X → ℝ) (x y : X) : chainWeight w x [] y = w x y := rfl
@[simp] theorem chainWeight_cons (w : X → X → ℝ) (x z : X) (l : List X) (y : X) :
    chainWeight w x (z :: l) y = w x z + chainWeight w z l y := rfl

private lemma chainWeight_append (w : X → X → ℝ) (x z y : X) (l₁ l₂ : List X) :
    chainWeight w x (l₁ ++ z :: l₂) y = chainWeight w x l₁ z + chainWeight w z l₂ y := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons u l₁ ih => simp only [List.cons_append, chainWeight_cons, ih, add_assoc]

private lemma chainWeight_reverse (w : X → X → ℝ) (hw : ∀ u v, w u v = w v u) (x y : X)
    (l : List X) : chainWeight w x l.reverse y = chainWeight w y l x := by
  induction l generalizing y with
  | nil => simp [hw]
  | cons z l ih => rw [List.reverse_cons, chainWeight_append, chainWeight_nil, ih, hw z y,
      add_comm, chainWeight_cons]

private lemma chainWeight_nonneg {w : X → X → ℝ} (hw : ∀ u v, 0 ≤ w u v) (x y : X)
    (l : List X) : 0 ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hw x y
  | cons z l ih => exact add_nonneg (hw x z) (ih z)

private lemma chainWeight_sep {w : X → X → ℝ} {r : ℝ} (hw0 : ∀ u v, 0 ≤ w u v)
    (hwsep : ∀ u v, u ≠ v → r ≤ w u v) {x y : X} (hxy : x ≠ y) (l : List X) :
    r ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hwsep x y hxy
  | cons z l ih =>
    classical by_cases hxz : x = z
    · subst hxz; exact (ih hxy).trans (le_add_of_nonneg_left (hw0 x x))
    · exact (hwsep x z hxz).trans (le_add_of_nonneg_right (chainWeight_nonneg hw0 z y l))

private lemma chainWeight_triangle_le {w : X → X → ℝ} (c : UniformlyDiscreteMetric X)
    (hc : ∀ u v, c.dist u v ≤ w u v) (x y : X) (l : List X) :
    c.dist x y ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hc x y
  | cons z l ih => exact (c.dist_triangle x z y).trans (add_le_add (hc x z) (ih z))

/-- Geodesic infimal distance defining the join `a ⊔ b` of two uniformly discrete metrics. -/
@[expose] noncomputable def supDist (a b : UniformlyDiscreteMetric X) (x y : X) : ℝ :=
  sInf {s : ℝ | ∃ l : List X,
    s = chainWeight (fun u v ↦ min (a.dist u v) (b.dist u v)) x l y}
theorem supDist_def (a b : UniformlyDiscreteMetric X) (x y : X) :
    supDist a b x y = sInf {s : ℝ | ∃ l : List X,
      s = chainWeight (fun u v ↦ min (a.dist u v) (b.dist u v)) x l y} := rfl
/-- The set of chain weights between `x` and `y` is nonempty. -/
theorem supDist_nonempty (a b : UniformlyDiscreteMetric X) (x y : X) :
    {s : ℝ | ∃ l : List X,
      s = chainWeight (fun u v ↦ min (a.dist u v) (b.dist u v)) x l y}.Nonempty :=
  ⟨_, ⟨[], rfl⟩⟩
/-- The set of chain weights between `x` and `y` is bounded below by `0`. -/
theorem supDist_bddBelow (a b : UniformlyDiscreteMetric X) (x y : X) :
    BddBelow {s : ℝ | ∃ l : List X,
      s = chainWeight (fun u v ↦ min (a.dist u v) (b.dist u v)) x l y} := by
  refine ⟨0, ?_⟩; rintro _ ⟨l, rfl⟩
  exact chainWeight_nonneg (fun u v ↦ le_min (a.dist_nonneg u v) (b.dist_nonneg u v)) x y l
@[simp] theorem supDist_self (a b : UniformlyDiscreteMetric X) (x : X) :
    supDist a b x x = 0 := by
  refine le_antisymm ((csInf_le (supDist_bddBelow a b x x) ⟨[], rfl⟩).trans (by simp))
    (le_csInf (supDist_nonempty a b x x) ?_)
  rintro _ ⟨l, rfl⟩
  exact chainWeight_nonneg (fun u v ↦ le_min (a.dist_nonneg u v) (b.dist_nonneg u v)) x x l
/-- Symmetry of `supDist`. -/
theorem supDist_comm (a b : UniformlyDiscreteMetric X) (x y : X) :
    supDist a b x y = supDist a b y x := by
  unfold supDist; congr 1; ext s
  constructor <;> rintro ⟨l, rfl⟩ <;> exact ⟨l.reverse,
    (chainWeight_reverse _ (fun u v ↦ by rw [a.dist_comm, b.dist_comm]) _ _ l).symm⟩
/-- Triangle inequality for `supDist`. -/
theorem supDist_triangle (a b : UniformlyDiscreteMetric X) (x y z : X) :
    supDist a b x z ≤ supDist a b x y + supDist a b y z := by
  let w : X → X → ℝ := fun u v ↦ min (a.dist u v) (b.dist u v)
  have h1 : ∀ s₂ ∈ {s : ℝ | ∃ l : List X, s = chainWeight w y l z},
      supDist a b x z - s₂ ≤ supDist a b x y := by
    rintro s₂ ⟨l₂, rfl⟩; refine le_csInf (supDist_nonempty a b x y) ?_
    rintro s₁ ⟨l₁, rfl⟩
    have hle := csInf_le (supDist_bddBelow a b x z) ⟨l₁ ++ y :: l₂, rfl⟩
    change supDist a b x z ≤ chainWeight w x (l₁ ++ y :: l₂) z at hle
    rw [chainWeight_append] at hle; linarith
  have h2 : supDist a b x z - supDist a b x y ≤ supDist a b y z :=
    le_csInf (supDist_nonempty a b y z) fun s₂ hs₂ ↦ by linarith [h1 s₂ hs₂]
  linarith
/-- Uniform discreteness of `supDist` with separation constant `min r_a r_b`. -/
theorem exists_sep_supDist (a b : UniformlyDiscreteMetric X) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, x ≠ y → r ≤ supDist a b x y := by
  obtain ⟨ra, hra, hsepa⟩ := a.exists_sep; obtain ⟨rb, hrb, hsepb⟩ := b.exists_sep
  refine ⟨min ra rb, lt_min hra hrb, fun x y hxy ↦ le_csInf (supDist_nonempty a b x y) ?_⟩
  rintro _ ⟨l, rfl⟩
  exact chainWeight_sep (fun u v ↦ le_min (a.dist_nonneg u v) (b.dist_nonneg u v))
    (fun u v huv ↦ le_min ((min_le_left _ _).trans (hsepa u v huv))
      ((min_le_right _ _).trans (hsepb u v huv))) hxy l

namespace UniformlyDiscreteMetric

/-- Refinement partial order on `UniformlyDiscreteMetric X`: `a ≤ b` iff `b.dist x y ≤ a.dist x y`
for all `x, y : X`. -/
instance instPartialOrder : PartialOrder (UniformlyDiscreteMetric X) where
  le a b := ∀ x y : X, b.dist x y ≤ a.dist x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ hab hbc x y := (hbc x y).trans (hab x y)
  le_antisymm _ _ hab hba := ext fun x y ↦ le_antisymm (hba x y) (hab x y)
theorem le_def {a b : UniformlyDiscreteMetric X} :
    a ≤ b ↔ ∀ x y : X, b.dist x y ≤ a.dist x y := Iff.rfl

/-- Join semilattice structure on `UniformlyDiscreteMetric X` with distance given by `supDist`. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (UniformlyDiscreteMetric X) :=
  { instPartialOrder with
    sup := fun a b ↦
      { dist := supDist a b
        dist_self := supDist_self a b
        dist_comm := supDist_comm a b
        dist_triangle := supDist_triangle a b
        exists_sep := exists_sep_supDist a b }
    le_sup_left := fun a b x y ↦
      (csInf_le (supDist_bddBelow a b x y) ⟨[], rfl⟩).trans (min_le_left _ _)
    le_sup_right := fun a b x y ↦
      (csInf_le (supDist_bddBelow a b x y) ⟨[], rfl⟩).trans (min_le_right _ _)
    sup_le := fun a b c hac hbc x y ↦ le_csInf (supDist_nonempty a b x y) (by
      rintro _ ⟨l, rfl⟩
      exact chainWeight_triangle_le c (fun u v ↦ le_min (hac u v) (hbc u v)) x y l) }
@[simp] theorem sup_dist (a b : UniformlyDiscreteMetric X) (x y : X) :
    (a ⊔ b).dist x y = supDist a b x y := rfl

end UniformlyDiscreteMetric
end JoinSemilattice
/-! ### 3. Coarse dominance, coarse equivalence, and the quotient lattice `CoarseMetricClass X` -/
section CoarseEquivAndLattice

variable {X : Type*}

/-- Two uniformly discrete metrics `a` and `b` on `X` are **coarsely equivalent** if there exists a
nondecreasing function `φ : [0, ∞) → [0, ∞)` diverging to `∞` such that `a` and `b` mutually
bound each other through `φ`. -/
@[expose, nolint defsWithUnderscore] def CoarselyEquiv (a b : UniformlyDiscreteMetric X) : Prop :=
  ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ φ t) ∧
    Filter.Tendsto φ Filter.atTop Filter.atTop ∧
    ∀ x y, a.dist x y ≤ φ (b.dist x y) ∧ b.dist x y ≤ φ (a.dist x y)
theorem coarselyEquiv_def (a b : UniformlyDiscreteMetric X) :
    CoarselyEquiv a b ↔
      ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ φ t) ∧
        Filter.Tendsto φ Filter.atTop Filter.atTop ∧
        ∀ x y, a.dist x y ≤ φ (b.dist x y) ∧ b.dist x y ≤ φ (a.dist x y) := Iff.rfl

/-- `a` **coarsely dominates** `b` (`a ⪯ b` up to coarse equivalence) if `b`-distances are
controlled by a nondecreasing divergent function of `a`-distances. -/
@[expose] def CoarselyDominates (a b : UniformlyDiscreteMetric X) : Prop :=
  ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ φ t) ∧
    Filter.Tendsto φ Filter.atTop Filter.atTop ∧ ∀ x y, b.dist x y ≤ φ (a.dist x y)
theorem coarselyDominates_def (a b : UniformlyDiscreteMetric X) :
    CoarselyDominates a b ↔
      ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ φ t) ∧
        Filter.Tendsto φ Filter.atTop Filter.atTop ∧ ∀ x y, b.dist x y ≤ φ (a.dist x y) := Iff.rfl

/-- Any uniformly discrete metric inequality `a ≤ b` implies `CoarselyDominates a b`. -/
theorem CoarselyDominates.of_le {a b : UniformlyDiscreteMetric X} (h : a ≤ b) :
    CoarselyDominates a b := ⟨id, fun _ _ _ _ hxy ↦ hxy, fun _ ht ↦ ht, tendsto_id, h⟩
/-- Reflexivity of `CoarselyDominates`. -/
@[refl] theorem CoarselyDominates.refl (a : UniformlyDiscreteMetric X) : CoarselyDominates a a :=
  CoarselyDominates.of_le (le_refl a)
/-- Transitivity of `CoarselyDominates`. -/
@[trans] theorem CoarselyDominates.trans {a b c : UniformlyDiscreteMetric X}
    (hab : CoarselyDominates a b) (hbc : CoarselyDominates b c) : CoarselyDominates a c := by
  rcases hab with ⟨φ₁, hmono₁, hnn₁, htop₁, hbd₁⟩
  rcases hbc with ⟨φ₂, hmono₂, hnn₂, htop₂, hbd₂⟩
  exact ⟨φ₂ ∘ φ₁, fun x hx y hy hxy ↦ hmono₂ (hnn₁ x hx) (hnn₁ y hy) (hmono₁ hx hy hxy),
    fun t ht ↦ hnn₂ _ (hnn₁ t ht), htop₂.comp htop₁, fun x y ↦
    (hbd₂ x y).trans (hmono₂ (b.dist_nonneg x y) (hnn₁ _ (a.dist_nonneg x y)) (hbd₁ x y))⟩

private def pwSum (r : ℝ) (s : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  s 0 * t + ∑ k ∈ Finset.range N, (s (k + 1) - s k) * max (t - ((k : ℝ) + 1) * r) 0
private noncomputable def pwLinear (r : ℝ) (s : ℕ → ℝ) (t : ℝ) : ℝ := pwSum r s ⌈t / r⌉₊ t

private lemma pwLinear_eq_pwSum {r : ℝ} (hr : 0 < r) (s : ℕ → ℝ) {N : ℕ} {t : ℝ}
    (ht : t ≤ (N : ℝ) * r) : pwLinear r s t = pwSum r s N t := by
  simp only [pwLinear, pwSum]; congr 1
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr ((div_le_iff₀ hr).mpr ht))) ?_
  intro k hk hkn; simp only [Finset.mem_range, not_lt] at hk hkn
  have h1 : t ≤ (⌈t / r⌉₊ : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hk_ge : (⌈t / r⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn
  rw [max_eq_right (sub_nonpos.mpr (h1.trans (by nlinarith))), mul_zero]

private lemma pwLinear_zero {r : ℝ} (hr : 0 < r) (s : ℕ → ℝ) : pwLinear r s 0 = 0 := by
  rw [pwLinear_eq_pwSum hr s (N := 0) (by simp), pwSum]; simp

private lemma le_pwLinear (r : ℝ) {s : ℕ → ℝ} (hs₀ : 1 ≤ s 0) (hs_mono : Monotone s)
    {t : ℝ} (ht : 0 ≤ t) : t ≤ pwLinear r s t := by
  rw [pwLinear, pwSum]
  have hsum : 0 ≤ ∑ k ∈ Finset.range ⌈t / r⌉₊,
      (s (k + 1) - s k) * max (t - ((k : ℝ) + 1) * r) 0 := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hs_mono (Nat.le_succ k))) (le_max_right _ _)
  nlinarith

private lemma pwLinear_strictMono {r : ℝ} (hr : 0 < r) {s : ℕ → ℝ} (hs₀ : 1 ≤ s 0)
    (hs_mono : Monotone s) : StrictMono (pwLinear r s) := by
  intro u v huv; let N : ℕ := ⌈v / r⌉₊
  have hv : v ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  rw [pwLinear_eq_pwSum hr s (huv.le.trans hv), pwLinear_eq_pwSum hr s hv, pwSum, pwSum]
  have hterm : s 0 * u < s 0 * v := mul_lt_mul_of_pos_left huv (by linarith)
  have hsum : ∑ k ∈ Finset.range N, (s (k + 1) - s k) * max (u - ((k : ℝ) + 1) * r) 0 ≤
      ∑ k ∈ Finset.range N, (s (k + 1) - s k) * max (v - ((k : ℝ) + 1) * r) 0 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_right huv.le _) le_rfl) (sub_nonneg.mpr (hs_mono (Nat.le_succ k)))
  linarith

private lemma pwLinear_continuous {r : ℝ} (hr : 0 < r) (s : ℕ → ℝ) :
    Continuous (pwLinear r s) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let N : ℕ := ⌈(t₀ + 1) / r⌉₊
  have hN : t₀ + 1 ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hcont : Continuous (pwSum r s N) := by unfold pwSum; fun_prop
  refine hcont.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one t₀)] with t ht
  exact (pwLinear_eq_pwSum hr s (ht.le.trans hN)).symm

private lemma max_sub_superadditive {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    max (u - c) 0 + max (v - c) 0 ≤ max (u + v - c) 0 := by
  rcases le_or_gt u c with huc | huc <;> rcases le_or_gt v c with hvc | hvc
  · rw [max_eq_right (sub_nonpos.mpr huc), max_eq_right (sub_nonpos.mpr hvc), add_zero]
    exact le_max_right _ _
  · rw [max_eq_right (sub_nonpos.mpr huc), zero_add, max_eq_left (sub_nonneg.mpr hvc.le)]
    exact (by linarith : v - c ≤ u + v - c).trans (le_max_left _ _)
  · rw [max_eq_left (sub_nonneg.mpr huc.le), max_eq_right (sub_nonpos.mpr hvc), add_zero]
    exact (by linarith : u - c ≤ u + v - c).trans (le_max_left _ _)
  · rw [max_eq_left (sub_nonneg.mpr huc.le), max_eq_left (sub_nonneg.mpr hvc.le)]
    exact (by linarith : (u - c) + (v - c) ≤ u + v - c).trans (le_max_left _ _)

private lemma pwLinear_superadditive {r : ℝ} (hr : 0 < r) {s : ℕ → ℝ} (hs_mono : Monotone s)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pwLinear r s u + pwLinear r s v ≤ pwLinear r s (u + v) := by
  let N : ℕ := ⌈(u + v) / r⌉₊
  have huv : u + v ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  rw [pwLinear_eq_pwSum hr s (N := N) (by linarith),
    pwLinear_eq_pwSum hr s (N := N) (by linarith),
    pwLinear_eq_pwSum hr s huv, pwSum, pwSum, pwSum]
  have hsum : ∑ k ∈ Finset.range N, (s (k + 1) - s k) * max (u - ((k : ℝ) + 1) * r) 0 +
      ∑ k ∈ Finset.range N, (s (k + 1) - s k) * max (v - ((k : ℝ) + 1) * r) 0 ≤
      ∑ k ∈ Finset.range N, (s (k + 1) - s k) * max (u + v - ((k : ℝ) + 1) * r) 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (max_sub_superadditive hu hv (by positivity))
      (sub_nonneg.mpr (hs_mono (Nat.le_succ k)))
  linarith

private lemma pwLinear_step_bound {r : ℝ} (hr : 0 < r) {s : ℕ → ℝ} (hs₀ : 1 ≤ s 0)
    (hs_mono : Monotone s) (n : ℕ) : s n * r ≤ pwLinear r s (((n : ℝ) + 1) * r) := by
  rw [pwLinear_eq_pwSum hr s (N := n + 1) (by push_cast; rfl), pwSum, Finset.sum_range_succ]
  have hlast : 0 ≤ (s (n + 1) - s n) * max (((n : ℝ) + 1) * r - ((n : ℝ) + 1) * r) 0 := by simp
  have hhead : s 0 * r ≤ s 0 * (((n : ℝ) + 1) * r) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le (by linarith)) (by linarith)
  have hsum : ∑ k ∈ Finset.range n, (s (k + 1) - s k) * r ≤
      ∑ k ∈ Finset.range n, (s (k + 1) - s k) * max (((n : ℝ) + 1) * r - ((k : ℝ) + 1) * r) 0 :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (by
      have hk_lt : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      exact le_trans (by nlinarith) (le_max_left _ _)) (sub_nonneg.mpr (hs_mono (Nat.le_succ k)))
  have htel : s 0 * r + ∑ k ∈ Finset.range n, (s (k + 1) - s k) * r = s n * r := by
    rw [← Finset.sum_mul, Finset.sum_range_sub, ← add_mul]; ring
  linarith

/-- If `a.toCoarseSpace ≤ b.toCoarseSpace`, there is a superadditive homeomorphism `φ` of `[0, ∞)`
satisfying `φ 0 = 0`, `t ≤ φ t`, `φ u + φ v ≤ φ (u + v)`, and `b.dist x y ≤ φ (a.dist x y)`. -/
theorem exists_superadditive_homeomorph_of_toCoarseSpace_le
    {a b : UniformlyDiscreteMetric X} (h : a.toCoarseSpace ≤ b.toCoarseSpace) :
    ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
      φ ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧ (∀ t : Set.Ici (0 : ℝ), (t : ℝ) ≤ (φ t : ℝ)) ∧
      (∀ u v : Set.Ici (0 : ℝ),
        (φ u : ℝ) + (φ v : ℝ) ≤ (φ ⟨(u : ℝ) + (v : ℝ), add_nonneg u.2 v.2⟩ : ℝ)) ∧
      (∀ x y : X, b.dist x y ≤ (φ ⟨a.dist x y, a.dist_nonneg x y⟩ : ℝ)) := by
  classical
  obtain ⟨r, hr, hsep⟩ := a.exists_sep
  have hbound : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x y : X, a.dist x y ≤ (k : ℝ) * r → b.dist x y ≤ M := fun k ↦ by
    have hctrl : @IsControlled X a.toCoarseSpace {p : X × X | a.dist p.1 p.2 ≤ (k : ℝ) * r} :=
      a.isControlled_toCoarseSpace_iff.mpr
        ⟨(k : ℝ) * r, mul_nonneg (Nat.cast_nonneg k) hr.le, fun _ hp ↦ hp⟩
    obtain ⟨M, hM₀, hM⟩ := b.isControlled_toCoarseSpace_iff.mp (h hctrl)
    exact ⟨M, hM₀, fun x y hxy ↦ hM (x, y) hxy⟩
  choose M hM₀ hM using hbound
  let s : ℕ → ℝ := Nat.rec (max 1 (M 2 / r)) (fun n sn ↦ max sn (M (n + 3) / r))
  have hs₀ : 1 ≤ s 0 := le_max_left _ _
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hs_bound : ∀ n : ℕ, M (n + 2) / r ≤ s n := fun n ↦ by cases n <;> exact le_max_right _ _
  let f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) :=
    fun t ↦ ⟨pwLinear r s t, t.2.trans (le_pwLinear r hs₀ hs_mono t.2)⟩
  have hf_strict : StrictMono f := fun _ _ huv ↦ pwLinear_strictMono hr hs₀ hs_mono huv
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hy_mem : (y : ℝ) ∈ Icc (pwLinear r s 0) (pwLinear r s y) :=
      ⟨by rw [pwLinear_zero hr s]; exact y.2, le_pwLinear r hs₀ hs_mono y.2⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc y.2 (pwLinear_continuous hr s).continuousOn hy_mem
    exact ⟨⟨t, ht.1⟩, Subtype.ext hft⟩
  let e : Set.Ici (0 : ℝ) ≃o Set.Ici (0 : ℝ) :=
    { toEquiv := Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩
      map_rel_iff' := hf_strict.le_iff_le }
  refine ⟨e.toHomeomorph, Subtype.ext (pwLinear_zero hr s),
    fun t ↦ le_pwLinear r hs₀ hs_mono t.2,
    fun u v ↦ pwLinear_superadditive hr hs_mono u.2 v.2, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp only [UniformlyDiscreteMetric.dist_self', OrderIso.coe_toHomeomorph]
    exact (pwLinear_zero hr s).ge
  · have hq : 1 ≤ ⌊a.dist x y / r⌋₊ :=
      Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div hr).mpr (hsep x y hxy))
    let n : ℕ := ⌊a.dist x y / r⌋₊ - 1
    have hlow : ((n : ℝ) + 1) * r ≤ a.dist x y := by
      rw [show ((n : ℝ) + 1) = (⌊a.dist x y / r⌋₊ : ℝ) from by
        exact_mod_cast Nat.sub_add_cancel hq]
      exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (a.dist_nonneg x y) hr.le))
    have hhigh : a.dist x y ≤ ((n + 2 : ℕ) : ℝ) * r := by
      have hcast : ((n + 2 : ℕ) : ℝ) = (⌊a.dist x y / r⌋₊ : ℝ) + 1 := by
        exact_mod_cast (by omega : n + 2 = ⌊a.dist x y / r⌋₊ + 1)
      exact ((div_lt_iff₀ hr).mp (hcast ▸ Nat.lt_floor_add_one _)).le
    calc b.dist x y ≤ M (n + 2) := hM (n + 2) x y hhigh
      _ ≤ s n * r := (div_le_iff₀ hr).mp (hs_bound n)
      _ ≤ pwLinear r s (((n : ℝ) + 1) * r) := pwLinear_step_bound hr hs₀ hs_mono n
      _ ≤ pwLinear r s (a.dist x y) := (pwLinear_strictMono hr hs₀ hs_mono).monotone hlow

private lemma homeomorph_Ici_zero_map_zero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) :
    φ ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  by_contra hne
  let z : Set.Ici (0 : ℝ) := φ.symm ⟨0, le_rfl⟩
  have hz_nn : (0 : ℝ) ≤ (z : ℝ) := z.2
  let u : Set.Ici (0 : ℝ) := ⟨(z : ℝ) + 1, add_nonneg hz_nn zero_le_one⟩
  have hφ0_pos : (0 : ℝ) < (φ ⟨0, le_rfl⟩ : ℝ) :=
    lt_of_le_of_ne (φ ⟨0, le_rfl⟩).2 fun h ↦ hne (Subtype.ext h.symm)
  have hφu_pos : (0 : ℝ) < (φ u : ℝ) := lt_of_le_of_ne (φ u).2 fun h ↦ by
    have hφu0 : φ u = ⟨0, le_rfl⟩ := Subtype.ext h.symm
    have hv : (u : ℝ) = (z : ℝ) := congrArg Subtype.val (by simpa [z] using congrArg φ.symm hφu0)
    dsimp [u] at hv; linarith
  let g : ℝ → ℝ := fun t ↦ (φ.symm ⟨max t 0, le_max_right _ _⟩ : ℝ)
  have hg_cont : Continuous g := continuous_subtype_val.comp
    (φ.symm.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))
  have hg0 : g (φ ⟨0, le_rfl⟩ : ℝ) = 0 := by simp [g, max_eq_left (φ ⟨0, le_rfl⟩).2]
  have hgu : g (φ u : ℝ) = (z : ℝ) + 1 := by simp [g, u, max_eq_left (φ u).2]
  have hmem_Icc : (z : ℝ) ∈ Icc (0 : ℝ) ((z : ℝ) + 1) := ⟨hz_nn, by linarith⟩
  have h_iv : ∃ t ∈ Icc (min (φ ⟨0, le_rfl⟩ : ℝ) (φ u : ℝ))
      (max (φ ⟨0, le_rfl⟩ : ℝ) (φ u : ℝ)), g t = (z : ℝ) := by
    rcases le_total (φ ⟨0, le_rfl⟩ : ℝ) (φ u : ℝ) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact intermediate_value_Icc hle hg_cont.continuousOn (by rw [hg0, hgu]; exact hmem_Icc)
    · rw [min_eq_right hle, max_eq_left hle]
      exact intermediate_value_Icc' hle hg_cont.continuousOn (by rw [hg0, hgu]; exact hmem_Icc)
  rcases h_iv with ⟨t, ht_mem, hgt⟩
  have ht_pos : 0 < t := (lt_min hφ0_pos hφu_pos).trans_le ht_mem.1
  have htz : (⟨t, ht_pos.le⟩ : Set.Ici (0 : ℝ)) = ⟨0, le_rfl⟩ :=
    φ.symm.injective (Subtype.ext (by simpa [g, max_eq_left ht_pos.le] using hgt))
  exact ht_pos.ne' (congrArg Subtype.val htz)

private lemma homeomorph_Ici_zero_strictMono (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) :
    StrictMono φ := by
  have h0 : φ ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := homeomorph_Ici_zero_map_zero φ
  intro x y hxy; by_contra hle; push Not at hle
  have hlt : φ y < φ x := lt_of_le_of_ne hle fun h ↦ hxy.ne (φ.injective h.symm)
  let g : ℝ → ℝ := fun t ↦ (φ ⟨max t 0, le_max_right _ _⟩ : ℝ)
  have hg_cont : Continuous g := continuous_subtype_val.comp
    (φ.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))
  have hmem : (φ y : ℝ) ∈ Icc (g 0) (g x) := by
    have hg0 : g 0 = 0 := by simp [g, h0]
    have hgx : g x = (φ x : ℝ) := by simp [g, max_eq_left x.2]
    rw [hg0, hgx]; exact ⟨(φ y).2, hlt.le⟩
  obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc x.2 hg_cont.continuousOn hmem
  have hcy : (⟨c, hc_mem.1⟩ : Set.Ici (0 : ℝ)) = y :=
    φ.injective (Subtype.ext (by simpa [g, max_eq_left hc_mem.1] using hgc))
  exact (hc_mem.2.trans_lt hxy).ne (congrArg Subtype.val hcy)

private lemma coarselyDominates_of_homeomorph {a b : UniformlyDiscreteMetric X}
    (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    (hbd : ∀ x y : X, b.dist x y ≤ (φ ⟨a.dist x y, a.dist_nonneg x y⟩ : ℝ)) :
    CoarselyDominates a b := by
  have hstrict : StrictMono φ := homeomorph_Ici_zero_strictMono φ
  let ψ : ℝ → ℝ := fun t ↦ (φ ⟨max t 0, le_max_right _ _⟩ : ℝ)
  refine ⟨ψ, fun u _ v _ huv ↦ hstrict.monotone (max_le_max huv le_rfl),
    fun t _ ↦ (φ _).2, ?_, fun x y ↦ ?_⟩
  · refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨t₀, ht₀⟩ := φ.surjective ⟨max M 0, le_max_right _ _⟩
    refine Filter.eventually_atTop.mpr ⟨(t₀ : ℝ), fun t ht ↦ ?_⟩
    have hle : (φ t₀ : ℝ) ≤ ψ t :=
      hstrict.monotone (show (t₀ : ℝ) ≤ max t 0 from le_trans ht (le_max_left t 0))
    rw [ht₀] at hle; exact (le_max_left M 0).trans hle
  · simpa [ψ, max_eq_left (a.dist_nonneg x y)] using hbd x y

/-- `CoarselyDominates a b` holds iff `a.toCoarseSpace ≤ b.toCoarseSpace`. -/
theorem coarselyDominates_iff_toCoarseSpace_le {a b : UniformlyDiscreteMetric X} :
    CoarselyDominates a b ↔ a.toCoarseSpace ≤ b.toCoarseSpace := by
  refine ⟨fun ⟨φ, hmono, hnn, _, hbd⟩ E hE ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨R, hR₀, hR⟩ := a.isControlled_toCoarseSpace_iff.mp hE
    exact b.isControlled_toCoarseSpace_iff.mpr ⟨φ R, hnn R hR₀, fun p hp ↦
      (hbd p.1 p.2).trans (hmono (a.dist_nonneg p.1 p.2) hR₀ (hR p hp))⟩
  · obtain ⟨φ, _, _, _, hbd⟩ := exists_superadditive_homeomorph_of_toCoarseSpace_le h
    exact coarselyDominates_of_homeomorph φ hbd

/-- `CoarselyDominates a b` holds iff there is a self-homeomorphism `φ` of `[0, ∞)` such that
`b.dist x y ≤ φ (a.dist x y)` for all `x, y : X`. -/
theorem coarselyDominates_iff_exists_homeomorph {a b : UniformlyDiscreteMetric X} :
    CoarselyDominates a b ↔
      ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
        ∀ x y : X, b.dist x y ≤ (φ ⟨a.dist x y, a.dist_nonneg x y⟩ : ℝ) :=
  ⟨fun h ↦ by
    obtain ⟨φ, _, _, _, hbd⟩ := exists_superadditive_homeomorph_of_toCoarseSpace_le
      (coarselyDominates_iff_toCoarseSpace_le.mp h)
    exact ⟨φ, hbd⟩, fun ⟨φ, hbd⟩ ↦ coarselyDominates_of_homeomorph φ hbd⟩

/-- Coarse equivalence `CoarselyEquiv a b` is equivalent to mutual coarse dominance. -/
theorem coarselyEquiv_iff_dom {a b : UniformlyDiscreteMetric X} :
    CoarselyEquiv a b ↔ CoarselyDominates a b ∧ CoarselyDominates b a := by
  constructor
  · rintro ⟨φ, hmono, hnn, htop, hbd⟩
    exact ⟨⟨φ, hmono, hnn, htop, fun x y ↦ (hbd x y).2⟩,
      ⟨φ, hmono, hnn, htop, fun x y ↦ (hbd x y).1⟩⟩
  · rintro ⟨⟨φ₁, hmono₁, hnn₁, htop₁, hbd₁⟩, ⟨φ₂, hmono₂, hnn₂, _, hbd₂⟩⟩
    exact ⟨fun t ↦ max (φ₁ t) (φ₂ t),
      fun u hu v hv huv ↦ max_le_max (hmono₁ hu hv huv) (hmono₂ hu hv huv),
      fun t ht ↦ le_trans (hnn₁ t ht) (le_max_left _ _),
      tendsto_atTop_mono (fun t ↦ le_max_left _ _) htop₁,
      fun x y ↦ ⟨(hbd₂ x y).trans (le_max_right _ _), (hbd₁ x y).trans (le_max_left _ _)⟩⟩

/-- Coarse equivalence `CoarselyEquiv a b` holds iff `a.toCoarseSpace = b.toCoarseSpace`. -/
theorem coarselyEquiv_iff_toCoarseSpace_eq {a b : UniformlyDiscreteMetric X} :
    CoarselyEquiv a b ↔ a.toCoarseSpace = b.toCoarseSpace := by
  rw [coarselyEquiv_iff_dom, coarselyDominates_iff_toCoarseSpace_le,
    coarselyDominates_iff_toCoarseSpace_le, le_antisymm_iff]

/-- Reflexivity of `CoarselyEquiv`. -/
@[refl] theorem CoarselyEquiv.refl (a : UniformlyDiscreteMetric X) : CoarselyEquiv a a :=
  coarselyEquiv_iff_dom.mpr ⟨CoarselyDominates.refl a, CoarselyDominates.refl a⟩
/-- Symmetry of `CoarselyEquiv`. -/
@[symm] theorem CoarselyEquiv.symm {a b : UniformlyDiscreteMetric X} (h : CoarselyEquiv a b) :
    CoarselyEquiv b a :=
  coarselyEquiv_iff_toCoarseSpace_eq.mpr (coarselyEquiv_iff_toCoarseSpace_eq.mp h).symm
/-- Transitivity of `CoarselyEquiv`. -/
@[trans] theorem CoarselyEquiv.trans {a b c : UniformlyDiscreteMetric X} (hab : CoarselyEquiv a b)
    (hbc : CoarselyEquiv b c) : CoarselyEquiv a c :=
  coarselyEquiv_iff_toCoarseSpace_eq.mpr
    ((coarselyEquiv_iff_toCoarseSpace_eq.mp hab).trans
      (coarselyEquiv_iff_toCoarseSpace_eq.mp hbc))

/-- Coarse dominance is preserved by binary join in `UniformlyDiscreteMetric X`. -/
theorem CoarselyDominates.sup {a a' b b' : UniformlyDiscreteMetric X}
    (ha : CoarselyDominates a a') (hb : CoarselyDominates b b') :
    CoarselyDominates (a ⊔ b) (a' ⊔ b') := by
  obtain ⟨φ₁, _, _, hsup₁, hbd₁⟩ := exists_superadditive_homeomorph_of_toCoarseSpace_le
    (coarselyDominates_iff_toCoarseSpace_le.mp ha)
  obtain ⟨φ₂, _, _, hsup₂, hbd₂⟩ := exists_superadditive_homeomorph_of_toCoarseSpace_le
    (coarselyDominates_iff_toCoarseSpace_le.mp hb)
  have hstrict₁ := homeomorph_Ici_zero_strictMono φ₁
  have hstrict₂ := homeomorph_Ici_zero_strictMono φ₂
  let ψ : ℝ → ℝ := fun t ↦ (φ₁ ⟨max t 0, le_max_right _ _⟩ : ℝ) +
    (φ₂ ⟨max t 0, le_max_right _ _⟩ : ℝ)
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := fun u _ v _ huv ↦
    add_le_add (hstrict₁.monotone (max_le_max huv le_rfl))
      (hstrict₂.monotone (max_le_max huv le_rfl))
  have hψ_cont : Continuous ψ :=
    (continuous_subtype_val.comp (φ₁.continuous.comp
      (Continuous.subtype_mk (continuous_id.max continuous_const) _))).add
    (continuous_subtype_val.comp (φ₂.continuous.comp
      (Continuous.subtype_mk (continuous_id.max continuous_const) _)))
  have hψ_sup : ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v), ψ u + ψ v ≤ ψ (u + v) := by
    intro u v hu hv
    simp only [ψ, max_eq_left hu, max_eq_left hv, max_eq_left (add_nonneg hu hv)]
    linarith [hsup₁ ⟨u, hu⟩ ⟨v, hv⟩, hsup₂ ⟨u, hu⟩ ⟨v, hv⟩]
  have hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨t₁, ht₁⟩ := φ₁.surjective ⟨max M 0, le_max_right _ _⟩
    refine Filter.eventually_atTop.mpr ⟨(t₁ : ℝ), fun t ht ↦ ?_⟩
    have hle : (φ₁ t₁ : ℝ) ≤ (φ₁ ⟨max t 0, le_max_right _ _⟩ : ℝ) :=
      hstrict₁.monotone (show (t₁ : ℝ) ≤ max t 0 from le_trans ht (le_max_left t 0))
    rw [ht₁] at hle; exact (le_max_left M 0).trans (hle.trans (le_add_of_nonneg_right (φ₂ _).2))
  refine ⟨ψ, hψ_mono, fun t _ ↦ add_nonneg (φ₁ _).2 (φ₂ _).2, hψ_top, fun x y ↦ ?_⟩
  let w : X → X → ℝ := fun u v ↦ min (a.dist u v) (b.dist u v)
  let w' : X → X → ℝ := fun u v ↦ min (a'.dist u v) (b'.dist u v)
  have hw_nn : ∀ u v, 0 ≤ w u v := fun u v ↦ le_min (a.dist_nonneg u v) (b.dist_nonneg u v)
  have hw_le : ∀ u v, w' u v ≤ ψ (w u v) := fun u v ↦ by
    have ha_le : a'.dist u v ≤ ψ (a.dist u v) := by
      simpa [ψ, max_eq_left (a.dist_nonneg u v)] using
        (hbd₁ u v).trans (le_add_of_nonneg_right (φ₂ _).2)
    have hb_le : b'.dist u v ≤ ψ (b.dist u v) := by
      simpa [ψ, max_eq_left (b.dist_nonneg u v)] using
        (hbd₂ u v).trans (le_add_of_nonneg_left (φ₁ _).2)
    rcases le_total (a.dist u v) (b.dist u v) with hab | hba
    · simp only [w, min_eq_left hab]; exact (min_le_left _ _).trans ha_le
    · simp only [w, min_eq_right hba]; exact (min_le_right _ _).trans hb_le
  have hchain : ∀ (l : List X) (u v : X), chainWeight w' u l v ≤ ψ (chainWeight w u l v) := by
    intro l; induction l with
    | nil => exact hw_le
    | cons z l ih =>
      intro u v
      calc chainWeight w' u (z :: l) v = w' u z + chainWeight w' z l v := rfl
        _ ≤ ψ (w u z) + ψ (chainWeight w z l v) := add_le_add (hw_le u z) (ih z v)
        _ ≤ ψ (w u z + chainWeight w z l v) :=
          hψ_sup (hw_nn u z) (chainWeight_nonneg hw_nn z v l)
  let S : Set ℝ := {s : ℝ | ∃ l : List X, s = chainWeight w x l y}
  have hS_sub : S ⊆ Set.Ici 0 := by rintro _ ⟨l, rfl⟩; exact chainWeight_nonneg hw_nn x y l
  have hmap : ψ (sInf S) = sInf (ψ '' S) :=
    MonotoneOn.map_csInf_of_continuousWithinAt hψ_cont.continuousWithinAt
      (hψ_mono.mono hS_sub) (supDist_nonempty a b x y) (supDist_bddBelow a b x y)
  change supDist a' b' x y ≤ ψ (sInf S)
  rw [hmap]
  refine le_csInf ((supDist_nonempty a b x y).image ψ) ?_
  rintro r ⟨_, ⟨l, rfl⟩, rfl⟩
  exact (csInf_le (supDist_bddBelow a' b' x y) ⟨l, rfl⟩).trans (hchain l x y)

/-- Coarse equivalence is a congruence for binary join in `UniformlyDiscreteMetric X`. -/
theorem CoarselyEquiv.sup {a a' b b' : UniformlyDiscreteMetric X}
    (ha : CoarselyEquiv a a') (hb : CoarselyEquiv b b') : CoarselyEquiv (a ⊔ b) (a' ⊔ b') :=
  coarselyEquiv_iff_dom.mpr
    ⟨CoarselyDominates.sup (coarselyEquiv_iff_dom.mp ha).1 (coarselyEquiv_iff_dom.mp hb).1,
      CoarselyDominates.sup (coarselyEquiv_iff_dom.mp ha).2 (coarselyEquiv_iff_dom.mp hb).2⟩

variable (X) in
/-- Setoid of coarse equivalence on `UniformlyDiscreteMetric X`. -/
@[expose] def coarseEquivSetoid : Setoid (UniformlyDiscreteMetric X) where
  r := CoarselyEquiv
  iseqv := ⟨CoarselyEquiv.refl, CoarselyEquiv.symm, CoarselyEquiv.trans⟩
@[simp] theorem coarseEquivSetoid_rel {a b : UniformlyDiscreteMetric X} :
    (coarseEquivSetoid X) a b ↔ CoarselyEquiv a b := Iff.rfl

variable (X) in
/-- The quotient `M(X) = \mathcal{M}(X) / \sim` of coarse equivalence classes of uniformly
discrete metrics on `X`. -/
@[nolint defsWithUnderscore] abbrev CoarseMetricClass : Type _ := Quotient (coarseEquivSetoid X)

namespace CoarseMetricClass

/-- Canonical map sending a coarse equivalence class of metrics to its induced `CoarseSpace X`. -/
@[expose, instance_reducible] def toCoarseSpace : CoarseMetricClass X → CoarseSpace X :=
  Quotient.lift UniformlyDiscreteMetric.toCoarseSpace fun _ _ h ↦
    coarselyEquiv_iff_toCoarseSpace_eq.mp h
@[simp] theorem toCoarseSpace_mk (a : UniformlyDiscreteMetric X) :
    toCoarseSpace (⟦a⟧ : CoarseMetricClass X) = a.toCoarseSpace := rfl
/-- Distinct coarse equivalence classes of uniformly discrete metrics induce distinct
`CoarseSpace` structures on `X`. -/
theorem toCoarseSpace_injective : Function.Injective (toCoarseSpace (X := X)) := by
  intro α β h
  induction α using Quotient.ind with
  | _ a => induction β using Quotient.ind with
    | _ b => exact Quotient.sound (coarselyEquiv_iff_toCoarseSpace_eq.mpr h)

end CoarseMetricClass

/-- Partial order on `CoarseMetricClass X` induced by coarse dominance `CoarselyDominates`. -/
instance instPartialOrderCoarseMetricClass : PartialOrder (CoarseMetricClass X) where
  le α β := Quotient.liftOn₂ α β CoarselyDominates fun _ _ _ _ ha hb ↦ propext <| by
    simp only [coarseEquivSetoid_rel, coarselyEquiv_iff_toCoarseSpace_eq,
      coarselyDominates_iff_toCoarseSpace_le] at ha hb ⊢; rw [ha, hb]
  le_refl α := Quotient.inductionOn α CoarselyDominates.refl
  le_trans α β γ := Quotient.inductionOn₃ α β γ fun _ _ _ hab hbc ↦ hab.trans hbc
  le_antisymm α β := Quotient.inductionOn₂ α β fun _ _ hab hba ↦
    Quotient.sound (coarselyEquiv_iff_dom.mpr ⟨hab, hba⟩)
@[simp] theorem mk_le_mk_iff {a b : UniformlyDiscreteMetric X} :
    (⟦a⟧ : CoarseMetricClass X) ≤ ⟦b⟧ ↔ CoarselyDominates a b := Iff.rfl

namespace CoarseMetricClass
/-- The map `CoarseMetricClass.toCoarseSpace` is an order embedding into `CoarseSpace X`. -/
theorem toCoarseSpace_le_iff {α β : CoarseMetricClass X} :
    α.toCoarseSpace ≤ β.toCoarseSpace ↔ α ≤ β := by
  induction α using Quotient.ind with
  | _ a => induction β using Quotient.ind with
    | _ b => exact coarselyDominates_iff_toCoarseSpace_le.symm
end CoarseMetricClass

/-- Join semilattice structure on `CoarseMetricClass X` induced by `a ⊔ b` on representatives. -/
noncomputable instance instSemilatticeSupCoarseMetricClass :
    SemilatticeSup (CoarseMetricClass X) :=
  { instPartialOrderCoarseMetricClass with
    sup := fun α β ↦ Quotient.liftOn₂ α β (fun a b ↦ (⟦a ⊔ b⟧ : CoarseMetricClass X))
      fun _ _ _ _ ha hb ↦ Quotient.sound (CoarselyEquiv.sup ha hb)
    le_sup_left := fun α β ↦ Quotient.inductionOn₂ α β fun _ _ ↦ CoarselyDominates.of_le le_sup_left
    le_sup_right := fun α β ↦ Quotient.inductionOn₂ α β fun _ _ ↦
      CoarselyDominates.of_le le_sup_right
    sup_le := fun α β γ ↦ Quotient.inductionOn₃ α β γ fun a b c hac hbc ↦ by
      change CoarselyDominates (a ⊔ b) c
      simpa only [sup_idem] using CoarselyDominates.sup hac hbc }
@[simp] theorem mk_sup_mk (a b : UniformlyDiscreteMetric X) :
    (⟦a⟧ : CoarseMetricClass X) ⊔ ⟦b⟧ = ⟦a ⊔ b⟧ := rfl

/-- Absorption criterion in `CoarseMetricClass X`: `⟦a⟧ ⊔ ⟦b⟧ = ⟦a⟧` iff `a` is bounded by some
self-homeomorphism of `[0, ∞)` composed with `b`. -/
theorem sup_eq_left_iff_exists_homeomorph {a b : UniformlyDiscreteMetric X} :
    (⟦a⟧ : CoarseMetricClass X) ⊔ ⟦b⟧ = ⟦a⟧ ↔
      ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
        ∀ x y : X, a.dist x y ≤ (φ ⟨b.dist x y, b.dist_nonneg x y⟩ : ℝ) := by
  rw [sup_eq_left]; exact coarselyDominates_iff_exists_homeomorph

variable (X) in
/-- The `{0, 1}`-valued discrete unit metric `d₁` on `X`, where distinct points have
distance `1`. -/
@[expose] noncomputable def discreteUnitMetric : UniformlyDiscreteMetric X := by
  classical
  exact
    { dist := fun x y ↦ if x = y then 0 else 1
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;>
          simp_all [eq_comm]
      exists_sep := ⟨1, zero_lt_one, fun x y hxy ↦ by simp [hxy]⟩ }
/-- Distance from a point to itself in `discreteUnitMetric X` is zero. -/
theorem discreteUnitMetric_dist_self (x : X) : (discreteUnitMetric X).dist x x = 0 :=
  (discreteUnitMetric X).dist_self x
@[simp] theorem discreteUnitMetric_dist_of_ne {x y : X} (h : x ≠ y) :
    (discreteUnitMetric X).dist x y = 1 := by
  classical change (if x = y then (0 : ℝ) else 1) = 1; simp [h]
/-- Distances in `discreteUnitMetric X` are bounded above by `1`. -/
theorem discreteUnitMetric_dist_le_one (x y : X) : (discreteUnitMetric X).dist x y ≤ 1 := by
  classical by_cases h : x = y <;> simp [h]
/-- The coarse structure induced by `discreteUnitMetric X` is `⊤ : CoarseSpace X`. -/
@[simp] theorem toCoarseSpace_discreteUnitMetric :
    (discreteUnitMetric X).toCoarseSpace = (⊤ : CoarseSpace X) :=
  le_antisymm le_top fun _ _ ↦ (discreteUnitMetric X).isControlled_toCoarseSpace_iff.mpr
    ⟨1, zero_le_one, fun p _ ↦ discreteUnitMetric_dist_le_one p.1 p.2⟩

variable (X) in
/-- The top coarse equivalence class `δ₁ = ⟦discreteUnitMetric X⟧` in `CoarseMetricClass X`. -/
@[expose] noncomputable def topClass : CoarseMetricClass X := ⟦discreteUnitMetric X⟧
/-- `CoarseMetricClass X` has greatest element `topClass X`. -/
noncomputable instance instOrderTopCoarseMetricClass : OrderTop (CoarseMetricClass X) where
  top := topClass X
  le_top α := by
    rw [← CoarseMetricClass.toCoarseSpace_le_iff]
    change α.toCoarseSpace ≤ CoarseMetricClass.toCoarseSpace ⟦discreteUnitMetric X⟧
    rw [CoarseMetricClass.toCoarseSpace_mk, toCoarseSpace_discreteUnitMetric]; exact le_top
@[simp] theorem top_eq_topClass : (⊤ : CoarseMetricClass X) = topClass X := rfl

/-- Pointwise maximum of two uniformly discrete metrics `a` and `b`. -/
@[expose] def maxMetric (a b : UniformlyDiscreteMetric X) : UniformlyDiscreteMetric X where
  dist x y := max (a.dist x y) (b.dist x y)
  dist_self x := by simp
  dist_comm x y := by rw [a.dist_comm, b.dist_comm]
  dist_triangle x y z := max_le
    ((a.dist_triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((b.dist_triangle x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  exists_sep := let ⟨r, hr, hsep⟩ := a.exists_sep
    ⟨r, hr, fun x y hxy ↦ (hsep x y hxy).trans (le_max_left _ _)⟩
@[simp] theorem maxMetric_dist (a b : UniformlyDiscreteMetric X) (x y : X) :
    (maxMetric a b).dist x y = max (a.dist x y) (b.dist x y) := rfl

/-- Pointwise sum of two uniformly discrete metrics `a` and `b`. -/
@[expose] def addMetric (a b : UniformlyDiscreteMetric X) : UniformlyDiscreteMetric X where
  dist x y := a.dist x y + b.dist x y
  dist_self x := by simp
  dist_comm x y := by rw [a.dist_comm, b.dist_comm]
  dist_triangle x y z :=
    (add_le_add (a.dist_triangle x y z) (b.dist_triangle x y z)).trans_eq (by ring)
  exists_sep := let ⟨r, hr, hsep⟩ := a.exists_sep
    ⟨r, hr, fun x y hxy ↦ le_add_of_le_of_nonneg (hsep x y hxy) (b.dist_nonneg x y)⟩
@[simp] theorem addMetric_dist (a b : UniformlyDiscreteMetric X) (x y : X) :
    (addMetric a b).dist x y = a.dist x y + b.dist x y := rfl

/-- The pointwise maximum and sum of two uniformly discrete metrics are coarsely equivalent. -/
theorem coarselyEquiv_maxMetric_addMetric (a b : UniformlyDiscreteMetric X) :
    CoarselyEquiv (maxMetric a b) (addMetric a b) := by
  refine ⟨fun t ↦ 2 * t, fun _ _ _ _ huv ↦ by linarith, fun t ht ↦ by positivity,
    (tendsto_const_mul_atTop_of_pos zero_lt_two).mpr tendsto_id, fun x y ↦ ⟨?_, ?_⟩⟩
  · have h1 : max (a.dist x y) (b.dist x y) ≤ a.dist x y + b.dist x y := max_le
      (le_add_of_nonneg_right (b.dist_nonneg x y)) (le_add_of_nonneg_left (a.dist_nonneg x y))
    have h2 : 0 ≤ a.dist x y + b.dist x y := add_nonneg (a.dist_nonneg x y) (b.dist_nonneg x y)
    simp only [maxMetric_dist, addMetric_dist]; linarith
  · simp only [maxMetric_dist, addMetric_dist]
    linarith [le_max_left (a.dist x y) (b.dist x y), le_max_right (a.dist x y) (b.dist x y)]

@[simp] theorem toCoarseSpace_maxMetric (a b : UniformlyDiscreteMetric X) :
    (maxMetric a b).toCoarseSpace = a.toCoarseSpace ⊓ b.toCoarseSpace := by
  ext E
  rw [UniformlyDiscreteMetric.isControlled_toCoarseSpace_iff, CoarseSpace.isControlled_inf_iff,
    UniformlyDiscreteMetric.isControlled_toCoarseSpace_iff,
    UniformlyDiscreteMetric.isControlled_toCoarseSpace_iff]
  refine ⟨fun ⟨R, hR₀, hR⟩ ↦
    ⟨⟨R, hR₀, fun p hp ↦ (le_max_left _ _).trans (hR p hp)⟩,
      ⟨R, hR₀, fun p hp ↦ (le_max_right _ _).trans (hR p hp)⟩⟩,
    fun ⟨⟨R₁, hR₁₀, hR₁⟩, ⟨R₂, _, hR₂⟩⟩ ↦ ⟨max R₁ R₂, hR₁₀.trans (le_max_left _ _), fun p hp ↦
      max_le ((hR₁ p hp).trans (le_max_left _ _)) ((hR₂ p hp).trans (le_max_right _ _))⟩⟩

/-- Lattice structure on `CoarseMetricClass X` with meet given by `maxMetric` (equivalently
`addMetric`) and join given by `supDist`. -/
noncomputable instance instLatticeCoarseMetricClass : Lattice (CoarseMetricClass X) :=
  { instSemilatticeSupCoarseMetricClass with
    inf := fun α β ↦ Quotient.liftOn₂ α β (fun a b ↦ (⟦maxMetric a b⟧ : CoarseMetricClass X))
      fun a b a' b' ha hb ↦ Quotient.sound <| by
        change CoarselyEquiv (maxMetric a b) (maxMetric a' b')
        change CoarselyEquiv a a' at ha; change CoarselyEquiv b b' at hb
        rw [coarselyEquiv_iff_toCoarseSpace_eq, toCoarseSpace_maxMetric, toCoarseSpace_maxMetric,
          coarselyEquiv_iff_toCoarseSpace_eq.mp ha, coarselyEquiv_iff_toCoarseSpace_eq.mp hb]
    inf_le_left := fun α β ↦ Quotient.inductionOn₂ α β fun a b ↦ by
      change (⟦maxMetric a b⟧ : CoarseMetricClass X) ≤ ⟦a⟧
      rw [← CoarseMetricClass.toCoarseSpace_le_iff, CoarseMetricClass.toCoarseSpace_mk,
        CoarseMetricClass.toCoarseSpace_mk, toCoarseSpace_maxMetric]; exact inf_le_left
    inf_le_right := fun α β ↦ Quotient.inductionOn₂ α β fun a b ↦ by
      change (⟦maxMetric a b⟧ : CoarseMetricClass X) ≤ ⟦b⟧
      rw [← CoarseMetricClass.toCoarseSpace_le_iff, CoarseMetricClass.toCoarseSpace_mk,
        CoarseMetricClass.toCoarseSpace_mk, toCoarseSpace_maxMetric]; exact inf_le_right
    le_inf := fun α β γ hca hcb ↦ by
      induction α using Quotient.ind with
      | _ c => induction β using Quotient.ind with
        | _ a => induction γ using Quotient.ind with
          | _ b =>
            change (⟦c⟧ : CoarseMetricClass X) ≤ ⟦maxMetric a b⟧
            rw [← CoarseMetricClass.toCoarseSpace_le_iff] at hca hcb ⊢
            rw [CoarseMetricClass.toCoarseSpace_mk, CoarseMetricClass.toCoarseSpace_mk,
              toCoarseSpace_maxMetric]; exact le_inf hca hcb }
@[simp] theorem mk_inf_mk_max (a b : UniformlyDiscreteMetric X) :
    (⟦a⟧ : CoarseMetricClass X) ⊓ ⟦b⟧ = ⟦maxMetric a b⟧ := rfl
/-- Meet in `CoarseMetricClass X` is also represented by `addMetric`. -/
theorem mk_inf_mk_add (a b : UniformlyDiscreteMetric X) :
    (⟦a⟧ : CoarseMetricClass X) ⊓ ⟦b⟧ = ⟦addMetric a b⟧ :=
  Quotient.sound (coarselyEquiv_maxMetric_addMetric a b)

end CoarseEquivAndLattice

/-! ### 4. Existence and uniqueness of the smallest element -/

section SmallestElement

variable {X : Type*}

private noncomputable def starMetric (w : X → ℝ) (hw : ∀ x, 1 ≤ w x) :
    UniformlyDiscreteMetric X := by
  classical
  exact
    { dist := fun x y ↦ if x = y then 0 else w x + w y
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm, add_comm]
      dist_triangle := fun x y z ↦ by
        by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;>
          simp_all <;> linarith [hw x, hw y, hw z]
      exists_sep := ⟨2, by norm_num, fun x y hxy ↦ by simp [hxy]; linarith [hw x, hw y]⟩ }

/-- On an uncountable type `X`, `CoarseMetricClass X` has no smallest element. -/
theorem not_exists_isBot_of_uncountable (hX : ¬ Countable X) :
    ¬ ∃ α : CoarseMetricClass X, IsBot α := by
  classical
  rintro ⟨α, hα⟩
  induction α using Quotient.ind with
  | _ d =>
    have hne : Nonempty X := by
      by_contra h; have : IsEmpty X := not_nonempty_iff.mp h; exact hX Finite.to_countable
    obtain ⟨x₀⟩ := hne
    have hunion : (Set.univ : Set X) = ⋃ N : ℕ, {y : X | d.dist x₀ y ≤ (N : ℝ)} := by
      ext y; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      exact exists_nat_ge (d.dist x₀ y)
    have hex_unc : ∃ N : ℕ, ¬ ({y : X | d.dist x₀ y ≤ (N : ℝ)}).Countable := by
      by_contra hall; push Not at hall
      exact hX (countable_univ_iff.mp (hunion ▸ Set.countable_iUnion hall))
    obtain ⟨N, hN⟩ := hex_unc
    have hinf : ({y : X | d.dist x₀ y ≤ (N : ℝ)} \ {x₀}).Infinite := by
      by_contra hfin
      exact hN (((Set.not_infinite.mp hfin).countable.union (Set.countable_singleton x₀)).mono
        fun y hy ↦ by by_cases hy0 : y = x₀ <;> [exact Or.inr hy0; exact Or.inl ⟨hy, hy0⟩])
    let e := @Infinite.natEmbedding ↥({y : X | d.dist x₀ y ≤ (N : ℝ)} \ {x₀}) hinf.to_subtype
    let y : ℕ → X := fun n ↦ (e n : X)
    let w : X → ℝ := fun z ↦
      if h : ∃ n : ℕ, y n = z then ((Classical.choose h : ℕ) : ℝ) + 1 else 1
    have hw : ∀ z : X, 1 ≤ w z := fun z ↦ by
      dsimp only [w]; split_ifs with h
      · linarith [Nat.cast_nonneg (α := ℝ) (Classical.choose h)]
      · exact le_rfl
    let a : UniformlyDiscreteMetric X := starMetric w hw
    have hle_da : (⟦d⟧ : CoarseMetricClass X) ≤ ⟦a⟧ := hα ⟦a⟧
    rw [mk_le_mk_iff] at hle_da
    obtain ⟨φ, hmono, _, _, hbd⟩ := hle_da
    let m : ℕ := ⌈φ N⌉₊
    have hmem := (e m).2
    have hne : x₀ ≠ y m := Ne.symm hmem.2
    have hex : ∃ n : ℕ, y n = y m := ⟨m, rfl⟩
    have hwm : w (y m) = (m : ℝ) + 1 := by
      dsimp only [w]
      rw [dite_eq_left hex, (Subtype.val_injective.comp e.injective) (Classical.choose_spec hex)]
    have ha_dist : (m : ℝ) + 2 ≤ a.dist x₀ (y m) := by
      have ha_eq : a.dist x₀ (y m) = if x₀ = y m then 0 else w x₀ + w (y m) := rfl
      rw [ha_eq]; simp only [hne, ↓reduceIte, hwm]; linarith [hw x₀]
    have hφ_le : φ (d.dist x₀ (y m)) ≤ φ (N : ℝ) :=
      hmono (d.dist_nonneg x₀ (y m)) (Nat.cast_nonneg N) hmem.1
    linarith [hbd x₀ (y m), Nat.le_ceil (φ N)]

/-- A uniformly discrete metric `a` on `X` is **proper** if every closed ball
`{y | a.dist x₀ y ≤ R}` is finite. -/
@[expose, nolint defsWithUnderscore] def IsProperMetric (a : UniformlyDiscreteMetric X) : Prop :=
  ∀ (x₀ : X) (R : ℝ), {y : X | a.dist x₀ y ≤ R}.Finite
theorem isProperMetric_def (a : UniformlyDiscreteMetric X) :
    IsProperMetric a ↔ ∀ (x₀ : X) (R : ℝ), {y : X | a.dist x₀ y ≤ R}.Finite :=
  (Iff.rfl : IsProperMetric a ↔ ∀ (x₀ : X) (R : ℝ), {y : X | a.dist x₀ y ≤ R}.Finite)
/-- Properness of a metric is independent of the choice of basepoint. -/
theorem isProperMetric_iff_of_basepoint (a : UniformlyDiscreteMetric X) (x₀ : X) :
    IsProperMetric a ↔ ∀ R : ℝ, {y : X | a.dist x₀ y ≤ R}.Finite :=
  ⟨fun h R ↦ h x₀ R, fun h x₁ R ↦ (h (a.dist x₀ x₁ + R)).subset fun y hy ↦
    (a.dist_triangle x₀ x₁ y).trans (add_le_add_right hy _)⟩

/-- A uniformly discrete metric `a` on `X` is **uniformly sparse** if the infimum of distances
between distinct points outside `B_R(x₀)` tends to `∞` as `R → ∞`. -/
@[expose, nolint defsWithUnderscore] def IsUniformlySparse (a : UniformlyDiscreteMetric X) : Prop :=
  ∀ (x₀ : X) (M : ℝ), ∃ R : ℝ,
    ∀ x y : X, x ≠ y → R < a.dist x₀ x → R < a.dist x₀ y → M ≤ a.dist x y
theorem isUniformlySparse_def (a : UniformlyDiscreteMetric X) :
    IsUniformlySparse a ↔ ∀ (x₀ : X) (M : ℝ), ∃ R : ℝ,
      ∀ x y : X, x ≠ y → R < a.dist x₀ x → R < a.dist x₀ y → M ≤ a.dist x y :=
  (Iff.rfl : IsUniformlySparse a ↔ ∀ (x₀ : X) (M : ℝ), ∃ R : ℝ,
    ∀ x y : X, x ≠ y → R < a.dist x₀ x → R < a.dist x₀ y → M ≤ a.dist x y)
/-- Uniform sparseness of a metric is independent of the choice of basepoint. -/
theorem isUniformlySparse_iff_of_basepoint (a : UniformlyDiscreteMetric X) (x₀ : X) :
    IsUniformlySparse a ↔ ∀ M : ℝ, ∃ R : ℝ,
      ∀ x y : X, x ≠ y → R < a.dist x₀ x → R < a.dist x₀ y → M ≤ a.dist x y := by
  refine ⟨fun h M ↦ h x₀ M, fun h x₁ M ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := h M
  exact ⟨R₀ + a.dist x₀ x₁, fun x y hxy hx hy ↦ hR₀ x y hxy
    (by linarith [a.dist_triangle x₁ x₀ x, a.dist_comm x₁ x₀])
    (by linarith [a.dist_triangle x₁ x₀ y, a.dist_comm x₁ x₀])⟩

/-- Properness is preserved under coarse equivalence. -/
theorem IsProperMetric.of_coarselyEquiv {a b : UniformlyDiscreteMetric X}
    (ha : IsProperMetric a) (hab : CoarselyEquiv a b) : IsProperMetric b := by
  obtain ⟨φ, hmono, _, _, hbd⟩ := hab; intro x₀ R
  refine (ha x₀ (φ (max R 0))).subset fun y hy ↦ (hbd x₀ y).1.trans ?_
  exact hmono (b.dist_nonneg x₀ y) (le_max_right _ _) (hy.trans (le_max_left _ _))
/-- Properness is invariant under coarse equivalence. -/
theorem isProperMetric_congr {a b : UniformlyDiscreteMetric X} (hab : CoarselyEquiv a b) :
    IsProperMetric a ↔ IsProperMetric b :=
  ⟨fun ha ↦ ha.of_coarselyEquiv hab, fun hb ↦ hb.of_coarselyEquiv hab.symm⟩

/-- Uniform sparseness is preserved under coarse equivalence. -/
theorem IsUniformlySparse.of_coarselyEquiv {a b : UniformlyDiscreteMetric X}
    (ha : IsUniformlySparse a) (hab : CoarselyEquiv a b) : IsUniformlySparse b := by
  obtain ⟨φ, hmono, _, _, hbd⟩ := hab; intro x₀ M
  obtain ⟨Ra, hRa⟩ := ha x₀ (φ (max M 0) + 1)
  refine ⟨φ (max Ra 0), fun x y hxy hx hy ↦ ?_⟩
  have hax : Ra < a.dist x₀ x := by
    by_contra hle; push Not at hle
    exact hx.not_ge ((hbd x₀ x).2.trans (hmono (a.dist_nonneg x₀ x) (le_max_right _ _)
      (hle.trans (le_max_left _ _))))
  have hay : Ra < a.dist x₀ y := by
    by_contra hle; push Not at hle
    exact hy.not_ge ((hbd x₀ y).2.trans (hmono (a.dist_nonneg x₀ y) (le_max_right _ _)
      (hle.trans (le_max_left _ _))))
  have hbig := hRa x y hxy hax hay
  by_contra hlt; push Not at hlt
  have hle : a.dist x y ≤ φ (max M 0) := (hbd x y).1.trans
    (hmono (b.dist_nonneg x y) (le_max_right _ _) (hlt.le.trans (le_max_left _ _)))
  linarith
/-- Uniform sparseness is invariant under coarse equivalence. -/
theorem isUniformlySparse_congr {a b : UniformlyDiscreteMetric X} (hab : CoarselyEquiv a b) :
    IsUniformlySparse a ↔ IsUniformlySparse b :=
  ⟨fun ha ↦ ha.of_coarselyEquiv hab, fun hb ↦ hb.of_coarselyEquiv hab.symm⟩

private lemma two_pow_sub_ge_of_lt {m n : ℕ} (hmn : m < n) :
    (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ m := by
  have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_sub_one_of_lt hmn)
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  linarith

private lemma two_pow_abs_sub_ge {m n : ℕ} (hne : m ≠ n) :
    (2 : ℝ) ^ (max m n - 1) ≤ |(2 : ℝ) ^ m - (2 : ℝ) ^ n| := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [max_eq_right hlt.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlt.le))]
    exact two_pow_sub_ge_of_lt hlt
  · exact (hne rfl).elim
  · rw [max_eq_left hgt.le, abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hgt.le))]
    exact two_pow_sub_ge_of_lt hgt

/-- The exponential metric `d₀(x, y) = |2^{e x} - 2^{e y}|` induced by an embedding `e : X ↪ ℕ`. -/
@[expose, nolint defsWithUnderscore] def expTwoMetric (e : X ↪ ℕ) : UniformlyDiscreteMetric X where
  dist x y := |(2 : ℝ) ^ (e x) - (2 : ℝ) ^ (e y)|
  dist_self x := by simp
  dist_comm x y := abs_sub_comm _ _
  dist_triangle x y z := abs_sub_le _ _ _
  exists_sep := ⟨1, zero_lt_one, fun x y hxy ↦ by
    have hne : (2 : ℤ) ^ e x ≠ (2 : ℤ) ^ e y := fun h ↦
      hxy (e.injective (Nat.pow_right_injective (a := 2) (by norm_num) (by exact_mod_cast h)))
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)⟩
@[simp] theorem expTwoMetric_dist (e : X ↪ ℕ) (x y : X) :
    (expTwoMetric e).dist x y = |(2 : ℝ) ^ (e x) - (2 : ℝ) ^ (e y)| := rfl

/-- `expTwoMetric e` is a proper uniformly discrete metric. -/
theorem isProperMetric_expTwoMetric (e : X ↪ ℕ) : IsProperMetric (expTwoMetric e) := by
  intro x₀ R; let N : ℕ := ⌈(2 : ℝ) ^ (e x₀) + max R 0⌉₊
  refine ((Finset.range (N + 1) : Finset ℕ).finite_toSet.preimage e.injective.injOn).subset
    fun y hy ↦ ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  change (expTwoMetric e).dist x₀ y ≤ R at hy
  have h1 : (2 : ℝ) ^ (e y) - (2 : ℝ) ^ (e x₀) ≤ (expTwoMetric e).dist x₀ y := by
    rw [expTwoMetric_dist, abs_sub_comm]; exact le_abs_self _
  have hle : (2 : ℝ) ^ (e y) ≤ (2 : ℝ) ^ (e x₀) + max R 0 := by linarith [hy, le_max_left R 0]
  have hlt : (e y : ℝ) < (2 : ℝ) ^ (e y) := by exact_mod_cast Nat.lt_two_pow_self
  exact Nat.cast_le.mp (hlt.le.trans (hle.trans (Nat.le_ceil _)))

/-- `expTwoMetric e` is a uniformly sparse metric. -/
theorem isUniformlySparse_expTwoMetric (e : X ↪ ℕ) : IsUniformlySparse (expTwoMetric e) := by
  intro x₀ M; let N : ℕ := ⌈max M 0⌉₊
  refine ⟨(2 : ℝ) ^ (e x₀) + (2 : ℝ) ^ (N + 1), fun x y hxy hx hy ↦ ?_⟩
  have hex_gt : ∀ z : X, (2 : ℝ) ^ (e x₀) + (2 : ℝ) ^ (N + 1) < (expTwoMetric e).dist x₀ z →
      N + 1 < e z := fun z hz ↦ by
    rw [expTwoMetric_dist] at hz; by_contra hle; push Not at hle
    have hpow : (2 : ℝ) ^ (e z) ≤ (2 : ℝ) ^ (N + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
    have habs : |(2 : ℝ) ^ (e x₀) - (2 : ℝ) ^ (e z)| ≤ (2 : ℝ) ^ (e x₀) + (2 : ℝ) ^ (e z) := by
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (e x₀) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (e z) by positivity]
    linarith
  have hnx := hex_gt x hx; have hny := hex_gt y hy
  have hpow1 : M ≤ (2 : ℝ) ^ N := by
    have : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
  have hpow2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (max (e x) (e y) - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hpow1.trans (hpow2.trans (two_pow_abs_sub_ge (e.injective.ne hxy)))

/-- The coarse structure induced by `expTwoMetric e` is `CoarseSpace.minConnected X`. -/
@[simp] theorem toCoarseSpace_expTwoMetric (e : X ↪ ℕ) :
    (expTwoMetric e).toCoarseSpace = CoarseSpace.minConnected X := by
  refine le_antisymm ?_ ?_
  · intro E hE
    obtain ⟨R, _, hR⟩ := (expTwoMetric e).isControlled_toCoarseSpace_iff.mp hE
    let N : ℕ := ⌈R⌉₊ + 1
    have hRN : R < (2 : ℝ) ^ N := by
      have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have h3 : (⌈R⌉₊ : ℝ) + 1 = (N : ℝ) := by exact_mod_cast rfl
      linarith
    have hsub : E \ SetRel.id ⊆ (Prod.map e e) ⁻¹' (((Finset.range (N + 1) : Finset ℕ) ×ˢ
        Finset.range (N + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨x, y⟩ ⟨hpE, hpne⟩
      have hpow : (2 : ℝ) ^ (max (e x) (e y) - 1) ≤ R :=
        (two_pow_abs_sub_ge (e.injective.ne hpne)).trans (hR (x, y) hpE)
      have hlt : max (e x) (e y) - 1 < N := by
        by_contra hge; push Not at hge
        have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (max (e x) (e y) - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hge
        linarith
      have hmax_le : max (e x) (e y) ≤ N := by omega
      simp only [Set.mem_preimage, Prod.map_apply, Finset.mem_coe, Finset.mem_product,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨(le_max_left _ _).trans hmax_le, (le_max_right _ _).trans hmax_le⟩
    rw [CoarseSpace.isControlled_minConnected_iff]
    exact (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet).preimage
      (e.injective.prodMap e.injective).injOn).subset hsub
  · rw [CoarseSpace.minConnected_le_iff_isConnected]
    exact @CoarseSpace.isConnected_ofPseudoMetricSpace X
      (expTwoMetric e).toMetricSpace.toPseudoMetricSpace

/-- For any embedding `e : X ↪ ℕ`, `⟦expTwoMetric e⟧` is the smallest element of
`CoarseMetricClass X`. -/
theorem isBot_expTwoMetric (e : X ↪ ℕ) :
    IsBot (⟦expTwoMetric e⟧ : CoarseMetricClass X) := fun α ↦ by
  induction α using Quotient.ind with
  | _ a =>
    rw [← CoarseMetricClass.toCoarseSpace_le_iff, CoarseMetricClass.toCoarseSpace_mk,
      CoarseMetricClass.toCoarseSpace_mk, toCoarseSpace_expTwoMetric,
      CoarseSpace.minConnected_le_iff_isConnected]
    exact @CoarseSpace.isConnected_ofPseudoMetricSpace X a.toMetricSpace.toPseudoMetricSpace

/-- Every proper, uniformly sparse metric on `X` is coarsely equivalent to `expTwoMetric e`. -/
theorem coarselyEquiv_expTwoMetric_of_isProper_isUniformlySparse (e : X ↪ ℕ)
    {d' : UniformlyDiscreteMetric X} (hprop : IsProperMetric d')
    (hsparse : IsUniformlySparse d') : CoarselyEquiv d' (expTwoMetric e) := by
  rw [coarselyEquiv_iff_dom]
  refine ⟨?_, coarselyDominates_iff_toCoarseSpace_le.mpr <|
    CoarseMetricClass.toCoarseSpace_le_iff.mpr (isBot_expTwoMetric e ⟦d'⟧)⟩
  rw [coarselyDominates_iff_toCoarseSpace_le, toCoarseSpace_expTwoMetric]
  intro E hE; obtain ⟨C, _, hC⟩ := d'.isControlled_toCoarseSpace_iff.mp hE
  rw [CoarseSpace.isControlled_minConnected_iff]
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne; obtain ⟨R, hR⟩ := hsparse x₀ (C + 1)
    refine ((hprop x₀ (max R 0 + C)).prod (hprop x₀ (max R 0 + C))).subset ?_
    rintro ⟨x, y⟩ ⟨hpE, hpne⟩
    have hxy : d'.dist x y ≤ C := hC (x, y) hpE
    have hnot : ¬ (R < d'.dist x₀ x ∧ R < d'.dist x₀ y) :=
      fun ⟨hx, hy⟩ ↦ by linarith [hR x y hpne hx hy]
    rcases not_and_or.mp hnot with hx | hy
    · exact ⟨(not_lt.mp hx).trans (by linarith [le_max_left R 0]),
        (d'.dist_triangle x₀ x y).trans (add_le_add ((not_lt.mp hx).trans (le_max_left R 0)) hxy)⟩
    · exact ⟨(d'.dist_triangle x₀ y x).trans
          (add_le_add ((not_lt.mp hy).trans (le_max_left R 0)) (d'.dist_comm y x ▸ hxy)),
        (not_lt.mp hy).trans (by linarith [le_max_left R 0])⟩
  · rw [not_nonempty_iff] at hne
    exact Set.Subsingleton.finite fun p _ q _ ↦ (hne.false p.1).elim

/-- `CoarseMetricClass X` has a smallest element iff `X` is countable. -/
theorem exists_isBot_coarseMetricClass_iff_countable :
    (∃ α : CoarseMetricClass X, IsBot α) ↔ Countable X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnc; exact not_exists_isBot_of_uncountable hnc h
  · obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
    exact ⟨⟦expTwoMetric ⟨f, hf⟩⟧, isBot_expTwoMetric ⟨f, hf⟩⟩

end SmallestElement

/-! ### 5. Concrete witnesses and strictly increasing chains -/

section ConcreteWitnesses

variable {X : Type*}

/-- On `ℕ`, the smallest coarse metric class `⟦expTwoMetric (Function.Embedding.refl ℕ)⟧` is
strictly below `⊤`. -/
theorem expTwoMetric_lt_top_nat :
    (⟦expTwoMetric (Function.Embedding.refl ℕ)⟧ : CoarseMetricClass ℕ) < ⊤ := by
  refine lt_of_le_not_ge le_top fun h ↦ ?_
  rw [← CoarseMetricClass.toCoarseSpace_le_iff, top_eq_topClass] at h
  change CoarseMetricClass.toCoarseSpace (⟦discreteUnitMetric ℕ⟧ : CoarseMetricClass ℕ) ≤
    CoarseMetricClass.toCoarseSpace (⟦expTwoMetric (Function.Embedding.refl ℕ)⟧ :
      CoarseMetricClass ℕ) at h
  rw [CoarseMetricClass.toCoarseSpace_mk, CoarseMetricClass.toCoarseSpace_mk,
    toCoarseSpace_discreteUnitMetric, toCoarseSpace_expTwoMetric] at h
  have hfin : ((Set.univ : SetRel ℕ ℕ) \ SetRel.id).Finite :=
    CoarseSpace.isControlled_minConnected_iff.mp (h (CoarseSpace.isControlled_top _))
  let f : ℕ → ℕ × ℕ := fun n ↦ (0, n + 1)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by have := (Prod.mk.inj hmn).2; omega
  have hsub : Set.range f ⊆ (Set.univ : SetRel ℕ ℕ) \ SetRel.id := by
    rintro _ ⟨n, rfl⟩; exact ⟨Set.mem_univ _, fun h0 ↦ by simp only [SetRel.mem_id, f] at h0; omega⟩
  exact Set.infinite_range_of_injective hf_inj (hfin.subset hsub)

private noncomputable def mateEmbedding (X : Type*) [Infinite X] : ℕ × ℕ × Bool ↪ X :=
  let e₁ : ℕ × ℕ × Bool ≃ ℕ :=
    (Equiv.prodCongr (Equiv.refl ℕ)
      ((Equiv.prodComm ℕ Bool).trans Equiv.boolProdNatEquivNat)).trans Nat.pairEquiv
  e₁.toEmbedding.trans (Infinite.natEmbedding X)

private def IsMate (emb : ℕ × ℕ × Bool ↪ X) (j n : ℕ) (x y : X) : Prop :=
  (x = emb (j, n, false) ∧ y = emb (j, n, true)) ∨
    (x = emb (j, n, true) ∧ y = emb (j, n, false))

private lemma isMate_symm (emb : ℕ × ℕ × Bool ↪ X) {j n : ℕ} {x y : X} :
    IsMate emb j n x y ↔ IsMate emb j n y x := by simp only [IsMate, and_comm, or_comm]

private lemma isMate_unique (emb : ℕ × ℕ × Bool ↪ X) {j₁ n₁ j₂ n₂ : ℕ}
    {x y z : X} (h₁ : IsMate emb j₁ n₁ x y) (h₂ : IsMate emb j₂ n₂ y z) : x = z := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    cases emb.injective h <;> rfl

private noncomputable def mateWeight (emb : ℕ × ℕ × Bool ↪ X) (x : X) : ℝ := by
  classical
  exact if h : ∃ p : ℕ × ℕ × Bool, emb p = x then ((Classical.choose h).2.1 : ℝ) + 2 else 1

private lemma one_le_mateWeight (emb : ℕ × ℕ × Bool ↪ X) (x : X) : 1 ≤ mateWeight emb x := by
  classical unfold mateWeight; split_ifs with h
  · linarith [Nat.cast_nonneg (α := ℝ) (Classical.choose h).2.1]
  · exact le_rfl

private lemma mateWeight_eq_of_isMate (emb : ℕ × ℕ × Bool ↪ X) {j n : ℕ}
    {x y : X} (h : IsMate emb j n x y) :
    mateWeight emb x = (n : ℝ) + 2 ∧ mateWeight emb y = (n : ℝ) + 2 := by
  classical
  have hpt : ∀ b : Bool, mateWeight emb (emb (j, n, b)) = (n : ℝ) + 2 := fun b ↦ by
    unfold mateWeight
    have hex : ∃ p : ℕ × ℕ × Bool, emb p = emb (j, n, b) := ⟨(j, n, b), rfl⟩
    rw [dite_eq_left hex, emb.injective (Classical.choose_spec hex)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hpt _, hpt _⟩

private noncomputable def mateMetric (emb : ℕ × ℕ × Bool ↪ X) (k : ℕ) :
    UniformlyDiscreteMetric X := by
  classical
  let d : X → X → ℝ := fun x y ↦
    if x = y then 0
    else if ∃ j n, j < k ∧ IsMate emb j n x y then 1
    else max (mateWeight emb x) (mateWeight emb y)
  have hd_eq : ∀ {a b : X}, a ≠ b → (¬ ∃ j n, j < k ∧ IsMate emb j n a b) →
      d a b = max (mateWeight emb a) (mateWeight emb b) := fun hab hno ↦ by
    simp only [d, hab, ↓reduceIte, hno]
  have hd_nn : ∀ x y, 0 ≤ d x y := fun x y ↦ by
    dsimp only [d]; split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact le_trans zero_le_one ((one_le_mateWeight emb x).trans (le_max_left _ _))
  have hd_sep : ∀ x y, x ≠ y → 1 ≤ d x y := fun x y hxy ↦ by
    dsimp only [d]; simp only [hxy, ↓reduceIte]; split_ifs
    · exact le_rfl
    · exact (one_le_mateWeight emb x).trans (le_max_left _ _)
  have hd_ultra : ∀ x y z, d x z ≤ max (d x y) (d y z) := fun x y z ↦ by
    by_cases hxz : x = z
    · subst hxz; simp only [d, ↓reduceIte]; exact le_max_of_le_left (hd_nn x y)
    · by_cases hxy : x = y
      · subst hxy; exact le_max_right _ _
      · by_cases hyz : y = z
        · subst hyz; exact le_max_left _ _
        · by_cases hmate_xz : ∃ j n, j < k ∧ IsMate emb j n x z
          · have hdxz : d x z = 1 := by simp only [d, hxz, ↓reduceIte, hmate_xz]
            rw [hdxz]; exact le_max_of_le_left (hd_sep x y hxy)
          · rw [hd_eq hxz hmate_xz]
            by_cases hmate_xy : ∃ j n, j < k ∧ IsMate emb j n x y
            · rcases hmate_xy with ⟨j, n, _, hjm⟩
              have hnot_yz : ¬ ∃ j' n', j' < k ∧ IsMate emb j' n' y z := by
                rintro ⟨j', n', _, hm'⟩; exact hxz (isMate_unique emb hjm hm')
              have hw : mateWeight emb x = mateWeight emb y := by
                have := mateWeight_eq_of_isMate emb hjm; linarith
              rw [hw, ← hd_eq hyz hnot_yz]; exact le_max_right _ _
            · by_cases hmate_yz : ∃ j n, j < k ∧ IsMate emb j n y z
              · rcases hmate_yz with ⟨j, n, _, hjm⟩
                have hw : mateWeight emb z = mateWeight emb y := by
                  have := mateWeight_eq_of_isMate emb hjm; linarith
                rw [hw, ← hd_eq hxy hmate_xy]; exact le_max_left _ _
              · rw [hd_eq hxy hmate_xy, hd_eq hyz hmate_yz]
                exact max_le (le_max_of_le_left (le_max_left _ _))
                  (le_max_of_le_right (le_max_right _ _))
  exact
    { dist := d
      dist_self := fun x ↦ by simp only [d, ↓reduceIte]
      dist_comm := fun x y ↦ by
        dsimp only [d]; by_cases hxy : x = y
        · subst hxy; simp
        · have hiff : (∃ j n, j < k ∧ IsMate emb j n x y) ↔
              (∃ j n, j < k ∧ IsMate emb j n y x) := by simp_rw [isMate_symm]
          simp only [hxy, Ne.symm hxy, ↓reduceIte]; simp_rw [hiff]; congr 1; exact max_comm _ _
      dist_triangle := fun x y z ↦ (hd_ultra x y z).trans
        (max_le (le_add_of_nonneg_right (hd_nn y z)) (le_add_of_nonneg_left (hd_nn x y)))
      exists_sep := ⟨1, zero_lt_one, hd_sep⟩ }

/-- Every infinite type `X` admits a strictly increasing `ℕ`-indexed chain in
`CoarseMetricClass X`. -/
theorem exists_strictMono_coarseMetricClass_of_infinite [Infinite X] :
    ∃ δ : ℕ → CoarseMetricClass X, StrictMono δ := by
  classical
  let emb : ℕ × ℕ × Bool ↪ X := mateEmbedding X
  refine ⟨fun k ↦ ⟦mateMetric emb k⟧, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
  have hle : (⟦mateMetric emb k⟧ : CoarseMetricClass X) ≤ ⟦mateMetric emb (k + 1)⟧ := by
    refine CoarselyDominates.of_le fun x y ↦ ?_
    dsimp only [mateMetric]; by_cases hxy : x = y
    · subst hxy; simp
    · by_cases h1 : ∃ j n, j < k + 1 ∧ IsMate emb j n x y <;>
        by_cases h2 : ∃ j n, j < k ∧ IsMate emb j n x y <;> simp only [hxy, h1, h2, ↓reduceIte]
      · exact le_rfl
      · exact (one_le_mateWeight emb x).trans (le_max_left _ _)
      · rcases h2 with ⟨j, n, hjk, hjm⟩; exact False.elim (h1 ⟨j, n, Nat.lt_succ_of_lt hjk, hjm⟩)
      · exact le_rfl
  refine lt_of_le_not_ge hle fun hge ↦ ?_
  obtain ⟨φ, _, _, _, hbd⟩ := mk_le_mk_iff.mp hge
  let n : ℕ := ⌈φ 1⌉₊; let x : X := emb (k, n, false); let y : X := emb (k, n, true)
  have hne : x ≠ y := fun h ↦ by cases emb.injective h
  have hmate_k : IsMate emb k n x y := Or.inl ⟨rfl, rfl⟩
  have h1 : ∃ j m, j < k + 1 ∧ IsMate emb j m x y := ⟨k, n, Nat.lt_succ_self k, hmate_k⟩
  have hd_succ : (mateMetric emb (k + 1)).dist x y = 1 := by
    change (if x = y then 0 else if ∃ j m, j < k + 1 ∧ IsMate emb j m x y then 1 else _) = 1
    simp only [hne, h1, ↓reduceIte]
  have hno_lt : ¬ ∃ j m, j < k ∧ IsMate emb j m x y := by
    rintro ⟨j, m, hjk, hjm⟩
    rcases hjm with ⟨hx, _⟩ | ⟨hx, _⟩
    · cases emb.injective hx; exact hjk.ne rfl
    · cases emb.injective hx
  have hd_k : (mateMetric emb k).dist x y = (n : ℝ) + 2 := by
    change (if x = y then 0 else if ∃ j m, j < k ∧ IsMate emb j m x y then 1 else
      max (mateWeight emb x) (mateWeight emb y)) = (n : ℝ) + 2
    simp only [hne, ↓reduceIte, hno_lt, (mateWeight_eq_of_isMate emb hmate_k).1,
      (mateWeight_eq_of_isMate emb hmate_k).2, max_self]
  have hstep := hbd x y; rw [hd_succ, hd_k] at hstep; linarith [Nat.le_ceil (φ 1)]

private noncomputable def tripleEmbedding (X : Type*) [Infinite X] : ℕ × Fin 3 ↪ X :=
  let e₁ : ℕ × Fin 3 ↪ ℕ :=
    ⟨fun p ↦ 3 * p.1 + p.2.1, fun p q h ↦ by
      dsimp only at h; have hp := p.2.isLt; have hq := q.2.isLt
      exact Prod.ext (by omega) (Fin.ext (by omega))⟩
  e₁.trans (Infinite.natEmbedding X)

private def IsTripleEdge (emb : ℕ × Fin 3 ↪ X) (e₀ e₁ : Fin 3) (x y : X) : Prop :=
  ∃ n : ℕ, (x = emb (n, e₀) ∧ y = emb (n, e₁)) ∨ (x = emb (n, e₁) ∧ y = emb (n, e₀))

private lemma isTripleEdge_ne (emb : ℕ × Fin 3 ↪ X) {e₀ e₁ : Fin 3} (he : e₀ ≠ e₁)
    {x y : X} (h : IsTripleEdge emb e₀ e₁ x y) : x ≠ y := by
  rintro rfl; rcases h with ⟨n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact he (Prod.mk.inj (emb.injective (h₁.symm.trans h₂))).2
  · exact he (Prod.mk.inj (emb.injective (h₂.symm.trans h₁))).2

private lemma isTripleEdge_unique (emb : ℕ × Fin 3 ↪ X) {e₀ e₁ : Fin 3} (he : e₀ ≠ e₁)
    {x y z : X} (h₁ : IsTripleEdge emb e₀ e₁ x y) (h₂ : IsTripleEdge emb e₀ e₁ y z) : x = z := by
  rcases h₁ with ⟨n₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h₂ with ⟨n₂, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ <;>
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (emb.injective h)
  · exact (he h'.symm).elim
  · rfl
  · rfl
  · exact (he h').elim

private noncomputable def tripleWeight (emb : ℕ × Fin 3 ↪ X) (x : X) : ℝ := by
  classical exact if h : ∃ p : ℕ × Fin 3, emb p = x then ((Classical.choose h).1 : ℝ) + 2 else 2

private lemma two_le_tripleWeight (emb : ℕ × Fin 3 ↪ X) (x : X) : 2 ≤ tripleWeight emb x := by
  classical unfold tripleWeight; split_ifs with h
  · linarith [Nat.cast_nonneg (α := ℝ) (Classical.choose h).1]
  · exact le_rfl

private lemma tripleWeight_emb (emb : ℕ × Fin 3 ↪ X) (n : ℕ) (i : Fin 3) :
    tripleWeight emb (emb (n, i)) = (n : ℝ) + 2 := by
  classical unfold tripleWeight
  have hex : ∃ p : ℕ × Fin 3, emb p = emb (n, i) := ⟨(n, i), rfl⟩
  rw [dite_eq_left hex, emb.injective (Classical.choose_spec hex)]

private lemma tripleWeight_eq_of_isTripleEdge (emb : ℕ × Fin 3 ↪ X) {e₀ e₁ : Fin 3}
    {x y : X} (h : IsTripleEdge emb e₀ e₁ x y) : tripleWeight emb x = tripleWeight emb y := by
  rcases h with ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp only [tripleWeight_emb]

-- On distinct non-edge pairs `emb (n, i), emb (n, j)` in the same triple,
-- `max (tripleWeight emb x) (tripleWeight emb y)` equals `(n : ℝ) + 2`.
private noncomputable def tripleGadgetMetric (emb : ℕ × Fin 3 ↪ X) (e₀ e₁ : Fin 3)
    (he : e₀ ≠ e₁) : UniformlyDiscreteMetric X := by
  classical
  let d : X → X → ℝ := fun x y ↦ if x = y then 0
    else if IsTripleEdge emb e₀ e₁ x y then 1 else max (tripleWeight emb x) (tripleWeight emb y)
  have hd_eq : ∀ {u v : X}, u ≠ v → ¬ IsTripleEdge emb e₀ e₁ u v →
      d u v = max (tripleWeight emb u) (tripleWeight emb v) := fun huv hno ↦ by
    simp only [d, huv, ↓reduceIte, hno]
  have hd_nn : ∀ u v, 0 ≤ d u v := fun u v ↦ by
    dsimp only [d]; split_ifs <;> [exact le_rfl; exact zero_le_one;
      exact le_trans zero_le_two ((two_le_tripleWeight emb u).trans (le_max_left _ _))]
  have hd_sep : ∀ u v, u ≠ v → 1 ≤ d u v := fun u v huv ↦ by
    dsimp only [d]; simp only [huv, ↓reduceIte]; split_ifs <;> [exact le_rfl;
      exact one_le_two.trans ((two_le_tripleWeight emb u).trans (le_max_left _ _))]
  have hd_ultra : ∀ x y z, d x z ≤ max (d x y) (d y z) := fun x y z ↦ by
    by_cases hxz : x = z
    · subst hxz; simp only [d, ↓reduceIte]; exact le_max_of_le_left (hd_nn x y)
    · by_cases hxy : x = y
      · subst hxy; exact le_max_right _ _
      · by_cases hyz : y = z
        · subst hyz; exact le_max_left _ _
        · by_cases he_xz : IsTripleEdge emb e₀ e₁ x z
          · have hdxz : d x z = 1 := by simp only [d, hxz, ↓reduceIte, he_xz]
            rw [hdxz]; exact le_max_of_le_left (hd_sep x y hxy)
          · rw [hd_eq hxz he_xz]
            by_cases he_xy : IsTripleEdge emb e₀ e₁ x y
            · have hnot_yz : ¬ IsTripleEdge emb e₀ e₁ y z :=
                fun hyz' ↦ hxz (isTripleEdge_unique emb he he_xy hyz')
              rw [tripleWeight_eq_of_isTripleEdge emb he_xy, ← hd_eq hyz hnot_yz]
              exact le_max_right _ _
            · by_cases he_yz : IsTripleEdge emb e₀ e₁ y z
              · rw [(tripleWeight_eq_of_isTripleEdge emb he_yz).symm, ← hd_eq hxy he_xy]
                exact le_max_left _ _
              · rw [hd_eq hxy he_xy, hd_eq hyz he_yz]
                exact max_le (le_max_of_le_left (le_max_left _ _))
                  (le_max_of_le_right (le_max_right _ _))
  exact
    { dist := d
      dist_self := fun x ↦ by simp only [d, ↓reduceIte]
      dist_comm := fun x y ↦ by
        dsimp only [d]; by_cases hxy : x = y
        · subst hxy; simp
        · have hiff : IsTripleEdge emb e₀ e₁ x y ↔ IsTripleEdge emb e₀ e₁ y x := by
            simp only [IsTripleEdge, and_comm, or_comm]
          simp only [hxy, Ne.symm hxy, ↓reduceIte]; rw [hiff, max_comm]
      dist_triangle := fun x y z ↦ (hd_ultra x y z).trans
        (max_le (le_add_of_nonneg_right (hd_nn y z)) (le_add_of_nonneg_left (hd_nn x y)))
      exists_sep := ⟨1, zero_lt_one, hd_sep⟩ }

private lemma tripleGadgetMetric_dist_edge (emb : ℕ × Fin 3 ↪ X) {e₀ e₁ : Fin 3}
    (he : e₀ ≠ e₁) (n : ℕ) :
    (tripleGadgetMetric emb e₀ e₁ he).dist (emb (n, e₀)) (emb (n, e₁)) = 1 := by
  classical
  have hedge : IsTripleEdge emb e₀ e₁ (emb (n, e₀)) (emb (n, e₁)) := ⟨n, Or.inl ⟨rfl, rfl⟩⟩
  have hne : emb (n, e₀) ≠ emb (n, e₁) := isTripleEdge_ne emb he hedge
  change (if emb (n, e₀) = emb (n, e₁) then 0
    else if IsTripleEdge emb e₀ e₁ (emb (n, e₀)) (emb (n, e₁)) then 1 else _) = 1
  simp only [hne, hedge, ↓reduceIte]

private lemma tripleWeight_le_tripleGadgetMetric (emb : ℕ × Fin 3 ↪ X) {e₀ e₁ : Fin 3}
    (he : e₀ ≠ e₁) {u v : X} (huv : u ≠ v) (hno : ¬ IsTripleEdge emb e₀ e₁ u v) :
    tripleWeight emb u ≤ (tripleGadgetMetric emb e₀ e₁ he).dist u v := by
  classical
  change tripleWeight emb u ≤ if u = v then 0 else if IsTripleEdge emb e₀ e₁ u v then 1
    else max (tripleWeight emb u) (tripleWeight emb v)
  simp only [huv, hno, ↓reduceIte]; exact le_max_left _ _

private lemma not_isTripleEdge_and {emb : ℕ × Fin 3 ↪ X} {e₀ e₁ f₀ f₁ : Fin 3}
    (hdisj : (e₀ ≠ f₀ ∧ e₀ ≠ f₁) ∨ (e₁ ≠ f₀ ∧ e₁ ≠ f₁)) {u v : X} :
    ¬ (IsTripleEdge emb e₀ e₁ u v ∧ IsTripleEdge emb f₀ f₁ u v) := by
  rintro ⟨⟨n, he⟩, ⟨m, hf⟩⟩
  have hnot : ∀ {p : Fin 3}, p ≠ f₀ → p ≠ f₁ → ¬ (u = emb (n, p) ∨ v = emb (n, p)) := by
    intro p hp₀ hp₁ hp; rcases hp with rfl | rfl <;> rcases hf with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hp₀ (Prod.mk.inj (emb.injective hu)).2
    · exact hp₁ (Prod.mk.inj (emb.injective hu)).2
    · exact hp₁ (Prod.mk.inj (emb.injective hv)).2
    · exact hp₀ (Prod.mk.inj (emb.injective hv)).2
  rcases hdisj with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact hnot h₀ h₁ (by rcases he with ⟨hu, _⟩ | ⟨_, hv⟩ <;> [exact Or.inl hu; exact Or.inr hv])
  · exact hnot h₀ h₁ (by rcases he with ⟨_, hv⟩ | ⟨hu, _⟩ <;> [exact Or.inr hv; exact Or.inl hu])

/-- For every infinite type `X`, the lattice `CoarseMetricClass X` is not distributive: there
exist `α, β, γ : CoarseMetricClass X` such that `α ⊓ (β ⊔ γ) ≠ (α ⊓ β) ⊔ (α ⊓ γ)`. -/
theorem exists_inf_sup_ne_sup_inf_of_infinite [Infinite X] :
    ∃ α β γ : CoarseMetricClass X, α ⊓ (β ⊔ γ) ≠ (α ⊓ β) ⊔ (α ⊓ γ) := by
  classical
  let emb := tripleEmbedding X; let a := tripleGadgetMetric emb 0 2 (by decide)
  let b := tripleGadgetMetric emb 0 1 (by decide); let c := tripleGadgetMetric emb 1 2 (by decide)
  refine ⟨⟦a⟧, ⟦b⟧, ⟦c⟧, fun heq ↦ ?_⟩
  have hle : (⟦maxMetric a (b ⊔ c)⟧ : CoarseMetricClass X) ≤ ⟦(maxMetric a b) ⊔ (maxMetric a c)⟧ :=
    heq.le
  obtain ⟨φ, hmono, _, _, hbd⟩ := mk_le_mk_iff.mp hle
  let n : ℕ := ⌈φ 2⌉₊; let x := emb (n, 0); let y := emb (n, 1); let z := emb (n, 2)
  have hxz_ne : x ≠ z := isTripleEdge_ne emb (by decide : (0 : Fin 3) ≠ 2) ⟨n, Or.inl ⟨rfl, rfl⟩⟩
  have ha_xz := tripleGadgetMetric_dist_edge emb (by decide : (0 : Fin 3) ≠ 2) n
  have hb_xy := tripleGadgetMetric_dist_edge emb (by decide : (0 : Fin 3) ≠ 1) n
  have hc_yz := tripleGadgetMetric_dist_edge emb (by decide : (1 : Fin 3) ≠ 2) n
  have hbc_xz : (b ⊔ c).dist x z ≤ 2 := by
    rw [UniformlyDiscreteMetric.sup_dist]
    refine (csInf_le (supDist_bddBelow b c x z) ⟨[y], rfl⟩).trans ?_
    simp only [chainWeight_cons, chainWeight_nil]
    linarith [min_le_left (b.dist x y) (c.dist x y), min_le_right (b.dist y z) (c.dist y z)]
  have hleft_le : (maxMetric a (b ⊔ c)).dist x z ≤ 2 := by
    rw [maxMetric_dist]; exact max_le (by linarith) hbc_xz
  have hstep : ∀ {f₀ f₁ : Fin 3} (hf : f₀ ≠ f₁),
      ((0 : Fin 3) ≠ f₀ ∧ (0 : Fin 3) ≠ f₁) ∨ ((2 : Fin 3) ≠ f₀ ∧ (2 : Fin 3) ≠ f₁) →
      ∀ u v : X, u ≠ v → tripleWeight emb u ≤
        (maxMetric a (tripleGadgetMetric emb f₀ f₁ hf)).dist u v := by
    intro f₀ f₁ hf hdisj u v huv; rw [maxMetric_dist]
    by_cases ha_edge : IsTripleEdge emb 0 2 u v
    · have hno : ¬ IsTripleEdge emb f₀ f₁ u v := fun hfe ↦
        not_isTripleEdge_and hdisj ⟨ha_edge, hfe⟩
      exact (tripleWeight_le_tripleGadgetMetric emb hf huv hno).trans (le_max_right _ _)
    · exact (tripleWeight_le_tripleGadgetMetric emb _ huv ha_edge).trans (le_max_left _ _)
  have hstep_ab := hstep (by decide : (0 : Fin 3) ≠ 1) (Or.inr ⟨by decide, by decide⟩)
  have hstep_ac := hstep (by decide : (1 : Fin 3) ≠ 2) (Or.inl ⟨by decide, by decide⟩)
  have hright_ge : (n : ℝ) + 2 ≤ ((maxMetric a b) ⊔ (maxMetric a c)).dist x z := by
    rw [UniformlyDiscreteMetric.sup_dist, ← tripleWeight_emb emb n 0]
    refine le_csInf (supDist_nonempty (maxMetric a b) (maxMetric a c) x z) ?_
    rintro _ ⟨l, rfl⟩
    let w : X → X → ℝ := fun u v ↦ min ((maxMetric a b).dist u v) ((maxMetric a c).dist u v)
    have hw_nn : ∀ u v, 0 ≤ w u v := fun u v ↦
      le_min ((maxMetric a b).dist_nonneg u v) ((maxMetric a c).dist_nonneg u v)
    change tripleWeight emb x ≤ chainWeight w x l z
    induction l with
    | nil => exact le_min (hstep_ab x z hxz_ne) (hstep_ac x z hxz_ne)
    | cons u l ih =>
      by_cases hxu : x = u
      · subst hxu; exact ih.trans (le_add_of_nonneg_left (hw_nn x x))
      · exact (le_min (hstep_ab x u hxu) (hstep_ac x u hxu)).trans
          (le_add_of_nonneg_right (chainWeight_nonneg hw_nn u z l))
  have hφ_le : φ ((maxMetric a (b ⊔ c)).dist x z) ≤ φ 2 :=
    hmono ((maxMetric a (b ⊔ c)).dist_nonneg x z) (by norm_num) hleft_le
  linarith [hbd x z, Nat.le_ceil (φ 2)]

/-- For every infinite type `X`, distributivity of meet over join fails in
`CoarseMetricClass X`. -/
theorem not_isDistrib_coarseMetricClass_of_infinite [Infinite X] :
    ¬ (∀ α β γ : CoarseMetricClass X, α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ)) := fun h ↦ by
  obtain ⟨α, β, γ, hne⟩ := exists_inf_sup_ne_sup_inf_of_infinite (X := X)
  exact hne (h α β γ)

end ConcreteWitnesses
attribute [nolint defsWithUnderscore] UniformlyDiscreteMetric.dist supDist topClass maxMetric
  UniformlyDiscreteMetric.toMetricSpace UniformlyDiscreteMetric.toCoarseSpace CoarselyDominates
  UniformlyDiscreteMetric.instPartialOrder UniformlyDiscreteMetric.instSemilatticeSup addMetric
  CoarseMetricClass.toCoarseSpace instPartialOrderCoarseMetricClass discreteUnitMetric
  instSemilatticeSupCoarseMetricClass instOrderTopCoarseMetricClass
  instLatticeCoarseMetricClass coarseEquivSetoid
end CoarseSpace
end Papers.arxiv_2606_27816
