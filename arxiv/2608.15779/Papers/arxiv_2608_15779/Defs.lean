module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Duan Tu, "On graphically
   local versions of metric embeddings", arXiv:2608.15779 (v1),
   https://arxiv.org/abs/2608.15779v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AspectRatio
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Graphically Local Metric Embeddings and Bounded-Degree Equilateral Flattening

This module formalizes Section 1 of Vishesh Jain and Duan Tu,
*"On graphically local versions of metric embeddings"* (`arXiv:2608.15779v1`), under standard
Lean axioms:

1. **Graphically local embeddings and distortion**:
   `IsLocalEmbedding`, `localDistortion`, `localEDistortion`, and `IsLocalIsometry`, together
   with monotonicity in the distortion parameter, antitonicity in the graph order, composition
   with global bi-Lipschitz maps, and walk distance bounds along bounded-length edges.
2. **Complete-graph specialization**:
   over the complete graph `⊤`, `G`-local `D`-embeddings and `G`-local isometries coincide with
   global bi-Lipschitz distortion `Metric.IsBiLipschitzDistortion` and global `Isometry`.
3. **Bounded-degree coloring and Johnson–Lindenstrauss flattening on the equilateral simplex**:
   for the standard orthonormal basis simplex `Metric.equilateralBasis n` in $\ell_2^n$ (with
   pairwise distance $\sqrt{2}$) and any graph `G` of maximum degree at most $\Delta$, greedy
   $(\Delta + 1)$-coloring yields a `G`-local isometry into $\ell_2^{\Delta + 1}$, and composing
   with a non-contracting Johnson–Lindenstrauss map yields a `G`-local $(1 + \varepsilon)$-embedding
   into $\ell_2^m$ for
   $m \ge \lceil 12 (\varepsilon / (2 + \varepsilon))^{-2} \log(\Delta + 1) \rceil$.

## Main declarations

- `Papers.arxiv_2608_15779.IsLocalEmbedding`, `Papers.arxiv_2608_15779.isLocalEmbedding_def`,
  `Papers.arxiv_2608_15779.isLocalEmbedding_iff`: scale-invariant `G`-local `D`-embedding.
- `Papers.arxiv_2608_15779.localDistortion`, `Papers.arxiv_2608_15779.localDistortion_def`,
  `Papers.arxiv_2608_15779.localEDistortion`, `Papers.arxiv_2608_15779.localEDistortion_def`:
  real and extended-nonnegative-real `G`-local distortion infima.
- `Papers.arxiv_2608_15779.IsLocalIsometry`, `Papers.arxiv_2608_15779.isLocalIsometry_def`,
  `Papers.arxiv_2608_15779.isLocalIsometry_iff`: edgewise distance-preserving `G`-local
  isometries.
- `Papers.arxiv_2608_15779.walk_dist_le_of_edge_bound`: triangle-inequality bound along a graph
  walk with bounded-length edges.
- `Papers.arxiv_2608_15779.isLocalEmbedding_top_iff_isBiLipschitzDistortion`,
  `Papers.arxiv_2608_15779.isLocalIsometry_top_iff_isometry`: complete-graph equivalence with
  global distortion and global isometries.
- `Papers.arxiv_2608_15779.exists_localIsometry_equilateralBasis_of_ncard_neighborSet_le`,
  `Papers.arxiv_2608_15779.exists_localIsometry_equilateralBasis_of_degree_le`,
  `Papers.arxiv_2608_15779.exists_isLocalIsometry_equilateralBasis_of_degree_le`,
  `Papers.arxiv_2608_15779.exists_localEmbedding_equilateral_jl_of_degree_le`,
  `Papers.arxiv_2608_15779.exists_localEmbedding_equilateralBasis_jl_of_degree_le`:
  bounded-degree $(\Delta + 1)$-coloring local isometry and Johnson–Lindenstrauss composition on
  equilateral spaces.

## Source correspondence

Anchored to `main.tex` (`arXiv:2608.15779v1`):
- Definition 1.1 (lines 201–209):
  `IsLocalEmbedding`, `localDistortion`, `localEDistortion`, `IsLocalIsometry`.
- Remark after Definition 1.1 (lines 211–213):
  `isLocalEmbedding_top_iff_isBiLipschitzDistortion`, `isLocalIsometry_top_iff_isometry`.
- Example 1.2 (lines 217–220):
  `exists_localIsometry_equilateralBasis_of_ncard_neighborSet_le`,
  `exists_localIsometry_equilateralBasis_of_degree_le`,
  `exists_isLocalIsometry_equilateralBasis_of_degree_le`,
  `exists_localEmbedding_equilateral_jl_of_degree_le`,
  `exists_localEmbedding_equilateralBasis_jl_of_degree_le`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_15779

/-! ### 1. Graphically Local Embeddings, Distortion, and Local Isometries -/

section Definitions

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces is a `G`-local `D`-embedding if `1 ≤ D` and
there exists a positive scale `r > 0` such that
`r * dist x y ≤ dist (f x) (f y) ≤ D * r * dist x y` for every edge `G.Adj x y`. -/
def IsLocalEmbedding (G : SimpleGraph X) (D : ℝ) (f : X → Y) : Prop :=
  1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧ ∀ ⦃x y : X⦄, G.Adj x y →
    r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y

/-- Unapplied definitional unfolding of `IsLocalEmbedding`. -/
theorem isLocalEmbedding_def (G : SimpleGraph X) (D : ℝ) (f : X → Y) :
    IsLocalEmbedding G D f =
      (1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧ ∀ ⦃x y : X⦄, G.Adj x y →
        r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y) := by
  rfl

/-- Logical characterization of `IsLocalEmbedding`. -/
@[grind =]
theorem isLocalEmbedding_iff {G : SimpleGraph X} {D : ℝ} {f : X → Y} :
    IsLocalEmbedding G D f ↔
      1 ≤ D ∧ ∃ r : ℝ, 0 < r ∧ ∀ ⦃x y : X⦄, G.Adj x y →
        r * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * r * dist x y := by
  rfl

/-- The real-valued `G`-local distortion of `f : X → Y`, defined as the infimum of all real
numbers `D` such that `f` is a `G`-local `D`-embedding. -/
noncomputable def localDistortion (G : SimpleGraph X) (f : X → Y) : ℝ :=
  sInf {D : ℝ | IsLocalEmbedding G D f}

/-- Definitional unfolding of `localDistortion`. -/
theorem localDistortion_def (G : SimpleGraph X) (f : X → Y) :
    localDistortion G f = sInf {D : ℝ | IsLocalEmbedding G D f} := by
  rfl

/-- The extended nonnegative real `G`-local distortion of `f : X → Y` in `ℝ≥0∞`, equal to `⊤`
when `f` is not a `G`-local `D`-embedding for any finite `D : ℝ`. -/
noncomputable def localEDistortion (G : SimpleGraph X) (f : X → Y) : ℝ≥0∞ :=
  ⨅ (D : ℝ) (_ : IsLocalEmbedding G D f), ENNReal.ofReal D

/-- Definitional unfolding of `localEDistortion`. -/
theorem localEDistortion_def (G : SimpleGraph X) (f : X → Y) :
    localEDistortion G f = ⨅ (D : ℝ) (_ : IsLocalEmbedding G D f), ENNReal.ofReal D := by
  rfl

/-- A map `f : X → Y` between pseudometric spaces is a `G`-local isometry if it preserves
distances along all edges of `G`: `dist (f x) (f y) = dist x y` whenever `G.Adj x y`. -/
def IsLocalIsometry (G : SimpleGraph X) (f : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, G.Adj x y → dist (f x) (f y) = dist x y

/-- Unapplied definitional unfolding of `IsLocalIsometry`. -/
theorem isLocalIsometry_def (G : SimpleGraph X) (f : X → Y) :
    IsLocalIsometry G f = (∀ ⦃x y : X⦄, G.Adj x y → dist (f x) (f y) = dist x y) := by
  rfl

/-- Edgewise distance-preservation characterization of `IsLocalIsometry`. -/
@[grind =]
theorem isLocalIsometry_iff {G : SimpleGraph X} {f : X → Y} :
    IsLocalIsometry G f ↔ ∀ ⦃x y : X⦄, G.Adj x y → dist (f x) (f y) = dist x y := by
  rfl

end Definitions

/-! ### 2. Calculus of Graphically Local Embeddings and Walk Bounds -/

section Calculus

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Every `G`-local `D`-embedding satisfies `1 ≤ D`. -/
theorem IsLocalEmbedding.one_le {G : SimpleGraph X} {D : ℝ} {f : X → Y}
    (h : IsLocalEmbedding G D f) : 1 ≤ D :=
  h.1

/-- Monotonicity of `IsLocalEmbedding` in the distortion parameter `D`. -/
theorem IsLocalEmbedding.mono {G : SimpleGraph X} {D₁ D₂ : ℝ} {f : X → Y}
    (h : IsLocalEmbedding G D₁ f) (hD : D₁ ≤ D₂) : IsLocalEmbedding G D₂ f := by
  obtain ⟨hD₁, r, hr, hedge⟩ := isLocalEmbedding_iff.mp h
  refine isLocalEmbedding_iff.mpr ⟨hD₁.trans hD, r, hr, fun x y hadj ↦
    ⟨(hedge hadj).1, (hedge hadj).2.trans ?_⟩⟩
  have hrx : 0 ≤ r * dist x y := mul_nonneg hr.le dist_nonneg
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hD hrx

/-- Antitonicity of `IsLocalEmbedding` with respect to subgraph inclusion `G₁ ≤ G₂`. -/
theorem IsLocalEmbedding.anti_graph {G₁ G₂ : SimpleGraph X} {D : ℝ} {f : X → Y}
    (hG : G₁ ≤ G₂) (h : IsLocalEmbedding G₂ D f) : IsLocalEmbedding G₁ D f := by
  obtain ⟨hD, r, hr, hedge⟩ := isLocalEmbedding_iff.mp h
  exact isLocalEmbedding_iff.mpr ⟨hD, r, hr, fun _ _ hadj ↦ hedge (hG hadj)⟩

/-- Antitonicity of `IsLocalIsometry` with respect to subgraph inclusion `G₁ ≤ G₂`. -/
theorem IsLocalIsometry.anti_graph {G₁ G₂ : SimpleGraph X} {f : X → Y}
    (hG : G₁ ≤ G₂) (h : IsLocalIsometry G₂ f) : IsLocalIsometry G₁ f :=
  isLocalIsometry_iff.mpr fun _ _ hadj ↦ isLocalIsometry_iff.mp h (hG hadj)

/-- Every `G`-local isometry is a `G`-local `1`-embedding with scale `r = 1`. -/
theorem IsLocalIsometry.isLocalEmbedding_one {G : SimpleGraph X} {f : X → Y}
    (h : IsLocalIsometry G f) : IsLocalEmbedding G 1 f :=
  isLocalEmbedding_iff.mpr ⟨le_rfl, 1, zero_lt_one,
    fun _ _ hadj ↦ by simp [isLocalIsometry_iff.mp h hadj]⟩

/-- Every `G`-local isometry is a `G`-local `D`-embedding for every `D ≥ 1`. -/
theorem IsLocalIsometry.isLocalEmbedding {G : SimpleGraph X} {D : ℝ} {f : X → Y}
    (hD : 1 ≤ D) (h : IsLocalIsometry G f) : IsLocalEmbedding G D f :=
  h.isLocalEmbedding_one.mono hD

/-- Every global `Isometry` `f : X → Y` is a `G`-local isometry for every graph `G`. -/
theorem isLocalIsometry_of_isometry {G : SimpleGraph X} {f : X → Y}
    (hf : Isometry f) : IsLocalIsometry G f :=
  isLocalIsometry_iff.mpr fun _ _ _ ↦ hf.dist_eq _ _

/-- Every map with global bi-Lipschitz distortion `D ≥ 1` is a `G`-local `D`-embedding for every
graph `G`. -/
theorem isLocalEmbedding_of_isBiLipschitzDistortion {G : SimpleGraph X} {D : ℝ} {f : X → Y}
    (hD : 1 ≤ D) (hf : Metric.IsBiLipschitzDistortion D f) : IsLocalEmbedding G D f := by
  obtain ⟨r, hr, h⟩ := hf
  exact isLocalEmbedding_iff.mpr ⟨hD, r, hr, fun x y _ ↦ h x y⟩

/-- Over the empty graph `⊥`, every map is a `⊥`-local `D`-embedding for every `D ≥ 1`. -/
theorem isLocalEmbedding_bot {D : ℝ} {f : X → Y} (hD : 1 ≤ D) :
    IsLocalEmbedding (⊥ : SimpleGraph X) D f :=
  isLocalEmbedding_iff.mpr ⟨hD, 1, zero_lt_one, fun _ _ hadj ↦ False.elim hadj⟩

/-- Over the empty graph `⊥`, every map is a `⊥`-local isometry. -/
theorem isLocalIsometry_bot (f : X → Y) :
    IsLocalIsometry (⊥ : SimpleGraph X) f :=
  isLocalIsometry_iff.mpr fun _ _ hadj ↦ False.elim hadj

/-- The set `{D : ℝ | IsLocalEmbedding G D f}` is bounded below by `1`. -/
theorem bddBelow_setOf_isLocalEmbedding (G : SimpleGraph X) (f : X → Y) :
    BddBelow {D : ℝ | IsLocalEmbedding G D f} :=
  ⟨1, fun _ hD ↦ hD.one_le⟩

/-- If `f` is a `G`-local `D`-embedding, then `localDistortion G f ≤ D`. -/
theorem localDistortion_le_of_isLocalEmbedding {G : SimpleGraph X} {D : ℝ} {f : X → Y}
    (h : IsLocalEmbedding G D f) : localDistortion G f ≤ D := by
  rw [localDistortion_def]
  exact csInf_le (bddBelow_setOf_isLocalEmbedding G f) h

/-- If `f` admits at least one `G`-local `D`-embedding, then `1 ≤ localDistortion G f`. -/
theorem one_le_localDistortion {G : SimpleGraph X} {f : X → Y}
    (h : ∃ D, IsLocalEmbedding G D f) : 1 ≤ localDistortion G f := by
  rw [localDistortion_def]
  exact le_csInf h fun _ hD ↦ hD.one_le

/-- If `f` admits a `G`-local embedding and every `G`-local `D`-embedding satisfies `B ≤ D`, then
`B ≤ localDistortion G f`. -/
theorem le_localDistortion_of_forall_isLocalEmbedding {G : SimpleGraph X} {f : X → Y} {B : ℝ}
    (hne : ∃ D, IsLocalEmbedding G D f)
    (hB : ∀ D, IsLocalEmbedding G D f → B ≤ D) : B ≤ localDistortion G f := by
  rw [localDistortion_def]
  exact le_csInf hne hB

/-- Unconditional lower bound `1 ≤ localEDistortion G f` in `ℝ≥0∞` for every map `f : X → Y`
(including maps admitting no finite-distortion `G`-local embedding, where
`localEDistortion G f = ⊤`). -/
theorem one_le_localEDistortion (G : SimpleGraph X) (f : X → Y) :
    1 ≤ localEDistortion G f := by
  rw [localEDistortion_def]
  refine le_iInf₂ fun D hD ↦ ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hD.one_le

/-- Unconditional characterization of `ENNReal.ofReal B ≤ localEDistortion G f` for any real
lower bound `B` and arbitrary map `f : X → Y`. -/
theorem ofReal_le_localEDistortion_iff {G : SimpleGraph X} {f : X → Y} {B : ℝ} :
    ENNReal.ofReal B ≤ localEDistortion G f ↔ ∀ D, IsLocalEmbedding G D f → max 0 B ≤ D := by
  rw [localEDistortion_def, le_iInf₂_iff]
  refine ⟨fun h D hD ↦ ?_, fun h D hD ↦ ?_⟩
  · have hle := h D hD
    have hD0 : 0 ≤ D := zero_le_one.trans hD.one_le
    exact max_le hD0 ((ENNReal.ofReal_le_ofReal_iff hD0).mp hle)
  · exact ENNReal.ofReal_le_ofReal ((le_max_right 0 B).trans (h D hD))

/-- If every `G`-local `D`-embedding of `f` satisfies `B ≤ D`, then
`ENNReal.ofReal B ≤ localEDistortion G f` unconditionally for every map `f : X → Y`. -/
theorem ofReal_le_localEDistortion_of_forall {G : SimpleGraph X} {f : X → Y} {B : ℝ}
    (hB : ∀ D, IsLocalEmbedding G D f → B ≤ D) :
    ENNReal.ofReal B ≤ localEDistortion G f :=
  ofReal_le_localEDistortion_iff.mpr fun D hD ↦
    max_le (zero_le_one.trans hD.one_le) (hB D hD)

/-- The `G`-local distortion of any `G`-local isometry is `1`. -/
theorem localDistortion_eq_one_of_isLocalIsometry {G : SimpleGraph X} {f : X → Y}
    (h : IsLocalIsometry G f) : localDistortion G f = 1 :=
  le_antisymm (localDistortion_le_of_isLocalEmbedding h.isLocalEmbedding_one)
    (one_le_localDistortion ⟨1, h.isLocalEmbedding_one⟩)

/-- The extended `G`-local distortion of any `G`-local isometry is `1`. -/
theorem localEDistortion_eq_one_of_isLocalIsometry {G : SimpleGraph X} {f : X → Y}
    (h : IsLocalIsometry G f) : localEDistortion G f = 1 := by
  refine le_antisymm ?_ (one_le_localEDistortion G f)
  rw [localEDistortion_def]
  exact iInf₂_le_of_le 1 h.isLocalEmbedding_one (by simp)

/-- Composing a `G`-local `D₁`-embedding `f : X → Y` with a map `g : Y → Z` of global bi-Lipschitz
distortion `D₂ ≥ 1` yields a `G`-local `(D₁ * D₂)`-embedding `g ∘ f`. -/
theorem IsLocalEmbedding.comp_isBiLipschitzDistortion {Z : Type*} [PseudoMetricSpace Z]
    {G : SimpleGraph X} {D₁ D₂ : ℝ} {f : X → Y} {g : Y → Z}
    (hf : IsLocalEmbedding G D₁ f) (hg : Metric.IsBiLipschitzDistortion D₂ g) (hD₂ : 1 ≤ D₂) :
    IsLocalEmbedding G (D₁ * D₂) (g ∘ f) := by
  obtain ⟨hD₁, r₁, hr₁, h₁⟩ := isLocalEmbedding_iff.mp hf
  obtain ⟨r₂, hr₂, h₂⟩ := hg
  refine isLocalEmbedding_iff.mpr ⟨one_le_mul_of_one_le_of_one_le hD₁ hD₂,
    r₂ * r₁, mul_pos hr₂ hr₁, fun x y hadj ↦ ⟨?_, ?_⟩⟩
  · calc r₂ * r₁ * dist x y = r₂ * (r₁ * dist x y) := mul_assoc r₂ r₁ (dist x y)
      _ ≤ r₂ * dist (f x) (f y) := mul_le_mul_of_nonneg_left (h₁ hadj).1 hr₂.le
      _ ≤ dist (g (f x)) (g (f y)) := (h₂ (f x) (f y)).1
  · calc dist (g (f x)) (g (f y))
        ≤ D₂ * r₂ * dist (f x) (f y) := (h₂ (f x) (f y)).2
      _ ≤ D₂ * r₂ * (D₁ * r₁ * dist x y) :=
          mul_le_mul_of_nonneg_left (h₁ hadj).2 (mul_nonneg (zero_le_one.trans hD₂) hr₂.le)
      _ = D₁ * D₂ * (r₂ * r₁) * dist x y := by ring

/-- Composing a `G`-local isometry `f : X → Y` with a map `g : Y → Z` of global bi-Lipschitz
distortion `D ≥ 1` yields a `G`-local `D`-embedding `g ∘ f`. -/
theorem IsLocalIsometry.comp_isBiLipschitzDistortion {Z : Type*} [PseudoMetricSpace Z]
    {G : SimpleGraph X} {D : ℝ} {f : X → Y} {g : Y → Z}
    (hf : IsLocalIsometry G f) (hg : Metric.IsBiLipschitzDistortion D g) (hD : 1 ≤ D) :
    IsLocalEmbedding G D (g ∘ f) := by
  simpa only [one_mul] using hf.isLocalEmbedding_one.comp_isBiLipschitzDistortion hg hD

/-- Triangle-inequality bound along a graph walk: if `f : X → Y` expands every edge of `G` by at
most `D * r` (`r ≥ 0`, `D ≥ 0`) and every dart along `p : G.Walk u v` has length at most `α` in
`X`, then `dist (f u) (f v) ≤ r * D * p.length * α`. -/
theorem walk_dist_le_of_edge_bound {G : SimpleGraph X} {f : X → Y} {r D α : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hf : ∀ ⦃a b : X⦄, G.Adj a b → dist (f a) (f b) ≤ D * r * dist a b)
    {u v : X} (p : G.Walk u v)
    (hp : ∀ s ∈ p.darts, dist s.toProd.1 s.toProd.2 ≤ α) :
    dist (f u) (f v) ≤ r * D * (p.length : ℝ) * α := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hstep : dist u w ≤ α := hp ⟨(u, w), hadj⟩ List.mem_cons_self
    have hfuw : dist (f u) (f w) ≤ r * D * α := by
      calc dist (f u) (f w) ≤ D * r * dist u w := hf hadj
        _ ≤ D * r * α := mul_le_mul_of_nonneg_left hstep (mul_nonneg hD hr)
        _ = r * D * α := by ring
    have hfwv : dist (f w) (f v) ≤ r * D * (q.length : ℝ) * α :=
      ih fun s hs ↦ hp s (List.mem_cons_of_mem _ hs)
    calc dist (f u) (f v)
        ≤ dist (f u) (f w) + dist (f w) (f v) := dist_triangle (f u) (f w) (f v)
      _ ≤ r * D * α + r * D * (q.length : ℝ) * α := add_le_add hfuw hfwv
      _ = r * D * ((SimpleGraph.Walk.cons hadj q).length : ℝ) * α := by
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          ring

end Calculus

/-! ### 3. Complete-Graph Specialization (`Remark` after Definition 1.1) -/

section CompleteGraph

/-- Over the complete graph `⊤` on a metric space `X`, `f : X → Y` is a `⊤`-local `D`-embedding
(`1 ≤ D`) if and only if `f` has global bi-Lipschitz distortion at most `D`. -/
theorem isLocalEmbedding_top_iff_isBiLipschitzDistortion {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {D : ℝ} {f : X → Y} (hD : 1 ≤ D) :
    IsLocalEmbedding (⊤ : SimpleGraph X) D f ↔ Metric.IsBiLipschitzDistortion D f := by
  constructor
  · intro h
    obtain ⟨_, r, hr, hedge⟩ := isLocalEmbedding_iff.mp h
    refine ⟨r, hr, fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · exact hedge hxy
  · exact isLocalEmbedding_of_isBiLipschitzDistortion hD

/-- Over the complete graph `⊤` on a metric space `X`, `f : X → Y` is a `⊤`-local isometry if and
only if `f` is a global `Isometry`. -/
theorem isLocalIsometry_top_iff_isometry {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} :
    IsLocalIsometry (⊤ : SimpleGraph X) f ↔ Isometry f := by
  refine ⟨fun h ↦ Isometry.of_dist_eq fun x y ↦ ?_, isLocalIsometry_of_isometry⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · exact isLocalIsometry_iff.mp h hxy

end CompleteGraph

/-! ### 4. Equilateral Basis Coloring and JL Flattening (`Example 1.2`) -/

section EquilateralExample

/-- For any finite vertex type `X`, any simple graph `G : SimpleGraph X` with
`(G.neighborSet v).ncard ≤ Δ` for every vertex `v`, and any injection `e : X ↪ Fin n` identifying
`X` with a subset of the standard basis simplex `Metric.equilateralBasis n` in $\ell_2^n$, greedy
`(Δ + 1)`-coloring produces `c : X → Fin (Δ + 1)` such that
`x ↦ Metric.equilateralBasis (Δ + 1) (c x)` preserves Euclidean distances along all edges of `G`. -/
theorem exists_localIsometry_equilateralBasis_of_ncard_neighborSet_le {X : Type*} [Finite X]
    (G : SimpleGraph X) {Δ n : ℕ}
    (hdeg : ∀ v : X, (G.neighborSet v).ncard ≤ Δ) (e : X ↪ Fin n) :
    ∃ c : X → Fin (Δ + 1), (∀ ⦃u v : X⦄, G.Adj u v → c u ≠ c v) ∧
      ∀ ⦃u v : X⦄, G.Adj u v →
        dist (Metric.equilateralBasis (Δ + 1) (c u))
          (Metric.equilateralBasis (Δ + 1) (c v)) =
          dist (Metric.equilateralBasis n (e u)) (Metric.equilateralBasis n (e v)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hcol : G.Colorable (Δ + 1) := by
    refine G.colorable_of_finite_degree_lt fun v ↦
      ⟨G.neighborFinset v, ?_, fun w hw ↦ (G.mem_neighborFinset v w).mpr hw⟩
    have hcard : (G.neighborFinset v).card ≤ Δ := by
      simpa [G.coe_neighborFinset] using hdeg v
    exact Nat.lt_succ_of_le hcard
  obtain ⟨C⟩ := hcol
  refine ⟨C, fun u v hadj ↦ C.valid hadj, fun u v hadj ↦ ?_⟩
  have hne : u ≠ v := G.ne_of_adj hadj
  rw [Metric.dist_equilateralBasis_of_ne (C.valid hadj),
    Metric.dist_equilateralBasis_of_ne (e.injective.ne hne)]

/-- Degree-bound specialization of `exists_localIsometry_equilateralBasis_of_ncard_neighborSet_le`
for a finite graph `G : SimpleGraph X` satisfying `∀ v, G.degree v ≤ Δ`. -/
theorem exists_localIsometry_equilateralBasis_of_degree_le {X : Type*} [Fintype X]
    (G : SimpleGraph X) [DecidableRel G.Adj] {Δ n : ℕ}
    (hdeg : ∀ v : X, G.degree v ≤ Δ) (e : X ↪ Fin n) :
    ∃ c : X → Fin (Δ + 1), (∀ ⦃u v : X⦄, G.Adj u v → c u ≠ c v) ∧
      ∀ ⦃u v : X⦄, G.Adj u v →
        dist (Metric.equilateralBasis (Δ + 1) (c u))
          (Metric.equilateralBasis (Δ + 1) (c v)) =
          dist (Metric.equilateralBasis n (e u)) (Metric.equilateralBasis n (e v)) := by
  refine exists_localIsometry_equilateralBasis_of_ncard_neighborSet_le G (fun v ↦ ?_) e
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
  exact hdeg v

/-- For any finite $\sqrt{2}$-equilateral pseudometric space `X` and any simple graph
`G : SimpleGraph X` of maximum degree at most `Δ`, there exists `c : X → Fin (Δ + 1)` such that
`x ↦ Metric.equilateralBasis (Δ + 1) (c x)` is a `G`-local isometry into
`EuclideanSpace ℝ (Fin (Δ + 1))`. -/
theorem exists_isLocalIsometry_equilateralBasis_of_degree_le {X : Type*} [PseudoMetricSpace X]
    [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v : X, G.degree v ≤ Δ)
    (heq : ∀ ⦃x y : X⦄, x ≠ y → dist x y = Real.sqrt 2) :
    ∃ c : X → Fin (Δ + 1),
      IsLocalIsometry G (fun x ↦ Metric.equilateralBasis (Δ + 1) (c x)) := by
  have hcol : G.Colorable (Δ + 1) := by
    refine G.colorable_of_finite_degree_lt fun v ↦
      ⟨G.neighborFinset v, ?_, fun w hw ↦ (G.mem_neighborFinset v w).mpr hw⟩
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.lt_succ_of_le (hdeg v)
  obtain ⟨C⟩ := hcol
  refine ⟨C, isLocalIsometry_iff.mpr fun u v hadj ↦ ?_⟩
  rw [Metric.dist_equilateralBasis_of_ne (C.valid hadj), heq (G.ne_of_adj hadj)]

/-- Composing the $(\Delta + 1)$-coloring `G`-local isometry of a finite $\sqrt{2}$-equilateral
pseudometric space `X` into $\ell_2^{\Delta + 1}$ with a non-contracting Johnson–Lindenstrauss map
yields `g : X → EuclideanSpace ℝ (Fin m)` preserving all edge distances of `G` within
`[1, 1 + ε]` (`0 < ε ≤ 1`) whenever `⌈12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log (Δ + 1)⌉ ≤ m`. -/
theorem exists_localEmbedding_equilateral_jl_of_degree_le
    {X : Type*} [PseudoMetricSpace X] [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀ v : X, G.degree v ≤ Δ)
    (heq : ∀ ⦃x y : X⦄, x ≠ y → dist x y = Real.sqrt 2)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {m : ℕ} (hm : Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log (Δ + 1 : ℝ)) ≤ m) :
    ∃ g : X → EuclideanSpace ℝ (Fin m),
      (∀ ⦃u v : X⦄, G.Adj u v →
        dist u v ≤ dist (g u) (g v) ∧ dist (g u) (g v) ≤ (1 + ε) * dist u v) ∧
      IsLocalEmbedding G (1 + ε) g := by
  obtain ⟨c, hc⟩ := exists_isLocalIsometry_equilateralBasis_of_degree_le G hdeg heq
  have hm' :
      Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log (Fintype.card (Fin (Δ + 1)))) ≤ m := by
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hm
  obtain ⟨φ, hφ, -⟩ :=
    Metric.exists_jl_isBiLipschitzDistortion_of_le (Metric.equilateralBasis (Δ + 1)) hε₀ hε₁ hm'
  refine ⟨fun x ↦ φ (c x), ?_, ?_⟩
  · intro u v hadj
    obtain ⟨hlo, hhi⟩ := hφ (c u) (c v)
    rw [isLocalIsometry_iff.mp hc hadj] at hlo hhi
    exact ⟨hlo, hhi⟩
  · refine isLocalEmbedding_iff.mpr ⟨by linarith, 1, zero_lt_one, fun u v hadj ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hφ (c u) (c v)
    rw [isLocalIsometry_iff.mp hc hadj] at hlo hhi
    simpa using ⟨hlo, hhi⟩

/-- Standard orthonormal basis specialization of `exists_localEmbedding_equilateral_jl_of_degree_le`
on `Metric.equilateralBasis n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_localEmbedding_equilateralBasis_jl_of_degree_le
    {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ Δ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {m : ℕ} (hm : Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log (Δ + 1 : ℝ)) ≤ m) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin m),
      ∀ ⦃u v : Fin n⦄, G.Adj u v →
        dist (Metric.equilateralBasis n u) (Metric.equilateralBasis n v) ≤ dist (g u) (g v) ∧
        dist (g u) (g v) ≤
          (1 + ε) * dist (Metric.equilateralBasis n u) (Metric.equilateralBasis n v) := by
  obtain ⟨c, -, hc_dist⟩ :=
    exists_localIsometry_equilateralBasis_of_degree_le G hdeg (Function.Embedding.refl (Fin n))
  have hm' :
      Nat.ceil (12 * (ε / (2 + ε))⁻¹ ^ 2 * Real.log (Fintype.card (Fin (Δ + 1)))) ≤ m := by
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hm
  obtain ⟨φ, hφ, -⟩ :=
    Metric.exists_jl_isBiLipschitzDistortion_of_le (Metric.equilateralBasis (Δ + 1)) hε₀ hε₁ hm'
  refine ⟨fun u ↦ φ (c u), fun u v hadj ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hφ (c u) (c v)
  rw [hc_dist hadj] at hlo hhi
  exact ⟨hlo, hhi⟩

end EquilateralExample

end Papers.arxiv_2608_15779

end
