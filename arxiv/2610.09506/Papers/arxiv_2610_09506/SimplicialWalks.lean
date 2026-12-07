module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2610_09506.MarkovSpectral

/-!
# Pure Simplicial Complexes, Induced Distributions, Up-Down Operators, and Link Walks

This module formalizes the simplicial-complex and walk foundations from `v4.tex`
(`arXiv:2610.09506`), connected to Mathlib's `PreAbstractSimplicialComplex`:

1. **Finite simplicial complexes, purity, and links**:
   `SimplicialComplex`, bridge `toPreAbstractSimplicialComplex` to Mathlib's
   `PreAbstractSimplicialComplex`, `level` ($\mathcal{X}(j)$), `facets`, `IsPureOfDim` (every facet
   has cardinality $m$), `link` ($\mathcal{X}^{(\sigma)}$), and iterated link identity
   $(\mathcal{X}^{(\sigma)})^{(\rho)} = \mathcal{X}^{(\sigma \cup \rho)}$.
2. **Induced face distributions, up/down operators, and adjointness**:
   `faceProb` ($\pi_j$ defined recursively from uniform $\pi_m$), exact facet-counting closed form,
   `downOp` ($\mathbf{D}_j$), `upOp` ($\mathbf{U}_j$), and `up_down_adjoint`.
3. **Down-$k$-up-$k$ walks and link walks**:
   `downUpWalk` ($\mathbf{P}_k$), operator factorization
   $\mathbf{P}_k = \mathbf{U}_{m-1}\cdots\mathbf{U}_{m-k}\mathbf{D}_{m-k+1}\cdots\mathbf{D}_m$,
   positive semidefiniteness of $\mathbf{P}_k$, and `linkWalk` ($\mathbf{P}^{(\sigma)}$).

## Main declarations

- `Papers.arxiv_2610_09506.SimplicialComplex`,
  `Papers.arxiv_2610_09506.SimplicialComplex.toPreAbstractSimplicialComplex`,
  `Papers.arxiv_2610_09506.SimplicialComplex.IsPureOfDim`,
  `Papers.arxiv_2610_09506.SimplicialComplex.link`.
- `Papers.arxiv_2610_09506.SimplicialComplex.faceProb`,
  `Papers.arxiv_2610_09506.SimplicialComplex.downOp`,
  `Papers.arxiv_2610_09506.SimplicialComplex.upOp`,
  `Papers.arxiv_2610_09506.up_down_adjoint`.
- `Papers.arxiv_2610_09506.SimplicialComplex.downUpWalk`,
  `Papers.arxiv_2610_09506.SimplicialComplex.linkWalk`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{sec:introduction}`, `\label{eq:link-walk-kernel}`:
    pure simplicial complexes, links, $\pi_j$, $\mathbf{D}_j$, $\mathbf{U}_j$, $\mathbf{P}_k$, and
    $\mathbf{P}^{(\sigma)}$.
  - `\label{prop:up-down-adjoint}`: `up_down_adjoint`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Finite Simplicial Complexes, Purity, and Links -/

/-- A finite simplicial complex on ground type `α`: a nonempty finite family of finite subsets
closed under taking subsets (including the empty face `∅`). -/
@[ext]
structure SimplicialComplex (α : Type*) where
  /-- Finite family of faces of the simplicial complex. -/
  faces : Finset (Finset α)
  /-- Nonemptiness of the family of faces. -/
  faces_nonempty : faces.Nonempty
  /-- Downward closure under `Finset` inclusion. -/
  down_closed : ∀ {σ τ : Finset α}, τ ∈ faces → σ ⊆ τ → σ ∈ faces

namespace SimplicialComplex

section Basic
variable {α : Type*}

instance instSetLike : SetLike (SimplicialComplex α) (Finset α) where
  coe X := (X.faces : Set (Finset α))
  coe_injective X Y h := by
    cases X; cases Y; simp only [Finset.coe_inj] at h; subst h; rfl

@[simp]
lemma mem_faces_iff (X : SimplicialComplex α) (σ : Finset α) :
    σ ∈ X.faces ↔ σ ∈ X := Iff.rfl

/-- Every finite simplicial complex contains the empty face `∅`. -/
@[simp]
theorem empty_mem (X : SimplicialComplex α) : (∅ : Finset α) ∈ X := by
  obtain ⟨τ, hτ⟩ := X.faces_nonempty
  exact X.down_closed hτ (empty_subset τ)

/-- Canonical bridge to Mathlib's `PreAbstractSimplicialComplex` by retaining all nonempty faces. -/
def toPreAbstractSimplicialComplex (X : SimplicialComplex α) :
    PreAbstractSimplicialComplex α where
  faces := {σ : Finset α | σ ∈ X ∧ σ.Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hσ, hne⟩ ↦
    ⟨hne, fun _ hsub hne' ↦ ⟨X.down_closed hσ hsub, hne'⟩⟩

@[simp]
lemma mem_toPreAbstractSimplicialComplex_iff (X : SimplicialComplex α) (σ : Finset α) :
    σ ∈ X.toPreAbstractSimplicialComplex ↔ σ ∈ X ∧ σ.Nonempty := Iff.rfl

/-- The `Finset` of $j$-faces $\mathcal{X}(j) = \{\sigma \in \mathcal{X} : |\sigma| = j\}$. -/
def level (X : SimplicialComplex α) (j : ℕ) : Finset (Finset α) :=
  X.faces.filter (fun σ ↦ σ.card = j)

@[simp]
lemma mem_level_iff (X : SimplicialComplex α) (j : ℕ) (σ : Finset α) :
    σ ∈ X.level j ↔ σ ∈ X ∧ σ.card = j := by
  unfold level; simp

/-- Type of $j$-faces $\mathcal{X}(j)$ of a simplicial complex. -/
abbrev Level (X : SimplicialComplex α) (j : ℕ) : Type _ :=
  {σ : Finset α // σ ∈ X.level j}

@[simp]
lemma level_zero (X : SimplicialComplex α) : X.level 0 = {∅} := by
  ext σ
  simp only [mem_level_iff, card_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ mem_singleton.mpr h,
    fun h ↦ ⟨mem_singleton.mp h ▸ X.empty_mem, mem_singleton.mp h⟩⟩

/-- Every face of a finite simplicial complex is contained in at least one inclusion-maximal face.
-/
theorem exists_maximal_superset (X : SimplicialComplex α) {σ : Finset α} (hσ : σ ∈ X) :
    ∃ τ ∈ X, σ ⊆ τ ∧ ∀ η ∈ X, τ ⊆ η → τ = η := by
  classical
  let S := X.faces.filter (fun τ ↦ σ ⊆ τ)
  have hS_ne : S.Nonempty := ⟨σ, mem_filter.mpr ⟨hσ, Subset.rfl⟩⟩
  obtain ⟨τ, hτS, hmax⟩ := exists_max_image S Finset.card hS_ne
  obtain ⟨hτX, hστ⟩ := mem_filter.mp hτS
  refine ⟨τ, hτX, hστ, fun η hη hτη ↦ ?_⟩
  exact eq_of_subset_of_card_le hτη (hmax η (mem_filter.mpr ⟨hη, hστ.trans hτη⟩))

/-- A finite simplicial complex is pure of dimension $m$ (in the cardinality convention of
`arXiv:2610.09506`) if every inclusion-maximal face (facet) has cardinality $m$. -/
def IsPureOfDim (X : SimplicialComplex α) (m : ℕ) : Prop :=
  ∀ τ ∈ X, (∀ η ∈ X, τ ⊆ η → τ = η) → τ.card = m

lemma isPureOfDim_def (X : SimplicialComplex α) (m : ℕ) :
    X.IsPureOfDim m = ∀ τ ∈ X, (∀ η ∈ X, τ ⊆ η → τ = η) → τ.card = m := by
  unfold IsPureOfDim; rfl

/-- Characterization of purity: `X` is pure of dimension $m$ iff `X.level m` is nonempty and every
face of `X` is a subset of some $m$-face. -/
theorem isPureOfDim_iff (X : SimplicialComplex α) (m : ℕ) :
    X.IsPureOfDim m ↔
      (X.level m).Nonempty ∧ ∀ σ : Finset α, σ ∈ X ↔ ∃ τ ∈ X.level m, σ ⊆ τ := by
  rw [isPureOfDim_def]
  refine ⟨fun hpure ↦ ?_, fun ⟨_, hchar⟩ τ hτX hτmax ↦ ?_⟩
  · obtain ⟨τ₀, hτ₀X, _, hτ₀max⟩ := X.exists_maximal_superset X.empty_mem
    have hτ₀_lvl : τ₀ ∈ X.level m :=
      (X.mem_level_iff m τ₀).mpr ⟨hτ₀X, hpure τ₀ hτ₀X hτ₀max⟩
    refine ⟨⟨τ₀, hτ₀_lvl⟩, fun σ ↦ ⟨fun hσ ↦ ?_, fun ⟨τ, hτ, hsub⟩ ↦
      X.down_closed ((X.mem_level_iff m τ).mp hτ).1 hsub⟩⟩
    obtain ⟨τ, hτX, hsub, hτmax⟩ := X.exists_maximal_superset hσ
    exact ⟨τ, (X.mem_level_iff m τ).mpr ⟨hτX, hpure τ hτX hτmax⟩, hsub⟩
  · obtain ⟨η, hη, hsub⟩ := (hchar τ).mp hτX
    obtain ⟨hηX, hηcard⟩ := (X.mem_level_iff m η).mp hη
    rw [hτmax η hηX hsub, hηcard]

theorem level_nonempty_of_isPureOfDim {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j ≤ m) : (X.level j).Nonempty := by
  obtain ⟨⟨τ, hτ⟩, _⟩ := (X.isPureOfDim_iff m).mp hX
  obtain ⟨hτX, hτcard⟩ := (X.mem_level_iff m τ).mp hτ
  obtain ⟨σ, hστ, hσcard⟩ := exists_subset_card_eq (hτcard ▸ hj)
  exact ⟨σ, (X.mem_level_iff j σ).mpr ⟨X.down_closed hτX hστ, hσcard⟩⟩

theorem exists_level_superset_of_isPureOfDim {X : SimplicialComplex α} {m : ℕ}
    (hX : X.IsPureOfDim m) {σ : Finset α} (hσ : σ ∈ X) :
    ∃ τ ∈ X.level m, σ ⊆ τ :=
  (((X.isPureOfDim_iff m).mp hX).2 σ).mp hσ

/-- Every pure $d$-dimensional complex with $d \ge 2$ has at least two $1$-faces. -/
theorem nontrivial_level_one_of_isPureOfDim {X : SimplicialComplex α} {d : ℕ}
    (hX : X.IsPureOfDim d) (hd : 2 ≤ d) : Nontrivial (X.Level 1) := by
  obtain ⟨⟨τ, hτ⟩, _⟩ := (X.isPureOfDim_iff d).mp hX
  obtain ⟨hτX, hτcard⟩ := (X.mem_level_iff d τ).mp hτ
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < τ.card)
  refine ⟨⟨{u}, (X.mem_level_iff 1 {u}).mpr ⟨X.down_closed hτX (singleton_subset_iff.mpr hu),
      card_singleton u⟩⟩,
    ⟨{v}, (X.mem_level_iff 1 {v}).mpr ⟨X.down_closed hτX (singleton_subset_iff.mpr hv),
      card_singleton v⟩⟩,
    fun heq ↦ huv (singleton_injective (Subtype.ext_iff.mp heq))⟩

/-- Full simplex on a finite set `S`: all subsets of `S` form a pure `S.card`-dimensional
simplicial complex. -/
def simplexOfFinset (S : Finset α) : SimplicialComplex α where
  faces := S.powerset
  faces_nonempty := ⟨∅, empty_mem_powerset S⟩
  down_closed := fun hτ hστ ↦ mem_powerset.mpr (hστ.trans (mem_powerset.mp hτ))

theorem isPureOfDim_simplexOfFinset (S : Finset α) :
    (simplexOfFinset S).IsPureOfDim S.card := by
  rw [isPureOfDim_iff]
  have hS : S ∈ (simplexOfFinset S).level S.card := by
    rw [mem_level_iff]
    exact ⟨mem_powerset.mpr Subset.rfl, rfl⟩
  exact ⟨⟨S, hS⟩, fun σ ↦ ⟨fun hσ ↦ ⟨S, hS, mem_powerset.mp hσ⟩,
    fun ⟨_, hτ, hsub⟩ ↦ (simplexOfFinset S).down_closed
      (((simplexOfFinset S).mem_level_iff S.card _).mp hτ).1 hsub⟩⟩

end Basic

/-! ### 2. Facets and Links of Faces -/

section Links
variable {α : Type*} [DecidableEq α]

/-- The `Finset` of inclusion-maximal faces (facets) of `X`. -/
def facets (X : SimplicialComplex α) : Finset (Finset α) :=
  X.faces.filter (fun τ ↦ ∀ η ∈ X.faces, τ ⊆ η → η.card ≤ τ.card)

lemma mem_facets_iff (X : SimplicialComplex α) (τ : Finset α) :
    τ ∈ X.facets ↔ τ ∈ X ∧ ∀ η ∈ X, τ ⊆ η → τ = η := by
  unfold facets
  simp only [mem_filter, mem_faces_iff]
  refine ⟨fun ⟨hτ, hmax⟩ ↦ ⟨hτ, fun η hη hsub ↦ eq_of_subset_of_card_le hsub (hmax η hη hsub)⟩,
    fun ⟨hτ, hmax⟩ ↦ ⟨hτ, fun η hη hsub ↦ by rw [hmax η hη hsub]⟩⟩

theorem facets_eq_level_of_isPureOfDim {X : SimplicialComplex α} {m : ℕ}
    (hX : X.IsPureOfDim m) : X.facets = X.level m := by
  obtain ⟨_, hchar⟩ := (X.isPureOfDim_iff m).mp hX
  ext τ
  rw [X.mem_facets_iff, X.mem_level_iff]
  refine ⟨fun ⟨hτ, hmax⟩ ↦ ⟨hτ, (isPureOfDim_def X m ▸ hX) τ hτ hmax⟩,
    fun ⟨hτ, hcard⟩ ↦ ⟨hτ, fun η hη hsub ↦ ?_⟩⟩
  obtain ⟨ζ, hζ, hηζ⟩ := (hchar η).mp hη
  have hζcard := ((X.mem_level_iff m ζ).mp hζ).2
  exact eq_of_subset_of_card_le hsub (by linarith [card_le_card hηζ])

/-- Link $\mathcal{X}^{(\sigma)} = \{\tau \setminus \sigma : \tau \in \mathcal{X},\ \sigma \subseteq
\tau\}$ of a face $\sigma$ (defaulting to $\{\emptyset\}$ if $\sigma \notin \mathcal{X}$). -/
def link (X : SimplicialComplex α) (σ : Finset α) : SimplicialComplex α where
  faces := if σ ∈ X.faces then (X.faces.filter (fun τ ↦ σ ⊆ τ)).image (fun τ ↦ τ \ σ) else {∅}
  faces_nonempty := by
    split_ifs with hσ
    · exact ⟨∅, mem_image.mpr ⟨σ, mem_filter.mpr ⟨hσ, Subset.rfl⟩, sdiff_self⟩⟩
    · exact singleton_nonempty ∅
  down_closed := by
    intro η ρ hρ hηρ
    split_ifs at hρ ⊢ with hσ
    · obtain ⟨τ, hτf, rfl⟩ := mem_image.mp hρ
      obtain ⟨hτX, hστ⟩ := mem_filter.mp hτf
      have hdisj : Disjoint σ η := disjoint_sdiff_self_right.mono_right hηρ
      have hsub : σ ∪ η ⊆ τ := union_subset hστ (hηρ.trans sdiff_subset)
      exact mem_image.mpr ⟨σ ∪ η, mem_filter.mpr ⟨X.down_closed hτX hsub, subset_union_left⟩,
        union_sdiff_cancel_left hdisj⟩
    · exact mem_singleton.mpr (subset_empty.mp (mem_singleton.mp hρ ▸ hηρ))

lemma mem_link_iff {X : SimplicialComplex α} {σ : Finset α} (hσ : σ ∈ X) (η : Finset α) :
    η ∈ X.link σ ↔ Disjoint σ η ∧ σ ∪ η ∈ X := by
  have hσf : σ ∈ X.faces := hσ
  change η ∈ (if σ ∈ X.faces then
      (X.faces.filter (fun τ ↦ σ ⊆ τ)).image (fun τ ↦ τ \ σ) else {∅}) ↔ _
  simp only [hσf, ↓reduceIte, mem_image, mem_filter, mem_faces_iff]
  refine ⟨fun ⟨τ, ⟨hτX, hστ⟩, hEq⟩ ↦ ?_, fun ⟨hdisj, hunion⟩ ↦
    ⟨σ ∪ η, ⟨hunion, subset_union_left⟩, union_sdiff_cancel_left hdisj⟩⟩
  subst hEq
  exact ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hστ]⟩

lemma mem_link_level_iff {X : SimplicialComplex α} {σ : Finset α} (hσ : σ ∈ X)
    (j : ℕ) (η : Finset α) :
    η ∈ (X.link σ).level j ↔ Disjoint σ η ∧ σ ∪ η ∈ X ∧ η.card = j := by
  rw [mem_level_iff, mem_link_iff hσ, and_assoc]

@[simp]
theorem link_empty (X : SimplicialComplex α) : X.link ∅ = X := by
  ext η; simp only [mem_faces_iff]; rw [mem_link_iff X.empty_mem]; simp

/-- Iterated link identity $(\mathcal{X}^{(\sigma)})^{(\rho)} = \mathcal{X}^{(\sigma \cup \rho)}$
for $\sigma \in \mathcal{X}$ and $\rho \in \mathcal{X}^{(\sigma)}$. -/
theorem link_link {X : SimplicialComplex α} {σ ρ : Finset α}
    (hσ : σ ∈ X) (hρ : ρ ∈ X.link σ) :
    (X.link σ).link ρ = X.link (σ ∪ ρ) := by
  obtain ⟨hdisj_σρ, hσρ⟩ := (mem_link_iff hσ ρ).mp hρ
  ext η
  simp only [mem_faces_iff]
  rw [mem_link_iff hρ, mem_link_iff hσ, mem_link_iff hσρ]
  refine ⟨fun ⟨hd_ρη, hd_σ_ρη, hmem⟩ ↦ ?_, fun ⟨hd_σρ_η, hmem⟩ ↦ ?_⟩
  · rw [disjoint_union_right] at hd_σ_ρη
    rw [disjoint_union_left, union_assoc]
    exact ⟨⟨hd_σ_ρη.2, hd_ρη⟩, hmem⟩
  · rw [disjoint_union_left] at hd_σρ_η
    rw [disjoint_union_right, ← union_assoc]
    exact ⟨hd_σρ_η.2, ⟨hdisj_σρ, hd_σρ_η.1⟩, hmem⟩

/-- If `X` is pure of dimension $m$ and $\sigma \in \mathcal{X}(j)$ with $j \le m$, then
$\mathcal{X}^{(\sigma)}$ is pure of dimension $m - j$. -/
theorem isPureOfDim_link {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) {σ : Finset α} (hσ : σ ∈ X.level j) (hj : j ≤ m) :
    (X.link σ).IsPureOfDim (m - j) := by
  have _ := hj
  obtain ⟨hσX, hσcard⟩ := (X.mem_level_iff j σ).mp hσ
  rw [isPureOfDim_iff]
  obtain ⟨τ₀, hτ₀, hστ₀⟩ := X.exists_level_superset_of_isPureOfDim hX hσX
  have hτ₀_sdiff : τ₀ \ σ ∈ (X.link σ).level (m - j) := by
    rw [mem_link_level_iff hσX]
    refine ⟨disjoint_sdiff_self_right, ?_, ?_⟩
    · rw [union_sdiff_of_subset hστ₀]; exact ((X.mem_level_iff m τ₀).mp hτ₀).1
    · rw [card_sdiff_of_subset hστ₀, ((X.mem_level_iff m τ₀).mp hτ₀).2, hσcard]
  refine ⟨⟨τ₀ \ σ, hτ₀_sdiff⟩, fun η ↦ ⟨fun hη ↦ ?_, fun ⟨ζ, hζ, hsub⟩ ↦
    (X.link σ).down_closed (((X.link σ).mem_level_iff _ ζ).mp hζ).1 hsub⟩⟩
  obtain ⟨hdisj, hunion⟩ := (mem_link_iff hσX η).mp hη
  obtain ⟨τ, hτ, hsub⟩ := X.exists_level_superset_of_isPureOfDim hX hunion
  refine ⟨τ \ σ, ?_, subset_sdiff.mpr ⟨subset_union_right.trans hsub, hdisj.symm⟩⟩
  rw [mem_link_level_iff hσX]
  have hστ : σ ⊆ τ := subset_union_left.trans hsub
  refine ⟨disjoint_sdiff_self_right, ?_, ?_⟩
  · rw [union_sdiff_of_subset hστ]; exact ((X.mem_level_iff m τ).mp hτ).1
  · rw [card_sdiff_of_subset hστ, ((X.mem_level_iff m τ).mp hτ).2, hσcard]

/-- Bijection between $\{ \tau \in \mathcal{X}(m) : \sigma \subseteq \tau \}$ and
$\mathcal{X}^{(\sigma)}(m - j)$ for $\sigma \in \mathcal{X}(j)$. -/
theorem card_filter_superset_eq_card_link_level {X : SimplicialComplex α} {m j : ℕ}
    {σ : Finset α} (hσ : σ ∈ X.level j) (hj : j ≤ m) :
    ((X.level m).filter (fun τ ↦ σ ⊆ τ)).card = ((X.link σ).level (m - j)).card := by
  obtain ⟨hσX, hσcard⟩ := (X.mem_level_iff j σ).mp hσ
  refine card_bij (fun τ _ ↦ τ \ σ) ?_ ?_ ?_
  · intro τ hτ
    obtain ⟨hτl, hστ⟩ := mem_filter.mp hτ
    obtain ⟨hτX, hτcard⟩ := (X.mem_level_iff m τ).mp hτl
    rw [mem_link_level_iff hσX]
    exact ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hστ],
      by rw [card_sdiff_of_subset hστ, hτcard, hσcard]⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    rw [← union_sdiff_of_subset (mem_filter.mp hτ₁).2, heq,
      union_sdiff_of_subset (mem_filter.mp hτ₂).2]
  · intro η hη
    obtain ⟨hdisj, hunion, hηcard⟩ := (mem_link_level_iff hσX (m - j) η).mp hη
    refine ⟨σ ∪ η, mem_filter.mpr ⟨(X.mem_level_iff m (σ ∪ η)).mpr ⟨hunion, ?_⟩,
      subset_union_left⟩, union_sdiff_cancel_left hdisj⟩
    rw [card_union_of_disjoint hdisj, hσcard, hηcard, Nat.add_sub_of_le hj]

end Links

/-! ### 3. Induced Face Distributions, Up/Down Operators, and Adjointness -/

section InducedMeasures
variable {α : Type*} [DecidableEq α]

/-- Induced probability distribution $\pi_j$ on $\mathcal{X}(j)$, defined recursively from the
uniform distribution $\pi_m$ on $\mathcal{X}(m)$ via
$\pi_j(\sigma) = \frac{1}{j+1} \sum_{\tau \in \mathcal{X}(j+1), \sigma \subseteq \tau}
\pi_{j+1}(\tau)$. -/
noncomputable def faceProb (X : SimplicialComplex α) (m j : ℕ) : X.Level j → ℝ :=
  if _ : m ≤ j then
    fun _ ↦ 1 / ((X.level m).card : ℝ)
  else
    fun σ ↦ (1 / (j + 1 : ℝ)) *
      ∑ τ : X.Level (j + 1), if σ.1 ⊆ τ.1 then X.faceProb m (j + 1) τ else 0
termination_by m - j

theorem faceProb_top (X : SimplicialComplex α) (m : ℕ) (τ : X.Level m) :
    X.faceProb m m τ = 1 / ((X.level m).card : ℝ) := by
  rw [faceProb]; simp

theorem faceProb_step (X : SimplicialComplex α) {m j : ℕ} (hj : j < m) (σ : X.Level j) :
    X.faceProb m j σ = (1 / (j + 1 : ℝ)) *
      ∑ τ : X.Level (j + 1), if σ.1 ⊆ τ.1 then X.faceProb m (j + 1) τ else 0 := by
  rw [faceProb]; simp [not_le.mpr hj]

private lemma card_intermediate_succ {X : SimplicialComplex α} {m j : ℕ}
    {σ τ : Finset α} (hσ : σ ∈ X.level j) (hτ : τ ∈ X.level m) (hστ : σ ⊆ τ) :
    ((univ : Finset (X.Level (j + 1))).filter (fun η ↦ σ ⊆ η.1 ∧ η.1 ⊆ τ)).card = m - j := by
  obtain ⟨_, hσcard⟩ := (X.mem_level_iff j σ).mp hσ
  obtain ⟨hτX, hτcard⟩ := (X.mem_level_iff m τ).mp hτ
  have hbij : ((univ : Finset (X.Level (j + 1))).filter (fun η ↦ σ ⊆ η.1 ∧ η.1 ⊆ τ)).card =
      (τ \ σ).card := by
    refine (card_bij (fun (v : α) (hv : v ∈ τ \ σ) ↦
        (⟨insert v σ, (X.mem_level_iff (j + 1) (insert v σ)).mpr
          ⟨X.down_closed hτX (insert_subset (mem_sdiff.mp hv).1 hστ),
           by rw [card_insert_of_notMem (mem_sdiff.mp hv).2, hσcard]⟩⟩ : X.Level (j + 1)))
      ?_ ?_ ?_).symm
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, subset_insert v σ,
        insert_subset (mem_sdiff.mp hv).1 hστ⟩
    · intro u hu v _ heq
      have hval : insert u σ = insert v σ := Subtype.ext_iff.mp heq
      have hmem : u ∈ insert v σ := hval ▸ mem_insert_self u σ
      exact (mem_insert.mp hmem).resolve_right (mem_sdiff.mp hu).2
    · intro η hη
      obtain ⟨_, hση, hητ⟩ := mem_filter.mp hη
      have hηcard := ((X.mem_level_iff (j + 1) η.1).mp η.2).2
      have hdiff1 : (η.1 \ σ).card = 1 := by
        rw [card_sdiff_of_subset hση, hηcard, hσcard]; omega
      obtain ⟨v, hv⟩ := card_eq_one.mp hdiff1
      have hv_in : v ∈ τ \ σ :=
        sdiff_subset_sdiff hητ Subset.rfl (hv ▸ mem_singleton_self v)
      refine ⟨v, hv_in, Subtype.ext ?_⟩
      calc insert v σ = {v} ∪ σ := (singleton_union v σ).symm
        _ = (η.1 \ σ) ∪ σ := by rw [← hv]
        _ = η.1 := sdiff_union_of_subset hση
  rw [hbij, card_sdiff_of_subset hστ, hτcard, hσcard]

/-- Closed-form facet-counting formula for $\pi_j(\sigma)$ on a pure $m$-dimensional complex:
$$\pi_j(\sigma) = \frac{|\mathcal{X}^{(\sigma)}(m - j)|}{\binom{m}{j} |\mathcal{X}(m)|}.$$ -/
theorem faceProb_eq_card_link_div {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j ≤ m) (σ : X.Level j) :
    X.faceProb m j σ =
      (((X.link σ.1).level (m - j)).card : ℝ) /
        ((Nat.choose m j : ℝ) * ((X.level m).card : ℝ)) := by
  have _ := hX
  suffices ∀ (d k : ℕ), m - k = d → k ≤ m → ∀ τ : X.Level k,
      X.faceProb m k τ =
        (((X.link τ.1).level (m - k)).card : ℝ) /
          ((Nat.choose m k : ℝ) * ((X.level m).card : ℝ)) from
    this (m - j) j rfl hj σ
  intro d
  induction d with
  | zero =>
    intro k hk0 hkm τ
    have hkm_eq : k = m := by omega
    subst hkm_eq
    simp [faceProb_top]
  | succ d ih =>
    intro k hkd hkm τ
    have hlt : k < m := by omega
    have hk1_sub : m - (k + 1) = d := by omega
    have hk1_le : k + 1 ≤ m := by omega
    rw [X.faceProb_step hlt τ]
    have heq_sum :
        (∑ η : X.Level (k + 1), if τ.1 ⊆ η.1 then X.faceProb m (k + 1) η else 0) =
          (∑ η : X.Level (k + 1),
            if τ.1 ⊆ η.1 then (((X.level m).filter (fun ζ ↦ η.1 ⊆ ζ)).card : ℝ) else 0) /
            ((Nat.choose m (k + 1) : ℝ) * ((X.level m).card : ℝ)) := by
      rw [sum_div]
      refine sum_congr rfl fun η _ ↦ ?_
      split_ifs with hsub
      · rw [ih (k + 1) hk1_sub hk1_le η, ← card_filter_superset_eq_card_link_level η.2 hk1_le]
      · simp
    rw [heq_sum]
    have hcount :
        (∑ η : X.Level (k + 1),
          if τ.1 ⊆ η.1 then (((X.level m).filter (fun ζ ↦ η.1 ⊆ ζ)).card : ℝ) else 0) =
          ((m - k : ℕ) : ℝ) * (((X.level m).filter (fun ζ ↦ τ.1 ⊆ ζ)).card : ℝ) := by
      have hcast :
          (∑ η : X.Level (k + 1),
            if τ.1 ⊆ η.1 then (((X.level m).filter (fun ζ ↦ η.1 ⊆ ζ)).card : ℝ) else 0) =
            ((∑ η : X.Level (k + 1),
              ∑ ζ ∈ X.level m, if τ.1 ⊆ η.1 ∧ η.1 ⊆ ζ then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        push_cast
        refine sum_congr rfl fun η _ ↦ ?_
        by_cases hτη : τ.1 ⊆ η.1
        · simp only [hτη, true_and, ↓reduceIte]
          rw [card_filter]; push_cast; rfl
        · simp [hτη]
      rw [hcast, sum_comm]
      have hinner :
          (∑ ζ ∈ X.level m, ∑ η : X.Level (k + 1),
            if τ.1 ⊆ η.1 ∧ η.1 ⊆ ζ then (1 : ℕ) else 0) =
            ∑ ζ ∈ (X.level m).filter (fun ζ ↦ τ.1 ⊆ ζ), (m - k) := by
        rw [sum_filter]
        refine sum_congr rfl fun ζ hζ ↦ ?_
        by_cases hτζ : τ.1 ⊆ ζ
        · simp only [hτζ, ↓reduceIte]
          rw [← card_filter, card_intermediate_succ τ.2 hζ hτζ]
        · simp only [hτζ, ↓reduceIte]
          exact sum_eq_zero fun η _ ↦ by
            split_ifs with h1
            · exact absurd (h1.1.trans h1.2) hτζ
            · rfl
      rw [hinner, sum_const, smul_eq_mul, mul_comm]
      push_cast; rfl
    rw [hcount, card_filter_superset_eq_card_link_level τ.2 hkm]
    have hbinom_nat : (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
      linarith [Nat.choose_succ_right_eq m k]
    have hbinom : ((k : ℝ) + 1) * (Nat.choose m (k + 1) : ℝ) =
        ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hbinom_nat
    have hch_ne : (Nat.choose m (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk1_le).ne'
    have hch_k_ne : (Nat.choose m k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have htop_pos : 0 < (X.level m).card :=
      card_pos.mpr (level_nonempty_of_isPureOfDim hX le_rfl)
    have htop_ne : ((X.level m).card : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hch_ne, hch_k_ne, htop_ne, hk1_ne]
    nlinarith

/-- Strict positivity of $\pi_j(\sigma)$ for every $j$-face of a pure $m$-dimensional complex. -/
theorem faceProb_pos {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j ≤ m) (σ : X.Level j) :
    0 < X.faceProb m j σ := by
  rw [X.faceProb_eq_card_link_div hX hj σ]
  have hlink_pos : 0 < ((X.link σ.1).level (m - j)).card :=
    card_pos.mpr (level_nonempty_of_isPureOfDim (X.isPureOfDim_link hX σ.2 hj) le_rfl)
  have htop_pos : 0 < (X.level m).card := card_pos.mpr (level_nonempty_of_isPureOfDim hX le_rfl)
  have hchoose_pos : 0 < Nat.choose m j := Nat.choose_pos hj
  positivity

/-- For every $0 \le j \le m$, $\pi_j$ is a probability distribution on $\mathcal{X}(j)$. -/
theorem isProbDist_faceProb {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j ≤ m) :
    IsProbDist (X.faceProb m j) := by
  refine ⟨fun σ ↦ (X.faceProb_pos hX hj σ).le, ?_⟩
  have hrewrite :
      (∑ σ : X.Level j, X.faceProb m j σ) =
        (∑ σ : X.Level j, (((X.level m).filter (fun τ ↦ σ.1 ⊆ τ)).card : ℝ)) /
          ((Nat.choose m j : ℝ) * ((X.level m).card : ℝ)) := by
    rw [sum_div]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [X.faceProb_eq_card_link_div hX hj σ, card_filter_superset_eq_card_link_level σ.2 hj]
  rw [hrewrite]
  have hdouble :
      (∑ σ : X.Level j, ((X.level m).filter (fun τ ↦ σ.1 ⊆ τ)).card) =
        Nat.choose m j * (X.level m).card := by
    calc (∑ σ : X.Level j, ((X.level m).filter (fun τ ↦ σ.1 ⊆ τ)).card)
        = ∑ σ : X.Level j, ∑ τ ∈ X.level m, if σ.1 ⊆ τ then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ τ ∈ X.level m, ∑ σ : X.Level j, if σ.1 ⊆ τ then 1 else 0 := sum_comm
      _ = ∑ τ ∈ X.level m, Nat.choose m j := by
          refine sum_congr rfl fun τ hτ ↦ ?_
          obtain ⟨hτX, hτcard⟩ := (X.mem_level_iff m τ).mp hτ
          rw [← card_filter]
          have hbij : ((univ : Finset (X.Level j)).filter (fun σ ↦ σ.1 ⊆ τ)).card =
              (powersetCard j τ).card := by
            refine card_bij (fun σ _ ↦ σ.1) ?_ ?_ ?_
            · intro σ hσ
              exact mem_powersetCard.mpr ⟨(mem_filter.mp hσ).2,
                ((X.mem_level_iff j σ.1).mp σ.2).2⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro η hη
              obtain ⟨hητ, hηcard⟩ := mem_powersetCard.mp hη
              exact ⟨⟨η, (X.mem_level_iff j η).mpr ⟨X.down_closed hτX hητ, hηcard⟩⟩,
                mem_filter.mpr ⟨mem_univ _, hητ⟩, rfl⟩
          rw [hbij, card_powersetCard, hτcard]
      _ = Nat.choose m j * (X.level m).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdouble_real :
      (∑ σ : X.Level j, (((X.level m).filter (fun τ ↦ σ.1 ⊆ τ)).card : ℝ)) =
        (Nat.choose m j : ℝ) * ((X.level m).card : ℝ) := by exact_mod_cast hdouble
  have htop_pos : 0 < (X.level m).card := card_pos.mpr (level_nonempty_of_isPureOfDim hX le_rfl)
  have hchoose_pos : 0 < Nat.choose m j := Nat.choose_pos hj
  rw [hdouble_real, div_self (by positivity)]

/-- Sum of $\pi_m(\tau)$ over facets containing $\sigma \in \mathcal{X}(j)$ equals
$\binom{m}{j} \pi_j(\sigma)$. -/
theorem sum_faceProb_top_superset {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) (hj : j ≤ m) (σ : X.Level j) :
    (∑ τ : X.Level m, if σ.1 ⊆ τ.1 then X.faceProb m m τ else 0) =
      (Nat.choose m j : ℝ) * X.faceProb m j σ := by
  have htop_pos : 0 < (X.level m).card := card_pos.mpr (level_nonempty_of_isPureOfDim hX le_rfl)
  have hchoose_pos : 0 < Nat.choose m j := Nat.choose_pos hj
  have hcard :
      ((univ.filter (fun τ : X.Level m ↦ σ.1 ⊆ τ.1)).card : ℝ) =
        (((X.link σ.1).level (m - j)).card : ℝ) := by
    rw [← card_filter_superset_eq_card_link_level σ.2 hj]
    congr 1
    refine card_bij (fun τ _ ↦ τ.1) ?_ ?_ ?_
    · intro τ hτ; exact mem_filter.mpr ⟨τ.2, (mem_filter.mp hτ).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro τ hτ; exact ⟨⟨τ, (mem_filter.mp hτ).1⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2⟩, rfl⟩
  calc (∑ τ : X.Level m, if σ.1 ⊆ τ.1 then X.faceProb m m τ else 0)
      = ∑ τ ∈ univ.filter (fun τ : X.Level m ↦ σ.1 ⊆ τ.1), (1 / ((X.level m).card : ℝ)) := by
        rw [← sum_filter]; exact sum_congr rfl fun τ _ ↦ X.faceProb_top m τ
    _ = (((X.link σ.1).level (m - j)).card : ℝ) / ((X.level m).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, hcard]; ring
    _ = (Nat.choose m j : ℝ) * X.faceProb m j σ := by
        rw [X.faceProb_eq_card_link_div hX hj σ]
        have hch_ne : (Nat.choose m j : ℝ) ≠ 0 := by positivity
        have htop_ne : ((X.level m).card : ℝ) ≠ 0 := by positivity
        field_simp [hch_ne, htop_ne]

/-- Down operator $\mathbf{D}_j : \ell^2(\mathcal{X}(j), \pi_j) \to
\ell^2(\mathcal{X}(j-1), \pi_{j-1})$ defined by
$(\mathbf{D}_j f)(\sigma) = \frac{1}{j} \sum_{\tau \in \mathcal{X}(j), \sigma \subseteq \tau}
\frac{\pi_j(\tau)}{\pi_{j-1}(\sigma)} f(\tau)$. -/
noncomputable def downOp (X : SimplicialComplex α) (m j : ℕ)
    (f : X.Level j → ℝ) : X.Level (j - 1) → ℝ :=
  fun σ ↦ (1 / (j : ℝ)) *
    ∑ τ : X.Level j,
      if σ.1 ⊆ τ.1 then (X.faceProb m j τ / X.faceProb m (j - 1) σ) * f τ else 0

lemma downOp_apply (X : SimplicialComplex α) (m j : ℕ)
    (f : X.Level j → ℝ) (σ : X.Level (j - 1)) :
    X.downOp m j f σ = (1 / (j : ℝ)) *
      ∑ τ : X.Level j,
        if σ.1 ⊆ τ.1 then (X.faceProb m j τ / X.faceProb m (j - 1) σ) * f τ else 0 := by
  unfold downOp; rfl

/-- Up operator $\mathbf{U}_j : \ell^2(\mathcal{X}(j), \pi_j) \to
\ell^2(\mathcal{X}(j+1), \pi_{j+1})$ defined by
$(\mathbf{U}_j f)(\sigma) = \frac{1}{j+1} \sum_{\tau \in \mathcal{X}(j), \tau \subseteq \sigma}
f(\tau)$. -/
noncomputable def upOp (X : SimplicialComplex α) (j : ℕ)
    (f : X.Level j → ℝ) : X.Level (j + 1) → ℝ :=
  fun σ ↦ (1 / (j + 1 : ℝ)) *
    ∑ τ : X.Level j, if τ.1 ⊆ σ.1 then f τ else 0

lemma upOp_apply (X : SimplicialComplex α) (j : ℕ)
    (f : X.Level j → ℝ) (σ : X.Level (j + 1)) :
    X.upOp j f σ = (1 / (j + 1 : ℝ)) *
      ∑ τ : X.Level j, if τ.1 ⊆ σ.1 then f τ else 0 := by
  unfold upOp; rfl

end InducedMeasures

end SimplicialComplex

/-- Adjointness of $\mathbf{U}_j$ and $\mathbf{D}_{j+1}$ with respect to $\langle \cdot, \cdot
\rangle_{\pi_j}$ and $\langle \cdot, \cdot \rangle_{\pi_{j+1}}$ on a pure $m$-dimensional complex:
$$\langle \mathbf{U}_j f, g \rangle_{\pi_{j+1}} = \langle f, \mathbf{D}_{j+1} g \rangle_{\pi_j}.$$
-/
theorem up_down_adjoint {α : Type*} [DecidableEq α]
    {X : SimplicialComplex α} {m j : ℕ} (hX : X.IsPureOfDim m) (hj : j < m)
    (f : X.Level j → ℝ) (g : X.Level (j + 1) → ℝ) :
    l2Inner (X.faceProb m (j + 1)) (X.upOp j f) g =
      l2Inner (X.faceProb m j) f (X.downOp m (j + 1) g) := by
  rw [l2Inner_def, l2Inner_def]
  calc ∑ τ : X.Level (j + 1), X.faceProb m (j + 1) τ * (X.upOp j f τ * g τ)
      = ∑ τ : X.Level (j + 1), ∑ σ : X.Level j,
          if σ.1 ⊆ τ.1 then
            (1 / (j + 1 : ℝ)) * X.faceProb m (j + 1) τ * f σ * g τ
          else 0 := by
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [X.upOp_apply]
        have heq : X.faceProb m (j + 1) τ *
            (((1 / (j + 1 : ℝ)) * ∑ σ : X.Level j, if σ.1 ⊆ τ.1 then f σ else 0) * g τ) =
            ((1 / (j + 1 : ℝ)) * X.faceProb m (j + 1) τ * g τ) *
              ∑ σ : X.Level j, if σ.1 ⊆ τ.1 then f σ else 0 := by ring
        rw [heq, mul_sum]
        refine sum_congr rfl fun σ _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ σ : X.Level j, ∑ τ : X.Level (j + 1),
          if σ.1 ⊆ τ.1 then
            (1 / (j + 1 : ℝ)) * X.faceProb m (j + 1) τ * f σ * g τ
          else 0 := sum_comm
    _ = ∑ σ : X.Level j, X.faceProb m j σ * (f σ * X.downOp m (j + 1) g σ) := by
        refine sum_congr rfl fun σ _ ↦ ?_
        have hπ_pos : X.faceProb m j σ ≠ 0 := (X.faceProb_pos hX hj.le σ).ne'
        have hfp : X.faceProb m (j + 1 - 1) σ = X.faceProb m j σ := rfl
        rw [X.downOp_apply m (j + 1) g σ, hfp]
        simp only [Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc (f σ), mul_sum, mul_sum]
        refine sum_congr rfl fun τ _ ↦ ?_
        split_ifs
        · field_simp [hπ_pos]
        · simp

/-! ### 4. Down-$k$-Up-$k$ Walks and Link Walks -/

namespace SimplicialComplex

section Walks
variable {α : Type*} [DecidableEq α]

/-- Iterated up operator $\mathbf{U}_{r+k-1} \cdots \mathbf{U}_r :
\ell^2(\mathcal{X}(r)) \to \ell^2(\mathcal{X}(r + k))$. -/
noncomputable def iteratedUp (X : SimplicialComplex α) (r : ℕ) :
    (k : ℕ) → (X.Level r → ℝ) → (X.Level (r + k) → ℝ)
  | 0, f => f
  | k + 1, f => X.upOp (r + k) (X.iteratedUp r k f)

/-- Iterated down operator $\mathbf{D}_{m-k+1} \cdots \mathbf{D}_m :
\ell^2(\mathcal{X}(m)) \to \ell^2(\mathcal{X}(m - k))$. -/
noncomputable def iteratedDown (X : SimplicialComplex α) (m : ℕ) :
    (k : ℕ) → (X.Level m → ℝ) → (X.Level (m - k) → ℝ)
  | 0, f => f
  | k + 1, f => fun σ ↦
      X.downOp m (m - k) (X.iteratedDown m k f)
        ⟨σ.1, by have h := σ.2; rwa [Nat.sub_sub m k 1]⟩

/-- Closed-form subset average for the iterated up operator:
$(\mathbf{U}_{r+k-1}\cdots\mathbf{U}_r h)(\eta) = \frac{1}{\binom{r+k}{r}}
\sum_{\rho \in \mathcal{X}(r), \rho \subseteq \eta} h(\rho)$. -/
theorem iteratedUp_apply (X : SimplicialComplex α) (r k : ℕ)
    (h : X.Level r → ℝ) (η : X.Level (r + k)) :
    X.iteratedUp r k h η = (1 / (Nat.choose (r + k) r : ℝ)) *
      ∑ ρ : X.Level r, if ρ.1 ⊆ η.1 then h ρ else 0 := by
  induction k with
  | zero =>
    simp only [iteratedUp, Nat.add_zero, Nat.choose_self, Nat.cast_one, div_one, one_mul]
    refine Eq.trans ?_ (Fintype.sum_eq_single (η : X.Level r) fun ρ hne ↦ ?_).symm
    · simp
    · split_ifs with hsub
      · exfalso; apply hne; apply Subtype.ext
        exact eq_of_subset_of_card_le hsub
          (by rw [((X.mem_level_iff r ρ.1).mp ρ.2).2, ((X.mem_level_iff r η.1).mp η.2).2])
      · rfl
  | succ k ih =>
    simp only [iteratedUp, upOp_apply]
    have hexp :
        (∑ τ : X.Level (r + k), if τ.1 ⊆ η.1 then X.iteratedUp r k h τ else 0) =
          (1 / (Nat.choose (r + k) r : ℝ)) *
            ∑ ρ : X.Level r,
              h ρ * ((univ.filter (fun τ : X.Level (r + k) ↦ ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ η.1)).card : ℝ) := by
      calc (∑ τ : X.Level (r + k), if τ.1 ⊆ η.1 then X.iteratedUp r k h τ else 0)
          = ∑ τ : X.Level (r + k), ∑ ρ : X.Level r,
              if ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ η.1 then (1 / (Nat.choose (r + k) r : ℝ)) * h ρ else 0 := by
            refine sum_congr rfl fun τ _ ↦ ?_
            by_cases hτη : τ.1 ⊆ η.1
            · simp only [hτη, and_true, ↓reduceIte, ih τ, mul_sum]
              exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
            · simp [hτη]
        _ = (1 / (Nat.choose (r + k) r : ℝ)) *
              ∑ ρ : X.Level r,
                h ρ * ((univ.filter (fun τ : X.Level (r + k) ↦
                  ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ η.1)).card : ℝ) := by
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun ρ _ ↦ ?_
            rw [card_filter, Nat.cast_sum, mul_sum, mul_sum]
            refine sum_congr rfl fun τ _ ↦ ?_
            split_ifs <;> ring
    rw [hexp, ← mul_assoc]
    have hcount :
        (∑ ρ : X.Level r,
          h ρ * ((univ.filter (fun τ : X.Level (r + k) ↦ ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ η.1)).card : ℝ)) =
          ((k + 1 : ℕ) : ℝ) * ∑ ρ : X.Level r, if ρ.1 ⊆ η.1 then h ρ else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun ρ _ ↦ ?_
      by_cases hρη : ρ.1 ⊆ η.1
      · simp only [hρη, ↓reduceIte]
        obtain ⟨hηX, hηcard⟩ := (X.mem_level_iff (r + (k + 1)) η.1).mp η.2
        obtain ⟨_, hρcard⟩ := (X.mem_level_iff r ρ.1).mp ρ.2
        have hbij : (univ.filter (fun τ : X.Level (r + k) ↦ ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ η.1)).card =
            (η.1 \ ρ.1).card := by
          refine (card_bij (fun (v : α) (hv : v ∈ η.1 \ ρ.1) ↦
              (⟨η.1.erase v, (X.mem_level_iff (r + k) (η.1.erase v)).mpr
                ⟨X.down_closed hηX (erase_subset v η.1),
                 by rw [card_erase_of_mem (mem_sdiff.mp hv).1, hηcard]; omega⟩⟩ :
                X.Level (r + k)))
            ?_ ?_ ?_).symm
          · intro v hv
            exact mem_filter.mpr ⟨mem_univ _,
              subset_erase.mpr ⟨hρη, (mem_sdiff.mp hv).2⟩, erase_subset v η.1⟩
          · intro u hu v _ heq
            by_contra huv
            have hval : η.1.erase u = η.1.erase v := Subtype.ext_iff.mp heq
            have hu_in : u ∈ η.1.erase v := mem_erase.mpr ⟨huv, (mem_sdiff.mp hu).1⟩
            rw [← hval] at hu_in
            exact (mem_erase.mp hu_in).1 rfl
          · intro τ hτ
            obtain ⟨_, hρτ, hτη⟩ := mem_filter.mp hτ
            have hτcard := ((X.mem_level_iff (r + k) τ.1).mp τ.2).2
            have hdiff1 : (η.1 \ τ.1).card = 1 := by
              rw [card_sdiff_of_subset hτη, hηcard, hτcard]; omega
            obtain ⟨v, hv⟩ := card_eq_one.mp hdiff1
            have hvη : v ∈ η.1 \ τ.1 := hv ▸ mem_singleton_self v
            have hv_sdiff : v ∈ η.1 \ ρ.1 :=
              mem_sdiff.mpr ⟨(mem_sdiff.mp hvη).1, fun hvρ ↦ (mem_sdiff.mp hvη).2 (hρτ hvρ)⟩
            refine ⟨v, hv_sdiff, Subtype.ext ?_⟩
            ext x; simp only [mem_erase]
            refine ⟨fun ⟨hxv, hxη⟩ ↦ ?_, fun hxτ ↦
              ⟨fun hxv ↦ (mem_sdiff.mp (hxv ▸ hvη)).2 hxτ, hτη hxτ⟩⟩
            by_contra hxτ
            exact hxv (mem_singleton.mp (hv ▸ mem_sdiff.mpr ⟨hxη, hxτ⟩))
        rw [hbij, card_sdiff_of_subset hρη, hηcard, hρcard]
        have hsub : r + (k + 1) - r = k + 1 := by omega
        rw [hsub, mul_comm]
      · simp only [hρη, ↓reduceIte, mul_zero]
        have hemp : univ.filter (fun τ : X.Level (r + k) ↦ ρ.1 ⊆ τ.1 ∧ τ.1 ⊆ η.1) = ∅ := by
          ext τ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          exact fun ⟨h1, h2⟩ ↦ hρη (h1.trans h2)
        rw [hemp, card_empty, Nat.cast_zero, mul_zero]
    rw [hcount, ← mul_assoc]
    congr 1
    have hbinom_nat : (r + k + 1) * Nat.choose (r + k) r =
        (k + 1) * Nat.choose (r + (k + 1)) r := by
      have hsym1 : Nat.choose (r + k) r = Nat.choose (r + k) k := Nat.choose_symm_add
      have hsym2 : Nat.choose (r + (k + 1)) r = Nat.choose (r + k + 1) (k + 1) := by
        have ha : r + (k + 1) = r + k + 1 := by omega
        rw [← ha]
        exact Nat.choose_symm_add
      rw [hsym1, hsym2]
      linarith [Nat.add_one_mul_choose_eq (r + k) k]
    have hbinom : ((r + k : ℝ) + 1) * (Nat.choose (r + k) r : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (r + (k + 1)) r : ℝ) := by exact_mod_cast hbinom_nat
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrk1 : (r + k : ℝ) + 1 ≠ 0 := by positivity
    have hch1 : (Nat.choose (r + k) r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right r k)).ne'
    have hch2 : (Nat.choose (r + (k + 1)) r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right r (k + 1))).ne'
    rw [Nat.cast_add]
    field_simp [hk1, hrk1, hch1, hch2]
    linarith

/-- Closed-form completion average for the iterated down operator on a pure $m$-dimensional
complex:
$(\mathbf{D}_{m-k+1}\cdots\mathbf{D}_m f)(\sigma) =
\frac{1}{|\mathcal{X}^{(\sigma)}(k)|} \sum_{\tau \in \mathcal{X}(m), \sigma \subseteq \tau}
f(\tau)$.
-/
theorem iteratedDown_apply {X : SimplicialComplex α} {m k : ℕ}
    (hX : X.IsPureOfDim m) (hk : k ≤ m)
    (f : X.Level m → ℝ) (σ : X.Level (m - k)) :
    X.iteratedDown m k f σ = (1 / (((X.link σ.1).level k).card : ℝ)) *
      ∑ τ : X.Level m, if σ.1 ⊆ τ.1 then f τ else 0 := by
  induction k with
  | zero =>
    simp only [iteratedDown, Nat.sub_zero, level_zero, card_singleton, Nat.cast_one,
      div_one, one_mul]
    refine Eq.trans ?_ (Fintype.sum_eq_single (σ : X.Level m) fun τ hne ↦ ?_).symm
    · simp
    · split_ifs with hsub
      · exfalso; apply hne; apply Subtype.ext
        exact (eq_of_subset_of_card_le hsub
          (by rw [((X.mem_level_iff m τ.1).mp τ.2).2,
                ((X.mem_level_iff m σ.1).mp σ.2).2])).symm
      · rfl
  | succ k ih =>
    have hk_le : k ≤ m := by omega
    set j := m - k
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ m := Nat.sub_le m k
    let σ' : X.Level (j - 1) := ⟨σ.1, by have h := σ.2; rwa [Nat.sub_sub m k 1]⟩
    change X.downOp m j (X.iteratedDown m k f) σ' = _
    rw [X.downOp_apply]
    have htop_pos : 0 < (X.level m).card := card_pos.mpr (level_nonempty_of_isPureOfDim hX le_rfl)
    have hlink_σ : 0 < ((X.link σ.1).level (k + 1)).card := by
      have hmk : m - (m - (k + 1)) = k + 1 := by omega
      have hce := congrArg (fun n ↦ ((X.link σ.1).level n).card) hmk
      rw [← hce]
      exact card_pos.mpr (level_nonempty_of_isPureOfDim
        (X.isPureOfDim_link hX σ.2 (by omega)) le_rfl)
    have hπσ : X.faceProb m (j - 1) σ' =
        (((X.link σ.1).level (k + 1)).card : ℝ) /
          ((Nat.choose m (j - 1) : ℝ) * ((X.level m).card : ℝ)) := by
      rw [X.faceProb_eq_card_link_div hX (by omega : j - 1 ≤ m) σ']
      have hsub : m - (j - 1) = k + 1 := by omega
      have hce := congrArg (fun n ↦ (((X.link σ.1).level n).card : ℝ)) hsub
      exact congrArg (· / ((Nat.choose m (j - 1) : ℝ) * ((X.level m).card : ℝ))) hce
    have hterm :
        (∑ η : X.Level j,
          if σ'.1 ⊆ η.1 then
            (X.faceProb m j η / X.faceProb m (j - 1) σ') * X.iteratedDown m k f η
          else 0) =
          ((Nat.choose m (j - 1) : ℝ) /
            ((Nat.choose m j : ℝ) * (((X.link σ.1).level (k + 1)).card : ℝ))) *
            ∑ η : X.Level j, ∑ τ : X.Level m,
              if σ.1 ⊆ η.1 ∧ η.1 ⊆ τ.1 then f τ else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun η _ ↦ ?_
      by_cases hση : σ.1 ⊆ η.1
      · change (if σ.1 ⊆ η.1 then _ else 0) = _
        simp only [hση, true_and, ↓reduceIte, ih hk_le η]
        have hlink_η : 0 < ((X.link η.1).level k).card := by
          have hmk : m - j = k := by omega
          have hce := congrArg (fun n ↦ ((X.link η.1).level n).card) hmk
          rw [← hce]
          exact card_pos.mpr (level_nonempty_of_isPureOfDim
            (X.isPureOfDim_link hX η.2 hj_le) le_rfl)
        have hπη : X.faceProb m j η =
            (((X.link η.1).level k).card : ℝ) /
              ((Nat.choose m j : ℝ) * ((X.level m).card : ℝ)) := by
          rw [X.faceProb_eq_card_link_div hX hj_le η]
          have hsub : m - j = k := by omega
          have hce := congrArg (fun n ↦ (((X.link η.1).level n).card : ℝ)) hsub
          exact congrArg (· / ((Nat.choose m j : ℝ) * ((X.level m).card : ℝ))) hce
        rw [hπη, hπσ]
        have hc1 : (((X.link η.1).level k).card : ℝ) ≠ 0 := by positivity
        have hc2 : (((X.link σ.1).level (k + 1)).card : ℝ) ≠ 0 := by positivity
        have hch1 : (Nat.choose m j : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne'
        have hch2 : (Nat.choose m (j - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have htop_ne : ((X.level m).card : ℝ) ≠ 0 := by positivity
        have hcoef :
            ((((X.link η.1).level k).card : ℝ) / ((Nat.choose m j : ℝ) * ((X.level m).card : ℝ)) /
              ((((X.link σ.1).level (k + 1)).card : ℝ) /
                ((Nat.choose m (j - 1) : ℝ) * ((X.level m).card : ℝ)))) *
              (1 / (((X.link η.1).level k).card : ℝ)) =
              (Nat.choose m (j - 1) : ℝ) /
                ((Nat.choose m j : ℝ) * (((X.link σ.1).level (k + 1)).card : ℝ)) := by
          field_simp [hc1, hc2, hch1, hch2, htop_ne]
        rw [← mul_assoc, hcoef]
      · change (if σ.1 ⊆ η.1 then _ else 0) = _
        simp [hση]
    rw [hterm, sum_comm]
    have hswap :
        (∑ τ : X.Level m, ∑ η : X.Level j, if σ.1 ⊆ η.1 ∧ η.1 ⊆ τ.1 then f τ else 0) =
          ((k + 1 : ℕ) : ℝ) * ∑ τ : X.Level m, if σ.1 ⊆ τ.1 then f τ else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      by_cases hστ : σ.1 ⊆ τ.1
      · simp only [hστ, ↓reduceIte]
        have hsum_f :
            (∑ η : X.Level j, if σ.1 ⊆ η.1 ∧ η.1 ⊆ τ.1 then f τ else 0) =
              ((univ.filter (fun η : X.Level j ↦ σ.1 ⊆ η.1 ∧ η.1 ⊆ τ.1)).card : ℝ) * f τ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
        rw [hsum_f]
        have hj_succ : j - 1 + 1 = j := by omega
        have hcard_eq :
            (univ.filter (fun η : X.Level j ↦ σ.1 ⊆ η.1 ∧ η.1 ⊆ τ.1)).card = k + 1 := by
          have h := card_intermediate_succ (j := j - 1) σ'.2 τ.2 hστ
          have hmk : m - (j - 1) = k + 1 := by omega
          have h' : (univ.filter (fun η : X.Level (j - 1 + 1) ↦ σ.1 ⊆ η.1 ∧ η.1 ⊆ τ.1)).card =
              k + 1 := h.trans hmk
          refine Eq.trans ?_ h'
          refine card_bij
            (fun η _ ↦ (⟨η.1, by
              let s : Finset α := η.1
              have hm : s ∈ X.level j := η.2
              rwa [← hj_succ] at hm⟩ : X.Level (j - 1 + 1))) ?_ ?_ ?_
          · intro η hη; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hη).2⟩
          · intro _ _ _ _ h1
            exact Subtype.ext (Subtype.mk.inj h1)
          · intro η hη
            refine ⟨⟨η.1, by
              let s : Finset α := η.1
              have hm : s ∈ X.level (j - 1 + 1) := η.2
              rwa [hj_succ] at hm⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hη).2⟩, Subtype.ext rfl⟩
        rw [hcard_eq]
      · simp only [hστ, ↓reduceIte, mul_zero]
        exact sum_eq_zero fun η _ ↦ by
          split_ifs with h1
          · exact absurd (h1.1.trans h1.2) hστ
          · rfl
    rw [hswap]
    have hbinom_nat : j * Nat.choose m j = (k + 1) * Nat.choose m (j - 1) := by
      have h1 := Nat.choose_succ_right_eq m (j - 1)
      have hj_succ : j - 1 + 1 = j := by omega
      have hmk : m - (j - 1) = k + 1 := by omega
      rw [hj_succ, hmk] at h1
      linarith
    have hbinom : (j : ℝ) * (Nat.choose m j : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Nat.choose m (j - 1) : ℝ) := by exact_mod_cast hbinom_nat
    have hj_ne : (j : ℝ) ≠ 0 := by positivity
    have hch_ne : (Nat.choose m j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne'
    have hc_ne : (((X.link σ.1).level (k + 1)).card : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    field_simp [hj_ne, hch_ne, hc_ne]
    linarith

/-- Down-$k$-up-$k$ Markov kernel $\mathbf{P}_k$ on $\mathcal{X}(m)$, which chooses a retained
$(m - k)$-face $\rho \subseteq \eta$ uniformly among the $\binom{m}{m - k}$ subsets of size $m - k$
and resamples a facet $\tau \supseteq \rho$ uniformly among the $|\mathcal{X}^{(\rho)}(k)|$
completions. -/
noncomputable def downUpWalk (X : SimplicialComplex α) (m k : ℕ) :
    Matrix (X.Level m) (X.Level m) ℝ :=
  Matrix.of fun η τ ↦
    (1 / (Nat.choose m (m - k) : ℝ)) *
      ∑ ρ : X.Level (m - k),
        if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
          1 / (((X.link ρ.1).level k).card : ℝ)
        else 0

lemma downUpWalk_apply (X : SimplicialComplex α) (m k : ℕ) (η τ : X.Level m) :
    X.downUpWalk m k η τ =
      (1 / (Nat.choose m (m - k) : ℝ)) *
        ∑ ρ : X.Level (m - k),
          if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
            1 / (((X.link ρ.1).level k).card : ℝ)
          else 0 := by
  unfold downUpWalk; rfl

theorem downUpWalk_symm (X : SimplicialComplex α) (m k : ℕ) (η τ : X.Level m) :
    X.downUpWalk m k η τ = X.downUpWalk m k τ η := by
  rw [downUpWalk_apply, downUpWalk_apply]
  congr 1
  refine sum_congr rfl fun ρ _ ↦ ?_
  by_cases h1 : ρ.1 ⊆ η.1 <;> by_cases h2 : ρ.1 ⊆ τ.1 <;> simp [h1, h2]

/-- Operator factorization $\mathbf{P}_k = \mathbf{U}_{m-1}\cdots\mathbf{U}_{m-k}
\mathbf{D}_{m-k+1}\cdots\mathbf{D}_m$ for $k \le m$. -/
theorem downUpWalk_mulVec_eq_iteratedUp_iteratedDown {X : SimplicialComplex α} {m k : ℕ}
    (hX : X.IsPureOfDim m) (hk : k ≤ m) (f : X.Level m → ℝ) (η : X.Level m) :
    (X.downUpWalk m k *ᵥ f) η =
      X.iteratedUp (m - k) k (X.iteratedDown m k f)
        ⟨η.1, by have h := η.2; rwa [Nat.sub_add_cancel hk]⟩ := by
  have hmv : (X.downUpWalk m k *ᵥ f) η = ∑ τ : X.Level m, X.downUpWalk m k η τ * f τ := rfl
  rw [hmv, X.iteratedUp_apply]
  have hch : Nat.choose (m - k + k) (m - k) = Nat.choose m (m - k) := by
    rw [Nat.sub_add_cancel hk]
  rw [hch]
  calc (∑ τ : X.Level m, X.downUpWalk m k η τ * f τ)
      = (1 / (Nat.choose m (m - k) : ℝ)) *
          ∑ τ : X.Level m, ∑ ρ : X.Level (m - k),
            if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
              (1 / (((X.link ρ.1).level k).card : ℝ)) * f τ
            else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [X.downUpWalk_apply, mul_assoc]
        congr 1
        rw [Finset.sum_mul]
        exact sum_congr rfl fun ρ _ ↦ by split_ifs <;> simp
    _ = (1 / (Nat.choose m (m - k) : ℝ)) *
          ∑ ρ : X.Level (m - k),
            if ρ.1 ⊆ η.1 then X.iteratedDown m k f ρ else 0 := by
        congr 1; rw [sum_comm]
        refine sum_congr rfl fun ρ _ ↦ ?_
        by_cases hρη : ρ.1 ⊆ η.1
        · simp only [hρη, true_and, ↓reduceIte, X.iteratedDown_apply hX hk f ρ, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        · simp [hρη]

/-- For $0 \le k \le m$ on a pure $m$-dimensional complex, $\mathbf{P}_k$ is a stochastic matrix. -/
theorem isStochasticMatrix_downUpWalk {X : SimplicialComplex α} {m k : ℕ}
    (hX : X.IsPureOfDim m) (hk : k ≤ m) :
    IsStochasticMatrix (X.downUpWalk m k) := by
  refine ⟨fun η τ ↦ ?_, fun η ↦ ?_⟩
  · rw [downUpWalk_apply]
    exact mul_nonneg (by positivity) (sum_nonneg fun ρ _ ↦ by split_ifs <;> positivity)
  · have hmv := X.downUpWalk_mulVec_eq_iteratedUp_iteratedDown hX hk (fun _ ↦ (1 : ℝ)) η
    have hlhs : (X.downUpWalk m k *ᵥ (fun _ ↦ (1 : ℝ))) η =
        ∑ τ : X.Level m, X.downUpWalk m k η τ := by
      change ∑ τ : X.Level m, X.downUpWalk m k η τ * 1 = _
      simp
    rw [← hlhs, hmv, X.iteratedUp_apply]
    have hch : Nat.choose (m - k + k) (m - k) = Nat.choose m (m - k) := by
      rw [Nat.sub_add_cancel hk]
    rw [hch]
    have hdown1 : ∀ ρ : X.Level (m - k), X.iteratedDown m k (fun _ ↦ (1 : ℝ)) ρ = 1 := fun ρ ↦ by
      rw [X.iteratedDown_apply hX hk]
      have hmk : m - (m - k) = k := Nat.sub_sub_self hk
      have hce := congrArg (fun n ↦ (((X.link ρ.1).level n).card : ℝ)) hmk
      have hcard :
          (∑ τ : X.Level m, if ρ.1 ⊆ τ.1 then (1 : ℝ) else 0) =
            (((X.link ρ.1).level k).card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← hce,
          ← card_filter_superset_eq_card_link_level ρ.2 (Nat.sub_le m k)]
        congr 1
        refine card_bij (fun τ _ ↦ τ.1) ?_ ?_ ?_
        · intro τ hτ; exact mem_filter.mpr ⟨τ.2, (mem_filter.mp hτ).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro τ hτ; exact ⟨⟨τ, (mem_filter.mp hτ).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2⟩, rfl⟩
      have hpos : 0 < ((X.link ρ.1).level k).card := by
        have hce_nat := congrArg (fun n ↦ ((X.link ρ.1).level n).card) hmk
        rw [← hce_nat]
        exact card_pos.mpr (level_nonempty_of_isPureOfDim
          (X.isPureOfDim_link hX ρ.2 (Nat.sub_le m k)) le_rfl)
      rw [hcard, one_div_mul_cancel (by positivity)]
    have hsum_sub :
        (∑ ρ : X.Level (m - k),
          if ρ.1 ⊆ η.1 then X.iteratedDown m k (fun _ ↦ (1 : ℝ)) ρ else 0) =
          (Nat.choose m (m - k) : ℝ) := by
      simp only [hdown1]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      obtain ⟨hηX, hηcard⟩ := (X.mem_level_iff m η.1).mp η.2
      have hbij : (univ.filter (fun ρ : X.Level (m - k) ↦ ρ.1 ⊆ η.1)).card =
          (powersetCard (m - k) η.1).card := by
        refine card_bij (fun ρ _ ↦ ρ.1) ?_ ?_ ?_
        · intro ρ hρ
          exact mem_powersetCard.mpr ⟨(mem_filter.mp hρ).2,
            ((X.mem_level_iff (m - k) ρ.1).mp ρ.2).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro ζ hζ
          obtain ⟨hζη, hζcard⟩ := mem_powersetCard.mp hζ
          exact ⟨⟨ζ, (X.mem_level_iff (m - k) ζ).mpr ⟨X.down_closed hηX hζη, hζcard⟩⟩,
            mem_filter.mpr ⟨mem_univ _, hζη⟩, rfl⟩
      rw [Nat.cast_inj, hbij, card_powersetCard, hηcard]
    rw [hsum_sub, one_div_mul_cancel
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le m k)).ne')]

/-- Reversibility of $\mathbf{P}_k$ with respect to the uniform distribution $\pi_m$. -/
theorem isReversibleMeasure_downUpWalk (X : SimplicialComplex α) (m k : ℕ) :
    IsReversibleMeasure (X.downUpWalk m k) (X.faceProb m m) := by
  intro η τ
  rw [X.faceProb_top m η, X.faceProb_top m τ, X.downUpWalk_symm m k η τ]

/-- Quadratic form identity $\langle f, \mathbf{P}_k f \rangle_{\pi_m} =
\|\mathbf{D}_{m-k+1}\cdots\mathbf{D}_m f\|_{\pi_{m-k}}^2$, implying positive semidefiniteness of
$\mathbf{P}_k$. -/
theorem l2Inner_downUpWalk_eq_weightedNormSq_iteratedDown
    {X : SimplicialComplex α} {m k : ℕ} (hX : X.IsPureOfDim m) (hk : k ≤ m)
    (f : X.Level m → ℝ) :
    l2Inner (X.faceProb m m) f (X.downUpWalk m k *ᵥ f) =
      weightedNormSq (X.faceProb m (m - k)) (X.iteratedDown m k f) := by
  rw [l2Inner_def, weightedNormSq_def]
  have htop_pos : 0 < (X.level m).card := card_pos.mpr (level_nonempty_of_isPureOfDim hX le_rfl)
  calc ∑ η : X.Level m, X.faceProb m m η * (f η * (X.downUpWalk m k *ᵥ f) η)
      = ∑ η : X.Level m, ∑ τ : X.Level m, ∑ ρ : X.Level (m - k),
          if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
            (1 / (((X.level m).card : ℝ) * (Nat.choose m (m - k) : ℝ) *
              (((X.link ρ.1).level k).card : ℝ))) * (f η * f τ)
          else 0 := by
        refine sum_congr rfl fun η _ ↦ ?_
        have hmv : (X.downUpWalk m k *ᵥ f) η = ∑ τ : X.Level m, X.downUpWalk m k η τ * f τ := rfl
        rw [X.faceProb_top m η, hmv, mul_sum, mul_sum]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [X.downUpWalk_apply]
        have heq : 1 / ((X.level m).card : ℝ) *
            (f η * ((1 / (Nat.choose m (m - k) : ℝ) *
              ∑ ρ : X.Level (m - k),
                if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                  1 / (((X.link ρ.1).level k).card : ℝ)
                else 0) * f τ)) =
            (1 / ((X.level m).card : ℝ) * (1 / (Nat.choose m (m - k) : ℝ)) * (f η * f τ)) *
              ∑ ρ : X.Level (m - k),
                if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                  1 / (((X.link ρ.1).level k).card : ℝ)
                else 0 := by ring
        rw [heq, mul_sum]
        refine sum_congr rfl fun ρ _ ↦ ?_
        split_ifs
        · ring
        · simp
    _ = ∑ ρ : X.Level (m - k),
          X.faceProb m (m - k) ρ * (X.iteratedDown m k f ρ) ^ 2 := by
        rw [sum_comm]
        conv_lhs => arg 2; ext τ; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [X.faceProb_eq_card_link_div hX (Nat.sub_le m k) ρ,
          X.iteratedDown_apply hX hk f ρ]
        have hmk : m - (m - k) = k := Nat.sub_sub_self hk
        have hce := congrArg (fun n ↦ (((X.link ρ.1).level n).card : ℝ)) hmk
        rw [hce]
        have hc : 0 < ((X.link ρ.1).level k).card := by
          have hce_nat := congrArg (fun n ↦ ((X.link ρ.1).level n).card) hmk
          rw [← hce_nat]
          exact card_pos.mpr (level_nonempty_of_isPureOfDim
            (X.isPureOfDim_link hX ρ.2 (Nat.sub_le m k)) le_rfl)
        have hch : 0 < Nat.choose m (m - k) := Nat.choose_pos (Nat.sub_le m k)
        have hprod :
            (∑ τ : X.Level m, ∑ η : X.Level m,
              if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then
                (1 / (((X.level m).card : ℝ) * (Nat.choose m (m - k) : ℝ) *
                  (((X.link ρ.1).level k).card : ℝ))) * (f η * f τ)
              else 0) =
              (1 / (((X.level m).card : ℝ) * (Nat.choose m (m - k) : ℝ) *
                (((X.link ρ.1).level k).card : ℝ))) *
                (∑ η : X.Level m, if ρ.1 ⊆ η.1 then f η else 0) ^ 2 := by
          set C : ℝ := 1 / (((X.level m).card : ℝ) * (Nat.choose m (m - k) : ℝ) *
            (((X.link ρ.1).level k).card : ℝ))
          calc (∑ τ : X.Level m, ∑ η : X.Level m,
                if ρ.1 ⊆ η.1 ∧ ρ.1 ⊆ τ.1 then C * (f η * f τ) else 0)
              = ∑ τ : X.Level m,
                  (if ρ.1 ⊆ τ.1 then C * f τ else 0) *
                    ∑ η : X.Level m, (if ρ.1 ⊆ η.1 then f η else 0) := by
                refine sum_congr rfl fun τ _ ↦ ?_
                rw [mul_sum]
                exact sum_congr rfl fun η _ ↦ by
                  (by_cases h1 : ρ.1 ⊆ η.1 <;> by_cases h2 : ρ.1 ⊆ τ.1 <;> simp [h1, h2]); ring
            _ = (∑ τ : X.Level m, if ρ.1 ⊆ τ.1 then C * f τ else 0) *
                  ∑ η : X.Level m, (if ρ.1 ⊆ η.1 then f η else 0) := (sum_mul ..).symm
            _ = (C * ∑ τ : X.Level m, if ρ.1 ⊆ τ.1 then f τ else 0) *
                  ∑ η : X.Level m, (if ρ.1 ⊆ η.1 then f η else 0) := by
                congr 1; rw [mul_sum]
                exact sum_congr rfl fun τ _ ↦ by split_ifs <;> simp
            _ = C * (∑ η : X.Level m, if ρ.1 ⊆ η.1 then f η else 0) ^ 2 := by ring
        rw [hprod]
        have hc_ne : (((X.link ρ.1).level k).card : ℝ) ≠ 0 := by positivity
        have hch_ne : (Nat.choose m (m - k) : ℝ) ≠ 0 := by positivity
        have htop_ne : ((X.level m).card : ℝ) ≠ 0 := by positivity
        field_simp [hc_ne, hch_ne, htop_ne]

/-- Every down-$k$-up-$k$ walk on a pure $m$-dimensional complex is positive semidefinite. -/
theorem isPSDMarkov_downUpWalk {X : SimplicialComplex α} {m k : ℕ}
    (hX : X.IsPureOfDim m) (hk : k ≤ m) :
    IsPSDMarkov (X.faceProb m m) (X.downUpWalk m k) := by
  rw [isPSDMarkov_iff]
  intro f
  rw [X.l2Inner_downUpWalk_eq_weightedNormSq_iteratedDown hX hk f]
  exact weightedNormSq_nonneg (X.isProbDist_faceProb hX (Nat.sub_le m k)).nonneg _

/-- At full deletion $k = m$, the Dirichlet energy of $\mathbf{P}_m$ equals $\mathrm{Var}_{\pi_m}$.
-/
theorem dirichletEnergy_downUpWalk_self {X : SimplicialComplex α} {m : ℕ}
    (hX : X.IsPureOfDim m) (f : X.Level m → ℝ) :
    dirichletEnergy (X.faceProb m m) (X.downUpWalk m m) f =
      probVar (X.faceProb m m) f := by
  let e₀ : X.Level (m - m) := ⟨∅, (X.mem_level_iff (m - m) ∅).mpr ⟨X.empty_mem, by simp⟩⟩
  have hempty : e₀ ∈ univ := mem_univ _
  have hkernel : ∀ η τ : X.Level m, X.downUpWalk m m η τ = X.faceProb m m τ := fun η τ ↦ by
    rw [X.downUpWalk_apply, X.faceProb_top m τ]
    rw [sum_eq_single e₀]
    · simp [e₀, link_empty]
    · intro ρ _ hne
      have hρ0 : ρ.1 = ∅ :=
        card_eq_zero.mp (Nat.sub_self m ▸ ((X.mem_level_iff (m - m) ρ.1).mp ρ.2).2)
      exact absurd (Subtype.ext hρ0) hne
    · intro habs; exact absurd hempty habs
  rw [dirichletEnergy_def, probVar_eq_half_sum_sq_sub (X.isProbDist_faceProb hX le_rfl)]
  congr 1
  exact sum_congr rfl fun η _ ↦ sum_congr rfl fun τ _ ↦ by rw [hkernel η τ]

/-- Random walk on the $1$-skeleton of a pure $d$-dimensional complex `Y`:
$\mathbf{P}(\tau, \rho) = \frac{\pi_2(\tau \cup \rho)}{2 \pi_1(\tau)}$ when $\tau \cup \rho \in
\mathcal{Y}(2)$, and $0$ otherwise. -/
noncomputable def oneSkeletonWalk (Y : SimplicialComplex α) (d : ℕ) :
    Matrix (Y.Level 1) (Y.Level 1) ℝ :=
  Matrix.of fun τ ρ ↦
    if h : τ.1 ∪ ρ.1 ∈ Y.level 2 then
      Y.faceProb d 2 ⟨τ.1 ∪ ρ.1, h⟩ / (2 * Y.faceProb d 1 τ)
    else 0

lemma oneSkeletonWalk_apply (Y : SimplicialComplex α) (d : ℕ) (τ ρ : Y.Level 1) :
    Y.oneSkeletonWalk d τ ρ =
      if h : τ.1 ∪ ρ.1 ∈ Y.level 2 then
        Y.faceProb d 2 ⟨τ.1 ∪ ρ.1, h⟩ / (2 * Y.faceProb d 1 τ)
      else 0 := by
  unfold oneSkeletonWalk; rfl

/-- Link walk $\mathbf{P}^{(\sigma)}$ on $\mathcal{X}^{(\sigma)}(1)$ for a face $\sigma$ of a pure
$m$-dimensional complex, matching `\label{eq:link-walk-kernel}`. -/
noncomputable def linkWalk (X : SimplicialComplex α) (m : ℕ) (σ : Finset α) :
    Matrix ((X.link σ).Level 1) ((X.link σ).Level 1) ℝ :=
  (X.link σ).oneSkeletonWalk (m - σ.card)

theorem linkWalk_def (X : SimplicialComplex α) (m : ℕ) (σ : Finset α) :
    X.linkWalk m σ = (X.link σ).oneSkeletonWalk (m - σ.card) := by
  unfold linkWalk; rfl

lemma linkWalk_apply (X : SimplicialComplex α) (m : ℕ) (σ : Finset α)
    (τ ρ : (X.link σ).Level 1) :
    X.linkWalk m σ τ ρ =
      if h : τ.1 ∪ ρ.1 ∈ (X.link σ).level 2 then
        (X.link σ).faceProb (m - σ.card) 2 ⟨τ.1 ∪ ρ.1, h⟩ /
          (2 * (X.link σ).faceProb (m - σ.card) 1 τ)
      else 0 := by
  unfold linkWalk; exact oneSkeletonWalk_apply _ _ _ _

/-- Stochasticity of `oneSkeletonWalk` on any pure $d$-dimensional complex with $d \ge 2$. -/
theorem isStochasticMatrix_oneSkeletonWalk {Y : SimplicialComplex α} {d : ℕ}
    (hY : Y.IsPureOfDim d) (hd : 2 ≤ d) :
    IsStochasticMatrix (Y.oneSkeletonWalk d) := by
  refine ⟨fun τ ρ ↦ ?_, fun τ ↦ ?_⟩
  · rw [oneSkeletonWalk_apply]
    split_ifs with h
    · exact div_nonneg (Y.faceProb_pos hY hd ⟨_, h⟩).le
        (mul_nonneg (by norm_num) (Y.faceProb_pos hY (by omega) τ).le)
    · exact le_rfl
  · have hπ1_pos : Y.faceProb d 1 τ ≠ 0 := (Y.faceProb_pos hY (by omega) τ).ne'
    have hstep := Y.faceProb_step (by omega : 1 < d) τ
    let S₁ := (univ : Finset (Y.Level 1)).filter (fun ρ ↦ τ.1 ∪ ρ.1 ∈ Y.level 2)
    let S₂ := (univ : Finset (Y.Level 2)).filter (fun η ↦ τ.1 ⊆ η.1)
    have hpull :
        (∑ ρ : Y.Level 1, Y.oneSkeletonWalk d τ ρ) =
          (∑ ρ : Y.Level 1,
            if h : τ.1 ∪ ρ.1 ∈ Y.level 2 then Y.faceProb d 2 ⟨τ.1 ∪ ρ.1, h⟩ else 0) /
            (2 * Y.faceProb d 1 τ) := by
      rw [sum_div]
      refine sum_congr rfl fun ρ _ ↦ ?_
      rw [oneSkeletonWalk_apply]
      split_ifs <;> simp
    have hlhs_att :
        (∑ ρ : Y.Level 1,
          if h : τ.1 ∪ ρ.1 ∈ Y.level 2 then Y.faceProb d 2 ⟨τ.1 ∪ ρ.1, h⟩ else 0) =
          ∑ ρ ∈ S₁.attach, Y.faceProb d 2 ⟨τ.1 ∪ ρ.1.1, (mem_filter.mp ρ.2).2⟩ := by
      rw [← sum_subset (subset_univ S₁), ← sum_attach]
      · refine sum_congr rfl fun ρ _ ↦ by simp [(mem_filter.mp ρ.2).2]
      · intro ρ _ hρ
        have hnot : τ.1 ∪ ρ.1 ∉ Y.level 2 := fun h2 ↦ hρ (mem_filter.mpr ⟨mem_univ ρ, h2⟩)
        simp [hnot]
    have hbij :
        (∑ ρ ∈ S₁.attach, Y.faceProb d 2 ⟨τ.1 ∪ ρ.1.1, (mem_filter.mp ρ.2).2⟩) =
          ∑ η ∈ S₂, Y.faceProb d 2 η := by
      refine sum_bij (fun ρ _ ↦ (⟨τ.1 ∪ ρ.1.1, (mem_filter.mp ρ.2).2⟩ : Y.Level 2))
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ρ _
        exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
      · intro ρ₁ _ ρ₂ _ heq
        have hu : τ.1 ∪ ρ₁.1.1 = τ.1 ∪ ρ₂.1.1 := Subtype.ext_iff.mp heq
        have hτcard := ((Y.mem_level_iff 1 τ.1).mp τ.2).2
        have hdisj1 : Disjoint τ.1 ρ₁.1.1 := by
          have hc1 := ((Y.mem_level_iff 2 _).mp (mem_filter.mp ρ₁.2).2).2
          have hc_ρ := ((Y.mem_level_iff 1 ρ₁.1.1).mp ρ₁.1.2).2
          have hinter : (τ.1 ∩ ρ₁.1.1).card = 0 := by
            have := card_union_add_card_inter τ.1 ρ₁.1.1; omega
          exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hinter)
        have hdisj2 : Disjoint τ.1 ρ₂.1.1 := by
          have hc2 := ((Y.mem_level_iff 2 _).mp (mem_filter.mp ρ₂.2).2).2
          have hc_ρ := ((Y.mem_level_iff 1 ρ₂.1.1).mp ρ₂.1.2).2
          have hinter : (τ.1 ∩ ρ₂.1.1).card = 0 := by
            have := card_union_add_card_inter τ.1 ρ₂.1.1; omega
          exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hinter)
        apply Subtype.ext; apply Subtype.ext
        rw [← union_sdiff_cancel_left hdisj1, hu, union_sdiff_cancel_left hdisj2]
      · intro η hη
        have hsub : τ.1 ⊆ η.1 := (mem_filter.mp hη).2
        obtain ⟨hηY, hηcard⟩ := (Y.mem_level_iff 2 η.1).mp η.2
        have hτcard := ((Y.mem_level_iff 1 τ.1).mp τ.2).2
        have hρ_mem : η.1 \ τ.1 ∈ Y.level 1 :=
          (Y.mem_level_iff 1 _).mpr ⟨Y.down_closed hηY sdiff_subset,
            by rw [card_sdiff_of_subset hsub, hηcard, hτcard]⟩
        let ρ₀ : Y.Level 1 := ⟨η.1 \ τ.1, hρ_mem⟩
        have hρS₁ : ρ₀ ∈ S₁ := by
          refine mem_filter.mpr ⟨mem_univ ρ₀, ?_⟩
          change τ.1 ∪ (η.1 \ τ.1) ∈ Y.level 2
          rw [union_sdiff_of_subset hsub]; exact η.2
        refine ⟨⟨ρ₀, hρS₁⟩, mem_attach _ _, Subtype.ext ?_⟩
        exact union_sdiff_of_subset hsub
    rw [hpull, hlhs_att, hbij, sum_filter]
    have h2 : ∑ η : Y.Level 2, (if τ.1 ⊆ η.1 then Y.faceProb d 2 η else 0) =
        2 * Y.faceProb d 1 τ := by
      linarith [hstep]
    rw [h2, div_self (mul_ne_zero two_ne_zero hπ1_pos)]

/-- Reversibility of `oneSkeletonWalk` with respect to $\pi_1$. -/
theorem isReversibleMeasure_oneSkeletonWalk {Y : SimplicialComplex α} {d : ℕ}
    (hY : Y.IsPureOfDim d) (hd : 2 ≤ d) :
    IsReversibleMeasure (Y.oneSkeletonWalk d) (Y.faceProb d 1) := by
  intro τ ρ
  rw [oneSkeletonWalk_apply, oneSkeletonWalk_apply]
  have hτ_ne : Y.faceProb d 1 τ ≠ 0 := (Y.faceProb_pos hY (by omega) τ).ne'
  have hρ_ne : Y.faceProb d 1 ρ ≠ 0 := (Y.faceProb_pos hY (by omega) ρ).ne'
  by_cases h : τ.1 ∪ ρ.1 ∈ Y.level 2
  · have h' : ρ.1 ∪ τ.1 ∈ Y.level 2 := union_comm τ.1 ρ.1 ▸ h
    simp only [h, h', ↓reduceDIte]
    have heq_sub : (⟨τ.1 ∪ ρ.1, h⟩ : Y.Level 2) = ⟨ρ.1 ∪ τ.1, h'⟩ :=
      Subtype.ext (union_comm τ.1 ρ.1)
    rw [heq_sub]
    field_simp [hτ_ne, hρ_ne]
  · have h' : ρ.1 ∪ τ.1 ∉ Y.level 2 := fun hc ↦ h (union_comm ρ.1 τ.1 ▸ hc)
    simp [h, h']

/-- Stochasticity of the link walk $\mathbf{P}^{(\sigma)}$ when $\sigma \in \mathcal{X}(j)$ and
$j + 2 \le m$. -/
theorem isStochasticMatrix_linkWalk {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) {σ : Finset α} (hσ : σ ∈ X.level j) (hj : j + 2 ≤ m) :
    IsStochasticMatrix (X.linkWalk m σ) := by
  unfold linkWalk
  rw [((X.mem_level_iff j σ).mp hσ).2]
  exact isStochasticMatrix_oneSkeletonWalk (X.isPureOfDim_link hX hσ (by omega)) (by omega)

/-- Reversibility of the link walk $\mathbf{P}^{(\sigma)}$ with respect to $\pi_1^\sigma$. -/
theorem isReversibleMeasure_linkWalk {X : SimplicialComplex α} {m j : ℕ}
    (hX : X.IsPureOfDim m) {σ : Finset α} (hσ : σ ∈ X.level j) (hj : j + 2 ≤ m) :
    IsReversibleMeasure (X.linkWalk m σ) ((X.link σ).faceProb (m - j) 1) := by
  unfold linkWalk
  have hcard : σ.card = j := ((X.mem_level_iff j σ).mp hσ).2
  rw [hcard]
  exact isReversibleMeasure_oneSkeletonWalk (X.isPureOfDim_link hX hσ (by omega)) (by omega)

/-- Every reversible link walk on $\sigma \in \mathcal{X}(j)$ ($j + 2 \le m$) has second
eigenvalue at most $1$. -/
theorem secondEigenvalue_oneSkeletonWalk_le_one {Y : SimplicialComplex α} {d : ℕ}
    (hY : Y.IsPureOfDim d) (hd : 2 ≤ d) :
    (Y.oneSkeletonWalk d).secondEigenvalue ≤ 1 := by
  have _ : Nontrivial (Y.Level 1) := nontrivial_level_one_of_isPureOfDim hY hd
  have hQ := isStochasticMatrix_oneSkeletonWalk hY hd
  have hrev := isReversibleMeasure_oneSkeletonWalk hY hd
  have hπ_prob := Y.isProbDist_faceProb hY (by omega : 1 ≤ d)
  have hπ_pos := Y.faceProb_pos hY (by omega : 1 ≤ d)
  have h0 : 0 ≤ 1 - (Y.oneSkeletonWalk d).secondEigenvalue :=
    le_one_sub_secondEigenvalue_of_poincare hQ hrev hπ_prob hπ_pos fun f ↦ by
      rw [zero_mul]; exact dirichletEnergy_nonneg hπ_prob.nonneg hQ.nonneg f
  linarith

end Walks
end SimplicialComplex

end Papers.arxiv_2610_09506
