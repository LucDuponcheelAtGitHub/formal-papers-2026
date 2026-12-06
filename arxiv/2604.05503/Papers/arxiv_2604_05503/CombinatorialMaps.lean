module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morris Ang, Gefei Cai, Jesper Lykke
   Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, Baojun Wu, "Exact solution of three-point
   functions in critical loop models", arXiv:2604.05503 (v1), https://arxiv.org/abs/2604.05503v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05503.Defs
public import PaperLib.Combinatorics.RibbonGraph.PlaneMap

/-! # Combinatorial Maps for Critical Loop Correlation Functions

This module formalizes the planar combinatorial map constructions underlying three-point and
four-point correlation functions in 2D critical loop models:

1. **Three-punctured sphere combinatorial maps**:
   non-crossing planar maps connecting three punctures with `k₁, k₂, k₃` legs, governed by the
   handshake parity condition `Even (k₁ + k₂ + k₃)`, exact edge-multiplicity
   and separating self-loop decompositions, uniqueness (`threePuncturedMap_unique`), canonical
   realization (`canonicalThreePuncturedMap`), and concrete realizations for `(3, 3, 2)`,
   `(4, 1, 1)`, and `(6, 2, 0)`.
2. **Four-punctured 2-leg map classification**: non-contractible-tadpole-free
   2-regular planar maps on four punctures `{z₁, z₂, z₃, z₄}` (`FourPuncturedTwoLegMap`),
   classified bijectively into the six configurations (`FourPuncturedTwoLegClass`, `≃ Fin 6`):
   three disjoint pairs of 2-cycles and three 4-cycles.
3. **Spherical ribbon-graph realization of the 4-cycle**: concrete `PaperLib.RibbonGraph` and
   `CombinatorialMap.SphericalGraph` for the 4-cycle map (`V = 4, E = 4, F = 2, χ = 2`).

## Main declarations

* `ThreePuncturedMapConfig`, `ThreePuncturedMapConfig.handshake_even`,
  `ThreePuncturedMapConfig.no_selfLoops_of_triangle`,
  `ThreePuncturedMapConfig.selfLoop_decomposition_of_excess₁`, `threePuncturedMap_unique`,
  `canonicalThreePuncturedMap`, `existsUnique_threePuncturedMap`.
* `threePuncturedMap_3_3_2`, `threePuncturedMap_4_1_1`, `threePuncturedMap_6_2_0`.
* `FourPuncturedTwoLegMap`, `FourPuncturedTwoLegClass`, `fourPuncturedTwoLeg_equiv_class`,
  `fourPuncturedTwoLeg_equiv_fin6`, `card_fourPuncturedTwoLegMap`.
* `fourCycleRibbonGraph`, `fourCycleSphericalGraph`.

## Source correspondence

* `main-text.tex` (`arXiv:2604.05503v1`), Sections
  *Three-point functions* (`\label{sumr}`, lines 185–223) and
  *Conformal bootstrap* (`\label{diag}`, lines 447–503).

## Formalization Notes

None.
-/

@[expose] public section

open CombinatorialMap PaperLib TauCeti

namespace Papers.arxiv_2604_05503

/-! ### 1. Three-Punctured Sphere Combinatorial Maps -/

section ThreePunctured

/-- Non-crossing planar combinatorial map on the 3-punctured sphere without contractible
self-loops. Here `eᵢⱼ` counts inter-puncture edges between punctures `i`
and `j`, and `lᵢ` counts non-contractible self-loops at puncture `i` enclosing one of the other
two punctures. Planarity without contractible self-loops requires:
1. If `lᵢ > 0`, the separating loop at `i` divides the other two punctures `{j, m}`, so
   `eⱼₘ = 0`.
2. At most one puncture carries separating self-loops. -/
@[ext]
structure ThreePuncturedMapConfig where
  /-- Multiplicity of non-crossing edges between punctures `1` and `2`. -/
  e₁₂ : ℕ
  /-- Multiplicity of non-crossing edges between punctures `2` and `3`. -/
  e₂₃ : ℕ
  /-- Multiplicity of non-crossing edges between punctures `3` and `1`. -/
  e₃₁ : ℕ
  /-- Number of non-contractible separating self-loops at puncture `1`. -/
  l₁ : ℕ
  /-- Number of non-contractible separating self-loops at puncture `2`. -/
  l₂ : ℕ
  /-- Number of non-contractible separating self-loops at puncture `3`. -/
  l₃ : ℕ
  /-- Absence of contractible self-loops and edge crossings on the 3-punctured sphere. -/
  no_contractible_loops :
    ((l₁ = 0 ∨ e₂₃ = 0) ∧ (l₂ = 0 ∨ e₃₁ = 0) ∧ (l₃ = 0 ∨ e₁₂ = 0)) ∧
      ((l₁ = 0 ∧ l₂ = 0) ∨ (l₂ = 0 ∧ l₃ = 0) ∨ (l₃ = 0 ∧ l₁ = 0))

namespace ThreePuncturedMapConfig

variable (M : ThreePuncturedMapConfig)

theorem l₁_eq_zero_or_e₂₃_eq_zero : M.l₁ = 0 ∨ M.e₂₃ = 0 := M.no_contractible_loops.1.1
theorem l₂_eq_zero_or_e₃₁_eq_zero : M.l₂ = 0 ∨ M.e₃₁ = 0 := M.no_contractible_loops.1.2.1
theorem l₃_eq_zero_or_e₁₂_eq_zero : M.l₃ = 0 ∨ M.e₁₂ = 0 := M.no_contractible_loops.1.2.2

theorem at_most_one_selfLoop_site :
    (M.l₁ = 0 ∧ M.l₂ = 0) ∨ (M.l₂ = 0 ∧ M.l₃ = 0) ∨ (M.l₃ = 0 ∧ M.l₁ = 0) :=
  M.no_contractible_loops.2

/-- Total number of half-edge legs incident to puncture `1`: `2 l₁ + e₁₂ + e₃₁`. -/
def legCount₁ : ℕ := 2 * M.l₁ + M.e₁₂ + M.e₃₁
theorem legCount₁_def : M.legCount₁ = 2 * M.l₁ + M.e₁₂ + M.e₃₁ := rfl

/-- Total number of half-edge legs incident to puncture `2`: `2 l₂ + e₁₂ + e₂₃`. -/
def legCount₂ : ℕ := 2 * M.l₂ + M.e₁₂ + M.e₂₃
theorem legCount₂_def : M.legCount₂ = 2 * M.l₂ + M.e₁₂ + M.e₂₃ := rfl

/-- Total number of half-edge legs incident to puncture `3`: `2 l₃ + e₂₃ + e₃₁`. -/
def legCount₃ : ℕ := 2 * M.l₃ + M.e₂₃ + M.e₃₁
theorem legCount₃_def : M.legCount₃ = 2 * M.l₃ + M.e₂₃ + M.e₃₁ := rfl

/-- Total number of edges (inter-puncture edges plus separating self-loops) in `M`. -/
def totalEdges : ℕ := M.e₁₂ + M.e₂₃ + M.e₃₁ + M.l₁ + M.l₂ + M.l₃
theorem totalEdges_def : M.totalEdges = M.e₁₂ + M.e₂₃ + M.e₃₁ + M.l₁ + M.l₂ + M.l₃ := rfl

/-- Total number of half-edge legs across all three punctures. -/
def totalLegs : ℕ := M.legCount₁ + M.legCount₂ + M.legCount₃
theorem totalLegs_def : M.totalLegs = M.legCount₁ + M.legCount₂ + M.legCount₃ := rfl

/-- Handshake identity: the total number of legs equals twice the number of edges. -/
theorem totalLegs_eq_two_mul_totalEdges : M.totalLegs = 2 * M.totalEdges := by
  rw [totalLegs_def, totalEdges_def, legCount₁_def, legCount₂_def, legCount₃_def]; omega

/-- **Handshake Lemma**: the sum of the leg numbers `k₁ + k₂ + k₃` of any
three-punctured combinatorial map is even. -/
theorem handshake_even : Even (M.legCount₁ + M.legCount₂ + M.legCount₃) :=
  ⟨M.totalEdges, by rw [← totalLegs_def, M.totalLegs_eq_two_mul_totalEdges]; omega⟩

/-- A three-punctured combinatorial map realizing the leg numbers `2 rᵢ` of physical primary
fields `V₁, V₂, V₃` automatically satisfies `ThreePointAdmissible V₁ V₂ V₃`. -/
theorem realize_threePointAdmissible {V₁ V₂ V₃ : PrimaryLabel}
    (h₁ : V₁.twoR = M.legCount₁) (h₂ : V₂.twoR = M.legCount₂) (h₃ : V₃.twoR = M.legCount₃)
    (hp₁ : V₁.IsPhysical) (hp₂ : V₂.IsPhysical) (hp₃ : V₃.IsPhysical) :
    ThreePointAdmissible V₁ V₂ V₃ := by
  refine ⟨?_, hp₁, hp₂, hp₃⟩
  rw [h₁, h₂, h₃]
  exact M.handshake_even

/-- **Triangle-Inequality Regime (No Self-Loops)**: whenever the three leg counts satisfy the
triangle inequalities `kᵢ ≤ kⱼ + kₘ`, all self-loop counts vanish (`l₁ = l₂ = l₃ = 0`) and the
inter-puncture edge multiplicities are uniquely determined by `2 eᵢⱼ + kₘ = kᵢ + kⱼ`. -/
theorem no_selfLoops_of_triangle
    (h₁ : M.legCount₁ ≤ M.legCount₂ + M.legCount₃)
    (h₂ : M.legCount₂ ≤ M.legCount₁ + M.legCount₃)
    (h₃ : M.legCount₃ ≤ M.legCount₁ + M.legCount₂) :
    M.l₁ = 0 ∧ M.l₂ = 0 ∧ M.l₃ = 0 ∧
      2 * M.e₁₂ + M.legCount₃ = M.legCount₁ + M.legCount₂ ∧
      2 * M.e₂₃ + M.legCount₁ = M.legCount₂ + M.legCount₃ ∧
      2 * M.e₃₁ + M.legCount₂ = M.legCount₃ + M.legCount₁ := by
  rw [legCount₁_def, legCount₂_def, legCount₃_def] at h₁ h₂ h₃ ⊢
  rcases M.no_contractible_loops with ⟨⟨h1a, h2a, h3a⟩, hsites⟩
  omega

/-- **Excess-Leg Regime at Puncture 1**: when `k₂ + k₃ < k₁`, puncture `1` carries
`l₁ = (k₁ - k₂ - k₃) / 2` separating self-loops, `l₂ = l₃ = 0`, `e₂₃ = 0`, `e₁₂ = k₂`,
and `e₃₁ = k₃`. -/
theorem selfLoop_decomposition_of_excess₁ (h : M.legCount₂ + M.legCount₃ < M.legCount₁) :
    M.l₂ = 0 ∧ M.l₃ = 0 ∧ M.e₂₃ = 0 ∧
      M.e₁₂ = M.legCount₂ ∧ M.e₃₁ = M.legCount₃ ∧
      2 * M.l₁ + M.legCount₂ + M.legCount₃ = M.legCount₁ := by
  rw [legCount₁_def, legCount₂_def, legCount₃_def] at h ⊢
  rcases M.no_contractible_loops with ⟨⟨_, _, _⟩, _⟩; omega

/-- **Excess-Leg Regime at Puncture 2**: when `k₁ + k₃ < k₂`, puncture `2` carries
`l₂ = (k₂ - k₁ - k₃) / 2` separating self-loops, `l₁ = l₃ = 0`, `e₃₁ = 0`, `e₁₂ = k₁`,
and `e₂₃ = k₃`. -/
theorem selfLoop_decomposition_of_excess₂ (h : M.legCount₁ + M.legCount₃ < M.legCount₂) :
    M.l₁ = 0 ∧ M.l₃ = 0 ∧ M.e₃₁ = 0 ∧
      M.e₁₂ = M.legCount₁ ∧ M.e₂₃ = M.legCount₃ ∧
      2 * M.l₂ + M.legCount₁ + M.legCount₃ = M.legCount₂ := by
  rw [legCount₁_def, legCount₂_def, legCount₃_def] at h ⊢
  rcases M.no_contractible_loops with ⟨⟨_, _, _⟩, _⟩; omega

/-- **Excess-Leg Regime at Puncture 3**: when `k₁ + k₂ < k₃`, puncture `3` carries
`l₃ = (k₃ - k₁ - k₂) / 2` separating self-loops, `l₁ = l₂ = 0`, `e₁₂ = 0`, `e₃₁ = k₁`,
and `e₂₃ = k₂`. -/
theorem selfLoop_decomposition_of_excess₃ (h : M.legCount₁ + M.legCount₂ < M.legCount₃) :
    M.l₁ = 0 ∧ M.l₂ = 0 ∧ M.e₁₂ = 0 ∧
      M.e₃₁ = M.legCount₁ ∧ M.e₂₃ = M.legCount₂ ∧
      2 * M.l₃ + M.legCount₁ + M.legCount₂ = M.legCount₃ := by
  rw [legCount₁_def, legCount₂_def, legCount₃_def] at h ⊢
  rcases M.no_contractible_loops with ⟨⟨_, _, _⟩, _⟩; omega

end ThreePuncturedMapConfig

/-- **Uniqueness of the Three-Punctured Combinatorial Map (`main-text.tex:186, 219`)**:
any two non-crossing contractible-loop-free combinatorial maps on the 3-punctured sphere with
identical leg counts `(k₁, k₂, k₃)` are equal. -/
theorem threePuncturedMap_unique {M₁ M₂ : ThreePuncturedMapConfig}
    (h₁ : M₁.legCount₁ = M₂.legCount₁)
    (h₂ : M₁.legCount₂ = M₂.legCount₂)
    (h₃ : M₁.legCount₃ = M₂.legCount₃) :
    M₁ = M₂ := by
  by_cases hex₁ : M₁.legCount₂ + M₁.legCount₃ < M₁.legCount₁
  · have hex₁' : M₂.legCount₂ + M₂.legCount₃ < M₂.legCount₁ := by omega
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := M₁.selfLoop_decomposition_of_excess₁ hex₁
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := M₂.selfLoop_decomposition_of_excess₁ hex₁'
    ext <;> omega
  · by_cases hex₂ : M₁.legCount₁ + M₁.legCount₃ < M₁.legCount₂
    · have hex₂' : M₂.legCount₁ + M₂.legCount₃ < M₂.legCount₂ := by omega
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := M₁.selfLoop_decomposition_of_excess₂ hex₂
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := M₂.selfLoop_decomposition_of_excess₂ hex₂'
      ext <;> omega
    · by_cases hex₃ : M₁.legCount₁ + M₁.legCount₂ < M₁.legCount₃
      · have hex₃' : M₂.legCount₁ + M₂.legCount₂ < M₂.legCount₃ := by omega
        obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := M₁.selfLoop_decomposition_of_excess₃ hex₃
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := M₂.selfLoop_decomposition_of_excess₃ hex₃'
        ext <;> omega
      · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ :=
          M₁.no_selfLoops_of_triangle (by omega) (by omega) (by omega)
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ :=
          M₂.no_selfLoops_of_triangle (by omega) (by omega) (by omega)
        ext <;> omega

/-- Explicit canonical three-punctured combinatorial map realizing any triple `(k₁, k₂, k₃)` of
leg counts satisfying the handshake parity condition `Even (k₁ + k₂ + k₃)`. -/
def canonicalThreePuncturedMap (k₁ k₂ k₃ : ℕ) (_heven : Even (k₁ + k₂ + k₃)) :
    ThreePuncturedMapConfig :=
  if _h₁ : k₂ + k₃ < k₁ then
    { e₁₂ := k₂, e₂₃ := 0, e₃₁ := k₃, l₁ := (k₁ - (k₂ + k₃)) / 2, l₂ := 0, l₃ := 0
      no_contractible_loops := ⟨⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ }
  else if _h₂ : k₁ + k₃ < k₂ then
    { e₁₂ := k₁, e₂₃ := k₃, e₃₁ := 0, l₁ := 0, l₂ := (k₂ - (k₁ + k₃)) / 2, l₃ := 0
      no_contractible_loops := ⟨⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ }
  else if _h₃ : k₁ + k₂ < k₃ then
    { e₁₂ := 0, e₂₃ := k₂, e₃₁ := k₁, l₁ := 0, l₂ := 0, l₃ := (k₃ - (k₁ + k₂)) / 2
      no_contractible_loops := ⟨⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ }
  else
    { e₁₂ := (k₁ + k₂ - k₃) / 2, e₂₃ := (k₂ + k₃ - k₁) / 2, e₃₁ := (k₃ + k₁ - k₂) / 2
      l₁ := 0, l₂ := 0, l₃ := 0
      no_contractible_loops := ⟨⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ }

@[simp] theorem canonicalThreePuncturedMap_legCount₁ (k₁ k₂ k₃ : ℕ) (heven : Even (k₁ + k₂ + k₃)) :
    (canonicalThreePuncturedMap k₁ k₂ k₃ heven).legCount₁ = k₁ := by
  rcases heven with ⟨m, hm⟩; unfold canonicalThreePuncturedMap
  split_ifs with h₁ h₂ h₃ <;> simp only [ThreePuncturedMapConfig.legCount₁_def] <;> omega

@[simp] theorem canonicalThreePuncturedMap_legCount₂ (k₁ k₂ k₃ : ℕ) (heven : Even (k₁ + k₂ + k₃)) :
    (canonicalThreePuncturedMap k₁ k₂ k₃ heven).legCount₂ = k₂ := by
  rcases heven with ⟨m, hm⟩; unfold canonicalThreePuncturedMap
  split_ifs with h₁ h₂ h₃ <;> simp only [ThreePuncturedMapConfig.legCount₂_def] <;> omega

@[simp] theorem canonicalThreePuncturedMap_legCount₃ (k₁ k₂ k₃ : ℕ) (heven : Even (k₁ + k₂ + k₃)) :
    (canonicalThreePuncturedMap k₁ k₂ k₃ heven).legCount₃ = k₃ := by
  rcases heven with ⟨m, hm⟩; unfold canonicalThreePuncturedMap
  split_ifs with h₁ h₂ h₃ <;> simp only [ThreePuncturedMapConfig.legCount₃_def] <;> omega

/-- Every three-punctured map configuration equals `canonicalThreePuncturedMap` applied to its
own leg counts. -/
theorem ThreePuncturedMapConfig.eq_canonicalThreePuncturedMap (M : ThreePuncturedMapConfig) :
    M = canonicalThreePuncturedMap M.legCount₁ M.legCount₂ M.legCount₃ M.handshake_even :=
  threePuncturedMap_unique (canonicalThreePuncturedMap_legCount₁ _ _ _ _).symm
    (canonicalThreePuncturedMap_legCount₂ _ _ _ _).symm
    (canonicalThreePuncturedMap_legCount₃ _ _ _ _).symm

/-- **Existence and Uniqueness**: for any triple
`(k₁, k₂, k₃)` of leg numbers with `Even (k₁ + k₂ + k₃)`, there exists a unique non-crossing
three-punctured combinatorial map realizing `(k₁, k₂, k₃)`. -/
theorem existsUnique_threePuncturedMap {k₁ k₂ k₃ : ℕ} (heven : Even (k₁ + k₂ + k₃)) :
    ∃! M : ThreePuncturedMapConfig,
      M.legCount₁ = k₁ ∧ M.legCount₂ = k₂ ∧ M.legCount₃ = k₃ := by
  refine ⟨canonicalThreePuncturedMap k₁ k₂ k₃ heven,
    ⟨canonicalThreePuncturedMap_legCount₁ _ _ _ _,
     canonicalThreePuncturedMap_legCount₂ _ _ _ _,
     canonicalThreePuncturedMap_legCount₃ _ _ _ _⟩, ?_⟩
  rintro M ⟨h₁, h₂, h₃⟩
  exact threePuncturedMap_unique
    (h₁.trans (canonicalThreePuncturedMap_legCount₁ _ _ _ _).symm)
    (h₂.trans (canonicalThreePuncturedMap_legCount₂ _ _ _ _).symm)
    (h₃.trans (canonicalThreePuncturedMap_legCount₃ _ _ _ _).symm)

/-- Every admissible triple of primary fields `ThreePointAdmissible V₁ V₂ V₃` determines a
unique three-punctured combinatorial map with leg counts `(V₁.twoR, V₂.twoR, V₃.twoR)`. -/
theorem existsUnique_map_of_threePointAdmissible {V₁ V₂ V₃ : PrimaryLabel}
    (h : ThreePointAdmissible V₁ V₂ V₃) :
    ∃! M : ThreePuncturedMapConfig,
      M.legCount₁ = V₁.twoR ∧ M.legCount₂ = V₂.twoR ∧ M.legCount₃ = V₃.twoR :=
  existsUnique_threePuncturedMap h.1

/-- First diagram in `\label{fig:cmaps}` (lines 189–197): `(3, 3, 2)` legs realized by
`e₁₂ = 2, e₂₃ = 1, e₃₁ = 1, l₁ = l₂ = l₃ = 0`. -/
def threePuncturedMap_3_3_2 : ThreePuncturedMapConfig where
  e₁₂ := 2; e₂₃ := 1; e₃₁ := 1; l₁ := 0; l₂ := 0; l₃ := 0
  no_contractible_loops := ⟨⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem threePuncturedMap_3_3_2_legCount₁ : threePuncturedMap_3_3_2.legCount₁ = 3 := rfl
@[simp] theorem threePuncturedMap_3_3_2_legCount₂ : threePuncturedMap_3_3_2.legCount₂ = 3 := rfl
@[simp] theorem threePuncturedMap_3_3_2_legCount₃ : threePuncturedMap_3_3_2.legCount₃ = 2 := rfl
theorem threePuncturedMap_3_3_2_eq_canonical :
    threePuncturedMap_3_3_2 =
      canonicalThreePuncturedMap 3 3 2 threePuncturedMap_3_3_2.handshake_even :=
  threePuncturedMap_3_3_2.eq_canonicalThreePuncturedMap

/-- Second diagram in `\label{fig:cmaps}` (lines 199–206): `(4, 1, 1)` legs realized by
`l₁ = 1, e₁₂ = 1, e₃₁ = 1, e₂₃ = l₂ = l₃ = 0` (one separating self-loop around puncture `1`). -/
def threePuncturedMap_4_1_1 : ThreePuncturedMapConfig where
  e₁₂ := 1; e₂₃ := 0; e₃₁ := 1; l₁ := 1; l₂ := 0; l₃ := 0
  no_contractible_loops := ⟨⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

@[simp] theorem threePuncturedMap_4_1_1_legCount₁ : threePuncturedMap_4_1_1.legCount₁ = 4 := rfl
@[simp] theorem threePuncturedMap_4_1_1_legCount₂ : threePuncturedMap_4_1_1.legCount₂ = 1 := rfl
@[simp] theorem threePuncturedMap_4_1_1_legCount₃ : threePuncturedMap_4_1_1.legCount₃ = 1 := rfl
theorem threePuncturedMap_4_1_1_eq_canonical :
    threePuncturedMap_4_1_1 =
      canonicalThreePuncturedMap 4 1 1 threePuncturedMap_4_1_1.handshake_even :=
  threePuncturedMap_4_1_1.eq_canonicalThreePuncturedMap

/-- Third diagram in `\label{fig:cmaps}` (lines 208–216): `(6, 2, 0)` legs realized by
`l₁ = 2, e₁₂ = 2, e₃₁ = e₂₃ = l₂ = l₃ = 0` (two separating self-loops at puncture `1` enclosing
the `0`-leg puncture `3`). -/
def threePuncturedMap_6_2_0 : ThreePuncturedMapConfig where
  e₁₂ := 2; e₂₃ := 0; e₃₁ := 0; l₁ := 2; l₂ := 0; l₃ := 0
  no_contractible_loops := ⟨⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

@[simp] theorem threePuncturedMap_6_2_0_legCount₁ : threePuncturedMap_6_2_0.legCount₁ = 6 := rfl
@[simp] theorem threePuncturedMap_6_2_0_legCount₂ : threePuncturedMap_6_2_0.legCount₂ = 2 := rfl
@[simp] theorem threePuncturedMap_6_2_0_legCount₃ : threePuncturedMap_6_2_0.legCount₃ = 0 := rfl
theorem threePuncturedMap_6_2_0_eq_canonical :
    threePuncturedMap_6_2_0 =
      canonicalThreePuncturedMap 6 2 0 threePuncturedMap_6_2_0.handshake_even :=
  threePuncturedMap_6_2_0.eq_canonicalThreePuncturedMap

end ThreePunctured

/-! ### 2. Four-Punctured 2-Leg Map Classification -/

section FourPunctured

/-- On four punctures `{z₁, z₂, z₃, z₄}` where each puncture has degree `2`, any self-loop
`l i > 0` at puncture `i` consumes both legs of `i`, isolating `i` from the other three
punctures (`adj i j = 0` for all `j`); consequently, any self-loop configuration on 4 degree-2
punctures forces an isolated (contractible) self-loop component. -/
theorem no_separating_selfLoop_on_four_punctures
    (l : Fin 4 → ℕ) (adj : Fin 4 → Fin 4 → ℕ)
    (hdeg : ∀ i, 2 * l i + ∑ j : Fin 4, adj i j = 2)
    (hi : ∃ i, 0 < l i) :
    ∃ u : Fin 4, l u = 1 ∧ ∀ j : Fin 4, adj u j = 0 := by
  rcases hi with ⟨i, hli⟩
  have hdi := hdeg i
  have hli1 : l i = 1 := by omega
  refine ⟨i, hli1, fun j ↦ ?_⟩
  have hsum0 : ∑ k : Fin 4, adj i k = 0 := by omega
  rw [Fin.sum_univ_four] at hsum0
  fin_cases j <;> dsimp at hsum0 ⊢ <;> omega

/-- Loopless 2-regular combinatorial map on four punctures `{z₁, z₂, z₃, z₄}` (`Fin 4`, with
`0, 1, 2, 3` indexing `z₁, z₂, z₃, z₄`), representing the connectivity patterns of the
four-point function `\langle V_{(1,0)}(z_1) V_{(1,0)}(z_2) V_{(1,0)}(z_3) V_{(1,0)}(z_4)\rangle`
(`\label{diag}`, lines 448–502). -/
@[ext]
structure FourPuncturedTwoLegMap where
  /-- Symmetric multiplicity of edges between punctures `i` and `j`. -/
  adj : Fin 4 → Fin 4 → ℕ
  /-- Symmetry of undirected edge multiplicities. -/
  symm : ∀ i j, adj i j = adj j i
  /-- Absence of contractible self-loops. -/
  loopless : ∀ i, adj i i = 0
  /-- Each of the four punctures `V_{(1,0)}` contributes `2r = 2` legs. -/
  two_regular : ∀ i, ∑ j : Fin 4, adj i j = 2

/-- Enumeration of the six planar combinatorial maps with four 2-leg punctures:
three disjoint pairs of 2-cycles (`pair12_34`, `pair14_23`, `pair13_24`) and three unoriented
4-cycles (`cycle1234`, `cycle1324`, `cycle1243`). -/
inductive FourPuncturedTwoLegClass
  | pair12_34 | pair14_23 | pair13_24 | cycle1234 | cycle1324 | cycle1243
  deriving DecidableEq

namespace FourPuncturedTwoLegClass

/-- Whether the map consists of two disjoint 2-cycles (double edges). -/
def isTwoCyclePair : FourPuncturedTwoLegClass → Bool
  | pair12_34 | pair14_23 | pair13_24 => true
  | cycle1234 | cycle1324 | cycle1243 => false

/-- Whether the map forms a single Hamiltonian 4-cycle through all four punctures. -/
def isFourCycle : FourPuncturedTwoLegClass → Bool
  | pair12_34 | pair14_23 | pair13_24 => false
  | cycle1234 | cycle1324 | cycle1243 => true

@[simp]
theorem not_isTwoCyclePair_iff_isFourCycle (c : FourPuncturedTwoLegClass) :
    (!c.isTwoCyclePair) = c.isFourCycle := by cases c <;> rfl

/-- Adjacency multiplicity function on `Fin 4` for each of the 6 classes in `\label{diag}`. -/
def adjFn : FourPuncturedTwoLegClass → Fin 4 → Fin 4 → ℕ
  | pair12_34 => fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2 else 0
  | pair14_23 => fun i j ↦
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 0
  | pair13_24 => fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 else 0
  | cycle1234 => fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
         (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 1 else 0
  | cycle1324 => fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
         (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 1 else 0
  | cycle1243 => fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
         (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then 1 else 0

/-- Construct the concrete `FourPuncturedTwoLegMap` for each class in `\label{diag}`. -/
def toMap (c : FourPuncturedTwoLegClass) : FourPuncturedTwoLegMap where
  adj := c.adjFn
  symm i j := by cases c <;> fin_cases i <;> fin_cases j <;> rfl
  loopless i := by cases c <;> fin_cases i <;> rfl
  two_regular i := by cases c <;> fin_cases i <;> decide

end FourPuncturedTwoLegClass

namespace FourPuncturedTwoLegMap

/-- Classify an arbitrary `FourPuncturedTwoLegMap` by edge multiplicities at `z₁` (`0 : Fin 4`). -/
def classify (G : FourPuncturedTwoLegMap) : FourPuncturedTwoLegClass :=
  if G.adj 0 1 = 2 then .pair12_34
  else if G.adj 0 3 = 2 then .pair14_23
  else if G.adj 0 2 = 2 then .pair13_24
  else if G.adj 0 2 = 0 then .cycle1234
  else if G.adj 0 1 = 0 then .cycle1324
  else .cycle1243

@[simp] theorem classify_toMap (c : FourPuncturedTwoLegClass) : c.toMap.classify = c := by
  cases c <;> decide

@[simp] theorem toMap_classify (G : FourPuncturedTwoLegMap) : G.classify.toMap = G := by
  have h00 := G.loopless 0; have h11 := G.loopless 1
  have h22 := G.loopless 2; have h33 := G.loopless 3
  have hs01 := G.symm 0 1; have hs02 := G.symm 0 2; have hs03 := G.symm 0 3
  have hs12 := G.symm 1 2; have hs13 := G.symm 1 3; have hs23 := G.symm 2 3
  have hd0 := G.two_regular 0; have hd1 := G.two_regular 1
  have hd2 := G.two_regular 2; have hd3 := G.two_regular 3
  rw [Fin.sum_univ_four] at hd0 hd1 hd2 hd3
  unfold classify
  split_ifs with h1 h2 h3 h4 h5 <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [FourPuncturedTwoLegClass.toMap, FourPuncturedTwoLegClass.adjFn] <;> omega)

/-- Every four-punctured 2-leg map has `4` edges in total (`∑ i, ∑ j, adj i j = 8`). -/
theorem sum_adj_eq_eight (G : FourPuncturedTwoLegMap) :
    ∑ i : Fin 4, ∑ j : Fin 4, G.adj i j = 8 := by simp [G.two_regular]

/-- Structural dichotomy: every `FourPuncturedTwoLegMap` is either one of the 3 disjoint pairs
of 2-cycles (having a double edge `adj i j = 2`) or one of the 3 simple 4-cycles
(`adj i j ≤ 1` for all `i, j`). -/
theorem dichotomy (G : FourPuncturedTwoLegMap) :
    (G.classify.isTwoCyclePair = true ∧ ∃ i j, i ≠ j ∧ G.adj i j = 2) ∨
      (G.classify.isFourCycle = true ∧ ∀ i j, G.adj i j ≤ 1) := by
  rw [← G.toMap_classify]
  cases hc : G.classify
  · exact Or.inl ⟨rfl, ⟨0, 1, by decide, rfl⟩⟩
  · exact Or.inl ⟨rfl, ⟨0, 3, by decide, rfl⟩⟩
  · exact Or.inl ⟨rfl, ⟨0, 2, by decide, rfl⟩⟩
  · refine Or.inr ⟨rfl, fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j <;> decide
  · refine Or.inr ⟨rfl, fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j <;> decide
  · refine Or.inr ⟨rfl, fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j <;> decide

end FourPuncturedTwoLegMap

/-- Explicit bijection `FourPuncturedTwoLegMap ≃ FourPuncturedTwoLegClass`. -/
def fourPuncturedTwoLeg_equiv_class : FourPuncturedTwoLegMap ≃ FourPuncturedTwoLegClass where
  toFun := FourPuncturedTwoLegMap.classify
  invFun := FourPuncturedTwoLegClass.toMap
  left_inv := FourPuncturedTwoLegMap.toMap_classify
  right_inv := FourPuncturedTwoLegMap.classify_toMap

/-- Explicit enumeration `FourPuncturedTwoLegClass ≃ Fin 6`. -/
def fourPuncturedTwoLegClass_equiv_fin6 : FourPuncturedTwoLegClass ≃ Fin 6 where
  toFun
    | .pair12_34 => 0 | .pair14_23 => 1 | .pair13_24 => 2
    | .cycle1234 => 3 | .cycle1324 => 4 | .cycle1243 => 5
  invFun
    | ⟨0, _⟩ => .pair12_34 | ⟨1, _⟩ => .pair14_23 | ⟨2, _⟩ => .pair13_24
    | ⟨3, _⟩ => .cycle1234 | ⟨4, _⟩ => .cycle1324 | ⟨5, _⟩ => .cycle1243
  left_inv c := by cases c <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Explicit bijection `FourPuncturedTwoLegMap ≃ Fin 6` proving that there are exactly `6`
four-punctured 2-leg combinatorial maps (`\label{diag}`, line 448). -/
def fourPuncturedTwoLeg_equiv_fin6 : FourPuncturedTwoLegMap ≃ Fin 6 :=
  fourPuncturedTwoLeg_equiv_class.trans fourPuncturedTwoLegClass_equiv_fin6

/-- Computable `Fintype` instance on `FourPuncturedTwoLegClass`. -/
@[instance_reducible] def instFintypeFourPuncturedTwoLegClass : Fintype FourPuncturedTwoLegClass :=
  Fintype.ofEquiv (Fin 6) fourPuncturedTwoLegClass_equiv_fin6.symm

/-- Computable `Fintype` instance on `FourPuncturedTwoLegMap`. -/
@[instance_reducible] def instFintypeFourPuncturedTwoLegMap : Fintype FourPuncturedTwoLegMap :=
  Fintype.ofEquiv (Fin 6) fourPuncturedTwoLeg_equiv_fin6.symm

attribute [local instance] instFintypeFourPuncturedTwoLegClass instFintypeFourPuncturedTwoLegMap

/-- There are exactly 6 combinatorial map classes in `FourPuncturedTwoLegClass`. -/
theorem card_fourPuncturedTwoLegClass : Fintype.card FourPuncturedTwoLegClass = 6 := by
  rw [Fintype.card_congr fourPuncturedTwoLegClass_equiv_fin6, Fintype.card_fin]

/-- The cardinality of `FourPuncturedTwoLegMap` is `6`. -/
theorem card_fourPuncturedTwoLegMap : Fintype.card FourPuncturedTwoLegMap = 6 := by
  rw [Fintype.card_congr fourPuncturedTwoLeg_equiv_fin6, Fintype.card_fin]

end FourPunctured

/-! ### 3. Spherical Ribbon Graph Realization of the 4-Cycle Map -/

section FourCycleSpherical

/-- Vertex rotation involution `(0 7)(1 2)(3 4)(5 6)` on the `8` darts of the 4-cycle
`z₁ — z₂ — z₃ — z₄ — z₁` (the fourth diagram in `\label{diag}`, lines 479–486). -/
def fourCycleRot : Equiv.Perm (Fin 8) :=
  Function.Involutive.toPerm
    (fun d : Fin 8 ↦ match d with
      | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 4
      | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 0)
    (fun d ↦ by fin_cases d <;> rfl)

/-- Edge-reversal fixed-point-free involution `(0 1)(2 3)(4 5)(6 7)` pairing the two darts of
each edge of the 4-cycle. -/
def fourCycleEdgeRev : Equiv.Perm (Fin 8) :=
  Function.Involutive.toPerm
    (fun d : Fin 8 ↦ match d with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2
      | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 6)
    (fun d ↦ by fin_cases d <;> rfl)

/-- Concrete `PaperLib.RibbonGraph` realizing the 4-cycle planar combinatorial map. -/
def fourCycleRibbonGraph : RibbonGraph.{0} where
  D := Fin 8; fintypeD := inferInstance; decidableEqD := inferInstance
  rot := fourCycleRot; edgeRev := fourCycleEdgeRev
  isPerfectMatching_edgeRev := isPerfectMatching_iff.mpr
    ⟨fun d ↦ by fin_cases d <;> rfl, fun d ↦ by fin_cases d <;> decide⟩

/-- The 4-cycle ribbon graph has `4` vertices. -/
theorem fourCycleRibbonGraph_vertexCount : fourCycleRibbonGraph.vertexCount = 4 := by decide

/-- The 4-cycle ribbon graph has `4` edges. -/
theorem fourCycleRibbonGraph_edgeCount : fourCycleRibbonGraph.edgeCount = 4 := by decide

/-- The 4-cycle ribbon graph has `2` faces (the interior and exterior of the cycle). -/
theorem fourCycleRibbonGraph_faceCount : fourCycleRibbonGraph.faceCount = 2 := by decide

/-- The 4-cycle ribbon graph has Euler characteristic `χ = V - E + F = 2`. -/
theorem fourCycleRibbonGraph_eulerChar : fourCycleRibbonGraph.eulerChar = 2 := by
  rw [fourCycleRibbonGraph.eulerChar_def, fourCycleRibbonGraph_vertexCount,
    fourCycleRibbonGraph_edgeCount, fourCycleRibbonGraph_faceCount]; norm_num

/-- The 4-cycle ribbon graph has genus `0`. -/
theorem fourCycleRibbonGraph_genus : fourCycleRibbonGraph.genus = 0 := by
  rw [fourCycleRibbonGraph.genus_def, fourCycleRibbonGraph_eulerChar]; norm_num

private lemma fourCycle_reaches_zero (d : Fin 8) :
    ∃ g : fourCycleRibbonGraph.monodromyGroup,
      (g.1 : Equiv.Perm (Fin 8)) d = (0 : Fin 8) := by
  let r := fourCycleRibbonGraph.rot
  let e := fourCycleRibbonGraph.edgeRev
  have hr : r ∈ fourCycleRibbonGraph.monodromyGroup := fourCycleRibbonGraph.rot_mem_monodromyGroup
  have he : e ∈ fourCycleRibbonGraph.monodromyGroup :=
    fourCycleRibbonGraph.edgeRev_mem_monodromyGroup
  fin_cases d
  · exact ⟨1, rfl⟩
  · exact ⟨⟨e, he⟩, rfl⟩
  · exact ⟨⟨e * r, mul_mem he hr⟩, rfl⟩
  · exact ⟨⟨e * r * e, mul_mem (mul_mem he hr) he⟩, rfl⟩
  · exact ⟨⟨e * r * e * r, mul_mem (mul_mem (mul_mem he hr) he) hr⟩, rfl⟩
  · exact ⟨⟨e * r * e * r * e, mul_mem (mul_mem (mul_mem (mul_mem he hr) he) hr) he⟩, rfl⟩
  · exact ⟨⟨r * e, mul_mem hr he⟩, rfl⟩
  · exact ⟨⟨r, hr⟩, rfl⟩

/-- The 4-cycle ribbon graph is connected. -/
theorem fourCycleRibbonGraph_isConnected : fourCycleRibbonGraph.IsConnected := by
  refine fourCycleRibbonGraph.isConnected_iff.mpr ⟨⟨(0 : Fin 8)⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx⟩ := fourCycle_reaches_zero x
  obtain ⟨gy, hgy⟩ := fourCycle_reaches_zero y
  refine ⟨gy⁻¹ * gx, ?_⟩
  change (gy.1⁻¹ * gx.1 : Equiv.Perm (Fin 8)) x = y
  rw [Equiv.Perm.mul_apply, hgx, ← hgy]
  exact gy.1.symm_apply_apply y

/-- The 4-cycle ribbon graph is planar (`IsConnected ∧ genus = 0`). -/
theorem fourCycleRibbonGraph_isPlanar : fourCycleRibbonGraph.IsPlanar :=
  fourCycleRibbonGraph.isPlanar_iff.mpr
    ⟨fourCycleRibbonGraph_isConnected, fourCycleRibbonGraph_genus⟩

/-- Concrete `CombinatorialMap.SphericalGraph` for the 4-cycle (`V = 4, E = 4, F = 2, χ = 2`). -/
def fourCycleSphericalGraph : SphericalGraph.{0} where
  map := fourCycleRibbonGraph
  isPlanar := fourCycleRibbonGraph_isPlanar

@[simp]
theorem fourCycleSphericalGraph_map : fourCycleSphericalGraph.map = fourCycleRibbonGraph := rfl

theorem fourCycleSphericalGraph_euler_formula :
    fourCycleSphericalGraph.map.vertexCount + fourCycleSphericalGraph.map.faceCount =
      fourCycleSphericalGraph.map.edgeCount + 2 :=
  fourCycleSphericalGraph.euler_formula
end FourCycleSpherical
end Papers.arxiv_2604_05503
