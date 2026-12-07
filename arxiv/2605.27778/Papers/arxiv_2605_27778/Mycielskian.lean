module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Chung and Mike Krebs, "Dimensions
   of Mycielskians of cycles", arXiv:2605.27778v1 (2026-05-26), https://arxiv.org/abs/2605.27778v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2605_27778.Dimension

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Mycielskian Construction, Examples, and Three-Dimensional Upper Bound

Formalizes the Mycielskian graph construction $M(G)$ (`SimpleGraph.mycielskian`), establishes its
structural properties (decidable adjacency, canonical embedding $G \hookrightarrow_g M(G)$,
dimension monotonicity $\dim(G) \le \dim(M(G))$, preservation of triangle-freeness, and the exact
chromatic step property for $(k + 1)$-colorability of $M(G)$ vs $k$-colorability of $G$), and
proves the remaining Section 1.3 and Section 2.1 results of `arXiv:2605.27778`:

- **Definition 1.4**: `SimpleGraph.mycielskian` on `Option (V × Fin 2)`.
- **Example 1.5 (`Ex-C-5`)**: the Mycielski–Grötzsch graph $M(C_5)$ is triangle-free and has
  chromatic number $4$ (`SimpleGraph.cliqueFree_three_mycielskian_cycleGraph_five`,
  `SimpleGraph.chromaticNumber_mycielskian_cycleGraph_five`).
- **Example 1.6 (`Ex-C-10`)**: explicit unit-distance embedding of $M(C_{10})$ in $\mathbb{R}^2$
  using $F \mapsto 0$, $A'_j \mapsto e^{\pi i j / 5}$, $A_j \mapsto \phi e^{\pi i j / 5}$, giving
  $\dim(M(C_{10})) = 2$ (`SimpleGraph.mycielskianCycleTenUnitDistEmbeddingPlane`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_ten`).
- **Lemma 2.1 (`lem:upper-bound`)**: for every integer $n \ge 3$, $\dim(M(C_n)) \le 3$
  (`SimpleGraph.isUnitDistRealizable_mycielskian_cycleGraph_three_space`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_le_three`), proved via a star-polygon three-layer
  embedding in $\mathbb{R}^3$.

## Main declarations

- `SimpleGraph.mycielskian`, `SimpleGraph.instDecidableRelMycielskianAdj`,
  `SimpleGraph.mycielskian_def`, `SimpleGraph.mycielskian_adj_none_none`,
  `SimpleGraph.mycielskian_adj_none_some`, `SimpleGraph.mycielskian_adj_some_none`,
  `SimpleGraph.mycielskian_adj_some_some`
- `SimpleGraph.mycielskianEmbedding`, `SimpleGraph.unitDim_le_mycielskian`,
  `SimpleGraph.two_le_unitDim_mycielskian_cycleGraph`
- `SimpleGraph.CliqueFree.mycielskian`, `SimpleGraph.colorable_succ_mycielskian_iff`,
  `SimpleGraph.chromaticNumber_mycielskian_cycleGraph_of_odd`,
  `SimpleGraph.cliqueFree_three_mycielskian_cycleGraph_five`,
  `SimpleGraph.chromaticNumber_mycielskian_cycleGraph_five`
- `SimpleGraph.dist_sq_planeCirclePoint_polar`, `SimpleGraph.norm_planeCirclePoint`,
  `SimpleGraph.spaceCirclePoint`, `SimpleGraph.dist_sq_spaceCirclePoint`,
  `SimpleGraph.spaceCirclePoint_eq_iff`
- `SimpleGraph.mycielskianCycleTenUnitDistEmbeddingPlane`,
  `SimpleGraph.isUnitDistRealizable_mycielskian_cycleGraph_ten_plane`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_ten`
- `SimpleGraph.mycielskianCycleGraphUnitDistEmbeddingThree`,
  `SimpleGraph.isUnitDistRealizable_mycielskian_cycleGraph_three_space`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_le_three`

## Source correspondence

- `main.tex`:
  - Definition 1.4 (lines 209–211): `SimpleGraph.mycielskian`.
  - Example 1.5 (`\label{Ex-C-5}`, lines 274–275):
    `SimpleGraph.cliqueFree_three_mycielskian_cycleGraph_five`,
    `SimpleGraph.chromaticNumber_mycielskian_cycleGraph_five`.
  - Example 1.6 (`\label{Ex-C-10}`, lines 276–277):
    `SimpleGraph.mycielskianCycleTenUnitDistEmbeddingPlane`,
    `SimpleGraph.unitDim_mycielskian_cycleGraph_ten`.
  - Lemma 2.1 (`\label{lem:upper-bound}`, line 283):
    `SimpleGraph.unitDim_mycielskian_cycleGraph_le_three`.
  - Section 2 lower bound remark (line 364):
    `Papers.arxiv_2605_27778.two_le_unitDim_mycielskian_cycleGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27778

open SimpleGraph

/-! ### Definition 1.4: The Mycielskian of a simple graph -/

section MycielskianDef

/-- The Mycielskian `M(G)` of a simple graph `G` on `V`, with vertex set `Option (V × Fin 2)`
representing `{F} ∪ (V × {0, 1})` (`none` for `F`, `some (a, 0)` for the shadow vertex `A'_a`, and
`some (a, 1)` for the original vertex `A_a`). For adjacent `a, b` in `G`, `some (a, 0)` is adjacent
to `some (b, 1)` and `some (a, 1)` is adjacent to `some (b, 1)`; in addition, `none` is adjacent
to `some (a, 0)` for every `a : V`. -/
def mycielskian {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option (V × Fin 2)) where
  Adj
    | none, none => False
    | none, some (_, i) => i = 0
    | some (_, i), none => i = 0
    | some (a, i), some (b, j) => (i = 1 ∨ j = 1) ∧ G.Adj a b
  symm := ⟨by
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ by
    rcases v with _ | ⟨a, i⟩
    · exact h
    · exact G.loopless.irrefl a h.2⟩

/-- Decidability of adjacency in `mycielskian G`. -/
instance instDecidableRelMycielskianAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (mycielskian G).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some (_, i) => inferInstanceAs (Decidable (i = 0))
  | some (_, i), none => inferInstanceAs (Decidable (i = 0))
  | some (a, i), some (b, j) => inferInstanceAs (Decidable ((i = 1 ∨ j = 1) ∧ G.Adj a b))

/-- Definitional expansion of `mycielskian`. -/
theorem mycielskian_def {V : Type*} (G : SimpleGraph V) :
    mycielskian G =
      { Adj := fun u v ↦ match u, v with
          | none, none => False
          | none, some (_, i) => i = 0
          | some (_, i), none => i = 0
          | some (a, i), some (b, j) => (i = 1 ∨ j = 1) ∧ G.Adj a b
        symm := ⟨by
          rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) h
          · exact h
          · exact h
          · exact h
          · exact ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun v h ↦ by
          rcases v with _ | ⟨a, i⟩
          · exact h
          · exact G.loopless.irrefl a h.2⟩ } := rfl

variable {V : Type*} {G : SimpleGraph V}

/-- No self-loop at the apex `none` (`F`) in `mycielskian G`. -/
theorem mycielskian_adj_none_none : (mycielskian G).Adj none none ↔ False := Iff.rfl

/-- `none` (`F`) is adjacent to `some (a, i)` in `mycielskian G` iff `i = 0`. -/
@[simp, grind =]
theorem mycielskian_adj_none_some (a : V) (i : Fin 2) :
    (mycielskian G).Adj none (some (a, i)) ↔ i = 0 := Iff.rfl

/-- `some (a, i)` is adjacent to `none` (`F`) in `mycielskian G` iff `i = 0`. -/
@[simp, grind =]
theorem mycielskian_adj_some_none (a : V) (i : Fin 2) :
    (mycielskian G).Adj (some (a, i)) none ↔ i = 0 := Iff.rfl

/-- `some (a, i)` and `some (b, j)` are adjacent in `mycielskian G` iff `i = 1 ∨ j = 1` and
`G.Adj a b`. -/
@[simp, grind =]
theorem mycielskian_adj_some_some (a b : V) (i j : Fin 2) :
    (mycielskian G).Adj (some (a, i)) (some (b, j)) ↔ (i = 1 ∨ j = 1) ∧ G.Adj a b := Iff.rfl

variable (G)

/-- Induced graph embedding `G ↪g mycielskian G` sending `a ↦ some (a, 1)`. -/
@[simps]
def mycielskianEmbedding : G ↪g mycielskian G where
  toEmbedding :=
    ⟨fun a ↦ some (a, 1), fun _ _ h ↦ by injection h with h'; exact congrArg Prod.fst h'⟩
  map_rel_iff' {a b} := by
    change (mycielskian G).Adj (some (a, 1)) (some (b, 1)) ↔ G.Adj a b
    simp [mycielskian_adj_some_some]

/-- Monotonicity of unit-distance dimension under the Mycielskian construction:
`unitDim G ≤ unitDim (mycielskian G)` for every finite simple graph `G`. -/
theorem unitDim_le_mycielskian [Finite V] : unitDim G ≤ unitDim (mycielskian G) :=
  unitDim_le_of_isContained ⟨(mycielskianEmbedding G).toCopy⟩

/-- For every integer `n ≥ 3`, `2 ≤ unitDim (mycielskian (cycleGraph n))`. -/
theorem two_le_unitDim_mycielskian_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ unitDim (mycielskian (cycleGraph n)) := by
  calc
    2 = unitDim (cycleGraph n) := (unitDim_cycleGraph hn).symm
    _ ≤ unitDim (mycielskian (cycleGraph n)) := unitDim_le_mycielskian (cycleGraph n)

end MycielskianDef

/-! ### Triangle-freeness, Mycielski chromatic step, and Example 1.5 (`M(C_5)`) -/

section ChromaticAndGrotzsch

variable {V : Type*} {G : SimpleGraph V}

/-- The Mycielskian preserves triangle-freeness: if `G.CliqueFree 3`, then
`(mycielskian G).CliqueFree 3`. -/
theorem CliqueFree.mycielskian (hG : G.CliqueFree 3) : (mycielskian G).CliqueFree 3 := by
  classical
  intro s hs
  rw [isNClique_iff] at hs
  rcases hs with ⟨hpair, hcard⟩
  have hnmem : none ∉ s := by
    intro hnone
    have hs' : (s.erase none).card = 2 := by
      rw [Finset.card_erase_of_mem hnone, hcard]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.erase none).card)
    have hu_mem : u ∈ s := Finset.mem_of_mem_erase hu
    have hv_mem : v ∈ s := Finset.mem_of_mem_erase hv
    have hu_ne : u ≠ none := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ none := (Finset.mem_erase.mp hv).1
    obtain ⟨⟨a, i⟩, ha⟩ := Option.ne_none_iff_exists'.mp hu_ne
    obtain ⟨⟨b, j⟩, hb⟩ := Option.ne_none_iff_exists'.mp hv_ne
    have hadj_none_u : (Papers.arxiv_2605_27778.mycielskian G).Adj none u :=
      hpair hnone hu_mem hu_ne.symm
    have hadj_none_v : (Papers.arxiv_2605_27778.mycielskian G).Adj none v :=
      hpair hnone hv_mem hv_ne.symm
    have hadj_uv : (Papers.arxiv_2605_27778.mycielskian G).Adj u v := hpair hu_mem hv_mem huv
    rw [ha] at hadj_none_u hadj_uv
    rw [hb] at hadj_none_v hadj_uv
    have hi0 : i = 0 := (mycielskian_adj_none_some a i).mp hadj_none_u
    have hj0 : j = 0 := (mycielskian_adj_none_some b j).mp hadj_none_v
    have hij := ((mycielskian_adj_some_some a b i j).mp hadj_uv).1
    subst hi0; subst hj0
    rcases hij with h1 | h1 <;> exact absurd h1 (by decide)
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hu₀_ne : u₀ ≠ none := fun h ↦ hnmem (h ▸ hu₀)
  obtain ⟨⟨v₀, _⟩, _⟩ := Option.ne_none_iff_exists'.mp hu₀_ne
  let proj : Option (V × Fin 2) → V
    | none => v₀
    | some (a, _) => a
  have hinj : Set.InjOn proj (s : Set (Option (V × Fin 2))) := by
    intro u hu v hv heq
    by_contra huv
    have hu_ne : u ≠ none := fun h ↦ hnmem (h ▸ hu)
    have hv_ne : v ≠ none := fun h ↦ hnmem (h ▸ hv)
    obtain ⟨⟨a, i⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hu_ne
    obtain ⟨⟨b, j⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hv_ne
    have hab : a = b := heq
    subst hab
    have hadj := ((mycielskian_adj_some_some a a i j).mp (hpair hu hv huv)).2
    exact G.loopless.irrefl a hadj
  have himg_card : (s.image proj).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have himg_clique : G.IsNClique 3 (s.image proj) := by
    rw [isNClique_iff]
    refine ⟨?_, himg_card⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg proj h)
    have hu_ne : u ≠ none := fun h ↦ hnmem (h ▸ hu)
    have hv_ne : v ≠ none := fun h ↦ hnmem (h ▸ hv)
    obtain ⟨⟨a, i⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hu_ne
    obtain ⟨⟨b, j⟩, rfl⟩ := Option.ne_none_iff_exists'.mp hv_ne
    exact ((mycielskian_adj_some_some a b i j).mp (hpair hu hv huv)).2
  exact hG (s.image proj) himg_clique

/-- Mycielski's chromatic step: `mycielskian G` is `(k + 1)`-colorable if and only if `G` is
`k`-colorable. -/
theorem colorable_succ_mycielskian_iff {k : ℕ} :
    (mycielskian G).Colorable (k + 1) ↔ G.Colorable k := by
  classical
  constructor
  · rintro ⟨c⟩
    let cF : Fin (k + 1) := c none
    have hc_shadow : ∀ a : V, c (some (a, 0)) ≠ cF := by
      intro a heq
      exact c.valid (by simp : (mycielskian G).Adj none (some (a, 0))) heq.symm
    let col : V → Fin (k + 1) := fun a ↦
      if c (some (a, 1)) = cF then c (some (a, 0)) else c (some (a, 1))
    have hcol_ne : ∀ a : V, col a ≠ cF := by
      intro a
      dsimp only [col]
      split_ifs with h
      · exact hc_shadow a
      · exact h
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap cF (Fin.last k)
    have hσ_lt : ∀ a : V, (σ (col a)).val < k := by
      intro a
      have hne : σ (col a) ≠ Fin.last k := by
        intro heq
        apply hcol_ne a
        have h1 := congrArg σ heq
        dsimp only [σ] at h1
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
        exact h1
      have hle : (σ (col a)).val ≤ k := Nat.le_of_lt_succ (σ (col a)).isLt
      have hne_val : (σ (col a)).val ≠ k := fun hv ↦ hne (Fin.ext hv)
      omega
    refine ⟨Coloring.mk (fun a ↦ ⟨(σ (col a)).val, hσ_lt a⟩) ?_⟩
    intro a b hab heq
    have hcol_eq : col a = col b := by
      apply σ.injective
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
    dsimp only [col] at hcol_eq
    by_cases ha : c (some (a, 1)) = cF <;> by_cases hb : c (some (b, 1)) = cF
    · have hadj11 : (mycielskian G).Adj (some (a, 1)) (some (b, 1)) := by simp [hab]
      exact absurd (ha.trans hb.symm) (c.valid hadj11)
    · simp only [ha, hb, ↓reduceIte] at hcol_eq
      have hadj01 : (mycielskian G).Adj (some (a, 0)) (some (b, 1)) := by simp [hab]
      exact c.valid hadj01 hcol_eq
    · simp only [ha, hb, ↓reduceIte] at hcol_eq
      have hadj10 : (mycielskian G).Adj (some (a, 1)) (some (b, 0)) := by simp [hab]
      exact c.valid hadj10 hcol_eq
    · simp only [ha, hb, ↓reduceIte] at hcol_eq
      have hadj11 : (mycielskian G).Adj (some (a, 1)) (some (b, 1)) := by simp [hab]
      exact c.valid hadj11 hcol_eq
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (fun v ↦ match v with
      | none => Fin.last k
      | some (a, _) => (c a).castSucc) ?_⟩
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) hadj heq
    · exact absurd hadj (by simp)
    · simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at heq
      exact absurd heq (c b).isLt.ne'
    · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at heq
      exact absurd heq (c a).isLt.ne
    · have hc_eq : c a = c b := Fin.ext (by simpa [Fin.ext_iff] using heq)
      exact c.valid ((mycielskian_adj_some_some a b i j).mp hadj).2 hc_eq

/-- For every odd `n ≥ 3`, the Mycielskian of `cycleGraph n` has chromatic number `4`. -/
theorem chromaticNumber_mycielskian_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hOdd : Odd n) :
    (mycielskian (cycleGraph n)).chromaticNumber = 4 := by
  have hchi : (cycleGraph n).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd n (by omega) hOdd
  have hcol3 : (cycleGraph n).Colorable 3 :=
    chromaticNumber_le_iff_colorable.mp hchi.le
  have hnot2 : ¬ (cycleGraph n).Colorable 2 := by
    intro h2
    have hle := h2.chromaticNumber_le
    rw [hchi] at hle
    norm_cast at hle
  have h4 : (mycielskian (cycleGraph n)).Colorable 4 :=
    colorable_succ_mycielskian_iff.mpr hcol3
  have hnot3 : ¬ (mycielskian (cycleGraph n)).Colorable 3 := by
    intro h3
    exact hnot2 (colorable_succ_mycielskian_iff.mp h3)
  have heq : (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 := rfl
  rw [heq, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨h4, hnot3⟩

/-- The Mycielski–Grötzsch graph `mycielskian (cycleGraph 5)` is triangle-free. -/
theorem cliqueFree_three_mycielskian_cycleGraph_five :
    (mycielskian (cycleGraph 5)).CliqueFree 3 := by
  refine CliqueFree.mycielskian ?_
  intro s hs
  rw [isNClique_iff] at hs
  rcases hs with ⟨hpair, hcard⟩
  have hsub : ∀ {a b c : Fin 5},
      a ≠ b → a ≠ c → b ≠ c →
      (cycleGraph 5).Adj a b → (cycleGraph 5).Adj a c → (cycleGraph 5).Adj b c → False := by
    decide
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact hsub hab hac hbc
    (hpair (by simp) (by simp) hab)
    (hpair (by simp) (by simp) hac)
    (hpair (by simp) (by simp) hbc)

/-- The Mycielski–Grötzsch graph `mycielskian (cycleGraph 5)` has chromatic number `4`. -/
theorem chromaticNumber_mycielskian_cycleGraph_five :
    (mycielskian (cycleGraph 5)).chromaticNumber = 4 :=
  chromaticNumber_mycielskian_cycleGraph_of_odd (by omega) ⟨2, rfl⟩

end ChromaticAndGrotzsch

/-! ### Polar squared-distance helpers and planar Example 1.6 (`M(C_{10})`) -/

section PlanarAndSpaceCircles

/-- Squared Euclidean distance between two points on planar circles of radii `r₁` and `r₂`. -/
theorem dist_sq_planeCirclePoint_polar (r₁ r₂ θ₁ θ₂ : ℝ) :
    Dist.dist (planeCirclePoint r₁ θ₁) (planeCirclePoint r₂ θ₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [planeCirclePoint_apply_zero, planeCirclePoint_apply_one, Real.dist_eq, sq_abs]
  have hcos := Real.cos_sub θ₁ θ₂
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  calc
    (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 + (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2
      = r₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) +
          r₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) -
            2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
    _ = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by rw [h1, h2, ← hcos]; ring

/-- Euclidean norm of a point on a planar circle of nonnegative radius `r ≥ 0`. -/
theorem norm_planeCirclePoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖planeCirclePoint r θ‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [planeCirclePoint_apply_zero, planeCirclePoint_apply_one]
  have h1 := Real.sin_sq_add_cos_sq θ
  have hsum : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
          r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [h1, mul_one]
  rw [hsum, Real.sqrt_sq hr]

/-- Cyclic wraparound identity on a planar circle for angle step `2 * π * d / n`. -/
theorem planeCirclePoint_step_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (d : ℕ) (r : ℝ)
    (u : Fin n) :
    planeCirclePoint r (2 * (Real.pi * (d : ℝ) / n) * ((u + 1 : Fin n).val : ℝ)) =
      planeCirclePoint r (2 * (Real.pi * (d : ℝ) / n) * (u.val : ℝ) +
        2 * (Real.pi * (d : ℝ) / n)) := by
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have hval : (u + 1).val = (u.val + 1) % n := by rw [Fin.val_add, h1val]
  have hmod : ∃ q : ℤ, ((u + 1).val : ℝ) = (u.val : ℝ) + 1 - (q : ℝ) * n := by
    by_cases hlast : u.val + 1 < n
    · refine ⟨0, ?_⟩
      rw [hval, Nat.mod_eq_of_lt hlast]
      push_cast; ring
    · have heq : u.val + 1 = n := by omega
      refine ⟨1, ?_⟩
      rw [hval, heq, Nat.mod_self]
      have heqR : (u.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
      push_cast; linarith
  rcases hmod with ⟨q, hq⟩
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hθ : 2 * (Real.pi * (d : ℝ) / n) * ((u + 1).val : ℝ) =
      (2 * (Real.pi * (d : ℝ) / n) * (u.val : ℝ) + 2 * (Real.pi * (d : ℝ) / n)) +
        ((-q * (d : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hq]
    push_cast
    field_simp [hn_ne]
    ring
  rw [planeCirclePoint_def, planeCirclePoint_def, hθ]
  congr 1
  funext i
  fin_cases i
  · exact congrArg (r * ·) (Real.cos_add_int_mul_two_pi _ _)
  · exact congrArg (r * ·) (Real.sin_add_int_mul_two_pi _ _)

/-- Explicit planar unit-distance embedding of `mycielskian (cycleGraph 10)` mapping `F ↦ 0`,
`A'_j ↦ e^{\pi i j / 5}`, and `A_j ↦ \phi e^{\pi i j / 5}` where `\phi = (1 + √5) / 2`. -/
noncomputable def mycielskianCycleTenUnitDistEmbeddingPlane :
    (mycielskian (cycleGraph 10)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ := by positivity
  have hφ_gt_one : 1 < φ := by
    dsimp [φ]
    have hsqrt5 : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [h5]
  have hcos_pi5 : Real.cos (Real.pi / 5) = φ / 2 := by
    rw [Real.cos_pi_div_five]
    dsimp [φ]; ring
  have hten_step : ∀ (r : ℝ) (u : Fin 10),
      planeCirclePoint r (Real.pi * ((u + 1 : Fin 10).val : ℝ) / 5) =
        planeCirclePoint r (Real.pi * (u.val : ℝ) / 5 + Real.pi / 5) := fun r u ↦ by
    have h := planeCirclePoint_step_succ (n := 10) (by decide) 1 r u
    convert h using 2 <;> ring
  let pFun : Option (Fin 10 × Fin 2) → EuclideanSpace ℝ (Fin 2)
    | none => 0
    | some (j, i) =>
      if i.val = 0 then planeCirclePoint 1 (Real.pi * (j : ℕ) / 5)
      else planeCirclePoint φ (Real.pi * (j : ℕ) / 5)
  have fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 :=
    fun i ↦ by fin_cases i <;> [left; right] <;> rfl
  have hp_none : pFun none = 0 := rfl
  have hp_zero : ∀ j : Fin 10,
      pFun (some (j, 0)) = planeCirclePoint 1 (Real.pi * (j : ℕ) / 5) := fun _ ↦ rfl
  have hp_one : ∀ j : Fin 10,
      pFun (some (j, 1)) = planeCirclePoint φ (Real.pi * (j : ℕ) / 5) := fun _ ↦ rfl
  have hring_inj : ∀ {r : ℝ}, 0 < r →
      Function.Injective (fun j : Fin 10 ↦ planeCirclePoint r (Real.pi * (j : ℕ) / 5)) := by
    intro r hr
    have hle : ∀ {j k : Fin 10}, j.val ≤ k.val →
        planeCirclePoint r (Real.pi * (j : ℕ) / 5) =
          planeCirclePoint r (Real.pi * (k : ℕ) / 5) → j = k := by
      intro j k hjk heq
      rcases (planeCirclePoint_eq_iff hr _ _).mp heq.symm with ⟨m, hm⟩
      have hdiff : ((k.val : ℝ) - (j.val : ℝ)) = ((k.val - j.val : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjk]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hmul : Real.pi * (((k.val - j.val : ℕ) : ℝ) - 10 * (m : ℝ)) = 0 := by
        rw [← hdiff]
        linarith [hm]
      have hzero : ((k.val - j.val : ℕ) : ℝ) - 10 * (m : ℝ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hpi_ne
      have hint : ((k.val - j.val : ℕ) : ℤ) = 10 * m := by exact_mod_cast (sub_eq_zero.mp hzero)
      have hlt : k.val - j.val < 10 := by omega
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hint
      have hsub0 : k.val - j.val = 0 := by exact_mod_cast hint
      exact Fin.ext (by omega)
    intro j k heq
    rcases le_total j.val k.val with hjk | hkj
    · exact hle hjk heq
    · exact (hle hkj heq.symm).symm
  have hp_inj : Function.Injective pFun := by
    rintro (_ | ⟨j, i₁⟩) (_ | ⟨k, i₂⟩) heq
    · rfl
    · rcases fin2_cases i₂ with rfl | rfl
      · rw [hp_none, hp_zero] at heq
        have hnorm := congrArg norm heq
        rw [norm_zero, norm_planeCirclePoint (by norm_num)] at hnorm
        norm_num at hnorm
      · rw [hp_none, hp_one] at heq
        have hnorm := congrArg norm heq
        rw [norm_zero, norm_planeCirclePoint hφ_pos.le] at hnorm
        linarith
    · rcases fin2_cases i₁ with rfl | rfl
      · rw [hp_none, hp_zero] at heq
        have hnorm := congrArg norm heq
        rw [norm_planeCirclePoint (by norm_num), norm_zero] at hnorm
        norm_num at hnorm
      · rw [hp_none, hp_one] at heq
        have hnorm := congrArg norm heq
        rw [norm_planeCirclePoint hφ_pos.le, norm_zero] at hnorm
        linarith
    · rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · rw [hp_zero, hp_zero] at heq
        have hj := hring_inj (by norm_num : (0 : ℝ) < 1) heq
        subst hj; rfl
      · rw [hp_zero, hp_one] at heq
        have hnorm := congrArg norm heq
        rw [norm_planeCirclePoint (by norm_num), norm_planeCirclePoint hφ_pos.le] at hnorm
        linarith
      · rw [hp_one, hp_zero] at heq
        have hnorm := congrArg norm heq
        rw [norm_planeCirclePoint hφ_pos.le, norm_planeCirclePoint (by norm_num)] at hnorm
        linarith
      · rw [hp_one, hp_one] at heq
        have hj := hring_inj hφ_pos heq
        subst hj; rfl
  have hdist_outer_succ : ∀ u : Fin 10,
      Dist.dist (planeCirclePoint φ (Real.pi * (u.val : ℝ) / 5))
        (planeCirclePoint φ (Real.pi * ((u + 1).val : ℝ) / 5)) = 1 := by
    intro u
    have hsq : Dist.dist (planeCirclePoint φ (Real.pi * (u.val : ℝ) / 5))
        (planeCirclePoint φ (Real.pi * ((u + 1).val : ℝ) / 5)) ^ 2 = 1 := by
      rw [hten_step φ u, dist_sq_planeCirclePoint_polar]
      have hdiff : Real.pi * (u.val : ℝ) / 5 - (Real.pi * (u.val : ℝ) / 5 + Real.pi / 5) =
          -(Real.pi / 5) := by ring
      rw [hdiff, Real.cos_neg, hcos_pi5]
      nlinarith [hφ_sq]
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  have hdist_cross : ∀ (u v : Fin 10), (cycleGraph 10).Adj u v →
      Dist.dist (planeCirclePoint 1 (Real.pi * (u.val : ℝ) / 5))
        (planeCirclePoint φ (Real.pi * (v.val : ℝ) / 5)) = 1 := by
    intro u v hadj
    have hsq : Dist.dist (planeCirclePoint 1 (Real.pi * (u.val : ℝ) / 5))
        (planeCirclePoint φ (Real.pi * (v.val : ℝ) / 5)) ^ 2 = 1 := by
      rcases cycleGraph_adj.mp hadj with huv | hvu
      · have hu : u = v + 1 := (eq_add_of_sub_eq huv).trans (add_comm 1 v)
        subst hu
        rw [hten_step 1 v, dist_sq_planeCirclePoint_polar]
        have hdiff : Real.pi * (v.val : ℝ) / 5 + Real.pi / 5 - Real.pi * (v.val : ℝ) / 5 =
            Real.pi / 5 := by ring
        rw [hdiff, hcos_pi5]
        ring
      · have hv : v = u + 1 := (eq_add_of_sub_eq hvu).trans (add_comm 1 u)
        subst hv
        rw [hten_step φ u, dist_sq_planeCirclePoint_polar]
        have hdiff : Real.pi * (u.val : ℝ) / 5 - (Real.pi * (u.val : ℝ) / 5 + Real.pi / 5) =
            -(Real.pi / 5) := by ring
        rw [hdiff, Real.cos_neg, hcos_pi5]
        ring
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  refine ⟨⟨pFun, hp_inj⟩, fun {u v} hadj ↦ ?_⟩
  change Dist.dist (pFun u) (pFun v) = 1
  rcases u with _ | ⟨a, i⟩ <;> rcases v with _ | ⟨b, j⟩
  · exact absurd hadj (by simp)
  · have hj0 : j = 0 := (mycielskian_adj_none_some b j).mp hadj
    subst hj0
    rw [hp_none, hp_zero, _root_.dist_zero_left, norm_planeCirclePoint (by norm_num)]
  · have hi0 : i = 0 := (mycielskian_adj_some_none a i).mp hadj
    subst hi0
    rw [hp_zero, hp_none, _root_.dist_zero_right, norm_planeCirclePoint (by norm_num)]
  · obtain ⟨hij, hadj_ab⟩ := (mycielskian_adj_some_some a b i j).mp hadj
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rcases hij with h1 | h1 <;> exact absurd h1 (by decide)
    · rw [hp_zero, hp_one]
      exact hdist_cross a b hadj_ab
    · rw [hp_one, hp_zero, _root_.dist_comm]
      exact hdist_cross b a hadj_ab.symm
    · rw [hp_one, hp_one]
      rcases cycleGraph_adj.mp hadj_ab with hab | hba
      · have ha : a = b + 1 := (eq_add_of_sub_eq hab).trans (add_comm 1 b)
        subst ha
        rw [_root_.dist_comm]
        exact hdist_outer_succ b
      · have hb : b = a + 1 := (eq_add_of_sub_eq hba).trans (add_comm 1 a)
        subst hb
        exact hdist_outer_succ a

/-- The Mycielskian `M(C_{10})` is unit-distance realizable in `ℝ²`. -/
theorem isUnitDistRealizable_mycielskian_cycleGraph_ten_plane :
    (mycielskian (cycleGraph 10)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  ⟨mycielskianCycleTenUnitDistEmbeddingPlane⟩

/-- The Mycielskian `mycielskian (cycleGraph 10)` has unit-distance dimension `2`. -/
theorem unitDim_mycielskian_cycleGraph_ten :
    unitDim (mycielskian (cycleGraph 10)) = 2 :=
  le_antisymm
    (unitDim_le_of_isUnitDistRealizable (by decide)
      isUnitDistRealizable_mycielskian_cycleGraph_ten_plane)
    (two_le_unitDim_mycielskian_cycleGraph (by decide))

/-! ### Lemma 2.1: Three-dimensional upper bound `dim(M(C_n)) ≤ 3` -/

/-- Point on a horizontal circle of radius `r`, angle `θ`, and height `z` in `ℝ³`. -/
noncomputable def spaceCirclePoint (r θ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]

/-- Definitional expansion of `SimpleGraph.spaceCirclePoint`. -/
theorem spaceCirclePoint_def (r θ z : ℝ) :
    spaceCirclePoint r θ z = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z] := rfl

/-- First-coordinate evaluation of `SimpleGraph.spaceCirclePoint`. -/
@[simp, grind =]
theorem spaceCirclePoint_apply_zero (r θ z : ℝ) :
    spaceCirclePoint r θ z 0 = r * Real.cos θ := rfl

/-- Second-coordinate evaluation of `SimpleGraph.spaceCirclePoint`. -/
@[simp, grind =]
theorem spaceCirclePoint_apply_one (r θ z : ℝ) :
    spaceCirclePoint r θ z 1 = r * Real.sin θ := rfl

/-- Height (`z`)-coordinate evaluation of `SimpleGraph.spaceCirclePoint`. -/
@[simp, grind =]
theorem spaceCirclePoint_apply_two (r θ z : ℝ) :
    spaceCirclePoint r θ z 2 = z := rfl

/-- Squared Euclidean distance between two points on horizontal circles in `ℝ³`. -/
theorem dist_sq_spaceCirclePoint (r₁ r₂ θ₁ θ₂ z₁ z₂ : ℝ) :
    Dist.dist (spaceCirclePoint r₁ θ₁ z₁) (spaceCirclePoint r₂ θ₂ z₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [spaceCirclePoint_apply_zero, spaceCirclePoint_apply_one, spaceCirclePoint_apply_two,
    Real.dist_eq, sq_abs]
  have hcos := Real.cos_sub θ₁ θ₂
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  calc
    (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 +
        (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2 + (z₁ - z₂) ^ 2
      = r₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) +
          r₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) -
            2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) +
              (z₁ - z₂) ^ 2 := by ring
    _ = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) + (z₁ - z₂) ^ 2 := by
        rw [h1, h2, ← hcos]; ring

/-- Two points at height `z` on a horizontal circle of positive radius `r > 0` in `ℝ³` coincide
if and only if their angles differ by an integer multiple of `2 * π`. -/
theorem spaceCirclePoint_eq_iff {r : ℝ} (hr : 0 < r) (θ₁ θ₂ z : ℝ) :
    spaceCirclePoint r θ₁ z = spaceCirclePoint r θ₂ z ↔
      ∃ m : ℤ, θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) := by
  constructor
  · intro heq
    have hplane : planeCirclePoint r θ₁ = planeCirclePoint r θ₂ := by
      ext i
      fin_cases i
      · exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
      · exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) heq
    exact (planeCirclePoint_eq_iff hr θ₁ θ₂).mp hplane
  · rintro ⟨m, hm⟩
    have hθ : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by linarith
    rw [spaceCirclePoint_def, spaceCirclePoint_def, hθ]
    congr 1
    funext i
    fin_cases i
    · exact congrArg (r * ·) (Real.cos_add_int_mul_two_pi _ _)
    · exact congrArg (r * ·) (Real.sin_add_int_mul_two_pi _ _)
    · rfl

/-- Cyclic wraparound identity on a horizontal circle in `ℝ³` for angle step `2 * π * d / n`. -/
theorem spaceCirclePoint_step_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (d : ℕ) (r z : ℝ)
    (u : Fin n) :
    spaceCirclePoint r (2 * (Real.pi * (d : ℝ) / n) * ((u + 1 : Fin n).val : ℝ)) z =
      spaceCirclePoint r (2 * (Real.pi * (d : ℝ) / n) * (u.val : ℝ) +
        2 * (Real.pi * (d : ℝ) / n)) z := by
  have hplane := planeCirclePoint_step_succ hn d r u
  rw [spaceCirclePoint_def, spaceCirclePoint_def]
  congr 1
  funext i
  fin_cases i
  · exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hplane
  · exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hplane
  · rfl

/-- Explicit three-dimensional unit-distance embedding of `mycielskian (cycleGraph n)` into `ℝ³`
for every integer `n ≥ 3`, placing `F`, the inner ring `A'_j`, and the outer ring `A_j` on three
strictly separated horizontal planes using a coprime star-polygon step. -/
noncomputable def mycielskianCycleGraphUnitDistEmbeddingThree {n : ℕ} (hn : 3 ≤ n) :
    (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 3)) := by
  have : NeZero n := ⟨by omega⟩
  let d : ℕ :=
    if n % 2 = 1 then (n - 1) / 2
    else if n % 4 = 0 then n / 2 - 1
    else n / 2 - 2
  have hstep : 1 ≤ d ∧ 2 * d < n ∧ n ≤ 6 * d ∧ Nat.Coprime n d := by
    dsimp only [d]
    split_ifs with h2 h4
    · have h1 : 1 ≤ (n - 1) / 2 := by omega
      have h2' : 2 * ((n - 1) / 2) < n := by omega
      have h6 : n ≤ 6 * ((n - 1) / 2) := by omega
      have hcop : Nat.Coprime n ((n - 1) / 2) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : n.gcd ((n - 1) / 2) ∣ n := Nat.gcd_dvd_left _ _
        have hd2 : n.gcd ((n - 1) / 2) ∣ (n - 1) / 2 := Nat.gcd_dvd_right _ _
        have hsub : n - 2 * ((n - 1) / 2) = 1 := by omega
        have hdvd : n.gcd ((n - 1) / 2) ∣ n - 2 * ((n - 1) / 2) :=
          Nat.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 2)
        rw [hsub] at hdvd
        exact Nat.dvd_one.mp hdvd
      exact ⟨h1, h2', h6, hcop⟩
    · have h1 : 1 ≤ n / 2 - 1 := by omega
      have h2' : 2 * (n / 2 - 1) < n := by omega
      have h6 : n ≤ 6 * (n / 2 - 1) := by omega
      have hcop : Nat.Coprime n (n / 2 - 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := n.gcd (n / 2 - 1)
        have hg1 : g ∣ n := Nat.gcd_dvd_left _ _
        have hg2 : g ∣ n / 2 - 1 := Nat.gcd_dvd_right _ _
        have hsub : n - 2 * (n / 2 - 1) = 2 := by omega
        have hg_dvd2 : g ∣ n - 2 * (n / 2 - 1) := Nat.dvd_sub hg1 (dvd_mul_of_dvd_right hg2 2)
        rw [hsub] at hg_dvd2
        have hodd : (n / 2 - 1) % 2 = 1 := by omega
        rcases (Nat.dvd_prime Nat.prime_two).mp hg_dvd2 with hg1' | hg2'
        · exact hg1'
        · rw [hg2'] at hg2
          omega
      exact ⟨h1, h2', h6, hcop⟩
    · have h1 : 1 ≤ n / 2 - 2 := by omega
      have h2' : 2 * (n / 2 - 2) < n := by omega
      have h6 : n ≤ 6 * (n / 2 - 2) := by omega
      have hcop : Nat.Coprime n (n / 2 - 2) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := n.gcd (n / 2 - 2)
        have hg1 : g ∣ n := Nat.gcd_dvd_left _ _
        have hg2 : g ∣ n / 2 - 2 := Nat.gcd_dvd_right _ _
        have hsub : n - 2 * (n / 2 - 2) = 4 := by omega
        have hg_dvd4 : g ∣ n - 2 * (n / 2 - 2) := Nat.dvd_sub hg1 (dvd_mul_of_dvd_right hg2 2)
        rw [hsub] at hg_dvd4
        have hodd : (n / 2 - 2) % 2 = 1 := by omega
        have hnot2 : ¬ 2 ∣ g := fun h2g ↦ by
          have h2d := h2g.trans hg2
          omega
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show g ∣ 2 ^ 2 from hg_dvd4) with
          ⟨k, _, hk⟩
        rcases k with _ | k
        · simpa using hk
        · exfalso
          apply hnot2
          rw [hk]
          exact ⟨2 ^ k, by ring⟩
      exact ⟨h1, h2', h6, hcop⟩
  obtain ⟨hd1, hd2, hd6, hd_cop⟩ := hstep
  let α : ℝ := Real.pi * (d : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hα_ge : Real.pi / 6 ≤ α := by
    dsimp [α]
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    have h6d : (n : ℝ) ≤ 6 * (d : ℝ) := by exact_mod_cast hd6
    nlinarith [Real.pi_pos]
  have hα_lt : α < Real.pi / 2 := by
    dsimp [α]
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    have h2d : 2 * (d : ℝ) < (n : ℝ) := by exact_mod_cast hd2
    nlinarith [Real.pi_pos]
  let s : ℝ := Real.sin α
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
      hα_lt.le hα_ge
    rwa [Real.sin_pi_div_six] at h
  have hs_lt : s < 1 := by
    have hmem1 : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hα_lt.le⟩
    have hmem2 : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hlt := Real.strictMonoOn_sin hmem1 hmem2 hα_lt
    rwa [Real.sin_pi_div_two] at hlt
  have hs_pos : 0 < s := by linarith
  let rp : ℝ := 1 / 2
  let ru : ℝ := 1 / (2 * s)
  have hru_pos : 0 < ru := by positivity
  let zF : ℝ := -(Real.sqrt 3 / 2)
  let baseSq : ℝ := ru ^ 2 + rp ^ 2 - 2 * ru * rp * Real.cos (2 * α)
  have hcos2α : Real.cos (2 * α) = 1 - 2 * s ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  have h1_sub_baseSq : 1 - baseSq = (1 - s) * (4 * s ^ 2 + s - 1) / (4 * s ^ 2) := by
    dsimp only [baseSq, ru, rp]
    rw [hcos2α]
    field_simp [hs_pos.ne']
    ring
  have hpoly_pos : 0 < 4 * s ^ 2 + s - 1 := by
    have hs2 : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith
    linarith
  have hbaseSq_lt : baseSq < 1 := by
    have hpos : 0 < (1 - s) * (4 * s ^ 2 + s - 1) / (4 * s ^ 2) := by
      have h1s : 0 < 1 - s := by linarith
      positivity
    linarith [h1_sub_baseSq]
  let h : ℝ := Real.sqrt (1 - baseSq)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have hh_sq : h ^ 2 = 1 - baseSq := Real.sq_sqrt (by linarith)
  let pFun : Option (Fin n × Fin 2) → EuclideanSpace ℝ (Fin 3)
    | none => spaceCirclePoint 0 0 zF
    | some (j, i) =>
      if i.val = 0 then spaceCirclePoint rp (2 * α * (j : ℕ)) 0
      else spaceCirclePoint ru (2 * α * (j : ℕ)) h
  have fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 :=
    fun i ↦ by fin_cases i <;> [left; right] <;> rfl
  have hp_none : pFun none = spaceCirclePoint 0 0 zF := rfl
  have hp_zero : ∀ j : Fin n,
      pFun (some (j, 0)) = spaceCirclePoint rp (2 * α * (j : ℕ)) 0 := fun _ ↦ rfl
  have hp_one : ∀ j : Fin n,
      pFun (some (j, 1)) = spaceCirclePoint ru (2 * α * (j : ℕ)) h := fun _ ↦ rfl
  have hring_inj : ∀ {r z : ℝ}, 0 < r →
      Function.Injective (fun j : Fin n ↦ spaceCirclePoint r (2 * α * (j : ℕ)) z) := by
    intro r z hr
    have hle : ∀ {j k : Fin n}, j.val ≤ k.val →
        spaceCirclePoint r (2 * α * (j : ℕ)) z =
          spaceCirclePoint r (2 * α * (k : ℕ)) z → j = k := by
      intro j k hjk heq
      rcases (spaceCirclePoint_eq_iff hr _ _ z).mp heq.symm with ⟨m, hm⟩
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hdiff : ((k.val : ℝ) - (j.val : ℝ)) = ((k.val - j.val : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjk]
      have hmul : (2 * Real.pi) * ((d : ℝ) * ((k.val - j.val : ℕ) : ℝ) - (m : ℝ) * n) = 0 := by
        have hm' : 2 * Real.pi * (d : ℝ) * ((k.val - j.val : ℕ) : ℝ) / n =
            (m : ℝ) * (2 * Real.pi) := by
          rw [← hdiff]
          dsimp only [α] at hm
          calc
            2 * Real.pi * (d : ℝ) * ((k.val : ℝ) - (j.val : ℝ)) / n
              = 2 * (Real.pi * (d : ℝ) / n) * (k.val : ℝ) -
                  2 * (Real.pi * (d : ℝ) / n) * (j.val : ℝ) := by ring
            _ = (m : ℝ) * (2 * Real.pi) := hm
        have hmul1 : (2 * Real.pi) * ((d : ℝ) * ((k.val - j.val : ℕ) : ℝ)) =
            (2 * Real.pi) * ((m : ℝ) * n) := by
          field_simp [hn_ne] at hm' ⊢
          linarith
        linarith
      have hzero : (d : ℝ) * ((k.val - j.val : ℕ) : ℝ) - (m : ℝ) * n = 0 :=
        (mul_eq_zero.mp hmul).resolve_left Real.two_pi_pos.ne'
      have hint : (d : ℤ) * ((k.val - j.val : ℕ) : ℤ) = m * (n : ℤ) := by
        exact_mod_cast (sub_eq_zero.mp hzero)
      have hdvdZ : (n : ℤ) ∣ (d : ℤ) * ((k.val - j.val : ℕ) : ℤ) := ⟨m, by linarith⟩
      have hdvdN : n ∣ d * (k.val - j.val) := Int.natCast_dvd_natCast.mp hdvdZ
      have hdvd_diff : n ∣ k.val - j.val := hd_cop.dvd_of_dvd_mul_left hdvdN
      have hlt : k.val - j.val < n := by omega
      have hsub0 : k.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
      exact Fin.ext (by omega)
    intro j k heq
    rcases le_total j.val k.val with hjk | hkj
    · exact hle hjk heq
    · exact (hle hkj heq.symm).symm
  have hp_inj : Function.Injective pFun := by
    rintro (_ | ⟨j, i₁⟩) (_ | ⟨k, i₂⟩) heq
    · rfl
    · have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) heq
      rcases fin2_cases i₂ with rfl | rfl
      · rw [hp_none, hp_zero, spaceCirclePoint_apply_two, spaceCirclePoint_apply_two] at hz
        have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [zF] at hz
        linarith
      · rw [hp_none, hp_one, spaceCirclePoint_apply_two, spaceCirclePoint_apply_two] at hz
        have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [zF] at hz
        linarith
    · have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) heq
      rcases fin2_cases i₁ with rfl | rfl
      · rw [hp_zero, hp_none, spaceCirclePoint_apply_two, spaceCirclePoint_apply_two] at hz
        have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [zF] at hz
        linarith
      · rw [hp_one, hp_none, spaceCirclePoint_apply_two, spaceCirclePoint_apply_two] at hz
        have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [zF] at hz
        linarith
    · rcases fin2_cases i₁ with rfl | rfl <;> rcases fin2_cases i₂ with rfl | rfl
      · rw [hp_zero, hp_zero] at heq
        have hj := hring_inj (by norm_num : (0 : ℝ) < rp) heq
        subst hj; rfl
      · rw [hp_zero, hp_one] at heq
        have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) heq
        simp only [spaceCirclePoint_apply_two] at hz
        linarith
      · rw [hp_one, hp_zero] at heq
        have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) heq
        simp only [spaceCirclePoint_apply_two] at hz
        linarith
      · rw [hp_one, hp_one] at heq
        have hj := hring_inj hru_pos heq
        subst hj; rfl
  have hdist_outer_succ : ∀ u : Fin n,
      Dist.dist (spaceCirclePoint ru (2 * α * (u.val : ℝ)) h)
        (spaceCirclePoint ru (2 * α * ((u + 1).val : ℝ)) h) = 1 := by
    intro u
    have hsq : Dist.dist (spaceCirclePoint ru (2 * α * (u.val : ℝ)) h)
        (spaceCirclePoint ru (2 * α * ((u + 1).val : ℝ)) h) ^ 2 = 1 := by
      rw [spaceCirclePoint_step_succ hn d ru h u, dist_sq_spaceCirclePoint]
      have hdiff : 2 * α * (u.val : ℝ) - (2 * α * (u.val : ℝ) + 2 * α) = -(2 * α) := by ring
      rw [hdiff, Real.cos_neg, hcos2α]
      dsimp only [ru]
      field_simp [hs_pos.ne']
      ring
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  have hdist_cross : ∀ (u v : Fin n), (cycleGraph n).Adj u v →
      Dist.dist (spaceCirclePoint rp (2 * α * (u.val : ℝ)) 0)
        (spaceCirclePoint ru (2 * α * (v.val : ℝ)) h) = 1 := by
    intro u v hadj
    have hsq : Dist.dist (spaceCirclePoint rp (2 * α * (u.val : ℝ)) 0)
        (spaceCirclePoint ru (2 * α * (v.val : ℝ)) h) ^ 2 = 1 := by
      have h1val : (1 : Fin n).val = 1 := by
        rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
      rcases cycleGraph_adj'.mp hadj with huv | hvu
      · have hsub1 : u - v = 1 := Fin.ext (by rw [huv, h1val])
        have hu : u = v + 1 := (eq_add_of_sub_eq hsub1).trans (add_comm 1 v)
        subst hu
        rw [spaceCirclePoint_step_succ hn d rp 0 v, dist_sq_spaceCirclePoint]
        have hdiff : 2 * α * (v.val : ℝ) + 2 * α - 2 * α * (v.val : ℝ) = 2 * α := by ring
        rw [hdiff]
        have hbase : rp ^ 2 + ru ^ 2 - 2 * rp * ru * Real.cos (2 * α) = baseSq := by
          dsimp only [baseSq]; ring
        rw [hbase]
        linarith [hh_sq]
      · have hsub1 : v - u = 1 := Fin.ext (by rw [hvu, h1val])
        have hv : v = u + 1 := (eq_add_of_sub_eq hsub1).trans (add_comm 1 u)
        subst hv
        rw [spaceCirclePoint_step_succ hn d ru h u, dist_sq_spaceCirclePoint]
        have hdiff : 2 * α * (u.val : ℝ) - (2 * α * (u.val : ℝ) + 2 * α) = -(2 * α) := by ring
        rw [hdiff, Real.cos_neg]
        have hbase : rp ^ 2 + ru ^ 2 - 2 * rp * ru * Real.cos (2 * α) = baseSq := by
          dsimp only [baseSq]; ring
        rw [hbase]
        linarith [hh_sq]
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  refine ⟨⟨pFun, hp_inj⟩, fun {u v} hadj ↦ ?_⟩
  change Dist.dist (pFun u) (pFun v) = 1
  rcases u with _ | ⟨a, i⟩ <;> rcases v with _ | ⟨b, j⟩
  · exact absurd hadj (by simp)
  · have hj0 : j = 0 := (mycielskian_adj_none_some b j).mp hadj
    subst hj0
    rw [hp_none, hp_zero]
    have hsq : Dist.dist (spaceCirclePoint 0 0 zF)
        (spaceCirclePoint rp (2 * α * (b : ℕ)) 0) ^ 2 = 1 := by
      rw [dist_sq_spaceCirclePoint]
      dsimp only [rp, zF]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [h3]
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  · have hi0 : i = 0 := (mycielskian_adj_some_none a i).mp hadj
    subst hi0
    rw [hp_zero, hp_none]
    have hsq : Dist.dist (spaceCirclePoint rp (2 * α * (a : ℕ)) 0)
        (spaceCirclePoint 0 0 zF) ^ 2 = 1 := by
      rw [dist_sq_spaceCirclePoint]
      dsimp only [rp, zF]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [h3]
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  · obtain ⟨hij, hadj_ab⟩ := (mycielskian_adj_some_some a b i j).mp hadj
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rcases hij with h1 | h1 <;> exact absurd h1 (by decide)
    · rw [hp_zero, hp_one]
      exact hdist_cross a b hadj_ab
    · rw [hp_one, hp_zero, _root_.dist_comm]
      exact hdist_cross b a hadj_ab.symm
    · rw [hp_one, hp_one]
      have h1val : (1 : Fin n).val = 1 := by
        rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
      rcases cycleGraph_adj'.mp hadj_ab with hab | hba
      · have hsub1 : a - b = 1 := Fin.ext (by rw [hab, h1val])
        have ha : a = b + 1 := (eq_add_of_sub_eq hsub1).trans (add_comm 1 b)
        subst ha
        rw [_root_.dist_comm]
        exact hdist_outer_succ b
      · have hsub1 : b - a = 1 := Fin.ext (by rw [hba, h1val])
        have hb : b = a + 1 := (eq_add_of_sub_eq hsub1).trans (add_comm 1 a)
        subst hb
        exact hdist_outer_succ a

/-- For every integer `n ≥ 3`, `M(C_n)` is unit-distance realizable in `ℝ³`. -/
theorem isUnitDistRealizable_mycielskian_cycleGraph_three_space {n : ℕ} (hn : 3 ≤ n) :
    (mycielskian (cycleGraph n)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 3)) :=
  ⟨mycielskianCycleGraphUnitDistEmbeddingThree hn⟩

/-- For every integer `n ≥ 3`, `unitDim (mycielskian (cycleGraph n)) ≤ 3`. -/
theorem unitDim_mycielskian_cycleGraph_le_three {n : ℕ} (hn : 3 ≤ n) :
    unitDim (mycielskian (cycleGraph n)) ≤ 3 :=
  unitDim_le_of_isUnitDistRealizable (by decide)
    (isUnitDistRealizable_mycielskian_cycleGraph_three_space hn)

end PlanarAndSpaceCircles

end Papers.arxiv_2605_27778
