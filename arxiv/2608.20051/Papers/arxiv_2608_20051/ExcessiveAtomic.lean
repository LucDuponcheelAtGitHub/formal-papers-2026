module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20051.HallAndKonig

import Mathlib.Data.Finset.Card

/-!
# Excessiveness vs Expansion, Grid Connectivity, Atomicity, and Extendability

This module develops the structural theory of excessive and atomic bricks and matching
extendability in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2608_20051.IsMExpanding`, `IsMExpanding.le_characteristic`,
  `exists_isMExcessive_not_isMExpanding`, `IsMExcessive.isMExpanding_min`,
  `IsMExcessive.isMExpanding_of_le_imb`, `SatisfiesSMC`, `satisfiesSMC_iff_isExcessive`:
  $m$-expansion vs $m$-excessiveness, strictness via a concrete `Fin 8` $3$-excessive
  non-$3$-expanding brick, exact $\min(m, \mathrm{imb}(T_0))$-expansion of unbalanced
  $m$-excessive bricks, and equivalence between excessiveness and the Strong Marriage Condition
  on balanced bricks.
- `Papers.arxiv_2608_20051.IsMAtomic`, `IsAtomic`, `IsGridConnected`,
  `isGridConnected_iff_connected`, `IsMExtendable`, `IsExactMExtendable`,
  `IsMExcessive.isMExtendable`, `isAtomic_iff_connected_and_exists_isMExtendable`,
  `isAtomic_iff_connected_and_exists_isExactMExtendable`, `p4Brick_counterexample`,
  `IsExcessive.isAtomic_of_isBalanced`, `SatisfiesSMC.connected`: grid connectivity, $m$-atomicity,
  upward-closed and exact-size $m$-extendability, Plummer-range characterization of atomicity with
  the $P_4$ boundary witness on `Fin 4`, and automatic connectivity of balanced excessive bricks.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 3 (Definition 3.3, Remark 3.4, lines 305--318): $m$-atomic and atomic bricks.
- Section 4 (Theorem 4.1(i)--(iii), lines 415--427): expansion, Strong Marriage Condition, and
  quantitative extendability.
- Section 5.4 (Definition 5.22, Corollary 5.23, Proposition 5.24, Remark 5.25, lines 846--895):
  $m$-expansion vs $m$-excessiveness and the Strong Marriage Condition.
- Section 5.5 (Definitions 5.35--5.36, Proposition 5.37, Remark 5.38, Proposition 5.39, Remark 5.40,
  Lemma 5.41, Corollary 5.42, Remark 5.43, lines 1030--1117): grid connectivity, $m$-extendability,
  atomicity, and balanced excessive connectivity.

## Formalization Notes

- Section 5.4 (Corollary 5.23, `arXiv:2608.20051` line 855): the text writes that
  "$m$-excessiveness does not imply $m$-expanding whenever $m < \mathrm{imb}(T_0)$", reversing the
  inequality. In fact Proposition 5.24 (proved here as `IsMExcessive.isMExpanding_min` and
  `IsMExcessive.isMExpanding_of_le_imb`) shows that on any isolated-free vertical $m$-excessive
  brick, $m \le \mathrm{imb}(T_0)$ always implies $m$-expansion, whereas `imb(T₀) < m`
  (`threeExcessiveNonExpandingBrick_properties`, with $m = 3$ and $\mathrm{imb} = 2$) fails
  $m$-expansion.
- Section 5.5 (Definition 5.36, Proposition 5.39, `arXiv:2608.20051` lines 1039 and 1073--1085):
  under the literal exact-size reading of $m$-extendability ("every matching of size $m$ extends to
  size $a$"), the boundary value $m = a = \mathrm{small}(T_0)$ holds tautologically whenever $T_0$
  admits a matching of size $a$ (and $m > a$ holds vacuously), whereas the proof uses
  $1$-extendability of single dots. For example, the $4$-vertex path $P_4$ (`p4Graph` / `p4Brick`
  on `Fin 4`, $a = b = 2$) is connected, isolated-free, and liminal ($\mathrm{characteristic} = 0$,
  hence not atomic), yet admits a unique matching of size $2$ and satisfies exact $2$-extendability.
  Under upward-closed $m$-extendability (`IsMExtendable`, matching Remark 5.38 on braces) the
  equivalence holds unconditionally for all $m > 0$, and under exact-size $m$-extendability
  (`IsExactMExtendable`) it holds sharply in Plummer's range $0 < m < \mathrm{small}(T_0)$ together
  with non-deficiency ($\exists M_0,\ |M_0| = \mathrm{small}(T_0)$).
-/

public section

namespace Papers.arxiv_2608_20051

section ExpandingAndSMC

variable {V : Type*}

/-- A brick `T₀` is *$m$-expanding* with respect to `G` if every nonempty column subset
`X ⊆ T₀.col` has at least `X.card + m` neighbors in `T₀.row`. -/
@[expose] def IsMExpanding (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) : Prop :=
  ∀ X ⊆ T₀.col, X.Nonempty → X.card + m ≤ (neighborsInRow G T₀ X).card

theorem isMExpanding_def (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsMExpanding G T₀ m ↔
      ∀ X ⊆ T₀.col, X.Nonempty → X.card + m ≤ (neighborsInRow G T₀ X).card := Iff.rfl
@[grind =] theorem isMExpanding_iff {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ} :
    IsMExpanding G T₀ m ↔
      ∀ X ⊆ T₀.col, X.Nonempty → X.card + m ≤ (neighborsInRow G T₀ X).card := Iff.rfl
theorem isMExpanding_brickGraph_iff (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsMExpanding (brickGraph G T₀) T₀ m ↔ IsMExpanding G T₀ m :=
  forall₂_congr fun _ hX ↦ imp_congr_right fun _ ↦ by rw [neighborsInRow_brickGraph_of_subset hX]

/-- Downward monotonicity of `IsMExpanding` in the expansion parameter. -/
theorem IsMExpanding.mono {G : SimpleGraph V} {T₀ : Brick V} {m₁ m₂ : ℕ}
    (h : IsMExpanding G T₀ m₂) (hle : m₁ ≤ m₂) : IsMExpanding G T₀ m₁ :=
  fun X hX hne ↦ (Nat.add_le_add_left hle X.card).trans (h X hX hne)

/-- Every `m`-expanding brick satisfies `SatisfiesColHall`. -/
theorem IsMExpanding.satisfiesColHall {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (h : IsMExpanding G T₀ m) : SatisfiesColHall G T₀ := fun X hX ↦ by
  by_cases hne : X.Nonempty
  · exact (Nat.le_add_right X.card m).trans (h X hX hne)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma exists_sdiff_hole_of_ssubset_col {G : SimpleGraph V} {T : Brick V}
    {X : Finset V} (hXne : X.Nonempty) (hXss : X ⊂ T.col)
    (hNne : (neighborsInRow G T X).Nonempty) (hNR : neighborsInRow G T X ≠ T.row) :
    ∃ V₀ : Brick V, IsHole G T V₀ ∧
      V₀.vcount = (T.row.card - (neighborsInRow G T X).card) + X.card := by
  classical
  have hNss : neighborsInRow G T X ⊂ T.row :=
    Finset.ssubset_iff_subset_ne.mpr ⟨neighborsInRow_subset G T X, hNR⟩
  let Y' : Finset V := T.row \ neighborsInRow G T X
  have hY'ss : Y' ⊂ T.row := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
    (let ⟨y, hy⟩ := hNne; ⟨y, neighborsInRow_subset G T X hy, Finset.notMem_sdiff_of_mem_right hy⟩)
  refine ⟨Brick.mk Y' X (Finset.sdiff_nonempty.mpr hNss.not_subset) hXne
    (T.disjoint.mono hXss.subset Finset.sdiff_subset), ⟨⟨hY'ss, hXss⟩,
      fun x hx y hy hadj ↦ (Finset.mem_sdiff.mp hy).2
        (mem_neighborsInRow.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hadj⟩)⟩, ?_⟩
  rw [Brick.vcount_def]; dsimp only [Y']
  rw [Finset.card_sdiff_of_subset (neighborsInRow_subset G T X)]

private lemma neighborsInRow_card_add_row_card_le {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hV₀ : IsHole G T₀ V₀) :
    (neighborsInRow G T₀ V₀.col).card + V₀.row.card ≤ T₀.row.card := by
  classical
  have hdisj : Disjoint (neighborsInRow G T₀ V₀.col) V₀.row := Finset.disjoint_left.mpr
    fun y hyN hyR ↦ let ⟨_, x, hxC, hadj⟩ := mem_neighborsInRow.mp hyN; hV₀.2 x hxC y hyR hadj
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card
    (Finset.union_subset (neighborsInRow_subset G T₀ V₀.col) hV₀.1.1.subset)

/-- If a vertically oriented brick `T₀` (`T₀.col.card ≤ T₀.row.card`) is `k`-expanding, then its
characteristic is at least `k`. -/
theorem IsMExpanding.le_characteristic {G : SimpleGraph V} {T₀ : Brick V} {k : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hexp : IsMExpanding G T₀ k) :
    (k : ℤ) ≤ characteristic G T₀ := by
  have hcol_pos := T₀.col_card_pos
  have htot : T₀.col.card + k ≤ T₀.row.card :=
    (hexp T₀.col Finset.Subset.rfl T₀.col_nonempty).trans
      (Finset.card_le_card (neighborsInRow_subset G T₀ T₀.col))
  have halpha : alphaP G T₀ ≤ T₀.row.card - k := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    have hX := hexp V₀.col hV₀.1.2.subset V₀.col_nonempty
    have hN := neighborsInRow_card_add_row_card_le hV₀
    rw [Brick.vcount_def]; omega
  rw [characteristic_of_le hle]; omega

/-- If `T₀.col.card ≤ T₀.row.card`, `0 < k`, and `IsMExpanding G T₀ k`, then `T₀` is `m`-excessive
for some `m ≥ k`. -/
theorem IsMExpanding.exists_isMExcessive {G : SimpleGraph V} {T₀ : Brick V} {k : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hk : 0 < k) (hexp : IsMExpanding G T₀ k) :
    ∃ m : ℕ, k ≤ m ∧ IsMExcessive G T₀ m := by
  have hchar := hexp.le_characteristic hle
  exact ⟨(characteristic G T₀).toNat, by omega, by omega, by omega⟩

/-- Every `k`-expanding vertically oriented brick with `0 < k` is excessive. -/
theorem IsMExpanding.isExcessive {G : SimpleGraph V} {T₀ : Brick V} {k : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hk : 0 < k) (hexp : IsMExpanding G T₀ k) :
    IsExcessive G T₀ := by
  have hchar := hexp.le_characteristic hle; rw [isExcessive_iff]; omega

/-- No vertically oriented brick can be `m`-expanding for `m > T₀.imb`: testing `X = T₀.col`
bounds the neighborhood size by `T₀.row.card = T₀.col.card + T₀.imb`. -/
theorem not_isMExpanding_of_imb_lt {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (himb : T₀.imb < m) :
    ¬ IsMExpanding G T₀ m := fun hexp ↦ by
  have htot : T₀.col.card + m ≤ T₀.row.card :=
    (hexp T₀.col Finset.Subset.rfl T₀.col_nonempty).trans
      (Finset.card_le_card (neighborsInRow_subset G T₀ T₀.col))
  have himb_eq := T₀.imb_of_le hle; omega

/-- Concrete $5 \times 3$ bipartite graph on `Fin 8` (columns `{0, 1, 2}`, rows `{3, 4, 5, 6, 7}`)
with all cross-edges except `(0, 3)`, witnessing a $3$-excessive brick that is not $3$-expanding. -/
@[expose] def threeExcessiveNonExpandingGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ ¬ (u = 0 ∧ v = 3)) ∨
    (v.1 < 3 ∧ 3 ≤ u.1 ∧ ¬ (v = 0 ∧ u = 3))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel threeExcessiveNonExpandingGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.1 < 3 ∧ 3 ≤ v.1 ∧ ¬ (u = 0 ∧ v = 3)) ∨
    (v.1 < 3 ∧ 3 ≤ u.1 ∧ ¬ (v = 0 ∧ u = 3))))

/-- Concrete $5 \times 3$ vertical brick on `Fin 8` (`col = {0, 1, 2}`, `row = {3, 4, 5, 6, 7}`). -/
@[expose] def threeExcessiveNonExpandingBrick : Brick (Fin 8) :=
  ⟨{3, 4, 5, 6, 7}, {0, 1, 2}, by decide, by decide, by decide⟩

/-- `threeExcessiveNonExpandingBrick` is an ambient, connected, isolated-free, vertical,
non-complete-bipartite brick that is $3$-excessive yet not $3$-expanding ($\mathrm{imb} = 2 < 3$).
-/
theorem threeExcessiveNonExpandingBrick_properties :
    IsAmbientGraph threeExcessiveNonExpandingGraph threeExcessiveNonExpandingBrick ∧
      threeExcessiveNonExpandingBrick.IsVertical ∧
      NoIsolated threeExcessiveNonExpandingGraph threeExcessiveNonExpandingBrick ∧
      threeExcessiveNonExpandingGraph.Connected ∧
      ¬ IsCompleteBipartiteBrick threeExcessiveNonExpandingGraph threeExcessiveNonExpandingBrick ∧
      IsMExcessive threeExcessiveNonExpandingGraph threeExcessiveNonExpandingBrick 3 ∧
      ¬ IsMExpanding threeExcessiveNonExpandingGraph threeExcessiveNonExpandingBrick 3 := by
  let G := threeExcessiveNonExpandingGraph
  let T₀ := threeExcessiveNonExpandingBrick
  have hamb : IsAmbientGraph G T₀ :=
    ⟨⟨Finset.disjoint_coe.mpr (by decide), by simp only [Finset.mem_coe]; decide⟩,
      by ext v; simp [T₀, threeExcessiveNonExpandingBrick]; omega⟩
  have hvert : T₀.IsVertical := by rw [Brick.isVertical_iff]; decide
  have hno : NoIsolated G T₀ := by rw [noIsolated_def]; decide
  have hconn : G.Connected := ⟨fun u v ↦ by
    have hto4 : ∀ x : Fin 8, G.Reachable x 4 := fun x ↦ by
      fin_cases x <;> first
        | exact .refl 4
        | exact SimpleGraph.Adj.reachable (by decide)
        | exact (SimpleGraph.Adj.reachable (by decide : G.Adj _ 1)).trans
            (SimpleGraph.Adj.reachable (by decide))
    exact (hto4 u).trans (hto4 v).symm⟩
  have hnc : ¬ IsCompleteBipartiteBrick G T₀ := by rw [isCompleteBipartiteBrick_def]; decide
  have halpha_ge : 2 ≤ alphaP G T₀ :=
    two_le_alphaP_of_exists_hole ((exists_hole_iff_not_isCompleteBipartiteBrick hno).mpr hnc)
  have halpha_le : alphaP G T₀ ≤ 2 := alphaP_le_iff.mpr fun V₀ hV₀ ↦ by
    have hc_sub : V₀.col ⊆ {0} := fun x hx ↦ by
      obtain ⟨y, hy⟩ := V₀.row_nonempty
      have hx₀ := hV₀.1.2.subset hx; have hy₀ := hV₀.1.1.subset hy; have hn := hV₀.2 x hx y hy
      revert hx₀ hy₀ hn; fin_cases x <;> fin_cases y <;> decide
    have hr_sub : V₀.row ⊆ {3} := fun y hy ↦ by
      obtain ⟨x, hx⟩ := V₀.col_nonempty
      have hx₀ := hV₀.1.2.subset hx; have hy₀ := hV₀.1.1.subset hy; have hn := hV₀.2 x hx y hy
      revert hx₀ hy₀ hn; fin_cases x <;> fin_cases y <;> decide
    have hc_le : V₀.col.card ≤ 1 := (Finset.card_le_card hc_sub).trans (by decide)
    have hr_le : V₀.row.card ≤ 1 := (Finset.card_le_card hr_sub).trans (by decide)
    rw [Brick.vcount_def]; omega
  have hlong : T₀.long = 5 := by rw [Brick.long_def]; decide
  have himb : T₀.imb = 2 := by rw [Brick.imb_def]; decide
  have hmexc : IsMExcessive G T₀ 3 := by
    rw [isMExcessive_iff, characteristic_def, hlong, Nat.le_antisymm halpha_le halpha_ge]; decide
  exact ⟨hamb, hvert, hno, hconn, hnc, hmexc,
    not_isMExpanding_of_imb_lt hvert.le (by rw [himb]; decide)⟩

/-- Strictness of `m`-excessiveness over `m`-expansion: there exists a connected, isolated-free,
vertical brick on `Fin 8` that is $3$-excessive yet not $3$-expanding. -/
theorem exists_isMExcessive_not_isMExpanding :
    ∃ (G : SimpleGraph (Fin 8)) (T₀ : Brick (Fin 8)),
      T₀.IsVertical ∧ NoIsolated G T₀ ∧ G.Connected ∧
        ¬ IsCompleteBipartiteBrick G T₀ ∧
        IsMExcessive G T₀ 3 ∧ ¬ IsMExpanding G T₀ 3 :=
  let hp := threeExcessiveNonExpandingBrick_properties
  ⟨threeExcessiveNonExpandingGraph, threeExcessiveNonExpandingBrick,
    hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

/-- Every vertically oriented (`T₀.col.card ≤ T₀.row.card`) isolated-free `m`-excessive brick is
`min m T₀.imb`-expanding. -/
theorem IsMExcessive.isMExpanding_min_of_le {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m) :
    IsMExpanding G T₀ (min m T₀.imb) := by
  classical
  intro X hX hXne
  have himb := T₀.imb_of_le hle
  by_cases hXall : X = T₀.col
  · subst hXall; rw [hno.neighborsInRow_col]; omega
  · by_cases hNR : neighborsInRow G T₀ X = T₀.row
    · rw [hNR]; have := Finset.card_le_card hX; omega
    · obtain ⟨V₀, hV₀, hvc⟩ := exists_sdiff_hole_of_ssubset_col hXne
        (Finset.ssubset_iff_subset_ne.mpr ⟨hX, hXall⟩) (hno.neighborsInRow_nonempty hX hXne) hNR
      have hv_le := hV₀.vcount_le_alphaP
      have hchar := hm.2; rw [characteristic_of_le hle] at hchar
      have hNsub := Finset.card_le_card (neighborsInRow_subset G T₀ X)
      rw [hvc] at hv_le; omega

/-- If `T₀` is an unbalanced vertical (`T₀.IsVertical`), isolated-free, `m`-excessive brick and
`m₀ = min m T₀.imb`, then `T₀` is `m₀`-expanding; moreover, when `T₀.imb ≤ m`,
`(neighborsInRow G T₀ T₀.col).card = T₀.col.card + T₀.imb` so `T₀` is strictly `T₀.imb`-expanding
(not `(T₀.imb + 1)`-expanding). -/
theorem IsMExcessive.isMExpanding_min {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hvert : T₀.IsVertical) (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m) :
    IsMExpanding G T₀ (min m T₀.imb) ∧
      (T₀.imb ≤ m →
        IsMExpanding G T₀ T₀.imb ∧
          (neighborsInRow G T₀ T₀.col).card = T₀.col.card + T₀.imb ∧
          ¬ IsMExpanding G T₀ (T₀.imb + 1)) := by
  have hexp := hm.isMExpanding_min_of_le hvert.le hno
  refine ⟨hexp, fun himb ↦ ⟨by rwa [min_eq_right himb] at hexp, ?_,
    not_isMExpanding_of_imb_lt hvert.le (Nat.lt_succ_self _)⟩⟩
  rw [hno.neighborsInRow_col, T₀.imb_of_le hvert.le]; have := hvert.le; omega

/-- Sharpness correction to Corollary 5.23 (`GridModelFinal_rev.tex:853-855`): whenever
`m ≤ T₀.imb` (including `m < T₀.imb`) on an isolated-free vertically oriented brick `T₀`,
`m`-excessiveness **does** imply `m`-expansion (`min m T₀.imb = m`). -/
theorem IsMExcessive.isMExpanding_of_le_imb {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m)
    (hm_le : m ≤ T₀.imb) : IsMExpanding G T₀ m := by
  simpa only [min_eq_left hm_le] using hm.isMExpanding_min_of_le hle hno

/-- The *Strong Marriage Condition* (SMC) on a brick `T₀`: every nonempty proper subset
`X ⊂ T₀.col` has at least `X.card + 1` neighbors in `T₀.row`. -/
@[expose] def SatisfiesSMC (G : SimpleGraph V) (T₀ : Brick V) : Prop :=
  ∀ X, X.Nonempty → X ⊂ T₀.col → X.card + 1 ≤ (neighborsInRow G T₀ X).card

theorem satisfiesSMC_def (G : SimpleGraph V) (T₀ : Brick V) :
    SatisfiesSMC G T₀ ↔
      ∀ X, X.Nonempty → X ⊂ T₀.col → X.card + 1 ≤ (neighborsInRow G T₀ X).card := Iff.rfl
@[grind =] theorem satisfiesSMC_iff {G : SimpleGraph V} {T₀ : Brick V} :
    SatisfiesSMC G T₀ ↔
      ∀ X, X.Nonempty → X ⊂ T₀.col → X.card + 1 ≤ (neighborsInRow G T₀ X).card := Iff.rfl
theorem satisfiesSMC_brickGraph_iff (G : SimpleGraph V) (T₀ : Brick V) :
    SatisfiesSMC (brickGraph G T₀) T₀ ↔ SatisfiesSMC G T₀ :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hX ↦ by
    rw [neighborsInRow_brickGraph_of_subset hX.subset]

/-- Every vertically oriented brick satisfying `SatisfiesSMC` is excessive. -/
theorem SatisfiesSMC.isExcessive_of_le {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hsmc : SatisfiesSMC G T₀) : IsExcessive G T₀ := by
  rw [isExcessive_iff_forall_isHole_vcount_lt_long, T₀.long_of_le hle]
  intro V₀ hV₀
  have hX := hsmc V₀.col V₀.col_nonempty hV₀.1.2
  have hN := neighborsInRow_card_add_row_card_le hV₀
  rw [Brick.vcount_def]; omega

/-- Every isolated-free vertically oriented excessive brick satisfies `SatisfiesSMC`. -/
theorem IsExcessive.satisfiesSMC_of_le {G : SimpleGraph V} {T₀ : Brick V}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) (hexc : IsExcessive G T₀) :
    SatisfiesSMC G T₀ := by
  classical
  intro X hXne hXss
  by_cases hNR : neighborsInRow G T₀ X = T₀.row
  · rw [hNR]; have := Finset.card_lt_card hXss; omega
  · obtain ⟨V₀, hV₀, hvc⟩ := exists_sdiff_hole_of_ssubset_col hXne hXss
      (hno.neighborsInRow_nonempty hXss.subset hXne) hNR
    have hv_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc V₀ hV₀
    have hNsub := Finset.card_le_card (neighborsInRow_subset G T₀ X)
    rw [hvc, T₀.long_of_le hle] at hv_lt; omega

/-- On any balanced isolated-free brick `T₀`, the Strong Marriage Condition is equivalent to
excessiveness (`SatisfiesSMC G T₀ ↔ IsExcessive G T₀`). -/
theorem satisfiesSMC_iff_isExcessive {G : SimpleGraph V} {T₀ : Brick V}
    (hbal : T₀.IsBalanced) (hno : NoIsolated G T₀) :
    SatisfiesSMC G T₀ ↔ IsExcessive G T₀ :=
  ⟨fun h ↦ h.isExcessive_of_le hbal.le, fun h ↦ h.satisfiesSMC_of_le hbal.le hno⟩

/-- Symmetric transpose invariance of `SatisfiesSMC` on balanced isolated-free bricks. -/
theorem satisfiesSMC_transpose_iff_of_isBalanced {G : SimpleGraph V} {T₀ : Brick V}
    (hbal : T₀.IsBalanced) (hno : NoIsolated G T₀) :
    SatisfiesSMC G T₀.transpose ↔ SatisfiesSMC G T₀ := by
  rw [satisfiesSMC_iff_isExcessive ((T₀.isBalanced_transpose_iff).mpr hbal)
      ((noIsolated_transpose_iff G T₀).mpr hno),
    isExcessive_transpose_iff, satisfiesSMC_iff_isExcessive hbal hno]

end ExpandingAndSMC

section ConnectivityAndExtendability

variable {V : Type*}

/-- Under `IsBipartiteBrick G T`, `T.induceGraph (brickGraph G T) = T.induceGraph G`. -/
theorem IsBipartiteBrick.induceGraph_brickGraph_eq {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) : T.induceGraph (brickGraph G T) = T.induceGraph G := by
  ext x y; exact (hbip.induceGraph_adj_iff_brickGraph_adj).symm

/-- Under `IsBipartiteBrick G T`, connectivity of `T.induceGraph (brickGraph G T)` agrees with
connectivity of `T.induceGraph G`. -/
theorem IsBipartiteBrick.connected_induceGraph_brickGraph_iff {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) :
    (T.induceGraph (brickGraph G T)).Connected ↔ (T.induceGraph G).Connected := by
  rw [hbip.induceGraph_brickGraph_eq]

/-- Graph isomorphism between `T.transpose.induceGraph (brickGraph G T.transpose)` and
`T.induceGraph (brickGraph G T)`. -/
noncomputable def induceGraphBrickGraphTransposeIso (G : SimpleGraph V) (T : Brick V) :
    (T.transpose.induceGraph (brickGraph G T.transpose)) ≃g (T.induceGraph (brickGraph G T)) where
  toFun v := ⟨v.1, T.verts_transpose ▸ v.2⟩
  invFun v := ⟨v.1, (T.verts_transpose).symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [brickGraph_transpose]

theorem connected_induceGraph_brickGraph_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    (T.transpose.induceGraph (brickGraph G T.transpose)).Connected ↔
      (T.induceGraph (brickGraph G T)).Connected :=
  (induceGraphBrickGraphTransposeIso G T).connected_iff
@[simp] theorem connected_induceGraph_transpose_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    (T.transpose.induceGraph (brickGraph G T)).Connected ↔
      (T.induceGraph (brickGraph G T)).Connected := by
  simpa only [brickGraph_transpose] using connected_induceGraph_brickGraph_transpose_iff G T
@[simp] theorem connected_induceGraph_brickGraph_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    (T.induceGraph (brickGraph (brickGraph G T) T)).Connected ↔
      (T.induceGraph (brickGraph G T)).Connected := by
  have heq : brickGraph (brickGraph G T) T = brickGraph G T := by
    ext u v; simp only [brickGraph_adj, and_self_right]
  rw [heq]

/-- Every connected brick `(T.induceGraph (brickGraph G T)).Connected` satisfies `NoIsolated G T`.
-/
theorem NoIsolated.of_connected {G : SimpleGraph V} {T : Brick V}
    (hconn : (T.induceGraph (brickGraph G T)).Connected) : NoIsolated G T := by
  refine ⟨fun x hxC ↦ ?_, fun y hyR ↦ ?_⟩
  · obtain ⟨y₀, hy₀R⟩ := T.row_nonempty
    obtain ⟨p⟩ := hconn ⟨x, T.col_subset_verts hxC⟩ ⟨y₀, T.row_subset_verts hy₀R⟩
    cases p with
    | nil => exact (T.notMem_row_of_mem_col hxC hy₀R).elim
    | @cons _ w _ hadj _ =>
      rcases (brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)).2 with ⟨_, hwR⟩ | ⟨hxR, _⟩
      · exact ⟨w.1, hwR, (brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)).1⟩
      · exact (T.notMem_row_of_mem_col hxC hxR).elim
  · obtain ⟨x₀, hx₀C⟩ := T.col_nonempty
    obtain ⟨p⟩ := hconn ⟨y, T.row_subset_verts hyR⟩ ⟨x₀, T.col_subset_verts hx₀C⟩
    cases p with
    | nil => exact (T.notMem_col_of_mem_row hyR hx₀C).elim
    | @cons _ w _ hadj _ =>
      rcases (brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)).2 with ⟨hyC, _⟩ | ⟨_, hwC⟩
      · exact (T.notMem_col_of_mem_row hyR hyC).elim
      · exact ⟨w.1, hwC, (brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)).1.symm⟩

/-- A brick `T` is *$m$-atomic* if its bipartite graph is connected and `T` is `m`-excessive. -/
@[expose] def IsMAtomic (G : SimpleGraph V) (T : Brick V) (m : ℕ) : Prop :=
  (T.induceGraph (brickGraph G T)).Connected ∧ IsMExcessive G T m

theorem isMAtomic_def (G : SimpleGraph V) (T : Brick V) (m : ℕ) :
    IsMAtomic G T m ↔ (T.induceGraph (brickGraph G T)).Connected ∧ IsMExcessive G T m := by rfl
@[simp, grind =] theorem isMAtomic_iff {G : SimpleGraph V} {T : Brick V} {m : ℕ} :
    IsMAtomic G T m ↔ (T.induceGraph (brickGraph G T)).Connected ∧ IsMExcessive G T m := Iff.rfl
theorem isMAtomic_transpose_iff (G : SimpleGraph V) (T : Brick V) (m : ℕ) :
    IsMAtomic G T.transpose m ↔ IsMAtomic G T m := by
  exact and_congr (connected_induceGraph_brickGraph_transpose_iff G T)
    (by simp [isMExcessive_iff])
theorem isMAtomic_brickGraph_iff (G : SimpleGraph V) (T : Brick V) (m : ℕ) :
    IsMAtomic (brickGraph G T) T m ↔ IsMAtomic G T m := by
  exact and_congr (connected_induceGraph_brickGraph_brickGraph_iff G T)
    (by simp [isMExcessive_iff])

/-- A brick `T` is *atomic* if its bipartite graph is connected and `T` is excessive. -/
@[expose] def IsAtomic (G : SimpleGraph V) (T : Brick V) : Prop :=
  (T.induceGraph (brickGraph G T)).Connected ∧ IsExcessive G T

theorem isAtomic_def (G : SimpleGraph V) (T : Brick V) :
    IsAtomic G T ↔ (T.induceGraph (brickGraph G T)).Connected ∧ IsExcessive G T := by rfl
@[simp, grind =] theorem isAtomic_iff {G : SimpleGraph V} {T : Brick V} :
    IsAtomic G T ↔ (T.induceGraph (brickGraph G T)).Connected ∧ IsExcessive G T := Iff.rfl
theorem isAtomic_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsAtomic G T.transpose ↔ IsAtomic G T := by
  exact and_congr (connected_induceGraph_brickGraph_transpose_iff G T)
    (isExcessive_transpose_iff G T)
theorem isAtomic_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    IsAtomic (brickGraph G T) T ↔ IsAtomic G T := by
  exact and_congr (connected_induceGraph_brickGraph_brickGraph_iff G T)
    (isExcessive_brickGraph_iff G T)

/-- `T` is atomic iff `T` is `m`-atomic for some `m : ℕ` (with `0 < m`). -/
theorem isAtomic_iff_exists_isMAtomic (G : SimpleGraph V) (T : Brick V) :
    IsAtomic G T ↔ ∃ m : ℕ, IsMAtomic G T m := by
  rw [isAtomic_iff, isExcessive_iff_exists_isMExcessive]
  exact ⟨fun ⟨hc, m, hm⟩ ↦ ⟨m, hc, hm⟩, fun ⟨m, hc, hm⟩ ↦ ⟨hc, m, hm⟩⟩

theorem IsMAtomic.isAtomic {G : SimpleGraph V} {T : Brick V} {m : ℕ} (h : IsMAtomic G T m) :
    IsAtomic G T := (isAtomic_iff_exists_isMAtomic G T).mpr ⟨m, h⟩
theorem IsAtomic.noIsolated {G : SimpleGraph V} {T : Brick V} (h : IsAtomic G T) :
    NoIsolated G T := NoIsolated.of_connected h.1
theorem IsBipartiteBrick.isAtomic_iff {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) :
    IsAtomic G T ↔ (T.induceGraph G).Connected ∧ IsExcessive G T := by
  rw [Papers.arxiv_2608_20051.isAtomic_iff, hbip.connected_induceGraph_brickGraph_iff]

/-- For any proper sub-brick `W` of `T₀`, `vertAux T₀ W hW` is a proper sub-brick of `T₀`. -/
theorem isProperBrick_vertAux (T₀ W : Brick V) (hW : IsProperBrick W T₀) :
    IsProperBrick (vertAux T₀ W hW) T₀ := by
  classical
  obtain ⟨y, hy⟩ := W.row_nonempty
  exact ⟨(Finset.ssubset_iff_of_subset (by simp [Finset.sdiff_subset])).mpr
      ⟨y, hW.1.subset hy, by simp [hy]⟩, by simpa only [vertAux_col] using hW.2⟩

/-- For any proper sub-brick `W` of `T₀`, `horizAux T₀ W hW` is a proper sub-brick of `T₀`. -/
theorem isProperBrick_horizAux (T₀ W : Brick V) (hW : IsProperBrick W T₀) :
    IsProperBrick (horizAux T₀ W hW) T₀ := by
  classical
  obtain ⟨x, hx⟩ := W.col_nonempty
  exact ⟨by simpa only [horizAux_row] using hW.1,
    (Finset.ssubset_iff_of_subset (by simp [Finset.sdiff_subset])).mpr
      ⟨x, hW.2.subset hx, by simp [hx]⟩⟩

/-- Grid-model connectivity of a brick `T₀`: `T₀` contains no proper sub-brick `W` whose vertical
and horizontal auxiliary bricks are both holes in `T₀`. -/
@[expose] def IsGridConnected (G : SimpleGraph V) (T₀ : Brick V) : Prop :=
  ¬ ∃ W : Brick V, ∃ hW : IsProperBrick W T₀,
    IsHole G T₀ (vertAux T₀ W hW) ∧ IsHole G T₀ (horizAux T₀ W hW)

theorem isGridConnected_def (G : SimpleGraph V) (T₀ : Brick V) :
    IsGridConnected G T₀ ↔ ¬ ∃ W : Brick V, ∃ hW : IsProperBrick W T₀,
      IsHole G T₀ (vertAux T₀ W hW) ∧ IsHole G T₀ (horizAux T₀ W hW) := Iff.rfl

private lemma isGridConnected_of_transpose {G : SimpleGraph V} {T₀ : Brick V}
    (h : IsGridConnected G T₀) : IsGridConnected G T₀.transpose := by
  rintro ⟨W, hW, hv, hh⟩
  have hWt : IsProperBrick W.transpose T₀ := by
    simpa using (isProperBrick_transpose_iff (T := W) (T₀ := T₀.transpose)).mpr hW
  have heq₁ : (vertAux T₀.transpose W hW).transpose = horizAux T₀ W.transpose hWt := by
    classical ext <;> simp
  have heq₂ : (horizAux T₀.transpose W hW).transpose = vertAux T₀ W.transpose hWt := by
    classical ext <;> simp
  exact h ⟨W.transpose, hWt,
    by simpa [heq₂] using (isHole_transpose_iff G T₀.transpose _).mpr hh,
    by simpa [heq₁] using (isHole_transpose_iff G T₀.transpose _).mpr hv⟩

@[simp] theorem isGridConnected_transpose_iff (G : SimpleGraph V) (T₀ : Brick V) :
    IsGridConnected G T₀.transpose ↔ IsGridConnected G T₀ :=
  ⟨fun h ↦ by simpa using isGridConnected_of_transpose h, isGridConnected_of_transpose⟩

private lemma isGridConnected_of_connected {G : SimpleGraph V} {T₀ : Brick V}
    (hconn : (T₀.induceGraph (brickGraph G T₀)).Connected) : IsGridConnected G T₀ := by
  classical
  rintro ⟨W, hW, hvHole, hhHole⟩
  have hclosed : ∀ {u v : T₀.verts},
      (T₀.induceGraph (brickGraph G T₀)).Adj u v → u.1 ∈ W.verts → v.1 ∈ W.verts := by
    intro u v hadj huW
    obtain ⟨hadjG, hparts⟩ := brickGraph_adj.mp (Brick.induceGraph_adj.mp hadj)
    rcases Brick.mem_verts.mp huW with huC | huR
    · rcases hparts with ⟨_, hvR₀⟩ | ⟨huR₀, _⟩
      · refine Brick.mem_verts.mpr (Or.inr (by_contra fun hvW ↦ ?_))
        exact hvHole.2 u.1 huC v.1 (by simp [hvR₀, hvW]) hadjG
      · exact (T₀.notMem_row_of_mem_col (hW.2.subset huC) huR₀).elim
    · rcases hparts with ⟨huC₀, _⟩ | ⟨_, hvC₀⟩
      · exact (T₀.notMem_col_of_mem_row (hW.1.subset huR) huC₀).elim
      · refine Brick.mem_verts.mpr (Or.inl (by_contra fun hvW ↦ ?_))
        exact hhHole.2 v.1 (by simp [hvC₀, hvW]) u.1 huR hadjG.symm
  have hreach : ∀ {u v : T₀.verts},
      (T₀.induceGraph (brickGraph G T₀)).Reachable u v → u.1 ∈ W.verts → v.1 ∈ W.verts := by
    intro u v hr huW
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact huW
    | cons hadj _ ih => exact ih (hclosed hadj huW)
  obtain ⟨x₀, hx₀⟩ := W.col_nonempty
  obtain ⟨x₁, hx₁₀, hx₁W⟩ := Finset.exists_of_ssubset hW.2
  have hx₁V : x₁ ∈ W.verts := hreach
    (hconn ⟨x₀, T₀.col_subset_verts (hW.2.subset hx₀)⟩ ⟨x₁, T₀.col_subset_verts hx₁₀⟩)
    (W.col_subset_verts hx₀)
  rcases Brick.mem_verts.mp hx₁V with hx₁C | hx₁R
  · exact hx₁W hx₁C
  · exact T₀.notMem_row_of_mem_col hx₁₀ (hW.1.subset hx₁R)

/-- Under `NoIsolated G T₀`, grid connectivity `IsGridConnected G T₀` is equivalent to graph
connectivity of `T₀.induceGraph (brickGraph G T₀)`. -/
theorem isGridConnected_iff_connected {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) :
    IsGridConnected G T₀ ↔ (T₀.induceGraph (brickGraph G T₀)).Connected := by
  classical
  refine ⟨fun hgrid ↦ ?_, isGridConnected_of_connected⟩
  let H := T₀.induceGraph (brickGraph G T₀)
  obtain ⟨x₀, hx₀⟩ := T₀.col_nonempty
  let u₀ : T₀.verts := ⟨x₀, T₀.col_subset_verts hx₀⟩
  have hne : Nonempty T₀.verts := ⟨u₀⟩
  have hr_all : ∀ u₁ : T₀.verts, H.Reachable u₀ u₁ := fun u₁ ↦ by
    by_contra hnr
    let C : Finset V := T₀.verts.attach.filter (fun v ↦ H.Reachable u₀ v) |>.map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hmemC : ∀ (v : V) (hv : v ∈ T₀.verts), v ∈ C ↔ H.Reachable u₀ ⟨v, hv⟩ := by
      intro v hv
      simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨w, hr, hw⟩ ↦ by subst hw; exact hr, fun hr ↦ ⟨⟨v, hv⟩, hr, rfl⟩⟩
    have hx₀C : x₀ ∈ C ∩ T₀.col :=
      Finset.mem_inter.mpr ⟨(hmemC x₀ u₀.2).mpr (.refl u₀), hx₀⟩
    obtain ⟨y₀, hy₀R, hadj₀⟩ := hno.1 x₀ hx₀
    have hy₀V : y₀ ∈ T₀.verts := T₀.row_subset_verts hy₀R
    have hy₀C : y₀ ∈ C ∩ T₀.row := Finset.mem_inter.mpr
      ⟨(hmemC y₀ hy₀V).mpr (SimpleGraph.Adj.reachable
        (brickGraph_adj.mpr ⟨hadj₀, Or.inl ⟨hx₀, hy₀R⟩⟩)), hy₀R⟩
    have hcol_ne : (C ∩ T₀.col).Nonempty := ⟨x₀, hx₀C⟩
    have hrow_ne : (C ∩ T₀.row).Nonempty := ⟨y₀, hy₀C⟩
    have hnot_both : ∃ xc ∈ T₀.col, xc ∉ C ∧ ∃ yr ∈ T₀.row, yr ∉ C := by
      rcases Brick.mem_verts.mp u₁.2 with hu₁C | hu₁R
      · obtain ⟨y₁, hy₁R, hadj₁⟩ := hno.1 u₁.1 hu₁C
        have hy₁V : y₁ ∈ T₀.verts := T₀.row_subset_verts hy₁R
        refine ⟨u₁.1, hu₁C, fun hc ↦ hnr ((hmemC u₁.1 u₁.2).mp hc), y₁, hy₁R, fun hc ↦ hnr ?_⟩
        exact ((hmemC y₁ hy₁V).mp hc).trans (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj₁.symm, Or.inr ⟨hy₁R, hu₁C⟩⟩))
      · obtain ⟨x₁, hx₁C, hadj₁⟩ := hno.2 u₁.1 hu₁R
        have hx₁V : x₁ ∈ T₀.verts := T₀.col_subset_verts hx₁C
        refine ⟨x₁, hx₁C, fun hc ↦ hnr ?_, u₁.1, hu₁R, fun hc ↦ hnr ((hmemC u₁.1 u₁.2).mp hc)⟩
        exact ((hmemC x₁ hx₁V).mp hc).trans (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj₁, Or.inl ⟨hx₁C, hu₁R⟩⟩))
    obtain ⟨xc, hxcT, hxcC, yr, hyrT, hyrC⟩ := hnot_both
    let W : Brick V := T₀.inducedBy C hrow_ne hcol_ne
    have hW : IsProperBrick W T₀ :=
      ⟨(Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
          ⟨yr, hyrT, fun h ↦ hyrC (Finset.mem_inter.mp h).1⟩,
        (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
          ⟨xc, hxcT, fun h ↦ hxcC (Finset.mem_inter.mp h).1⟩⟩
    refine hgrid ⟨W, hW, ⟨isProperBrick_vertAux T₀ W hW, fun x hx y hy hadj ↦ ?_⟩,
      ⟨isProperBrick_horizAux T₀ W hW, fun x hx y hy hadj ↦ ?_⟩⟩
    · have hxW : x ∈ C ∧ x ∈ T₀.col := Finset.mem_inter.mp (by simpa [W] using hx)
      have hyW : y ∈ T₀.row ∧ y ∉ C ∩ T₀.row := Finset.mem_sdiff.mp (by simpa [W] using hy)
      have hrX : H.Reachable u₀ ⟨x, T₀.col_subset_verts hxW.2⟩ := (hmemC x _).mp hxW.1
      have hrY : H.Reachable u₀ ⟨y, T₀.row_subset_verts hyW.1⟩ :=
        hrX.trans (SimpleGraph.Adj.reachable (brickGraph_adj.mpr ⟨hadj, Or.inl ⟨hxW.2, hyW.1⟩⟩))
      exact hyW.2 (Finset.mem_inter.mpr ⟨(hmemC y _).mpr hrY, hyW.1⟩)
    · have hxW : x ∈ T₀.col ∧ x ∉ C ∩ T₀.col := Finset.mem_sdiff.mp (by simpa [W] using hx)
      have hyW : y ∈ C ∧ y ∈ T₀.row := Finset.mem_inter.mp (by simpa [W] using hy)
      have hrY : H.Reachable u₀ ⟨y, T₀.row_subset_verts hyW.2⟩ := (hmemC y _).mp hyW.1
      have hrX : H.Reachable u₀ ⟨x, T₀.col_subset_verts hxW.1⟩ :=
        hrY.trans (SimpleGraph.Adj.reachable
          (brickGraph_adj.mpr ⟨hadj.symm, Or.inr ⟨hyW.2, hxW.1⟩⟩))
      exact hxW.2 (Finset.mem_inter.mpr ⟨(hmemC x _).mpr hrX, hxW.1⟩)
  exact @SimpleGraph.Connected.mk _ H (fun a b ↦ (hr_all a).symm.trans (hr_all b)) hne

/-- Upward-closed *$m$-extendability* of a brick `T₀`: every grid matching `M` in `T₀` of
cardinality at most `m` extends to a grid matching `M'` of cardinality `T₀.small`. -/
@[expose] def IsMExtendable (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) : Prop :=
  ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card ≤ m →
    ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.small

/-- Definitional unfolding of `IsMExtendable`. -/
theorem isMExtendable_def (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsMExtendable G T₀ m ↔ ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card ≤ m →
      ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.small := Iff.rfl

/-- Unfolding characterization of `IsMExtendable`. -/
@[grind =] theorem isMExtendable_iff {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ} :
    IsMExtendable G T₀ m ↔ ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card ≤ m →
      ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.small := Iff.rfl

/-- Literal exact-size *$m$-extendability* of a brick `T₀`: every grid matching `M` in `T₀` of
cardinality `m` extends to a grid matching `M'` of cardinality `T₀.small`. -/
@[expose] def IsExactMExtendable (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) : Prop :=
  ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card = m →
    ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.small

/-- Definitional unfolding of `IsExactMExtendable`. -/
theorem isExactMExtendable_def (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsExactMExtendable G T₀ m ↔ ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card = m →
      ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.small := Iff.rfl

/-- Unfolding characterization of `IsExactMExtendable`. -/
@[grind =] theorem isExactMExtendable_iff {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ} :
    IsExactMExtendable G T₀ m ↔ ∀ M : Finset (V × V), IsGridMatching G T₀ M → M.card = m →
      ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.small := Iff.rfl

/-- `IsMExtendable` implies `IsExactMExtendable` for the same parameter `m`. -/
theorem IsMExtendable.isExactMExtendable {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (h : IsMExtendable G T₀ m) : IsExactMExtendable G T₀ m :=
  fun M hM heq ↦ h M hM heq.le

/-- Downward monotonicity of `IsMExtendable` in `m`. -/
theorem IsMExtendable.mono {G : SimpleGraph V} {T₀ : Brick V} {m₁ m₂ : ℕ}
    (h : IsMExtendable G T₀ m₂) (hle : m₁ ≤ m₂) : IsMExtendable G T₀ m₁ :=
  fun M hM hcard ↦ h M hM (hcard.trans hle)

private lemma gridMatchingTranspose_mono {M₁ M₂ : Finset (V × V)} (h : M₁ ⊆ M₂) :
    gridMatchingTranspose M₁ ⊆ gridMatchingTranspose M₂ :=
  fun _ hc ↦ mem_gridMatchingTranspose.mpr (h (mem_gridMatchingTranspose.mp hc))

private lemma isMExtendable_of_transpose {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (h : IsMExtendable G T₀.transpose m) : IsMExtendable G T₀ m := fun M hM hcard ↦ by
  obtain ⟨M', hM', hsub, hc⟩ := h (gridMatchingTranspose M)
    ((isGridMatching_transpose_iff G T₀ M).mpr hM) (by simpa)
  exact ⟨gridMatchingTranspose M',
    (isGridMatching_transpose_iff G T₀ _).mp (by simpa using hM'),
    by simpa using gridMatchingTranspose_mono hsub, by simpa using hc⟩

/-- `IsMExtendable` is invariant under `Brick.transpose`. -/
theorem isMExtendable_transpose_iff (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsMExtendable G T₀.transpose m ↔ IsMExtendable G T₀ m :=
  ⟨isMExtendable_of_transpose, fun h ↦ isMExtendable_of_transpose (by simpa using h)⟩

private lemma isExactMExtendable_of_transpose {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (h : IsExactMExtendable G T₀.transpose m) : IsExactMExtendable G T₀ m := fun M hM hcard ↦ by
  obtain ⟨M', hM', hsub, hc⟩ := h (gridMatchingTranspose M)
    ((isGridMatching_transpose_iff G T₀ M).mpr hM) (by simpa)
  exact ⟨gridMatchingTranspose M',
    (isGridMatching_transpose_iff G T₀ _).mp (by simpa using hM'),
    by simpa using gridMatchingTranspose_mono hsub, by simpa using hc⟩

/-- `IsExactMExtendable` is invariant under `Brick.transpose`. -/
theorem isExactMExtendable_transpose_iff (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsExactMExtendable G T₀.transpose m ↔ IsExactMExtendable G T₀ m :=
  ⟨isExactMExtendable_of_transpose, fun h ↦ isExactMExtendable_of_transpose (by simpa using h)⟩

/-- `IsMExtendable` depends only on `brickGraph G T₀`. -/
theorem isMExtendable_brickGraph_iff (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsMExtendable (brickGraph G T₀) T₀ m ↔ IsMExtendable G T₀ m := by
  simp only [IsMExtendable, isGridMatching_brickGraph_iff]

/-- `IsExactMExtendable` depends only on `brickGraph G T₀`. -/
theorem isExactMExtendable_brickGraph_iff (G : SimpleGraph V) (T₀ : Brick V) (m : ℕ) :
    IsExactMExtendable (brickGraph G T₀) T₀ m ↔ IsExactMExtendable G T₀ m := by
  simp only [IsExactMExtendable, isGridMatching_brickGraph_iff]

private lemma isMExtendable_of_isMExcessive_of_le {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m) :
    IsMExtendable G T₀ m := by
  classical
  intro M hM hMle
  have hsmall : T₀.small = T₀.col.card := T₀.small_of_le hle
  have hMcol : M.card ≤ T₀.col.card := hM.card_le_col
  by_cases hM0 : M.card = 0
  · have hemp : M = ∅ := Finset.card_eq_zero.mp hM0
    subst hemp
    have hhole : SatisfiesHoleCondition G T₀ :=
      (satisfiesHoleCondition_iff_not_isDeficient G T₀).mpr
        (by rw [isDeficient_iff, hm.2]; omega)
    obtain ⟨M', hM', hc⟩ :=
      (exists_isGridMatching_card_small_iff_satisfiesHoleCondition hno).mpr hhole
    exact ⟨M', hM', Finset.empty_subset _, hc⟩
  · by_cases hMfull : M.card = T₀.col.card
    · exact ⟨M, hM, Finset.Subset.rfl, hMfull.trans hsmall.symm⟩
    · have hMpos : 0 < M.card := Nat.pos_of_ne_zero hM0
      have hMlt_col : M.card < T₀.col.card := Nat.lt_of_le_of_ne hMcol hMfull
      have hMlt_row : M.card < T₀.row.card := lt_of_lt_of_le hMlt_col hle
      let rM : Finset V := M.image Prod.fst
      let cM : Finset V := M.image Prod.snd
      have hrM_sub : rM ⊆ T₀.row := Finset.image_subset_iff.mpr fun c hc ↦ (hM.1 c hc).1
      have hcM_sub : cM ⊆ T₀.col := Finset.image_subset_iff.mpr fun c hc ↦ (hM.1 c hc).2.1
      have hrM_card : rM.card = M.card := Finset.card_image_of_injOn hM.injOn_fst
      have hcM_card : cM.card = M.card := Finset.card_image_of_injOn hM.injOn_snd
      have hrM_ss : rM ⊂ T₀.row := Finset.ssubset_iff_subset_ne.mpr
        ⟨hrM_sub, fun heq ↦ by rw [heq] at hrM_card; omega⟩
      have hcM_ss : cM ⊂ T₀.col := Finset.ssubset_iff_subset_ne.mpr
        ⟨hcM_sub, fun heq ↦ by rw [heq] at hcM_card; omega⟩
      let R : Brick V := Brick.mk (T₀.row \ rM) (T₀.col \ cM)
        (Finset.sdiff_nonempty.mpr hrM_ss.not_subset)
        (Finset.sdiff_nonempty.mpr hcM_ss.not_subset)
        (T₀.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset)
      have hR_hall : SatisfiesColHall G R := by
        intro X hX
        by_cases hXe : X = ∅
        · subst hXe; simp
        · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXe
          obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hMpos
          have hXss : X ⊂ T₀.col := (Finset.ssubset_iff_of_subset
            (hX.trans Finset.sdiff_subset)).mpr
            ⟨c₀.2, (hM.1 c₀ hc₀).2.1, fun hx ↦
              (Finset.mem_sdiff.mp (hX hx)).2 (Finset.mem_image_of_mem Prod.snd hc₀)⟩
          have hN_eq : neighborsInRow G R X = neighborsInRow G T₀ X \ rM := by
            ext y; simp only [mem_neighborsInRow, Finset.mem_sdiff, R]; tauto
          have hN_sdiff : (neighborsInRow G T₀ X).card ≤
              (neighborsInRow G R X).card + rM.card := by
            rw [hN_eq]
            have hcov : neighborsInRow G T₀ X ⊆ (neighborsInRow G T₀ X \ rM) ∪ rM := fun y hy ↦ by
              by_cases hyr : y ∈ rM
              · exact Finset.mem_union_right _ hyr
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyr⟩)
            exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          by_cases hNR : neighborsInRow G T₀ X = T₀.row
          · rw [hN_eq, hNR, Finset.card_sdiff_of_subset hrM_sub]
            have hXcard : X.card ≤ T₀.col.card - cM.card := by
              rw [← Finset.card_sdiff_of_subset hcM_sub]; exact Finset.card_le_card hX
            omega
          · have hNne : (neighborsInRow G T₀ X).Nonempty :=
              hno.neighborsInRow_nonempty hXss.subset hXne
            obtain ⟨V₀, hV₀, hvc⟩ := exists_sdiff_hole_of_ssubset_col hXne hXss hNne hNR
            have hv_le : V₀.vcount ≤ alphaP G T₀ := hV₀.vcount_le_alphaP
            have hchar := hm.2; rw [characteristic_of_le hle] at hchar
            have hNsub := Finset.card_le_card (neighborsInRow_subset G T₀ X)
            rw [hvc] at hv_le; omega
      obtain ⟨M₂, hM₂, hM₂c⟩ :=
        (exists_isGridMatching_card_col_iff_satisfiesColHall G R).mpr hR_hall
      have hR_sub : IsSubBrick R T₀ := ⟨Finset.sdiff_subset, Finset.sdiff_subset⟩
      have hdisj : Disjoint M M₂ := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
        (Finset.mem_sdiff.mp (hM₂.1 c hc₂).1).2 (Finset.mem_image_of_mem Prod.fst hc₁)
      have hunion : IsGridMatching G T₀ (M ∪ M₂) := by
        refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
        · rcases Finset.mem_union.mp hc with hc₁ | hc₂
          · exact hM.1 c hc₁
          · exact (hM₂.mono hR_sub).1 c hc₂
        · rcases Finset.mem_union.mp hc₁ with hc₁' | hc₁' <;>
            rcases Finset.mem_union.mp hc₂ with hc₂' | hc₂'
          · exact hM.2 c₁ hc₁' c₂ hc₂' hne
          · exact ⟨fun hr ↦ (Finset.mem_sdiff.mp (hM₂.1 c₂ hc₂').1).2
              (hr ▸ Finset.mem_image_of_mem Prod.fst hc₁'),
              fun hc ↦ (Finset.mem_sdiff.mp (hM₂.1 c₂ hc₂').2.1).2
              (hc ▸ Finset.mem_image_of_mem Prod.snd hc₁')⟩
          · exact ⟨fun hr ↦ (Finset.mem_sdiff.mp (hM₂.1 c₁ hc₁').1).2
              (hr.symm ▸ Finset.mem_image_of_mem Prod.fst hc₂'),
              fun hc ↦ (Finset.mem_sdiff.mp (hM₂.1 c₁ hc₁').2.1).2
              (hc.symm ▸ Finset.mem_image_of_mem Prod.snd hc₂')⟩
          · exact hM₂.2 c₁ hc₁' c₂ hc₂' hne
      have hcard_union : (M ∪ M₂).card = T₀.small := by
        rw [Finset.card_union_of_disjoint hdisj, hM₂c, hsmall]
        dsimp only [R]
        rw [Finset.card_sdiff_of_subset hcM_sub, hcM_card]; omega
      exact ⟨M ∪ M₂, hunion, Finset.subset_union_left, hcard_union⟩

/-- Quantitative extendability of `m`-excessive bricks: every isolated-free `m`-excessive brick
`T₀` is `m`-extendable (`IsMExtendable G T₀ m`). -/
theorem IsMExcessive.isMExtendable {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m) : IsMExtendable G T₀ m := by
  rcases le_total T₀.col.card T₀.row.card with hle | hge
  · exact isMExtendable_of_isMExcessive_of_le hle hno hm
  · rw [← isMExtendable_transpose_iff]
    exact isMExtendable_of_isMExcessive_of_le hge ((noIsolated_transpose_iff G T₀).mpr hno)
      (by simpa [isMExcessive_iff] using hm)

/-- Every isolated-free `m`-excessive brick satisfies exact-size `m`-extendability. -/
theorem IsMExcessive.isExactMExtendable {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m) : IsExactMExtendable G T₀ m :=
  (hm.isMExtendable hno).isExactMExtendable

/-- Vertically oriented extendability: if `T₀.col.card ≤ T₀.row.card`, `NoIsolated G T₀`, and
`IsMExcessive G T₀ m`, then every grid matching of size at most `m` extends to a grid matching of
size `T₀.col.card`. -/
theorem IsMExcessive.exists_extension_card_col {G : SimpleGraph V} {T₀ : Brick V} {m : ℕ}
    (hle : T₀.col.card ≤ T₀.row.card) (hno : NoIsolated G T₀) (hm : IsMExcessive G T₀ m)
    {M : Finset (V × V)} (hM : IsGridMatching G T₀ M) (hcard : M.card ≤ m) :
    ∃ M' : Finset (V × V), IsGridMatching G T₀ M' ∧ M ⊆ M' ∧ M'.card = T₀.col.card := by
  obtain ⟨M', hM', hsub, hc⟩ := hm.isMExtendable hno M hM hcard
  exact ⟨M', hM', hsub, hc.trans (T₀.small_of_le hle)⟩

/-- Unconditional characterization of atomicity via upward-closed `m`-extendability: under
`NoIsolated G T₀`, `T₀` is atomic iff `T₀` is connected and `m`-extendable for some `m > 0`. -/
theorem isAtomic_iff_connected_and_exists_isMExtendable {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) :
    IsAtomic G T₀ ↔
      (T₀.induceGraph (brickGraph G T₀)).Connected ∧ ∃ m > 0, IsMExtendable G T₀ m := by
  classical
  refine ⟨fun ⟨hconn, hexc⟩ ↦ ?_, fun ⟨hconn, m, hm_pos, hext⟩ ↦ ⟨hconn, ?_⟩⟩
  · obtain ⟨m, hm⟩ := (isExcessive_iff_exists_isMExcessive G T₀).mp hexc
    exact ⟨hconn, m, hm.1, hm.isMExtendable hno⟩
  · obtain ⟨M₀, hM₀, -, hM₀c⟩ := hext ∅ (isGridMatching_empty G T₀) (Nat.zero_le m)
    have hhole : SatisfiesHoleCondition G T₀ :=
      (exists_isGridMatching_card_small_iff_satisfiesHoleCondition hno).mp ⟨M₀, hM₀, hM₀c⟩
    have hndef : ¬ IsDeficient G T₀ :=
      (satisfiesHoleCondition_iff_not_isDeficient G T₀).mp hhole
    by_contra hne
    have hlim : IsLiminal G T₀ := by
      rcases characteristic_trichotomy G T₀ with ⟨he, _, _⟩ | ⟨_, hl, _⟩ | ⟨_, _, hd⟩
      · exact (hne he).elim
      · exact hl
      · exact (hndef hd).elim
    obtain ⟨⟨V₀, hV₀, hv⟩, hall⟩ := (isLiminal_iff_holes G T₀).mp hlim
    have hmh : IsMaxHole G T₀ V₀ := ⟨hV₀, fun Z hZ ↦ hv ▸ hall Z hZ⟩
    let U : Brick V := remoteMate T₀ V₀ hmh.1.1
    have hU_dotFree : IsDotFree G U := fun x hx y hy hadj ↦ by
      have hsing : IsGridMatching G T₀ {(y, x)} := isGridMatching_singleton
        (Finset.sdiff_subset (remoteMate_row T₀ V₀ hmh.1.1 ▸ hy))
        (Finset.sdiff_subset (remoteMate_col T₀ V₀ hmh.1.1 ▸ hx)) hadj
      obtain ⟨M', hM', hsub, hM'c⟩ := hext {(y, x)} hsing (by rw [Finset.card_singleton]; omega)
      exact (isForbiddenDot_of_mem_remoteMate (cell := (y, x)) hno hne hmh hy hx hadj).2
        M' hM' hM'c (hsub (Finset.mem_singleton_self _))
    let W : Brick V := vertAux T₀ V₀ hmh.1.1
    have hW : IsProperBrick W T₀ := isProperBrick_vertAux T₀ V₀ hmh.1.1
    have hvert_eq : vertAux T₀ W hW = V₀ := by
      ext v
      · simp [W, Finset.sdiff_sdiff_eq_self hmh.1.1.1.subset]
      · simp [W]
    have hhoriz_eq : horizAux T₀ W hW = U := by
      ext v <;> simp [W, U]
    exact (isGridConnected_iff_connected hno).mpr hconn
      ⟨W, hW, hvert_eq ▸ hV₀, hhoriz_eq ▸ ⟨isProperBrick_remoteMate T₀ V₀ hmh.1.1, hU_dotFree⟩⟩

/-- Sharp Plummer-range characterization of atomicity via exact-size `m`-extendability: for any
isolated-free brick `T₀` with `2 ≤ T₀.small`, `T₀` is atomic iff `T₀` is connected, admits a
grid matching of size `T₀.small`, and satisfies `IsExactMExtendable G T₀ m` for some
`0 < m < T₀.small`. -/
theorem isAtomic_iff_connected_and_exists_isExactMExtendable {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) (hsmall : 2 ≤ T₀.small) :
    IsAtomic G T₀ ↔
      (T₀.induceGraph (brickGraph G T₀)).Connected ∧
        ∃ m : ℕ, 0 < m ∧ m < T₀.small ∧
          (∃ M₀ : Finset (V × V), IsGridMatching G T₀ M₀ ∧ M₀.card = T₀.small) ∧
          IsExactMExtendable G T₀ m := by
  classical
  refine ⟨fun hatom ↦ ?_, fun ⟨hconn, m, hm_pos, hm_lt, ⟨M₀, hM₀, hM₀c⟩, hext⟩ ↦ ?_⟩
  · obtain ⟨hconn, k, hk_pos, hk_ext⟩ :=
      (isAtomic_iff_connected_and_exists_isMExtendable hno).mp hatom
    have h1_ext : IsMExtendable G T₀ 1 := hk_ext.mono hk_pos
    obtain ⟨M₀, hM₀, -, hM₀c⟩ := h1_ext ∅ (isGridMatching_empty G T₀) (Nat.zero_le 1)
    exact ⟨hconn, 1, Nat.zero_lt_one, hsmall, ⟨M₀, hM₀, hM₀c⟩, h1_ext.isExactMExtendable⟩
  · refine (isAtomic_iff_connected_and_exists_isMExtendable hno).mpr ⟨hconn, 1, Nat.zero_lt_one, ?_⟩
    intro M hM hMle
    rcases Nat.eq_zero_or_pos M.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]; exact ⟨M₀, hM₀, Finset.empty_subset _, hM₀c⟩
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hMle hpos)
      have hc := hM.1 c (Finset.mem_singleton_self c)
      let M₀' : Finset (V × V) := M₀.filter fun d ↦ DoNotSee c d
      let badR : Finset (V × V) := M₀.filter fun d ↦ d.1 = c.1
      let badC : Finset (V × V) := M₀.filter fun d ↦ d.2 = c.2
      have hbadR_le : badR.card ≤ 1 := by
        have hsub : badR.image Prod.fst ⊆ {c.1} :=
          Finset.image_subset_iff.mpr fun d hd ↦
            Finset.mem_singleton.mpr (Finset.mem_filter.mp hd).2
        rw [← Finset.card_image_of_injOn (hM₀.injOn_fst.mono (Finset.filter_subset _ _))]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hbadC_le : badC.card ≤ 1 := by
        have hsub : badC.image Prod.snd ⊆ {c.2} :=
          Finset.image_subset_iff.mpr fun d hd ↦
            Finset.mem_singleton.mpr (Finset.mem_filter.mp hd).2
        rw [← Finset.card_image_of_injOn (hM₀.injOn_snd.mono (Finset.filter_subset _ _))]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hcov : M₀ ⊆ M₀' ∪ (badR ∪ badC) := fun d hd ↦ by
        by_cases hdns : DoNotSee c d
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hd, hdns⟩))
        · simp only [doNotSee_iff, not_and_or, not_ne_iff] at hdns
          rcases hdns with hr | hc'
          · exact Finset.mem_union.mpr
              (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hd, hr.symm⟩))))
          · exact Finset.mem_union.mpr
              (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hd, hc'.symm⟩))))
      have hcard_cov : M₀.card ≤ M₀'.card + (badR.card + badC.card) :=
        (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hM₀'_ge : m - 1 ≤ M₀'.card := by omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hM₀'_ge
      have hc_notMem : c ∉ S := fun hcS ↦
        (Finset.mem_filter.mp (hS_sub hcS)).2.1 rfl
      have hins_match : IsGridMatching G T₀ (insert c S) := by
        refine ⟨fun d hd ↦ ?_, fun d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩
        · rcases Finset.mem_insert.mp hd with rfl | hdS
          · exact hc
          · exact hM₀.1 d (Finset.filter_subset _ _ (hS_sub hdS))
        · rcases Finset.mem_insert.mp hd₁ with rfl | hd₁S <;>
            rcases Finset.mem_insert.mp hd₂ with rfl | hd₂S
          · exact (hne rfl).elim
          · exact (Finset.mem_filter.mp (hS_sub hd₂S)).2
          · exact (Finset.mem_filter.mp (hS_sub hd₁S)).2.symm
          · exact hM₀.2 d₁ (Finset.filter_subset _ _ (hS_sub hd₁S))
              d₂ (Finset.filter_subset _ _ (hS_sub hd₂S)) hne
      have hins_card : (insert c S).card = m := by
        rw [Finset.card_insert_of_notMem hc_notMem, hS_card]; omega
      obtain ⟨M', hM', hins_sub, hM'c⟩ := hext (insert c S) hins_match hins_card
      exact ⟨M', hM',
        Finset.singleton_subset_iff.mpr (hins_sub (Finset.mem_insert_self c S)), hM'c⟩

/-- Every brick `T₀` tautologically satisfies `IsExactMExtendable G T₀ m` for all
`m ≥ T₀.small`. -/
theorem isExactMExtendable_of_small_le (G : SimpleGraph V) (T₀ : Brick V) {m : ℕ}
    (hm : T₀.small ≤ m) : IsExactMExtendable G T₀ m := fun M hM hcard ↦ by
  have hle := hM.card_le_small
  exact ⟨M, hM, Finset.Subset.rfl, by omega⟩

/-- The $4$-vertex path graph $P_4$ on `Fin 4` (`2 - 0 - 3 - 1`, columns `{0, 1}`, rows `{2, 3}`).
-/
@[expose] def p4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 3)) ∨
    ((v = 0 ∧ (u = 2 ∨ u = 3)) ∨ (v = 1 ∧ u = 3))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel p4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    ((u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 3)) ∨
    ((v = 0 ∧ (u = 2 ∨ u = 3)) ∨ (v = 1 ∧ u = 3))))

/-- Balanced $2 \times 2$ brick for $P_4$ on `Fin 4` with columns `{0, 1}` and rows `{2, 3}`. -/
@[expose] def p4Brick : Brick (Fin 4) :=
  ⟨{2, 3}, {0, 1}, by decide, by decide, by decide⟩

/-- Boundary counterexample on $P_4$ (`Fin 4`): `p4Brick` is an ambient, balanced ($2 \times 2$),
connected, isolated-free, non-complete-bipartite brick that admits a perfect matching of size `2`
and satisfies exact $2$-extendability (`IsExactMExtendable p4Graph p4Brick 2`), yet is liminal
($\mathrm{characteristic} = 0$), not atomic, and has a forbidden dot `(3, 0)`. -/
theorem p4Brick_counterexample :
    IsAmbientGraph p4Graph p4Brick ∧
      p4Brick.IsBalanced ∧
      (p4Brick.induceGraph (brickGraph p4Graph p4Brick)).Connected ∧
      NoIsolated p4Graph p4Brick ∧
      ¬ IsCompleteBipartiteBrick p4Graph p4Brick ∧
      (∃ M : Finset (Fin 4 × Fin 4), IsGridMatching p4Graph p4Brick M ∧ M.card = 2) ∧
      IsExactMExtendable p4Graph p4Brick 2 ∧
      IsLiminal p4Graph p4Brick ∧
      ¬ IsAtomic p4Graph p4Brick ∧
      IsForbiddenDot p4Graph p4Brick (3, 0) := by
  have hamb : IsAmbientGraph p4Graph p4Brick :=
    ⟨⟨Finset.disjoint_coe.mpr (by decide), by simp only [Finset.mem_coe]; decide⟩,
      by ext v; simp [p4Brick]; omega⟩
  have hbal : p4Brick.IsBalanced := by rw [Brick.isBalanced_iff]; decide
  have hbip : IsBipartiteBrick p4Graph p4Brick := IsBipartiteBrick.of_isBipartiteWith hamb.1
  have hconnG : p4Graph.Connected := ⟨fun u v ↦ by
    have hto0 : ∀ x : Fin 4, p4Graph.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact (SimpleGraph.Adj.reachable (by decide : p4Graph.Adj 1 3)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (hto0 u).trans (hto0 v).symm⟩
  have hiso : p4Brick.induceGraph p4Graph ≃g p4Graph :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Brick.mem_verts.mpr (by fin_cases v <;> decide)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hconn : (p4Brick.induceGraph (brickGraph p4Graph p4Brick)).Connected :=
    hbip.connected_induceGraph_brickGraph_iff.mpr (hiso.connected_iff.mpr hconnG)
  have hno : NoIsolated p4Graph p4Brick := by rw [noIsolated_def]; decide
  have hnc : ¬ IsCompleteBipartiteBrick p4Graph p4Brick := by
    rw [isCompleteBipartiteBrick_def]; decide
  let M₀ : Finset (Fin 4 × Fin 4) := {(2, 0), (3, 1)}
  have hM₀ : IsGridMatching p4Graph p4Brick M₀ := by
    simp only [isGridMatching_iff, hasDot_iff, doNotSee_iff, p4Brick, M₀,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide
  have hM₀c : M₀.card = 2 := by decide
  have hsmall : p4Brick.small = 2 := by rw [Brick.small_def]; decide
  have hext2 : IsExactMExtendable p4Graph p4Brick 2 :=
    isExactMExtendable_of_small_le p4Graph p4Brick (by omega)
  have hvc : p4Brick.vcount = 4 := by rw [Brick.vcount_def]; decide
  have hlong : p4Brick.long = 2 := by rw [Brick.long_def]; decide
  have halpha_ge : 2 ≤ alphaP p4Graph p4Brick :=
    two_le_alphaP_of_exists_hole ((exists_hole_iff_not_isCompleteBipartiteBrick hno).mpr hnc)
  have halpha_le : alphaP p4Graph p4Brick ≤ 2 := by
    simpa [hvc] using alphaP_le_vcount_sub_two p4Graph p4Brick
  have hlim : IsLiminal p4Graph p4Brick := by
    rw [isLiminal_iff, characteristic_def, hlong, Nat.le_antisymm halpha_le halpha_ge]; rfl
  have hnot_exc : ¬ IsExcessive p4Graph p4Brick := by
    rw [isExcessive_iff, isLiminal_iff.mp hlim]; omega
  have hnot_atom : ¬ IsAtomic p4Graph p4Brick := fun h ↦ hnot_exc h.2
  let V₀ : Brick (Fin 4) := ⟨{2}, {1}, by decide, by decide, by decide⟩
  have hV₀ : IsHole p4Graph p4Brick V₀ := by
    rw [isHole_iff, isProperBrick_iff, isDotFree_iff]; decide
  have hmh : IsMaxHole p4Graph p4Brick V₀ :=
    (isMaxHole_iff_vcount_eq_alphaP hV₀).mpr
      (by rw [Nat.le_antisymm halpha_le halpha_ge, Brick.vcount_def]; decide)
  have hforb : IsForbiddenDot p4Graph p4Brick (3, 0) :=
    (isForbiddenDot_of_mem_remoteMate hno hnot_exc hmh
      (by rw [remoteMate_row]; decide) (by rw [remoteMate_col]; decide)
      (by rw [hasDot_iff]; decide)).1
  exact ⟨hamb, hbal, hconn, hno, hnc, ⟨M₀, hM₀, hM₀c⟩, hext2, hlim, hnot_atom, hforb⟩

/-- Every atomic brick is $1$-extendable (with no extra `NoIsolated` assumption needed). -/
theorem IsAtomic.isMExtendable_one {G : SimpleGraph V} {T₀ : Brick V}
    (hatom : IsAtomic G T₀) : IsMExtendable G T₀ 1 := by
  obtain ⟨m, hm⟩ := (isExcessive_iff_exists_isMExcessive G T₀).mp hatom.2
  exact (hm.isMExtendable hatom.noIsolated).mono hm.1

/-- An atomic brick contains no forbidden dots: every dot lies in a maximum grid matching of size
`T₀.small`. -/
theorem IsAtomic.not_isForbiddenDot {G : SimpleGraph V} {T₀ : Brick V}
    (hatom : IsAtomic G T₀) (c : V × V) : ¬ IsForbiddenDot G T₀ c := by
  rintro ⟨hr, hc, hd, hforb⟩
  obtain ⟨M', hM', hsub, hM'c⟩ := hatom.isMExtendable_one {c}
    (isGridMatching_singleton hr hc hd) (by simp)
  have hmax : IsMaxGridMatching G T₀ M' :=
    ⟨hM', fun M'' hM'' ↦ hM''.card_le_small.trans hM'c.symm.le⟩
  exact hforb M' hmax (hsub (Finset.mem_singleton_self c))

/-- Every balanced isolated-free excessive brick `T₀` is connected and hence atomic. -/
theorem IsExcessive.isAtomic_of_isBalanced {G : SimpleGraph V} {T₀ : Brick V}
    (hbal : T₀.IsBalanced) (hno : NoIsolated G T₀) (hexc : IsExcessive G T₀) :
    (T₀.induceGraph (brickGraph G T₀)).Connected ∧ IsAtomic G T₀ := by
  have hconn : (T₀.induceGraph (brickGraph G T₀)).Connected := by
    rw [← isGridConnected_iff_connected hno]
    rintro ⟨W, hW, hvHole, hhHole⟩
    have hv_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc _ hvHole
    have hh_lt := (isExcessive_iff_forall_isHole_vcount_lt_long G T₀).mp hexc _ hhHole
    have hr_le := Finset.card_le_card hW.1.subset
    have hc_le := Finset.card_le_card hW.2.subset
    rw [vertAux_vcount, T₀.long_of_le hbal.le] at hv_lt
    rw [horizAux_vcount, T₀.long_of_le hbal.le] at hh_lt
    rw [Brick.isBalanced_iff] at hbal; omega
  exact ⟨hconn, hconn, hexc⟩

/-- Every balanced isolated-free brick satisfying the Strong Marriage Condition is connected (and
atomic). -/
theorem SatisfiesSMC.connected {G : SimpleGraph V} {T₀ : Brick V}
    (hbal : T₀.IsBalanced) (hno : NoIsolated G T₀) (hsmc : SatisfiesSMC G T₀) :
    (T₀.induceGraph (brickGraph G T₀)).Connected ∧ IsAtomic G T₀ :=
  ((satisfiesSMC_iff_isExcessive hbal hno).mp hsmc).isAtomic_of_isBalanced hbal hno

end ConnectivityAndExtendability

end Papers.arxiv_2608_20051
