module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Manuilov, "On ideals in the
   semilattice of coarse equivalence classes of metrics", arXiv:2606.27816v2,
   https://arxiv.org/abs/2606.27816v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27816.MetricLattice
public import Papers.arxiv_2606_27816.SemilatticeIdeals
public import Papers.arxiv_2606_27816.UniformRoeFoundation

import Mathlib.Analysis.Real.Cardinality

/-!
# Ideals from Coarse Structures and the Galois Connection `(Φ, Ψ)`

Formalization of Section 4 ("Ideals from coarse structures") of Vladimir Manuilov,
*On ideals in the semilattice of coarse equivalence classes of metrics*
(`corona-metrics.tex`, lines 357–437, `arXiv:2606.27816v2`), in
standard Lean axioms:

1. **Join-embedding of `toCoarseSpace`**: proof via chain-length bounds on deduplicated chains and
   relational powers `CoarseSpace.relPow` that `(a ⊔ b).toCoarseSpace = a.toCoarseSpace ⊔
   b.toCoarseSpace`, yielding `CoarseMetricClass.toCoarseSpaceOrderEmbedding` and
   `CoarseMetricClass.toCoarseSpaceLatticeHom`.
2. **Dominance ideal `Ψ(c) = idealOfCoarseSpace c`**: metric domination `IsMetricDominated c a`
   (`a.toCoarseSpace ≤ c`) forms an order ideal in `CoarseMetricClass X`.
3. **Generated coarse structure `Φ(F) = coarseSpaceOfIdeal F`**: supremum
   `⨆ α ∈ (F : Set (CoarseMetricClass X)), α.toCoarseSpace`, generated-structure characterization,
   values at `⊥` and `principal α`, and union formula for nonempty `F` via
   `isControlled_sSup_of_directedOn`.
4. **Galois connection `(Φ, Ψ)` and sharp repair of `Φ ∘ Ψ = id`**: `Φ ⊣ Ψ`, the criterion
   `Φ(Ψ(c)) = c ↔ c = ⊥ ∨ (Ψ(c) : Set _).Nonempty`, countable discrete/connected sufficiency, and
   counterexamples on `Fin 3`, `ℕ`, and `minConnected ℝ`.
5. **Metrization of countable metric suprema and `Ψ ∘ Φ`**: metrizability of
   `⨆ n, (d n).toCoarseSpace`, principality of `idealOfCoarseSpace (⨆ n, (δ n).toCoarseSpace)` vs.
   non-principality of the directed union of principals for a strict chain `δ`, non-injectivity of
   `Φ` whenever `Infinite X` and failure of `Ψ ∘ Φ = id` whenever `Subsingleton X ∨ Infinite X`,
   contrasted with `Ψ ∘ Φ = id` on finite nontrivial types (and `Fin 2`).
6. **Pointwise metric criterion for `Φ(F) ≤ Φ(G)`** on nontrivial types.

## Main declarations

- `CoarseSpace.toCoarseSpace_sup`, `CoarseSpace.CoarseMetricClass.toCoarseSpace_sup`,
  `CoarseSpace.CoarseMetricClass.toCoarseSpace_inf`,
  `CoarseSpace.CoarseMetricClass.toCoarseSpaceOrderEmbedding`,
  `CoarseSpace.CoarseMetricClass.toCoarseSpaceLatticeHom`.
- `CoarseSpace.IsMetricDominated`, `CoarseSpace.isMetricDominated_iff_toCoarseSpace_le`,
  `CoarseSpace.idealOfCoarseSpace`, `CoarseSpace.mem_idealOfCoarseSpace_iff`,
  `CoarseSpace.mem_idealOfCoarseSpace_mk_iff`, `CoarseSpace.idealOfCoarseSpace_mono`.
- `CoarseSpace.coarseSpaceOfIdeal`, `CoarseSpace.coarseSpaceOfIdeal_eq_generateFrom`,
  `CoarseSpace.coarseSpaceOfIdeal_bot`, `CoarseSpace.coarseSpaceOfIdeal_principal`,
  `CoarseSpace.coarseSpaceOfIdeal_mono`,
  `CoarseSpace.isControlled_coarseSpaceOfIdeal_of_nonempty`.
- `CoarseSpace.gc_coarseSpaceOfIdeal_idealOfCoarseSpace`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_le`,
  `CoarseSpace.le_idealOfCoarseSpace_coarseSpaceOfIdeal`,
  `CoarseSpace.exists_metric_le_and_isControlled_of_le`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_nonempty`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_iff`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable_isConnected`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_ne_fin_three`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_ne_nat`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_minConnected_real`.
- `CoarseSpace.exists_uniformlyDiscreteMetric_toCoarseSpace_eq_iSup`,
  `CoarseSpace.exists_toCoarseSpace_eq_iSup`, `CoarseSpace.isPrincipal_idealOfCoarseSpace_iSup`,
  `CoarseSpace.not_isPrincipal_iUnion_principal`,
  `CoarseSpace.idealOfCoarseSpace_iSup_ne_iUnion_principal`,
  `CoarseSpace.coarseSpaceOfIdeal_iSup_eq_coarseSpaceOfIdeal_iUnion`,
  `CoarseSpace.exists_ne_and_coarseSpaceOfIdeal_eq_of_infinite`,
  `CoarseSpace.idealOfCoarseSpace_comp_coarseSpaceOfIdeal_ne_id_of_subsingleton_or_infinite`,
  `CoarseSpace.idealOfCoarseSpace_coarseSpaceOfIdeal_eq_self_of_finite_nontrivial`,
  `CoarseSpace.idealOfCoarseSpace_comp_coarseSpaceOfIdeal_fin_two`.
- `CoarseSpace.coarseSpaceOfIdeal_le_iff`, `CoarseSpace.not_coarseSpaceOfIdeal_le_iff_unit`.

## Source correspondence

- `corona-metrics.tex`, lines 371–390 (`Lemma 4.1`, maps `Φ`, `Ψ`):
  `CoarseSpace.toCoarseSpace_sup`, `CoarseSpace.IsMetricDominated`,
  `CoarseSpace.idealOfCoarseSpace`, `CoarseSpace.coarseSpaceOfIdeal`.
- Lines 392–407 (`Theorem 4.2` part 1, `Lemma 4.3`):
  `CoarseSpace.gc_coarseSpaceOfIdeal_idealOfCoarseSpace`,
  `CoarseSpace.exists_metric_le_and_isControlled_of_le`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_iff`,
  `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable`, and the counterexamples
  `coarseSpaceOfIdeal_idealOfCoarseSpace_ne_fin_three`,
  `coarseSpaceOfIdeal_idealOfCoarseSpace_ne_nat`,
  `coarseSpaceOfIdeal_idealOfCoarseSpace_minConnected_real`.
- Lines 411–424 (`Theorem 4.2` part 2, `Lemma 4.4`):
  `CoarseSpace.exists_uniformlyDiscreteMetric_toCoarseSpace_eq_iSup`,
  `CoarseSpace.isPrincipal_idealOfCoarseSpace_iSup`,
  `CoarseSpace.not_isPrincipal_iUnion_principal`,
  `CoarseSpace.idealOfCoarseSpace_iSup_ne_iUnion_principal`,
  `CoarseSpace.coarseSpaceOfIdeal_iSup_eq_coarseSpaceOfIdeal_iUnion`,
  `CoarseSpace.exists_ne_and_coarseSpaceOfIdeal_eq_of_infinite`,
  `CoarseSpace.idealOfCoarseSpace_comp_coarseSpaceOfIdeal_ne_id_of_subsingleton_or_infinite`.
- Lines 428–436 (`Proposition 4.5`): `CoarseSpace.coarseSpaceOfIdeal_le_iff`,
  `CoarseSpace.not_coarseSpaceOfIdeal_le_iff_unit`.

## Formalization notes

- In `corona-metrics.tex` (lines 392–407, `arXiv:2606.27816v2`), Lemma 4.3 and the first
  part of Theorem 4.2 assert `Φ ∘ Ψ = id` on all coarse structures `CS(X)`, using the claim that
  every countably generated coarse structure is metrizable by a real-valued metric. Because every
  metric coarse structure is coarsely connected, `Φ(Ψ(c)) = c` holds iff `c = ⊥` or
  `idealOfCoarseSpace c` is nonempty (`coarseSpaceOfIdeal_idealOfCoarseSpace_eq_iff`); it holds
  for discrete or coarsely connected structures on countable `X`
  (`coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable`), and fails for non-discrete
  disconnected structures (`coarseSpaceOfIdeal_idealOfCoarseSpace_ne_fin_three`,
  `coarseSpaceOfIdeal_idealOfCoarseSpace_ne_nat`) as well as for `minConnected ℝ`
  (`coarseSpaceOfIdeal_idealOfCoarseSpace_minConnected_real`).
- In `corona-metrics.tex` (lines 393, 411–424, `arXiv:2606.27816v2`), Theorem 4.2 part 2 asserts
  `Ψ ∘ Φ ≠ id` unconditionally via a strictly increasing chain in `CoarseMetricClass X`. This
  holds whenever `X` is subsingleton or infinite
  (`idealOfCoarseSpace_comp_coarseSpaceOfIdeal_ne_id_of_subsingleton_or_infinite`), whereas on
  finite nontrivial `X` (`CoarseMetricClass X` is a singleton and `⊥ ≠ ⊤`) one has `Ψ ∘ Φ = id`
  (`idealOfCoarseSpace_coarseSpaceOfIdeal_eq_self_of_finite_nontrivial`,
  `idealOfCoarseSpace_comp_coarseSpaceOfIdeal_fin_two`).
- In `corona-metrics.tex` (lines 428–436, `arXiv:2606.27816v2`), Proposition 4.5 states the
  pointwise metric criterion for `Φ(F) ≤ Φ(G)` without a nontriviality hypothesis on `X`. On a
  subsingleton type such as `Unit`, `⊥ = ⊤` in `CoarseSpace Unit` so `Φ(⊤) ≤ Φ(⊥)` holds while
  `⊥` contains no metric classes (`not_coarseSpaceOfIdeal_le_iff_unit`). Adding `[Nontrivial X]`
  restores the exact biconditional (`coarseSpaceOfIdeal_le_iff`).
-/

public section

open Filter Function Set CoarseSpace
open scoped SetRel

namespace Papers.arxiv_2606_27816

namespace CoarseSpace

/-! ### 0. Geodesic graph metrics and chain-length bounds -/

section GraphMetric

variable {X : Type*}

private lemma chainWeight_nonneg {w : X → X → ℝ} (hw : ∀ u v, 0 ≤ w u v) (x y : X)
    (l : List X) : 0 ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hw x y
  | cons z l ih => exact add_nonneg (hw x z) (ih z)

private lemma chainWeight_append (w : X → X → ℝ) (x z y : X) (l₁ l₂ : List X) :
    chainWeight w x (l₁ ++ z :: l₂) y = chainWeight w x l₁ z + chainWeight w z l₂ y := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons u l₁ ih => simp only [List.cons_append, chainWeight_cons, ih, add_assoc]

private lemma chainWeight_reverse (w : X → X → ℝ) (hw : ∀ u v, w u v = w v u) (x y : X)
    (l : List X) : chainWeight w x l.reverse y = chainWeight w y l x := by
  induction l generalizing y with
  | nil => simp [hw]
  | cons z l ih =>
    rw [List.reverse_cons, chainWeight_append, chainWeight_nil, ih, hw z y, add_comm,
      chainWeight_cons]

private lemma chainWeight_sep {w : X → X → ℝ} {r : ℝ} (hw0 : ∀ u v, 0 ≤ w u v)
    (hwsep : ∀ u v, u ≠ v → r ≤ w u v) {x y : X} (hxy : x ≠ y) (l : List X) :
    r ≤ chainWeight w x l y := by
  induction l generalizing x with
  | nil => exact hwsep x y hxy
  | cons z l ih =>
    classical by_cases hxz : x = z
    · subst hxz; exact (ih hxy).trans (le_add_of_nonneg_left (hw0 x x))
    · exact (hwsep x z hxz).trans (le_add_of_nonneg_right (chainWeight_nonneg hw0 z y l))

private noncomputable def graphDist (w : X → X → ℝ) (x y : X) : ℝ :=
  sInf {s : ℝ | ∃ l : List X, s = chainWeight w x l y}

private lemma graphDist_nonempty (w : X → X → ℝ) (x y : X) :
    {s : ℝ | ∃ l : List X, s = chainWeight w x l y}.Nonempty :=
  ⟨_, ⟨[], rfl⟩⟩

private lemma graphDist_bddBelow {w : X → X → ℝ} (hw0 : ∀ u v, 0 ≤ w u v) (x y : X) :
    BddBelow {s : ℝ | ∃ l : List X, s = chainWeight w x l y} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact chainWeight_nonneg hw0 x y l

private noncomputable def graphMetric (w : X → X → ℝ) (hw_self : ∀ x, w x x = 0)
    (hw_comm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_sep : ∃ r : ℝ, 0 < r ∧ ∀ x y, x ≠ y → r ≤ w x y) : UniformlyDiscreteMetric X where
  dist := graphDist w
  dist_self x := le_antisymm
    ((csInf_le (graphDist_bddBelow hw_nonneg x x) ⟨[], rfl⟩).trans (by simp [hw_self]))
    (le_csInf (graphDist_nonempty w x x) fun _ ⟨l, hl⟩ ↦ hl ▸ chainWeight_nonneg hw_nonneg x x l)
  dist_comm x y := by
    unfold graphDist
    congr 1
    ext s
    constructor <;> rintro ⟨l, rfl⟩ <;>
      exact ⟨l.reverse, (chainWeight_reverse w hw_comm _ _ l).symm⟩
  dist_triangle x y z := by
    have h1 : ∀ s₂ ∈ {s : ℝ | ∃ l : List X, s = chainWeight w y l z},
        graphDist w x z - s₂ ≤ graphDist w x y := by
      rintro s₂ ⟨l₂, rfl⟩
      refine le_csInf (graphDist_nonempty w x y) ?_
      rintro s₁ ⟨l₁, rfl⟩
      have hle := csInf_le (graphDist_bddBelow hw_nonneg x z) ⟨l₁ ++ y :: l₂, rfl⟩
      change graphDist w x z ≤ chainWeight w x (l₁ ++ y :: l₂) z at hle
      rw [chainWeight_append] at hle
      linarith
    have h2 : graphDist w x z - graphDist w x y ≤ graphDist w y z :=
      le_csInf (graphDist_nonempty w y z) fun s₂ hs₂ ↦ by linarith [h1 s₂ hs₂]
    linarith
  exists_sep := by
    rcases hw_sep with ⟨r, hr, hsep⟩
    refine ⟨r, hr, fun x y hxy ↦ le_csInf (graphDist_nonempty w x y) ?_⟩
    rintro _ ⟨l, rfl⟩
    exact chainWeight_sep hw_nonneg hsep hxy l

private lemma graphMetric_dist_le (w : X → X → ℝ) (hw_self : ∀ x, w x x = 0)
    (hw_comm : ∀ x y, w x y = w y x) (hw_nonneg : ∀ x y, 0 ≤ w x y)
    (hw_sep : ∃ r : ℝ, 0 < r ∧ ∀ x y, x ≠ y → r ≤ w x y) (x y : X) :
    (graphMetric w hw_self hw_comm hw_nonneg hw_sep).dist x y ≤ w x y :=
  (csInf_le (graphDist_bddBelow hw_nonneg x y) ⟨[], rfl⟩).trans (by simp)

private lemma exists_relPow_of_chainWeight_le {w : X → X → ℝ} {r M : ℝ}
    (hw0 : ∀ u v, 0 ≤ w u v) (hwsep : ∀ u v, u ≠ v → r ≤ w u v) (x y : X)
    (l : List X) (hl : chainWeight w x l y ≤ M) :
    ∃ n : ℕ, (n : ℝ) * r ≤ chainWeight w x l y ∧
      (x, y) ∈ CoarseSpace.relPow {p : X × X | w p.1 p.2 ≤ M} n := by
  classical
  let V : SetRel X X := {p : X × X | w p.1 p.2 ≤ M}
  induction l generalizing x with
  | nil =>
    rw [chainWeight_nil] at hl
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, by simpa using hw0 x x, by simp⟩
    · refine ⟨1, by simpa using hwsep x y hxy, ?_⟩
      rw [CoarseSpace.relPow_one]
      exact hl
  | cons z l ih =>
    rw [chainWeight_cons] at hl
    have hxz_nn : 0 ≤ w x z := hw0 x z
    have hl'_nn : 0 ≤ chainWeight w z l y := chainWeight_nonneg hw0 z y l
    have hl' : chainWeight w z l y ≤ M := by linarith
    have hxzM : w x z ≤ M := by linarith
    obtain ⟨m, hm_len, hm_pow⟩ := ih z hl'
    by_cases hxz : x = z
    · subst hxz
      refine ⟨m, hm_len.trans ?_, hm_pow⟩
      rw [chainWeight_cons]
      exact le_add_of_nonneg_left (hw0 x x)
    · refine ⟨m + 1, ?_, ?_⟩
      · rw [chainWeight_cons]
        calc
          ((m + 1 : ℕ) : ℝ) * r = (m : ℝ) * r + r := by push_cast; ring
          _ ≤ chainWeight w z l y + w x z := add_le_add hm_len (hwsep x z hxz)
          _ = w x z + chainWeight w z l y := add_comm _ _
      · change (x, y) ∈ CoarseSpace.relPow V (m + 1)
        rw [Nat.add_comm m 1, CoarseSpace.relPow_add, CoarseSpace.relPow_one]
        exact ⟨z, hxzM, hm_pow⟩

private lemma isControlled_graphDist_le {c : CoarseSpace X} {w : X → X → ℝ} {r : ℝ} (hr : 0 < r)
    (hw0 : ∀ u v, 0 ≤ w u v) (hwsep : ∀ u v, u ≠ v → r ≤ w u v)
    (hc : ∀ R : ℝ, 0 < R → @IsControlled X c {p : X × X | w p.1 p.2 ≤ R})
    (R : ℝ) (hR : 0 ≤ R) : @IsControlled X c {p : X × X | graphDist w p.1 p.2 ≤ R} := by
  let M : ℝ := R + 1
  let V : SetRel X X := {p : X × X | w p.1 p.2 ≤ M}
  have hV : @IsControlled X c V := hc M (by linarith)
  let N : ℕ := ⌊M / r⌋₊
  have hU : @IsControlled X c (⋃ i : Fin (N + 1), CoarseSpace.relPow V i.1) :=
    @IsControlled.iUnion_finite X c (Fin (N + 1)) _ (fun i ↦ CoarseSpace.relPow V i.1) fun i ↦
      @IsControlled.relPow X c V hV i.1
  refine @IsControlled.mono X c _ _ hU fun p hp ↦ ?_
  have hlt : graphDist w p.1 p.2 < M := lt_of_le_of_lt hp (by linarith)
  obtain ⟨s, ⟨l, rfl⟩, hls⟩ :=
    (csInf_lt_iff (graphDist_bddBelow hw0 p.1 p.2) (graphDist_nonempty w p.1 p.2)).mp hlt
  obtain ⟨n, hn_len, hn_pow⟩ :=
    exists_relPow_of_chainWeight_le hw0 hwsep p.1 p.2 l hls.le
  have hn_le : n ≤ N := Nat.le_floor ((le_div_iff₀ hr).mpr (hn_len.trans hls.le))
  exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, hn_pow⟩

private lemma toCoarseSpace_le_of_dist_eq_graphDist {c : CoarseSpace X}
    (d : UniformlyDiscreteMetric X) {w : X → X → ℝ} {r : ℝ} (hr : 0 < r)
    (hw0 : ∀ u v, 0 ≤ w u v) (hwsep : ∀ u v, u ≠ v → r ≤ w u v)
    (hdist : ∀ x y, d.dist x y = graphDist w x y)
    (hc : ∀ R : ℝ, 0 < R → @IsControlled X c {p : X × X | w p.1 p.2 ≤ R}) :
    d.toCoarseSpace ≤ c := by
  intro E hE
  obtain ⟨R, hR₀, hR⟩ := d.isControlled_toCoarseSpace_iff.mp hE
  refine @IsControlled.mono X c _ _
    (isControlled_graphDist_le hr hw0 hwsep hc R hR₀) fun p hp ↦ ?_
  change graphDist w p.1 p.2 ≤ R
  rw [← hdist p.1 p.2]
  exact hR p hp

end GraphMetric

/-! ### 1. Join-embedding of `toCoarseSpace` -/

section JoinEmbedding

variable {X : Type*}

/-- The coarse structure induced by `a ⊔ b` equals `a.toCoarseSpace ⊔ b.toCoarseSpace`. -/
@[simp] theorem toCoarseSpace_sup (a b : UniformlyDiscreteMetric X) :
    (a ⊔ b).toCoarseSpace = a.toCoarseSpace ⊔ b.toCoarseSpace := by
  refine le_antisymm ?_ (sup_le
    (coarselyDominates_iff_toCoarseSpace_le.mp (CoarselyDominates.of_le le_sup_left))
    (coarselyDominates_iff_toCoarseSpace_le.mp (CoarselyDominates.of_le le_sup_right)))
  obtain ⟨ra, hra, hsepa⟩ := a.exists_sep
  obtain ⟨rb, hrb, hsepb⟩ := b.exists_sep
  refine toCoarseSpace_le_of_dist_eq_graphDist (a ⊔ b) (lt_min hra hrb)
    (fun u v ↦ le_min (a.dist_nonneg u v) (b.dist_nonneg u v))
    (fun u v huv ↦ le_min ((min_le_left _ _).trans (hsepa u v huv))
      ((min_le_right _ _).trans (hsepb u v huv)))
    (fun x y ↦ by rw [UniformlyDiscreteMetric.sup_dist, supDist_def]; rfl)
    fun R hR ↦ ?_
  have hsub : {p : X × X | min (a.dist p.1 p.2) (b.dist p.1 p.2) ≤ R} =
      {p : X × X | a.dist p.1 p.2 ≤ R} ∪ {p : X × X | b.dist p.1 p.2 ≤ R} := by
    ext p
    simp [min_le_iff]
  rw [hsub]
  have ha_le : a.toCoarseSpace ≤ a.toCoarseSpace ⊔ b.toCoarseSpace := le_sup_left
  have hb_le : b.toCoarseSpace ≤ a.toCoarseSpace ⊔ b.toCoarseSpace := le_sup_right
  exact @IsControlled.union X (a.toCoarseSpace ⊔ b.toCoarseSpace) _ _
    (ha_le (a.isControlled_toCoarseSpace_iff.mpr ⟨R, hR.le, fun _ hp ↦ hp⟩))
    (hb_le (b.isControlled_toCoarseSpace_iff.mpr ⟨R, hR.le, fun _ hp ↦ hp⟩))

namespace CoarseMetricClass

/-- The canonical map `CoarseMetricClass X → CoarseSpace X` preserves binary joins. -/
@[simp] theorem toCoarseSpace_sup (α β : CoarseMetricClass X) :
    (α ⊔ β).toCoarseSpace = α.toCoarseSpace ⊔ β.toCoarseSpace := by
  induction α using Quotient.ind with
  | _ a => induction β using Quotient.ind with
    | _ b => exact CoarseSpace.toCoarseSpace_sup a b

/-- The canonical map `CoarseMetricClass X → CoarseSpace X` preserves binary meets. -/
@[simp] theorem toCoarseSpace_inf (α β : CoarseMetricClass X) :
    (α ⊓ β).toCoarseSpace = α.toCoarseSpace ⊓ β.toCoarseSpace := by
  induction α using Quotient.ind with
  | _ a => induction β using Quotient.ind with
    | _ b => exact toCoarseSpace_maxMetric a b

/-- The top coarse metric class induces the indiscrete coarse structure `⊤`. -/
theorem toCoarseSpace_top :
    (⊤ : CoarseMetricClass X).toCoarseSpace = (⊤ : CoarseSpace X) := by
  refine le_antisymm le_top ?_
  have htop : CoarseMetricClass.toCoarseSpace (⟦discreteUnitMetric X⟧ : CoarseMetricClass X) =
      ⊤ := by
    rw [toCoarseSpace_mk, toCoarseSpace_discreteUnitMetric]
  exact htop.symm.trans_le (toCoarseSpace_le_iff.mpr le_top)

/-- Order embedding of `CoarseMetricClass X` into `CoarseSpace X`. -/
@[expose, nolint defsWithUnderscore]
def toCoarseSpaceOrderEmbedding : CoarseMetricClass X ↪o CoarseSpace X :=
  OrderEmbedding.ofMapLEIff toCoarseSpace fun _ _ ↦ toCoarseSpace_le_iff

theorem toCoarseSpaceOrderEmbedding_def :
    (toCoarseSpaceOrderEmbedding (X := X)) =
      OrderEmbedding.ofMapLEIff toCoarseSpace fun _ _ ↦ toCoarseSpace_le_iff := rfl

@[simp, grind =] theorem toCoarseSpaceOrderEmbedding_apply (α : CoarseMetricClass X) :
    toCoarseSpaceOrderEmbedding α = α.toCoarseSpace := rfl

/-- Lattice homomorphism from `CoarseMetricClass X` into `CoarseSpace X`. -/
@[expose, nolint defsWithUnderscore]
def toCoarseSpaceLatticeHom : LatticeHom (CoarseMetricClass X) (CoarseSpace X) where
  toFun := toCoarseSpace
  map_sup' := toCoarseSpace_sup
  map_inf' := toCoarseSpace_inf

theorem toCoarseSpaceLatticeHom_def :
    (toCoarseSpaceLatticeHom (X := X)) =
      ⟨⟨toCoarseSpace, toCoarseSpace_sup⟩, toCoarseSpace_inf⟩ := rfl

@[simp, grind =] theorem toCoarseSpaceLatticeHom_apply (α : CoarseMetricClass X) :
    toCoarseSpaceLatticeHom α = α.toCoarseSpace := rfl

end CoarseMetricClass

end JoinEmbedding

/-! ### 2. Dominance ideal `Ψ(c)` -/

section DominanceIdeal

variable {X : Type*}

/-- A uniformly discrete metric `a` is **dominated** by a coarse structure `c` if every bounded
band `{p | a.dist p.1 p.2 ≤ R}` (`0 < R`) is `c`-controlled. -/
@[expose, nolint defsWithUnderscore]
def IsMetricDominated (c : CoarseSpace X) (a : UniformlyDiscreteMetric X) : Prop :=
  ∀ R : ℝ, 0 < R → @IsControlled X c {p : X × X | a.dist p.1 p.2 ≤ R}

theorem isMetricDominated_def (c : CoarseSpace X) (a : UniformlyDiscreteMetric X) :
    IsMetricDominated c a ↔
      ∀ R : ℝ, 0 < R → @IsControlled X c {p : X × X | a.dist p.1 p.2 ≤ R} :=
  (Iff.rfl : IsMetricDominated c a ↔
    ∀ R : ℝ, 0 < R → @IsControlled X c {p : X × X | a.dist p.1 p.2 ≤ R})

/-- A uniformly discrete metric `a` is dominated by `c` iff `a.toCoarseSpace ≤ c`. -/
theorem isMetricDominated_iff_toCoarseSpace_le {c : CoarseSpace X}
    {a : UniformlyDiscreteMetric X} : IsMetricDominated c a ↔ a.toCoarseSpace ≤ c := by
  refine ⟨fun h E hE ↦ ?_, fun h R hR ↦ h (a.isControlled_toCoarseSpace_iff.mpr
    ⟨R, hR.le, fun _ hp ↦ hp⟩)⟩
  obtain ⟨R, _, hR⟩ := a.isControlled_toCoarseSpace_iff.mp hE
  have hR' : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  exact @IsControlled.mono X c _ _ (h (max R 1) hR')
    fun p hp ↦ (hR p hp).trans (le_max_left R 1)

/-- The semilattice ideal `Ψ(c) = F^c` of coarse equivalence classes of uniformly discrete
metrics dominated by `c : CoarseSpace X`. -/
@[expose, nolint defsWithUnderscore]
def idealOfCoarseSpace (c : CoarseSpace X) :
    Order.SemilatticeIdeal (CoarseMetricClass X) where
  carrier := {α : CoarseMetricClass X | α.toCoarseSpace ≤ c}
  lower' _ _ hba ha := (CoarseMetricClass.toCoarseSpace_le_iff.mpr hba).trans ha
  sup_mem' {a b} ha hb := by
    change (a ⊔ b).toCoarseSpace ≤ c
    rw [CoarseMetricClass.toCoarseSpace_sup]
    exact sup_le ha hb

@[simp, grind =] theorem mem_idealOfCoarseSpace_iff {c : CoarseSpace X}
    {α : CoarseMetricClass X} : α ∈ idealOfCoarseSpace c ↔ α.toCoarseSpace ≤ c :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem mem_idealOfCoarseSpace_mk_iff {c : CoarseSpace X} {a : UniformlyDiscreteMetric X} :
    (⟦a⟧ : CoarseMetricClass X) ∈ idealOfCoarseSpace c ↔ IsMetricDominated c a := by
  rw [mem_idealOfCoarseSpace_iff, CoarseMetricClass.toCoarseSpace_mk,
    isMetricDominated_iff_toCoarseSpace_le]

/-- `idealOfCoarseSpace` is monotone in `CoarseSpace X`. -/
@[mono, gcongr] theorem idealOfCoarseSpace_mono : Monotone (idealOfCoarseSpace (X := X)) :=
  fun _ _ h _ hα ↦ mem_idealOfCoarseSpace_iff.mpr ((mem_idealOfCoarseSpace_iff.mp hα).trans h)

@[simp] theorem idealOfCoarseSpace_top :
    idealOfCoarseSpace (⊤ : CoarseSpace X) = ⊤ :=
  Order.SemilatticeIdeal.ext fun _ ↦
    ⟨fun _ ↦ Order.SemilatticeIdeal.mem_top _, fun _ ↦ mem_idealOfCoarseSpace_iff.mpr le_top⟩

@[simp] theorem idealOfCoarseSpace_toCoarseSpace (α : CoarseMetricClass X) :
    idealOfCoarseSpace α.toCoarseSpace = Order.SemilatticeIdeal.principal α :=
  Order.SemilatticeIdeal.ext fun _ ↦
    mem_idealOfCoarseSpace_iff.trans CoarseMetricClass.toCoarseSpace_le_iff

end DominanceIdeal

/-! ### 3. Generated coarse structure `Φ(F)` -/

section CoarseSpaceOfIdeal

variable {X : Type*}

/-- The coarse structure `Φ(F)` generated by the metric coarse structures in an ideal `F`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def coarseSpaceOfIdeal (F : Order.SemilatticeIdeal (CoarseMetricClass X)) : CoarseSpace X :=
  ⨆ α ∈ (F : Set (CoarseMetricClass X)), α.toCoarseSpace

theorem coarseSpaceOfIdeal_def (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    coarseSpaceOfIdeal F = ⨆ α ∈ (F : Set (CoarseMetricClass X)), α.toCoarseSpace := rfl

/-- `coarseSpaceOfIdeal F` equals `CoarseSpace.generateFrom` of the union of all controlled
relations of classes `α ∈ F`. -/
theorem coarseSpaceOfIdeal_eq_generateFrom (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    coarseSpaceOfIdeal F =
      CoarseSpace.generateFrom (⋃ α ∈ (F : Set (CoarseMetricClass X)),
        {E : SetRel X X | @IsControlled X α.toCoarseSpace E}) := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [coarseSpaceOfIdeal_def, iSup₂_le_iff, CoarseSpace.generateFrom_le_iff, iUnion₂_subset_iff]
  rfl

@[simp] theorem coarseSpaceOfIdeal_bot :
    coarseSpaceOfIdeal (⊥ : Order.SemilatticeIdeal (CoarseMetricClass X)) = ⊥ := by
  simp [coarseSpaceOfIdeal_def]

@[simp] theorem coarseSpaceOfIdeal_principal (α : CoarseMetricClass X) :
    coarseSpaceOfIdeal (Order.SemilatticeIdeal.principal α) = α.toCoarseSpace := by
  rw [coarseSpaceOfIdeal_def]
  exact le_antisymm (iSup₂_le fun _ hβ ↦ CoarseMetricClass.toCoarseSpace_le_iff.mpr hβ)
    (le_iSup₂ (f := fun β _ ↦ β.toCoarseSpace) α
      (Order.SemilatticeIdeal.mem_principal_self α))

/-- `coarseSpaceOfIdeal` is monotone in `Order.SemilatticeIdeal (CoarseMetricClass X)`. -/
@[mono, gcongr] theorem coarseSpaceOfIdeal_mono : Monotone (coarseSpaceOfIdeal (X := X)) :=
  fun _ _ hFG ↦ by
    rw [coarseSpaceOfIdeal_def, coarseSpaceOfIdeal_def]
    exact iSup₂_le fun α hα ↦ le_iSup₂ (f := fun β _ ↦ β.toCoarseSpace) α (hFG hα)

/-- For a nonempty ideal `F`, a relation `E` is controlled in `coarseSpaceOfIdeal F` iff it is
controlled in `α.toCoarseSpace` for some `α ∈ F`. -/
theorem isControlled_coarseSpaceOfIdeal_of_nonempty
    {F : Order.SemilatticeIdeal (CoarseMetricClass X)}
    (hF : (F : Set (CoarseMetricClass X)).Nonempty) {E : SetRel X X} :
    @IsControlled X (coarseSpaceOfIdeal F) E ↔ ∃ α ∈ F, @IsControlled X α.toCoarseSpace E := by
  let S : Set (CoarseSpace X) :=
    CoarseMetricClass.toCoarseSpace '' (F : Set (CoarseMetricClass X))
  have hS : S.Nonempty := hF.image _
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    exact ⟨(α ⊔ β).toCoarseSpace, ⟨α ⊔ β, F.sup_mem hα hβ, rfl⟩,
      CoarseMetricClass.toCoarseSpace_le_iff.mpr le_sup_left,
      CoarseMetricClass.toCoarseSpace_le_iff.mpr le_sup_right⟩
  have hsup : coarseSpaceOfIdeal F = sSup S := by
    rw [coarseSpaceOfIdeal_def, ← sSup_image]
  rw [hsup, isControlled_sSup_of_directedOn hS hdir]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, hE⟩
    exact ⟨α, hα, hE⟩
  · rintro ⟨α, hα, hE⟩
    exact ⟨α.toCoarseSpace, ⟨α, hα, rfl⟩, hE⟩

end CoarseSpaceOfIdeal

/-! ### 4. Galois connection `(Φ, Ψ)` and sharp repair of `Φ ∘ Ψ = id` -/

section GaloisConnectionAndRightInverse

variable {X : Type*}

/-- `coarseSpaceOfIdeal` and `idealOfCoarseSpace` form a monotone Galois connection. -/
theorem gc_coarseSpaceOfIdeal_idealOfCoarseSpace :
    GaloisConnection (coarseSpaceOfIdeal (X := X)) (idealOfCoarseSpace (X := X)) := by
  intro F c
  rw [coarseSpaceOfIdeal_def, iSup₂_le_iff]
  exact ⟨fun h _ hα ↦ mem_idealOfCoarseSpace_iff.mpr (h _ hα),
    fun h _ hα ↦ mem_idealOfCoarseSpace_iff.mp (h hα)⟩

/-- Deflation of the Galois connection: `coarseSpaceOfIdeal (idealOfCoarseSpace c) ≤ c`. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_le (c : CoarseSpace X) :
    coarseSpaceOfIdeal (idealOfCoarseSpace c) ≤ c :=
  gc_coarseSpaceOfIdeal_idealOfCoarseSpace.l_u_le c

/-- Inflation of the Galois connection: `F ≤ idealOfCoarseSpace (coarseSpaceOfIdeal F)`. -/
theorem le_idealOfCoarseSpace_coarseSpaceOfIdeal
    (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    F ≤ idealOfCoarseSpace (coarseSpaceOfIdeal F) :=
  gc_coarseSpaceOfIdeal_idealOfCoarseSpace.le_u_l F

/-- Given a base uniformly discrete metric `d₀` with `d₀.toCoarseSpace ≤ c` and any `c`-controlled
relation `E`, there is a metric `d` with `d.toCoarseSpace ≤ c` controlling `E`. -/
theorem exists_metric_le_and_isControlled_of_le {c : CoarseSpace X}
    {d₀ : UniformlyDiscreteMetric X} (hd₀ : d₀.toCoarseSpace ≤ c)
    {E : SetRel X X} (hE : @IsControlled X c E) :
    ∃ d : UniformlyDiscreteMetric X, d.toCoarseSpace ≤ c ∧ @IsControlled X d.toCoarseSpace E := by
  classical
  let V : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hVc : @IsControlled X c V := @IsControlled.symm_refl_superset X c E hE
  have hVsymm : V.IsSymm := isSymm_id_union_inv E
  let w : X → X → ℝ := fun u v ↦ if (u, v) ∈ V then min (d₀.dist u v) 1 else d₀.dist u v
  obtain ⟨r₀, hr₀, hsep₀⟩ := d₀.exists_sep
  have hw_self : ∀ x, w x x = 0 := fun x ↦ by
    have hxx : (x, x) ∈ V := (isRefl_id_union_inv E).refl x
    simp [w, hxx]
  have hw_comm : ∀ x y, w x y = w y x := fun x y ↦ by
    have hiff : (x, y) ∈ V ↔ (y, x) ∈ V := ⟨fun h ↦ hVsymm.symm x y h, fun h ↦ hVsymm.symm y x h⟩
    by_cases hxy : (x, y) ∈ V
    · simp [w, hxy, hiff.mp hxy, d₀.dist_comm x y]
    · simp [w, hxy, mt hiff.mpr hxy, d₀.dist_comm x y]
  have hw_nn : ∀ x y, 0 ≤ w x y := fun x y ↦ by
    by_cases hxy : (x, y) ∈ V <;> simp [w, hxy, d₀.dist_nonneg x y]
  have hw_sep : ∀ x y, x ≠ y → min r₀ 1 ≤ w x y := fun x y hne ↦ by
    by_cases hxy : (x, y) ∈ V <;> simp [w, hxy, (min_le_left _ _).trans (hsep₀ x y hne)]
  let d : UniformlyDiscreteMetric X :=
    graphMetric w hw_self hw_comm hw_nn ⟨min r₀ 1, lt_min hr₀ zero_lt_one, hw_sep⟩
  refine ⟨d, toCoarseSpace_le_of_dist_eq_graphDist d (lt_min hr₀ zero_lt_one) hw_nn hw_sep
    (fun _ _ ↦ rfl) fun R hR ↦ ?_, ?_⟩
  · have hsub : {p : X × X | w p.1 p.2 ≤ R} ⊆ V ∪ {p : X × X | d₀.dist p.1 p.2 ≤ R} := by
      intro p hp
      by_cases hpV : p ∈ V
      · exact Or.inl hpV
      · exact Or.inr (by simpa [w, hpV] using hp)
    have hU : @IsControlled X c (V ∪ {p : X × X | d₀.dist p.1 p.2 ≤ R}) :=
      @IsControlled.union X c _ _ hVc
        (hd₀ (d₀.isControlled_toCoarseSpace_iff.mpr ⟨R, hR.le, fun _ h ↦ h⟩))
    exact @IsControlled.mono X c _ _ hU hsub
  · refine d.isControlled_toCoarseSpace_iff.mpr ⟨1, zero_le_one, fun p hp ↦ ?_⟩
    have hpV : p ∈ V := Or.inl (Or.inr hp)
    calc
      d.dist p.1 p.2 ≤ w p.1 p.2 := graphMetric_dist_le _ _ _ _ _ p.1 p.2
      _ = min (d₀.dist p.1 p.2) 1 := by simp [w, hpV]
      _ ≤ 1 := min_le_right _ _

/-- Whenever `idealOfCoarseSpace c` is nonempty, `coarseSpaceOfIdeal (idealOfCoarseSpace c) = c`. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_nonempty {c : CoarseSpace X}
    (hne : (idealOfCoarseSpace c : Set (CoarseMetricClass X)).Nonempty) :
    coarseSpaceOfIdeal (idealOfCoarseSpace c) = c := by
  refine le_antisymm (coarseSpaceOfIdeal_idealOfCoarseSpace_le c) fun E hE ↦ ?_
  rcases hne with ⟨α₀, hα₀⟩
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep α₀
  change (⟦d₀⟧ : CoarseMetricClass X) ∈ idealOfCoarseSpace c at hα₀
  rw [mem_idealOfCoarseSpace_iff, CoarseMetricClass.toCoarseSpace_mk] at hα₀
  obtain ⟨d, hd_le, hdE⟩ := exists_metric_le_and_isControlled_of_le hα₀ hE
  have hd_mem : (⟦d⟧ : CoarseMetricClass X) ∈ idealOfCoarseSpace c :=
    mem_idealOfCoarseSpace_iff.mpr hd_le
  have hle : CoarseMetricClass.toCoarseSpace (⟦d⟧ : CoarseMetricClass X) ≤
      coarseSpaceOfIdeal (idealOfCoarseSpace c) := by
    rw [coarseSpaceOfIdeal_def]
    exact le_iSup₂ (f := fun (α : CoarseMetricClass X) _ ↦ α.toCoarseSpace)
      (⟦d⟧ : CoarseMetricClass X) hd_mem
  exact hle hdE

/-- Sharp characterization of `Φ(Ψ(c)) = c`: it holds iff `c = ⊥` or `idealOfCoarseSpace c` is
nonempty. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_eq_iff {c : CoarseSpace X} :
    coarseSpaceOfIdeal (idealOfCoarseSpace c) = c ↔
      c = ⊥ ∨ (idealOfCoarseSpace c : Set (CoarseMetricClass X)).Nonempty := by
  constructor
  · intro h
    by_cases hne : (idealOfCoarseSpace c : Set (CoarseMetricClass X)).Nonempty
    · exact Or.inr hne
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hbot : idealOfCoarseSpace c = ⊥ := SetLike.coe_injective hne
      rw [hbot, coarseSpaceOfIdeal_bot] at h
      exact Or.inl h.symm
  · rintro (rfl | hne)
    · exact le_antisymm (coarseSpaceOfIdeal_idealOfCoarseSpace_le ⊥) bot_le
    · exact coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_nonempty hne

/-- On a countable type `X`, `coarseSpaceOfIdeal (idealOfCoarseSpace c) = c` for every coarsely
connected coarse structure `c`. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable_isConnected [Countable X]
    {c : CoarseSpace X} (hc : @CoarseSpace.IsConnected X c) :
    coarseSpaceOfIdeal (idealOfCoarseSpace c) = c := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  refine coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_nonempty ⟨⟦expTwoMetric ⟨f, hf⟩⟧, ?_⟩
  change (⟦expTwoMetric ⟨f, hf⟩⟧ : CoarseMetricClass X) ∈ idealOfCoarseSpace c
  rw [mem_idealOfCoarseSpace_iff, CoarseMetricClass.toCoarseSpace_mk, toCoarseSpace_expTwoMetric,
    CoarseSpace.minConnected_le_iff_isConnected]
  exact hc

/-- On a countable type `X`, `coarseSpaceOfIdeal (idealOfCoarseSpace c) = c` whenever `c = ⊥` or
`c` is coarsely connected. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable [Countable X]
    {c : CoarseSpace X} (hc : c = ⊥ ∨ @CoarseSpace.IsConnected X c) :
    coarseSpaceOfIdeal (idealOfCoarseSpace c) = c := by
  rcases hc with rfl | hc
  · exact le_antisymm (coarseSpaceOfIdeal_idealOfCoarseSpace_le ⊥) bot_le
  · exact coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable_isConnected hc

private lemma idealOfCoarseSpace_eq_bot_of_not_isConnected {c : CoarseSpace X}
    (hnc : ¬ @CoarseSpace.IsConnected X c) : idealOfCoarseSpace c = ⊥ := by
  rw [Order.SemilatticeIdeal.eq_bot_iff_forall_notMem]
  intro α hα
  obtain ⟨d, rfl⟩ := Quotient.exists_rep α
  rw [mem_idealOfCoarseSpace_iff, CoarseMetricClass.toCoarseSpace_mk] at hα
  exact hnc (@CoarseSpace.IsConnected.mk X c fun x y ↦
    hα ((@CoarseSpace.isConnected_ofPseudoMetricSpace X
      d.toMetricSpace.toPseudoMetricSpace).isControlled_pair x y))

/-- Counterexample on `Fin 3`: a non-discrete, disconnected coarse structure fails `Φ(Ψ(c)) = c`. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_ne_fin_three :
    ∃ c : CoarseSpace (Fin 3), coarseSpaceOfIdeal (idealOfCoarseSpace c) ≠ c := by
  let f : Fin 3 → Bool := fun x ↦ decide (x = 2)
  let c : CoarseSpace (Fin 3) := CoarseSpace.comap f ⊥
  have hnc : ¬ @CoarseSpace.IsConnected (Fin 3) c := fun hc ↦ by
    have h02 : @IsControlled (Fin 3) c {(0, 2)} := hc.isControlled_pair 0 2
    rw [isControlled_comap_iff, isControlled_bot_iff] at h02
    have hid : (f 0, f 2) ∈ (SetRel.id : SetRel Bool Bool) := h02 ⟨(0, 2), rfl, rfl⟩
    simp [f] at hid
  have hne : c ≠ ⊥ := fun hbot ↦ by
    have h01 : @IsControlled (Fin 3) c {(0, 1)} := by
      rw [isControlled_comap_iff, isControlled_bot_iff]
      rintro _ ⟨_, rfl, rfl⟩
      simp [f]
    rw [hbot, isControlled_bot_iff] at h01
    have : (0 : Fin 3) = 1 := h01 rfl
    contradiction
  refine ⟨c, ?_⟩
  rw [idealOfCoarseSpace_eq_bot_of_not_isConnected hnc, coarseSpaceOfIdeal_bot]
  exact hne.symm

/-- Counterexample on `ℕ`: a non-discrete, disconnected coarse structure fails `Φ(Ψ(c)) = c`. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_ne_nat :
    ∃ c : CoarseSpace ℕ, coarseSpaceOfIdeal (idealOfCoarseSpace c) ≠ c := by
  let f : ℕ → Bool := fun n ↦ decide (n = 0)
  let c : CoarseSpace ℕ := CoarseSpace.comap f ⊥
  have hnc : ¬ @CoarseSpace.IsConnected ℕ c := fun hc ↦ by
    have h01 : @IsControlled ℕ c {(0, 1)} := hc.isControlled_pair 0 1
    rw [isControlled_comap_iff, isControlled_bot_iff] at h01
    have hid : (f 0, f 1) ∈ (SetRel.id : SetRel Bool Bool) := h01 ⟨(0, 1), rfl, rfl⟩
    simp [f] at hid
  have hne : c ≠ ⊥ := fun hbot ↦ by
    have h12 : @IsControlled ℕ c {(1, 2)} := by
      rw [isControlled_comap_iff, isControlled_bot_iff]
      rintro _ ⟨_, rfl, rfl⟩
      simp [f]
    rw [hbot, isControlled_bot_iff] at h12
    have : (1 : ℕ) = 2 := h12 rfl
    omega
  refine ⟨c, ?_⟩
  rw [idealOfCoarseSpace_eq_bot_of_not_isConnected hnc, coarseSpaceOfIdeal_bot]
  exact hne.symm

/-- Counterexample on `ℝ`: the connected, non-discrete minimal connected structure `minConnected ℝ`
has empty dominance ideal and therefore fails `Φ(Ψ(c)) = c`. -/
theorem coarseSpaceOfIdeal_idealOfCoarseSpace_minConnected_real :
    coarseSpaceOfIdeal (idealOfCoarseSpace (CoarseSpace.minConnected ℝ)) ≠
      CoarseSpace.minConnected ℝ := by
  have hbot : idealOfCoarseSpace (CoarseSpace.minConnected ℝ) = ⊥ := by
    rw [Order.SemilatticeIdeal.eq_bot_iff_forall_notMem]
    intro α hα
    have hunc : ¬ Countable ℝ := not_countable
    refine not_exists_isBot_of_uncountable hunc ⟨α, fun β ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Quotient.exists_rep β
    rw [← CoarseMetricClass.toCoarseSpace_le_iff]
    refine (mem_idealOfCoarseSpace_iff.mp hα).trans ?_
    rw [CoarseMetricClass.toCoarseSpace_mk, CoarseSpace.minConnected_le_iff_isConnected]
    exact @CoarseSpace.isConnected_ofPseudoMetricSpace ℝ b.toMetricSpace.toPseudoMetricSpace
  rw [hbot, coarseSpaceOfIdeal_bot]
  exact CoarseSpace.bot_lt_minConnected_real.ne

end GaloisConnectionAndRightInverse

/-! ### 5. Metrization of countable metric suprema and `Ψ ∘ Φ` -/

section CountableSupremaAndLeftInverse

variable {X : Type*}

private noncomputable def shiftRescaleMetric (a : UniformlyDiscreteMetric X) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x y, x ≠ y → r ≤ a.dist x y) (n : ℕ) : UniformlyDiscreteMetric X where
  dist x y := by classical exact if x = y then 0 else a.dist x y / r + (n : ℝ)
  dist_self x := by simp
  dist_comm x y := by classical by_cases h : x = y <;> simp [h, eq_comm, a.dist_comm]
  dist_triangle x y z := by
    classical
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      have hnn : ∀ u v : X, 0 ≤ if u = v then (0 : ℝ) else a.dist u v / r + (n : ℝ) := by
        intro u v
        by_cases huv : u = v
        · simp [huv]
        · simp only [huv, ↓reduceIte]
          exact add_nonneg (div_nonneg (a.dist_nonneg u v) hr.le) (Nat.cast_nonneg n)
      exact add_nonneg (hnn x y) (hnn y x)
    · by_cases hxy : x = y
      · subst hxy
        simp [hxz]
      · by_cases hyz : y = z
        · subst hyz
          simp [hxz]
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          have htri : a.dist x z / r ≤ a.dist x y / r + a.dist y z / r := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (a.dist_triangle x y z) hr.le
          linarith [Nat.cast_nonneg (α := ℝ) n]
  exists_sep := ⟨1, zero_lt_one, fun x y hxy ↦ by
    classical
    simp only [hxy, ↓reduceIte]
    have h1 : 1 ≤ a.dist x y / r := (one_le_div hr).mpr (hsep x y hxy)
    linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma shiftRescaleMetric_ge_nat_add_one (a : UniformlyDiscreteMetric X) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x y, x ≠ y → r ≤ a.dist x y) (n : ℕ) {x y : X} (hxy : x ≠ y) :
    (n : ℝ) + 1 ≤ (shiftRescaleMetric a hr hsep n).dist x y := by
  classical
  change (n : ℝ) + 1 ≤ if x = y then 0 else a.dist x y / r + (n : ℝ)
  simp only [hxy, ↓reduceIte]
  linarith [(one_le_div hr).mpr (hsep x y hxy)]

private lemma toCoarseSpace_shiftRescaleMetric (a : UniformlyDiscreteMetric X) {r : ℝ}
    (hr : 0 < r) (hsep : ∀ x y, x ≠ y → r ≤ a.dist x y) (n : ℕ) :
    (shiftRescaleMetric a hr hsep n).toCoarseSpace = a.toCoarseSpace := by
  classical
  ext E
  rw [UniformlyDiscreteMetric.isControlled_toCoarseSpace_iff,
    UniformlyDiscreteMetric.isControlled_toCoarseSpace_iff]
  constructor
  · rintro ⟨R, hR₀, hR⟩
    refine ⟨r * R, mul_nonneg hr.le hR₀, fun p hp ↦ ?_⟩
    have hpR := hR p hp
    change (if p.1 = p.2 then 0 else a.dist p.1 p.2 / r + (n : ℝ)) ≤ R at hpR
    by_cases hpeq : p.1 = p.2
    · rw [hpeq, a.dist_self]
      exact mul_nonneg hr.le hR₀
    · simp only [hpeq, ↓reduceIte] at hpR
      have hdiv : a.dist p.1 p.2 / r ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_iff₀ hr).mp hdiv |>.trans (by rw [mul_comm])
  · rintro ⟨R, hR₀, hR⟩
    refine ⟨R / r + (n : ℝ), add_nonneg (div_nonneg hR₀ hr.le) (Nat.cast_nonneg n), fun p hp ↦ ?_⟩
    change (if p.1 = p.2 then 0 else a.dist p.1 p.2 / r + (n : ℝ)) ≤ R / r + (n : ℝ)
    by_cases hpeq : p.1 = p.2
    · simp only [hpeq, ↓reduceIte]
      exact add_nonneg (div_nonneg hR₀ hr.le) (Nat.cast_nonneg n)
    · simp only [hpeq, ↓reduceIte]
      exact add_le_add (div_le_div_of_nonneg_right (hR p hp) hr.le) le_rfl

/-- Any countable family of uniformly discrete metrics has a coarse supremum realized by a single
uniformly discrete metric. -/
theorem exists_uniformlyDiscreteMetric_toCoarseSpace_eq_iSup
    (d : ℕ → UniformlyDiscreteMetric X) :
    ∃ m : UniformlyDiscreteMetric X, m.toCoarseSpace = ⨆ n, (d n).toCoarseSpace := by
  classical
  have hr_ex : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ x y, x ≠ y → r ≤ (d n).dist x y :=
    fun n ↦ (d n).exists_sep
  choose r hr_pos hr_sep using hr_ex
  let b : ℕ → UniformlyDiscreteMetric X := fun n ↦
    shiftRescaleMetric (d n) (hr_pos n) (hr_sep n) n
  let w : X → X → ℝ := fun x y ↦ sInf (Set.range fun n : ℕ ↦ (b n).dist x y)
  have hb_bdd : ∀ x y, BddBelow (Set.range fun n : ℕ ↦ (b n).dist x y) := fun x y ↦
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (b n).dist_nonneg x y⟩
  have hw_self : ∀ x, w x x = 0 := fun x ↦ by
    have hrange : (Set.range fun n : ℕ ↦ (b n).dist x x) = {0} := by
      ext t
      simp [UniformlyDiscreteMetric.dist_self']
    dsimp only [w]
    rw [hrange, csInf_singleton]
  have hw_comm : ∀ x y, w x y = w y x := fun x y ↦ by
    simp only [w, (b _).dist_comm x y]
  have hw_nn : ∀ x y, 0 ≤ w x y := fun x y ↦
    le_csInf (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ hn ▸ (b n).dist_nonneg x y
  have hw_sep : ∀ x y, x ≠ y → 1 ≤ w x y := fun x y hxy ↦
    le_csInf (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ by
      rw [← hn]
      exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (shiftRescaleMetric_ge_nat_add_one (d n) (hr_pos n) (hr_sep n) n hxy)
  let m : UniformlyDiscreteMetric X :=
    graphMetric w hw_self hw_comm hw_nn ⟨1, zero_lt_one, hw_sep⟩
  refine ⟨m, le_antisymm ?_ (iSup_le fun n ↦ ?_)⟩
  · refine toCoarseSpace_le_of_dist_eq_graphDist m zero_lt_one hw_nn hw_sep
      (fun _ _ ↦ rfl) fun R hR ↦ ?_
    let c : CoarseSpace X := ⨆ n, (d n).toCoarseSpace
    let N : ℕ := ⌈R⌉₊
    have hsub : {p : X × X | w p.1 p.2 ≤ R} ⊆
        SetRel.id ∪ ⋃ n : Fin (N + 1), {p : X × X | (b n.1).dist p.1 p.2 ≤ R + 1} := by
      intro ⟨x, y⟩ hxy
      by_cases heq : x = y
      · exact Or.inl heq
      · refine Or.inr ?_
        have hlt : w x y < R + 1 := lt_of_le_of_lt hxy (lt_add_one R)
        obtain ⟨_, ⟨n, rfl⟩, hn_lt⟩ := (csInf_lt_iff (hb_bdd x y) (Set.range_nonempty _)).mp hlt
        have hn_bound : (n : ℝ) + 1 ≤ (b n).dist x y :=
          shiftRescaleMetric_ge_nat_add_one (d n) (hr_pos n) (hr_sep n) n heq
        have hn_le : n ≤ N := Nat.cast_le.mp ((by linarith : (n : ℝ) ≤ R).trans (Nat.le_ceil R))
        exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, hn_lt.le⟩
    have hctrl_id : @IsControlled X c SetRel.id := @isControlled_id X c
    have hctrl_union : @IsControlled X c
        (⋃ n : Fin (N + 1), {p : X × X | (b n.1).dist p.1 p.2 ≤ R + 1}) := by
      refine @IsControlled.iUnion_finite X c (Fin (N + 1)) _
        (fun n ↦ {p : X × X | (b n.1).dist p.1 p.2 ≤ R + 1}) fun n ↦ ?_
      have hle : (b n.1).toCoarseSpace ≤ c := by
        rw [toCoarseSpace_shiftRescaleMetric]
        exact le_iSup (fun k ↦ (d k).toCoarseSpace) n.1
      exact hle ((b n.1).isControlled_toCoarseSpace_iff.mpr
        ⟨R + 1, by linarith, fun _ hp ↦ hp⟩)
    exact @IsControlled.mono X c _ _ (@IsControlled.union X c _ _ hctrl_id hctrl_union) hsub
  · have hle_bn : b n ≤ m := fun x y ↦
      (graphMetric_dist_le w hw_self hw_comm hw_nn ⟨1, zero_lt_one, hw_sep⟩ x y).trans
        (csInf_le (hb_bdd x y) ⟨n, rfl⟩)
    have hcoarse : (b n).toCoarseSpace ≤ m.toCoarseSpace :=
      coarselyDominates_iff_toCoarseSpace_le.mp (CoarselyDominates.of_le hle_bn)
    rwa [toCoarseSpace_shiftRescaleMetric] at hcoarse

/-- Any countable supremum of metric coarse structures is induced by a single class in
`CoarseMetricClass X`. -/
theorem exists_toCoarseSpace_eq_iSup (δ : ℕ → CoarseMetricClass X) :
    ∃ α : CoarseMetricClass X, α.toCoarseSpace = ⨆ n, (δ n).toCoarseSpace := by
  obtain ⟨m, hm⟩ := exists_uniformlyDiscreteMetric_toCoarseSpace_eq_iSup fun n ↦ (δ n).out
  refine ⟨⟦m⟧, ?_⟩
  rw [CoarseMetricClass.toCoarseSpace_mk, hm]
  refine congrArg iSup (funext fun n ↦ ?_)
  rw [← CoarseMetricClass.toCoarseSpace_mk (δ n).out, Quotient.out_eq]

/-- The dominance ideal of a countable supremum `⨆ n, (δ n).toCoarseSpace` is principal. -/
theorem isPrincipal_idealOfCoarseSpace_iSup (δ : ℕ → CoarseMetricClass X) :
    (idealOfCoarseSpace (⨆ n, (δ n).toCoarseSpace)).IsPrincipal := by
  obtain ⟨α, hα⟩ := exists_toCoarseSpace_eq_iSup δ
  rw [← hα, idealOfCoarseSpace_toCoarseSpace]
  exact Order.SemilatticeIdeal.isPrincipal_principal α

/-- For any strictly increasing sequence `δ : ℕ → CoarseMetricClass X`, the directed union of
the principal ideals `principal (δ n)` is not principal. -/
theorem not_isPrincipal_iUnion_principal {δ : ℕ → CoarseMetricClass X} (hδ : StrictMono δ) :
    ¬ (Order.SemilatticeIdeal.iUnionOfDirected (fun n ↦ Order.SemilatticeIdeal.principal (δ n))
        (Monotone.directed_le (f := fun n ↦ Order.SemilatticeIdeal.principal (δ n))
          fun _ _ h ↦ Order.SemilatticeIdeal.principal_le_principal_iff.mpr
            (hδ.monotone h))).IsPrincipal := by
  rintro ⟨α, hα⟩
  have hmem_α : α ∈ Order.SemilatticeIdeal.iUnionOfDirected
      (fun n ↦ Order.SemilatticeIdeal.principal (δ n))
      (Monotone.directed_le (f := fun n ↦ Order.SemilatticeIdeal.principal (δ n))
        fun _ _ h ↦ Order.SemilatticeIdeal.principal_le_principal_iff.mpr
          (hδ.monotone h)) := by
    rw [hα]
    exact Order.SemilatticeIdeal.mem_principal_self α
  rw [Order.SemilatticeIdeal.mem_iUnionOfDirected] at hmem_α
  rcases hmem_α with ⟨n, hn⟩
  rw [Order.SemilatticeIdeal.mem_principal] at hn
  have hmem_succ : δ (n + 1) ∈ Order.SemilatticeIdeal.principal α := by
    rw [← hα, Order.SemilatticeIdeal.mem_iUnionOfDirected]
    exact ⟨n + 1, Order.SemilatticeIdeal.mem_principal_self (δ (n + 1))⟩
  rw [Order.SemilatticeIdeal.mem_principal] at hmem_succ
  exact (hδ (Nat.lt_succ_self n)).not_ge (hmem_succ.trans hn)

/-- For any strictly increasing sequence `δ : ℕ → CoarseMetricClass X`, the principal dominance
ideal of `⨆ n, (δ n).toCoarseSpace` differs from the directed union of the principal ideals
`principal (δ n)`. -/
theorem idealOfCoarseSpace_iSup_ne_iUnion_principal {δ : ℕ → CoarseMetricClass X}
    (hδ : StrictMono δ) :
    idealOfCoarseSpace (⨆ n, (δ n).toCoarseSpace) ≠
      Order.SemilatticeIdeal.iUnionOfDirected (fun n ↦ Order.SemilatticeIdeal.principal (δ n))
        (Monotone.directed_le (f := fun n ↦ Order.SemilatticeIdeal.principal (δ n))
          fun _ _ h ↦ Order.SemilatticeIdeal.principal_le_principal_iff.mpr
            (hδ.monotone h)) := by
  intro heq
  have hprin := isPrincipal_idealOfCoarseSpace_iSup δ
  rw [heq] at hprin
  exact not_isPrincipal_iUnion_principal hδ hprin

/-- For any strictly increasing sequence `δ : ℕ → CoarseMetricClass X`, `coarseSpaceOfIdeal`
takes the same value on `idealOfCoarseSpace (⨆ n, (δ n).toCoarseSpace)` and on the directed union
of the principal ideals `principal (δ n)`. -/
theorem coarseSpaceOfIdeal_iSup_eq_coarseSpaceOfIdeal_iUnion {δ : ℕ → CoarseMetricClass X}
    (hδ : StrictMono δ) :
    coarseSpaceOfIdeal (idealOfCoarseSpace (⨆ n, (δ n).toCoarseSpace)) =
      coarseSpaceOfIdeal (Order.SemilatticeIdeal.iUnionOfDirected
        (fun n ↦ Order.SemilatticeIdeal.principal (δ n))
        (Monotone.directed_le (f := fun n ↦ Order.SemilatticeIdeal.principal (δ n))
          fun _ _ h ↦ Order.SemilatticeIdeal.principal_le_principal_iff.mpr
            (hδ.monotone h))) := by
  let c : CoarseSpace X := ⨆ n, (δ n).toCoarseSpace
  let F₂ := Order.SemilatticeIdeal.iUnionOfDirected
    (fun n ↦ Order.SemilatticeIdeal.principal (δ n))
    (Monotone.directed_le (f := fun n ↦ Order.SemilatticeIdeal.principal (δ n))
      fun _ _ h ↦ Order.SemilatticeIdeal.principal_le_principal_iff.mpr (hδ.monotone h))
  have h1 : coarseSpaceOfIdeal (idealOfCoarseSpace c) = c := by
    obtain ⟨α, hα⟩ := exists_toCoarseSpace_eq_iSup δ
    refine coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_nonempty ⟨α, ?_⟩
    change α ∈ idealOfCoarseSpace c
    rw [mem_idealOfCoarseSpace_iff, hα]
  have h2 : coarseSpaceOfIdeal F₂ = c := by
    rw [coarseSpaceOfIdeal_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun β hβ ↦ ?_
      change β ∈ F₂ at hβ
      dsimp [F₂] at hβ
      rw [Order.SemilatticeIdeal.mem_iUnionOfDirected] at hβ
      rcases hβ with ⟨n, hn⟩
      rw [Order.SemilatticeIdeal.mem_principal] at hn
      exact (CoarseMetricClass.toCoarseSpace_le_iff.mpr hn).trans
        (le_iSup (fun k ↦ (δ k).toCoarseSpace) n)
    · refine iSup_le fun n ↦ le_iSup₂ (f := fun γ _ ↦ γ.toCoarseSpace) (δ n) ?_
      change δ n ∈ F₂
      dsimp [F₂]
      rw [Order.SemilatticeIdeal.mem_iUnionOfDirected]
      exact ⟨n, Order.SemilatticeIdeal.mem_principal_self (δ n)⟩
  exact h1.trans h2.symm

/-- On every infinite type `X`, there exist distinct ideals `F₁ ≠ F₂` with `Φ(F₁) = Φ(F₂)`. -/
theorem exists_ne_and_coarseSpaceOfIdeal_eq_of_infinite {X : Type*} [Infinite X] :
    ∃ F₁ F₂ : Order.SemilatticeIdeal (CoarseMetricClass X),
      F₁ ≠ F₂ ∧ coarseSpaceOfIdeal F₁ = coarseSpaceOfIdeal F₂ := by
  obtain ⟨δ, hδ⟩ := exists_strictMono_coarseMetricClass_of_infinite (X := X)
  exact ⟨idealOfCoarseSpace (⨆ n, (δ n).toCoarseSpace),
    Order.SemilatticeIdeal.iUnionOfDirected (fun n ↦ Order.SemilatticeIdeal.principal (δ n))
      (Monotone.directed_le (f := fun n ↦ Order.SemilatticeIdeal.principal (δ n))
        fun _ _ h ↦ Order.SemilatticeIdeal.principal_le_principal_iff.mpr (hδ.monotone h)),
    idealOfCoarseSpace_iSup_ne_iUnion_principal hδ,
    coarseSpaceOfIdeal_iSup_eq_coarseSpaceOfIdeal_iUnion hδ⟩

/-- `Ψ ∘ Φ ≠ id` whenever `X` is either a subsingleton or infinite. -/
theorem idealOfCoarseSpace_comp_coarseSpaceOfIdeal_ne_id_of_subsingleton_or_infinite
    {X : Type*} (hX : Subsingleton X ∨ Infinite X) :
    (idealOfCoarseSpace (X := X) ∘ coarseSpaceOfIdeal) ≠ id := by
  intro heq
  rcases hX with hsub | hinf
  · have hbot_mem : (⟦discreteUnitMetric X⟧ : CoarseMetricClass X) ∈
        idealOfCoarseSpace
          (coarseSpaceOfIdeal (⊥ : Order.SemilatticeIdeal (CoarseMetricClass X))) := by
      rw [coarseSpaceOfIdeal_bot, mem_idealOfCoarseSpace_iff, CoarseMetricClass.toCoarseSpace_mk,
        toCoarseSpace_discreteUnitMetric, CoarseSpace.bot_eq_top_iff_subsingleton.mpr hsub]
    have hbot_eq : idealOfCoarseSpace (coarseSpaceOfIdeal
        (⊥ : Order.SemilatticeIdeal (CoarseMetricClass X))) = ⊥ :=
      congrFun heq ⊥
    rw [hbot_eq] at hbot_mem
    exact Order.SemilatticeIdeal.notMem_bot _ hbot_mem
  · obtain ⟨F₁, F₂, hne, hphi⟩ := exists_ne_and_coarseSpaceOfIdeal_eq_of_infinite (X := X)
    have h1 : idealOfCoarseSpace (coarseSpaceOfIdeal F₁) = F₁ := congrFun heq F₁
    have h2 : idealOfCoarseSpace (coarseSpaceOfIdeal F₂) = F₂ := congrFun heq F₂
    exact hne (by rw [← h1, ← h2, hphi])

private lemma toCoarseSpace_eq_top_of_finite {X : Type*} [Finite X]
    (a : UniformlyDiscreteMetric X) : a.toCoarseSpace = ⊤ := by
  refine le_antisymm le_top fun E _ ↦ ?_
  have hfin : (Set.univ : Set (X × X)).Finite := Set.finite_univ
  obtain ⟨B, hB⟩ := (hfin.image fun p : X × X ↦ a.dist p.1 p.2).bddAbove
  refine a.isControlled_toCoarseSpace_iff.mpr ⟨max B 0, le_max_right B 0, fun p _ ↦ ?_⟩
  exact (hB ⟨p, Set.mem_univ p, rfl⟩).trans (le_max_left B 0)

/-- On every finite nontrivial type `X`, `Ψ ∘ Φ = id`. -/
theorem idealOfCoarseSpace_coarseSpaceOfIdeal_eq_self_of_finite_nontrivial
    {X : Type*} [Finite X] [Nontrivial X]
    (F : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    idealOfCoarseSpace (coarseSpaceOfIdeal F) = F := by
  have hall_top : ∀ α : CoarseMetricClass X, α = ⊤ := fun α ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep α
    apply CoarseMetricClass.toCoarseSpace_injective
    rw [CoarseMetricClass.toCoarseSpace_mk, toCoarseSpace_eq_top_of_finite,
      CoarseMetricClass.toCoarseSpace_top]
  by_cases hF : (F : Set (CoarseMetricClass X)).Nonempty
  · rcases hF with ⟨α, hα⟩
    have htop_mem : (⊤ : CoarseMetricClass X) ∈ F := by rwa [hall_top α] at hα
    have hF_top : F = ⊤ := Order.SemilatticeIdeal.ext fun β ↦
      ⟨fun _ ↦ Order.SemilatticeIdeal.mem_top β, fun _ ↦ by rw [hall_top β]; exact htop_mem⟩
    subst hF_top
    have hphi_top : coarseSpaceOfIdeal (⊤ : Order.SemilatticeIdeal (CoarseMetricClass X)) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← CoarseMetricClass.toCoarseSpace_top (X := X), coarseSpaceOfIdeal_def]
      exact le_iSup₂ (f := fun (γ : CoarseMetricClass X) _ ↦ γ.toCoarseSpace)
        (⊤ : CoarseMetricClass X) (Order.SemilatticeIdeal.mem_top _)
    rw [hphi_top, idealOfCoarseSpace_top]
  · rw [Set.not_nonempty_iff_eq_empty] at hF
    have hF_bot : F = ⊥ := SetLike.coe_injective hF
    subst hF_bot
    rw [coarseSpaceOfIdeal_bot, Order.SemilatticeIdeal.eq_bot_iff_forall_notMem]
    intro α hα
    rw [mem_idealOfCoarseSpace_iff, hall_top α, CoarseMetricClass.toCoarseSpace_top] at hα
    have hsub : Subsingleton X :=
      CoarseSpace.bot_eq_top_iff_subsingleton.mp (le_antisymm bot_le hα)
    exact false_of_nontrivial_of_subsingleton X

/-- Concrete witness on `Fin 2`: `idealOfCoarseSpace ∘ coarseSpaceOfIdeal = id`. -/
theorem idealOfCoarseSpace_comp_coarseSpaceOfIdeal_fin_two :
    (idealOfCoarseSpace (X := Fin 2) ∘ coarseSpaceOfIdeal) = id :=
  funext idealOfCoarseSpace_coarseSpaceOfIdeal_eq_self_of_finite_nontrivial

end CountableSupremaAndLeftInverse

/-! ### 6. Pointwise metric criterion for `Φ(F) ≤ Φ(G)` -/

section IdealComparison

/-- On a nontrivial type `X`, `coarseSpaceOfIdeal F ≤ coarseSpaceOfIdeal G` holds iff every
`R`-band of every metric representative `a` with `⟦a⟧ ∈ F` is contained in an `S`-band of some
metric `b` with `⟦b⟧ ∈ G`. -/
theorem coarseSpaceOfIdeal_le_iff {X : Type*} [Nontrivial X]
    (F G : Order.SemilatticeIdeal (CoarseMetricClass X)) :
    coarseSpaceOfIdeal F ≤ coarseSpaceOfIdeal G ↔
      ∀ α ∈ F, ∀ a : UniformlyDiscreteMetric X, ⟦a⟧ = α → ∀ R : ℝ, 0 < R →
        ∃ b : UniformlyDiscreteMetric X, (⟦b⟧ : CoarseMetricClass X) ∈ G ∧
          ∃ S : ℝ, 0 < S ∧ ∀ x y : X, a.dist x y < R → b.dist x y < S := by
  constructor
  · intro hle α hα a ha R hR
    have hle_α : α.toCoarseSpace ≤ coarseSpaceOfIdeal F := by
      rw [coarseSpaceOfIdeal_def]
      exact le_iSup₂ (f := fun γ _ ↦ γ.toCoarseSpace) α hα
    have hG_ne : (G : Set (CoarseMetricClass X)).Nonempty := by
      by_contra hG_empty
      rw [Set.not_nonempty_iff_eq_empty] at hG_empty
      have hG_bot : G = ⊥ := SetLike.coe_injective hG_empty
      rw [hG_bot, coarseSpaceOfIdeal_bot] at hle
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      have hctrl : @IsControlled X (coarseSpaceOfIdeal F) {(x, y)} := by
        refine hle_α ?_
        rw [← ha, CoarseMetricClass.toCoarseSpace_mk]
        exact (@CoarseSpace.isConnected_ofPseudoMetricSpace X
          a.toMetricSpace.toPseudoMetricSpace).isControlled_pair x y
      exact hxy (isControlled_bot_iff.mp (hle hctrl) rfl)
    let E : SetRel X X := {p : X × X | a.dist p.1 p.2 ≤ R}
    have hEF : @IsControlled X (coarseSpaceOfIdeal F) E := by
      refine hle_α ?_
      rw [← ha, CoarseMetricClass.toCoarseSpace_mk]
      exact a.isControlled_toCoarseSpace_iff.mpr ⟨R, hR.le, fun _ hp ↦ hp⟩
    obtain ⟨β, hβ, hEβ⟩ :=
      (isControlled_coarseSpaceOfIdeal_of_nonempty hG_ne).mp (hle hEF)
    obtain ⟨b, hb⟩ := Quotient.exists_rep β
    rw [← hb, CoarseMetricClass.toCoarseSpace_mk] at hEβ
    obtain ⟨S₀, _, hbS₀⟩ := b.isControlled_toCoarseSpace_iff.mp hEβ
    refine ⟨b, hb ▸ hβ, S₀ + 1, by linarith, fun x y hxy ↦ ?_⟩
    exact lt_of_le_of_lt (hbS₀ (x, y) hxy.le) (lt_add_one S₀)
  · intro h
    rw [coarseSpaceOfIdeal_def]
    refine iSup₂_le fun α hα ↦ ?_
    obtain ⟨a, ha⟩ := Quotient.exists_rep α
    rw [← ha, CoarseMetricClass.toCoarseSpace_mk]
    intro E hE
    obtain ⟨R₀, hR₀, haR₀⟩ := a.isControlled_toCoarseSpace_iff.mp hE
    obtain ⟨b, hbG, S, hS, hbd⟩ := h α hα a ha (R₀ + 1) (by linarith)
    have hle_b : CoarseMetricClass.toCoarseSpace (⟦b⟧ : CoarseMetricClass X) ≤
        coarseSpaceOfIdeal G := by
      rw [coarseSpaceOfIdeal_def]
      exact le_iSup₂ (f := fun (γ : CoarseMetricClass X) _ ↦ γ.toCoarseSpace)
        (⟦b⟧ : CoarseMetricClass X) hbG
    refine hle_b ?_
    rw [CoarseMetricClass.toCoarseSpace_mk]
    exact b.isControlled_toCoarseSpace_iff.mpr
      ⟨S, hS.le, fun p hp ↦ (hbd p.1 p.2 ((haR₀ p hp).trans_lt (lt_add_one R₀))).le⟩

/-- Counterexample on `Unit` showing that `[Nontrivial X]` cannot be dropped from
`coarseSpaceOfIdeal_le_iff`: for `F = ⊤` and `G = ⊥`, one has
`coarseSpaceOfIdeal F ≤ coarseSpaceOfIdeal G` (since `⊥ = ⊤` in `CoarseSpace Unit`), whereas the
pointwise metric condition fails because `⊥` contains no metric classes. -/
theorem not_coarseSpaceOfIdeal_le_iff_unit :
    ¬ (∀ F G : Order.SemilatticeIdeal (CoarseMetricClass Unit),
      coarseSpaceOfIdeal F ≤ coarseSpaceOfIdeal G ↔
        ∀ α ∈ F, ∀ a : UniformlyDiscreteMetric Unit, ⟦a⟧ = α → ∀ R : ℝ, 0 < R →
          ∃ b : UniformlyDiscreteMetric Unit, (⟦b⟧ : CoarseMetricClass Unit) ∈ G ∧
            ∃ S : ℝ, 0 < S ∧ ∀ x y : Unit, a.dist x y < R → b.dist x y < S) := by
  intro h
  have hle : coarseSpaceOfIdeal (⊤ : Order.SemilatticeIdeal (CoarseMetricClass Unit)) ≤
      coarseSpaceOfIdeal (⊥ : Order.SemilatticeIdeal (CoarseMetricClass Unit)) := by
    rw [coarseSpaceOfIdeal_bot,
      CoarseSpace.bot_eq_top_iff_subsingleton.mpr inferInstance]
    exact le_top
  have hrhs := (h ⊤ ⊥).mp hle (⟦discreteUnitMetric Unit⟧ : CoarseMetricClass Unit)
    (Order.SemilatticeIdeal.mem_top _) (discreteUnitMetric Unit) rfl 1 zero_lt_one
  rcases hrhs with ⟨b, hb, _⟩
  exact Order.SemilatticeIdeal.notMem_bot _ hb

end IdealComparison

end CoarseSpace

end Papers.arxiv_2606_27816
