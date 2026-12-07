module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Walk Counts, Multipartite Joins, and Extremal Planar Cycle-Free Graph Families

This module introduces the shared definitions and basic structural API for Wenqian Zhang's
*Some lemmas on spectral radius of graphs: including an application* (`arXiv:2601.00621v3`)
on canonical `SimpleGraph` carriers:

- Starting-vertex walk counts $w^\ell_G(u)$, total walk counts $W^\ell(G)$ (bridged to
  `SimpleGraph.adjWalkCount`), and two-vertex crossing walk counts $W^\ell_{u,v}(G)$, together
  with infinite walk generating series and multipartite denominator terms.
- Disjoint unions of path graphs $\bigcup_{i} P_{n_i}$, replicated path unions $t P_m$, complete
  joins $H \vee K$ (`SimpleGraph.join`), and $K_2$-joins (`joinK2`).
- Cycle-free planar graphs $\mathcal{G}_{n,\ell}$ (`IsCycleFreePlanar`), spectral extremal families
  $\mathrm{SPEX}(\mathcal{G})$ (`spex`, `cycleFreePlanarFamily`), and the two extremal planar
  $C_\ell$-free candidate graphs of `Lemmas_on_spectral_radius.tex` (`extremalGraphSmall`,
  `extremalGraphLarge`).

## Main declarations

- `Papers.«arxiv-2601.00621».startWalkCount`, `Papers.«arxiv-2601.00621».walkCount`,
  `Papers.«arxiv-2601.00621».crossingWalkCount`, `Papers.«arxiv-2601.00621».startCrossingWalkCount`
- `Papers.«arxiv-2601.00621».walkSeries`, `Papers.«arxiv-2601.00621».multipartiteDenom`,
  `Papers.«arxiv-2601.00621».multipartiteTerm`, `Papers.«arxiv-2601.00621».joinWalkFun`
- `Papers.«arxiv-2601.00621».copyPath`, `Papers.«arxiv-2601.00621».disjointPaths`,
  `Papers.«arxiv-2601.00621».joinK2`, `Papers.«arxiv-2601.00621».multipartiteEmbed`
- `Papers.«arxiv-2601.00621».IsCycleFreePlanar`, `Papers.«arxiv-2601.00621».graphSpectralRadius`,
  `Papers.«arxiv-2601.00621».spex`, `Papers.«arxiv-2601.00621».cycleFreePlanarFamily`
- `Papers.«arxiv-2601.00621».extremalGraphSmall`, `Papers.«arxiv-2601.00621».extremalGraphLarge`

## Source correspondence

Corresponds to Sections 1–3 of `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 109–114: graph operations $P_n$, $C_n$, $t G$, $\bigcup_i G_i$, $G_1 \vee G_2$, and
  spectral radius $\rho(G)$ (`SimpleGraph.adjSpectralRadius`).
- Lines 136–144 (`\label{cycle-planar}`): $\mathcal{G}_{n,\ell}$, $\mathrm{SPEX}(\mathcal{G})$,
  and the extremal graphs in cases (i) and (ii).
- Lines 153–160 (`\label{multi-set}`): $w^\ell_G(u)$, $W^\ell(G)$, and complete $r$-partite graphs
  with embedded part subgraphs.
- Lines 180–181, 213: walk crossing predicate and $W^\ell_{u,v}(G)$, $w^a_{u,v}(y)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

/-! ### 1. Walk Counts and Crossing Walk Counts -/

section WalkCounts

variable {V W : Type*}

/-- Number of walks $w^\ell_G(u)$ of length `ℓ` in `G` starting at vertex `u`. -/
noncomputable def startWalkCount [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (u : V) : ℕ :=
  ∑ v : V, Nat.card {p : G.Walk u v | p.length = ℓ}

/-- Definitional expansion of `startWalkCount` in terms of `SimpleGraph.finsetWalkLength`. -/
theorem startWalkCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : ℕ) (u : V) :
    startWalkCount G ℓ u = ∑ v : V, (G.finsetWalkLength ℓ u v).card := by
  unfold startWalkCount
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Nat.card_eq_fintype_card, G.card_set_walk_length_eq]

/-- `startWalkCount G ℓ u` equals the row sum $\sum_v (A(G)^\ell)_{u,v}$ of the `ℓ`-th power of the
natural adjacency matrix. -/
theorem startWalkCount_eq_sum_adjMatrix_pow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) (u : V) :
    startWalkCount G ℓ u = ∑ v : V, ((G.adjMatrix ℕ) ^ ℓ) u v := by
  rw [startWalkCount_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, G.card_set_walk_length_eq]

/-- Total number of walks $W^\ell(G) = \sum_{u \in V(G)} w^\ell_G(u)$ of length `ℓ` in `G`. -/
noncomputable def walkCount [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : ℕ :=
  ∑ u : V, startWalkCount G ℓ u

/-- Definitional expansion of `walkCount`. -/
theorem walkCount_def [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    walkCount G ℓ = ∑ u : V, startWalkCount G ℓ u := by rfl

/-- `walkCount G ℓ` agrees with the canonical upstream `SimpleGraph.adjWalkCount G ℓ`. -/
@[simp]
theorem walkCount_eq_adjWalkCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) :
    walkCount G ℓ = G.adjWalkCount ℓ := by
  rw [walkCount_def, G.adjWalkCount_def]
  exact Finset.sum_congr rfl fun u _ ↦ startWalkCount_eq_sum_adjMatrix_pow G ℓ u

/-- Isomorphic finite simple graphs have equal `walkCount` for every walk length `ℓ`. -/
theorem walkCount_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : ℕ) :
    walkCount G ℓ = walkCount H ℓ := by
  classical
  rw [walkCount_eq_adjWalkCount, walkCount_eq_adjWalkCount]
  exact e.adjWalkCount_eq ℓ

/-- Additivity of `walkCount` across disjoint unions `G₁ ⊕g G₂`. -/
@[simp]
theorem walkCount_sum [Fintype V] [Fintype W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (ℓ : ℕ) :
    walkCount (G₁ ⊕g G₂) ℓ = walkCount G₁ ℓ + walkCount G₂ ℓ := by
  classical
  rw [walkCount_eq_adjWalkCount, walkCount_eq_adjWalkCount, walkCount_eq_adjWalkCount,
    adjWalkCount_sum]

/-- On an empty vertex type, `walkCount G ℓ = 0`. -/
@[simp]
theorem walkCount_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (ℓ : ℕ) :
    walkCount G ℓ = 0 := by
  simp [walkCount_def]

/-- For `ℓ = 0`, `walkCount G 0` equals `Fintype.card V`. -/
@[simp]
theorem walkCount_zero [Fintype V] (G : SimpleGraph V) :
    walkCount G 0 = Fintype.card V := by
  classical
  rw [walkCount_eq_adjWalkCount, adjWalkCount_zero]

/-- For `ℓ ≥ 1`, the edgeless graph `⊥` has `walkCount ⊥ ℓ = 0`. -/
@[simp]
theorem walkCount_bot [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    walkCount (⊥ : SimpleGraph V) ℓ = 0 := by
  classical
  rw [walkCount_eq_adjWalkCount, adjWalkCount_def, adjMatrix_bot, zero_pow (by omega)]
  simp

/-- Number of walks $w^\ell_{u,v}(y)$ of length `ℓ` in a graph `G` starting at `y` that cross
both `u` and `v` (`u ∈ Q.support ∧ v ∈ Q.support`). -/
noncomputable def startCrossingWalkCount (G : SimpleGraph V) (u v : V) (ℓ : ℕ) (y : V) : ℕ :=
  Nat.card {p : Σ z : V, G.Walk y z | p.2.length = ℓ ∧ u ∈ p.2.support ∧ v ∈ p.2.support}

/-- Definitional expansion of `startCrossingWalkCount`. -/
theorem startCrossingWalkCount_def (G : SimpleGraph V) (u v : V) (ℓ : ℕ) (y : V) :
    startCrossingWalkCount G u v ℓ y =
      Nat.card {p : Σ z : V, G.Walk y z |
        p.2.length = ℓ ∧ u ∈ p.2.support ∧ v ∈ p.2.support} := by rfl

/-- Finset formula for `startCrossingWalkCount` on a finite simple graph. -/
theorem startCrossingWalkCount_eq_sum_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (ℓ : ℕ) (y : V) :
    startCrossingWalkCount G u v ℓ y =
      ∑ z : V, ((G.finsetWalkLength ℓ y z).filter fun Q ↦ u ∈ Q.support ∧ v ∈ Q.support).card := by
  let S : Finset (Σ z : V, G.Walk y z) :=
    Finset.univ.sigma fun z ↦
      (G.finsetWalkLength ℓ y z).filter fun Q ↦ u ∈ Q.support ∧ v ∈ Q.support
  have hmem : ∀ p : Σ z : V, G.Walk y z,
      p ∈ S ↔ p.2.length = ℓ ∧ u ∈ p.2.support ∧ v ∈ p.2.support := by
    rintro ⟨z, Q⟩
    simp [S, mem_finsetWalkLength_iff]
  have heq : {p : Σ z : V, G.Walk y z |
      p.2.length = ℓ ∧ u ∈ p.2.support ∧ v ∈ p.2.support} = (S : Set (Σ z : V, G.Walk y z)) := by
    ext p
    simp [hmem]
  rw [startCrossingWalkCount_def, heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_sigma]

/-- Total number of walks $W^\ell_{u,v}(G)$ of length `ℓ` in `G` that cross both `u` and `v`. -/
noncomputable def crossingWalkCount [Fintype V] (G : SimpleGraph V) (u v : V) (ℓ : ℕ) : ℕ :=
  ∑ y : V, startCrossingWalkCount G u v ℓ y

/-- Definitional expansion of `crossingWalkCount`. -/
theorem crossingWalkCount_def [Fintype V] (G : SimpleGraph V) (u v : V) (ℓ : ℕ) :
    crossingWalkCount G u v ℓ = ∑ y : V, startCrossingWalkCount G u v ℓ y := by rfl

/-- Finset double-sum formula for `crossingWalkCount` on a finite simple graph. -/
theorem crossingWalkCount_eq_sum_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (ℓ : ℕ) :
    crossingWalkCount G u v ℓ =
      ∑ y : V, ∑ z : V,
        ((G.finsetWalkLength ℓ y z).filter fun Q ↦ u ∈ Q.support ∧ v ∈ Q.support).card := by
  rw [crossingWalkCount_def]
  exact Finset.sum_congr rfl fun y _ ↦ startCrossingWalkCount_eq_sum_filter G u v ℓ y

/-- Symmetry of `crossingWalkCount` in the two target vertices `u` and `v`. -/
theorem crossingWalkCount_comm [Fintype V] (G : SimpleGraph V) (u v : V) (ℓ : ℕ) :
    crossingWalkCount G u v ℓ = crossingWalkCount G v u ℓ := by
  classical
  rw [crossingWalkCount_eq_sum_filter, crossingWalkCount_eq_sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ congrArg Finset.card ?_
  ext Q
  simp [and_comm]

/-- Every walk crossing `u` and `v` is a walk in `G`, so
`crossingWalkCount G u v ℓ ≤ walkCount G ℓ`. -/
theorem crossingWalkCount_le_walkCount [Fintype V] (G : SimpleGraph V) (u v : V) (ℓ : ℕ) :
    crossingWalkCount G u v ℓ ≤ walkCount G ℓ := by
  classical
  rw [crossingWalkCount_eq_sum_filter, walkCount_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [startWalkCount_def]
  exact Finset.sum_le_sum fun z _ ↦ Finset.card_filter_le _ _

private lemma walk_map_iso_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ {a b : V} (Q : G.Walk a b),
      (Q.map e.toHom).map e.symm.toHom =
        Q.copy (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm
  | a, _, .nil => by
    have h : ∀ {x : V} (hx : a = x), (Walk.nil : G.Walk x x) = Walk.nil.copy hx hx := by
      rintro _ rfl; rfl
    simpa only [Walk.map_nil] using h (e.symm_apply_apply a).symm
  | a, c, .cons hab Q' => by
    have ih := walk_map_iso_symm e Q'
    have hcons : ∀ {a' b' c' : V} (ha : a = a') (hb : _ = b') (hc : c = c')
        (h' : G.Adj a' b') (p' : G.Walk b' c'),
        p' = Q'.copy hb hc → Walk.cons h' p' = (Walk.cons hab Q').copy ha hc := by
      rintro _ _ _ rfl rfl rfl _ _ rfl; rfl
    simpa only [Walk.map_cons] using
      hcons (e.symm_apply_apply a).symm (e.symm_apply_apply _).symm (e.symm_apply_apply c).symm
        _ _ ih

private lemma sigma_walk_copy_right {G : SimpleGraph V} {a b b' : V} (p : G.Walk a b)
    (hb : b = b') :
    (⟨b', p.copy rfl hb⟩ : Σ z : V, G.Walk a z) = ⟨b, p⟩ := by
  subst hb; rfl

private lemma walk_sigma_iso_left_inv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {y z : V} (Q : G.Walk y z) :
    (⟨e.symm (e z), ((Q.map e.toHom).map e.symm.toHom).copy (e.symm_apply_apply y) rfl⟩ :
      Σ z' : V, G.Walk y z') = ⟨z, Q⟩ := by
  have hcopy : ((Q.map e.toHom).map e.symm.toHom).copy (e.symm_apply_apply y) rfl =
      Q.copy rfl (e.symm_apply_apply z).symm := by
    rw [walk_map_iso_symm e Q, Walk.copy_copy]
  rw [hcopy]
  exact sigma_walk_copy_right Q (e.symm_apply_apply z).symm

private lemma walk_sigma_iso_right_inv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {y : V} {z' : W} (Q' : H.Walk (e y) z') :
    (⟨e (e.symm z'), ((Q'.map e.symm.toHom).copy (e.symm_apply_apply y) rfl).map e.toHom⟩ :
      Σ w : W, H.Walk (e y) w) = ⟨z', Q'⟩ := by
  have hmap : ∀ {w₁ w₂ : V} (Q₁ : G.Walk w₁ w₂) (h : w₁ = y),
      (⟨e w₂, (Q₁.copy h rfl).map e.toHom⟩ : Σ w : W, H.Walk (e y) w) =
        ⟨e w₂, (Q₁.map e.toHom).copy (congrArg e h) rfl⟩ := by
    rintro w₁ w₂ Q₁ rfl; rfl
  rw [hmap]
  simpa [RelIso.symm_symm] using walk_sigma_iso_left_inv e.symm Q'

/-- Isomorphism covariance of `crossingWalkCount`. -/
theorem crossingWalkCount_map_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) (ℓ : ℕ) :
    crossingWalkCount H (e u) (e v) ℓ = crossingWalkCount G u v ℓ := by
  classical
  rw [crossingWalkCount_def, crossingWalkCount_def]
  refine (Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_).symm
  rw [startCrossingWalkCount_def, startCrossingWalkCount_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨⟨z, Q⟩, hlen, hu, hv⟩ ↦
        ⟨⟨e z, Q.map e.toHom⟩, by simpa using hlen,
          by simpa [Walk.support_map, e.injective.eq_iff] using hu,
          by simpa [Walk.support_map, e.injective.eq_iff] using hv⟩
      invFun := fun ⟨⟨z', Q'⟩, hlen', hu', hv'⟩ ↦
        ⟨⟨e.symm z', (Q'.map e.symm.toHom).copy (e.symm_apply_apply y) rfl⟩,
          by simpa using hlen',
          by
            rw [Walk.support_copy, Walk.support_map, List.mem_map]
            exact ⟨e u, hu', by simp⟩,
          by
            rw [Walk.support_copy, Walk.support_map, List.mem_map]
            exact ⟨e v, hv', by simp⟩⟩
      left_inv := fun ⟨⟨z, Q⟩, _, _, _⟩ ↦ Subtype.ext (walk_sigma_iso_left_inv e Q)
      right_inv := fun ⟨⟨z', Q'⟩, _, _, _⟩ ↦ Subtype.ext (walk_sigma_iso_right_inv e Q') }

end WalkCounts

/-! ### 2. Infinite Walk Series and Multipartite Spectral Terms -/

section WalkSeries

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Infinite walk generating series $\sum_{k=1}^\infty \frac{W^k(G)}{x^k}$ evaluated at $x$. -/
noncomputable def walkSeries (G : SimpleGraph V) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (walkCount G (k + 1) : ℝ) / x ^ (k + 1)

/-- Definitional expansion of `walkSeries`. -/
theorem walkSeries_def (G : SimpleGraph V) (x : ℝ) :
    walkSeries G x = ∑' k : ℕ, (walkCount G (k + 1) : ℝ) / x ^ (k + 1) := by rfl

/-- Isomorphism invariance of `walkSeries`. -/
theorem walkSeries_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : ℝ) :
    walkSeries G x = walkSeries H x := by
  simp only [walkSeries_def, walkCount_congr e]

/-- Denominator term $1 + \frac{|V(H)|}{x} + \sum_{i=1}^\infty \frac{W^i(H)}{x^{i+1}}$ appearing in
`Lemmas_on_spectral_radius.tex` (`\label{multi-set}`). -/
noncomputable def multipartiteDenom (H : SimpleGraph V) (x : ℝ) : ℝ :=
  1 + (Fintype.card V : ℝ) / x + ∑' k : ℕ, (walkCount H (k + 1) : ℝ) / x ^ (k + 2)

/-- Definitional expansion of `multipartiteDenom`. -/
theorem multipartiteDenom_def (H : SimpleGraph V) (x : ℝ) :
    multipartiteDenom H x =
      1 + (Fintype.card V : ℝ) / x + ∑' k : ℕ, (walkCount H (k + 1) : ℝ) / x ^ (k + 2) := by rfl

/-- Relationship between `multipartiteDenom` and `walkSeries`:
`multipartiteDenom H x = 1 + (|V| + walkSeries H x) / x`. -/
theorem multipartiteDenom_eq_one_add_div (H : SimpleGraph V) (x : ℝ) :
    multipartiteDenom H x = 1 + ((Fintype.card V : ℝ) + walkSeries H x) / x := by
  rw [multipartiteDenom_def, walkSeries_def, add_div, add_assoc]
  congr 2
  rw [div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  rw [← div_eq_mul_inv, div_div, ← pow_succ]

/-- Reciprocal summand $\bigl(1 + \frac{|V(H)|}{x} + \sum_{i=1}^\infty
\frac{W^i(H)}{x^{i+1}}\bigr)^{-1}$ appearing in `Lemmas_on_spectral_radius.tex`
(`\label{multi-set}`). -/
noncomputable def multipartiteTerm (H : SimpleGraph V) (x : ℝ) : ℝ :=
  1 / multipartiteDenom H x

/-- Definitional expansion of `multipartiteTerm`. -/
theorem multipartiteTerm_def (H : SimpleGraph V) (x : ℝ) :
    multipartiteTerm H x = 1 / multipartiteDenom H x := by rfl

/-- Isomorphism invariance of `multipartiteTerm`. -/
theorem multipartiteTerm_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : ℝ) :
    multipartiteTerm G x = multipartiteTerm H x := by
  rw [multipartiteTerm_def, multipartiteTerm_def, multipartiteDenom_eq_one_add_div,
    multipartiteDenom_eq_one_add_div, Fintype.card_congr e.toEquiv, walkSeries_congr e]

/-- Auxiliary two-part spectral function $f(H \vee K, x) = \mathrm{multipartiteTerm}(H, x) +
\mathrm{multipartiteTerm}(K, x)$ from Section 3 of `Lemmas_on_spectral_radius.tex`. -/
noncomputable def joinWalkFun (H : SimpleGraph V) (K : SimpleGraph W) (x : ℝ) : ℝ :=
  multipartiteTerm H x + multipartiteTerm K x

/-- Definitional expansion of `joinWalkFun`. -/
theorem joinWalkFun_def (H : SimpleGraph V) (K : SimpleGraph W) (x : ℝ) :
    joinWalkFun H K x = multipartiteTerm H x + multipartiteTerm K x := by rfl

end WalkSeries

/-! ### 3. Path Unions, Complete Multipartite Embeddings, and $K_2$-Joins -/

section GraphConstructions

/-- Complete $r$-partite graph on parts `V : ι → Type*` with the edges of `H i` embedded into part
`V i` for each `i`, modeled via `SimpleGraph.sigmaJoin H`. -/
abbrev multipartiteEmbed {ι : Type*} {V : ι → Type*} (H : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) :=
  SimpleGraph.sigmaJoin H

/-- Disjoint union $\bigcup_{i=1}^t P_{n_i}$ of path graphs indexed by `Fin t`. -/
def disjointPaths {t : ℕ} (n : Fin t → ℕ) : SimpleGraph (Σ i : Fin t, Fin (n i)) :=
  SimpleGraph.sigmaSum fun i ↦ pathGraph (n i)

/-- Adjacency in `disjointPaths n`. -/
@[simp]
theorem disjointPaths_adj {t : ℕ} {n : Fin t → ℕ} {x y : Σ i : Fin t, Fin (n i)} :
    (disjointPaths n).Adj x y ↔ ∃ h : x.1 = y.1, (pathGraph (n y.1)).Adj (h ▸ x.2) y.2 :=
  sigmaSum_adj

/-- Same-component adjacency in `disjointPaths n`. -/
theorem disjointPaths_adj_mk_same {t : ℕ} {n : Fin t → ℕ} {i : Fin t} {u v : Fin (n i)} :
    (disjointPaths n).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (pathGraph (n i)).Adj u v :=
  sigmaSum_adj_mk_same

/-- Decidability of adjacency in `disjointPaths n`. -/
instance instDecidableRelDisjointPathsAdj {t : ℕ} (n : Fin t → ℕ) :
    DecidableRel (disjointPaths n).Adj
  | ⟨i, u⟩, ⟨j, v⟩ => by
    by_cases hij : i = j
    · subst hij
      exact decidable_of_iff' ((pathGraph (n i)).Adj u v) disjointPaths_adj_mk_same
    · exact isFalse fun h ↦ by
        obtain ⟨heq, _⟩ := disjointPaths_adj.mp h
        exact hij heq

/-- Replicated disjoint union $t P_m = \bigcup_{i=1}^t P_m$ of `t` copies of `pathGraph m`. -/
def copyPath (t m : ℕ) : SimpleGraph (Σ _ : Fin t, Fin m) :=
  disjointPaths (fun _ : Fin t ↦ m)

/-- Definitional expansion of `copyPath`. -/
theorem copyPath_def (t m : ℕ) :
    copyPath t m = disjointPaths (fun _ : Fin t ↦ m) := by rfl

/-- Decidability of adjacency in `copyPath t m`. -/
instance instDecidableRelCopyPathAdj (t m : ℕ) : DecidableRel (copyPath t m).Adj :=
  inferInstanceAs <| DecidableRel (disjointPaths (fun _ : Fin t ↦ m)).Adj

/-- Complete join $K_2 \vee H$ of `completeGraph (Fin 2)` with a graph `H`. -/
def joinK2 {V : Type*} (H : SimpleGraph V) : SimpleGraph (Fin 2 ⊕ V) :=
  (completeGraph (Fin 2)).join H

/-- Definitional expansion of `joinK2`. -/
theorem joinK2_def {V : Type*} (H : SimpleGraph V) :
    joinK2 H = (completeGraph (Fin 2)).join H := by rfl

/-- Decidability of adjacency in `joinK2 H`. -/
instance instDecidableRelJoinK2Adj {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (joinK2 H).Adj :=
  inferInstanceAs <| DecidableRel ((completeGraph (Fin 2)).join H).Adj

end GraphConstructions

/-! ### 4. Cycle-Free Planar Family $\mathcal{G}_{n,\ell}$, $\mathrm{SPEX}$, and Extremals -/

section ExtremalFamilies

/-- Predicate specifying that `G : SimpleGraph V` is topologically planar and $C_\ell$-free
(`(cycleGraph ℓ).Free G`). On a vertex type of cardinality `n`, this represents membership in
$\mathcal{G}_{n,\ell}$. -/
def IsCycleFreePlanar {V : Type*} (ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  G.IsTopologicallyPlanar ∧ (cycleGraph ℓ).Free G

/-- Definitional expansion of `IsCycleFreePlanar`. -/
theorem isCycleFreePlanar_def {V : Type*} (ℓ : ℕ) (G : SimpleGraph V) :
    IsCycleFreePlanar ℓ G = (G.IsTopologicallyPlanar ∧ (cycleGraph ℓ).Free G) := by rfl

/-- Unfolding equivalence for `IsCycleFreePlanar`. -/
@[simp, grind =]
theorem isCycleFreePlanar_iff {V : Type*} {ℓ : ℕ} {G : SimpleGraph V} :
    IsCycleFreePlanar ℓ G ↔ G.IsTopologicallyPlanar ∧ (cycleGraph ℓ).Free G := by rfl

/-- Isomorphism invariance of `IsCycleFreePlanar`. -/
theorem Iso.isCycleFreePlanar_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ℓ : ℕ} :
    IsCycleFreePlanar ℓ G ↔ IsCycleFreePlanar ℓ H := by
  refine ⟨fun ⟨hpl, hfr⟩ ↦
      ⟨e.isTopologicallyPlanar_iff.mp hpl, fun ⟨f⟩ ↦ hfr ⟨e.symm.toCopy.comp f⟩⟩,
    fun ⟨hpl, hfr⟩ ↦
      ⟨e.isTopologicallyPlanar_iff.mpr hpl, fun ⟨f⟩ ↦ hfr ⟨e.toCopy.comp f⟩⟩⟩

/-- Adjacency spectral radius wrapper avoiding explicit `[DecidableRel]` binders in extremal
predicates via `SimpleGraph.adjSpectralRadius_congr`. -/
noncomputable def graphSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact G.adjSpectralRadius

/-- `graphSpectralRadius G` agrees with `G.adjSpectralRadius` for any `DecidableRel G.Adj`
instance. -/
@[simp]
theorem graphSpectralRadius_eq_adjSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphSpectralRadius G = G.adjSpectralRadius := by
  unfold graphSpectralRadius
  exact SimpleGraph.adjSpectralRadius_congr _ _

/-- Isomorphic finite graphs have equal `graphSpectralRadius`. -/
theorem Iso.graphSpectralRadius_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphSpectralRadius G = graphSpectralRadius H := by
  classical
  rw [graphSpectralRadius_eq_adjSpectralRadius, graphSpectralRadius_eq_adjSpectralRadius]
  exact e.adjSpectralRadius_eq

/-- For a family `ℱ : Set (SimpleGraph V)` of simple graphs on a finite vertex set `V`,
`spex ℱ` is the set of graphs in `ℱ` attaining the maximum adjacency spectral radius across `ℱ`. -/
def spex {V : Type*} [Fintype V] (ℱ : Set (SimpleGraph V)) : Set (SimpleGraph V) :=
  {G ∈ ℱ | ∀ G' ∈ ℱ, graphSpectralRadius G' ≤ graphSpectralRadius G}

/-- Membership characterization for `spex ℱ`. -/
@[simp, grind =]
theorem mem_spex_iff {V : Type*} [Fintype V] {ℱ : Set (SimpleGraph V)} {G : SimpleGraph V} :
    G ∈ spex ℱ ↔ G ∈ ℱ ∧ ∀ G' ∈ ℱ, graphSpectralRadius G' ≤ graphSpectralRadius G := by rfl

/-- The family $\mathcal{G}_{V,\ell}$ of all $C_\ell$-free topologically planar simple graphs on a
finite vertex set `V` (for `V = Fin n`, this is $\mathcal{G}_{n,\ell}$). -/
def cycleFreePlanarFamily (V : Type*) (ℓ : ℕ) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | IsCycleFreePlanar ℓ G}

/-- Membership characterization for `cycleFreePlanarFamily V ℓ`. -/
@[simp, grind =]
theorem mem_cycleFreePlanarFamily_iff {V : Type*} {ℓ : ℕ} {G : SimpleGraph V} :
    G ∈ cycleFreePlanarFamily V ℓ ↔ IsCycleFreePlanar ℓ G := by rfl

/-- Extremal candidate graph $K_2 \vee (P_{\lceil(\ell-3)/2\rceil} \cup (a+1)
P_{\lfloor(\ell-3)/2\rfloor} \cup P_b)$ for Case (i) ($5 \le \ell < \frac{2n+5}{3}$) of Theorem
`\label{cycle-planar}`, where $f = \lfloor\frac{\ell-3}{2}\rfloor$,
$c = \lceil\frac{\ell-3}{2}\rceil = \lfloor\frac{\ell-2}{2}\rfloor$,
$a = (n - \ell + 1) / f$, and $b = (n - \ell + 1) \bmod f$. -/
def extremalGraphSmall (n ℓ : ℕ) :
    SimpleGraph (Fin 2 ⊕
      ((Fin ((ℓ - 2) / 2) ⊕
        (Σ _ : Fin ((n - ℓ + 1) / ((ℓ - 3) / 2) + 1), Fin ((ℓ - 3) / 2))) ⊕
        Fin ((n - ℓ + 1) % ((ℓ - 3) / 2)))) :=
  joinK2
    ((pathGraph ((ℓ - 2) / 2) ⊕g
      copyPath ((n - ℓ + 1) / ((ℓ - 3) / 2) + 1) ((ℓ - 3) / 2)) ⊕g
      pathGraph ((n - ℓ + 1) % ((ℓ - 3) / 2)))

/-- Definitional expansion of `extremalGraphSmall`. -/
theorem extremalGraphSmall_def (n ℓ : ℕ) :
    extremalGraphSmall n ℓ =
      joinK2
        ((pathGraph ((ℓ - 2) / 2) ⊕g
          copyPath ((n - ℓ + 1) / ((ℓ - 3) / 2) + 1) ((ℓ - 3) / 2)) ⊕g
          pathGraph ((n - ℓ + 1) % ((ℓ - 3) / 2))) := by rfl

/-- Vertex count of `extremalGraphSmall n ℓ` equals `n` whenever `5 ≤ ℓ` and `ℓ ≤ n`. -/
theorem card_extremalGraphSmall_verts {n ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hℓn : ℓ ≤ n) :
    Fintype.card (Fin 2 ⊕
      ((Fin ((ℓ - 2) / 2) ⊕
        (Σ _ : Fin ((n - ℓ + 1) / ((ℓ - 3) / 2) + 1), Fin ((ℓ - 3) / 2))) ⊕
        Fin ((n - ℓ + 1) % ((ℓ - 3) / 2)))) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  have hdiv : (n - ℓ + 1) / ((ℓ - 3) / 2) * ((ℓ - 3) / 2) +
      (n - ℓ + 1) % ((ℓ - 3) / 2) = n - ℓ + 1 := by
    simpa [mul_comm] using Nat.div_add_mod (n - ℓ + 1) ((ℓ - 3) / 2)
  have hsum : (ℓ - 2) / 2 + (ℓ - 3) / 2 = ℓ - 3 := by omega
  have hmul : ((n - ℓ + 1) / ((ℓ - 3) / 2) + 1) * ((ℓ - 3) / 2) =
      (n - ℓ + 1) / ((ℓ - 3) / 2) * ((ℓ - 3) / 2) + (ℓ - 3) / 2 := by ring
  omega

/-- Extremal candidate graph $K_2 \vee (P_{2\ell - n - 4} \cup 2 P_{n - \ell + 1})$ for Case (ii)
($\frac{2n+5}{3} \le \ell \le n$) of Theorem `\label{cycle-planar}`. -/
def extremalGraphLarge (n ℓ : ℕ) :
    SimpleGraph (Fin 2 ⊕ (Fin (2 * ℓ - n - 4) ⊕ (Σ _ : Fin 2, Fin (n - ℓ + 1)))) :=
  joinK2 (pathGraph (2 * ℓ - n - 4) ⊕g copyPath 2 (n - ℓ + 1))

/-- Definitional expansion of `extremalGraphLarge`. -/
theorem extremalGraphLarge_def (n ℓ : ℕ) :
    extremalGraphLarge n ℓ =
      joinK2 (pathGraph (2 * ℓ - n - 4) ⊕g copyPath 2 (n - ℓ + 1)) := by rfl

/-- Vertex count of `extremalGraphLarge n ℓ` equals `n` whenever `2 * n + 5 ≤ 3 * ℓ` and
`ℓ ≤ n`. -/
theorem card_extremalGraphLarge_verts {n ℓ : ℕ} (hℓ : 2 * n + 5 ≤ 3 * ℓ) (hℓn : ℓ ≤ n) :
    Fintype.card (Fin 2 ⊕ (Fin (2 * ℓ - n - 4) ⊕ (Σ _ : Fin 2, Fin (n - ℓ + 1)))) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  omega

end ExtremalFamilies

end Papers.arxiv_2601_00621
