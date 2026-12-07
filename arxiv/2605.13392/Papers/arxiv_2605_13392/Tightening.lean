module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2605_13392.Consistency

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAC Tightening Theory: Triplet Extensions and Theorem 3

This module formalizes the triplet-extension setup and Theorem 3 (`th_strict_tightening`) from
Section 3 and Appendix A of Asaf Lev-Ran, Pavel Arkhipov, and Vladimir Kolmogorov, *Tighter
relaxations for MAP-MRF optimization via Singleton Arc Consistency* (`arXiv:2605.13392`):

- `tripletClosure`, `extendCost`: extending a factor set `ℱ` by clusters and their pairwise
  subfactors with zero cost (`main.tex:245-251, 390-392`).
- `tripletMove` and `unaryPushMessage`: reusable reparameterization gadgets corresponding to the
  three-bracket triplet moves in Eq. (602)–(620) and Eq. (736)–(755) and unary-inactive shifts.
- `ACDeletionSeq`, `sacTriplets`, `extendedFactors`, `extendedDAG`: the chronological sequence
  of AC label deletions after fixing `r` to `s` (`main.tex:386-393`).
- Theorem 3 (`th_strict_tightening`, `th_strict_tightening_exact`, `main.tex:394-397`):
  unconditional strict tightening `θ̄_r(s) > θ_r(s)` preserving all factor minima (and keeping
  `θ̄_r(x) = θ_r(x)` for `x ≠ s`).
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section TripletExtension

variable {V : Type*} {X : V → Type*} [DecidableEq V]

/-- Add a collection `T` of clusters (triplets/pairs) together with all their subfactors of
cardinality at least 2 to an existing factor set `F` (`main.tex:245-251`). -/
@[expose] public def tripletClosure (F T : Finset (Finset V)) : Finset (Finset V) :=
  F ∪ T.biUnion (fun t ↦ t.powerset.filter (fun α ↦ 2 ≤ α.card))

theorem subset_tripletClosure (F T : Finset (Finset V)) : F ⊆ tripletClosure F T :=
  Finset.subset_union_left

theorem nonempty_of_mem_tripletClosure {F T : Finset (Finset V)}
    (hF : ∀ α ∈ F, α.Nonempty) {α : Finset V} (hα : α ∈ tripletClosure F T) :
    α.Nonempty := by
  rcases Finset.mem_union.mp hα with h1 | h2
  · exact hF α h1
  · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hα'⟩
    have hcard : 2 ≤ α.card := (Finset.mem_filter.mp hα').2
    exact Finset.card_pos.mp (by omega)

theorem mem_tripletClosure_of_subset {F T : Finset (Finset V)} {t α : Finset V}
    (ht : t ∈ T) (hsub : α ⊆ t) (hcard : 2 ≤ α.card) :
    α ∈ tripletClosure F T := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard⟩⟩

/-- Extend a cost vector `θ` from factor set `F` to larger factor sets by setting newly added
factors to zero (`main.tex:214, 392`). -/
@[expose] public def extendCost (F : Finset (Finset V)) (θ : CostVec X) : CostVec X :=
  fun α x ↦ if α ∈ F then θ α x else 0

theorem extendCost_of_mem {F : Finset (Finset V)} (θ : CostVec X) {α : Finset V} (hα : α ∈ F) :
    extendCost F θ α = θ α := by
  funext x
  simp [extendCost, hα]

theorem extendCost_of_not_mem {F : Finset (Finset V)} (θ : CostVec X) {α : Finset V}
    (hα : α ∉ F) :
    extendCost F θ α = 0 := by
  funext x
  simp [extendCost, hα]

theorem factorMin_extendCost_of_mem [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {F : Finset (Finset V)} (θ : CostVec X) {α : Finset V} (hα : α ∈ F) :
    factorMin (extendCost F θ) α = factorMin θ α :=
  factorMin_congr fun x ↦ by simp [extendCost, hα]

theorem factorMin_extendCost_of_not_mem [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {F : Finset (Finset V)} (θ : CostVec X) {α : Finset V} (hα : α ∉ F) :
    factorMin (extendCost F θ) α = 0 := by
  rw [factorMin_congr (θ₂ := (0 : CostVec X)) fun x ↦ by simp [extendCost, hα]]
  exact factorMin_zero α

theorem dualBound_extendCost [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {F F' : Finset (Finset V)} (hsub : F ⊆ F') (θ : CostVec X) :
    dualBound F' (extendCost F θ) = dualBound F θ := by
  rw [dualBound_eq_sum, dualBound_eq_sum]
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ α ∈ F' \ F, factorMin (extendCost F θ) α = 0 :=
    Finset.sum_eq_zero fun α hα ↦ factorMin_extendCost_of_not_mem θ (Finset.mem_sdiff.mp hα).2
  have hsame : ∑ α ∈ F, factorMin (extendCost F θ) α = ∑ α ∈ F, factorMin θ α :=
    Finset.sum_congr rfl fun α hα ↦ factorMin_extendCost_of_mem θ hα
  rw [hzero, hsame, zero_add]

theorem objective_extendCost {F F' : Finset (Finset V)} (hsub : F ⊆ F') (θ : CostVec X)
    (x : Labeling X) :
    objective F' (extendCost F θ) x = objective F θ x := by
  rw [objective_eq_sum, objective_eq_sum]
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ α ∈ F' \ F, extendCost F θ α (restrict x α) = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by simp [extendCost, (Finset.mem_sdiff.mp hα).2]
  have hsame : ∑ α ∈ F, extendCost F θ α (restrict x α) = ∑ α ∈ F, θ α (restrict x α) :=
    Finset.sum_congr rfl fun α hα ↦ by simp [extendCost, hα]
  rw [hzero, hsame, zero_add]

end TripletExtension

section TripletMoveHelper

variable {V : Type*} {X : V → Type*} [DecidableEq V]

/-- Congruence lemma for `reparamDelta` on equal factors. -/
theorem reparamDelta_congr (D : FactorDAG V) (lam : MessageVec X)
    {α β : Finset V} (h : α = β) {x : LocalLabeling X α} {y : LocalLabeling X β}
    (hxy : ∀ v hα hβ, x ⟨v, hα⟩ = y ⟨v, hβ⟩) :
    reparamDelta D lam α x = reparamDelta D lam β y :=
  costVec_congr (reparamDelta D lam) h hxy

/-- Symmetry of `reparamDelta` on a pairwise factor `{u, v} = {v, u}`. -/
theorem reparamDelta_pair_comm (D : FactorDAG V) (lam : MessageVec X)
    {u v : V} (huv : u ≠ v) (a : X u) (b : X v) :
    reparamDelta D lam {u, v} (mkPair huv a b) =
      reparamDelta D lam {v, u} (mkPair huv.symm b a) := by
  apply reparamDelta_congr D lam (Finset.pair_comm u v)
  intro w h1 h2
  rcases Finset.mem_insert.mp h1 with rfl | h1'
  · rw [mkPair_apply_left, mkPair_apply_right]
  · rcases Finset.mem_singleton.mp h1' with rfl
    rw [mkPair_apply_right, mkPair_apply_left]

/-- Hasse edge from a triplet `{a, b, c}` to its sub-pair `{a, b}`. -/
theorem hasse_triplet_pair {F : Finset (Finset V)} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : {a, b, c} ∈ F) (hP : {a, b} ∈ F) :
    ({a, b, c}, {a, b}) ∈ hasseEdges F := by
  rw [mem_hasseEdges]
  have hsub : ({a, b} : Finset V) ⊆ {a, b, c} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hssub : ({a, b} : Finset V) ⊂ {a, b, c} := by
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨c, by simp, by simp [hac.symm, hbc.symm]⟩
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hcard2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  refine ⟨hT, hP, hssub, ?_⟩
  dsimp only
  omega

/-- Hasse edge from a pair `{a, b}` to its singleton `{a}`. -/
theorem hasse_pair_singleton {F : Finset (Finset V)} {a b : V} (hab : a ≠ b)
    (hP : {a, b} ∈ F) (hS : {a} ∈ F) :
    ({a, b}, {a}) ∈ hasseEdges F := by
  rw [mem_hasseEdges]
  have hsub : ({a} : Finset V) ⊆ {a, b} := by simp
  have hssub : ({a} : Finset V) ⊂ {a, b} := by
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨b, by simp, by simp [hab.symm]⟩
  refine ⟨hP, hS, hssub, ?_⟩
  dsimp only
  rw [Finset.card_pair hab, Finset.card_singleton]

/-- All three Hasse edges from a triplet `{r, u, v}` to its sub-pairs `{u, v}`, `{r, u}`,
`{r, v}`. -/
theorem tripletMove_edges {D : FactorDAG V} (hHasse : D.edges = hasseEdges D.factors)
    {r u v : V} (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
    (hT : {r, u, v} ∈ D.factors) (huvF : {u, v} ∈ D.factors)
    (hruF : {r, u} ∈ D.factors) (hrvF : {r, v} ∈ D.factors) :
    ({r, u, v}, {u, v}) ∈ D.edges ∧
    ({r, u, v}, {r, u}) ∈ D.edges ∧
    ({r, u, v}, {r, v}) ∈ D.edges := by
  rw [hHasse]
  refine ⟨?_, hasse_triplet_pair hru hrv huv hT hruF, ?_⟩
  · have ht : ({u, v, r} : Finset V) = {r, u, v} := by ext w; simp [or_comm, or_left_comm]
    rw [← ht]
    exact hasse_triplet_pair huv hru.symm hrv.symm (ht ▸ hT) huvF
  · have ht : ({r, v, u} : Finset V) = {r, u, v} := by ext w; simp [or_comm]
    rw [← ht]
    exact hasse_triplet_pair hrv hru huv.symm (ht ▸ hT) hrvF

/-- The three-bracket reparameterization move on triplet `{r, u, v}` from Eq. (602)–(620) and
Eq. (736)–(755), parameterized by a set `A ⊆ 𝒳_u`, a set `L ⊆ 𝒳_v`, and a shift `δ : ℝ`. -/
@[expose] public noncomputable def tripletMove {r u v : V} (s : X r) (A : Set (X u)) (L : Set (X v))
    (δ : ℝ) : MessageVec X := by
  classical
  exact
    elemMessage {r, u, v} {u, v} (fun x ↦
      if evalPairLeft x ∉ A ∧ evalPairRight x ∈ L then -δ else 0) +
    elemMessage {r, u, v} {r, u} (fun x ↦
      if evalPairLeft x = s ∧ evalPairRight x ∈ A then -δ else 0) +
    elemMessage {r, u, v} {r, v} (fun x ↦
      if evalPairLeft x = s ∧ evalPairRight x ∈ L then δ else 0)

theorem reparamDelta_tripletMove_triplet {D : FactorDAG V}
    {r u v : V}
    (h1 : ({r, u, v}, {u, v}) ∈ D.edges)
    (h2 : ({r, u, v}, {r, u}) ∈ D.edges)
    (h3 : ({r, u, v}, {r, v}) ∈ D.edges)
    (s : X r) (A : Set (X u)) (L : Set (X v)) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : LocalLabeling X {r, u, v}) :
    0 ≤ reparamDelta D (tripletMove s A L δ) {r, u, v} x := by
  classical
  have hne1 : ({r, u, v} : Finset V) ≠ {u, v} := (D.edges_valid _ h1).2.2.ne.symm
  have hne2 : ({r, u, v} : Finset V) ≠ {r, u} := (D.edges_valid _ h2).2.2.ne.symm
  have hne3 : ({r, u, v} : Finset V) ≠ {r, v} := (D.edges_valid _ h3).2.2.ne.symm
  unfold tripletMove
  rw [reparamDelta_add, reparamDelta_add,
    reparamDelta_elemMessage D h1, reparamDelta_elemMessage D h2, reparamDelta_elemMessage D h3]
  simp only [hne1, hne2, hne3, ↓reduceDIte, zero_sub, evalPairLeft_eq, evalPairRight_eq,
    restrictSub_apply]
  by_cases hxr : x ⟨r, by simp⟩ = s <;>
    by_cases ha : x ⟨u, by simp⟩ ∈ A <;>
    by_cases hc : x ⟨v, by simp⟩ ∈ L <;>
    simp [hxr, ha, hc, hδ]

theorem reparamDelta_tripletMove_uv {D : FactorDAG V}
    {r u v : V} (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
    (h1 : ({r, u, v}, {u, v}) ∈ D.edges)
    (h2 : ({r, u, v}, {r, u}) ∈ D.edges)
    (h3 : ({r, u, v}, {r, v}) ∈ D.edges)
    (s : X r) (A : Set (X u)) (L : Set (X v)) (δ : ℝ)
    (a : X u) (c : X v) :
    reparamDelta D (tripletMove s A L δ) {u, v} (mkPair huv a c) =
      by classical exact if a ∉ A ∧ c ∈ L then -δ else 0 := by
  classical
  have hneT : ({u, v} : Finset V) ≠ {r, u, v} := (D.edges_valid _ h1).2.2.ne
  have hne2 : ({u, v} : Finset V) ≠ {r, u} := by
    intro heq
    have : r ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self r {u}
    simp [hru, hrv] at this
  have hne3 : ({u, v} : Finset V) ≠ {r, v} := by
    intro heq
    have : r ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self r {v}
    simp [hru, hrv] at this
  unfold tripletMove
  rw [reparamDelta_add, reparamDelta_add,
    reparamDelta_elemMessage D h1, reparamDelta_elemMessage D h2, reparamDelta_elemMessage D h3]
  simp [hneT, hne2, hne3]

theorem reparamDelta_tripletMove_ru {D : FactorDAG V}
    {r u v : V} (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
    (h1 : ({r, u, v}, {u, v}) ∈ D.edges)
    (h2 : ({r, u, v}, {r, u}) ∈ D.edges)
    (h3 : ({r, u, v}, {r, v}) ∈ D.edges)
    (s : X r) (A : Set (X u)) (L : Set (X v)) (δ : ℝ)
    (xr : X r) (a : X u) :
    reparamDelta D (tripletMove s A L δ) {r, u} (mkPair hru xr a) =
      by classical exact if xr = s ∧ a ∈ A then -δ else 0 := by
  classical
  have hneT : ({r, u} : Finset V) ≠ {r, u, v} := (D.edges_valid _ h2).2.2.ne
  have hne1 : ({r, u} : Finset V) ≠ {u, v} := by
    intro heq
    have : v ∈ ({r, u} : Finset V) := heq.symm ▸ by simp
    simp [hrv.symm, huv.symm] at this
  have hne3 : ({r, u} : Finset V) ≠ {r, v} := by
    intro heq
    have : v ∈ ({r, u} : Finset V) := heq.symm ▸ by simp
    simp [hrv.symm, huv.symm] at this
  unfold tripletMove
  rw [reparamDelta_add, reparamDelta_add,
    reparamDelta_elemMessage D h1, reparamDelta_elemMessage D h2, reparamDelta_elemMessage D h3]
  simp [hneT, hne1, hne3]

theorem reparamDelta_tripletMove_rv {D : FactorDAG V}
    {r u v : V} (hru : r ≠ u) (hrv : r ≠ v) (huv : u ≠ v)
    (h1 : ({r, u, v}, {u, v}) ∈ D.edges)
    (h2 : ({r, u, v}, {r, u}) ∈ D.edges)
    (h3 : ({r, u, v}, {r, v}) ∈ D.edges)
    (s : X r) (A : Set (X u)) (L : Set (X v)) (δ : ℝ)
    (xr : X r) (c : X v) :
    reparamDelta D (tripletMove s A L δ) {r, v} (mkPair hrv xr c) =
      by classical exact if xr = s ∧ c ∈ L then δ else 0 := by
  classical
  have hneT : ({r, v} : Finset V) ≠ {r, u, v} := (D.edges_valid _ h3).2.2.ne
  have hne1 : ({r, v} : Finset V) ≠ {u, v} := by
    intro heq
    have : u ∈ ({r, v} : Finset V) := heq.symm ▸ by simp
    simp [hru.symm, huv] at this
  have hne2 : ({r, v} : Finset V) ≠ {r, u} := by
    intro heq
    have : u ∈ ({r, v} : Finset V) := heq.symm ▸ by simp
    simp [hru.symm, huv] at this
  unfold tripletMove
  rw [reparamDelta_add, reparamDelta_add,
    reparamDelta_elemMessage D h1, reparamDelta_elemMessage D h2, reparamDelta_elemMessage D h3]
  simp [hneT, hne1, hne2]

theorem reparamDelta_tripletMove_other {D : FactorDAG V}
    {r u v : V}
    (h1 : ({r, u, v}, {u, v}) ∈ D.edges)
    (h2 : ({r, u, v}, {r, u}) ∈ D.edges)
    (h3 : ({r, u, v}, {r, v}) ∈ D.edges)
    (s : X r) (A : Set (X u)) (L : Set (X v)) (δ : ℝ)
    {γ : Finset V} (hγT : γ ≠ {r, u, v}) (hγ1 : γ ≠ {u, v})
    (hγ2 : γ ≠ {r, u}) (hγ3 : γ ≠ {r, v}) (xγ : LocalLabeling X γ) :
    reparamDelta D (tripletMove s A L δ) γ xγ = 0 := by
  classical
  unfold tripletMove
  rw [reparamDelta_add, reparamDelta_add,
    reparamDelta_elemMessage D h1, reparamDelta_elemMessage D h2, reparamDelta_elemMessage D h3]
  simp [hγT, hγ1, hγ2, hγ3]

end TripletMoveHelper

section ACDeletionAndTheorem3

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V]
variable [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Chronological AC deletion sequence after fixing node `r` to label `s` in `CSP_ε^{≤ 2}(θ)`
(`main.tex:386-393`). The final entry `K - 1` satisfies `vert = r`, `label = s`, either by direct
deletion of `s` across an edge `{u_K, r} ∈ E` or via artificial extension after emptying `u_K`. -/
public structure ACDeletionSeq (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : CostVec X) (ε : ℝ) (r : V) (s : X r) where
  /-- Total number of deletions `K ≥ 1`. -/
  len : ℕ
  /-- The sequence is nonempty (`K ≥ 1`). -/
  len_pos : 0 < len
  /-- Causing vertex `u_i` for deletion step `i`. -/
  cause : Fin len → V
  /-- Vertex `v_i` whose label is deleted at step `i`. -/
  vert : Fin len → V
  /-- Deleted label `a_i ∈ 𝒳_{v_i}` at step `i`. -/
  label : (i : Fin len) → X (vert i)
  /-- Deleted `(v_i, a_i)` pairs are pairwise distinct. -/
  distinct : ∀ i j : Fin len, (⟨vert i, label i⟩ : Sigma X) = ⟨vert j, label j⟩ → i = j
  /-- Every non-final deletion acts on a vertex `v_i ≠ r`. -/
  vert_ne_root : ∀ i : Fin len, i.1 + 1 < len → vert i ≠ r
  /-- Every non-final deleted label belongs to the initial unary domain `𝒴_{v_i}`. -/
  label_mem_init : ∀ i : Fin len, i.1 + 1 < len →
    label i ∈ unaryDomain (cspEps (graphFactors G) θ ε) (vert i)
  /-- Every non-final deletion is triggered along an edge `{u_i, v_i} ∈ E`. -/
  adj_step : ∀ i : Fin len, i.1 + 1 < len → G.Adj (cause i) (vert i)
  /-- AC deletion rule at each non-final step `i < K - 1`. -/
  justified_step : ∀ i : Fin len, (hi : i.1 + 1 < len) →
    (∀ hr : cause i = r,
      (hr ▸ s, label i) ∉ pairDomain (cspEps (graphFactors G) θ ε) (adj_step i hi).ne) ∧
    (cause i ≠ r →
      ∀ b ∈ unaryDomain (cspEps (graphFactors G) θ ε) (cause i),
        (b, label i) ∈ pairDomain (cspEps (graphFactors G) θ ε) (adj_step i hi).ne →
        ∃ j : Fin len, j < i ∧ (⟨vert j, label j⟩ : Sigma X) = ⟨cause i, b⟩)
  /-- Final entry has `v_K = r`. -/
  last_vert : vert ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩ = r
  /-- Final entry has `a_K = s`. -/
  last_label : last_vert ▸ label ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩ = s
  /-- Causing vertex `u_K ≠ r` at the final step. -/
  last_cause_ne : cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩ ≠ r
  /-- Final step is justified either by direct deletion of `s` across an edge `{u_K, r} ∈ E`,
  or by artificial extension after emptying a previously touched vertex `u_K ≠ r`. -/
  justified_last :
    (∃ hadj : G.Adj (cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩) r,
      ∀ b ∈ unaryDomain (cspEps (graphFactors G) θ ε)
        (cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩),
        (b, s) ∈ pairDomain (cspEps (graphFactors G) θ ε) hadj.ne →
        ∃ j : Fin len, j.1 + 1 < len ∧
          (⟨vert j, label j⟩ : Sigma X) =
            ⟨cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩, b⟩) ∨
    ((∃ j : Fin len, j.1 + 1 < len ∧
        vert j = cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩) ∧
      ∀ b ∈ unaryDomain (cspEps (graphFactors G) θ ε)
        (cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩),
        ∃ j : Fin len, j.1 + 1 < len ∧
          (⟨vert j, label j⟩ : Sigma X) =
            ⟨cause ⟨len - 1, Nat.sub_lt len_pos Nat.one_pos⟩, b⟩)

/-- The last index `K - 1` of an `ACDeletionSeq`. -/
@[expose] public def ACDeletionSeq.lastIdx {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s) :
    Fin seq.len :=
  ⟨seq.len - 1, Nat.sub_lt seq.len_pos Nat.one_pos⟩

/-- The set of 3-element triplets `{r, u_i, v_i}` generated by an AC deletion sequence
(`main.tex:390`), excluding degenerate cardinality-2 pairs `{r, v}` (which occur when `u_i = r`
or at the final step `v_K = r`, per Algorithm 1 Footnote 1, `main.tex:450-452`). -/
@[expose] public def sacTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s) :
    Finset (Finset V) :=
  (Finset.univ.image (fun i : Fin seq.len ↦ ({r, seq.cause i, seq.vert i} : Finset V))).filter
    (fun α ↦ α.card = 3)

theorem card_eq_three_of_mem_sacTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} {seq : ACDeletionSeq G θ ε r s}
    {t : Finset V} (ht : t ∈ sacTriplets seq) : t.card = 3 :=
  (Finset.mem_filter.mp ht).2

/-- The extended factor set `ℱ'` obtained by adding `sacTriplets seq` and their sub-pairs to `F`. -/
@[expose] public def extendedFactors {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r}
    (F : Finset (Finset V)) (seq : ACDeletionSeq G θ ε r s) : Finset (Finset V) :=
  tripletClosure F (sacTriplets seq)

/-- The extended Hasse-diagram `FactorDAG` on `extendedFactors F seq`. -/
@[expose] public def extendedDAG {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r}
    (F : Finset (Finset V)) (hF : ∀ α ∈ F, α.Nonempty)
    (seq : ACDeletionSeq G θ ε r s) : FactorDAG V :=
  hasseDAG (extendedFactors F seq) (fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα)

theorem last_pair_mem_extendedFactors {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r}
    {F : Finset (Finset V)} (hFG : graphFactors G ⊆ F)
    (seq : ACDeletionSeq G θ ε r s) :
    {r, seq.cause seq.lastIdx} ∈ extendedFactors F seq := by
  rcases seq.justified_last with ⟨hadj, _⟩ | ⟨⟨j, hj, hjv⟩, _⟩
  · apply subset_tripletClosure
    exact hFG (pair_mem_graphFactors G hadj.symm)
  · by_cases hcu : seq.cause j = r
    · apply subset_tripletClosure
      have hadj : G.Adj (seq.cause j) (seq.vert j) := seq.adj_step j hj
      rw [hcu, hjv] at hadj
      exact hFG (pair_mem_graphFactors G hadj)
    · have hv : seq.vert j ≠ r := seq.vert_ne_root j hj
      have huv : seq.cause j ≠ seq.vert j := (seq.adj_step j hj).ne
      have hcard3 : ({r, seq.cause j, seq.vert j} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hcu, hv.symm]), Finset.card_pair huv]
      apply mem_tripletClosure_of_subset
        (ht := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hcard3⟩)
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hjv.symm)
      · dsimp [ACDeletionSeq.lastIdx]
        rw [Finset.card_pair seq.last_cause_ne.symm]

/-- Every non-final deletion step with `u_i ≠ r` places `{r, u_i, v_i}` and all three sub-pairs in
`extendedFactors F seq`. -/
theorem step_triplet_and_pairs_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r}
    (F : Finset (Finset V)) (seq : ACDeletionSeq G θ ε r s)
    {i : Fin seq.len} (hi : i.1 + 1 < seq.len) (hu : seq.cause i ≠ r) :
    {r, seq.cause i, seq.vert i} ∈ extendedFactors F seq ∧
    {seq.cause i, seq.vert i} ∈ extendedFactors F seq ∧
    {r, seq.cause i} ∈ extendedFactors F seq ∧
    {r, seq.vert i} ∈ extendedFactors F seq := by
  have hv : seq.vert i ≠ r := seq.vert_ne_root i hi
  have huv : seq.cause i ≠ seq.vert i := (seq.adj_step i hi).ne
  have hcard3 : ({r, seq.cause i, seq.vert i} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu.symm, hv.symm]), Finset.card_pair huv]
  have ht : ({r, seq.cause i, seq.vert i} : Finset V) ∈ sacTriplets seq :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hcard3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mem_tripletClosure_of_subset ht (Finset.Subset.refl _)
    omega
  · apply mem_tripletClosure_of_subset ht
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      exact Or.inr hw
    · rw [Finset.card_pair huv]
  · apply mem_tripletClosure_of_subset ht
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl <;> simp
    · rw [Finset.card_pair hu.symm]
  · apply mem_tripletClosure_of_subset ht
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl <;> simp
    · rw [Finset.card_pair hv.symm]

/-- Initial message pushing `ε` from unary-inactive labels `a ∉ 𝒴_w` (`w ≠ r`, `{r, w} ∈ F'`)
into the pair factor `{r, w}`. -/
@[expose] public noncomputable def unaryPushMessage (G : SimpleGraph V) [DecidableRel G.Adj]
    (F' : Finset (Finset V)) (θ : CostVec X) (ε : ℝ) (r : V) : MessageVec X := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ≠ r ∧ {r, w} ∈ F'),
    elemMessage {r, w} {w} (fun x ↦
      if evalSingleton x ∉ unaryDomain (cspEps (graphFactors G) θ ε) w then -ε else 0)

theorem reparamDelta_unaryPushMessage_singleton {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : FactorDAG V} (hHasse : D.edges = hasseEdges D.factors) (hSing : ∀ v : V, {v} ∈ D.factors)
    (θ : CostVec X) (ε : ℝ) (r v : V) (x : LocalLabeling X {v}) :
    reparamDelta D (unaryPushMessage G D.factors θ ε r) {v} x =
      by classical exact
        if v ≠ r ∧ {r, v} ∈ D.factors ∧
          evalSingleton x ∉ unaryDomain (cspEps (graphFactors G) θ ε) v
        then -ε else 0 := by
  classical
  let targets := Finset.univ.filter (fun w : V ↦ w ≠ r ∧ {r, w} ∈ D.factors)
  have hedge : ∀ w ∈ targets, ({r, w}, {w}) ∈ D.edges := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    have hcomm : ({w, r} : Finset V) = {r, w} := Finset.pair_comm w r
    rw [hHasse, ← hcomm]
    exact hasse_pair_singleton hw'.1 (hcomm ▸ hw'.2) (hSing w)
  unfold unaryPushMessage
  rw [reparamDelta_sum]
  by_cases hv : v ∈ targets
  · rw [Finset.sum_eq_single v]
    · rw [reparamDelta_elemMessage D (hedge v hv)]
      have hne : ({v} : Finset V) ≠ {r, v} := (D.edges_valid _ (hedge v hv)).2.2.ne
      have hv' := (Finset.mem_filter.mp hv).2
      simp [hne, hv'.1, hv'.2]
    · intro w hw hne
      rw [reparamDelta_elemMessage D (hedge w hw)]
      have h1 : ({v} : Finset V) ≠ {w} := fun h ↦ hne (Finset.singleton_injective h).symm
      have h2 : ({v} : Finset V) ≠ {r, w} := by
        intro h
        have hc := congrArg Finset.card h
        rw [Finset.card_singleton, Finset.card_pair (Finset.mem_filter.mp hw).2.1.symm] at hc
        omega
      simp [h1, h2]
    · intro hnot; exact (hnot hv).elim
  · rw [Finset.sum_eq_zero]
    · have hv' : ¬ (v ≠ r ∧ {r, v} ∈ D.factors) := by simpa [targets] using hv
      by_cases h1 : v ≠ r <;> by_cases h2 : {r, v} ∈ D.factors <;> simp_all
    · intro w hw
      rw [reparamDelta_elemMessage D (hedge w hw)]
      have h1 : ({v} : Finset V) ≠ {w} := fun h ↦ hv (Finset.singleton_injective h ▸ hw)
      have h2 : ({v} : Finset V) ≠ {r, w} := by
        intro h
        have hc := congrArg Finset.card h
        rw [Finset.card_singleton, Finset.card_pair (Finset.mem_filter.mp hw).2.1.symm] at hc
        omega
      simp [h1, h2]

theorem reparamDelta_unaryPushMessage_pair_root {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : FactorDAG V} (hHasse : D.edges = hasseEdges D.factors) (hSing : ∀ v : V, {v} ∈ D.factors)
    (θ : CostVec X) (ε : ℝ) {r w : V} (hw : w ≠ r) (hrw : {r, w} ∈ D.factors)
    (xr : X r) (a : X w) :
    reparamDelta D (unaryPushMessage G D.factors θ ε r) {r, w} (mkPair hw.symm xr a) =
      by classical exact
        if a ∉ unaryDomain (cspEps (graphFactors G) θ ε) w then ε else 0 := by
  classical
  let targets := Finset.univ.filter (fun u : V ↦ u ≠ r ∧ {r, u} ∈ D.factors)
  have hedge : ∀ u ∈ targets, ({r, u}, {u}) ∈ D.edges := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    have hcomm : ({u, r} : Finset V) = {r, u} := Finset.pair_comm u r
    rw [hHasse, ← hcomm]
    exact hasse_pair_singleton hu'.1 (hcomm ▸ hu'.2) (hSing u)
  have hw_mem : w ∈ targets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hrw⟩
  unfold unaryPushMessage
  rw [reparamDelta_sum, Finset.sum_eq_single w]
  · rw [reparamDelta_elemMessage D (hedge w hw_mem)]
    have hne : ({r, w} : Finset V) ≠ {w} := (D.edges_valid _ (hedge w hw_mem)).2.2.ne.symm
    simp only [hne, ↓reduceDIte, zero_sub, evalSingleton_eq, restrictSub_apply,
      mkPair_apply_right]
    split_ifs <;> ring
  · intro u hu hne
    rw [reparamDelta_elemMessage D (hedge u hu)]
    have h1 : ({r, w} : Finset V) ≠ {u} := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_pair hw.symm, Finset.card_singleton] at hc
      omega
    have h2 : ({r, w} : Finset V) ≠ {r, u} := by
      intro h
      have hu_in : u ∈ ({r, w} : Finset V) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with hu_r | hu_w
      · exact (Finset.mem_filter.mp hu).2.1 hu_r
      · exact hne hu_w
    simp [h1, h2]
  · intro hnot; exact (hnot hw_mem).elim

theorem reparamDelta_unaryPushMessage_other {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : FactorDAG V} (hHasse : D.edges = hasseEdges D.factors) (hSing : ∀ v : V, {v} ∈ D.factors)
    (θ : CostVec X) (ε : ℝ) (r : V) {α : Finset V}
    (hcard : 2 ≤ α.card) (hnotRoot : ∀ w, w ≠ r → α ≠ {r, w}) (x : LocalLabeling X α) :
    reparamDelta D (unaryPushMessage G D.factors θ ε r) α x = 0 := by
  classical
  let targets := Finset.univ.filter (fun u : V ↦ u ≠ r ∧ {r, u} ∈ D.factors)
  have hedge : ∀ u ∈ targets, ({r, u}, {u}) ∈ D.edges := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    have hcomm : ({u, r} : Finset V) = {r, u} := Finset.pair_comm u r
    rw [hHasse, ← hcomm]
    exact hasse_pair_singleton hu'.1 (hcomm ▸ hu'.2) (hSing u)
  unfold unaryPushMessage
  rw [reparamDelta_sum]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [reparamDelta_elemMessage D (hedge u hu)]
  have h1 : α ≠ {u} := by
    intro h
    rw [h, Finset.card_singleton] at hcard
    omega
  have h2 : α ≠ {r, u} := hnotRoot u (Finset.mem_filter.mp hu).2.1
  simp [h1, h2]

/-- Strengthened Theorem 3 (`main.tex:394-397`): for any valid AC deletion sequence from fixing
`r` to `s` in `CSP_ε^{≤ 2}(θ)` (`ε > 0`), there is a reparameterization `θ̄ = (extendCost F θ)^λ`
on `extendedDAG F hF seq` that preserves all factor minima, leaves `θ̄_r(x) = θ_r(x)` for all
`x ≠ s`, and increases `θ̄_r(s)` by at least `2^{-(K - 1)} ε > 0`. -/
theorem th_strict_tightening_exact {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 < ε) {r : V} {s : X r}
    (seq : ACDeletionSeq G θ ε r s) :
    ∃ lam : MessageVec X,
      let θ₀ := extendCost F θ
      let D' := extendedDAG F hF seq
      let θbar := reparam D' θ₀ lam
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      (∀ x : X r, x ≠ s → unaryCost θbar r x = unaryCost θ r x) ∧
      unaryCost θ r s + (2 : ℝ)⁻¹ ^ (seq.len - 1) * ε ≤ unaryCost θbar r s := by
  classical
  let θ₀ := extendCost F θ
  let D' := extendedDAG F hF seq
  have hHasse : D'.edges = hasseEdges D'.factors := rfl
  have hSing : ∀ v : V, {v} ∈ D'.factors := fun v ↦
    subset_tripletClosure _ _ (hFG (singleton_mem_graphFactors G v))
  have hF' : ∀ α ∈ D'.factors, α.Nonempty := D'.nonempty_factors
  have hθ₀_sing : ∀ v : V, θ₀ {v} = θ {v} := fun v ↦
    extendCost_of_mem θ (hFG (singleton_mem_graphFactors G v))
  have hmin_sing : ∀ v : V, factorMin θ₀ {v} = factorMin θ {v} := fun v ↦
    factorMin_extendCost_of_mem θ (hFG (singleton_mem_graphFactors G v))
  have hθ₀_edge : ∀ {u v : V} (hadj : G.Adj u v), θ₀ {u, v} = θ {u, v} := fun hadj ↦
    extendCost_of_mem θ (hFG (pair_mem_graphFactors G hadj))
  have hmin_edge : ∀ {u v : V} (hadj : G.Adj u v), factorMin θ₀ {u, v} = factorMin θ {u, v} :=
    fun hadj ↦ factorMin_extendCost_of_mem θ (hFG (pair_mem_graphFactors G hadj))
  have hind : ∀ k : ℕ, k ≤ seq.len - 1 →
      ∃ lam : MessageVec X,
        let θk := reparam D' θ₀ lam
        (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θk α) ∧
        (∀ x : X r, unaryCost θk r x = unaryCost θ r x) ∧
        (∀ (w : V) (hw : w ≠ r), {r, w} ∈ D'.factors → ∀ (a : X w),
          (a ∉ unaryDomain (cspEps (graphFactors G) θ ε) w ∨
            ∃ j : Fin seq.len, j.1 < k ∧ (⟨seq.vert j, seq.label j⟩ : Sigma X) = ⟨w, a⟩) →
          factorMin θ₀ {r, w} + (2 : ℝ)⁻¹ ^ k * ε ≤ pairCost θk hw.symm s a) ∧
        (∀ {u v : V} (hadj : G.Adj u v) (a : X u) (b : X v),
          (a, b) ∉ pairDomain (cspEps (graphFactors G) θ ε) hadj.ne →
          factorMin θ₀ {u, v} + (2 : ℝ)⁻¹ ^ k * ε ≤ pairCost θk hadj.ne a b) := by
    intro k
    induction k with
    | zero =>
      intro _
      let lam₀ := unaryPushMessage G D'.factors θ ε r
      refine ⟨lam₀, ?_, ?_, ?_, ?_⟩
      · intro α hα
        rw [le_factorMin_iff]
        intro x
        by_cases hcard : 2 ≤ α.card
        · by_cases hex : ∃ w, w ≠ r ∧ α = {r, w}
          · rcases hex with ⟨w, hw, rfl⟩
            have hx_eq : mkPair hw.symm (evalPairLeft x) (evalPairRight x) = x :=
              mkPair_evalPair hw.symm x
            rw [← hx_eq]
            change factorMin θ₀ {r, w} ≤
              θ₀ {r, w} (mkPair hw.symm (evalPairLeft x) (evalPairRight x)) +
                reparamDelta D' (unaryPushMessage G D'.factors θ ε r) {r, w}
                  (mkPair hw.symm (evalPairLeft x) (evalPairRight x))
            rw [reparamDelta_unaryPushMessage_pair_root hHasse hSing θ ε hw hα]
            have hge := factorMin_le θ₀ {r, w} (mkPair hw.symm (evalPairLeft x) (evalPairRight x))
            split_ifs <;> linarith
          · push Not at hex
            change factorMin θ₀ α ≤
              θ₀ α x + reparamDelta D' (unaryPushMessage G D'.factors θ ε r) α x
            rw [reparamDelta_unaryPushMessage_other hHasse hSing θ ε r hcard hex, add_zero]
            exact factorMin_le θ₀ α x
        · have hcard1 : α.card = 1 := by
            have := Finset.card_pos.mpr (hF' α hα)
            omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
          change factorMin θ₀ {v} ≤
            θ₀ {v} x + reparamDelta D' (unaryPushMessage G D'.factors θ ε r) {v} x
          rw [reparamDelta_unaryPushMessage_singleton hHasse hSing θ ε r v]
          split_ifs with hcond
          · have hnot : ¬ unaryCost θ v (evalSingleton x) ≤ factorMin θ {v} + ε := hcond.2.2
            have hθx : θ₀ {v} x = unaryCost θ v (evalSingleton x) := by
              rw [hθ₀_sing v, unaryCost_eq_cost, mkSingleton_evalSingleton]
            rw [hθx, hmin_sing v]
            linarith
          · linarith [factorMin_le θ₀ {v} x]
      · intro x
        change θ₀ {r} (mkSingleton r x) +
          reparamDelta D' (unaryPushMessage G D'.factors θ ε r) {r} (mkSingleton r x) =
          θ {r} (mkSingleton r x)
        rw [reparamDelta_unaryPushMessage_singleton hHasse hSing θ ε r r]
        simp [hθ₀_sing r]
      · intro w hw hrw a ha
        rcases ha with hnot | ⟨j, hj, _⟩
        · change factorMin θ₀ {r, w} + (2 : ℝ)⁻¹ ^ 0 * ε ≤
            θ₀ {r, w} (mkPair hw.symm s a) +
              reparamDelta D' (unaryPushMessage G D'.factors θ ε r) {r, w} (mkPair hw.symm s a)
          rw [reparamDelta_unaryPushMessage_pair_root hHasse hSing θ ε hw hrw]
          simp only [hnot, not_false_eq_true, ↓reduceIte, pow_zero, one_mul]
          linarith [factorMin_le θ₀ {r, w} (mkPair hw.symm s a)]
        · omega
      · intro u v hadj a b hab
        have hnot : ¬ pairCost θ hadj.ne a b ≤ factorMin θ {u, v} + ε := hab
        have hθab : θ₀ {u, v} (mkPair hadj.ne a b) = pairCost θ hadj.ne a b := by
          rw [hθ₀_edge hadj]; rfl
        have hnn : 0 ≤ reparamDelta D' (unaryPushMessage G D'.factors θ ε r) {u, v}
            (mkPair hadj.ne a b) := by
          by_cases hu : u = r
          · subst hu
            rw [reparamDelta_unaryPushMessage_pair_root hHasse hSing θ ε hadj.ne.symm
              (subset_tripletClosure _ _ (hFG (pair_mem_graphFactors G hadj)))]
            split_ifs <;> linarith
          · by_cases hv : v = r
            · subst hv
              rw [reparamDelta_pair_comm D' (unaryPushMessage G D'.factors θ ε v) hadj.ne a b,
                reparamDelta_unaryPushMessage_pair_root hHasse hSing θ ε hadj.ne
                  (subset_tripletClosure _ _ (hFG (pair_mem_graphFactors G hadj.symm)))]
              split_ifs <;> linarith
            · rw [reparamDelta_unaryPushMessage_other hHasse hSing θ ε r
                (by rw [Finset.card_pair hadj.ne]) (fun w _ heq ↦ by
                  have hr_in : r ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self r {w}
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
                  rcases hr_in with h | h
                  · exact hu h.symm
                  · exact hv h.symm)]
        change factorMin θ₀ {u, v} + (2 : ℝ)⁻¹ ^ 0 * ε ≤
          θ₀ {u, v} (mkPair hadj.ne a b) +
            reparamDelta D' (unaryPushMessage G D'.factors θ ε r) {u, v} (mkPair hadj.ne a b)
        rw [hθab, hmin_edge hadj, pow_zero, one_mul]
        linarith
    | succ k ih =>
      intro hk_le
      obtain ⟨lam, hmin_k, hroot_k, hdel_k, hinact_k⟩ := ih (Nat.le_of_succ_le hk_le)
      let θk := reparam D' θ₀ lam
      let i : Fin seq.len := ⟨k, by omega⟩
      have hi : i.1 + 1 < seq.len := by dsimp [i]; omega
      let δ : ℝ := (2 : ℝ)⁻¹ ^ (k + 1) * ε
      have hδ_eq : δ = (2 : ℝ)⁻¹ ^ (k + 1) * ε := rfl
      have hδ_pos : 0 < δ := by positivity
      have h2δ : (2 : ℝ)⁻¹ ^ k * ε = δ + δ := by
        rw [hδ_eq, pow_succ]
        ring
      by_cases hu_r : seq.cause i = r
      · refine ⟨lam, hmin_k, hroot_k, ?_, ?_⟩
        · intro w hw hrw b hb
          rcases hb with hnot | ⟨j, hj, hjeq⟩
          · have hprev := hdel_k w hw hrw b (Or.inl hnot)
            linarith
          · by_cases hjk : j.1 < k
            · have hprev := hdel_k w hw hrw b (Or.inr ⟨j, hjk, hjeq⟩)
              linarith
            · have hji : j = i := Fin.ext (by dsimp [i]; omega)
              subst hji
              have hvw : seq.vert i = w := congrArg Sigma.fst hjeq
              cases hvw
              have hab : seq.label i = b := eq_of_heq (Sigma.mk.inj_iff.mp hjeq).2
              cases hab
              have hinact_sa := (seq.justified_step i hi).1 hu_r
              have hcost_inact := hinact_k (seq.adj_step i hi) _ (seq.label i) hinact_sa
              have hpair_eq :
                  pairCost θk (seq.adj_step i hi).ne (hu_r.symm ▸ s) (seq.label i) =
                  pairCost θk hw.symm s (seq.label i) :=
                pairCost_congr θk (seq.adj_step i hi).ne hw.symm hu_r rfl
                  (eqRec_heq _ _) HEq.rfl
              have hmin_eq :
                  factorMin θ₀ {seq.cause i, seq.vert i} = factorMin θ₀ {r, seq.vert i} := by
                simp [hu_r]
              rw [hpair_eq, hmin_eq] at hcost_inact
              linarith
        · intro u' v' hadj' a' b' hab'
          linarith [hinact_k hadj' a' b' hab']
      · obtain ⟨hT, huvF, hruF, hrvF⟩ := step_triplet_and_pairs_mem F seq hi hu_r
        have hv_ne : seq.vert i ≠ r := seq.vert_ne_root i hi
        have hadj_uv : G.Adj (seq.cause i) (seq.vert i) := seq.adj_step i hi
        have huv_ne : seq.cause i ≠ seq.vert i := hadj_uv.ne
        obtain ⟨he1, he2, he3⟩ :=
          tripletMove_edges hHasse (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne hT huvF hruF hrvF
        let A : Set (X (seq.cause i)) :=
          {b | (b, seq.label i) ∈ pairDomain (cspEps (graphFactors G) θ ε) huv_ne}
        let L : Set (X (seq.vert i)) := {seq.label i}
        let lamStep := tripletMove (r := r) (u := seq.cause i) (v := seq.vert i) s A L δ
        let lam' := lam + lamStep
        have hrep : reparam D' θ₀ lam' = reparam D' θk lamStep :=
          (reparam_reparam D' θ₀ lam lamStep).symm
        have hstep_A : ∀ b ∈ A, factorMin θ₀ {r, seq.cause i} + (2 : ℝ)⁻¹ ^ k * ε ≤
            pairCost θk (Ne.symm hu_r) s b := by
          intro b hb
          apply hdel_k (seq.cause i) hu_r hruF b
          by_cases hbu : b ∈ unaryDomain (cspEps (graphFactors G) θ ε) (seq.cause i)
          · obtain ⟨j, hj, hjeq⟩ := (seq.justified_step i hi).2 hu_r b hbu hb
            exact Or.inr ⟨j, hj, hjeq⟩
          · exact Or.inl hbu
        refine ⟨lam', ?_, ?_, ?_, ?_⟩
        · intro α hα
          rw [hrep, le_factorMin_iff]
          intro x
          by_cases hαT : α = {r, seq.cause i, seq.vert i}
          · subst hαT
            have hnn := reparamDelta_tripletMove_triplet he1 he2 he3 s A L hδ_pos.le x
            have hge := (hmin_k {r, seq.cause i, seq.vert i} hT).trans
              (factorMin_le θk {r, seq.cause i, seq.vert i} x)
            change factorMin θ₀ {r, seq.cause i, seq.vert i} ≤
              θk {r, seq.cause i, seq.vert i} x +
                reparamDelta D' (tripletMove s A L δ) {r, seq.cause i, seq.vert i} x
            linarith
          · by_cases hα1 : α = {seq.cause i, seq.vert i}
            · subst hα1
              have hx_eq : mkPair huv_ne (evalPairLeft x) (evalPairRight x) = x :=
                mkPair_evalPair huv_ne x
              rw [← hx_eq]
              change factorMin θ₀ {seq.cause i, seq.vert i} ≤
                θk {seq.cause i, seq.vert i} (mkPair huv_ne (evalPairLeft x) (evalPairRight x)) +
                  reparamDelta D' (tripletMove s A L δ) {seq.cause i, seq.vert i}
                    (mkPair huv_ne (evalPairLeft x) (evalPairRight x))
              rw [reparamDelta_tripletMove_uv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
              split_ifs with hcond
              · have hinact : (evalPairLeft x, evalPairRight x) ∉
                    pairDomain (cspEps (graphFactors G) θ ε) huv_ne := by
                  have hc : evalPairRight x = seq.label i := hcond.2
                  rw [hc]
                  exact hcond.1
                have hprev := hinact_k hadj_uv (evalPairLeft x) (evalPairRight x) hinact
                rw [pairCost_eq_cost] at hprev
                linarith
              · have hge := (hmin_k {seq.cause i, seq.vert i} huvF).trans
                  (factorMin_le θk {seq.cause i, seq.vert i}
                    (mkPair huv_ne (evalPairLeft x) (evalPairRight x)))
                linarith
            · by_cases hα2 : α = {r, seq.cause i}
              · subst hα2
                have hx_eq : mkPair (Ne.symm hu_r) (evalPairLeft x) (evalPairRight x) = x :=
                  mkPair_evalPair (Ne.symm hu_r) x
                rw [← hx_eq]
                change factorMin θ₀ {r, seq.cause i} ≤
                  θk {r, seq.cause i} (mkPair (Ne.symm hu_r) (evalPairLeft x) (evalPairRight x)) +
                    reparamDelta D' (tripletMove s A L δ) {r, seq.cause i}
                      (mkPair (Ne.symm hu_r) (evalPairLeft x) (evalPairRight x))
                rw [reparamDelta_tripletMove_ru (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                split_ifs with hcond
                · rw [hcond.1]
                  have hprev := hstep_A (evalPairRight x) hcond.2
                  rw [pairCost_eq_cost] at hprev
                  linarith
                · have hge := (hmin_k {r, seq.cause i} hruF).trans
                    (factorMin_le θk {r, seq.cause i}
                      (mkPair (Ne.symm hu_r) (evalPairLeft x) (evalPairRight x)))
                  linarith
              · by_cases hα3 : α = {r, seq.vert i}
                · subst hα3
                  have hx_eq : mkPair (Ne.symm hv_ne) (evalPairLeft x) (evalPairRight x) = x :=
                    mkPair_evalPair (Ne.symm hv_ne) x
                  rw [← hx_eq]
                  change factorMin θ₀ {r, seq.vert i} ≤
                    θk {r, seq.vert i} (mkPair (Ne.symm hv_ne) (evalPairLeft x) (evalPairRight x)) +
                      reparamDelta D' (tripletMove s A L δ) {r, seq.vert i}
                        (mkPair (Ne.symm hv_ne) (evalPairLeft x) (evalPairRight x))
                  rw [reparamDelta_tripletMove_rv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                  have hge := (hmin_k {r, seq.vert i} hrvF).trans
                    (factorMin_le θk {r, seq.vert i}
                      (mkPair (Ne.symm hv_ne) (evalPairLeft x) (evalPairRight x)))
                  split_ifs <;> linarith
                · change factorMin θ₀ α ≤ θk α x + reparamDelta D' (tripletMove s A L δ) α x
                  rw [reparamDelta_tripletMove_other he1 he2 he3 s A L δ hαT hα1 hα2 hα3, add_zero]
                  exact (hmin_k α hα).trans (factorMin_le θk α x)
        · intro x
          rw [hrep]
          have h1 : ({r} : Finset V) ≠ {r, seq.cause i, seq.vert i} := by
            intro h
            have hmem : seq.cause i ∈ ({r} : Finset V) := h ▸ (by simp)
            exact hu_r (Finset.mem_singleton.mp hmem)
          have h2 : ({r} : Finset V) ≠ {seq.cause i, seq.vert i} := by
            intro h
            have hmem : seq.cause i ∈ ({r} : Finset V) := h ▸ (by simp)
            exact hu_r (Finset.mem_singleton.mp hmem)
          have h3 : ({r} : Finset V) ≠ {r, seq.cause i} := by
            intro h
            have hmem : seq.cause i ∈ ({r} : Finset V) := h ▸ (by simp)
            exact hu_r (Finset.mem_singleton.mp hmem)
          have h4 : ({r} : Finset V) ≠ {r, seq.vert i} := by
            intro h
            have hmem : seq.vert i ∈ ({r} : Finset V) := h ▸ (by simp)
            exact hv_ne (Finset.mem_singleton.mp hmem)
          change θk {r} (mkSingleton r x) +
            reparamDelta D' (tripletMove s A L δ) {r} (mkSingleton r x) = unaryCost θ r x
          rw [reparamDelta_tripletMove_other he1 he2 he3 s A L δ h1 h2 h3 h4, add_zero]
          exact hroot_k x
        · intro w hw hrw b hb
          rw [hrep]
          have hΔ_ge : ∀ (hprev : factorMin θ₀ {r, w} + (2 : ℝ)⁻¹ ^ k * ε ≤
              pairCost θk hw.symm s b),
              factorMin θ₀ {r, w} + δ ≤ pairCost (reparam D' θk lamStep) hw.symm s b := by
            intro hprev
            rw [pairCost_eq_cost] at hprev
            by_cases hwu : w = seq.cause i
            · subst hwu
              change factorMin θ₀ {r, seq.cause i} + δ ≤
                θk {r, seq.cause i} (mkPair hw.symm s b) +
                  reparamDelta D' (tripletMove s A L δ) {r, seq.cause i} (mkPair hw.symm s b)
              rw [reparamDelta_tripletMove_ru (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
              split_ifs <;> linarith
            · by_cases hwv : w = seq.vert i
              · subst hwv
                change factorMin θ₀ {r, seq.vert i} + δ ≤
                  θk {r, seq.vert i} (mkPair hw.symm s b) +
                    reparamDelta D' (tripletMove s A L δ) {r, seq.vert i} (mkPair hw.symm s b)
                rw [reparamDelta_tripletMove_rv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                split_ifs <;> linarith
              · have hneT : ({r, w} : Finset V) ≠ {r, seq.cause i, seq.vert i} := by
                  intro h
                  have hc := congrArg Finset.card h
                  rw [Finset.card_pair hw.symm,
                    Finset.card_insert_of_notMem (by simp [Ne.symm hu_r, Ne.symm hv_ne]),
                    Finset.card_pair huv_ne] at hc
                  omega
                have hne1 : ({r, w} : Finset V) ≠ {seq.cause i, seq.vert i} := by
                  intro h
                  have hmem : r ∈ ({seq.cause i, seq.vert i} : Finset V) := h ▸ (by simp)
                  simp [Ne.symm hu_r, Ne.symm hv_ne] at hmem
                have hne2 : ({r, w} : Finset V) ≠ {r, seq.cause i} := by
                  intro h
                  have hmem : w ∈ ({r, seq.cause i} : Finset V) := h ▸ (by simp)
                  simp [hw, hwu] at hmem
                have hne3 : ({r, w} : Finset V) ≠ {r, seq.vert i} := by
                  intro h
                  have hmem : w ∈ ({r, seq.vert i} : Finset V) := h ▸ (by simp)
                  simp [hw, hwv] at hmem
                change factorMin θ₀ {r, w} + δ ≤
                  θk {r, w} (mkPair hw.symm s b) +
                    reparamDelta D' (tripletMove s A L δ) {r, w} (mkPair hw.symm s b)
                rw [reparamDelta_tripletMove_other he1 he2 he3 s A L δ hneT hne1 hne2 hne3,
                  add_zero]
                linarith
          rcases hb with hnot | ⟨j, hj, hjeq⟩
          · exact hΔ_ge (hdel_k w hw hrw b (Or.inl hnot))
          · by_cases hjk : j.1 < k
            · exact hΔ_ge (hdel_k w hw hrw b (Or.inr ⟨j, hjk, hjeq⟩))
            · have hji : j = i := Fin.ext (by dsimp [i]; omega)
              subst hji
              have hvw : seq.vert i = w := congrArg Sigma.fst hjeq
              cases hvw
              have hab : seq.label i = b := eq_of_heq (Sigma.mk.inj_iff.mp hjeq).2
              cases hab
              change factorMin θ₀ {r, seq.vert i} + δ ≤
                θk {r, seq.vert i} (mkPair hv_ne.symm s (seq.label i)) +
                  reparamDelta D' (tripletMove s A L δ) {r, seq.vert i}
                    (mkPair hv_ne.symm s (seq.label i))
              rw [reparamDelta_tripletMove_rv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
              simp only [L, Set.mem_singleton_iff, and_self, ↓reduceIte]
              have hge := (hmin_k {r, seq.vert i} hrvF).trans
                (factorMin_le θk {r, seq.vert i} (mkPair hv_ne.symm s (seq.label i)))
              linarith
        · intro u' v' hadj' a' b' hab'
          rw [hrep]
          have hprev := hinact_k hadj' a' b' hab'
          have hΔ_ge : -δ ≤ reparamDelta D' (tripletMove s A L δ) {u', v'}
              (mkPair hadj'.ne a' b') := by
            by_cases h1 : ({u', v'} : Finset V) = {seq.cause i, seq.vert i}
            · have hcases : (u' = seq.cause i ∧ v' = seq.vert i) ∨
                  (u' = seq.vert i ∧ v' = seq.cause i) := by
                have hu' : u' ∈ ({seq.cause i, seq.vert i} : Finset V) := h1 ▸ (by simp)
                have hv' : v' ∈ ({seq.cause i, seq.vert i} : Finset V) := h1 ▸ (by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
                rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
                · exact (hadj'.ne rfl).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hadj'.ne rfl).elim
              rcases hcases with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩
              · subst h1u h1v
                rw [reparamDelta_tripletMove_uv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                split_ifs <;> linarith
              · subst h1u h1v
                rw [reparamDelta_pair_comm D' (tripletMove s A L δ) hadj'.ne a' b',
                  reparamDelta_tripletMove_uv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                split_ifs <;> linarith
            · by_cases h2 : ({u', v'} : Finset V) = {r, seq.cause i}
              · have hcases : (u' = r ∧ v' = seq.cause i) ∨ (u' = seq.cause i ∧ v' = r) := by
                  have hu' : u' ∈ ({r, seq.cause i} : Finset V) := h2 ▸ (by simp)
                  have hv' : v' ∈ ({r, seq.cause i} : Finset V) := h2 ▸ (by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
                  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
                  · exact (hadj'.ne rfl).elim
                  · exact Or.inl ⟨rfl, rfl⟩
                  · exact Or.inr ⟨rfl, rfl⟩
                  · exact (hadj'.ne rfl).elim
                rcases hcases with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩
                · subst h2u h2v
                  rw [reparamDelta_tripletMove_ru (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                  split_ifs <;> linarith
                · subst h2u h2v
                  rw [reparamDelta_pair_comm D' (tripletMove s A L δ) hadj'.ne a' b',
                    reparamDelta_tripletMove_ru (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                  split_ifs <;> linarith
              · by_cases h3 : ({u', v'} : Finset V) = {r, seq.vert i}
                · have hcases : (u' = r ∧ v' = seq.vert i) ∨ (u' = seq.vert i ∧ v' = r) := by
                    have hu' : u' ∈ ({r, seq.vert i} : Finset V) := h3 ▸ (by simp)
                    have hv' : v' ∈ ({r, seq.vert i} : Finset V) := h3 ▸ (by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
                    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
                    · exact (hadj'.ne rfl).elim
                    · exact Or.inl ⟨rfl, rfl⟩
                    · exact Or.inr ⟨rfl, rfl⟩
                    · exact (hadj'.ne rfl).elim
                  rcases hcases with ⟨h3u, h3v⟩ | ⟨h3u, h3v⟩
                  · subst h3u h3v
                    rw [reparamDelta_tripletMove_rv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne
                      he1 he2 he3]
                    split_ifs <;> linarith
                  · subst h3u h3v
                    rw [reparamDelta_pair_comm D' (tripletMove s A L δ) hadj'.ne a' b',
                      reparamDelta_tripletMove_rv (Ne.symm hu_r) (Ne.symm hv_ne) huv_ne he1 he2 he3]
                    split_ifs <;> linarith
                · have hTne : ({u', v'} : Finset V) ≠ {r, seq.cause i, seq.vert i} := by
                    intro h
                    have hc := congrArg Finset.card h
                    rw [Finset.card_pair hadj'.ne,
                      Finset.card_insert_of_notMem (by simp [Ne.symm hu_r, Ne.symm hv_ne]),
                      Finset.card_pair huv_ne] at hc
                    omega
                  rw [reparamDelta_tripletMove_other he1 he2 he3 s A L δ hTne h1 h2 h3]
                  linarith
          change factorMin θ₀ {u', v'} + δ ≤
            θk {u', v'} (mkPair hadj'.ne a' b') +
              reparamDelta D' (tripletMove s A L δ) {u', v'} (mkPair hadj'.ne a' b')
          rw [pairCost_eq_cost] at hprev
          linarith
  obtain ⟨lam, hmin_last, hroot_last, hdel_last, hinact_last⟩ := hind (seq.len - 1) le_rfl
  let θlast := reparam D' θ₀ lam
  let uK := seq.cause seq.lastIdx
  have huK_ne : uK ≠ r := seq.last_cause_ne
  have hruK_mem : {r, uK} ∈ D'.factors := last_pair_mem_extendedFactors hFG seq
  have hedge_last : ({r, uK}, {r}) ∈ D'.edges :=
    hasse_pair_singleton huK_ne.symm hruK_mem (hSing r)
  let δlast : ℝ := (2 : ℝ)⁻¹ ^ (seq.len - 1) * ε
  have hδlast_eq : δlast = (2 : ℝ)⁻¹ ^ (seq.len - 1) * ε := rfl
  have hδlast_pos : 0 < δlast := by positivity
  let fLast : LocalLabeling X {r} → ℝ := fun x ↦ if evalSingleton x = s then δlast else 0
  let lamLast := elemMessage {r, uK} {r} fLast
  refine ⟨lam + lamLast, ?_, ?_, ?_⟩
  · intro α hα
    rw [(reparam_reparam D' θ₀ lam lamLast).symm, le_factorMin_iff]
    intro x
    have hΔ := reparamDelta_elemMessage D' hedge_last fLast α x
    by_cases hαr : α = {r}
    · subst hαr
      have hne : ({r} : Finset V) ≠ {r, uK} := (D'.edges_valid _ hedge_last).2.2.ne
      change factorMin θ₀ {r} ≤ θlast {r} x + reparamDelta D' (elemMessage {r, uK} {r} fLast) {r} x
      simp only [hΔ, ↓reduceDIte, hne, fLast, sub_zero]
      have hge := (hmin_last {r} hα).trans (factorMin_le θlast {r} x)
      split_ifs <;> linarith
    · by_cases hαp : α = {r, uK}
      · subst hαp
        have hx_eq : mkPair huK_ne.symm (evalPairLeft x) (evalPairRight x) = x :=
          mkPair_evalPair huK_ne.symm x
        rw [← hx_eq]
        change factorMin θ₀ {r, uK} ≤
          θlast {r, uK} (mkPair huK_ne.symm (evalPairLeft x) (evalPairRight x)) +
            reparamDelta D' (elemMessage {r, uK} {r} fLast) {r, uK}
              (mkPair huK_ne.symm (evalPairLeft x) (evalPairRight x))
        rw [reparamDelta_elemMessage D' hedge_last fLast]
        simp only [hαr, ↓reduceDIte, zero_sub, fLast, evalSingleton_eq, restrictSub_apply,
          mkPair_apply_left]
        split_ifs with hxs
        · rw [hxs]
          set b := evalPairRight x
          have hge_b : factorMin θ₀ {r, uK} + δlast ≤ pairCost θlast huK_ne.symm s b := by
            by_cases hbu : b ∈ unaryDomain (cspEps (graphFactors G) θ ε) uK
            · rcases seq.justified_last with ⟨hadj, hdir⟩ | ⟨_, hemp⟩
              · by_cases hact : (b, s) ∈ pairDomain (cspEps (graphFactors G) θ ε) hadj.ne
                · obtain ⟨j, hj, hjeq⟩ := hdir b hbu hact
                  exact hdel_last uK huK_ne hruK_mem b (Or.inr ⟨j, by omega, hjeq⟩)
                · have hcost := hinact_last hadj b s hact
                  have hcomm := pairCost_comm θlast hadj.ne b s
                  have hmcomm : factorMin θ₀ {seq.cause seq.lastIdx, r} =
                      factorMin θ₀ {r, seq.cause seq.lastIdx} := by
                    rw [Finset.pair_comm]
                  dsimp only [ACDeletionSeq.lastIdx] at hmcomm
                  rw [hcomm, hmcomm] at hcost
                  exact hcost
              · obtain ⟨j, hj, hjeq⟩ := hemp b hbu
                exact hdel_last uK huK_ne hruK_mem b (Or.inr ⟨j, by omega, hjeq⟩)
            · exact hdel_last uK huK_ne hruK_mem b (Or.inl hbu)
          rw [pairCost_eq_cost] at hge_b
          linarith
        · have hge := (hmin_last {r, uK} hα).trans
            (factorMin_le θlast {r, uK} (mkPair huK_ne.symm (evalPairLeft x) (evalPairRight x)))
          linarith
      · change factorMin θ₀ α ≤ θlast α x + reparamDelta D' (elemMessage {r, uK} {r} fLast) α x
        simp only [hΔ, hαr, hαp, ↓reduceDIte, sub_self, add_zero]
        exact (hmin_last α hα).trans (factorMin_le θlast α x)
  · intro x hxs
    rw [(reparam_reparam D' θ₀ lam lamLast).symm]
    have hΔ := reparamDelta_elemMessage D' hedge_last fLast {r} (mkSingleton r x)
    have hne : ({r} : Finset V) ≠ {r, uK} := (D'.edges_valid _ hedge_last).2.2.ne
    change θlast {r} (mkSingleton r x) +
      reparamDelta D' (elemMessage {r, uK} {r} fLast) {r} (mkSingleton r x) = unaryCost θ r x
    simp only [hΔ, ↓reduceDIte, hne, fLast, evalSingleton_mkSingleton, hxs, ↓reduceIte,
      sub_zero, add_zero]
    exact hroot_last x
  · rw [(reparam_reparam D' θ₀ lam lamLast).symm]
    have hΔ := reparamDelta_elemMessage D' hedge_last fLast {r} (mkSingleton r s)
    have hne : ({r} : Finset V) ≠ {r, uK} := (D'.edges_valid _ hedge_last).2.2.ne
    change unaryCost θ r s + (2 : ℝ)⁻¹ ^ (seq.len - 1) * ε ≤
      θlast {r} (mkSingleton r s) +
        reparamDelta D' (elemMessage {r, uK} {r} fLast) {r} (mkSingleton r s)
    simp only [hΔ, ↓reduceDIte, hne, fLast, evalSingleton_mkSingleton, ↓reduceIte, sub_zero]
    have hroot_s : θlast {r} (mkSingleton r s) = unaryCost θ r s := hroot_last s
    linarith

/-- Theorem 3 (`th_strict_tightening`, `main.tex:394-397`): there exists a reparameterization `θ̄`
of `θ` on `ℱ'` such that `min_{x_α} θ̄_α(x_α) ≥ min_{x_α} θ_α(x_α)` for all `α ∈ ℱ'` and
`θ̄_r(s) > θ_r(s)`. -/
theorem th_strict_tightening {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 < ε) {r : V} {s : X r}
    (seq : ACDeletionSeq G θ ε r s) :
    ∃ lam : MessageVec X,
      let θ₀ := extendCost F θ
      let D' := extendedDAG F hF seq
      let θbar := reparam D' θ₀ lam
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      unaryCost θ r s < unaryCost θbar r s := by
  obtain ⟨lam, hmin, _, hge⟩ := th_strict_tightening_exact hF hFG hε seq
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (seq.len - 1) * ε := by positivity
  exact ⟨lam, hmin, by linarith⟩

end ACDeletionAndTheorem3

end Papers.arxiv_2605_13392

end
