module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yamaguchi and Shoji Yokura,
"The group of homotopy self-equivalences is a Lax functor", arXiv:2605.30835 (v1),
https://arxiv.org/abs/2605.30835. Original paper copyright (c) 2026 Toshihiro Yamaguchi and
Shoji Yokura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.CategoryTheory.Bicategory.Functor.Lax
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Strict 2-Categories of Group and Topological Correspondences

This module formalizes group correspondences, topological correspondences, their fiber-duct
composition, and the associated strict 2-categories and graph functors for `arXiv:2605.30835v1`.

Given groups $G$ and $F$, a correspondence from $G$ to $F$ is a subgroup $S \le G \times F$
equipped with the restricted factor projections $p_1 : S \to G$ and $p_2 : S \to F$. Two
correspondences $S \le G \times F$ and $S' \le F \times K$ compose via the fiber-duct subgroup
$$S' \mathbin{\copyright} S = \{(g, k) \in G \times K \mid
  \exists f \in F,\ (g, f) \in S \wedge (f, k) \in S'\} \le G \times K,$$
which coincides with the outer-projection image of the subgroup fiber product $S \times_F S'$.
Ordering parallel correspondences by subgroup inclusion equips the wrapper `GroupCorrCat` on
`GrpCat` with a locally posetal strict bicategory structure (`Bicategory.Strict`), into which
`GrpCat` embeds strictly via subgroup graphs.

On topological spaces, a correspondence from $X$ to $Y$ is a subset $S \subseteq X \times Y$
representing the subspace $\uparrow S$ with continuous restricted projections to $X$ and $Y$.
Fiber-duct composition and subset inclusion equip `TopCorrCat` with a strict bicategory structure
and a strict graph functor from `TopCat`. Restricting 1-morphisms to topological graph
correspondences yields the locally discrete strict sub-bicategory `TopGraphCorrCat`.

## Main declarations

- `corrFst`, `corrSnd`, `corrTranspose`: factor projection homomorphisms and transpose of a group
  correspondence $S \le G \times F$.
- `fiberDuct`, `fiberDuct_assoc`, `diagonal_fiberDuct`, `fiberDuct_diagonal`, `fiberDuct_mono`,
  `corrTranspose_fiberDuct`: fiber-duct composition $S' \mathbin{\copyright} S$ of group
  correspondences and its monoidal, monotonicity, and transpose laws.
- `id_graph`, `graph_fiberDuct_graph`, `graph_le_graph_iff`, `graph_corrTranspose`: identity,
  composition, injectivity, and transpose laws for graph correspondences of group homomorphisms
  and isomorphisms.
- `corrFiberProd`, `corrOuterProj`, `map_corrOuterProj_corrFiberProd`, `top_fiberDuct_top`,
  `topCorrFiberProdTopMulEquiv`, `diagonalCorrFiberProdMulEquiv`,
  `corrFiberProdOfSubsingletonMulEquiv`: comparison between subgroup fiber product $S \times_F S'$
  and fiber-duct composition.
- `GroupCorrCat`, `groupGraphFunctor`, `groupGraphLaxFunctor`: strict 2-category of group
  correspondences and graph functors from `GrpCat`.
- `TopCorr.fstMap`, `TopCorr.sndMap`, `TopCorr.fiberDuct`, `TopCorr.transpose`, `TopCorr.graph`,
  `TopCorr.graph_fiberDuct_graph`, `TopCorr.graph_subset_graph_iff`, `TopCorr.graphFstHomeomorph`:
  topological correspondences, graph correspondences, and the first projection homeomorphism
  $\Gamma_f \simeq_{\mathrm{top}} X$.
- `TopCorrCat`, `topGraphFunctor`, `topGraphLaxFunctor`: strict 2-category of topological
  correspondences and strict graph functor from `TopCat`.
- `TopGraphCorrCat`, `TopGraphCorrCat.eq_of_twoHom`, `topToGraphCorrFunctor`,
  `topToGraphCorrLaxFunctor`, `topGraphCorrInclLaxFunctor`: strict 2-category of topological graph
  correspondences and its comparison lax functors.

## Source correspondence

Anchored to `YamaYokuLaX.20260529.tex` (`arXiv:2605.30835v1`):

- Section 4, Definition 4.1, Eq. (4.2), and Remark 4.3(1): `corrFst`, `corrSnd`, `corrTranspose`,
  `id_graph`, `graph_fiberDuct_graph`.
- Section 4, Lemma 4.4 and Eq. (4.5): `fiberDuct`, `mem_fiberDuct_iff`.
- Section 4, Remark 4.6 and Section 5, Remark 5.13: `corrFiberProd`, `corrOuterProj`,
  `map_corrOuterProj_corrFiberProd`, `topCorrFiberProdTopMulEquiv`,
  `diagonalCorrFiberProdMulEquiv`.
- Section 4, Theorem 4.7: `GroupCorrCat`, `GroupCorrCat.instBicategory`, `GroupCorrCat.instStrict`,
  `fiberDuct_assoc`, `diagonal_fiberDuct`, `fiberDuct_diagonal`, `fiberDuct_mono`.
- Section 4, Proposition 4.9: `TopCorr.graph_fiberDuct_graph`, `TopCorrCat`, `topGraphFunctor`,
  `topGraphLaxFunctor`.
- Section 4, Theorem 4.10 and Eq. (4.11) infrastructure: `TopCorr.graphFstHomeomorph`,
  `TopCorr.sndMap_comp_graphFstHomeomorph_symm`, `TopCorr.comp_fstMap_graph`.
- Section 4, Corollary 4.12 carrier: `TopGraphCorrCat`, `TopGraphCorrCat.eq_of_twoHom`,
  `topToGraphCorrFunctor`, `topToGraphCorrLaxFunctor`, `topGraphCorrInclLaxFunctor`.
- Section 4, Corollary 4.14 graph functor: `groupGraphFunctor`, `groupGraphLaxFunctor`.
-/

public section

universe u₀ u₁ u₂ u₃ u

namespace Papers.arxiv_2605_30835

open CategoryTheory

/-! ### Group correspondences and fiber-duct composition -/

section ProjectionsAndTranspose

variable {G : Type u₁} {F : Type u₂} [Group G] [Group F]

/-- The first factor projection $p_1 : S \to G$ of a group correspondence $S \le G \times F$. -/
@[expose]
def corrFst (S : Subgroup (G × F)) : S →* G :=
  (MonoidHom.fst G F).comp S.subtype

@[simp, grind =]
theorem corrFst_apply (S : Subgroup (G × F)) (x : S) : corrFst S x = x.1.1 := rfl

/-- The second factor projection $p_2 : S \to F$ of a group correspondence $S \le G \times F$. -/
@[expose]
def corrSnd (S : Subgroup (G × F)) : S →* F :=
  (MonoidHom.snd G F).comp S.subtype

@[simp, grind =]
theorem corrSnd_apply (S : Subgroup (G × F)) (x : S) : corrSnd S x = x.1.2 := rfl

/-- The transpose $S^t \le F \times G$ of a group correspondence $S \le G \times F$, obtained as
the preimage under factor swapping $F \times G \simeq^* G \times F$. -/
@[expose]
def corrTranspose (S : Subgroup (G × F)) : Subgroup (F × G) :=
  S.comap (MulEquiv.prodComm (M := F) (N := G)).toMonoidHom

@[simp, grind =]
theorem mem_corrTranspose_iff {S : Subgroup (G × F)} {p : F × G} :
    p ∈ corrTranspose S ↔ p.swap ∈ S := Iff.rfl

@[simp]
theorem corrTranspose_corrTranspose (S : Subgroup (G × F)) :
    corrTranspose (corrTranspose S) = S := by
  ext ⟨g, f⟩
  rfl

/-- Taking the transpose of group correspondences is monotone with respect to subgroup inclusion. -/
theorem corrTranspose_mono {S₁ S₂ : Subgroup (G × F)} (h : S₁ ≤ S₂) :
    corrTranspose S₁ ≤ corrTranspose S₂ := Subgroup.comap_mono h

end ProjectionsAndTranspose

@[simp]
theorem diagonal_corrTranspose (G : Type u₁) [Group G] :
    corrTranspose (Subgroup.diagonal G) = Subgroup.diagonal G := by
  ext ⟨g₁, g₂⟩
  simp [eq_comm]

section FiberDuct

variable {E : Type u₀} {G : Type u₁} {F : Type u₂} {K : Type u₃}
variable [Group E] [Group G] [Group F] [Group K]

/-- The fiber-duct composition $S' \mathbin{\copyright} S \le G \times K$ of group correspondences
$S \le G \times F$ and $S' \le F \times K$, consisting of all pairs $(g, k) \in G \times K$ for
which there exists $f \in F$ with $(g, f) \in S$ and $(f, k) \in S'$. -/
@[expose]
def fiberDuct (S' : Subgroup (F × K)) (S : Subgroup (G × F)) : Subgroup (G × K) where
  carrier := {p : G × K | ∃ f : F, (p.1, f) ∈ S ∧ (f, p.2) ∈ S'}
  one_mem' := ⟨1, S.one_mem, S'.one_mem⟩
  mul_mem' := by
    rintro ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ ⟨f₁, hf₁, hf₁'⟩ ⟨f₂, hf₂, hf₂'⟩
    exact ⟨f₁ * f₂, S.mul_mem hf₁ hf₂, S'.mul_mem hf₁' hf₂'⟩
  inv_mem' := by
    rintro ⟨g, k⟩ ⟨f, hf, hf'⟩
    exact ⟨f⁻¹, S.inv_mem hf, S'.inv_mem hf'⟩

@[simp, grind =]
theorem mem_fiberDuct_iff {S' : Subgroup (F × K)} {S : Subgroup (G × F)} {p : G × K} :
    p ∈ fiberDuct S' S ↔ ∃ f : F, (p.1, f) ∈ S ∧ (f, p.2) ∈ S' :=
  Iff.rfl

/-- Fiber-duct composition of group correspondences is strictly associative:
$S_3 \mathbin{\copyright} (S_2 \mathbin{\copyright} S_1) =
(S_3 \mathbin{\copyright} S_2) \mathbin{\copyright} S_1$. -/
theorem fiberDuct_assoc (S₃ : Subgroup (F × K)) (S₂ : Subgroup (G × F)) (S₁ : Subgroup (E × G)) :
    fiberDuct S₃ (fiberDuct S₂ S₁) = fiberDuct (fiberDuct S₃ S₂) S₁ := by
  ext ⟨e, k⟩
  simp only [mem_fiberDuct_iff]
  constructor
  · rintro ⟨f, ⟨g, hg₁, hg₂⟩, hf₃⟩
    exact ⟨g, hg₁, f, hg₂, hf₃⟩
  · rintro ⟨g, hg₁, f, hg₂, hf₃⟩
    exact ⟨f, ⟨g, hg₁, hg₂⟩, hf₃⟩

/-- The diagonal subgroup $\Delta(F)$ is a left identity for fiber-duct composition. -/
@[simp]
theorem diagonal_fiberDuct (S : Subgroup (G × F)) :
    fiberDuct (Subgroup.diagonal F) S = S := by
  ext ⟨g, f⟩
  simp

/-- The diagonal subgroup $\Delta(G)$ is a right identity for fiber-duct composition. -/
@[simp]
theorem fiberDuct_diagonal (S : Subgroup (G × F)) :
    fiberDuct S (Subgroup.diagonal G) = S := by
  ext ⟨g, f⟩
  simp

/-- Fiber-duct composition is monotone in both arguments with respect to subgroup inclusion. -/
theorem fiberDuct_mono {S₁ S₂ : Subgroup (G × F)} {S'₁ S'₂ : Subgroup (F × K)}
    (h₁ : S₁ ≤ S₂) (h₂ : S'₁ ≤ S'₂) :
    fiberDuct S'₁ S₁ ≤ fiberDuct S'₂ S₂ := by
  rintro ⟨g, k⟩ ⟨f, hf, hf'⟩
  exact ⟨f, h₁ hf, h₂ hf'⟩

/-- Transposition reverses the order of fiber-duct composition:
$(S' \mathbin{\copyright} S)^t = S^t \mathbin{\copyright} (S')^t$. -/
@[simp]
theorem corrTranspose_fiberDuct (S' : Subgroup (F × K)) (S : Subgroup (G × F)) :
    corrTranspose (fiberDuct S' S) = fiberDuct (corrTranspose S) (corrTranspose S') := by
  ext ⟨k, g⟩
  simp [and_comm]

/-- The fiber-duct of the two full group correspondences $G \times F$ and $F \times K$ is the full
group correspondence $G \times K$. -/
@[simp]
theorem top_fiberDuct_top :
    fiberDuct (⊤ : Subgroup (F × K)) (⊤ : Subgroup (G × F)) = ⊤ := by
  ext ⟨g, k⟩
  simp

end FiberDuct

section FiberProductComparison

variable {G : Type u₁} {F : Type u₂} {K : Type u₃} [Group G] [Group F] [Group K]

/-- The subgroup fiber product $S \times_F S' \le (G \times F) \times (F \times K)$ of two group
correspondences $S \le G \times F$ and $S' \le F \times K$, consisting of pairs $((g, f), (f', k))$
with $(g, f) \in S$, $(f', k) \in S'$, and $f = f'$. -/
@[expose]
def corrFiberProd (S : Subgroup (G × F)) (S' : Subgroup (F × K)) :
    Subgroup ((G × F) × (F × K)) where
  carrier := {q | q.1 ∈ S ∧ q.2 ∈ S' ∧ q.1.2 = q.2.1}
  one_mem' := ⟨S.one_mem, S'.one_mem, rfl⟩
  mul_mem' h₁ h₂ :=
    ⟨S.mul_mem h₁.1 h₂.1, S'.mul_mem h₁.2.1 h₂.2.1, congrArg₂ (· * ·) h₁.2.2 h₂.2.2⟩
  inv_mem' h := ⟨S.inv_mem h.1, S'.inv_mem h.2.1, congrArg Inv.inv h.2.2⟩

@[simp, grind =]
theorem mem_corrFiberProd_iff {S : Subgroup (G × F)} {S' : Subgroup (F × K)}
    {q : (G × F) × (F × K)} :
    q ∈ corrFiberProd S S' ↔ q.1 ∈ S ∧ q.2 ∈ S' ∧ q.1.2 = q.2.1 :=
  Iff.rfl

/-- The outer projection group homomorphism $p_1 \times p_4 : (G \times F) \times (F \times K)
\to G \times K$ sending $((g, f), (f', k))$ to $(g, k)$. -/
@[expose]
def corrOuterProj : ((G × F) × (F × K)) →* G × K where
  toFun q := (q.1.1, q.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem corrOuterProj_apply (q : (G × F) × (F × K)) :
    corrOuterProj q = (q.1.1, q.2.2) :=
  rfl

/-- The image of the subgroup fiber product $S \times_F S'$ under the outer projection
$p_1 \times p_4$ is the fiber-duct subgroup $S' \mathbin{\copyright} S$. -/
theorem map_corrOuterProj_corrFiberProd (S : Subgroup (G × F)) (S' : Subgroup (F × K)) :
    (corrFiberProd S S').map corrOuterProj = fiberDuct S' S := by
  ext ⟨g, k⟩
  simp only [Subgroup.mem_map, mem_corrFiberProd_iff, corrOuterProj_apply, mem_fiberDuct_iff]
  constructor
  · rintro ⟨⟨⟨g', f⟩, ⟨f', k'⟩⟩, ⟨hS, hS', hf⟩, hproj⟩
    dsimp only at hS hS' hf hproj
    cases hproj
    exact ⟨f, hS, hf ▸ hS'⟩
  · rintro ⟨f, hS, hS'⟩
    exact ⟨((g, f), (f, k)), ⟨hS, hS', rfl⟩, rfl⟩

end FiberProductComparison

section ExplicitFiberProductEquivs

/-- The fiber product $(G \times F) \times_F (F \times K)$ of the full correspondences is
canonically isomorphic to $G \times F \times K$ rather than to a subgroup of $G \times K$. -/
@[expose]
def topCorrFiberProdTopMulEquiv (G : Type u₁) (F : Type u₂) (K : Type u₃)
    [Group G] [Group F] [Group K] :
    ↥(corrFiberProd (⊤ : Subgroup (G × F)) (⊤ : Subgroup (F × K))) ≃* G × F × K where
  toFun q := (q.1.1.1, q.1.1.2, q.1.2.2)
  invFun t := ⟨((t.1, t.2.1), (t.2.1, t.2.2)), ⟨trivial, trivial, rfl⟩⟩
  left_inv q := by
    rcases q with ⟨⟨⟨g, f₁⟩, ⟨f₂, k⟩⟩, -, -, hEq⟩
    dsimp only at hEq
    subst hEq
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem topCorrFiberProdTopMulEquiv_apply {G : Type u₁} {F : Type u₂} {K : Type u₃}
    [Group G] [Group F] [Group K]
    (q : ↥(corrFiberProd (⊤ : Subgroup (G × F)) (⊤ : Subgroup (F × K)))) :
    topCorrFiberProdTopMulEquiv G F K q = (q.1.1.1, q.1.1.2, q.1.2.2) :=
  rfl

@[simp]
theorem coe_topCorrFiberProdTopMulEquiv_symm_apply {G : Type u₁} {F : Type u₂} {K : Type u₃}
    [Group G] [Group F] [Group K] (t : G × F × K) :
    ((topCorrFiberProdTopMulEquiv G F K).symm t : (G × F) × (F × K)) =
      ((t.1, t.2.1), (t.2.1, t.2.2)) :=
  rfl

/-- For the diagonal correspondence $\Delta(G) \le G \times G$, the subgroup fiber product
$\Delta(G) \times_G \Delta(G)$ is canonically isomorphic to the fiber-duct
$\Delta(G) \mathbin{\copyright} \Delta(G) = \Delta(G)$ via `corrOuterProj`. -/
@[expose]
def diagonalCorrFiberProdMulEquiv (G : Type u₁) [Group G] :
    ↥(corrFiberProd (Subgroup.diagonal G) (Subgroup.diagonal G)) ≃* ↥(Subgroup.diagonal G) where
  toFun q := ⟨(q.1.1.1, q.1.2.2), q.2.1.trans (q.2.2.2.trans q.2.2.1)⟩
  invFun d := ⟨((d.1.1, d.1.1), (d.1.1, d.1.2)), ⟨rfl, d.2, rfl⟩⟩
  left_inv q := by
    ext : 1
    rcases q with ⟨⟨⟨g₁, g₂⟩, ⟨g₃, g₄⟩⟩, hg₁₂, hg₃₄, hg₂₃⟩
    rw [Subgroup.mem_diagonal] at hg₁₂ hg₃₄
    dsimp only at hg₁₂ hg₃₄ hg₂₃ ⊢
    rw [hg₁₂, hg₂₃, hg₃₄]
  right_inv d := Subtype.ext (Prod.ext rfl rfl)
  map_mul' _ _ := rfl

@[simp]
theorem coe_diagonalCorrFiberProdMulEquiv_apply {G : Type u₁} [Group G]
    (q : ↥(corrFiberProd (Subgroup.diagonal G) (Subgroup.diagonal G))) :
    (diagonalCorrFiberProdMulEquiv G q : G × G) = corrOuterProj q.1 :=
  rfl

@[simp]
theorem coe_diagonalCorrFiberProdMulEquiv_symm_apply {G : Type u₁} [Group G]
    (d : ↥(Subgroup.diagonal G)) :
    ((diagonalCorrFiberProdMulEquiv G).symm d : (G × G) × (G × G)) =
      ((d.1.1, d.1.1), (d.1.1, d.1.2)) :=
  rfl

/-- When the middle group $F$ is a subsingleton, the outer projection restricts to a group
isomorphism from the subgroup fiber product $S \times_F S'$ onto the fiber-duct
$S' \mathbin{\copyright} S$. -/
@[expose]
def corrFiberProdOfSubsingletonMulEquiv {G : Type u₁} {F : Type u₂} {K : Type u₃}
    [Group G] [Group F] [Group K] [Subsingleton F]
    (S : Subgroup (G × F)) (S' : Subgroup (F × K)) :
    ↥(corrFiberProd S S') ≃* ↥(fiberDuct S' S) where
  toFun q := ⟨(q.1.1.1, q.1.2.2), ⟨q.1.1.2, q.2.1, q.2.2.2 ▸ q.2.2.1⟩⟩
  invFun p := ⟨((p.1.1, 1), (1, p.1.2)), by
    obtain ⟨f, hS, hS'⟩ := p.2
    rw [Subsingleton.elim f 1] at hS hS'
    exact ⟨hS, hS', rfl⟩⟩
  left_inv q := by
    ext : 1
    exact Prod.ext (Prod.ext rfl (Subsingleton.elim 1 q.1.1.2))
      (Prod.ext (Subsingleton.elim 1 q.1.2.1) rfl)
  right_inv p := Subtype.ext (Prod.ext rfl rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (by simp))

@[simp]
theorem coe_corrFiberProdOfSubsingletonMulEquiv_apply {G : Type u₁} {F : Type u₂} {K : Type u₃}
    [Group G] [Group F] [Group K] [Subsingleton F]
    (S : Subgroup (G × F)) (S' : Subgroup (F × K)) (q : ↥(corrFiberProd S S')) :
    (corrFiberProdOfSubsingletonMulEquiv S S' q : G × K) = corrOuterProj q.1 :=
  rfl

@[simp]
theorem coe_corrFiberProdOfSubsingletonMulEquiv_symm_apply
    {G : Type u₁} {F : Type u₂} {K : Type u₃} [Group G] [Group F] [Group K] [Subsingleton F]
    (S : Subgroup (G × F)) (S' : Subgroup (F × K)) (p : ↥(fiberDuct S' S)) :
    ((corrFiberProdOfSubsingletonMulEquiv S S').symm p : (G × F) × (F × K)) =
      ((p.1.1, 1), (1, p.1.2)) :=
  rfl

end ExplicitFiberProductEquivs

section GraphLaws

/-- The subgroup graph of the identity homomorphism on $G$ is the diagonal subgroup
$\Delta(G) \le G \times G$. -/
theorem id_graph (G : Type u₁) [Group G] :
    (MonoidHom.id G).graph = Subgroup.diagonal G := by
  ext ⟨g₁, g₂⟩
  rfl

section GraphComp

variable {G : Type u₁} {F : Type u₂} {K : Type u₃} [Group G] [Group F] [Group K]

/-- Fiber-duct composition of graph correspondences of group homomorphisms coincides with the graph
of their composite homomorphism: $\Gamma_\psi \mathbin{\copyright} \Gamma_\varphi =
\Gamma_{\psi \circ \varphi}$. -/
@[simp]
theorem graph_fiberDuct_graph (φ : G →* F) (ψ : F →* K) :
    fiberDuct ψ.graph φ.graph = (ψ.comp φ).graph := by
  ext ⟨g, k⟩
  simp [MonoidHom.mem_graph]

/-- Subgroup inclusion between graphs of group homomorphisms holds if and only if the homomorphisms
are equal. -/
theorem graph_le_graph_iff {φ ψ : G →* F} :
    φ.graph ≤ ψ.graph ↔ φ = ψ := by
  constructor
  · intro h
    ext g
    have hg : (g, φ g) ∈ ψ.graph := h (MonoidHom.mem_graph.mpr rfl)
    exact (MonoidHom.mem_graph.mp hg).symm
  · rintro rfl
    exact le_rfl

/-- The transpose of the graph correspondence of a group isomorphism $e : G \simeq^* F$ is the
graph correspondence of $e^{-1} : F \simeq^* G$. -/
theorem graph_corrTranspose (e : G ≃* F) :
    corrTranspose e.toMonoidHom.graph = e.symm.toMonoidHom.graph := by
  ext ⟨f, g⟩
  simp only [mem_corrTranspose_iff, Prod.swap_prod_mk, MonoidHom.mem_graph,
    MulEquiv.coe_toMonoidHom]
  exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩

end GraphComp

end GraphLaws

/-! ### Strict 2-category of correspondences of groups -/

open Bicategory

/-- Object wrapper for the strict 2-category $\mathrm{Corr}_{\mathscr{Gr}}$ of groups, group
correspondences $S \le G \times F$, and subgroup inclusions $S_1 \le S_2$. -/
@[ext]
structure GroupCorrCat : Type (u + 1) where
  /-- The underlying bundled group in `GrpCat`. -/
  as : GrpCat.{u}

namespace GroupCorrCat

@[simp]
theorem mk_as (G : GroupCorrCat.{u}) : ⟨G.as⟩ = G :=
  rfl

/-- `GroupCorrCat` is inhabited by the trivial group. -/
instance instInhabited : Inhabited GroupCorrCat.{u} :=
  ⟨⟨default⟩⟩

/-- 1-morphisms in `GroupCorrCat` from $G$ to $F$ are group correspondences
$S \le G.\mathrm{as} \times F.\mathrm{as}$, with diagonal identities and diagrammatic fiber-duct
composition $S \gg S' = S' \mathbin{\copyright} S$. -/
instance instCategoryStruct : CategoryStruct.{u} GroupCorrCat.{u} where
  Hom G F := Subgroup (G.as × F.as)
  id G := Subgroup.diagonal G.as
  comp S S' := fiberDuct S' S

@[simp]
theorem id_def (G : GroupCorrCat.{u}) :
    (𝟙 G : G ⟶ G) = Subgroup.diagonal G.as :=
  rfl

@[simp]
theorem comp_def {G F K : GroupCorrCat.{u}} (S : G ⟶ F) (S' : F ⟶ K) :
    (S ≫ S' : G ⟶ K) = fiberDuct S' S :=
  rfl

/-- The hom-type $G \longrightarrow F$ in `GroupCorrCat` inherits the complete-lattice order of
`Subgroup (G.as × F.as)`. -/
instance instCompleteLatticeHom (G F : GroupCorrCat.{u}) : CompleteLattice (G ⟶ F) :=
  inferInstanceAs (CompleteLattice (Subgroup (G.as × F.as)))

/-- The hom-type $G \longrightarrow F$ in `GroupCorrCat` inherits membership in
$G.\mathrm{as} \times F.\mathrm{as}$. -/
instance instSetLikeHom (G F : GroupCorrCat.{u}) : SetLike (G ⟶ F) (G.as × F.as) :=
  inferInstanceAs (SetLike (Subgroup (G.as × F.as)) (G.as × F.as))

/-- Each hom-poset $G \longrightarrow F$ in `GroupCorrCat` is a small poset-category whose
2-morphisms $S_1 \longrightarrow S_2$ witness subgroup inclusions $S_1 \le S_2$. -/
instance instHomSmallCategory (G F : GroupCorrCat.{u}) : SmallCategory (G ⟶ F) :=
  Preorder.smallCategory (Subgroup (G.as × F.as))

/-- Between any two parallel group correspondences $S_1, S_2 : G \longrightarrow F$, there is at
most one 2-morphism. -/
instance instSubsingletonTwoHom {G F : GroupCorrCat.{u}} (S₁ S₂ : G ⟶ F) :
    Subsingleton (S₁ ⟶ S₂) :=
  Preorder.subsingleton_hom S₁ S₂

/-- A 2-morphism $S_1 \longrightarrow S_2$ in `GroupCorrCat` exists if and only if $S_1 \le S_2$. -/
@[simp]
theorem nonempty_twoHom_iff {G F : GroupCorrCat.{u}} {S₁ S₂ : G ⟶ F} :
    Nonempty (S₁ ⟶ S₂) ↔ S₁ ≤ S₂ :=
  ⟨fun ⟨η⟩ ↦ leOfHom η, fun h ↦ ⟨homOfLE h⟩⟩

@[simp]
theorem homOfLE_twoHom {G F : GroupCorrCat.{u}} {S₁ S₂ : G ⟶ F} (η : S₁ ⟶ S₂) :
    homOfLE η.down.down = η :=
  rfl

/-- The bicategory structure on `GroupCorrCat`, with whiskering given by monotonicity of fiber-duct
composition and associators and unitors given by `eqToIso`. -/
instance instBicategory : Bicategory.{u, u} GroupCorrCat.{u} where
  whiskerLeft _ _ _ η := homOfLE (fiberDuct_mono le_rfl (leOfHom η))
  whiskerRight η _ := homOfLE (fiberDuct_mono (leOfHom η) le_rfl)
  associator S₁ S₂ S₃ := eqToIso (fiberDuct_assoc S₃ S₂ S₁)
  leftUnitor S := eqToIso (fiberDuct_diagonal S)
  rightUnitor S := eqToIso (diagonal_fiberDuct S)

/-- `GroupCorrCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict GroupCorrCat.{u} where
  id_comp S := fiberDuct_diagonal S
  comp_id S := diagonal_fiberDuct S
  assoc S₁ S₂ S₃ := fiberDuct_assoc S₃ S₂ S₁

end GroupCorrCat

/-- The strict graph functor $\Gamma : \mathscr{Gr} \to \mathrm{Corr}_{\mathscr{Gr}}$ sending a
group $G$ to $G$ and a group homomorphism $\varphi : G \to F$ to its graph subgroup
$\Gamma_\varphi \le G \times F$. -/
@[expose, simps]
def groupGraphFunctor : GrpCat.{u} ⥤ GroupCorrCat.{u} where
  obj G := ⟨G⟩
  map φ := φ.hom.graph
  map_id G := id_graph G
  map_comp φ ψ := (graph_fiberDuct_graph φ.hom ψ.hom).symm

/-- The graph functor $\Gamma$ from the locally discrete bicategory `LocallyDiscrete GrpCat` to the
strict 2-category `GroupCorrCat`, viewed as a lax functor. -/
@[expose, simps obj map map₂ mapId mapComp]
def groupGraphLaxFunctor : LocallyDiscrete GrpCat.{u} ⥤ᴸ GroupCorrCat.{u} where
  obj G := ⟨G.as⟩
  map φ := φ.as.hom.graph
  map₂ η := eqToHom (congrArg (fun ψ ↦ ψ.as.hom.graph) (LocallyDiscrete.eq_of_hom η))
  mapId G := eqToHom (id_graph G.as).symm
  mapComp φ ψ := eqToHom (graph_fiberDuct_graph φ.as.hom ψ.as.hom)

/-! ### Topological correspondences and graph homeomorphisms -/

namespace TopCorr

section FiberDuctAndTranspose

variable {X : Type u₁} {Y : Type u₂} {Z : Type u₃} {W : Type u₀}

/-- Fiber-duct composition $S' \mathbin{\copyright} S \subseteq X \times Z$ of correspondences
$S \subseteq X \times Y$ and $S' \subseteq Y \times Z$. -/
@[expose]
def fiberDuct (S' : Set (Y × Z)) (S : Set (X × Y)) : Set (X × Z) :=
  {p | ∃ y : Y, (p.1, y) ∈ S ∧ (y, p.2) ∈ S'}

@[simp, grind =]
theorem mem_fiberDuct_iff {S' : Set (Y × Z)} {S : Set (X × Y)} {p : X × Z} :
    p ∈ fiberDuct S' S ↔ ∃ y : Y, (p.1, y) ∈ S ∧ (y, p.2) ∈ S' := Iff.rfl

/-- The transpose $S^t \subseteq Y \times X$ of a correspondence $S \subseteq X \times Y$. -/
@[expose]
def transpose (S : Set (X × Y)) : Set (Y × X) := {p | p.swap ∈ S}

@[simp, grind =]
theorem mem_transpose_iff {S : Set (X × Y)} {p : Y × X} :
    p ∈ transpose S ↔ p.swap ∈ S := Iff.rfl

@[simp]
theorem transpose_transpose (S : Set (X × Y)) : transpose (transpose S) = S := by
  ext ⟨x, y⟩
  rfl

/-- Taking the transpose of correspondences is monotone under subset inclusion. -/
theorem transpose_mono {S₁ S₂ : Set (X × Y)} (h : S₁ ⊆ S₂) : transpose S₁ ⊆ transpose S₂ :=
  fun _ hp ↦ h hp

@[simp]
theorem transpose_fiberDuct (S' : Set (Y × Z)) (S : Set (X × Y)) :
    transpose (fiberDuct S' S) = fiberDuct (transpose S) (transpose S') := by
  ext ⟨z, x⟩
  simp [and_comm]

/-- Fiber-duct composition of correspondences is strictly associative. -/
theorem fiberDuct_assoc (S₃ : Set (Z × W)) (S₂ : Set (Y × Z)) (S₁ : Set (X × Y)) :
    fiberDuct S₃ (fiberDuct S₂ S₁) = fiberDuct (fiberDuct S₃ S₂) S₁ := by
  ext ⟨x, w⟩
  simp only [mem_fiberDuct_iff]
  constructor
  · rintro ⟨z, ⟨y, hy₁, hy₂⟩, hz₃⟩
    exact ⟨y, hy₁, z, hy₂, hz₃⟩
  · rintro ⟨y, hy₁, z, hy₂, hz₃⟩
    exact ⟨z, ⟨y, hy₁, hy₂⟩, hz₃⟩

/-- The diagonal $\Delta(Y) \subseteq Y \times Y$ is a left identity for fiber-duct composition. -/
@[simp]
theorem diagonal_fiberDuct (S : Set (X × Y)) : fiberDuct (Set.diagonal Y) S = S := by
  ext ⟨x, y⟩
  simp

/-- The diagonal $\Delta(X) \subseteq X \times X$ is a right identity for fiber-duct composition. -/
@[simp]
theorem fiberDuct_diagonal (S : Set (X × Y)) : fiberDuct S (Set.diagonal X) = S := by
  ext ⟨x, y⟩
  simp

/-- Fiber-duct composition is monotone in both arguments under subset inclusion. -/
theorem fiberDuct_mono {S₁ S₂ : Set (X × Y)} {S'₁ S'₂ : Set (Y × Z)}
    (h₁ : S₁ ⊆ S₂) (h₂ : S'₁ ⊆ S'₂) :
    fiberDuct S'₁ S₁ ⊆ fiberDuct S'₂ S₂ := by
  rintro ⟨x, z⟩ ⟨y, hy, hy'⟩
  exact ⟨y, h₁ hy, h₂ hy'⟩

end FiberDuctAndTranspose

section ContinuousProjectionsAndGraphs

variable {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The continuous first-factor projection $p_1 : \uparrow S \to X$ of a topological correspondence
$S \subseteq X \times Y$. -/
@[expose]
def fstMap (S : Set (X × Y)) : C(S, X) :=
  ⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩

@[simp, grind =]
theorem fstMap_apply (S : Set (X × Y)) (p : S) : fstMap S p = p.1.1 := rfl

/-- The continuous second-factor projection $p_2 : \uparrow S \to Y$ of a topological correspondence
$S \subseteq X \times Y$. -/
@[expose]
def sndMap (S : Set (X × Y)) : C(S, Y) :=
  ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩

@[simp, grind =]
theorem sndMap_apply (S : Set (X × Y)) (p : S) : sndMap S p = p.1.2 := rfl

/-- The graph correspondence $\Gamma_f = \{(x, y) \in X \times Y \mid y = f(x)\}$ of a continuous
map $f : C(X, Y)$. -/
@[expose]
def graph (f : C(X, Y)) : Set (X × Y) := {p | p.2 = f p.1}

@[simp, grind =]
theorem mem_graph_iff {f : C(X, Y)} {p : X × Y} : p ∈ graph f ↔ p.2 = f p.1 := Iff.rfl

/-- The graph correspondence of the identity continuous map on $X$ is the diagonal subset
$\Delta(X) \subseteq X \times X$. -/
@[simp]
theorem graph_id : graph (ContinuousMap.id X) = Set.diagonal X := by
  ext ⟨x₁, x₂⟩
  simp [eq_comm]

/-- Fiber-duct composition of topological graph correspondences equals the graph correspondence of
the composite continuous map: $\Gamma_g \mathbin{\copyright} \Gamma_f = \Gamma_{g \circ f}$. -/
@[simp]
theorem graph_fiberDuct_graph (f : C(X, Y)) (g : C(Y, Z)) :
    fiberDuct (graph g) (graph f) = graph (g.comp f) := by
  ext ⟨x, z⟩
  simp

/-- Inclusion between graph correspondences of continuous maps holds if and only if the continuous
maps are equal. -/
@[simp]
theorem graph_subset_graph_iff {f g : C(X, Y)} : graph f ⊆ graph g ↔ f = g := by
  constructor
  · intro h
    ext x
    have hx : (x, f x) ∈ graph g := h (mem_graph_iff.mpr rfl)
    exact hx
  · rintro rfl
    exact Set.Subset.rfl

/-- The homeomorphism $p_1 : \uparrow(\Gamma_f) \simeq_{\mathrm{top}} X$ given by the restricted
first projection on the graph of a continuous map $f : C(X, Y)$, with inverse $x \mapsto (x, f x)$.
-/
@[expose]
def graphFstHomeomorph (f : C(X, Y)) : ↥(graph f) ≃ₜ X where
  toFun p := p.1.1
  invFun x := ⟨(x, f x), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk f.continuous).subtype_mk fun _ ↦ rfl

@[simp]
theorem graphFstHomeomorph_apply (f : C(X, Y)) (p : ↥(graph f)) :
    graphFstHomeomorph f p = p.1.1 := rfl

@[simp]
theorem coe_graphFstHomeomorph_symm_apply (f : C(X, Y)) (x : X) :
    ((graphFstHomeomorph f).symm x : X × Y) = (x, f x) := rfl

@[simp]
theorem graphFstHomeomorph_toContinuousMap (f : C(X, Y)) :
    (graphFstHomeomorph f : C(↥(graph f), X)) = fstMap (graph f) := rfl

/-- Composing the restricted second projection $p_2 : \uparrow(\Gamma_f) \to Y$ with the inverse
of `TopCorr.graphFstHomeomorph` recovers $f : C(X, Y)$. -/
@[simp]
theorem sndMap_comp_graphFstHomeomorph_symm (f : C(X, Y)) :
    (sndMap (graph f)).comp ⟨(graphFstHomeomorph f).symm, (graphFstHomeomorph f).symm.continuous⟩ =
      f := by
  ext x
  rfl

/-- Composing $f : C(X, Y)$ with the restricted first projection $p_1 : \uparrow(\Gamma_f) \to X$
equals the restricted second projection $p_2 : \uparrow(\Gamma_f) \to Y$. -/
@[simp]
theorem comp_fstMap_graph (f : C(X, Y)) :
    f.comp (fstMap (graph f)) = sndMap (graph f) := by
  ext p
  exact p.2.symm

end ContinuousProjectionsAndGraphs

end TopCorr

/-! ### Strict 2-categories `TopCorrCat` and `TopGraphCorrCat` -/

/-- Object wrapper for the strict 2-category $\mathrm{Corr}_{\mathscr{Top}}$ of topological spaces,
topological correspondences $S \subseteq X \times Y$, and subset inclusions $S_1 \subseteq S_2$. -/
@[ext]
structure TopCorrCat : Type (u + 1) where
  /-- The underlying bundled topological space in `TopCat`. -/
  as : TopCat.{u}

namespace TopCorrCat

@[simp]
theorem mk_as (X : TopCorrCat.{u}) : ⟨X.as⟩ = X :=
  rfl

/-- `TopCorrCat` is inhabited by the discrete empty topological space. -/
instance instInhabited : Inhabited TopCorrCat.{u} :=
  ⟨⟨TopCat.discrete.obj PEmpty⟩⟩

/-- 1-morphisms in `TopCorrCat` from $X$ to $Y$ are subsets $S \subseteq X.\mathrm{as} \times
Y.\mathrm{as}$, with diagonal identities and diagrammatic fiber-duct composition
$S \gg S' = S' \mathbin{\copyright} S$. -/
instance instCategoryStruct : CategoryStruct.{u} TopCorrCat.{u} where
  Hom X Y := Set (X.as × Y.as)
  id X := Set.diagonal X.as
  comp S S' := TopCorr.fiberDuct S' S

@[simp]
theorem id_def (X : TopCorrCat.{u}) :
    (𝟙 X : X ⟶ X) = Set.diagonal X.as :=
  rfl

@[simp]
theorem comp_def {X Y Z : TopCorrCat.{u}} (S : X ⟶ Y) (S' : Y ⟶ Z) :
    (S ≫ S' : X ⟶ Z) = TopCorr.fiberDuct S' S :=
  rfl

/-- The hom-type $X \longrightarrow Y$ in `TopCorrCat` inherits the complete-lattice subset order
of `Set (X.as × Y.as)`. -/
instance instCompleteLatticeHom (X Y : TopCorrCat.{u}) : CompleteLattice (X ⟶ Y) :=
  inferInstanceAs (CompleteLattice (Set (X.as × Y.as)))

/-- Each hom-poset $X \longrightarrow Y$ in `TopCorrCat` is a small poset-category whose
2-morphisms $S_1 \longrightarrow S_2$ witness subset inclusions $S_1 \subseteq S_2$. -/
instance instHomSmallCategory (X Y : TopCorrCat.{u}) : SmallCategory (X ⟶ Y) :=
  Preorder.smallCategory (Set (X.as × Y.as))

/-- Between any two parallel topological correspondences $S_1, S_2 : X \longrightarrow Y$, there is
at most one 2-morphism. -/
instance instSubsingletonTwoHom {X Y : TopCorrCat.{u}} (S₁ S₂ : X ⟶ Y) :
    Subsingleton (S₁ ⟶ S₂) :=
  Preorder.subsingleton_hom S₁ S₂

/-- A 2-morphism $S_1 \longrightarrow S_2$ in `TopCorrCat` exists if and only if $S_1 \le S_2$. -/
@[simp]
theorem nonempty_twoHom_iff {X Y : TopCorrCat.{u}} {S₁ S₂ : X ⟶ Y} :
    Nonempty (S₁ ⟶ S₂) ↔ S₁ ≤ S₂ :=
  ⟨fun ⟨η⟩ ↦ leOfHom η, fun h ↦ ⟨homOfLE h⟩⟩

@[simp]
theorem homOfLE_twoHom {X Y : TopCorrCat.{u}} {S₁ S₂ : X ⟶ Y} (η : S₁ ⟶ S₂) :
    homOfLE η.down.down = η :=
  rfl

/-- The bicategory structure on `TopCorrCat`, with whiskering given by monotonicity of topological
fiber-duct composition and associators and unitors given by `eqToIso`. -/
instance instBicategory : Bicategory.{u, u} TopCorrCat.{u} where
  whiskerLeft _ _ _ η := homOfLE (TopCorr.fiberDuct_mono Set.Subset.rfl (leOfHom η))
  whiskerRight η _ := homOfLE (TopCorr.fiberDuct_mono (leOfHom η) Set.Subset.rfl)
  associator S₁ S₂ S₃ := eqToIso (TopCorr.fiberDuct_assoc S₃ S₂ S₁)
  leftUnitor S := eqToIso (TopCorr.fiberDuct_diagonal S)
  rightUnitor S := eqToIso (TopCorr.diagonal_fiberDuct S)

/-- `TopCorrCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict TopCorrCat.{u} where
  id_comp S := TopCorr.fiberDuct_diagonal S
  comp_id S := TopCorr.diagonal_fiberDuct S
  assoc S₁ S₂ S₃ := TopCorr.fiberDuct_assoc S₃ S₂ S₁

end TopCorrCat

/-- The strict topological graph functor $\Gamma : \mathscr{Top} \to \mathrm{Corr}_{\mathscr{Top}}$
sending a topological space $X$ to $X$ and a continuous map $f : X \to Y$ to its graph
correspondence $\Gamma_f \subseteq X \times Y$. -/
@[expose, simps]
def topGraphFunctor : TopCat.{u} ⥤ TopCorrCat.{u} where
  obj X := ⟨X⟩
  map f := TopCorr.graph f.hom
  map_id _ := TopCorr.graph_id
  map_comp f g := (TopCorr.graph_fiberDuct_graph f.hom g.hom).symm

/-- The topological graph functor $\Gamma$ from `LocallyDiscrete TopCat` to the strict 2-category
`TopCorrCat`, viewed as a lax functor. -/
@[expose, simps obj map map₂ mapId mapComp]
def topGraphLaxFunctor : LocallyDiscrete TopCat.{u} ⥤ᴸ TopCorrCat.{u} where
  obj X := ⟨X.as⟩
  map f := TopCorr.graph f.as.hom
  map₂ η := eqToHom (congrArg (fun g ↦ TopCorr.graph g.as.hom) (LocallyDiscrete.eq_of_hom η))
  mapId _ := eqToHom TopCorr.graph_id.symm
  mapComp f g := eqToHom (TopCorr.graph_fiberDuct_graph f.as.hom g.as.hom)

/-- Object wrapper for the strict sub-2-category $\mathrm{Corr}_{\mathscr{Top}}^{\Gamma}$ of
topological spaces whose 1-morphisms from $X$ to $Y$ are topological graph correspondences
$\Gamma_f \subseteq X \times Y$ of continuous maps $f : C(X, Y)$. -/
@[ext]
structure TopGraphCorrCat : Type (u + 1) where
  /-- The underlying bundled topological space in `TopCat`. -/
  as : TopCat.{u}

namespace TopGraphCorrCat

@[simp]
theorem mk_as (X : TopGraphCorrCat.{u}) : ⟨X.as⟩ = X :=
  rfl

/-- `TopGraphCorrCat` is inhabited by the discrete empty topological space. -/
instance instInhabited : Inhabited TopGraphCorrCat.{u} :=
  ⟨⟨TopCat.discrete.obj PEmpty⟩⟩

/-- 1-morphisms in `TopGraphCorrCat` from $X$ to $Y$ are subsets $S \subseteq X.\mathrm{as} \times
Y.\mathrm{as}$ realizable as the graph of a continuous map $f : C(X.\mathrm{as}, Y.\mathrm{as})$,
with diagonal identities and diagrammatic fiber-duct composition. -/
instance instCategoryStruct : CategoryStruct.{u} TopGraphCorrCat.{u} where
  Hom X Y := {S : Set (X.as × Y.as) // ∃ f : C(X.as, Y.as), S = TopCorr.graph f}
  id X := ⟨Set.diagonal X.as, ⟨.id X.as, TopCorr.graph_id.symm⟩⟩
  comp S S' :=
    ⟨TopCorr.fiberDuct S'.1 S.1, by
      obtain ⟨f, hf⟩ := S.2
      obtain ⟨g, hg⟩ := S'.2
      exact ⟨g.comp f, by rw [hf, hg, TopCorr.graph_fiberDuct_graph]⟩⟩

@[simp]
theorem id_val (X : TopGraphCorrCat.{u}) :
    (𝟙 X : X ⟶ X).1 = Set.diagonal X.as :=
  rfl

@[simp]
theorem comp_val {X Y Z : TopGraphCorrCat.{u}} (S : X ⟶ Y) (S' : Y ⟶ Z) :
    (S ≫ S' : X ⟶ Z).1 = TopCorr.fiberDuct S'.1 S.1 :=
  rfl

/-- The hom-type $X \longrightarrow Y$ in `TopGraphCorrCat` inherits the subset partial order on
the underlying correspondence sets. -/
instance instPartialOrderHom (X Y : TopGraphCorrCat.{u}) : PartialOrder (X ⟶ Y) :=
  inferInstanceAs
    (PartialOrder {S : Set (X.as × Y.as) // ∃ f : C(X.as, Y.as), S = TopCorr.graph f})

/-- Each hom-type $X \longrightarrow Y$ in `TopGraphCorrCat` is a small poset-category ordered by
subset inclusion $S_1.1 \le S_2.1$, with 2-morphisms `ULift (PLift (S₁.1 ≤ S₂.1))`. -/
instance instHomSmallCategory (X Y : TopGraphCorrCat.{u}) : SmallCategory (X ⟶ Y) :=
  Preorder.smallCategory {S : Set (X.as × Y.as) // ∃ f : C(X.as, Y.as), S = TopCorr.graph f}

/-- Between any two parallel graph correspondences $S_1, S_2 : X \longrightarrow Y$, there is at
most one 2-morphism. -/
instance instSubsingletonTwoHom {X Y : TopGraphCorrCat.{u}} (S₁ S₂ : X ⟶ Y) :
    Subsingleton (S₁ ⟶ S₂) :=
  Preorder.subsingleton_hom S₁ S₂

/-- Any 2-morphism $S_1 \longrightarrow S_2$ between topological graph correspondences forces
$S_1 = S_2$, since an inclusion $\Gamma_f \subseteq \Gamma_g$ implies $f = g$. -/
theorem eq_of_twoHom {X Y : TopGraphCorrCat.{u}} {S₁ S₂ : X ⟶ Y} (η : S₁ ⟶ S₂) :
    S₁ = S₂ := by
  obtain ⟨_, ⟨f, rfl⟩⟩ := S₁
  obtain ⟨_, ⟨g, rfl⟩⟩ := S₂
  have hsub : TopCorr.graph f ⊆ TopCorr.graph g := leOfHom η
  obtain rfl := TopCorr.graph_subset_graph_iff.mp hsub
  rfl

/-- A 2-morphism $S_1 \longrightarrow S_2$ in `TopGraphCorrCat` exists if and only if $S_1 = S_2$.
-/
@[simp]
theorem nonempty_twoHom_iff {X Y : TopGraphCorrCat.{u}} {S₁ S₂ : X ⟶ Y} :
    Nonempty (S₁ ⟶ S₂) ↔ S₁ = S₂ :=
  ⟨fun ⟨η⟩ ↦ eq_of_twoHom η, fun h ↦ ⟨eqToHom h⟩⟩

/-- The bicategory structure on `TopGraphCorrCat`. -/
instance instBicategory : Bicategory.{u, u} TopGraphCorrCat.{u} where
  whiskerLeft _ _ _ η := homOfLE (TopCorr.fiberDuct_mono Set.Subset.rfl (leOfHom η))
  whiskerRight η _ := homOfLE (TopCorr.fiberDuct_mono (leOfHom η) Set.Subset.rfl)
  associator S₁ S₂ S₃ := eqToIso (Subtype.ext (TopCorr.fiberDuct_assoc S₃.1 S₂.1 S₁.1))
  leftUnitor S := eqToIso (Subtype.ext (TopCorr.fiberDuct_diagonal S.1))
  rightUnitor S := eqToIso (Subtype.ext (TopCorr.diagonal_fiberDuct S.1))

/-- `TopGraphCorrCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict TopGraphCorrCat.{u} where
  id_comp S := Subtype.ext (TopCorr.fiberDuct_diagonal S.1)
  comp_id S := Subtype.ext (TopCorr.diagonal_fiberDuct S.1)
  assoc S₁ S₂ S₃ := Subtype.ext (TopCorr.fiberDuct_assoc S₃.1 S₂.1 S₁.1)

end TopGraphCorrCat

/-- The functor $\Gamma : \mathscr{Top} \to \mathrm{Corr}_{\mathscr{Top}}^{\Gamma}$ sending a
topological space $X$ to $X$ and a continuous map $f : X \to Y$ to its bundled graph correspondence
$\Gamma_f$. -/
@[expose, simps]
def topToGraphCorrFunctor : TopCat.{u} ⥤ TopGraphCorrCat.{u} where
  obj X := ⟨X⟩
  map f := ⟨TopCorr.graph f.hom, ⟨f.hom, rfl⟩⟩
  map_id _ := Subtype.ext TopCorr.graph_id
  map_comp f g := Subtype.ext (TopCorr.graph_fiberDuct_graph f.hom g.hom).symm

/-- The graph functor from `LocallyDiscrete TopCat` to `TopGraphCorrCat`, viewed as a lax functor.
-/
@[expose, simps obj map map₂ mapId mapComp]
def topToGraphCorrLaxFunctor : LocallyDiscrete TopCat.{u} ⥤ᴸ TopGraphCorrCat.{u} where
  obj X := ⟨X.as⟩
  map f := ⟨TopCorr.graph f.as.hom, ⟨f.as.hom, rfl⟩⟩
  map₂ η := eqToHom (Subtype.ext
    (congrArg (fun h ↦ TopCorr.graph h.as.hom) (LocallyDiscrete.eq_of_hom η)))
  mapId _ := eqToHom (Subtype.ext TopCorr.graph_id.symm)
  mapComp f g := eqToHom (Subtype.ext (TopCorr.graph_fiberDuct_graph f.as.hom g.as.hom))

/-- The strict inclusion lax functor $\mathrm{Corr}_{\mathscr{Top}}^{\Gamma} \hookrightarrow
\mathrm{Corr}_{\mathscr{Top}}$ forgetting the graph witness on 1-morphisms. -/
@[expose, simps obj map map₂ mapId mapComp]
def topGraphCorrInclLaxFunctor : TopGraphCorrCat.{u} ⥤ᴸ TopCorrCat.{u} where
  obj X := ⟨X.as⟩
  map S := S.1
  map₂ η := homOfLE (leOfHom η)
  mapId _ := homOfLE Set.Subset.rfl
  mapComp _ _ := homOfLE Set.Subset.rfl

end Papers.arxiv_2605_30835
