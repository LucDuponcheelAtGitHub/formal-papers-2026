module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yamaguchi and Shoji Yokura,
"The group of homotopy self-equivalences is a Lax functor", arXiv:2605.30835 (v1),
https://arxiv.org/abs/2605.30835. Original paper copyright (c) 2026 Toshihiro Yamaguchi and
Shoji Yokura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_30835.CorrespondenceBicat
public import Papers.arxiv_2605_30835.SelfEquiv

/-!
# Lax Functoriality and Correspondence Factorization of Homotopy Self-Equivalences

This module formalizes the main categorical theorems of Section 4 (together with the pushforward and
pullback isomorphisms from Section 1) of Toshihiro Yamaguchi and Shoji Yokura, *"The group of
homotopy self-equivalences is a Lax functor"* (`arXiv:2605.30835v1`).

Given continuous maps $f : X \to Y$ and $g : Y \to Z$, the fiber-duct composition of map
self-equivalence correspondences satisfies the inclusion
$$\mathcal{E}(g) \mathbin{\copyright} \mathcal{E}(f) \le \mathcal{E}(g \circ f),$$
assembling the assignment $X \mapsto \mathcal{E}(X)$, $f \mapsto \mathcal{E}(f)$ into a strictly
unitary lax functor `homotopySelfEquivLaxFunctor` from `LocallyDiscrete TopCat` to the strict
2-category `GroupCorrCat` of group correspondences.

For any topological correspondence $S \subseteq X \times Y$ with subspace projections
$p_1 : \uparrow S \to X$ and $p_2 : \uparrow S \to Y$, setting
$$\widetilde{\mathcal{E}}(S) := \mathcal{E}(p_2) \mathbin{\copyright} \mathcal{E}(p_1)^t$$
recovers $\widetilde{\mathcal{E}}(\Gamma_f) = \mathcal{E}(f)$ on every graph correspondence
$\Gamma_f \subseteq X \times Y$ via the first-projection homeomorphism $\uparrow(\Gamma_f)
\simeq_{\mathrm{top}} X$. Consequently, $\widetilde{\mathcal{E}}$ restricts to a lax functor on the
topological graph-correspondence 2-category `TopGraphCorrCat` factoring
$\mathcal{E} = \widetilde{\mathcal{E}} \circ \Gamma$ strictly as lax functors.

Finally, on the wide subcategory `TopHomotopyEquivCat` of topological spaces and homotopy
equivalences, conjugation $[h_X] \mapsto [h \circ h_X \circ h^{-1}]$ defines a genuine covariant
group-valued functor $\mathcal{E}_* : \mathscr{Top}^{\mathscr{HE}} \to \mathscr{Gr}$ whose
postcomposition with the group graph functor $\Gamma_{\mathscr{Gr}}$ agrees with both
$\mathcal{E}|_{\mathscr{Top}^{\mathscr{HE}}}$ and
$\widetilde{\mathcal{E}} \circ \Gamma_{\mathscr{Top}}|_{\mathscr{Top}^{\mathscr{HE}}}$.

## Main declarations

- `fiberDuct_mapSelfEquivSubgroup_le`, `homotopySelfEquivLaxFunctor`,
  `homotopySelfEquivLaxFunctor_map_id`: lax functoriality of $\mathcal{E}$ from
  `LocallyDiscrete TopCat` to `GroupCorrCat` and strict preservation of identities.
- `selfEquivPushforwardMulEquiv`, `selfEquivPullbackMulEquiv`, `mapSelfEquivSubgroup_homotopyEquiv`,
  `IsHomotopyEquivMap`, `IsHomotopyEquivMap.pushforwardHom`,
  `IsHomotopyEquivMap.mapSelfEquivSubgroup_eq_graph`: pushforward $\mathcal{E}_*(h)$ and pullback
  $\mathcal{E}^*(h)$ group isomorphisms for homotopy equivalences and identification
  $\mathcal{E}(h) = \Gamma_{\mathcal{E}_*(h)}$.
- `TopCorr.selfEquivCorr`, `TopCorr.graphFstPullbackMulEquiv`,
  `TopCorr.corrTranspose_mapSelfEquivSubgroup_fstMap_graph`, `TopCorr.selfEquivCorr_graph`,
  `TopCorrCat.tildeHomotopySelfEquivObj`, `TopCorrCat.tildeHomotopySelfEquivMap`: correspondence
  extension $\widetilde{\mathcal{E}}(S) = \mathcal{E}(p_2) \mathbin{\copyright} \mathcal{E}(p_1)^t$
  and factorization $\widetilde{\mathcal{E}}(\Gamma_f) = \mathcal{E}(f)$.
- `TopCorr.fiberDuct_selfEquivCorr_graph_le`, `topGraphCorrSelfEquivLaxFunctor`,
  `topToGraphCorrLaxFunctor_comp_topGraphCorrSelfEquivLaxFunctor`: lax functoriality of
  $\widetilde{\mathcal{E}}$ on `TopGraphCorrCat` and exact `LaxFunctor` factorization
  $\mathcal{E} = \widetilde{\mathcal{E}} \circ \Gamma$.
- `TopHomotopyEquivCat`, `topHomotopyEquivInclFunctor`, `topHomotopyEquivInclLaxFunctor`,
  `homotopySelfEquivPushforwardFunctor`, `homotopySelfEquivPushforwardLaxFunctor`,
  `homotopySelfEquivPushforward_comp_groupGraphLaxFunctor`,
  `pushforward_comp_groupGraph_eq_topToGraphCorr_comp_selfEquiv`: wide subcategory
  $\mathscr{Top}^{\mathscr{HE}}$, covariant pushforward functor $\mathcal{E}_*$, and the commuting
  triangles and outer square in `GroupCorrCat`.

## Source correspondence

Anchored to `YamaYokuLaX.20260529.tex` (`arXiv:2605.30835v1`):

- Section 1 (line 76): `selfEquivPushforwardMulEquiv`, `selfEquivPullbackMulEquiv`,
  `mapSelfEquivSubgroup_homotopyEquiv`, `isStrongEMap_of_homotopyEquiv`,
  `isStrongCoEMap_of_homotopyEquiv`.
- Section 4, Theorem 4.8 (lines 612–665): `fiberDuct_mapSelfEquivSubgroup_le`,
  `homotopySelfEquivLaxFunctor`, `homotopySelfEquivLaxFunctor_map_id`.
- Section 4, Theorem 4.10 and Eq. (4.11) (lines 687–781): `TopCorr.selfEquivCorr`,
  `TopCorr.graphFstPullbackMulEquiv`, `TopCorr.mapSelfEquivSubgroup_fstMap_graph`,
  `TopCorr.corrTranspose_mapSelfEquivSubgroup_fstMap_graph`, `TopCorr.selfEquivCorr_graph`,
  `TopCorrCat.tildeHomotopySelfEquivObj`, `TopCorrCat.tildeHomotopySelfEquivMap`,
  `TopCorrCat.tildeHomotopySelfEquivMap_topGraphFunctor_map`.
- Section 4, Corollary 4.12 and Remark 4.13 (lines 783–793):
  `TopCorr.fiberDuct_selfEquivCorr_graph_le`, `topGraphCorrSelfEquivLaxFunctor`,
  `topToGraphCorrLaxFunctor_comp_topGraphCorrSelfEquivLaxFunctor`.
- Section 4, Corollary 4.14 and Eq. (4.15) (lines 796–819): `IsHomotopyEquivMap`,
  `IsHomotopyEquivMap.pushforwardHom`, `IsHomotopyEquivMap.mapSelfEquivSubgroup_eq_graph`,
  `TopHomotopyEquivCat`, `homotopySelfEquivPushforwardFunctor`,
  `groupGraphFunctor_map_homotopySelfEquivPushforwardFunctor_map`,
  `homotopySelfEquivPushforward_comp_groupGraphLaxFunctor`,
  `groupGraphFunctor_pushforward_eq_tildeHomotopySelfEquivMap`,
  `pushforward_comp_groupGraph_eq_topToGraphCorr_comp_selfEquiv`.
-/

public section

open scoped ContinuousMap CategoryTheory.Bicategory

universe u₁ u₂ u₃ u

namespace Papers.arxiv_2605_30835

open CategoryTheory Bicategory

/-! ### 1. Lax functoriality of `ℰ` from `TopCat` to `GroupCorrCat` -/

/-- For composable continuous maps $f : C(X, Y)$ and $g : C(Y, Z)$, the fiber-duct composition of
their homotopy self-equivalence correspondences is contained in the correspondence of $g \circ f$:
$\mathcal{E}(g) \mathbin{\copyright} \mathcal{E}(f) \le \mathcal{E}(g \circ f)$. -/
theorem fiberDuct_mapSelfEquivSubgroup_le {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    fiberDuct (mapSelfEquivSubgroup g) (mapSelfEquivSubgroup f) ≤
      mapSelfEquivSubgroup (g.comp f) := by
  rintro ⟨uX, uZ⟩ hmem
  rw [mem_fiberDuct_iff] at hmem
  obtain ⟨uY, hf, hg⟩ := hmem
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uX
  obtain ⟨hY, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uY
  obtain ⟨hZ, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uZ
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff] at hf hg ⊢
  have h₁ : ((g.comp f).comp hX.toFun).Homotopic (g.comp (hY.toFun.comp f)) := by
    rw [g.comp_assoc]
    exact (ContinuousMap.Homotopic.refl g).comp hf
  have h₂ : (g.comp (hY.toFun.comp f)).Homotopic (hZ.toFun.comp (g.comp f)) := by
    rw [← g.comp_assoc, ← hZ.toFun.comp_assoc]
    exact hg.comp (ContinuousMap.Homotopic.refl f)
  exact h₁.trans h₂

/-- Two lax functors into the locally posetal strict 2-category `GroupCorrCat` are equal whenever
they agree pointwise on objects and 1-morphisms. -/
theorem GroupCorrCat.laxFunctor_ext {B : Type*} [Bicategory B]
    {F G : B ⥤ᴸ GroupCorrCat.{u}} (hobj : ∀ X : B, F.obj X = G.obj X)
    (hmap : ∀ {X Y : B} (f : X ⟶ Y), HEq (F.map f) (G.map f)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨objF, mapF⟩, map₂F⟩, _, _⟩, mapIdF, mapCompF, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨objG, mapG⟩, map₂G⟩, _, _⟩, mapIdG, mapCompG, _, _, _, _, _⟩
  dsimp at hobj hmap
  have hobj' : objF = objG := funext hobj
  subst hobj'
  have hmap' : @mapF = @mapG := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (hmap f)
  subst hmap'
  have hmap₂ : @map₂F = @map₂G :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst hmap₂
  have hmapId : mapIdF = mapIdG := funext fun _ ↦ Subsingleton.elim _ _
  subst hmapId
  have hmapComp : @mapCompF = @mapCompG :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst hmapComp
  rfl

/-- The lax functor $\mathcal{E} : \mathrm{LocallyDiscrete}\ \mathscr{Top} \to
\mathrm{Corr}_{\mathscr{Gr}}$ sending a topological space $X$ to its homotopy self-equivalence
group $\mathcal{E}(X)$ and a continuous map $f : X \to Y$ to the correspondence subgroup
$\mathcal{E}(f) \le \mathcal{E}(X) \times \mathcal{E}(Y)$. -/
@[expose]
def homotopySelfEquivLaxFunctor : LocallyDiscrete TopCat.{u} ⥤ᴸ GroupCorrCat.{u} where
  obj X := ⟨GrpCat.of (HomotopySelfEquivGroup X.as)⟩
  map f := mapSelfEquivSubgroup f.as.hom
  map₂ {X Y} {_ _} η := eqToHom (congrArg
    (fun k : X ⟶ Y ↦ mapSelfEquivSubgroup k.as.hom) (LocallyDiscrete.eq_of_hom η))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := homOfLE (mapSelfEquivSubgroup_id X.as).ge
  mapComp f g := homOfLE (fiberDuct_mapSelfEquivSubgroup_le f.as.hom g.as.hom)
  mapComp_naturality_left _ _ := Subsingleton.elim _ _
  mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_leftUnitor _ := Subsingleton.elim _ _
  map₂_rightUnitor _ := Subsingleton.elim _ _

@[simp] theorem homotopySelfEquivLaxFunctor_obj (X : LocallyDiscrete TopCat.{u}) :
    homotopySelfEquivLaxFunctor.obj X = ⟨GrpCat.of (HomotopySelfEquivGroup X.as)⟩ := rfl

@[simp] theorem homotopySelfEquivLaxFunctor_map {X Y : LocallyDiscrete TopCat.{u}} (f : X ⟶ Y) :
    homotopySelfEquivLaxFunctor.map f = mapSelfEquivSubgroup f.as.hom := rfl

@[simp] theorem homotopySelfEquivLaxFunctor_mapId (X : LocallyDiscrete TopCat.{u}) :
    homotopySelfEquivLaxFunctor.mapId X = homOfLE (mapSelfEquivSubgroup_id X.as).ge := rfl

@[simp] theorem homotopySelfEquivLaxFunctor_mapComp {X Y Z : LocallyDiscrete TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homotopySelfEquivLaxFunctor.mapComp f g =
      homOfLE (fiberDuct_mapSelfEquivSubgroup_le f.as.hom g.as.hom) := rfl

/-- `homotopySelfEquivLaxFunctor` is strictly unitary: the image of the identity 1-morphism on `X`
equals the diagonal identity 1-morphism on `ℰ(X)` in `GroupCorrCat`. -/
theorem homotopySelfEquivLaxFunctor_map_id (X : LocallyDiscrete TopCat.{u}) :
    homotopySelfEquivLaxFunctor.map (𝟙 X) = 𝟙 (homotopySelfEquivLaxFunctor.obj X) :=
  mapSelfEquivSubgroup_id X.as

/-- The lax identity comparison `homotopySelfEquivLaxFunctor.mapId X` is a 2-isomorphism in
`GroupCorrCat`. -/
instance instIsIsoHomotopySelfEquivLaxFunctorMapId (X : LocallyDiscrete TopCat.{u}) :
    IsIso (homotopySelfEquivLaxFunctor.mapId X) := by
  have h : homotopySelfEquivLaxFunctor.mapId X =
      eqToHom (homotopySelfEquivLaxFunctor_map_id X).symm := Subsingleton.elim _ _
  rw [h]
  infer_instance

/-! ### 2. Pushforward `ℰ_*` and pullback `ℰ^*` for homotopy equivalences -/

/-- The transposed graph `coGraphSubgroup ψ` of a group homomorphism `ψ : F →* G` coincides with
the correspondence transpose `corrTranspose ψ.graph`. -/
theorem coGraphSubgroup_eq_corrTranspose_graph {G : Type u₁} {F : Type u₂} [Group G] [Group F]
    (ψ : F →* G) : coGraphSubgroup ψ = corrTranspose ψ.graph := by
  ext ⟨g, f⟩
  simp [MonoidHom.mem_graph]

section PushforwardPullback

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugation `[h_X] ↦ [e ∘ h_X ∘ e⁻¹]` by a homotopy equivalence `e : X ≃ₕ Y` as a monoid
isomorphism between the free homotopy endomorphism monoids `HomotopyEnd X ≃* HomotopyEnd Y`. -/
@[expose]
def homotopyEndMulEquiv (e : X ≃ₕ Y) : HomotopyEnd X ≃* HomotopyEnd Y where
  toFun x := ⟨_root_.Quotient.map (fun f : C(X, X) ↦ e.toFun.comp (f.comp e.invFun))
    (fun _ _ hf ↦ (ContinuousMap.Homotopic.refl e.toFun).comp
      ((ContinuousMap.Homotopic.setoid_r_iff.mp hf).comp (ContinuousMap.Homotopic.refl e.invFun)))
    x.toQuotient⟩
  invFun y := ⟨_root_.Quotient.map (fun g : C(Y, Y) ↦ e.invFun.comp (g.comp e.toFun))
    (fun _ _ hg ↦ (ContinuousMap.Homotopic.refl e.invFun).comp
      ((ContinuousMap.Homotopic.setoid_r_iff.mp hg).comp (ContinuousMap.Homotopic.refl e.toFun)))
    y.toQuotient⟩
  left_inv x := by
    induction x with | h f =>
    rw [HomotopyEnd.ext_iff]
    change ContinuousMap.Homotopic.Quotient.mk
        (e.invFun.comp ((e.toFun.comp (f.comp e.invFun)).comp e.toFun)) =
      ContinuousMap.Homotopic.Quotient.mk f
    rw [ContinuousMap.Homotopic.Quotient.eq]
    have h₁ : e.invFun.comp ((e.toFun.comp (f.comp e.invFun)).comp e.toFun) =
        (e.invFun.comp e.toFun).comp (f.comp (e.invFun.comp e.toFun)) := by ext; rfl
    rw [h₁]
    simpa using e.left_inv.comp ((ContinuousMap.Homotopic.refl f).comp e.left_inv)
  right_inv y := by
    induction y with | h g =>
    rw [HomotopyEnd.ext_iff]
    change ContinuousMap.Homotopic.Quotient.mk
        (e.toFun.comp ((e.invFun.comp (g.comp e.toFun)).comp e.invFun)) =
      ContinuousMap.Homotopic.Quotient.mk g
    rw [ContinuousMap.Homotopic.Quotient.eq]
    have h₁ : e.toFun.comp ((e.invFun.comp (g.comp e.toFun)).comp e.invFun) =
        (e.toFun.comp e.invFun).comp (g.comp (e.toFun.comp e.invFun)) := by ext; rfl
    rw [h₁]
    simpa using e.right_inv.comp ((ContinuousMap.Homotopic.refl g).comp e.right_inv)
  map_mul' x₁ x₂ := by
    induction x₁, x₂ using HomotopyEnd.ind₂ with | h f₁ f₂ =>
    rw [HomotopyEnd.ext_iff]
    change ContinuousMap.Homotopic.Quotient.mk (e.toFun.comp ((f₁.comp f₂).comp e.invFun)) =
      ContinuousMap.Homotopic.Quotient.mk
        ((e.toFun.comp (f₁.comp e.invFun)).comp (e.toFun.comp (f₂.comp e.invFun)))
    rw [ContinuousMap.Homotopic.Quotient.eq]
    symm
    have h₁ : (e.toFun.comp (f₁.comp e.invFun)).comp (e.toFun.comp (f₂.comp e.invFun)) =
        e.toFun.comp (f₁.comp ((e.invFun.comp e.toFun).comp (f₂.comp e.invFun))) := by ext; rfl
    rw [h₁]
    simpa using (ContinuousMap.Homotopic.refl e.toFun).comp
      ((ContinuousMap.Homotopic.refl f₁).comp
        (e.left_inv.comp (ContinuousMap.Homotopic.refl (f₂.comp e.invFun))))

@[simp, grind =] theorem homotopyEndMulEquiv_mk (e : X ≃ₕ Y) (f : C(X, X)) :
    homotopyEndMulEquiv e (HomotopyEnd.mk f) =
      HomotopyEnd.mk (e.toFun.comp (f.comp e.invFun)) := rfl

@[simp] theorem homotopyEndMulEquiv_symm (e : X ≃ₕ Y) :
    (homotopyEndMulEquiv e).symm = homotopyEndMulEquiv e.symm := MulEquiv.ext fun _ ↦ rfl

@[simp] theorem homotopyEndMulEquiv_refl :
    homotopyEndMulEquiv (ContinuousMap.HomotopyEquiv.refl X) =
      MulEquiv.refl (HomotopyEnd X) := by
  ext x : 1; induction x with | h _ => rfl

/-- Pushforward group isomorphism $\mathcal{E}_*(e) : \mathcal{E}(X) \simeq^* \mathcal{E}(Y)$
along a homotopy equivalence $e : X \simeq_h Y$, sending $[h_X] \mapsto [e \circ h_X \circ e^{-1}]$.
-/
@[expose]
def selfEquivPushforwardMulEquiv (e : X ≃ₕ Y) :
    HomotopySelfEquivGroup X ≃* HomotopySelfEquivGroup Y :=
  Units.mapEquiv (homotopyEndMulEquiv e)

@[simp] theorem val_selfEquivPushforwardMulEquiv (e : X ≃ₕ Y) (u : HomotopySelfEquivGroup X) :
    (selfEquivPushforwardMulEquiv e u : HomotopyEnd Y) =
      homotopyEndMulEquiv e (u : HomotopyEnd X) := rfl

@[simp, grind =] theorem selfEquivPushforwardMulEquiv_ofHomotopyEquiv (e : X ≃ₕ Y) (hX : X ≃ₕ X) :
    selfEquivPushforwardMulEquiv e (HomotopySelfEquivGroup.ofHomotopyEquiv hX) =
      HomotopySelfEquivGroup.ofHomotopyEquiv ((e.symm.trans hX).trans e) := Units.ext rfl

@[simp] theorem selfEquivPushforwardMulEquiv_symm (e : X ≃ₕ Y) :
    (selfEquivPushforwardMulEquiv e).symm = selfEquivPushforwardMulEquiv e.symm :=
  MulEquiv.ext fun _ ↦ Units.ext rfl

@[simp] theorem selfEquivPushforwardMulEquiv_refl :
    selfEquivPushforwardMulEquiv (ContinuousMap.HomotopyEquiv.refl X) =
      MulEquiv.refl (HomotopySelfEquivGroup X) := by
  ext u : 1
  obtain ⟨_, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u
  exact Units.ext rfl

/-- Pullback group isomorphism $\mathcal{E}^*(e) : \mathcal{E}(Y) \simeq^* \mathcal{E}(X)$ along a
homotopy equivalence $e : X \simeq_h Y$, sending $[h_Y] \mapsto [e^{-1} \circ h_Y \circ e]$. -/
@[expose]
def selfEquivPullbackMulEquiv (e : X ≃ₕ Y) :
    HomotopySelfEquivGroup Y ≃* HomotopySelfEquivGroup X :=
  selfEquivPushforwardMulEquiv e.symm

theorem selfEquivPullbackMulEquiv_eq_symm (e : X ≃ₕ Y) :
    selfEquivPullbackMulEquiv e = (selfEquivPushforwardMulEquiv e).symm :=
  (selfEquivPushforwardMulEquiv_symm e).symm

@[simp, grind =] theorem selfEquivPullbackMulEquiv_ofHomotopyEquiv (e : X ≃ₕ Y) (hY : Y ≃ₕ Y) :
    selfEquivPullbackMulEquiv e (HomotopySelfEquivGroup.ofHomotopyEquiv hY) =
      HomotopySelfEquivGroup.ofHomotopyEquiv ((e.trans hY).trans e.symm) := Units.ext rfl

@[simp] theorem selfEquivPullbackMulEquiv_symm (e : X ≃ₕ Y) :
    (selfEquivPullbackMulEquiv e).symm = selfEquivPushforwardMulEquiv e :=
  MulEquiv.ext fun _ ↦ Units.ext rfl

@[simp] theorem selfEquivPullbackMulEquiv_refl :
    selfEquivPullbackMulEquiv (ContinuousMap.HomotopyEquiv.refl X) =
      MulEquiv.refl (HomotopySelfEquivGroup X) := selfEquivPushforwardMulEquiv_refl

end PushforwardPullback

/-- Pushforward along a diagrammatic composite `e₁.trans e₂` (`e₂ ∘ e₁`) equals
`ℰ_*(e₂) ∘ ℰ_*(e₁)`. -/
theorem selfEquivPushforwardMulEquiv_trans {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e₁ : X ≃ₕ Y) (e₂ : Y ≃ₕ Z) :
    selfEquivPushforwardMulEquiv (e₁.trans e₂) =
      (selfEquivPushforwardMulEquiv e₁).trans (selfEquivPushforwardMulEquiv e₂) := by
  ext u : 1
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u
  simp only [MulEquiv.trans_apply, selfEquivPushforwardMulEquiv_ofHomotopyEquiv,
    HomotopySelfEquivGroup.ofHomotopyEquiv_eq_iff]
  exact ContinuousMap.Homotopic.refl _

section HomotopyEquivGraph

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

/-- For any homotopy equivalence $e : X \simeq_h Y$, the self-equivalence correspondence
$\mathcal{E}(e)$ of its forward map coincides with the graph subgroup of the pushforward isomorphism
$\mathcal{E}_*(e) : \mathcal{E}(X) \simeq^* \mathcal{E}(Y)$. -/
theorem mapSelfEquivSubgroup_homotopyEquiv (e : X ≃ₕ Y) :
    mapSelfEquivSubgroup e.toFun = (selfEquivPushforwardMulEquiv e).toMonoidHom.graph := by
  ext ⟨uX, uY⟩
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uX
  obtain ⟨hY, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uY
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff, MonoidHom.mem_graph,
    MulEquiv.coe_toMonoidHom, selfEquivPushforwardMulEquiv_ofHomotopyEquiv,
    HomotopySelfEquivGroup.ofHomotopyEquiv_eq_iff]
  constructor
  · intro h
    have h₁ : (((e.symm.trans hX).trans e).toFun).Homotopic
        (hY.toFun.comp (e.toFun.comp e.invFun)) := by
      have heq : ((e.symm.trans hX).trans e).toFun = (e.toFun.comp hX.toFun).comp e.invFun := by
        ext; rfl
      rw [heq, ← hY.toFun.comp_assoc]
      exact h.comp (ContinuousMap.Homotopic.refl e.invFun)
    have h₂ : (hY.toFun.comp (e.toFun.comp e.invFun)).Homotopic hY.toFun := by
      simpa using (ContinuousMap.Homotopic.refl hY.toFun).comp e.right_inv
    exact h₁.trans h₂
  · intro h
    have h₁ : (e.toFun.comp hX.toFun).Homotopic
        (((e.symm.trans hX).trans e).toFun.comp e.toFun) := by
      have heq : ((e.symm.trans hX).trans e).toFun.comp e.toFun =
          e.toFun.comp (hX.toFun.comp (e.invFun.comp e.toFun)) := by ext; rfl
      rw [heq]
      simpa using
        (ContinuousMap.Homotopic.refl e.toFun).comp
          ((ContinuousMap.Homotopic.refl hX.toFun).comp e.left_inv.symm)
    exact h₁.trans (h.comp (ContinuousMap.Homotopic.refl e.toFun))

/-- The transpose correspondence $\mathcal{E}(e)^t$ of a homotopy equivalence $e : X \simeq_h Y$ is
the graph subgroup of the pullback isomorphism $\mathcal{E}^*(e) : \mathcal{E}(Y) \simeq^*
\mathcal{E}(X)$. -/
theorem corrTranspose_mapSelfEquivSubgroup_homotopyEquiv (e : X ≃ₕ Y) :
    corrTranspose (mapSelfEquivSubgroup e.toFun) =
      (selfEquivPullbackMulEquiv e).toMonoidHom.graph := by
  rw [mapSelfEquivSubgroup_homotopyEquiv, graph_corrTranspose, selfEquivPullbackMulEquiv_eq_symm]

/-- For any homotopy equivalence $e : X \simeq_h Y$, $\mathcal{E}(e)$ equals the transposed graph
$\Gamma_{\mathcal{E}^*(e)}^t$ of its pullback isomorphism. -/
theorem mapSelfEquivSubgroup_homotopyEquiv_eq_coGraphSubgroup (e : X ≃ₕ Y) :
    mapSelfEquivSubgroup e.toFun =
      coGraphSubgroup (selfEquivPullbackMulEquiv e).toMonoidHom := by
  rw [coGraphSubgroup_eq_corrTranspose_graph, ← corrTranspose_mapSelfEquivSubgroup_homotopyEquiv,
    corrTranspose_corrTranspose]

/-- Every homotopy equivalence is a strong `ℰ`-map, witnessed by its pushforward isomorphism. -/
theorem isStrongEMap_of_homotopyEquiv (e : X ≃ₕ Y) : IsStrongEMap e.toFun :=
  ⟨(selfEquivPushforwardMulEquiv e).toMonoidHom, (mapSelfEquivSubgroup_homotopyEquiv e).symm⟩

/-- Every homotopy equivalence is a strong co-`ℰ`-map, witnessed by its pullback isomorphism. -/
theorem isStrongCoEMap_of_homotopyEquiv (e : X ≃ₕ Y) : IsStrongCoEMap e.toFun :=
  ⟨(selfEquivPullbackMulEquiv e).toMonoidHom,
    (mapSelfEquivSubgroup_homotopyEquiv_eq_coGraphSubgroup e).symm⟩

/-- Predicate expressing that a continuous map $h : C(X, Y)$ is a homotopy equivalence, i.e., admits
a two-sided homotopy inverse $g : C(Y, X)$. -/
@[expose]
def IsHomotopyEquivMap (h : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), (g.comp h).Homotopic (.id X) ∧ (h.comp g).Homotopic (.id Y)

/-- Unfolding characterization of `IsHomotopyEquivMap`. -/
theorem isHomotopyEquivMap_iff {h : C(X, Y)} :
    IsHomotopyEquivMap h ↔
      ∃ g : C(Y, X), (g.comp h).Homotopic (.id X) ∧ (h.comp g).Homotopic (.id Y) := Iff.rfl

/-- Every bundled homotopy equivalence `e : X ≃ₕ Y` satisfies `IsHomotopyEquivMap e.toFun`. -/
theorem isHomotopyEquivMap_of_homotopyEquiv (e : X ≃ₕ Y) : IsHomotopyEquivMap e.toFun :=
  ⟨e.invFun, e.left_inv, e.right_inv⟩

namespace IsHomotopyEquivMap

/-- Bundled homotopy equivalence extracted from a proof `hh : IsHomotopyEquivMap h`, with forward
map definitionally equal to `h`. -/
@[expose]
noncomputable def toHomotopyEquiv {h : C(X, Y)} (hh : IsHomotopyEquivMap h) : X ≃ₕ Y where
  toFun := h
  invFun := hh.choose
  left_inv := hh.choose_spec.1
  right_inv := hh.choose_spec.2

@[simp]
theorem toHomotopyEquiv_toFun {h : C(X, Y)} (hh : IsHomotopyEquivMap h) :
    hh.toHomotopyEquiv.toFun = h := rfl

/-- Composition of continuous maps satisfying `IsHomotopyEquivMap` again satisfies
`IsHomotopyEquivMap`. -/
protected theorem comp {Z : Type u₃} [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)}
    (hg : IsHomotopyEquivMap g) (hf : IsHomotopyEquivMap f) :
    IsHomotopyEquivMap (g.comp f) :=
  isHomotopyEquivMap_of_homotopyEquiv (hf.toHomotopyEquiv.trans hg.toHomotopyEquiv)

/-- Pushforward group isomorphism $\mathcal{E}_*(h) : \mathcal{E}(X) \simeq^* \mathcal{E}(Y)$ of a
continuous map $h : C(X, Y)$ admitting a homotopy inverse. -/
@[expose]
noncomputable def pushforwardMulEquiv {h : C(X, Y)} (hh : IsHomotopyEquivMap h) :
    HomotopySelfEquivGroup X ≃* HomotopySelfEquivGroup Y :=
  selfEquivPushforwardMulEquiv hh.toHomotopyEquiv

/-- Pushforward group homomorphism $\mathcal{E}_*(h) : \mathcal{E}(X) \to^* \mathcal{E}(Y)$ sending
$[h_X] \mapsto [h \circ h_X \circ h^{-1}]$, uniquely characterized by
$\Gamma_{\mathcal{E}_*(h)} = \mathcal{E}(h)$ independently of the chosen homotopy inverse. -/
@[expose]
noncomputable def pushforwardHom {h : C(X, Y)} (hh : IsHomotopyEquivMap h) :
    HomotopySelfEquivGroup X →* HomotopySelfEquivGroup Y :=
  hh.pushforwardMulEquiv.toMonoidHom

/-- Pullback group homomorphism $\mathcal{E}^*(h) : \mathcal{E}(Y) \to^* \mathcal{E}(X)$ sending
$[h_Y] \mapsto [h^{-1} \circ h_Y \circ h]$. -/
@[expose]
noncomputable def pullbackHom {h : C(X, Y)} (hh : IsHomotopyEquivMap h) :
    HomotopySelfEquivGroup Y →* HomotopySelfEquivGroup X :=
  (selfEquivPullbackMulEquiv hh.toHomotopyEquiv).toMonoidHom

/-- For any continuous map $h : C(X, Y)$ admitting a homotopy inverse, $\mathcal{E}(h)$ equals the
graph subgroup $\Gamma_{\mathcal{E}_*(h)}$ of `hh.pushforwardHom`. -/
theorem mapSelfEquivSubgroup_eq_graph {h : C(X, Y)} (hh : IsHomotopyEquivMap h) :
    mapSelfEquivSubgroup h = hh.pushforwardHom.graph :=
  mapSelfEquivSubgroup_homotopyEquiv hh.toHomotopyEquiv

/-- Witness-independence of `pushforwardHom`: for any bundled homotopy equivalence `e : X ≃ₕ Y`
freely homotopic to `h`, `hh.pushforwardHom` coincides with `selfEquivPushforwardMulEquiv e`. -/
theorem pushforwardHom_eq_of_homotopyEquiv {h : C(X, Y)} (hh : IsHomotopyEquivMap h)
    (e : X ≃ₕ Y) (he : e.toFun.Homotopic h) :
    hh.pushforwardHom = (selfEquivPushforwardMulEquiv e).toMonoidHom := by
  rw [← graph_le_graph_iff, ← hh.mapSelfEquivSubgroup_eq_graph,
    ← mapSelfEquivSubgroup_homotopyEquiv, mapSelfEquivSubgroup_eq_of_homotopic he]

/-- Explicit formula `[h ∘ h_X ∘ g]` for `hh.pushforwardHom` evaluated using an arbitrary two-sided
homotopy inverse `g : C(Y, X)` of `h`. -/
theorem val_pushforwardHom_of_homotopyInverse {h : C(X, Y)} (hh : IsHomotopyEquivMap h)
    {g : C(Y, X)} (hgh : (g.comp h).Homotopic (.id X)) (hhg : (h.comp g).Homotopic (.id Y))
    (hX : X ≃ₕ X) :
    (hh.pushforwardHom (HomotopySelfEquivGroup.ofHomotopyEquiv hX) : HomotopyEnd Y) =
      HomotopyEnd.mk (h.comp (hX.toFun.comp g)) := by
  let e : X ≃ₕ Y := ⟨h, g, hgh, hhg⟩
  rw [hh.pushforwardHom_eq_of_homotopyEquiv e (ContinuousMap.Homotopic.refl h)]
  rfl

/-- Covariant functoriality of `pushforwardHom`: $\mathcal{E}_*(g \circ f) = \mathcal{E}_*(g) \circ
\mathcal{E}_*(f)$ for composable homotopy equivalences $f : C(X, Y)$ and $g : C(Y, Z)$. -/
theorem pushforwardHom_comp {Z : Type u₃} [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)}
    (hf : IsHomotopyEquivMap f) (hg : IsHomotopyEquivMap g)
    (hfg : IsHomotopyEquivMap (g.comp f)) :
    hfg.pushforwardHom = hg.pushforwardHom.comp hf.pushforwardHom := by
  symm
  rw [← graph_le_graph_iff, ← graph_fiberDuct_graph,
    ← hf.mapSelfEquivSubgroup_eq_graph, ← hg.mapSelfEquivSubgroup_eq_graph,
    ← hfg.mapSelfEquivSubgroup_eq_graph]
  exact fiberDuct_mapSelfEquivSubgroup_le f g

/-- Every continuous map admitting a homotopy inverse is a strong `ℰ`-map. -/
theorem isStrongEMap {h : C(X, Y)} (hh : IsHomotopyEquivMap h) : IsStrongEMap h :=
  isStrongEMap_of_homotopyEquiv hh.toHomotopyEquiv

/-- Every continuous map admitting a homotopy inverse is a strong co-`ℰ`-map. -/
theorem isStrongCoEMap {h : C(X, Y)} (hh : IsHomotopyEquivMap h) : IsStrongCoEMap h :=
  isStrongCoEMap_of_homotopyEquiv hh.toHomotopyEquiv

end IsHomotopyEquivMap

end HomotopyEquivGraph

namespace IsHomotopyEquivMap

/-- The identity continuous map on `X` is a homotopy equivalence. -/
protected theorem id (X : Type u₁) [TopologicalSpace X] :
    IsHomotopyEquivMap (ContinuousMap.id X) :=
  isHomotopyEquivMap_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl X)

/-- `pushforwardHom` on the identity continuous map is the identity group homomorphism on `ℰ(X)`. -/
@[simp]
theorem pushforwardHom_id (X : Type u₁) [TopologicalSpace X]
    (hid : IsHomotopyEquivMap (ContinuousMap.id X)) :
    hid.pushforwardHom = MonoidHom.id (HomotopySelfEquivGroup X) := by
  rw [← graph_le_graph_iff, ← hid.mapSelfEquivSubgroup_eq_graph,
    mapSelfEquivSubgroup_id, id_graph]

end IsHomotopyEquivMap

/-! ### 3. Extension `ℰ̃` to topological correspondences and factorization `ℰ = ℰ̃ ∘ Γ` -/

namespace TopCorr

section SelfEquivCorr

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

/-- The group correspondence $\widetilde{\mathcal{E}}(S) := \mathcal{E}(p_2) \mathbin{\copyright}
\mathcal{E}(p_1)^t \le \mathcal{E}(X) \times \mathcal{E}(Y)$ associated to a topological
correspondence $S \subseteq X \times Y$ with restricted projections $p_1 : \uparrow S \to X$ and
$p_2 : \uparrow S \to Y$. -/
@[expose]
def selfEquivCorr (S : Set (X × Y)) :
    Subgroup (HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y) :=
  Papers.arxiv_2605_30835.fiberDuct
    (mapSelfEquivSubgroup (sndMap S))
    (corrTranspose (mapSelfEquivSubgroup (fstMap S)))

/-- Membership criterion for `TopCorr.selfEquivCorr S`. -/
theorem mem_selfEquivCorr_iff {S : Set (X × Y)}
    {p : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y} :
    p ∈ selfEquivCorr S ↔
      ∃ uS : HomotopySelfEquivGroup ↥S,
        (uS, p.1) ∈ mapSelfEquivSubgroup (fstMap S) ∧
          (uS, p.2) ∈ mapSelfEquivSubgroup (sndMap S) := by
  simp [selfEquivCorr]

/-- Pullback group isomorphism $\mathcal{E}^*(p_1) : \mathcal{E}(X) \simeq^* \mathcal{E}(\Gamma_f)$
along the first-projection homeomorphism $p_1 : \uparrow(\Gamma_f) \simeq_{\mathrm{top}} X$ of the
graph of $f : C(X, Y)$, sending $[h_X] \mapsto [p_1^{-1} \circ h_X \circ p_1]$. -/
@[expose]
def graphFstPullbackMulEquiv (f : C(X, Y)) :
    HomotopySelfEquivGroup X ≃* HomotopySelfEquivGroup ↥(graph f) :=
  selfEquivPullbackMulEquiv (graphFstHomeomorph f).toHomotopyEquiv

@[simp, grind =] theorem graphFstPullbackMulEquiv_ofHomotopyEquiv (f : C(X, Y)) (hX : X ≃ₕ X) :
    graphFstPullbackMulEquiv f (HomotopySelfEquivGroup.ofHomotopyEquiv hX) =
      HomotopySelfEquivGroup.ofHomotopyEquiv
        (((graphFstHomeomorph f).toHomotopyEquiv.trans hX).trans
          (graphFstHomeomorph f).symm.toHomotopyEquiv) := Units.ext rfl

/-- For the graph correspondence $\Gamma_f$ of $f : C(X, Y)$, the self-equivalence group
$\mathcal{E}(p_1)$ of $p_1 : \uparrow(\Gamma_f) \to X$ is the graph subgroup of the pushforward
isomorphism along `graphFstHomeomorph f`. -/
theorem mapSelfEquivSubgroup_fstMap_graph (f : C(X, Y)) :
    mapSelfEquivSubgroup (fstMap (graph f)) =
      (selfEquivPushforwardMulEquiv (graphFstHomeomorph f).toHomotopyEquiv).toMonoidHom.graph :=
  mapSelfEquivSubgroup_homotopyEquiv (graphFstHomeomorph f).toHomotopyEquiv

/-- For the graph correspondence $\Gamma_f$ of $f : C(X, Y)$, the transposed correspondence
$\mathcal{E}(p_1)^t$ equals the graph subgroup of `graphFstPullbackMulEquiv f`. -/
theorem corrTranspose_mapSelfEquivSubgroup_fstMap_graph (f : C(X, Y)) :
    corrTranspose (mapSelfEquivSubgroup (fstMap (graph f))) =
      (graphFstPullbackMulEquiv f).toMonoidHom.graph :=
  corrTranspose_mapSelfEquivSubgroup_homotopyEquiv (graphFstHomeomorph f).toHomotopyEquiv

/-- Evaluating $\widetilde{\mathcal{E}}(S) = \mathcal{E}(p_2) \mathbin{\copyright}
\mathcal{E}(p_1)^t$ on the topological graph correspondence $\Gamma_f$ of any continuous map
$f : C(X, Y)$ recovers $\mathcal{E}(f)$. -/
@[simp] theorem selfEquivCorr_graph (f : C(X, Y)) :
    selfEquivCorr (graph f) = mapSelfEquivSubgroup f := by
  ext ⟨uX, uY⟩
  rw [selfEquivCorr, corrTranspose_mapSelfEquivSubgroup_fstMap_graph,
    Papers.arxiv_2605_30835.mem_fiberDuct_iff]
  have hexists :
      (∃ uS, (uX, uS) ∈ (graphFstPullbackMulEquiv f).toMonoidHom.graph ∧
        (uS, uY) ∈ mapSelfEquivSubgroup (sndMap (graph f))) ↔
        (graphFstPullbackMulEquiv f uX, uY) ∈ mapSelfEquivSubgroup (sndMap (graph f)) :=
    ⟨fun ⟨_, huS, hmem⟩ ↦ (MonoidHom.mem_graph.mp huS).symm ▸ hmem,
      fun hmem ↦ ⟨_, MonoidHom.mem_graph.mpr rfl, hmem⟩⟩
  rw [hexists]
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uX
  obtain ⟨hY, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uY
  rw [graphFstPullbackMulEquiv_ofHomotopyEquiv,
    ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff,
    ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff]
  let p₁ : C(↥(graph f), X) := fstMap (graph f)
  let s : C(X, ↥(graph f)) :=
    ⟨(graphFstHomeomorph f).symm, (graphFstHomeomorph f).symm.continuous⟩
  have hp₂s : (sndMap (graph f)).comp s = f := sndMap_comp_graphFstHomeomorph_symm f
  have hfp₁ : f.comp p₁ = sndMap (graph f) := comp_fstMap_graph f
  have hp₁s : p₁.comp s = .id X := by ext x; rfl
  have hlhs : (sndMap (graph f)).comp
      ((((graphFstHomeomorph f).toHomotopyEquiv.trans hX).trans
        (graphFstHomeomorph f).symm.toHomotopyEquiv).toFun) =
      (f.comp hX.toFun).comp p₁ := by
    calc (sndMap (graph f)).comp (s.comp (hX.toFun.comp p₁))
      _ = ((sndMap (graph f)).comp s).comp (hX.toFun.comp p₁) :=
          ((sndMap (graph f)).comp_assoc s (hX.toFun.comp p₁)).symm
      _ = (f.comp hX.toFun).comp p₁ := by rw [hp₂s, f.comp_assoc hX.toFun p₁]
  have hrhs : hY.toFun.comp (sndMap (graph f)) = (hY.toFun.comp f).comp p₁ := by
    rw [← hfp₁, hY.toFun.comp_assoc f p₁]
  rw [hlhs, hrhs]
  constructor
  · intro h
    have hs := h.comp (ContinuousMap.Homotopic.refl s)
    rwa [ContinuousMap.comp_assoc (f.comp hX.toFun) p₁ s,
      ContinuousMap.comp_assoc (hY.toFun.comp f) p₁ s, hp₁s,
      ContinuousMap.comp_id, ContinuousMap.comp_id] at hs
  · exact fun h ↦ h.comp (ContinuousMap.Homotopic.refl p₁)

end SelfEquivCorr

/-- Lax composition inclusion for $\widetilde{\mathcal{E}}$ on topological graph correspondences:
$\widetilde{\mathcal{E}}(\Gamma_g) \mathbin{\copyright} \widetilde{\mathcal{E}}(\Gamma_f) \le
\widetilde{\mathcal{E}}(\Gamma_g \mathbin{\copyright} \Gamma_f)$. -/
theorem fiberDuct_selfEquivCorr_graph_le {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    Papers.arxiv_2605_30835.fiberDuct (selfEquivCorr (graph g)) (selfEquivCorr (graph f)) ≤
      selfEquivCorr (TopCorr.fiberDuct (graph g) (graph f)) := by
  rw [selfEquivCorr_graph, selfEquivCorr_graph, graph_fiberDuct_graph, selfEquivCorr_graph]
  exact fiberDuct_mapSelfEquivSubgroup_le f g

/-- On the diagonal correspondence $\Delta(X) \subseteq X \times X$, $\widetilde{\mathcal{E}}$
evaluates to the diagonal subgroup $\Delta(\mathcal{E}(X))$. -/
@[simp] theorem selfEquivCorr_diagonal (X : Type u₁) [TopologicalSpace X] :
    selfEquivCorr (Set.diagonal X) = Subgroup.diagonal (HomotopySelfEquivGroup X) := by
  rw [← graph_id, selfEquivCorr_graph, mapSelfEquivSubgroup_id]

end TopCorr

namespace TopCorrCat

/-- Object assignment $\widetilde{\mathcal{E}}(X) = \mathcal{E}(X)$ from `TopCorrCat` to
`GroupCorrCat`. -/
@[expose]
def tildeHomotopySelfEquivObj (X : TopCorrCat.{u}) : GroupCorrCat.{u} :=
  ⟨GrpCat.of (HomotopySelfEquivGroup X.as)⟩

@[simp] theorem tildeHomotopySelfEquivObj_as (X : TopCorrCat.{u}) :
    (tildeHomotopySelfEquivObj X).as = GrpCat.of (HomotopySelfEquivGroup X.as) := rfl

/-- 1-morphism assignment $\widetilde{\mathcal{E}}(S) = \mathcal{E}(p_2) \mathbin{\copyright}
\mathcal{E}(p_1)^t$ sending a topological correspondence $S : X \longrightarrow Y$ in `TopCorrCat`
to its induced group correspondence in `GroupCorrCat`. -/
@[expose]
def tildeHomotopySelfEquivMap {X Y : TopCorrCat.{u}} (S : X ⟶ Y) :
    tildeHomotopySelfEquivObj X ⟶ tildeHomotopySelfEquivObj Y :=
  TopCorr.selfEquivCorr S

/-- Categorical factorization $\widetilde{\mathcal{E}}(\Gamma(f)) = \mathcal{E}(f)$ of
`homotopySelfEquivLaxFunctor` through `topGraphFunctor` on `TopCorrCat`. -/
theorem tildeHomotopySelfEquivMap_topGraphFunctor_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    tildeHomotopySelfEquivMap (topGraphFunctor.map f) =
      homotopySelfEquivLaxFunctor.map f.toLoc :=
  TopCorr.selfEquivCorr_graph f.hom

end TopCorrCat

/-- Lax composition inclusion for $\widetilde{\mathcal{E}}$ on 1-morphisms of `TopGraphCorrCat`. -/
theorem TopGraphCorrCat.fiberDuct_selfEquivCorr_le {X Y Z : TopGraphCorrCat.{u}}
    (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    fiberDuct (TopCorr.selfEquivCorr S₂.1) (TopCorr.selfEquivCorr S₁.1) ≤
      TopCorr.selfEquivCorr (TopCorr.fiberDuct S₂.1 S₁.1) := by
  obtain ⟨f, hf⟩ := S₁.2; obtain ⟨g, hg⟩ := S₂.2; rw [hf, hg]
  exact TopCorr.fiberDuct_selfEquivCorr_graph_le f g

/-- The lax functor $\widetilde{\mathcal{E}} : \mathrm{Corr}_{\mathscr{Top}}^{\Gamma} \to
\mathrm{Corr}_{\mathscr{Gr}}$ from the strict 2-category `TopGraphCorrCat` of topological graph
correspondences to `GroupCorrCat`, sending $X \mapsto \mathcal{E}(X)$ and
$S \mapsto \mathcal{E}(p_2) \mathbin{\copyright} \mathcal{E}(p_1)^t$. -/
@[expose]
def topGraphCorrSelfEquivLaxFunctor : TopGraphCorrCat.{u} ⥤ᴸ GroupCorrCat.{u} where
  obj X := ⟨GrpCat.of (HomotopySelfEquivGroup X.as)⟩
  map S := TopCorr.selfEquivCorr S.1
  map₂ {X Y} {_ _} η := eqToHom (congrArg
    (fun S : X ⟶ Y ↦ TopCorr.selfEquivCorr S.1) (TopGraphCorrCat.eq_of_twoHom η))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := homOfLE (TopCorr.selfEquivCorr_diagonal X.as).ge
  mapComp S₁ S₂ := homOfLE (TopGraphCorrCat.fiberDuct_selfEquivCorr_le S₁ S₂)
  mapComp_naturality_left _ _ := Subsingleton.elim _ _
  mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_leftUnitor _ := Subsingleton.elim _ _
  map₂_rightUnitor _ := Subsingleton.elim _ _

@[simp] theorem topGraphCorrSelfEquivLaxFunctor_obj (X : TopGraphCorrCat.{u}) :
    topGraphCorrSelfEquivLaxFunctor.obj X = ⟨GrpCat.of (HomotopySelfEquivGroup X.as)⟩ := rfl

@[simp] theorem topGraphCorrSelfEquivLaxFunctor_map {X Y : TopGraphCorrCat.{u}} (S : X ⟶ Y) :
    topGraphCorrSelfEquivLaxFunctor.map S = TopCorr.selfEquivCorr S.1 := rfl

@[simp] theorem topGraphCorrSelfEquivLaxFunctor_mapId (X : TopGraphCorrCat.{u}) :
    topGraphCorrSelfEquivLaxFunctor.mapId X =
      homOfLE (TopCorr.selfEquivCorr_diagonal X.as).ge := rfl

@[simp] theorem topGraphCorrSelfEquivLaxFunctor_mapComp {X Y Z : TopGraphCorrCat.{u}}
    (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    topGraphCorrSelfEquivLaxFunctor.mapComp S₁ S₂ =
      homOfLE (TopGraphCorrCat.fiberDuct_selfEquivCorr_le S₁ S₂) := rfl

/-- `topGraphCorrSelfEquivLaxFunctor` is strictly unitary on identity graph correspondences. -/
theorem topGraphCorrSelfEquivLaxFunctor_map_id (X : TopGraphCorrCat.{u}) :
    topGraphCorrSelfEquivLaxFunctor.map (𝟙 X) = 𝟙 (topGraphCorrSelfEquivLaxFunctor.obj X) :=
  TopCorr.selfEquivCorr_diagonal X.as

/-- On every 1-morphism of `TopGraphCorrCat`, `topGraphCorrSelfEquivLaxFunctor` agrees with
`TopCorrCat.tildeHomotopySelfEquivMap` applied along the inclusion into `TopCorrCat`. -/
theorem topGraphCorrSelfEquivLaxFunctor_map_eq_tilde {X Y : TopGraphCorrCat.{u}} (S : X ⟶ Y) :
    (topGraphCorrSelfEquivLaxFunctor.map S :
      Subgroup (HomotopySelfEquivGroup X.as × HomotopySelfEquivGroup Y.as)) =
      TopCorrCat.tildeHomotopySelfEquivMap (topGraphCorrInclLaxFunctor.map S) := rfl

/-- Exact factorization $\widetilde{\mathcal{E}} \circ \Gamma = \mathcal{E}$ as lax functors from
`LocallyDiscrete TopCat` to `GroupCorrCat`. -/
theorem topToGraphCorrLaxFunctor_comp_topGraphCorrSelfEquivLaxFunctor :
    topToGraphCorrLaxFunctor.{u}.comp topGraphCorrSelfEquivLaxFunctor.{u} =
      homotopySelfEquivLaxFunctor.{u} :=
  GroupCorrCat.laxFunctor_ext (fun _ ↦ rfl) fun f ↦
    heq_of_eq (show (topToGraphCorrLaxFunctor.comp topGraphCorrSelfEquivLaxFunctor).map f =
      homotopySelfEquivLaxFunctor.map f from TopCorr.selfEquivCorr_graph f.as.hom)

/-! ### 4. Wide subcategory `TopHomotopyEquivCat`, functor `ℰ_*`, and commuting square -/

/-- Object wrapper for the wide subcategory $\mathscr{Top}^{\mathscr{HE}}$ of `TopCat` whose
morphisms are continuous maps admitting two-sided homotopy inverses (`IsHomotopyEquivMap`). -/
@[ext]
structure TopHomotopyEquivCat : Type (u + 1) where
  /-- The underlying bundled topological space in `TopCat`. -/
  as : TopCat.{u}

namespace TopHomotopyEquivCat

@[simp] theorem mk_as (X : TopHomotopyEquivCat.{u}) : ⟨X.as⟩ = X := rfl

/-- `TopHomotopyEquivCat` is inhabited by the discrete empty topological space. -/
instance instInhabited : Inhabited TopHomotopyEquivCat.{u} :=
  ⟨⟨TopCat.discrete.obj PEmpty⟩⟩

/-- Category structure on `TopHomotopyEquivCat` as the wide subcategory of `TopCat` consisting of
homotopy equivalences. -/
instance instCategory : Category.{u} TopHomotopyEquivCat.{u} where
  Hom X Y := {f : X.as ⟶ Y.as // IsHomotopyEquivMap f.hom}
  id X := ⟨𝟙 X.as, IsHomotopyEquivMap.id X.as⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.comp f.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

@[simp] theorem id_val (X : TopHomotopyEquivCat.{u}) : (𝟙 X : X ⟶ X).1 = 𝟙 X.as := rfl
@[simp] theorem comp_val {X Y Z : TopHomotopyEquivCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z).1 = f.1 ≫ g.1 := rfl

/-- Construct a morphism in `TopHomotopyEquivCat` from a bundled homotopy equivalence `e : X ≃ₕ Y`.
-/
@[expose]
def ofHomotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    (⟨TopCat.of X⟩ : TopHomotopyEquivCat.{u}) ⟶ ⟨TopCat.of Y⟩ :=
  ⟨TopCat.ofHom e.toFun, isHomotopyEquivMap_of_homotopyEquiv e⟩

@[simp] theorem ofHomotopyEquiv_val_hom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : (ofHomotopyEquiv e).1.hom = e.toFun := rfl

end TopHomotopyEquivCat

/-- Wide inclusion functor $\mathscr{Top}^{\mathscr{HE}} \hookrightarrow \mathscr{Top}$. -/
@[expose, simps]
def topHomotopyEquivInclFunctor : TopHomotopyEquivCat.{u} ⥤ TopCat.{u} where
  obj X := X.as
  map f := f.1

/-- Promote any 1-categorical functor `F : C ⥤ D` to a strict lax functor between the
corresponding locally discrete bicategories. -/
@[expose]
def functorToLaxFunctor {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    LocallyDiscrete C ⥤ᴸ LocallyDiscrete D where
  obj X := ⟨F.obj X.as⟩
  map f := (F.map f.as).toLoc
  map₂ {X Y} {_ _} η := eqToHom (congrArg
    (fun g : X ⟶ Y ↦ (F.map g.as).toLoc) (LocallyDiscrete.eq_of_hom η))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId X := eqToHom (Discrete.ext (F.map_id X.as).symm)
  mapComp f g := eqToHom (Discrete.ext (F.map_comp f.as g.as).symm)
  mapComp_naturality_left _ _ := Subsingleton.elim _ _
  mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_leftUnitor _ := Subsingleton.elim _ _
  map₂_rightUnitor _ := Subsingleton.elim _ _

@[simp] theorem functorToLaxFunctor_obj {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    (X : LocallyDiscrete C) : (functorToLaxFunctor F).obj X = ⟨F.obj X.as⟩ := rfl

@[simp] theorem functorToLaxFunctor_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    (functorToLaxFunctor F).map f = (F.map f.as).toLoc := rfl

/-- The wide inclusion functor $\mathscr{Top}^{\mathscr{HE}} \hookrightarrow \mathscr{Top}$ viewed
as a strict lax functor between locally discrete bicategories. -/
@[expose]
def topHomotopyEquivInclLaxFunctor :
    LocallyDiscrete TopHomotopyEquivCat.{u} ⥤ᴸ LocallyDiscrete TopCat.{u} :=
  functorToLaxFunctor topHomotopyEquivInclFunctor

@[simp] theorem topHomotopyEquivInclLaxFunctor_obj (X : LocallyDiscrete TopHomotopyEquivCat.{u}) :
    topHomotopyEquivInclLaxFunctor.obj X = ⟨X.as.as⟩ := rfl

@[simp] theorem topHomotopyEquivInclLaxFunctor_map
    {X Y : LocallyDiscrete TopHomotopyEquivCat.{u}} (f : X ⟶ Y) :
    topHomotopyEquivInclLaxFunctor.map f = (f.as.1).toLoc := rfl

/-- The covariant pushforward functor $\mathcal{E}_* : \mathscr{Top}^{\mathscr{HE}} \to
\mathscr{Gr}$ sending a topological space $X$ to $\mathcal{E}(X)$ and a homotopy equivalence
$h : X \to Y$ to conjugation $\mathrm{Ad}_{[h]} : [h_X] \mapsto [h \circ h_X \circ h^{-1}]$. -/
@[expose]
noncomputable def homotopySelfEquivPushforwardFunctor :
    TopHomotopyEquivCat.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (HomotopySelfEquivGroup X.as)
  map h := GrpCat.ofHom h.2.pushforwardHom
  map_id X := by
    ext : 1; exact IsHomotopyEquivMap.pushforwardHom_id X.as (𝟙 X : X ⟶ X).2
  map_comp f g := by
    ext : 1; exact IsHomotopyEquivMap.pushforwardHom_comp f.2 g.2 (f ≫ g).2

@[simp] theorem homotopySelfEquivPushforwardFunctor_obj (X : TopHomotopyEquivCat.{u}) :
    homotopySelfEquivPushforwardFunctor.obj X =
      GrpCat.of (HomotopySelfEquivGroup X.as) := rfl

@[simp] theorem homotopySelfEquivPushforwardFunctor_map
    {X Y : TopHomotopyEquivCat.{u}} (h : X ⟶ Y) :
    (homotopySelfEquivPushforwardFunctor.map h).hom = h.2.pushforwardHom := rfl

/-- The covariant pushforward functor $\mathcal{E}_* : \mathscr{Top}^{\mathscr{HE}} \to
\mathscr{Gr}$ promoted to a lax functor between locally discrete bicategories. -/
@[expose]
noncomputable def homotopySelfEquivPushforwardLaxFunctor :
    LocallyDiscrete TopHomotopyEquivCat.{u} ⥤ᴸ LocallyDiscrete GrpCat.{u} :=
  functorToLaxFunctor homotopySelfEquivPushforwardFunctor

@[simp] theorem homotopySelfEquivPushforwardLaxFunctor_obj
    (X : LocallyDiscrete TopHomotopyEquivCat.{u}) :
    homotopySelfEquivPushforwardLaxFunctor.obj X =
      ⟨homotopySelfEquivPushforwardFunctor.obj X.as⟩ := rfl

@[simp] theorem homotopySelfEquivPushforwardLaxFunctor_map
    {X Y : LocallyDiscrete TopHomotopyEquivCat.{u}} (h : X ⟶ Y) :
    homotopySelfEquivPushforwardLaxFunctor.map h =
      (homotopySelfEquivPushforwardFunctor.map h.as).toLoc := rfl

/-- Upper-right triangle at the morphism level: for every morphism $h : X \longrightarrow Y$ in
`TopHomotopyEquivCat`, $\Gamma_{\mathscr{Gr}}(\mathcal{E}_*(h)) = \mathcal{E}(h)$. -/
theorem groupGraphFunctor_map_homotopySelfEquivPushforwardFunctor_map
    {X Y : TopHomotopyEquivCat.{u}} (h : X ⟶ Y) :
    (homotopySelfEquivPushforwardFunctor ⋙ groupGraphFunctor).map h =
      homotopySelfEquivLaxFunctor.map (topHomotopyEquivInclFunctor.map h).toLoc :=
  h.2.mapSelfEquivSubgroup_eq_graph.symm

/-- Upper-right triangle of lax functors:
$\Gamma_{\mathscr{Gr}} \circ \mathcal{E}_* = \mathcal{E}|_{\mathscr{Top}^{\mathscr{HE}}}$ as lax
functors `LocallyDiscrete TopHomotopyEquivCat ⥤ᴸ GroupCorrCat`. -/
theorem homotopySelfEquivPushforward_comp_groupGraphLaxFunctor :
    homotopySelfEquivPushforwardLaxFunctor.{u}.comp groupGraphLaxFunctor.{u} =
      topHomotopyEquivInclLaxFunctor.{u}.comp homotopySelfEquivLaxFunctor.{u} :=
  GroupCorrCat.laxFunctor_ext (fun _ ↦ rfl) fun h ↦
    heq_of_eq (show (homotopySelfEquivPushforwardLaxFunctor.comp groupGraphLaxFunctor).map h =
      (topHomotopyEquivInclLaxFunctor.comp homotopySelfEquivLaxFunctor).map h from
        h.as.2.mapSelfEquivSubgroup_eq_graph.symm)

/-- Lower-left triangle of lax functors: restricting $\widetilde{\mathcal{E}} \circ
\Gamma_{\mathscr{Top}}$ to `TopHomotopyEquivCat` equals
$\mathcal{E}|_{\mathscr{Top}^{\mathscr{HE}}}$. -/
theorem topHomotopyEquivIncl_comp_topGraphCorrSelfEquivLaxFunctor :
    (topHomotopyEquivInclLaxFunctor.{u}.comp topToGraphCorrLaxFunctor.{u}).comp
      topGraphCorrSelfEquivLaxFunctor.{u} =
      topHomotopyEquivInclLaxFunctor.{u}.comp homotopySelfEquivLaxFunctor.{u} :=
  GroupCorrCat.laxFunctor_ext (fun _ ↦ rfl) fun h ↦
    heq_of_eq (show ((topHomotopyEquivInclLaxFunctor.comp topToGraphCorrLaxFunctor).comp
        topGraphCorrSelfEquivLaxFunctor).map h =
      (topHomotopyEquivInclLaxFunctor.comp homotopySelfEquivLaxFunctor).map h from
        TopCorr.selfEquivCorr_graph h.as.1.hom)

/-- Full outer square on `TopCorrCat`: for every morphism $h : X \longrightarrow Y$ in
`TopHomotopyEquivCat`, $\Gamma_{\mathscr{Gr}}(\mathcal{E}_*(h)) =
\widetilde{\mathcal{E}}(\Gamma_{\mathscr{Top}}(h))$. -/
theorem groupGraphFunctor_pushforward_eq_tildeHomotopySelfEquivMap
    {X Y : TopHomotopyEquivCat.{u}} (h : X ⟶ Y) :
    (homotopySelfEquivPushforwardFunctor ⋙ groupGraphFunctor).map h =
      TopCorrCat.tildeHomotopySelfEquivMap
        ((topHomotopyEquivInclFunctor ⋙ topGraphFunctor).map h) :=
  (h.2.mapSelfEquivSubgroup_eq_graph.symm).trans
    (TopCorr.selfEquivCorr_graph h.1.hom).symm

/-- Full commuting square of lax functors from `LocallyDiscrete TopHomotopyEquivCat` to
`GroupCorrCat`: $\Gamma_{\mathscr{Gr}} \circ \mathcal{E}_* =
\widetilde{\mathcal{E}} \circ \Gamma_{\mathscr{Top}}|_{\mathscr{Top}^{\mathscr{HE}}}$. -/
theorem pushforward_comp_groupGraph_eq_topToGraphCorr_comp_selfEquiv :
    homotopySelfEquivPushforwardLaxFunctor.{u}.comp groupGraphLaxFunctor.{u} =
      (topHomotopyEquivInclLaxFunctor.{u}.comp topToGraphCorrLaxFunctor.{u}).comp
        topGraphCorrSelfEquivLaxFunctor.{u} :=
  homotopySelfEquivPushforward_comp_groupGraphLaxFunctor.trans
    topHomotopyEquivIncl_comp_topGraphCorrSelfEquivLaxFunctor.symm

end Papers.arxiv_2605_30835
