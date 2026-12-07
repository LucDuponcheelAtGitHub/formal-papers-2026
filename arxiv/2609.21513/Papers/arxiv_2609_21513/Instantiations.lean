module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_21513.ComparisonTheorem
public import Papers.arxiv_2609_21513.ProPCoproduct
public import Papers.arxiv_2609_21513.ProunipotentCategory
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Categorical Instantiations and Applications for Prounipotent and Pro-p Groups

This module instantiates the categorical framework `ContinuousResolutionCat` on both primary
categories of `arXiv:2609.21513v2`, proves the Section 5 projectives-cover theorem in
characteristic zero, and constructs non-degenerate intended-domain instantiations:

* `freeProunipotentObj k S` (`\exp(\widehat{\mathbb L}(k^S))`) and `prounipotentResolutionCat k`
  on `ProunipotentGrpCat.{u} k` (`[Field k] [CharZero k]`).
* `ProPGrpCat.forgetGrp p` and `proPResolutionCat p` on `ProPGrpCat.{u} p`.
* `exists_surjective_freeProunipotentObj`: every prounipotent group `U` over a field `k` of
  characteristic zero admits a continuous surjective morphism `freeProunipotentObj k U.lie ⟶ U`
  (Section 5 projectives cover).
* Concrete end-to-end instantiations of Theorem 4.2 and Corollary
  5.1 on `prounipotentResolutionCat ℚ` and `proPResolutionCat 2`, together with
  non-commutativity and `[Nontrivial]` witnesses on `freeProPObj 2 Bool` and
  `ProunipotentExp ℚ (CompletedFreeLie ℚ (Bool → ℚ))`.

## Main definitions

* `Papers.arxiv_2609_21513.freeProunipotentObj` and
  `Papers.arxiv_2609_21513.freeProunipotentGen`: free prounipotent group `F_k(S)` and its
  canonical generators `\exp(e_s)`.
* `Papers.arxiv_2609_21513.prounipotentResolutionCat`: `ContinuousResolutionCat` instance on
  `ProunipotentGrpCat.{u} k` (`[Field k] [CharZero k]`).
* `Papers.arxiv_2609_21513.ProPGrpCat.forgetGrp` and
  `Papers.arxiv_2609_21513.proPResolutionCat`: underlying group functor and
  `ContinuousResolutionCat` instance on `ProPGrpCat.{u} p`.

## Main results

* `Papers.arxiv_2609_21513.exists_surjective_freeProunipotentObj`: every prounipotent group `U`
  over a field `k` of characteristic zero admits a continuous surjective morphism
  `freeProunipotentObj k U.lie ⟶ U` (Section 5 projectives cover).
* `Papers.arxiv_2609_21513.prounipotent_comparison_const_bool` and
  `Papers.arxiv_2609_21513.proP_comparison_const_bool`: concrete end-to-end instantiations of
  Theorem 4.2 and Corollary 5.1 on `ProunipotentGrpCat ℚ` and
  `ProPGrpCat 2`.
* `Papers.arxiv_2609_21513.freeProPObj_two_bool_not_comm` and
  `Papers.arxiv_2609_21513.prounipotentFree_rat_bool_not_comm`: non-commutativity and
  `[Nontrivial]` witnesses for free pro-`2` and free rational prounipotent groups on two
  generators.

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 1 (`\mathcal{C}`, `F_p(S)`, `F_k(S)`, Equation (1)):
    `freeProunipotentObj`, `prounipotentResolutionCat`, `proPResolutionCat`.
  - Section 2 (Proposition 2.3): `freeProunipotentObj_projective`,
    `prounipotentResolutionCat`, `proPResolutionCat`.
  - Section 4–5 (Theorem 4.2, Corollary 5.1,
    `\widehat{\mathbb L}(\mathfrak u)` and `F_k(S) \twoheadrightarrow U`):
    `exists_surjective_freeProunipotentObj`, `prounipotent_comparison_const_bool`,
    `proP_comparison_const_bool`.
-/

public section

namespace Papers.arxiv_2609_21513

open CategoryTheory

universe u v w

/-! ### Free prounipotent objects `F_k(S) = \exp(\widehat{\mathbb L}(k^S))` -/

section FreeProunipotent

/-- The product topology on `S → k` over discrete `k`. -/
@[expose, instance_reducible]
def piDiscreteFieldTopology (k : Type u) (S : Type v) : TopologicalSpace (S → k) :=
  @Pi.topologicalSpace S (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k)

lemma discreteField_isTopologicalAddGroup (k : Type u) [AddGroup k] :
    @IsTopologicalAddGroup k (discreteFieldTopology k) _ := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  exact { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }

lemma piDiscreteField_isTopologicalAddGroup (k : Type u) [AddGroup k] (S : Type v) :
    @IsTopologicalAddGroup (S → k) (piDiscreteFieldTopology k S) _ := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  infer_instance

/-- The free prounipotent group `F_k(S) = \exp(\widehat{\mathbb L}(k^S))` in
`ProunipotentGrpCat.{u} k`. -/
@[expose]
noncomputable def freeProunipotentObj (k : Type u) [Field k] (S : Type u) :
    ProunipotentGrpCat.{u} k :=
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  { lie := CompletedFreeLie k (S → k)
    lieRing := inferInstance
    lieAlgebra := inferInstance
    topologicalSpace := inferInstance
    isPronilpotent := CompletedFreeLie.isPronilpotentLieAlg k (S → k) }

/-- Canonical Lie algebra generator `e_s` in `(freeProunipotentObj k S).lie`. -/
@[expose]
noncomputable def freeProunipotentLieGen (k : Type u) [Field k] {S : Type u} (s : S) :
    (freeProunipotentObj k S).lie :=
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  CompletedFreeLie.of k (S → k) fun t ↦ by classical exact if t = s then 1 else 0

private lemma freeProunipotentLieGen_eq_of (k : Type u) [Field k] {S : Type u} [DecidableEq S]
    (s : S) :
    freeProunipotentLieGen k s =
      @CompletedFreeLie.of k _ (S → k) _ _ (piDiscreteFieldTopology k S) (Pi.single s 1) := by
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  change CompletedFreeLie.of k (S → k) _ = CompletedFreeLie.of k (S → k) _
  congr 1; ext t; by_cases hts : t = s <;> simp [hts]

/-- Canonical generator `\exp(e_s)` in
`(ProunipotentGrpCat.forgetGrp k).obj (freeProunipotentObj k S)`. -/
@[expose]
noncomputable def freeProunipotentGen (k : Type u) [Field k] [CharZero k] {S : Type u} (s : S) :
    (ProunipotentGrpCat.forgetGrp k).obj (freeProunipotentObj k S) :=
  ProunipotentExp.exp k (freeProunipotentObj k S).lie (freeProunipotentObj k S).isPronilpotent
    (freeProunipotentLieGen k s)

private theorem dense_finiteSupport_pi_field (k : Type u) [Field k] (S : Type u) :
    @Dense (S → k) (piDiscreteFieldTopology k S)
      { v : S → k | Set.Finite (Function.support v) } := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  rw [dense_iff_inter_open]
  rintro U hU ⟨v₀, hv₀⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨F, P, hP0, hFP⟩ := hU v₀ hv₀
  let v₁ : S → k := fun s ↦ if s ∈ F then v₀ s else 0
  refine ⟨v₁, ⟨hFP fun s hs ↦ ?_, ?_⟩⟩
  · have hs' : s ∈ F := Finset.mem_coe.mp hs
    simp only [v₁, hs', ↓reduceIte]
    exact (hP0 s hs').2
  · refine F.finite_toSet.subset fun s hs ↦ ?_
    rw [Finset.mem_coe]
    by_contra hsF
    have h0 : v₁ s = 0 := by simp [v₁, hsF]
    exact hs h0

theorem freeProunipotentObj_hom_ext {k : Type u} [Field k] [CharZero k]
    {S : Type u} {U : ProunipotentGrpCat.{u} k} {f g : freeProunipotentObj k S ⟶ U}
    (h : ∀ s : S,
      (ProunipotentGrpCat.forgetGrp k).map f (freeProunipotentGen k s) =
      (ProunipotentGrpCat.forgetGrp k).map g (freeProunipotentGen k s)) : f = g := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  have _ : T2Space U.lie := U.isPronilpotent.2.2.1
  have hsingle : ∀ s : S,
      f.1 (CompletedFreeLie.of k (S → k) (Pi.single s 1)) =
      g.1 (CompletedFreeLie.of k (S → k) (Pi.single s 1)) := by
    intro s
    have hs := h s
    change ProunipotentExp.map f.1 f.2 (freeProunipotentGen k s) =
      ProunipotentExp.map g.1 g.2 (freeProunipotentGen k s) at hs
    rw [freeProunipotentGen, ProunipotentExp.map_exp _ U.isPronilpotent,
      ProunipotentExp.map_exp _ U.isPronilpotent] at hs
    have hinj := (ProunipotentExp.expEquiv k U.lie U.isPronilpotent).injective hs
    rw [freeProunipotentLieGen_eq_of] at hinj
    exact hinj
  have hfin : ∀ v : S → k, Set.Finite (Function.support v) →
      f.1 (CompletedFreeLie.of k (S → k) v) = g.1 (CompletedFreeLie.of k (S → k) v) := by
    intro v hv
    let F : Finset S := hv.toFinset
    have hvsum : v = ∑ s ∈ F, v s • Pi.single s (1 : k) := by
      ext s
      rw [Finset.sum_apply]
      by_cases hs : s ∈ F
      · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts])
          (fun h ↦ absurd hs h)]
        simp
      · have hv0 : v s = 0 := by
          simpa [F] using hs
        rw [hv0, Finset.sum_eq_zero fun t _ ↦ by
          by_cases hts : t = s
          · subst hts; simp [hv0]
          · simp [hts]]
    rw [hvsum, map_sum (CompletedFreeLie.of k (S → k))]
    let f' : CompletedFreeLie k (S → k) →ₗ⁅k⁆ U.lie := f.1
    let g' : CompletedFreeLie k (S → k) →ₗ⁅k⁆ U.lie := g.1
    change f' (∑ x ∈ F, CompletedFreeLie.of k (S → k) (v x • Pi.single x 1)) =
      g' (∑ x ∈ F, CompletedFreeLie.of k (S → k) (v x • Pi.single x 1))
    rw [map_sum f', map_sum g']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    exact congrArg (v s • ·) (hsingle s)
  have hof : ∀ x : S → k,
      f.1 (CompletedFreeLie.of k (S → k) x) = g.1 (CompletedFreeLie.of k (S → k) x) :=
    fun x ↦ congrFun ((dense_finiteSupport_pi_field k S).denseRange_val.equalizer
      (f.2.comp (CompletedFreeLie.continuous_of k (S → k)))
      (g.2.comp (CompletedFreeLie.continuous_of k (S → k)))
      (funext fun ⟨v, hv⟩ ↦ hfin v hv)) x
  apply Subtype.ext
  exact CompletedFreeLie.eq_of_eq_on_of k (S → k) f.2 g.2 hof

/-- Canonical isomorphism `freeProunipotentObj k S ≅ freeProunipotentObj k T` induced by `S ≃ T`. -/
noncomputable def freeProunipotentObjCongr (k : Type u) [Field k] {S T : Type u} (e : S ≃ T) :
    freeProunipotentObj k S ≅ freeProunipotentObj k T :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  let _ : TopologicalSpace (T → k) := piDiscreteFieldTopology k T
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  have _ : IsTopologicalAddGroup (T → k) := piDiscreteField_isTopologicalAddGroup k T
  let pre : (S → k) →ₗ[k] (T → k) :=
    { toFun := fun x ↦ x ∘ e.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let preInv : (T → k) →ₗ[k] (S → k) :=
    { toFun := fun y ↦ y ∘ e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpre : Continuous pre := continuous_pi fun t ↦ continuous_apply (e.symm t)
  have hpreInv : Continuous preInv := continuous_pi fun s ↦ continuous_apply (e s)
  { hom := ⟨CompletedFreeLie.map pre hpre, CompletedFreeLie.continuous_map pre hpre⟩
    inv := ⟨CompletedFreeLie.map preInv hpreInv, CompletedFreeLie.continuous_map preInv hpreInv⟩
    hom_inv_id := Subtype.ext <|
      @CompletedFreeLie.eq_of_eq_on_of k _ (S → k) _ _ (piDiscreteFieldTopology k S)
        (freeProunipotentObj k S).lie (freeProunipotentObj k S).lieRing
        (freeProunipotentObj k S).lieAlgebra (freeProunipotentObj k S).topologicalSpace
        (freeProunipotentObj k S).isPronilpotent.2.2.1 _ _
        ((CompletedFreeLie.continuous_map preInv hpreInv).comp
          (CompletedFreeLie.continuous_map pre hpre)) continuous_id fun x ↦ by
        change CompletedFreeLie.map preInv hpreInv (CompletedFreeLie.map pre hpre _) = _
        simp [pre, preInv, Function.comp_def]; rfl
    inv_hom_id := Subtype.ext <|
      @CompletedFreeLie.eq_of_eq_on_of k _ (T → k) _ _ (piDiscreteFieldTopology k T)
        (freeProunipotentObj k T).lie (freeProunipotentObj k T).lieRing
        (freeProunipotentObj k T).lieAlgebra (freeProunipotentObj k T).topologicalSpace
        (freeProunipotentObj k T).isPronilpotent.2.2.1 _ _
        ((CompletedFreeLie.continuous_map pre hpre).comp
          (CompletedFreeLie.continuous_map preInv hpreInv)) continuous_id fun y ↦ by
        change CompletedFreeLie.map pre hpre (CompletedFreeLie.map preInv hpreInv _) = _
        simp [pre, preInv, Function.comp_def]; rfl }

theorem freeProunipotentObjCongr_gen (k : Type u) [Field k] [CharZero k]
    {S T : Type u} (e : S ≃ T) (s : S) :
    (ProunipotentGrpCat.forgetGrp k).map (freeProunipotentObjCongr k e).hom
      (freeProunipotentGen k s) = freeProunipotentGen k (e s) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  let _ : TopologicalSpace (T → k) := piDiscreteFieldTopology k T
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  have _ : IsTopologicalAddGroup (T → k) := piDiscreteField_isTopologicalAddGroup k T
  let pre : (S → k) →ₗ[k] (T → k) :=
    { toFun := fun x ↦ x ∘ e.symm, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpre : Continuous pre := continuous_pi fun t ↦ continuous_apply (e.symm t)
  change ProunipotentExp.map _ _ (freeProunipotentGen k s) = freeProunipotentGen k (e s)
  rw [freeProunipotentGen, freeProunipotentGen,
    ProunipotentExp.map_exp _ (freeProunipotentObj k T).isPronilpotent]
  congr 1
  rw [freeProunipotentLieGen_eq_of, freeProunipotentLieGen_eq_of]
  change CompletedFreeLie.map pre hpre (CompletedFreeLie.of k (S → k) (Pi.single s 1)) =
    CompletedFreeLie.of k (T → k) (Pi.single (e s) 1)
  rw [CompletedFreeLie.map_of pre hpre]
  congr 1
  ext t
  by_cases hts : t = e s
  · subst hts; simp [pre]
  · have hne : e.symm t ≠ s := fun h ↦ hts (by rw [← h, e.apply_symm_apply])
    simp [pre, hts, hne, Function.comp_apply]

/-- Left coordinate inclusion `(S₁ → k) →ₗ[k] (S₁ ⊕ S₂ → k)`. -/
def inlLin (k : Type u) [Field k] (S₁ S₂ : Type v) :
    (S₁ → k) →ₗ[k] (S₁ ⊕ S₂ → k) where
  toFun x := Sum.elim x 0
  map_add' _ _ := by ext (a | b) <;> simp
  map_smul' _ _ := by ext (a | b) <;> simp

/-- Right coordinate inclusion `(S₂ → k) →ₗ[k] (S₁ ⊕ S₂ → k)`. -/
def inrLin (k : Type u) [Field k] (S₁ S₂ : Type v) :
    (S₂ → k) →ₗ[k] (S₁ ⊕ S₂ → k) where
  toFun y := Sum.elim 0 y
  map_add' _ _ := by ext (a | b) <;> simp
  map_smul' _ _ := by ext (a | b) <;> simp

theorem continuous_inlLin (k : Type u) [Field k] (S₁ S₂ : Type v) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    Continuous (inlLin k S₁ S₂) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  refine continuous_pi fun p ↦ ?_
  rcases p with a | b
  · exact continuous_apply a
  · exact continuous_const

theorem continuous_inrLin (k : Type u) [Field k] (S₁ S₂ : Type v) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    Continuous (inrLin k S₁ S₂) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  refine continuous_pi fun p ↦ ?_
  rcases p with a | b
  · exact continuous_const
  · exact continuous_apply b

/-- Left coproduct inclusion `\widehat{\mathbb L}(k^{S₁}) → \widehat{\mathbb L}(k^{S₁ ⊕ S₂})`. -/
noncomputable def lieCoprodInl (k : Type u) [Field k] (S₁ S₂ : Type v) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    CompletedFreeLie k (S₁ → k) →ₗ⁅k⁆ CompletedFreeLie k (S₁ ⊕ S₂ → k) :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ → k) := piDiscreteField_isTopologicalAddGroup k S₁
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  CompletedFreeLie.map (inlLin k S₁ S₂) (continuous_inlLin k S₁ S₂)

/-- Right coproduct inclusion `\widehat{\mathbb L}(k^{S₂}) → \widehat{\mathbb L}(k^{S₁ ⊕ S₂})`. -/
noncomputable def lieCoprodInr (k : Type u) [Field k] (S₁ S₂ : Type v) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    CompletedFreeLie k (S₂ → k) →ₗ⁅k⁆ CompletedFreeLie k (S₁ ⊕ S₂ → k) :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₂ → k) := piDiscreteField_isTopologicalAddGroup k S₂
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  CompletedFreeLie.map (inrLin k S₁ S₂) (continuous_inrLin k S₁ S₂)

theorem continuous_lieCoprodInl (k : Type u) [Field k] (S₁ S₂ : Type v) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    Continuous (lieCoprodInl k S₁ S₂) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ → k) := piDiscreteField_isTopologicalAddGroup k S₁
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  unfold lieCoprodInl
  exact CompletedFreeLie.continuous_map (inlLin k S₁ S₂) (continuous_inlLin k S₁ S₂)

theorem continuous_lieCoprodInr (k : Type u) [Field k] (S₁ S₂ : Type v) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    Continuous (lieCoprodInr k S₁ S₂) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₂ → k) := piDiscreteField_isTopologicalAddGroup k S₂
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  unfold lieCoprodInr
  exact CompletedFreeLie.continuous_map (inrLin k S₁ S₂) (continuous_inrLin k S₁ S₂)

/-- Linear map inducing the binary coproduct extension from `CompletedFreeLie k (S₁ → k)`
and `CompletedFreeLie k (S₂ → k)` into `𝔲`. -/
noncomputable def lieCoprodLiftLin (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    (f₁ : @CompletedFreeLie k _ (S₁ → k) _ _ (piDiscreteFieldTopology k S₁) →ₗ⁅k⁆ 𝔲)
    (f₂ : @CompletedFreeLie k _ (S₂ → k) _ _ (piDiscreteFieldTopology k S₂) →ₗ⁅k⁆ 𝔲) :
    (S₁ ⊕ S₂ → k) →ₗ[k] 𝔲 :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ → k) := piDiscreteField_isTopologicalAddGroup k S₁
  have _ : IsTopologicalAddGroup (S₂ → k) := piDiscreteField_isTopologicalAddGroup k S₂
  let proj₁ : (S₁ ⊕ S₂ → k) →ₗ[k] (S₁ → k) :=
    { toFun := fun g ↦ g ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let proj₂ : (S₁ ⊕ S₂ → k) →ₗ[k] (S₂ → k) :=
    { toFun := fun g ↦ g ∘ Sum.inr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (f₁.toLinearMap.comp ((CompletedFreeLie.of k (S₁ → k)).comp proj₁)) +
    (f₂.toLinearMap.comp ((CompletedFreeLie.of k (S₂ → k)).comp proj₂))

theorem continuous_lieCoprodLiftLin (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f₁ : @CompletedFreeLie k _ (S₁ → k) _ _ (piDiscreteFieldTopology k S₁) →ₗ⁅k⁆ 𝔲)
    (f₂ : @CompletedFreeLie k _ (S₂ → k) _ _ (piDiscreteFieldTopology k S₂) →ₗ⁅k⁆ 𝔲)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    Continuous (lieCoprodLiftLin k f₁ f₂) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ → k) := piDiscreteField_isTopologicalAddGroup k S₁
  have _ : IsTopologicalAddGroup (S₂ → k) := piDiscreteField_isTopologicalAddGroup k S₂
  have _ : ContinuousAdd 𝔲 := h𝔲.1.toContinuousAdd
  exact (hf₁.comp ((CompletedFreeLie.continuous_of k (S₁ → k)).comp
      (continuous_pi fun s₁ ↦ continuous_apply (Sum.inl s₁)))).add
    (hf₂.comp ((CompletedFreeLie.continuous_of k (S₂ → k)).comp
      (continuous_pi fun s₂ ↦ continuous_apply (Sum.inr s₂))))

/-- Universal coproduct extension from `CompletedFreeLie k (S₁ → k)` and
`CompletedFreeLie k (S₂ → k)` into a pronilpotent `k`-Lie algebra `𝔲`. -/
noncomputable def lieCoprodLift (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f₁ : @CompletedFreeLie k _ (S₁ → k) _ _ (piDiscreteFieldTopology k S₁) →ₗ⁅k⁆ 𝔲)
    (f₂ : @CompletedFreeLie k _ (S₂ → k) _ _ (piDiscreteFieldTopology k S₂) →ₗ⁅k⁆ 𝔲)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    CompletedFreeLie k (S₁ ⊕ S₂ → k) →ₗ⁅k⁆ 𝔲 :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  CompletedFreeLie.lift h𝔲 (lieCoprodLiftLin k f₁ f₂)
    (continuous_lieCoprodLiftLin k h𝔲 f₁ f₂ hf₁ hf₂)

theorem continuous_lieCoprodLift (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f₁ : @CompletedFreeLie k _ (S₁ → k) _ _ (piDiscreteFieldTopology k S₁) →ₗ⁅k⁆ 𝔲)
    (f₂ : @CompletedFreeLie k _ (S₂ → k) _ _ (piDiscreteFieldTopology k S₂) →ₗ⁅k⁆ 𝔲)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    Continuous (lieCoprodLift k h𝔲 f₁ f₂ hf₁ hf₂) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  unfold lieCoprodLift
  exact CompletedFreeLie.continuous_lift h𝔲 (lieCoprodLiftLin k f₁ f₂)
    (continuous_lieCoprodLiftLin k h𝔲 f₁ f₂ hf₁ hf₂)

theorem lieCoprodLift_comp_inl (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f₁ : @CompletedFreeLie k _ (S₁ → k) _ _ (piDiscreteFieldTopology k S₁) →ₗ⁅k⁆ 𝔲)
    (f₂ : @CompletedFreeLie k _ (S₂ → k) _ _ (piDiscreteFieldTopology k S₂) →ₗ⁅k⁆ 𝔲)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    (lieCoprodLift k h𝔲 f₁ f₂ hf₁ hf₂).comp (lieCoprodInl k S₁ S₂) = f₁ := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ → k) := piDiscreteField_isTopologicalAddGroup k S₁
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  refine CompletedFreeLie.eq_of_eq_on_of k (S₁ → k)
    ((continuous_lieCoprodLift k h𝔲 f₁ f₂ hf₁ hf₂).comp
      (continuous_lieCoprodInl k S₁ S₂)) hf₁ fun x ↦ ?_
  dsimp only [lieCoprodLift, lieCoprodInl]
  rw [LieHom.comp_apply, CompletedFreeLie.map_of, CompletedFreeLie.lift_of]
  have hzero : (fun _ : S₂ ↦ (0 : k)) = 0 := rfl
  simp [lieCoprodLiftLin, inlLin, Function.comp_def, hzero]

theorem lieCoprodLift_comp_inr (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f₁ : @CompletedFreeLie k _ (S₁ → k) _ _ (piDiscreteFieldTopology k S₁) →ₗ⁅k⁆ 𝔲)
    (f₂ : @CompletedFreeLie k _ (S₂ → k) _ _ (piDiscreteFieldTopology k S₂) →ₗ⁅k⁆ 𝔲)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
    let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
    (lieCoprodLift k h𝔲 f₁ f₂ hf₁ hf₂).comp (lieCoprodInr k S₁ S₂) = f₂ := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₂ → k) := piDiscreteField_isTopologicalAddGroup k S₂
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  refine CompletedFreeLie.eq_of_eq_on_of k (S₂ → k)
    ((continuous_lieCoprodLift k h𝔲 f₁ f₂ hf₁ hf₂).comp
      (continuous_lieCoprodInr k S₁ S₂)) hf₂ fun y ↦ ?_
  dsimp only [lieCoprodLift, lieCoprodInr]
  rw [LieHom.comp_apply, CompletedFreeLie.map_of, CompletedFreeLie.lift_of]
  have hzero : (fun _ : S₁ ↦ (0 : k)) = 0 := rfl
  simp [lieCoprodLiftLin, inrLin, Function.comp_def, hzero]

theorem lieCoprod_uniq (k : Type u) [Field k] {S₁ S₂ : Type v}
    {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲] [TopologicalSpace 𝔲]
    (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    {F G : @CompletedFreeLie k _ (S₁ ⊕ S₂ → k) _ _
      (piDiscreteFieldTopology k (S₁ ⊕ S₂)) →ₗ⁅k⁆ 𝔲}
    (hF : Continuous F) (hG : Continuous G)
    (h₁ : F.comp (lieCoprodInl k S₁ S₂) = G.comp (lieCoprodInl k S₁ S₂))
    (h₂ : F.comp (lieCoprodInr k S₁ S₂) = G.comp (lieCoprodInr k S₁ S₂)) :
    F = G := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ → k) := piDiscreteField_isTopologicalAddGroup k S₁
  have _ : IsTopologicalAddGroup (S₂ → k) := piDiscreteField_isTopologicalAddGroup k S₂
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  refine CompletedFreeLie.eq_of_eq_on_of k (S₁ ⊕ S₂ → k) hF hG fun x ↦ ?_
  have hx : x = inlLin k S₁ S₂ (x ∘ Sum.inl) + inrLin k S₁ S₂ (x ∘ Sum.inr) := by
    ext (a | b) <;> simp [inlLin, inrLin]
  have h1x := DFunLike.congr_fun h₁ (CompletedFreeLie.of k (S₁ → k) (x ∘ Sum.inl))
  have h2x := DFunLike.congr_fun h₂ (CompletedFreeLie.of k (S₂ → k) (x ∘ Sum.inr))
  dsimp only [lieCoprodInl, lieCoprodInr, LieHom.comp_apply] at h1x h2x
  rw [CompletedFreeLie.map_of] at h1x h2x
  conv_lhs => rw [hx, map_add, map_add]
  conv_rhs => rw [hx, map_add, map_add]
  rw [h1x, h2x]

/-- Binary partition isomorphism `F_k(S₁ ⊕ S₂) ≅ F_k(S₁) ⨿ F_k(S₂)` (Equation (1)). -/
noncomputable def freeProunipotentObjSumIso (k : Type u) [Field k] (S₁ S₂ : Type u) :
    freeProunipotentObj k (S₁ ⊕ S₂) ≅
      prounipotentCoprodObj (freeProunipotentObj k S₁) (freeProunipotentObj k S₂) :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  let U₁ := freeProunipotentObj k S₁
  let U₂ := freeProunipotentObj k S₂
  let X₀ := freeProunipotentObj k (S₁ ⊕ S₂)
  let cop := prounipotentCoprodObj U₁ U₂
  let inl₁ := prounipotentCoprodInl U₁ U₂
  let inr₂ := prounipotentCoprodInr U₁ U₂
  let h := lieCoprodLift k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2
  let fInl : U₁ ⟶ X₀ := ⟨lieCoprodInl k S₁ S₂, continuous_lieCoprodInl k S₁ S₂⟩
  let fInr : U₂ ⟶ X₀ := ⟨lieCoprodInr k S₁ S₂, continuous_lieCoprodInr k S₁ S₂⟩
  let inv : cop ⟶ X₀ := prounipotentCoprodDesc fInl fInr
  { hom := ⟨h, continuous_lieCoprodLift k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2⟩
    inv := inv
    hom_inv_id := by
      have hcomp₁ : (inv.1.comp h).comp (lieCoprodInl k S₁ S₂) =
          inv.1.comp (h.comp (lieCoprodInl k S₁ S₂)) := LieHom.ext fun _ ↦ rfl
      have hcomp₂ : (inv.1.comp h).comp (lieCoprodInr k S₁ S₂) =
          inv.1.comp (h.comp (lieCoprodInr k S₁ S₂)) := LieHom.ext fun _ ↦ rfl
      have hl : h.comp (lieCoprodInl k S₁ S₂) = inl₁.1 :=
        lieCoprodLift_comp_inl k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2
      have hr : h.comp (lieCoprodInr k S₁ S₂) = inr₂.1 :=
        lieCoprodLift_comp_inr k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2
      have h1 : (inv.1.comp h).comp (lieCoprodInl k S₁ S₂) =
          LieHom.id.comp (lieCoprodInl k S₁ S₂) := by
        rw [hcomp₁, hl]
        exact congrArg (fun m : U₁ ⟶ X₀ ↦ m.1) (prounipotentCoprodInl_desc fInl fInr)
      have h2 : (inv.1.comp h).comp (lieCoprodInr k S₁ S₂) =
          LieHom.id.comp (lieCoprodInr k S₁ S₂) := by
        rw [hcomp₂, hr]
        exact congrArg (fun m : U₂ ⟶ X₀ ↦ m.1) (prounipotentCoprodInr_desc fInl fInr)
      have hcont : Continuous (inv.1.comp h) :=
        inv.2.comp (continuous_lieCoprodLift k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2)
      apply Subtype.ext
      exact lieCoprod_uniq k X₀.isPronilpotent hcont continuous_id h1 h2
    inv_hom_id := by
      apply prounipotentCoprod_hom_ext
      · rw [← Category.assoc, prounipotentCoprodInl_desc, Category.comp_id]
        exact Subtype.ext
          (lieCoprodLift_comp_inl k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2)
      · rw [← Category.assoc, prounipotentCoprodInr_desc, Category.comp_id]
        exact Subtype.ext
          (lieCoprodLift_comp_inr k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2) }

theorem freeProunipotentObjSumIso_inl (k : Type u) [Field k] [CharZero k] (S₁ S₂ : Type u)
    (s₁ : S₁) :
    (ProunipotentGrpCat.forgetGrp k).map (freeProunipotentObjSumIso k S₁ S₂).hom
      (freeProunipotentGen k (Sum.inl s₁)) =
      (ProunipotentGrpCat.forgetGrp k).map
        (prounipotentCoprodInl (freeProunipotentObj k S₁) (freeProunipotentObj k S₂))
        (freeProunipotentGen k s₁) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₁ → k) := piDiscreteFieldTopology k S₁
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  let cop := prounipotentCoprodObj (freeProunipotentObj k S₁) (freeProunipotentObj k S₂)
  let inl₁ := prounipotentCoprodInl (freeProunipotentObj k S₁) (freeProunipotentObj k S₂)
  let inr₂ := prounipotentCoprodInr (freeProunipotentObj k S₁) (freeProunipotentObj k S₂)
  have hcomp := lieCoprodLift_comp_inl k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2
  have hι₁_gen :
      lieCoprodInl k S₁ S₂ (CompletedFreeLie.of k (S₁ → k) (Pi.single s₁ 1)) =
        CompletedFreeLie.of k (S₁ ⊕ S₂ → k) (Pi.single (Sum.inl s₁) 1) := by
    dsimp only [lieCoprodInl]
    rw [CompletedFreeLie.map_of]
    congr 1
    ext p
    rcases p with a | b
    · by_cases ha : a = s₁ <;> simp [inlLin, ha]
    · simp [inlLin]
  have hlie :
      (freeProunipotentObjSumIso k S₁ S₂).hom.1
        (freeProunipotentLieGen k (Sum.inl s₁)) =
      inl₁.1 (freeProunipotentLieGen k s₁) := by
    rw [freeProunipotentLieGen_eq_of, freeProunipotentLieGen_eq_of, ← hι₁_gen]
    exact DFunLike.congr_fun hcomp (CompletedFreeLie.of k (S₁ → k) (Pi.single s₁ 1))
  change ProunipotentExp.map _ _ (freeProunipotentGen k (Sum.inl s₁)) =
    ProunipotentExp.map _ _ (freeProunipotentGen k s₁)
  rw [freeProunipotentGen, freeProunipotentGen]
  exact (ProunipotentExp.map_exp (freeProunipotentObj k (S₁ ⊕ S₂)).isPronilpotent
      cop.isPronilpotent _ _ _).trans
    ((congrArg (ProunipotentExp.exp k cop.lie cop.isPronilpotent) hlie).trans
      (ProunipotentExp.map_exp (freeProunipotentObj k S₁).isPronilpotent
        cop.isPronilpotent _ _ _).symm)

theorem freeProunipotentObjSumIso_inr (k : Type u) [Field k] [CharZero k] (S₁ S₂ : Type u)
    (s₂ : S₂) :
    (ProunipotentGrpCat.forgetGrp k).map (freeProunipotentObjSumIso k S₁ S₂).hom
      (freeProunipotentGen k (Sum.inr s₂)) =
      (ProunipotentGrpCat.forgetGrp k).map
        (prounipotentCoprodInr (freeProunipotentObj k S₁) (freeProunipotentObj k S₂))
        (freeProunipotentGen k s₂) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S₂ → k) := piDiscreteFieldTopology k S₂
  let _ : TopologicalSpace (S₁ ⊕ S₂ → k) := piDiscreteFieldTopology k (S₁ ⊕ S₂)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S₁ ⊕ S₂ → k) := piDiscreteField_isTopologicalAddGroup k (S₁ ⊕ S₂)
  let cop := prounipotentCoprodObj (freeProunipotentObj k S₁) (freeProunipotentObj k S₂)
  let inl₁ := prounipotentCoprodInl (freeProunipotentObj k S₁) (freeProunipotentObj k S₂)
  let inr₂ := prounipotentCoprodInr (freeProunipotentObj k S₁) (freeProunipotentObj k S₂)
  have hcomp := lieCoprodLift_comp_inr k cop.isPronilpotent inl₁.1 inr₂.1 inl₁.2 inr₂.2
  have hι₂_gen :
      lieCoprodInr k S₁ S₂ (CompletedFreeLie.of k (S₂ → k) (Pi.single s₂ 1)) =
        CompletedFreeLie.of k (S₁ ⊕ S₂ → k) (Pi.single (Sum.inr s₂) 1) := by
    dsimp only [lieCoprodInr]
    rw [CompletedFreeLie.map_of]
    congr 1
    ext p
    rcases p with a | b
    · simp [inrLin]
    · by_cases hb : b = s₂ <;> simp [inrLin, hb]
  have hlie :
      (freeProunipotentObjSumIso k S₁ S₂).hom.1
        (freeProunipotentLieGen k (Sum.inr s₂)) =
      inr₂.1 (freeProunipotentLieGen k s₂) := by
    rw [freeProunipotentLieGen_eq_of, freeProunipotentLieGen_eq_of, ← hι₂_gen]
    exact DFunLike.congr_fun hcomp (CompletedFreeLie.of k (S₂ → k) (Pi.single s₂ 1))
  change ProunipotentExp.map _ _ (freeProunipotentGen k (Sum.inr s₂)) =
    ProunipotentExp.map _ _ (freeProunipotentGen k s₂)
  rw [freeProunipotentGen, freeProunipotentGen]
  exact (ProunipotentExp.map_exp (freeProunipotentObj k (S₁ ⊕ S₂)).isPronilpotent
      cop.isPronilpotent _ _ _).trans
    ((congrArg (ProunipotentExp.exp k cop.lie cop.isPronilpotent) hlie).trans
      (ProunipotentExp.map_exp (freeProunipotentObj k S₂).isPronilpotent
        cop.isPronilpotent _ _ _).symm)

/-- Coordinate inclusion `(S j → k) →ₗ[k] ((Σ i : ι, S i) → k)` extending by zero outside `j`. -/
def sigmaSingleLin (k : Type u) [Field k] {ι : Type*} [DecidableEq ι]
    (S : ι → Type v) (j : ι) : (S j → k) →ₗ[k] ((Σ i : ι, S i) → k) where
  toFun x p := if h : p.1 = j then x (h ▸ p.2) else 0
  map_add' _ _ := by ext p; by_cases h : p.1 = j <;> simp [h]
  map_smul' _ _ := by ext p; by_cases h : p.1 = j <;> simp [h]

theorem continuous_sigmaSingleLin (k : Type u) [Field k] {ι : Type*} [DecidableEq ι]
    (S : ι → Type v) (j : ι) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    Continuous (sigmaSingleLin k S j) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  refine continuous_pi fun p ↦ ?_
  dsimp only [sigmaSingleLin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : p.1 = j
  · simp only [h, ↓reduceDIte]
    exact @continuous_apply (S j) (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k) (h ▸ p.2)
  · simp only [h, ↓reduceDIte]
    exact continuous_const

/-- Factor inclusion `\widehat{\mathbb L}(k^{S_j}) → \widehat{\mathbb L}(k^{\Sigma_i S_i})`. -/
noncomputable def lieSigmaInj (k : Type u) [Field k] {ι : Type*} [DecidableEq ι]
    (S : ι → Type v) (j : ι) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    CompletedFreeLie k (S j → k) →ₗ⁅k⁆ CompletedFreeLie k ((Σ i : ι, S i) → k) :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S j → k) := piDiscreteField_isTopologicalAddGroup k (S j)
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  CompletedFreeLie.map (sigmaSingleLin k S j) (continuous_sigmaSingleLin k S j)

theorem continuous_lieSigmaInj (k : Type u) [Field k] {ι : Type*} [DecidableEq ι]
    (S : ι → Type v) (j : ι) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    Continuous (lieSigmaInj k S j) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S j → k) := piDiscreteField_isTopologicalAddGroup k (S j)
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  unfold lieSigmaInj
  exact CompletedFreeLie.continuous_map (sigmaSingleLin k S j) (continuous_sigmaSingleLin k S j)

/-- Linear map inducing the finite-indexed coproduct extension into `𝔲`. -/
noncomputable def lieSigmaLiftLin (k : Type u) [Field k] {ι : Type*} [Fintype ι]
    {S : ι → Type v} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    (f : ∀ j : ι, @CompletedFreeLie k _ (S j → k) _ _ (piDiscreteFieldTopology k (S j)) →ₗ⁅k⁆ 𝔲) :
    ((Σ i : ι, S i) → k) →ₗ[k] 𝔲 :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  let projLin (j : ι) : ((Σ i : ι, S i) → k) →ₗ[k] (S j → k) :=
    { toFun := fun g s ↦ g ⟨j, s⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ∑ j : ι,
    let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
    have _ : IsTopologicalAddGroup (S j → k) := piDiscreteField_isTopologicalAddGroup k (S j)
    (f j).toLinearMap.comp ((CompletedFreeLie.of k (S j → k)).comp (projLin j))

theorem continuous_lieSigmaLiftLin (k : Type u) [Field k] {ι : Type*} [Fintype ι]
    {S : ι → Type v} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f : ∀ j : ι, @CompletedFreeLie k _ (S j → k) _ _ (piDiscreteFieldTopology k (S j)) →ₗ⁅k⁆ 𝔲)
    (hf : ∀ j : ι, Continuous (f j)) :
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    Continuous (lieSigmaLiftLin k f) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : ContinuousAdd 𝔲 := h𝔲.1.toContinuousAdd
  rw [show (lieSigmaLiftLin k f : ((Σ i : ι, S i) → k) → 𝔲) =
    fun x ↦ ∑ j ∈ Finset.univ,
      let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
      f j (CompletedFreeLie.of k (S j → k) fun s ↦ x ⟨j, s⟩) from
    funext fun x ↦ LinearMap.sum_apply Finset.univ _ x]
  refine Finset.induction_on Finset.univ continuous_const fun j s hj ih ↦ ?_
  let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
  have _ : IsTopologicalAddGroup (S j → k) := piDiscreteField_isTopologicalAddGroup k (S j)
  have hstep : Continuous fun x : (Σ i : ι, S i) → k ↦
      f j (CompletedFreeLie.of k (S j → k) fun sj ↦ x ⟨j, sj⟩) +
        ∑ i ∈ s,
          let _ : TopologicalSpace (S i → k) := piDiscreteFieldTopology k (S i)
          f i (CompletedFreeLie.of k (S i → k) fun si ↦ x ⟨i, si⟩) :=
    ((hf j).comp ((CompletedFreeLie.continuous_of k (S j → k)).comp
      (continuous_pi fun sj ↦ continuous_apply (⟨j, sj⟩ : Σ i : ι, S i)))).add ih
  simpa only [Finset.sum_insert hj] using hstep

/-- Universal finite-indexed coproduct extension into a pronilpotent `k`-Lie algebra `𝔲`. -/
noncomputable def lieSigmaLift (k : Type u) [Field k] {ι : Type*} [Fintype ι]
    {S : ι → Type v} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f : ∀ j : ι, @CompletedFreeLie k _ (S j → k) _ _ (piDiscreteFieldTopology k (S j)) →ₗ⁅k⁆ 𝔲)
    (hf : ∀ j : ι, Continuous (f j)) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    CompletedFreeLie k ((Σ i : ι, S i) → k) →ₗ⁅k⁆ 𝔲 :=
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  CompletedFreeLie.lift h𝔲 (lieSigmaLiftLin k f) (continuous_lieSigmaLiftLin k h𝔲 f hf)

theorem continuous_lieSigmaLift (k : Type u) [Field k] {ι : Type*} [Fintype ι]
    {S : ι → Type v} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f : ∀ j : ι, @CompletedFreeLie k _ (S j → k) _ _ (piDiscreteFieldTopology k (S j)) →ₗ⁅k⁆ 𝔲)
    (hf : ∀ j : ι, Continuous (f j)) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    Continuous (lieSigmaLift k h𝔲 f hf) := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  unfold lieSigmaLift
  exact CompletedFreeLie.continuous_lift h𝔲 (lieSigmaLiftLin k f)
    (continuous_lieSigmaLiftLin k h𝔲 f hf)

theorem lieSigmaLift_comp_inj (k : Type u) [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type v} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    (f : ∀ j : ι, @CompletedFreeLie k _ (S j → k) _ _ (piDiscreteFieldTopology k (S j)) →ₗ⁅k⁆ 𝔲)
    (hf : ∀ j : ι, Continuous (f j)) (j : ι) :
    let _ : TopologicalSpace k := discreteFieldTopology k
    let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
    let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
    (lieSigmaLift k h𝔲 f hf).comp (lieSigmaInj k S j) = f j := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S j → k) := piDiscreteField_isTopologicalAddGroup k (S j)
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  refine CompletedFreeLie.eq_of_eq_on_of k (S j → k)
    ((continuous_lieSigmaLift k h𝔲 f hf).comp
      (continuous_lieSigmaInj k S j)) (hf j) fun x ↦ ?_
  dsimp only [lieSigmaLift, lieSigmaInj]
  rw [LieHom.comp_apply, CompletedFreeLie.map_of, CompletedFreeLie.lift_of]
  have hterm : ∀ i : ι,
      let _ : TopologicalSpace (S i → k) := piDiscreteFieldTopology k (S i)
      f i (CompletedFreeLie.of k (S i → k) fun si ↦ sigmaSingleLin k S j x ⟨i, si⟩) =
        if i = j then f j (CompletedFreeLie.of k (S j → k) x) else 0 := fun i ↦ by
    let _ : TopologicalSpace (S i → k) := piDiscreteFieldTopology k (S i)
    by_cases hij : i = j
    · subst hij
      have heq : (fun si ↦ sigmaSingleLin k S i x ⟨i, si⟩) = x := by
        ext si; simp [sigmaSingleLin]
      simp [heq]
    · have h0 : (fun si ↦ sigmaSingleLin k S j x ⟨i, si⟩) = 0 := by
        ext si; simp [sigmaSingleLin, hij]
      simp [hij, h0, map_zero]
  dsimp only [lieSigmaLiftLin]
  rw [LinearMap.sum_apply]; simp [hterm]

theorem lieSigma_uniq (k : Type u) [Field k] {ι : Type*} [Finite ι]
    [DecidableEq ι] {S : ι → Type v} {𝔲 : Type w} [LieRing 𝔲] [LieAlgebra k 𝔲]
    [TopologicalSpace 𝔲] (h𝔲 : IsPronilpotentLieAlg k 𝔲)
    {F G : @CompletedFreeLie k _ ((Σ i : ι, S i) → k) _ _
      (piDiscreteFieldTopology k (Σ i : ι, S i)) →ₗ⁅k⁆ 𝔲}
    (hF : Continuous F) (hG : Continuous G)
    (hcomp : ∀ j : ι, F.comp (lieSigmaInj k S j) = G.comp (lieSigmaInj k S j)) :
    F = G := by
  have _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup 𝔲 := h𝔲.1; have _ : T2Space 𝔲 := h𝔲.2.2.1
  refine CompletedFreeLie.eq_of_eq_on_of k ((Σ i : ι, S i) → k) hF hG fun x ↦ ?_
  have hx : x = ∑ j : ι, sigmaSingleLin k S j (fun sj ↦ x ⟨j, sj⟩) := by
    ext ⟨i, s⟩
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [sigmaSingleLin]
    · intro j _ hji; simp [sigmaSingleLin, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hx, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let _ : TopologicalSpace (S j → k) := piDiscreteFieldTopology k (S j)
  have hj := DFunLike.congr_fun (hcomp j) (CompletedFreeLie.of k (S j → k) (fun sj ↦ x ⟨j, sj⟩))
  dsimp only [lieSigmaInj, LieHom.comp_apply] at hj
  rw [CompletedFreeLie.map_of] at hj
  exact hj

/-- Finite indexed partition isomorphism `F_k(∐_{j : ι} S j) ≅ ∐_{j : ι} F_k(S j)`
(Equation (1)). -/
noncomputable def freeProunipotentObjSigmaIso (k : Type u) [Field k] {ι : Type u} [Finite ι]
    (S : ι → Type u) :
    freeProunipotentObj k (Σ j : ι, S j) ≅
      prounipotentFinCoprodObj fun j ↦ freeProunipotentObj k (S j) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace ((Σ j : ι, S j) → k) := piDiscreteFieldTopology k (Σ j : ι, S j)
  let F := fun j : ι ↦ freeProunipotentObj k (S j)
  let X₀ := freeProunipotentObj k (Σ j : ι, S j)
  let cop := prounipotentFinCoprodObj F
  let incl := fun j : ι ↦ prounipotentFinCoprodι F j
  let h := lieSigmaLift k cop.isPronilpotent (fun j ↦ (incl j).1) (fun j ↦ (incl j).2)
  let finj : ∀ j : ι, F j ⟶ X₀ := fun j ↦ ⟨lieSigmaInj k S j, continuous_lieSigmaInj k S j⟩
  let inv : cop ⟶ X₀ := prounipotentFinCoprodDesc finj
  refine
    { hom := ⟨h, continuous_lieSigmaLift k cop.isPronilpotent
        (fun j ↦ (incl j).1) (fun j ↦ (incl j).2)⟩
      inv := inv
      hom_inv_id := by
        have hj : ∀ j : ι,
            (inv.1.comp h).comp (lieSigmaInj k S j) =
              LieHom.id.comp (lieSigmaInj k S j) := by
          intro j
          have hcomp_j :
              (inv.1.comp h).comp (lieSigmaInj k S j) =
                inv.1.comp (h.comp (lieSigmaInj k S j)) :=
            LieHom.ext fun _ ↦ rfl
          have h1 : h.comp (lieSigmaInj k S j) = (incl j).1 :=
            lieSigmaLift_comp_inj k cop.isPronilpotent
              (fun i ↦ (incl i).1) (fun i ↦ (incl i).2) j
          rw [hcomp_j, h1]
          exact congrArg (fun m : F j ⟶ X₀ ↦ m.1) (prounipotentFinCoprodι_desc finj j)
        have hcont : Continuous (inv.1.comp h) :=
          inv.2.comp (continuous_lieSigmaLift k cop.isPronilpotent
            (fun j ↦ (incl j).1) (fun j ↦ (incl j).2))
        apply Subtype.ext
        exact lieSigma_uniq k X₀.isPronilpotent hcont continuous_id hj
      inv_hom_id := by
        apply prounipotentFinCoprod_hom_ext
        intro j
        rw [← Category.assoc, prounipotentFinCoprodι_desc, Category.comp_id]
        exact Subtype.ext (lieSigmaLift_comp_inj k cop.isPronilpotent
          (fun i ↦ (incl i).1) (fun i ↦ (incl i).2) j) }

theorem freeProunipotentObjSigmaIso_gen (k : Type u) [Field k] [CharZero k]
    {ι : Type u} [Finite ι] (S : ι → Type u) (j : ι) (s : S j) :
    (ProunipotentGrpCat.forgetGrp k).map (freeProunipotentObjSigmaIso k S).hom
      (freeProunipotentGen k (⟨j, s⟩ : Σ i : ι, S i)) =
      (ProunipotentGrpCat.forgetGrp k).map
        (prounipotentFinCoprodι (fun i ↦ freeProunipotentObj k (S i)) j)
        (freeProunipotentGen k s) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  let _ : TopologicalSpace ((Σ i : ι, S i) → k) := piDiscreteFieldTopology k (Σ i : ι, S i)
  have _ : IsTopologicalAddGroup ((Σ i : ι, S i) → k) :=
    piDiscreteField_isTopologicalAddGroup k (Σ i : ι, S i)
  let cop := prounipotentFinCoprodObj fun i ↦ freeProunipotentObj k (S i)
  let incl := fun i : ι ↦ prounipotentFinCoprodι (fun l ↦ freeProunipotentObj k (S l)) i
  have hcomp := lieSigmaLift_comp_inj k cop.isPronilpotent
    (fun i ↦ (incl i).1) (fun i ↦ (incl i).2) j
  have hinj_gen :
      lieSigmaInj k S j (CompletedFreeLie.of k (S j → k) (Pi.single s 1)) =
        CompletedFreeLie.of k ((Σ i : ι, S i) → k) (Pi.single (⟨j, s⟩ : Σ i : ι, S i) 1) := by
    dsimp only [lieSigmaInj]
    rw [CompletedFreeLie.map_of]
    congr 1
    ext ⟨i, s'⟩
    by_cases hij : i = j
    · subst hij
      by_cases hss : s' = s <;> simp [sigmaSingleLin, hss]
    · simp [sigmaSingleLin, hij]
  have hlie :
      (freeProunipotentObjSigmaIso k S).hom.1
        (freeProunipotentLieGen k (⟨j, s⟩ : Σ i : ι, S i)) =
      (prounipotentFinCoprodι (fun i ↦ freeProunipotentObj k (S i)) j).1
        (freeProunipotentLieGen k s) := by
    rw [freeProunipotentLieGen_eq_of, freeProunipotentLieGen_eq_of, ← hinj_gen]
    dsimp only [freeProunipotentObjSigmaIso]
    have hcomp_x := DFunLike.congr_fun hcomp (CompletedFreeLie.of k (S j → k) (Pi.single s 1))
    rw [LieHom.comp_apply] at hcomp_x
    dsimp only [cop, incl] at hcomp_x
    exact hcomp_x
  change ProunipotentExp.map _ _ (freeProunipotentGen k (⟨j, s⟩ : Σ i : ι, S i)) =
    ProunipotentExp.map _ _ (freeProunipotentGen k s)
  rw [freeProunipotentGen, freeProunipotentGen]
  exact (ProunipotentExp.map_exp (freeProunipotentObj k (Σ i : ι, S i)).isPronilpotent
      cop.isPronilpotent _ _ _).trans
    ((congrArg (ProunipotentExp.exp k cop.lie cop.isPronilpotent) hlie).trans
      (ProunipotentExp.map_exp (freeProunipotentObj k (S j)).isPronilpotent
        cop.isPronilpotent _ _ _).symm)

theorem freeProunipotentObj_projective {k : Type u} [Field k] [CharZero k]
    {S : Type u} {U V : ProunipotentGrpCat.{u} k} (q : U ⟶ V)
    (hq : Function.Surjective ((ProunipotentGrpCat.forgetGrp k).map q))
    (f : freeProunipotentObj k S ⟶ V) :
    ∃ f' : freeProunipotentObj k S ⟶ U, f' ≫ q = f := by
  let _ : TopologicalSpace k := discreteFieldTopology k
  let _ : TopologicalSpace (S → k) := piDiscreteFieldTopology k S
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (S → k) := piDiscreteField_isTopologicalAddGroup k S
  have hqLie : Function.Surjective q.1 := by
    intro y
    obtain ⟨g, hg⟩ := hq (ProunipotentExp.exp k V.lie V.isPronilpotent y)
    refine ⟨ProunipotentExp.log k U.lie U.isPronilpotent g, ?_⟩
    have hexp : ProunipotentExp.exp k U.lie U.isPronilpotent
        (ProunipotentExp.log k U.lie U.isPronilpotent g) = g :=
      (ProunipotentExp.expEquiv k U.lie U.isPronilpotent).apply_symm_apply g
    have hg' : ProunipotentExp.map q.1 q.2
        (ProunipotentExp.exp k U.lie U.isPronilpotent
          (ProunipotentExp.log k U.lie U.isPronilpotent g)) =
        ProunipotentExp.exp k V.lie V.isPronilpotent y := by
      rw [hexp]
      exact hg
    rw [ProunipotentExp.map_exp] at hg'
    · exact (ProunipotentExp.expEquiv k V.lie V.isPronilpotent).injective hg'
    · exact V.isPronilpotent
  obtain ⟨fTilde, hfTilde, hcomp⟩ :=
    ProunipotentExp.exists_lift_of_surjective U.isPronilpotent V.isPronilpotent q.1 q.2 hqLie
      f.1 f.2
  refine ⟨⟨fTilde, hfTilde⟩, freeProunipotentObj_hom_ext fun s ↦ ?_⟩
  exact DFunLike.congr_fun hcomp (freeProunipotentGen k s)

/-- Categorical axioms `ContinuousResolutionCat` instantiated on `ProunipotentGrpCat.{u} k`
for any field `k` of characteristic zero. -/
@[expose]
noncomputable def prounipotentResolutionCat (k : Type u) [Field k] [CharZero k] :
    ContinuousResolutionCat.{u + 1, u, u} (ProunipotentGrpCat.{u} k) where
  forgetGrp := ProunipotentGrpCat.forgetGrp k
  terminalObj := prounipotentTerminalObj k
  isTerminal := prounipotentTerminalObjIsTerminal k
  isInitial := prounipotentTerminalObjIsInitial k
  subsingleton_forgetGrp_terminalObj := subsingleton_forgetGrp_prounipotentTerminalObj k
  coprodObj := prounipotentCoprodObj
  coprodInl := prounipotentCoprodInl
  coprodInr := prounipotentCoprodInr
  coprodDesc := prounipotentCoprodDesc
  coprodInl_desc := prounipotentCoprodInl_desc
  coprodInr_desc := prounipotentCoprodInr_desc
  coprod_hom_ext := prounipotentCoprod_hom_ext
  finCoprodObj := prounipotentFinCoprodObj
  finCoprodι := prounipotentFinCoprodι
  finCoprodDesc := prounipotentFinCoprodDesc
  finCoprodι_desc := prounipotentFinCoprodι_desc
  finCoprod_hom_ext := prounipotentFinCoprod_hom_ext
  finProdObj := prounipotentFinProdObj k
  finProdπ := prounipotentFinProdπ k
  finProdLift := prounipotentFinProdLift k
  finProdLift_π _ _ := rfl
  finProd_hom_ext h := ProunipotentGrpCat.hom_ext fun x ↦ funext fun j ↦
    DFunLike.congr_fun (congrArg Subtype.val (h j)) x
  forgetGrp_finProd_injective := forgetGrp_prounipotentFinProd_injective k
  equalizerObj := prounipotentEqualizerObj
  equalizerι := prounipotentEqualizerι
  equalizer_condition _ _ := ProunipotentGrpCat.hom_ext fun x ↦ x.2
  equalizerLift := prounipotentEqualizerLift
  equalizerLift_ι _ _ _ _ := ProunipotentGrpCat.hom_ext fun _ ↦ rfl
  equalizer_hom_ext h := ProunipotentGrpCat.hom_ext fun x ↦
    Subtype.ext (DFunLike.congr_fun (congrArg Subtype.val h) x)
  forgetGrp_equalizer_injective := forgetGrp_prounipotentEqualizer_injective
  freeObj := freeProunipotentObj k
  freeGen := freeProunipotentGen k
  freeObj_hom_ext := freeProunipotentObj_hom_ext
  freeObjCongr := freeProunipotentObjCongr k
  freeObjCongr_gen := freeProunipotentObjCongr_gen k
  freeObjSumIso := freeProunipotentObjSumIso k
  freeObjSumIso_inl := freeProunipotentObjSumIso_inl k
  freeObjSumIso_inr := freeProunipotentObjSumIso_inr k
  freeObjSigmaIso := freeProunipotentObjSigmaIso k
  freeObjSigmaIso_gen := freeProunipotentObjSigmaIso_gen k
  freeObj_projective := freeProunipotentObj_projective

end FreeProunipotent

/-! ### Category of profinite pro-`p` groups -/

section ProPCategory

/-- The underlying group functor `ProPGrpCat.{u} p ⥤ GrpCat.{u}`. -/
@[expose] def ProPGrpCat.forgetGrp (p : ℕ) : ProPGrpCat.{u} p ⥤ GrpCat.{u} where
  obj G := GrpCat.of (G.toProfiniteGrp : Type u)
  map f := GrpCat.ofHom f.hom.toMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The trivial one-element pro-`p` group in `ProPGrpCat.{u} p`. -/
@[expose] def proPTerminalObj (p : ℕ) : ProPGrpCat.{u} p :=
  ProPGrpCat.of p PUnit.{u + 1} (IsPGroup.of_subsingleton (p := p) (G := PUnit.{u + 1})).isProP

@[simp]
theorem proPTerminalObj_toProfiniteGrp (p : ℕ) :
    (proPTerminalObj p).toProfiniteGrp = ProfiniteGrp.of PUnit.{u + 1} := rfl

/-- `proPTerminalObj p` is terminal in `ProPGrpCat.{u} p`. -/
@[expose] def proPTerminalObjIsTerminal (p : ℕ) : Limits.IsTerminal (proPTerminalObj p) :=
  Limits.IsTerminal.ofUniqueHom (fun _ ↦ ProPGrpCat.ofHom (ProfiniteGrp.ofHom 1)) fun _ _ ↦
    ProfiniteGrp.hom_ext (ContinuousMonoidHom.ext fun _ ↦ by
      have _ : Subsingleton (proPTerminalObj p).toProfiniteGrp := by
        rw [proPTerminalObj_toProfiniteGrp]
        exact (inferInstance : Subsingleton PUnit.{u + 1})
      exact Subsingleton.elim _ _)

/-- `proPTerminalObj p` is initial in `ProPGrpCat.{u} p`. -/
@[expose] def proPTerminalObjIsInitial (p : ℕ) : Limits.IsInitial (proPTerminalObj p) :=
  Limits.IsInitial.ofUniqueHom (fun _ ↦ ProPGrpCat.ofHom (ProfiniteGrp.ofHom 1)) fun _ f ↦
    ProfiniteGrp.hom_ext (ContinuousMonoidHom.ext fun x ↦ by
      have _ : Subsingleton (proPTerminalObj p).toProfiniteGrp := by
        rw [proPTerminalObj_toProfiniteGrp]
        exact (inferInstance : Subsingleton PUnit.{u + 1})
      have hx : x = 1 := Subsingleton.elim x 1
      rw [hx, map_one, map_one])

/-- Finite indexed product object `∏_{j : ι} F j` in `ProPGrpCat.{u} p`. -/
@[expose] def proPFinProdObj (p : ℕ) {ι : Type u} (F : ι → ProPGrpCat.{u} p) :
    ProPGrpCat.{u} p where
  toProfiniteGrp := ProfiniteGrp.pi fun j ↦ (F j).toProfiniteGrp
  isProP := TauCeti.IsProP.pi fun j ↦ (F j).isProP

/-- Product projection `proPFinProdObj p F ⟶ F j`. -/
@[expose] def proPFinProdπ (p : ℕ) {ι : Type u} (F : ι → ProPGrpCat.{u} p) (j : ι) :
    proPFinProdObj p F ⟶ F j :=
  ProfiniteGrp.ofHom (X := (proPFinProdObj p F : Type u)) (Y := (F j : Type u))
    ⟨Pi.evalMonoidHom (fun i : ι ↦ (F i : Type u)) j, continuous_apply j⟩

/-- Universal pairing `X ⟶ proPFinProdObj p F`. -/
@[expose] def proPFinProdLift (p : ℕ) {ι : Type u} {F : ι → ProPGrpCat.{u} p}
    {X : ProPGrpCat.{u} p} (f : ∀ j, X ⟶ F j) : X ⟶ proPFinProdObj p F :=
  ProfiniteGrp.ofHom (X := (X : Type u)) (Y := (proPFinProdObj p F : Type u))
    ⟨MonoidHom.pi fun j ↦ (f j).hom.toMonoidHom, continuous_pi fun j ↦ (f j).hom.continuous⟩

/-- Closed equalizer subgroup `{ x : U | f x = g x }` of `U.toProfiniteGrp`. -/
@[expose] def eqClosedSubgroup {p : ℕ} {U V : ProPGrpCat.{u} p} (f g : U ⟶ V) :
    ClosedSubgroup U.toProfiniteGrp where
  carrier := { x : U | f x = g x }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change f (a * b) = g (a * b)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change f a⁻¹ = g a⁻¹
    rw [map_inv, map_inv, ha]
  isClosed' := isClosed_eq f.hom.continuous g.hom.continuous

/-- Equalizer object `eq(f, g)` in `ProPGrpCat.{u} p`. -/
@[expose] def proPEqualizerObj {p : ℕ} {U V : ProPGrpCat.{u} p} (f g : U ⟶ V) :
    ProPGrpCat.{u} p where
  toProfiniteGrp := ProfiniteGrp.ofClosedSubgroup (eqClosedSubgroup f g)
  isProP := U.isProP.subgroup (eqClosedSubgroup f g).toSubgroup

/-- Equalizer inclusion `proPEqualizerObj f g ⟶ U`. -/
@[expose] def proPEqualizerι {p : ℕ} {U V : ProPGrpCat.{u} p} (f g : U ⟶ V) :
    proPEqualizerObj f g ⟶ U :=
  ProfiniteGrp.ofHom (X := (proPEqualizerObj f g : Type u)) (Y := (U : Type u))
    ⟨(eqClosedSubgroup f g).toSubgroup.subtype, continuous_subtype_val⟩

/-- Universal lift into `proPEqualizerObj f g`. -/
@[expose] def proPEqualizerLift {p : ℕ} {U V X : ProPGrpCat.{u} p} (f g : U ⟶ V) (h : X ⟶ U)
    (hh : h ≫ f = h ≫ g) : X ⟶ proPEqualizerObj f g :=
  ProfiniteGrp.ofHom (X := (X : Type u)) (Y := (proPEqualizerObj f g : Type u))
    ⟨h.hom.toMonoidHom.codRestrict (eqClosedSubgroup f g).toSubgroup fun x ↦
        DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom hh) x,
      continuous_induced_rng.mpr h.hom.continuous⟩

/-- Categorical axioms `ContinuousResolutionCat` instantiated on `ProPGrpCat.{u} p`. -/
@[expose]
noncomputable def proPResolutionCat (p : ℕ) :
    ContinuousResolutionCat.{u + 1, u, u} (ProPGrpCat.{u} p) where
  forgetGrp := ProPGrpCat.forgetGrp p
  terminalObj := proPTerminalObj p
  isTerminal := proPTerminalObjIsTerminal p
  isInitial := proPTerminalObjIsInitial p
  subsingleton_forgetGrp_terminalObj := by
    change Subsingleton (proPTerminalObj p).toProfiniteGrp
    rw [proPTerminalObj_toProfiniteGrp]
    exact (inferInstance : Subsingleton PUnit.{u + 1})
  coprodObj := proPCoprodObj p
  coprodInl U V := ProPGrpCat.ofHom (proPCoprod.inl p U.toProfiniteGrp V.toProfiniteGrp)
  coprodInr U V := ProPGrpCat.ofHom (proPCoprod.inr p U.toProfiniteGrp V.toProfiniteGrp)
  coprodDesc {U V X} f g :=
    ProPGrpCat.ofHom (proPCoprod.desc p X.isProP
      (ProPGrpCat.toProfiniteGrpHom f) (ProPGrpCat.toProfiniteGrpHom g))
  coprodInl_desc {U V X} f g :=
    proPCoprod.inl_desc p X.isProP
      (ProPGrpCat.toProfiniteGrpHom f) (ProPGrpCat.toProfiniteGrpHom g)
  coprodInr_desc {U V X} f g :=
    proPCoprod.inr_desc p X.isProP
      (ProPGrpCat.toProfiniteGrpHom f) (ProPGrpCat.toProfiniteGrpHom g)
  coprod_hom_ext {U V X f g} hl hr :=
    proPCoprod.hom_ext
      (φ := ProPGrpCat.toProfiniteGrpHom f) (ψ := ProPGrpCat.toProfiniteGrpHom g) hl hr
  finCoprodObj := finProPCoprodObj p
  finCoprodι F j := ProPGrpCat.ofHom (finProPCoprod.inl p (fun i ↦ (F i).toProfiniteGrp) j)
  finCoprodDesc {ι _ F X} f :=
    ProPGrpCat.ofHom (finProPCoprod.desc p X.isProP fun i ↦ ProPGrpCat.toProfiniteGrpHom (f i))
  finCoprodι_desc {ι _ F X} f j :=
    finProPCoprod.inl_desc p X.isProP (fun i ↦ ProPGrpCat.toProfiniteGrpHom (f i)) j
  finCoprod_hom_ext {ι _ F X f g} h :=
    finProPCoprod.hom_ext
      (φ := ProPGrpCat.toProfiniteGrpHom f) (ψ := ProPGrpCat.toProfiniteGrpHom g) h
  finProdObj := proPFinProdObj p
  finProdπ := proPFinProdπ p
  finProdLift := proPFinProdLift p
  finProdLift_π _ _ := rfl
  finProd_hom_ext h := ProfiniteGrp.hom_ext (ContinuousMonoidHom.ext fun x ↦ funext fun j ↦
    DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom (h j)) x)
  forgetGrp_finProd_injective h := funext h
  equalizerObj := proPEqualizerObj
  equalizerι := proPEqualizerι
  equalizer_condition _ _ := ProfiniteGrp.hom_ext (ContinuousMonoidHom.ext fun x ↦ x.2)
  equalizerLift := proPEqualizerLift
  equalizerLift_ι _ _ _ _ := ProfiniteGrp.hom_ext (ContinuousMonoidHom.ext fun _ ↦ rfl)
  equalizer_hom_ext h := ProfiniteGrp.hom_ext (ContinuousMonoidHom.ext fun x ↦
    Subtype.ext (DFunLike.congr_fun (congrArg ProfiniteGrp.Hom.hom h) x))
  forgetGrp_equalizer_injective _ _ := Subtype.val_injective
  freeObj := freeProPObjCat p
  freeGen s := freeProPObj.of (p := p) s
  freeObj_hom_ext := freeProPObj.profiniteHom_ext
  freeObjCongr {S T} e :=
    ProPGrpCat.isoOfProfiniteIso
      { hom := freeProPObj.mapOfInjective p e e.injective
        inv := freeProPObj.mapOfInjective p e.symm e.symm.injective
        hom_inv_id := freeProPObj.profiniteHom_ext fun s ↦ by
          change freeProPObj.mapOfInjective p e.symm e.symm.injective
              (freeProPObj.mapOfInjective p e e.injective (freeProPObj.of s)) =
            freeProPObj.of s
          rw [freeProPObj.mapOfInjective_of, freeProPObj.mapOfInjective_of, e.symm_apply_apply]
        inv_hom_id := freeProPObj.profiniteHom_ext fun t ↦ by
          change freeProPObj.mapOfInjective p e e.injective
              (freeProPObj.mapOfInjective p e.symm e.symm.injective (freeProPObj.of t)) =
            freeProPObj.of t
          rw [freeProPObj.mapOfInjective_of, freeProPObj.mapOfInjective_of, e.apply_symm_apply] }
  freeObjCongr_gen e s := freeProPObj.mapOfInjective_of p e e.injective s
  freeObjSumIso S₁ S₂ := ProPGrpCat.isoOfProfiniteIso (freeProPObj.sumIso p S₁ S₂)
  freeObjSumIso_inl := freeProPObj.sumIso_hom_of_inl p
  freeObjSumIso_inr := freeProPObj.sumIso_hom_of_inr p
  freeObjSigmaIso S := ProPGrpCat.isoOfProfiniteIso (freeProPObj.sigmaIso p S)
  freeObjSigmaIso_gen := freeProPObj.sigmaIso_hom_of p
  freeObj_projective {S U V} q hq f :=
    freeProPObj.exists_lift_of_surjective U.isProP V.isProP
      (ProPGrpCat.toProfiniteGrpHom q) hq (ProPGrpCat.toProfiniteGrpHom f)

end ProPCategory

/-! ### Section 5 projectives cover for prounipotent groups -/

section ProunipotentProjectiveCover

/-- **Section 5 projectives cover (characteristic zero prounipotent case).** Every object `U` of
`ProunipotentGrpCat.{u} k` (`[Field k] [CharZero k]`) admits a continuous surjective morphism
`freeProunipotentObj k U.lie ⟶ U`. -/
theorem exists_surjective_freeProunipotentObj {k : Type u} [Field k] [CharZero k]
    (U : ProunipotentGrpCat.{u} k) :
    ∃ π : freeProunipotentObj k U.lie ⟶ U,
      Function.Surjective ((ProunipotentGrpCat.forgetGrp k).map π) := by
  classical
  let _ : TopologicalSpace k := discreteFieldTopology k
  have _ : DiscreteTopology k := discreteTopology_discreteFieldTopology k
  let _ : TopologicalSpace (U.lie → k) := piDiscreteFieldTopology k U.lie
  have _ : IsTopologicalAddGroup k := discreteField_isTopologicalAddGroup k
  have _ : IsTopologicalAddGroup (U.lie → k) := piDiscreteField_isTopologicalAddGroup k U.lie
  have _ : IsTopologicalAddGroup U.lie := U.isPronilpotent.1
  have hLC : IsLinearlyCompact k U.lie := U.isPronilpotent.isLinearlyCompact
  let ι := Module.Free.ChooseBasisIndex k (CtsDual k U.lie)
  let b : Module.Basis ι k (CtsDual k U.lie) := Module.Free.chooseBasis k (CtsDual k U.lie)
  let _ : TopologicalSpace (ι → k) := piDiscreteFieldTopology k ι
  have _ : IsTopologicalAddGroup (ι → k) := piDiscreteField_isTopologicalAddGroup k ι
  let bidualToPi : AlgDual k (CtsDual k U.lie) →ₗ[k] (ι → k) :=
    { toFun := fun α i ↦ α (b i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let piToBidual : (ι → k) →ₗ[k] AlgDual k (CtsDual k U.lie) :=
    { toFun := fun f ↦ ⟨b.constr k f⟩, map_add' := fun _ _ ↦ AlgDual.ext (map_add _ _ _),
      map_smul' := fun _ _ ↦ AlgDual.ext (map_smul _ _ _) }
  have hbidualToPi_cont : Continuous bidualToPi :=
    continuous_pi fun i ↦ continuous_algDual_apply k (b i)
  have hpiToBidual_cont : Continuous piToBidual := by
    rw [continuous_algDual_iff]
    intro d
    have hconstr : ∀ f : ι → k,
        piToBidual f d = ∑ i ∈ (b.repr d).support, b.repr d i * f i := by
      intro f
      change (b.constr k f) d = _
      rw [Module.Basis.constr_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_eq_mul _ _
    simp_rw [hconstr]
    refine Finset.induction_on (b.repr d).support continuous_const fun i s hi ih ↦ ?_
    have hci : @Continuous (ι → k) k (piDiscreteFieldTopology k ι) (discreteFieldTopology k)
        (fun f ↦ f i) :=
      @continuous_apply ι (fun _ ↦ k) (fun _ ↦ discreteFieldTopology k) i
    rw [show (fun f : ι → k ↦ ∑ j ∈ insert i s, b.repr d j * f j) =
        fun f : ι → k ↦ b.repr d i * f i + ∑ j ∈ s, b.repr d j * f j from
      funext fun f ↦ Finset.sum_insert hi]
    exact (continuous_const.mul hci).add ih
  let e : U.lie ≃ₗ[k] (ι → k) :=
    { bidualToPi.comp (evalToBidual k U.lie) with
      invFun := fun f ↦ hLC.2.2.homeomorph.symm (piToBidual f)
      left_inv := fun u ↦ by
        have h1 : piToBidual (bidualToPi (evalToBidual k U.lie u)) = evalToBidual k U.lie u :=
          AlgDual.ext (b.ext fun i ↦ by simp [bidualToPi, piToBidual]; rfl)
        dsimp
        rw [h1]
        exact hLC.2.2.homeomorph.symm_apply_apply u
      right_inv := fun f ↦ by
        ext i
        have h1 : evalToBidual k U.lie (hLC.2.2.homeomorph.symm (piToBidual f)) = piToBidual f :=
          hLC.2.2.homeomorph.apply_symm_apply (piToBidual f)
        change evalToBidual k U.lie (hLC.2.2.homeomorph.symm (piToBidual f)) (b i) = f i
        rw [h1]
        simp [piToBidual] }
  have he_symm_cont : Continuous e.symm :=
    hLC.2.2.homeomorph.symm.continuous.comp hpiToBidual_cont
  let emb : ι → U.lie := fun i ↦ e.symm (Pi.single i 1)
  have hemb_inj : Function.Injective emb := fun i₁ i₂ h ↦ by
    have h1 := e.symm.injective h
    have h2 := congrFun h1 i₁
    by_cases h12 : i₁ = i₂
    · exact h12
    · simp [h12] at h2
  let res : (U.lie → k) →ₗ[k] (ι → k) :=
    { toFun := fun g ↦ g ∘ emb, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hres_cont : Continuous res := continuous_pi fun i ↦ continuous_apply (emb i)
  let liftId : CompletedFreeLie k U.lie →ₗ⁅k⁆ U.lie :=
    CompletedFreeLie.lift U.isPronilpotent LinearMap.id continuous_id
  let πLie : (freeProunipotentObj k U.lie).lie →ₗ⁅k⁆ U.lie :=
    liftId.comp ((CompletedFreeLie.map e.symm.toLinearMap he_symm_cont).comp
      (CompletedFreeLie.map res hres_cont))
  have hπLie_cont : Continuous πLie :=
    (CompletedFreeLie.continuous_lift U.isPronilpotent LinearMap.id continuous_id).comp
      ((CompletedFreeLie.continuous_map e.symm.toLinearMap he_symm_cont).comp
        (CompletedFreeLie.continuous_map res hres_cont))
  have hπLie_surj : Function.Surjective πLie := by
    intro u
    let g : U.lie → k := Function.extend emb (e u) 0
    have hres_g : res g = e u := by
      ext i
      exact hemb_inj.extend_apply (e u) 0 i
    refine ⟨CompletedFreeLie.of k (U.lie → k) g, ?_⟩
    change (CompletedFreeLie.lift U.isPronilpotent LinearMap.id continuous_id)
      ((CompletedFreeLie.map e.symm.toLinearMap he_symm_cont)
        ((CompletedFreeLie.map res hres_cont) (CompletedFreeLie.of k (U.lie → k) g))) = u
    rw [CompletedFreeLie.map_of, CompletedFreeLie.map_of, hres_g]
    change (CompletedFreeLie.lift U.isPronilpotent LinearMap.id continuous_id)
      (CompletedFreeLie.of k U.lie (e.symm (e u))) = u
    rw [e.symm_apply_apply, CompletedFreeLie.lift_of]
    rfl
  exact ⟨⟨πLie, hπLie_cont⟩,
    ProunipotentExp.map_surjective (freeProunipotentObj k U.lie).isPronilpotent U.isPronilpotent
      πLie hπLie_cont hπLie_surj⟩

end ProunipotentProjectiveCover

/-! ### Non-degenerate intended-domain sanity checks -/

section NonDegenerateWitnesses

/-- The canonical generators of the free pro-`2` group `freeProPObj 2 Bool` do not commute. -/
theorem freeProPObj_two_bool_not_comm :
    (freeProPObj.of (p := 2) false) * (freeProPObj.of (p := 2) true) ≠
      (freeProPObj.of (p := 2) true) * (freeProPObj.of (p := 2) false) := by
  let _ : TopologicalSpace (DihedralGroup 4) := ⊥
  have _ : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
  have _ : IsTopologicalGroup (DihedralGroup 4) := {}
  have hP : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
  let G8 : ProfiniteGrp := ProfiniteGrp.of (DihedralGroup 4)
  let φ : freeProPObj 2 Bool ⟶ G8 :=
    freeProPObj.liftConvergent 2 hP.isProP
      (Bool.rec (DihedralGroup.r 1) (DihedralGroup.sr 0))
      (by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot)
  intro hcomm
  have himg := congrArg φ.hom hcomm
  rw [map_mul, map_mul, freeProPObj.liftConvergent_of, freeProPObj.liftConvergent_of] at himg
  exact absurd himg (by intro h; cases h)

/-- `freeProPObj 2 Bool` is nontrivial. -/
theorem nontrivial_freeProPObj_two_bool : Nontrivial (freeProPObj 2 Bool) :=
  ⟨⟨freeProPObj.of false * freeProPObj.of true, freeProPObj.of true * freeProPObj.of false,
    freeProPObj_two_bool_not_comm⟩⟩

/-- The canonical generators of `ProunipotentExp ℚ (CompletedFreeLie ℚ (Bool → ℚ))` do not
commute. -/
theorem prounipotentFree_rat_bool_not_comm :
    freeProunipotentGen ℚ (false : Bool) * freeProunipotentGen ℚ (true : Bool) ≠
      freeProunipotentGen ℚ (true : Bool) * freeProunipotentGen ℚ (false : Bool) := by
  let _ : TopologicalSpace ℚ := discreteFieldTopology ℚ
  have _ : DiscreteTopology ℚ := discreteTopology_discreteFieldTopology ℚ
  let _ : TopologicalSpace (Bool → ℚ) := piDiscreteFieldTopology ℚ Bool
  have _ : DiscreteTopology (Bool → ℚ) := inferInstance
  have _ : IsTopologicalAddGroup ℚ := discreteField_isTopologicalAddGroup ℚ
  have _ : IsTopologicalAddGroup (Bool → ℚ) := piDiscreteField_isTopologicalAddGroup ℚ Bool
  let _ : TopologicalSpace (TauCeti.heisenberg ℚ) := ⊥
  have _ : DiscreteTopology (TauCeti.heisenberg ℚ) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (TauCeti.heisenberg ℚ) := {}
  have _ : ContinuousConstSMul ℚ (TauCeti.heisenberg ℚ) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let _ : ∀ J : OpenNilpotentIdeal ℚ (TauCeti.heisenberg ℚ),
      TopologicalSpace ((TauCeti.heisenberg ℚ) ⧸ J.ideal) := fun _ ↦ ⊥
  have _ : ∀ J : OpenNilpotentIdeal ℚ (TauCeti.heisenberg ℚ),
      DiscreteTopology ((TauCeti.heisenberg ℚ) ⧸ J.ideal) := fun _ ↦ ⟨rfl⟩
  let heisEquivBot :
      ((TauCeti.heisenberg ℚ) ⧸ (⊥ : LieIdeal ℚ (TauCeti.heisenberg ℚ))) ≃ₗ⁅ℚ⁆
        TauCeti.heisenberg ℚ :=
    { Submodule.quotEquivOfEqBot _ rfl with
      map_lie' := fun {a b} ↦ by
        induction a using Quotient.inductionOn' with
        | h x =>
          induction b using Quotient.inductionOn' with
          | h y => rfl }
  let Jbot : OpenNilpotentIdeal ℚ (TauCeti.heisenberg ℚ) :=
    { ideal := ⊥
      isOpen := isOpen_discrete {0}
      finiteDimensional := LinearEquiv.finiteDimensional heisEquivBot.symm.toLinearEquiv
      isNilpotent := Function.Injective.lieAlgebra_isNilpotent heisEquivBot.injective }
  have hHeis : IsPronilpotentLieAlg ℚ (TauCeti.heisenberg ℚ) := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · intro U hU
      refine ⟨Jbot, fun x hx ↦ ?_⟩
      have hx0 : x = 0 := hx
      subst hx0
      exact mem_of_mem_nhds hU
    · refine Homeomorph.isHomeomorph
        { toFun := toPronilpotentLimit ℚ (TauCeti.heisenberg ℚ)
          invFun := fun t ↦ heisEquivBot (t.1 Jbot)
          left_inv := fun _ ↦ rfl
          right_inv := fun t ↦ by
            ext J
            have hle : Jbot.ideal ≤ J.ideal := bot_le
            rw [← t.2 Jbot J hle]
            exact congrArg (OpenNilpotentIdeal.transition hle)
              (heisEquivBot.symm_apply_apply (t.1 Jbot))
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology.comp
            ((continuous_apply Jbot).comp
              (continuous_induced_dom :
                Continuous (Subtype.val : PronilpotentLimit ℚ (TauCeti.heisenberg ℚ) →
                  ∀ J : OpenNilpotentIdeal ℚ (TauCeti.heisenberg ℚ),
                    (TauCeti.heisenberg ℚ) ⧸ J.ideal))) }
  let a : (Bool → ℚ) →ₗ[ℚ] TauCeti.heisenberg ℚ :=
    { toFun := fun f ↦ f false • TauCeti.heisenbergX ℚ + f true • TauCeti.heisenbergY ℚ
      map_add' := fun f g ↦ by simp [add_smul, add_add_add_comm]
      map_smul' := fun c f ↦ by simp [smul_add, mul_smul] }
  have ha : Continuous a := continuous_of_discreteTopology
  let Φ : (freeProunipotentObj ℚ Bool).lie →ₗ⁅ℚ⁆ TauCeti.heisenberg ℚ :=
    CompletedFreeLie.lift hHeis a ha
  have hΦ : Continuous Φ := CompletedFreeLie.continuous_lift hHeis a ha
  let HObj : ProunipotentGrpCat.{0} ℚ :=
    { lie := TauCeti.heisenberg ℚ
      lieRing := inferInstance
      lieAlgebra := inferInstance
      topologicalSpace := ⊥
      isPronilpotent := hHeis }
  let ΦMor : freeProunipotentObj ℚ Bool ⟶ HObj := ⟨Φ, hΦ⟩
  intro hcomm
  have himg := congrArg ((ProunipotentGrpCat.forgetGrp ℚ).map ΦMor) hcomm
  rw [map_mul, map_mul] at himg
  have hf0 : ProunipotentExp.map Φ hΦ (freeProunipotentGen ℚ (false : Bool)) =
      ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergX ℚ) := by
    rw [freeProunipotentGen, ProunipotentExp.map_exp]
    refine congrArg (ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis) ?_
    rw [freeProunipotentLieGen_eq_of]
    exact (CompletedFreeLie.lift_of hHeis a ha (Pi.single false 1)).trans (by simp [a])
  have hf1 : ProunipotentExp.map Φ hΦ (freeProunipotentGen ℚ (true : Bool)) =
      ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergY ℚ) := by
    rw [freeProunipotentGen, ProunipotentExp.map_exp]
    refine congrArg (ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis) ?_
    rw [freeProunipotentLieGen_eq_of]
    exact (CompletedFreeLie.lift_of hHeis a ha (Pi.single true 1)).trans (by simp [a])
  change ProunipotentExp.map Φ hΦ (freeProunipotentGen ℚ (false : Bool)) *
      ProunipotentExp.map Φ hΦ (freeProunipotentGen ℚ (true : Bool)) =
    ProunipotentExp.map Φ hΦ (freeProunipotentGen ℚ (true : Bool)) *
      ProunipotentExp.map Φ hΦ (freeProunipotentGen ℚ (false : Bool)) at himg
  rw [hf0, hf1] at himg
  have _ : LieRing.IsNilpotent ((TauCeti.heisenberg ℚ) ⧸ Jbot.ideal) := Jbot.isNilpotent
  have hJ := congrArg (fun g : ProunipotentExp ℚ (TauCeti.heisenberg ℚ) ↦
    TauCeti.NilpotentBCHGroup.map heisEquivBot.toLieHom (g.1 Jbot)) himg
  have hexpX :
      (ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergX ℚ)).1 Jbot =
        TauCeti.NilpotentBCHGroup.exp (Jbot.ideal.mkQ (TauCeti.heisenbergX ℚ)) := rfl
  have hexpY :
      (ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergY ℚ)).1 Jbot =
        TauCeti.NilpotentBCHGroup.exp (Jbot.ideal.mkQ (TauCeti.heisenbergY ℚ)) := rfl
  change (TauCeti.NilpotentBCHGroup.map heisEquivBot.toLieHom)
      ((ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergX ℚ)).1 Jbot *
       (ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergY ℚ)).1 Jbot) =
    (TauCeti.NilpotentBCHGroup.map heisEquivBot.toLieHom)
      ((ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergY ℚ)).1 Jbot *
       (ProunipotentExp.exp ℚ (TauCeti.heisenberg ℚ) hHeis (TauCeti.heisenbergX ℚ)).1 Jbot) at hJ
  rw [hexpX, hexpY, map_mul, map_mul, TauCeti.NilpotentBCHGroup.map_exp,
    TauCeti.NilpotentBCHGroup.map_exp] at hJ
  change TauCeti.NilpotentBCHGroup.exp (TauCeti.heisenbergX ℚ) *
      TauCeti.NilpotentBCHGroup.exp (TauCeti.heisenbergY ℚ) =
    TauCeti.NilpotentBCHGroup.exp (TauCeti.heisenbergY ℚ) *
      TauCeti.NilpotentBCHGroup.exp (TauCeti.heisenbergX ℚ) at hJ
  exact TauCeti.NilpotentBCHGroup.exp_heisenbergX_mul_exp_heisenbergY_ne_comm hJ

/-- `ProunipotentExp ℚ (CompletedFreeLie ℚ (Bool → ℚ))` is nontrivial. -/
theorem nontrivial_prounipotentFree_rat_bool :
    Nontrivial ((ProunipotentGrpCat.forgetGrp ℚ).obj (freeProunipotentObj ℚ Bool)) :=
  ⟨⟨freeProunipotentGen ℚ false * freeProunipotentGen ℚ true,
    freeProunipotentGen ℚ true * freeProunipotentGen ℚ false,
    prounipotentFree_rat_bool_not_comm⟩⟩

/-- Concrete end-to-end instantiation of Corollary 5.1 (and Theorem
4.2) on the non-abelian free rational prounipotent group `F_ℚ(Bool)`. -/
theorem prounipotent_comparison_const_bool :
    IsSimpliciallyHomotopyEquivOver (prounipotentResolutionCat ℚ)
      (Iso.refl (constFreeAug (prounipotentResolutionCat ℚ) Bool).right) :=
  basedFree_resolution_homotopy_equiv_const (prounipotentResolutionCat ℚ) Bool
    (constFreeAugBasedFree (prounipotentResolutionCat ℚ) Bool)
    (constFreeAug_isResolution (prounipotentResolutionCat ℚ) Bool) rfl

/-- Concrete end-to-end instantiation of Corollary 5.1 (and Theorem
4.2) on the non-abelian free pro-`2` group `F_2(Bool)`. -/
theorem proP_comparison_const_bool :
    IsSimpliciallyHomotopyEquivOver (proPResolutionCat 2)
      (Iso.refl (constFreeAug (proPResolutionCat 2) Bool).right) :=
  basedFree_resolution_homotopy_equiv_const (proPResolutionCat 2) Bool
    (constFreeAugBasedFree (proPResolutionCat 2) Bool)
    (constFreeAug_isResolution (proPResolutionCat 2) Bool) rfl

end NonDegenerateWitnesses

end Papers.arxiv_2609_21513
