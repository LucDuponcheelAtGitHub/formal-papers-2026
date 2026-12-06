module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08591.CentralizersVariety

import Mathlib.Tactic.FinCases

/-!
# Normal Subgroups in the Variety of Elementary-Abelian Extensions

This module formalizes Section 4 (`Definition 4.2`, `Theorem 4.3`, `Corollary 4.4`, and
`Corollary 4.5`) of Prashun Kumar, *On the normal subgroups of a split extension*
(`arXiv:2606.08591`), classifying all normal subgroups of a group `G = P ⋊_θ Q` in the product
variety `\mathfrak{A}_p\mathfrak{A}_q` for distinct primes `p ≠ q`, together with an end-to-end
bridge to arbitrary abstract `Group.IsElementaryAbelianPGroup` carriers and a concrete non-abelian
order-`36` witness realizing all three branches.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2606.08591».isIsotypicOfType_iff_exists_linearEquiv_pi`: equivalence between
  `IsIsotypicOfType` and finite direct powers of a simple module.
* `Papers.«arxiv-2606.08591».IsComponentOf.isSimpleModule`: every component of an isotypic module
  of simple type `V` is simple.
* `Papers.«arxiv-2606.08591».exists_isotypic_decomposition_of_exp`: existence of the finite
  isotypic decomposition into pairwise non-isomorphic simple types for any finite
  `((ZMod p)[Q])`-module.
* `Papers.«arxiv-2606.08591».thm_normal_subgroups_in_variety`: complete classification of normal
  subgroups of `G = P ⋊_θ Q` via isotypic components of `P`.
* `Papers.«arxiv-2606.08591».thm_normal_subgroups_in_variety_of_isElementaryAbelianPGroup`:
  end-to-end classification on arbitrary `Group.IsElementaryAbelianPGroup p N` and
  `Group.IsElementaryAbelianPGroup q Q` via `repOfElemAbelian` and `semidirectEquivRep`.
* `Papers.«arxiv-2606.08591».cor_normal_subgroups_multiplicity_one`: multiplicity-free
  specialization when `P` is a direct sum of pairwise non-isomorphic irreducible summands.
* `Papers.«arxiv-2606.08591».exists_scalar_action_of_dvd_pred`: scalar action on each isotypic
  component when `q ∣ p - 1`.
* `Papers.«arxiv-2606.08591».cor_normal_subgroups_dvd_pred`: specialization when `q ∣ p - 1`.
* `Papers.«arxiv-2606.08591».nonvacuity_variety_all_three_branches`: concrete non-abelian witness
  of order `36` in `\mathfrak{A}_3\mathfrak{A}_2` (`2 ∣ 3 - 1`, multiplicity `2`).

## Source correspondence

* Definition 4.2 (Section 4, lines 353–355) → `isIsotypicOfType_iff_exists_linearEquiv_pi`,
  `IsComponentOf.isSimpleModule`
* Theorem 4.3 (`On_the_normal_subgroups_of_a_split_extension.tex:384-394`) →
  `thm_normal_subgroups_in_variety`,
  `thm_normal_subgroups_in_variety_of_isElementaryAbelianPGroup`
* Corollary 4.4 (Section 4, lines 414–423) → `cor_normal_subgroups_multiplicity_one`
* Corollary 4.5 (Section 4, lines 427–437) → `exists_scalar_action_of_dvd_pred`,
  `cor_normal_subgroups_dvd_pred`
-/

public section

namespace Papers.arxiv_2606_08591

open SemidirectProduct
open scoped MonoidAlgebra

section IsotypicAndVarietyTheorems

private lemma asModuleEquiv_single_smul {p : ℕ} {P Q : Type*} [AddCommGroup P]
    [Module (ZMod p) P] [Group Q] (θ : Representation (ZMod p) Q P)
    (g : Q) (u : θ.asModule) :
    θ.asModuleEquiv (MonoidAlgebra.single g (1 : ZMod p) • u) = θ g (θ.asModuleEquiv u) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]

/-- An `R`-module `U` that is finite and semisimple is isotypic of simple type `V` if and only if
`U` is `R`-linearly isomorphic to a finite direct power `Fin m → V`. -/
theorem isIsotypicOfType_iff_exists_linearEquiv_pi {R U V : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [IsSemisimpleModule R U] [Module.Finite R U]
    [AddCommGroup V] [Module R V] [IsSimpleModule R V] :
    IsIsotypicOfType R U V ↔ ∃ m : ℕ, Nonempty (U ≃ₗ[R] (Fin m → V)) := by
  constructor
  · exact fun h ↦ h.linearEquiv_fun
  · rintro ⟨m, ⟨e⟩⟩
    rw [e.isIsotypicOfType_iff]
    intro S hS_simple
    let s : Set (Submodule R (Fin m → V)) :=
      Set.range fun j : Fin m ↦ LinearMap.range (LinearMap.single R (fun _ : Fin m ↦ V) j)
    have _ : ∀ T : s, IsSimpleModule R T := by
      rintro ⟨_, ⟨j, rfl⟩⟩
      exact IsSimpleModule.congr
        (LinearEquiv.ofInjective (LinearMap.single R (fun _ : Fin m ↦ V) j)
          (Pi.single_injective (M := fun _ : Fin m ↦ V) j)).symm
    have hs_top : sSup s = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have hf : f = ∑ j : Fin m, Pi.single j (f j) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hf]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      exact (le_sSup (⟨j, rfl⟩ : _ ∈ s) : _ ≤ sSup s) ⟨f j, rfl⟩
    obtain ⟨T, ⟨j, rfl⟩, ⟨eST⟩⟩ := S.linearEquiv_of_sSup_eq_top s hs_top
    exact ⟨eST.trans (LinearEquiv.ofInjective (LinearMap.single R (fun _ : Fin m ↦ V) j)
      (Pi.single_injective (M := fun _ : Fin m ↦ V) j)).symm⟩

/-- Every component of an isotypic module of simple type `V` is itself a simple `R`-module. -/
theorem IsComponentOf.isSimpleModule {R M V : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] [IsSimpleModule R V]
    {N : Submodule R M} (h : IsComponentOf R V N) :
    IsSimpleModule R N :=
  IsSimpleModule.congr (isComponentOf_iff.mp h).2.some

/-- Every finite `((ZMod p)[Q])`-module admits a decomposition into isotypic components of
pairwise non-isomorphic simple types when `p ≠ q` and `Q` is a finite group of exponent `q`. -/
theorem exists_isotypic_decomposition_of_exp
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {Q : Type*} [Group Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    {M : Type*} [AddCommGroup M] [Module ((ZMod p)[Q]) M] [Finite M] :
    ∃ (r : ℕ) (P_mod : Fin r → Submodule ((ZMod p)[Q]) M)
      (m_mult : Fin r → ℕ) (U : Fin r → Submodule ((ZMod p)[Q]) M),
      (∀ i, IsSimpleModule ((ZMod p)[Q]) (P_mod i)) ∧
      (∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[(ZMod p)[Q]] P_mod j)) ∧
      ⨆ i, U i = ⊤ ∧ iSupIndep U ∧
      ∀ i, Nonempty (U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i)) := by
  classical
  have _ : IsSemisimpleModule ((ZMod p)[Q]) M :=
    isSemisimpleModule_monoidAlgebra_of_exp hpq hq_exp M
  have _ : Finite (Submodule ((ZMod p)[Q]) M) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  have _ : Finite (isotypicComponents ((ZMod p)[Q]) M) := inferInstance
  obtain ⟨r, ⟨eFin⟩⟩ := Finite.exists_equiv_fin (isotypicComponents ((ZMod p)[Q]) M)
  let P_mod : Fin r → Submodule ((ZMod p)[Q]) M := fun i ↦ (eFin.symm i).2.choose
  let U : Fin r → Submodule ((ZMod p)[Q]) M := fun i ↦ (eFin.symm i).1
  have hP_simple : ∀ i, IsSimpleModule ((ZMod p)[Q]) (P_mod i) := fun i ↦
    (eFin.symm i).2.choose_spec.1
  have hU_eq : ∀ i, U i = isotypicComponent ((ZMod p)[Q]) M (P_mod i) := fun i ↦
    (eFin.symm i).2.choose_spec.2
  have hnoniso : ∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[(ZMod p)[Q]] P_mod j) := by
    intro i j hij
    refine ⟨fun e ↦ hij (eFin.symm.injective (Subtype.ext ?_))⟩
    have _ : IsSimpleModule ((ZMod p)[Q]) (P_mod i) := hP_simple i
    have _ : IsSimpleModule ((ZMod p)[Q]) (P_mod j) := hP_simple j
    calc
      (eFin.symm i).1 = isotypicComponent ((ZMod p)[Q]) M (P_mod i) := hU_eq i
      _ = isotypicComponent ((ZMod p)[Q]) M (P_mod j) := e.isotypicComponent_eq
      _ = (eFin.symm j).1 := (hU_eq j).symm
  have hU_sup : ⨆ i, U i = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← sSup_isotypicComponents ((ZMod p)[Q]) M]
    refine sSup_le fun c hc ↦ ?_
    have heq : U (eFin ⟨c, hc⟩) = c := congr_arg Subtype.val (eFin.symm_apply_apply ⟨c, hc⟩)
    rw [← heq]
    exact le_iSup U (eFin ⟨c, hc⟩)
  have hU_indep : iSupIndep U := by
    rw [iSupIndep_def]
    intro i
    have hcomp := sSupIndep_isotypicComponents ((ZMod p)[Q]) M (eFin.symm i).2
    refine Disjoint.mono_right ?_ hcomp
    refine iSup₂_le fun j hj ↦ le_sSup ⟨(eFin.symm j).2, ?_⟩
    exact fun heq ↦ hj (eFin.symm.injective (Subtype.ext heq))
  have hex_iso : ∀ i, ∃ m : ℕ, Nonempty (U i ≃ₗ[(ZMod p)[Q]] (Fin m → P_mod i)) := by
    intro i
    have _ : IsSimpleModule ((ZMod p)[Q]) (P_mod i) := hP_simple i
    have _ : IsSemisimpleModule ((ZMod p)[Q]) (U i) :=
      IsSemisimpleModule.congr (LinearEquiv.ofEq _ _ (hU_eq i))
    have _ : Module.Finite ((ZMod p)[Q]) (U i) := Module.Finite.of_finite
    have hiso : IsIsotypicOfType ((ZMod p)[Q]) (U i) (P_mod i) :=
      (LinearEquiv.ofEq _ _ (hU_eq i)).isIsotypicOfType_iff.mpr
        (IsIsotypicOfType.isotypicComponent ((ZMod p)[Q]) M (P_mod i))
    exact hiso.linearEquiv_fun
  exact ⟨r, P_mod, fun i ↦ (hex_iso i).choose, U, hP_simple, hnoniso, hU_sup, hU_indep,
    fun i ↦ (hex_iso i).choose_spec⟩

private lemma submodule_eq_iSup_inf_of_pairwise_noniso {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [IsSemisimpleModule R E]
    {r : ℕ} {P_mod : Fin r → Type*}
    [∀ i, AddCommGroup (P_mod i)] [∀ i, Module R (P_mod i)]
    (hnoniso : ∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[R] P_mod j))
    {U : Fin r → Submodule R E} (hU_sup : ⨆ i, U i = ⊤) (hU_indep : iSupIndep U)
    (hU_iso : ∀ i, IsIsotypicOfType R (U i) (P_mod i))
    (W : Submodule R E) :
    W = ⨆ i : Fin r, (W ⊓ U i) := by
  have hCompl_U : ∀ i : Fin r, IsCompl (U i) (⨆ j ≠ i, U j) := by
    intro i
    refine ⟨hU_indep i, ?_⟩
    rw [codisjoint_iff, ← hU_sup]
    refine le_antisymm (sup_le (le_iSup U i) (iSup₂_le fun j _ ↦ le_iSup U j)) ?_
    refine iSup_le fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j hji le_rfl)
  let π : ∀ i : Fin r, E →ₗ[R] U i := fun i ↦
    (U i).projectionOnto (⨆ j ≠ i, U j) (hCompl_U i)
  have hsum_π : ∀ x : E, ∑ i : Fin r, (π i x : E) = x := by
    intro x
    have hx_top : x ∈ ⨆ i, U i := hU_sup ▸ trivial
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hx_top
    rcases hx_top with ⟨f, hf_mem, hf_sum⟩
    have hπ_eq : ∀ i : Fin r, (π i x : E) = f i := by
      intro i
      have hx_split : x = f i + ∑ j ∈ Finset.univ.erase i, f j := by
        rw [← hf_sum, Finsupp.sum_fintype _ _ (by simp)]
        exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
      have hrem : ∑ j ∈ Finset.univ.erase i, f j ∈ ⨆ j ≠ i, U j := by
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        exact Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) (hf_mem j))
      rw [hx_split, map_add, Submodule.coe_add]
      have h1 : π i (f i) = ⟨f i, hf_mem i⟩ :=
        Submodule.projectionOnto_apply_left (hCompl_U i) ⟨f i, hf_mem i⟩
      have h2 : π i (∑ j ∈ Finset.univ.erase i, f j) = 0 :=
        Submodule.projectionOnto_apply_right (hCompl_U i) ⟨_, hrem⟩
      have h1' : (π i (f i) : E) = f i := congr_arg Subtype.val h1
      have h2' : (π i (∑ j ∈ Finset.univ.erase i, f j) : E) = 0 := congr_arg Subtype.val h2
      rw [h1', h2', add_zero]
    simp_rw [hπ_eq]
    exact (Finsupp.sum_fintype _ _ (by simp)).symm.trans hf_sum
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  conv_lhs => rw [← IsSemisimpleModule.sSup_simples_le W]
  refine sSup_le ?_
  rintro S ⟨hS_simple, hSW⟩
  have _ : IsSimpleModule R S := hS_simple
  have _ : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  have hex_i : ∃ i : Fin r, (π i).comp S.subtype ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : (s₀ : E) = 0 := by
      rw [← hsum_π s₀]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpi : ((π i).comp S.subtype) s₀ = 0 := by rw [hall0 i]; rfl
      exact congr_arg Subtype.val hpi
    exact hs₀ (Subtype.ext h0)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hall_other_zero : ∀ j : Fin r, j ≠ i₀ → (π j).comp S.subtype = 0 := by
    intro j hj
    by_contra hnj
    have hinj_i₀ : Function.Injective ((π i₀).comp S.subtype) :=
      LinearMap.injective_of_ne_zero hi₀
    have hinj_j : Function.Injective ((π j).comp S.subtype) :=
      LinearMap.injective_of_ne_zero hnj
    let ei₀ : S ≃ₗ[R] LinearMap.range ((π i₀).comp S.subtype) :=
      LinearEquiv.ofInjective _ hinj_i₀
    let ej : S ≃ₗ[R] LinearMap.range ((π j).comp S.subtype) :=
      LinearEquiv.ofInjective _ hinj_j
    have _ : IsSimpleModule R (LinearMap.range ((π i₀).comp S.subtype)) :=
      IsSimpleModule.congr ei₀.symm
    have _ : IsSimpleModule R (LinearMap.range ((π j).comp S.subtype)) :=
      IsSimpleModule.congr ej.symm
    obtain ⟨e1⟩ := hU_iso i₀ (LinearMap.range ((π i₀).comp S.subtype))
    obtain ⟨e2⟩ := hU_iso j (LinearMap.range ((π j).comp S.subtype))
    exact (hnoniso i₀ j hj.symm).false (e1.symm.trans (ei₀.symm.trans (ej.trans e2)))
  have hS_le_U : S ≤ U i₀ := by
    intro x hx
    rw [← hsum_π x]
    have hsingle : ∑ j : Fin r, (π j x : E) = (π i₀ x : E) := by
      refine Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      have hz : ((π j).comp S.subtype) ⟨x, hx⟩ = 0 := by
        rw [hall_other_zero j hj]; rfl
      exact congr_arg Subtype.val hz
    rw [hsingle]
    exact (π i₀ x).2
  exact le_trans (le_inf hSW hS_le_U) (le_iSup (fun i ↦ W ⊓ U i) i₀)

private lemma subgroup_eq_submoduleSubgroup_of_qInvariant {p : ℕ} [Fact p.Prime]
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Group Q]
    (θ : Representation (ZMod p) Q P) (N' : Subgroup (Multiplicative P))
    (hact : ∀ q : Q, ∀ n ∈ N', repMulAut θ q n ∈ N') :
    ∃ W : Submodule ((ZMod p)[Q]) θ.asModule,
      N' = submoduleSubgroup ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) := by
  let W : Submodule ((ZMod p)[Q]) θ.asModule :=
    { carrier := { u : θ.asModule | Multiplicative.ofAdd (θ.asModuleEquiv u) ∈ N' }
      add_mem' := fun {a b} ha hb ↦ by
        change Multiplicative.ofAdd (θ.asModuleEquiv (a + b)) ∈ N'
        rw [map_add, ofAdd_add]
        exact N'.mul_mem ha hb
      zero_mem' := by
        change Multiplicative.ofAdd (θ.asModuleEquiv 0) ∈ N'
        rw [map_zero, ofAdd_zero]
        exact N'.one_mem
      smul_mem' := fun r u hu ↦ by
        change Multiplicative.ofAdd (θ.asModuleEquiv (r • u)) ∈ N'
        refine MonoidAlgebra.induction_on
          (motive := fun r ↦ Multiplicative.ofAdd (θ.asModuleEquiv (r • u)) ∈ N') r ?_ ?_ ?_
        · intro g
          rw [MonoidAlgebra.of_apply, asModuleEquiv_single_smul, ← repMulAut_apply_ofAdd]
          exact hact g _ hu
        · intro r₁ r₂ h₁ h₂
          rw [add_smul, map_add, ofAdd_add]
          exact N'.mul_mem h₁ h₂
        · intro c r₁ h₁
          rw [smul_assoc, θ.asModuleEquiv.map_smul]
          have hc_val : c • θ.asModuleEquiv (r₁ • u) = c.val • θ.asModuleEquiv (r₁ • u) := by
            rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
          rw [hc_val, ofAdd_nsmul]
          exact N'.pow_mem h₁ c.val }
  refine ⟨W, Subgroup.ext fun x ↦ ?_⟩
  rw [mem_submoduleSubgroup]
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
  constructor
  · intro hx
    exact ⟨θ.asModuleEquiv.symm (Multiplicative.toAdd x), by simpa [W] using hx, by simp⟩
  · rintro ⟨u, hu, hu_eq⟩
    have hu' : θ.asModuleEquiv u = Multiplicative.toAdd x := hu_eq
    have hx_eq : x = Multiplicative.ofAdd (θ.asModuleEquiv u) := by
      rw [hu', ofAdd_toAdd]
    exact hx_eq ▸ hu

private lemma sup_eq_top_iff_exists_isCompl_le {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (C W : Submodule k V) :
    W ⊔ C = ⊤ ↔ ∃ K : Submodule k V, K ≤ W ∧ IsCompl C K := by
  constructor
  · intro htop
    obtain ⟨K₀, hK₀_compl⟩ := exists_isCompl ((C ⊓ W).comap W.subtype)
    let K : Submodule k V := K₀.map W.subtype
    refine ⟨K, Submodule.map_subtype_le W K₀, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x hxC ⟨y, hyK₀, rfl⟩
      have hyCW : y ∈ (C ⊓ W).comap W.subtype := ⟨hxC, y.2⟩
      have hy0 : y ∈ ((C ⊓ W).comap W.subtype) ⊓ K₀ := ⟨hyCW, hyK₀⟩
      rw [hK₀_compl.inf_eq_bot, Submodule.mem_bot] at hy0
      simp [hy0]
    · rw [codisjoint_iff]
      have hCW_sup : (C ⊓ W) ⊔ K = W := by
        have hmap : (((C ⊓ W).comap W.subtype) ⊔ K₀).map W.subtype = (⊤ : Submodule k W).map
            W.subtype := by rw [hK₀_compl.sup_eq_top]
        rw [Submodule.map_sup, Submodule.map_comap_eq, Submodule.range_subtype,
          inf_of_le_right inf_le_right, Submodule.map_subtype_top] at hmap
        exact hmap
      calc
        C ⊔ K = C ⊔ (C ⊓ W) ⊔ K := by rw [sup_inf_self]
        _ = C ⊔ ((C ⊓ W) ⊔ K) := sup_assoc _ _ _
        _ = C ⊔ W := by rw [hCW_sup]
        _ = ⊤ := by rw [sup_comm, htop]
  · rintro ⟨K, hKW, hCK⟩
    rw [eq_top_iff, ← hCK.sup_eq_top, sup_comm W C]
    exact sup_le_sup_left hKW C

/-- Complete classification of normal subgroups of `G = P ⋊_θ Q` in the variety
`\mathfrak{A}_p\mathfrak{A}_q`: given pairwise non-isomorphic simple `((ZMod p)[Q])`-modules
`P_mod i` and the decomposition `P = U_1 × ⋯ × U_r` into isotypic summands `U i` of type `P_mod i`
and multiplicity `m_mult i`, a subgroup `S ≤ Multiplicative P ⋊[repMulAut θ] Q` is normal if and
only if
1. `S` is an `((ZMod p)[Q])`-submodule `W ≤ P` decomposed as `⨆ i ∈ I, M i` with `M i ≤ U i`
   isotypic of type `P_mod i`,
2. `S ≤ (MonoidHom.ker θ).map inr`, or
3. `S = W ⋊ Q'` where `W = ⨆ l ∈ L, M l` (`M l ≤ U l` isotypic of type `P_mod l`) contains a
   `(ZMod p)`-linear complement `K` of `C_P(Q')` in `P` and `Q' ≤ Q`. -/
theorem thm_normal_subgroups_in_variety
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (θ : Representation (ZMod p) Q P)
    {r : ℕ} (P_mod : Fin r → Type*)
    [∀ i, AddCommGroup (P_mod i)] [∀ i, Module ((ZMod p)[Q]) (P_mod i)]
    [∀ i, IsSimpleModule ((ZMod p)[Q]) (P_mod i)]
    (hnoniso : ∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[(ZMod p)[Q]] P_mod j))
    (m_mult : Fin r → ℕ)
    (U : Fin r → Submodule ((ZMod p)[Q]) θ.asModule)
    (hU_sup : ⨆ i, U i = ⊤) (hU_indep : iSupIndep U)
    (hU_iso : ∀ i, Nonempty (U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i)))
    (S : Subgroup (Multiplicative P ⋊[repMulAut θ] Q)) :
    S.Normal ↔
      (∃ (W : Submodule ((ZMod p)[Q]) θ.asModule) (I : Finset (Fin r))
        (M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
        S = (submoduleSubgroup
          ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)).map inl ∧
        (∀ i ∈ I, M i ≤ U i ∧ IsIsotypicOfType ((ZMod p)[Q]) (M i) (P_mod i)) ∧
        W = ⨆ i ∈ I, M i) ∨
      S ≤ (MonoidHom.ker θ).map inr ∨
      (∃ (W : Submodule ((ZMod p)[Q]) θ.asModule) (Q' : Subgroup Q)
        (K : Submodule (ZMod p) P) (L : Finset (Fin r))
        (M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
        S = semiProdSubgroup (repMulAut θ)
          (submoduleSubgroup ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)) Q' ∧
        K ≤ (W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap ∧
        IsCompl (Representation.invariants (θ.comp Q'.subtype)) K ∧
        (∀ l ∈ L, M l ≤ U l ∧ IsIsotypicOfType ((ZMod p)[Q]) (M l) (P_mod l)) ∧
        W = ⨆ l ∈ L, M l) := by
  have hcop : Nat.Coprime (Nat.card (Multiplicative P)) (Nat.card Q) :=
    (coprime_card_multiplicative_of_exp hpq P Q hq_exp).1
  have hsolv : Group.IsSolvable (Multiplicative P) ∨ Group.IsSolvable Q :=
    Or.inl inferInstance
  have _ : IsSemisimpleModule ((ZMod p)[Q]) θ.asModule :=
    isSemisimpleModule_monoidAlgebra_of_exp hpq hq_exp θ.asModule
  have _ : Finite θ.asModule := Finite.of_equiv P θ.asModuleEquiv.symm.toEquiv
  have hU_isotypic : ∀ i, IsIsotypicOfType ((ZMod p)[Q]) (U i) (P_mod i) := fun i ↦
    isIsotypicOfType_iff_exists_linearEquiv_pi.mpr ⟨m_mult i, hU_iso i⟩
  rw [thm_normal_subgroup_of_split_extension_of_solvable hcop hsolv S]
  constructor
  · rintro (⟨N', rfl, -, hN'_act⟩ | ⟨Q', rfl, hQ'_cent, -⟩ | ⟨N', Q', rfl, hN'_G, htrans, -⟩)
    · left
      obtain ⟨W, rfl⟩ := subgroup_eq_submoduleSubgroup_of_qInvariant θ N' hN'_act
      have hW_eq := submodule_eq_iSup_inf_of_pairwise_noniso hnoniso hU_sup hU_indep hU_isotypic W
      refine ⟨W, Finset.univ, fun i ↦ W ⊓ U i, rfl, fun i _ ↦ ⟨inf_le_right, ?_⟩, by simpa⟩
      exact (hU_isotypic i).of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
    · right; left
      rw [← centralizerInQ_repMulAut_eq_ker]
      exact Subgroup.map_mono hQ'_cent
    · right; right
      obtain ⟨_, hN'_act⟩ := (normal_map_inl_iff N').mp hN'_G
      obtain ⟨W, rfl⟩ := subgroup_eq_submoduleSubgroup_of_qInvariant θ N' hN'_act
      have hW_eq := submodule_eq_iSup_inf_of_pairwise_noniso hnoniso hU_sup hU_indep hU_isotypic W
      rw [centralizerInN_repMulAut_eq_invariants, containsTransversal_iff_sup_eq_top,
        ← submoduleSubgroup_sup, ← submoduleSubgroup_top (R := ZMod p) (P := P),
        submoduleSubgroup_injective.eq_iff, sup_eq_top_iff_exists_isCompl_le] at htrans
      rcases htrans with ⟨K, hKW, hCK⟩
      refine ⟨W, Q', K, Finset.univ, fun l ↦ W ⊓ U l, rfl, hKW, hCK,
        fun l _ ↦ ⟨inf_le_right, ?_⟩, by simpa⟩
      exact (hU_isotypic l).of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
  · rintro (⟨W, _, _, rfl, -, -⟩ | hS_ker | ⟨W, Q', K, _, _, rfl, hKW, hCK, -, -⟩)
    · left
      refine ⟨_, rfl, inferInstance, fun q n hn ↦ ?_⟩
      rw [mem_submoduleSubgroup] at hn ⊢
      rcases hn with ⟨u, hu, hu_eq⟩
      refine ⟨MonoidAlgebra.single q (1 : ZMod p) • u, W.smul_mem _ hu, ?_⟩
      change θ.asModuleEquiv (MonoidAlgebra.single q (1 : ZMod p) • u) =
        Multiplicative.toAdd (repMulAut θ q n)
      have hu' : θ.asModuleEquiv u = Multiplicative.toAdd n := hu_eq
      rw [asModuleEquiv_single_smul, hu', toAdd_repMulAut_apply]
    · right; left
      let Q' : Subgroup Q := S.comap inr
      have hS_eq : S = Q'.map inr := by
        refine le_antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rcases hS_ker hs with ⟨q, -, rfl⟩
          exact ⟨q, hs, rfl⟩
        · rcases hs with ⟨q, hq, rfl⟩
          exact hq
      have hQ'_le : Q' ≤ centralizerInQ (repMulAut θ) := by
        rw [centralizerInQ_repMulAut_eq_ker]
        intro q hq
        rcases hS_ker hq with ⟨q', hq', heq⟩
        rwa [inr_injective heq] at hq'
      exact ⟨Q', hS_eq, hQ'_le, Subgroup.normal_of_isMulCommutative Q'⟩
    · right; right
      refine ⟨_, Q', rfl, ?_, ?_, Subgroup.normal_of_isMulCommutative Q'⟩
      · rw [normal_map_inl_iff]
        refine ⟨inferInstance, fun q n hn ↦ ?_⟩
        rw [mem_submoduleSubgroup] at hn ⊢
        rcases hn with ⟨u, hu, hu_eq⟩
        refine ⟨MonoidAlgebra.single q (1 : ZMod p) • u, W.smul_mem _ hu, ?_⟩
        change θ.asModuleEquiv (MonoidAlgebra.single q (1 : ZMod p) • u) =
          Multiplicative.toAdd (repMulAut θ q n)
        have hu' : θ.asModuleEquiv u = Multiplicative.toAdd n := hu_eq
        rw [asModuleEquiv_single_smul, hu', toAdd_repMulAut_apply]
      · rw [centralizerInN_repMulAut_eq_invariants, containsTransversal_iff_sup_eq_top,
          ← submoduleSubgroup_sup, ← submoduleSubgroup_top (R := ZMod p) (P := P),
          submoduleSubgroup_injective.eq_iff, sup_eq_top_iff_exists_isCompl_le]
        exact ⟨K, hKW, hCK⟩

/-- End-to-end variety normal-subgroup classification for arbitrary elementary abelian `p`- and
`q`-groups `hN : Group.IsElementaryAbelianPGroup p N` and
`hQ : Group.IsElementaryAbelianPGroup q Q`, transported via `repOfElemAbelian` and
`semidirectEquivRep`. -/
theorem thm_normal_subgroups_in_variety_of_isElementaryAbelianPGroup
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {N Q : Type*} [Group N] [Finite N] [Group Q] [Finite Q]
    (hN : Group.IsElementaryAbelianPGroup p N)
    (hQ : Group.IsElementaryAbelianPGroup q Q)
    (φ : Q →* MulAut N) :
    let _ : CommGroup N := { ‹Group N› with mul_comm := hN.1.is_comm.comm }
    let _ : Module (ZMod p) (Additive N) := moduleZModOfElemAbelian hN
    let θ := repOfElemAbelian hN φ
    let e := semidirectEquivRep hN φ
    ∃ (r : ℕ) (P_mod : Fin r → Submodule ((ZMod p)[Q]) θ.asModule)
      (m_mult : Fin r → ℕ) (U : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
      (∀ i, IsSimpleModule ((ZMod p)[Q]) (P_mod i)) ∧
      (∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[(ZMod p)[Q]] P_mod j)) ∧
      ⨆ i, U i = ⊤ ∧ iSupIndep U ∧
      (∀ i, Nonempty (U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i))) ∧
      ∀ S : Subgroup (N ⋊[φ] Q),
        S.Normal ↔
          (∃ (W : Submodule ((ZMod p)[Q]) θ.asModule) (I : Finset (Fin r))
            (M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
            S.map e.toMonoidHom = (submoduleSubgroup
              ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)).map inl ∧
            (∀ i ∈ I, M i ≤ U i ∧ IsIsotypicOfType ((ZMod p)[Q]) (M i) (P_mod i)) ∧
            W = ⨆ i ∈ I, M i) ∨
          S.map e.toMonoidHom ≤ (MonoidHom.ker θ).map inr ∨
          (∃ (W : Submodule ((ZMod p)[Q]) θ.asModule) (Q' : Subgroup Q)
            (K : Submodule (ZMod p) (Additive N)) (L : Finset (Fin r))
            (M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
            S.map e.toMonoidHom = semiProdSubgroup (repMulAut θ)
              (submoduleSubgroup
                ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap))
              Q' ∧
            K ≤ (W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap ∧
            IsCompl (Representation.invariants (θ.comp Q'.subtype)) K ∧
            (∀ l ∈ L, M l ≤ U l ∧ IsIsotypicOfType ((ZMod p)[Q]) (M l) (P_mod l)) ∧
            W = ⨆ l ∈ L, M l) := by
  let _ : CommGroup N := { ‹Group N› with mul_comm := hN.1.is_comm.comm }
  let _ : CommGroup Q := { ‹Group Q› with mul_comm := hQ.1.is_comm.comm }
  let _ : Module (ZMod p) (Additive N) := moduleZModOfElemAbelian hN
  let θ := repOfElemAbelian hN φ
  let e := semidirectEquivRep hN φ
  have _ : Finite θ.asModule :=
    Finite.of_equiv (Additive N) θ.asModuleEquiv.symm.toEquiv
  obtain ⟨r, P_mod, m_mult, U, hP_simple, hnoniso, hU_sup, hU_indep, hU_iso⟩ :=
    exists_isotypic_decomposition_of_exp hpq hQ.2 (M := θ.asModule)
  refine ⟨r, P_mod, m_mult, U, hP_simple, hnoniso, hU_sup, hU_indep, hU_iso, fun S ↦ ?_⟩
  have hnorm_iff : S.Normal ↔ (S.map e.toMonoidHom).Normal := by
    refine ⟨fun hS ↦ Subgroup.Normal.map hS e.toMonoidHom e.surjective, fun hSe ↦ ?_⟩
    have hS_eq : S = (S.map e.toMonoidHom).comap e.toMonoidHom := by
      ext g
      exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', heq⟩ ↦ e.injective heq ▸ hg'⟩
    rw [hS_eq]
    infer_instance
  have hcls := thm_normal_subgroups_in_variety hpq hQ.2 θ (fun i ↦ (P_mod i : Type _))
    (fun i j hij ↦ hnoniso i j hij) m_mult U hU_sup hU_indep hU_iso (S.map e.toMonoidHom)
  rw [hnorm_iff, hcls]

/-- Multiplicity-one specialization: when `P = P_1 × ⋯ × P_r` is a direct sum of pairwise
non-isomorphic irreducible `((ZMod p)[Q])`-submodules `P_sub i`, the normal subgroups of
`G = P ⋊_θ Q` are precisely products `∏_{i ∈ I} P_sub i`, subgroups of `ker θ`, and semidirect
products `(∏_{l ∈ L} P_sub l) ⋊ Q'` containing a complement of `C_P(Q')`. -/
theorem cor_normal_subgroups_multiplicity_one
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (θ : Representation (ZMod p) Q P)
    {r : ℕ} (P_sub : Fin r → Submodule ((ZMod p)[Q]) θ.asModule)
    (hP_sup : ⨆ i, P_sub i = ⊤) (hP_indep : iSupIndep P_sub)
    (hP_simple : ∀ i, IsSimpleModule ((ZMod p)[Q]) (P_sub i))
    (hP_noniso : ∀ i j, i ≠ j → IsEmpty (P_sub i ≃ₗ[(ZMod p)[Q]] P_sub j))
    (S : Subgroup (Multiplicative P ⋊[repMulAut θ] Q)) :
    S.Normal ↔
      (∃ I : Finset (Fin r),
        S = (submoduleSubgroup
          (((⨆ i ∈ I, P_sub i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)).map
            inl) ∨
      S ≤ (MonoidHom.ker θ).map inr ∨
      (∃ (Q' : Subgroup Q) (K : Submodule (ZMod p) P) (L : Finset (Fin r)),
        S = semiProdSubgroup (repMulAut θ)
          (submoduleSubgroup
            (((⨆ l ∈ L, P_sub l).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)) Q' ∧
        K ≤ ((⨆ l ∈ L, P_sub l).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap ∧
        IsCompl (Representation.invariants (θ.comp Q'.subtype)) K) := by
  classical
  have hiso : ∀ i, Nonempty (P_sub i ≃ₗ[(ZMod p)[Q]] (Fin 1 → P_sub i)) := fun i ↦
    ⟨(LinearEquiv.funUnique (Fin 1) ((ZMod p)[Q]) (P_sub i)).symm⟩
  rw [thm_normal_subgroups_in_variety hpq hq_exp θ (fun i ↦ P_sub i) hP_noniso (fun _ ↦ 1)
    P_sub hP_sup hP_indep hiso S]
  have hcollapse : ∀ (I : Finset (Fin r)) (M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
      (∀ i ∈ I, M i ≤ P_sub i) →
      ∃ I' : Finset (Fin r), (⨆ i ∈ I, M i) = ⨆ i ∈ I', P_sub i := by
    intro I M hM_le
    refine ⟨I.filter (fun i ↦ M i ≠ ⊥), le_antisymm ?_ ?_⟩
    · refine iSup₂_le fun i hi ↦ ?_
      by_cases hbot : M i = ⊥
      · rw [hbot]; exact bot_le
      · have hatom : IsAtom (P_sub i) := (isSimpleModule_iff_isAtom).mp (hP_simple i)
        have heq : M i = P_sub i := (hatom.le_iff.mp (hM_le i hi)).resolve_left hbot
        rw [heq]
        exact le_iSup₂_of_le (f := fun i _ ↦ P_sub i) i (Finset.mem_filter.mpr ⟨hi, hbot⟩) le_rfl
    · refine iSup₂_le fun i hi ↦ ?_
      obtain ⟨hiI, hbot⟩ := Finset.mem_filter.mp hi
      have hatom : IsAtom (P_sub i) := (isSimpleModule_iff_isAtom).mp (hP_simple i)
      have heq : M i = P_sub i := (hatom.le_iff.mp (hM_le i hiI)).resolve_left hbot
      rw [← heq]
      exact le_iSup₂_of_le (f := fun i _ ↦ M i) i hiI le_rfl
  constructor
  · rintro (⟨W, I, M, hS, hM, rfl⟩ | h2 | ⟨W, Q', K, L, M, hS, hKW, hCK, hM, rfl⟩)
    · obtain ⟨I', hI'⟩ := hcollapse I M (fun i hi ↦ (hM i hi).1)
      exact Or.inl ⟨I', hI' ▸ hS⟩
    · exact Or.inr (Or.inl h2)
    · obtain ⟨L', hL'⟩ := hcollapse L M (fun l hl ↦ (hM l hl).1)
      exact Or.inr (Or.inr ⟨Q', K, L', hL' ▸ hS, hL' ▸ hKW, hCK⟩)
  · rintro (⟨I, hS⟩ | h2 | ⟨Q', K, L, hS, hKW, hCK⟩)
    · left
      refine ⟨⨆ i ∈ I, P_sub i, I, P_sub, hS, fun i _ ↦ ⟨le_rfl, ?_⟩, rfl⟩
      have _ : IsSimpleModule ((ZMod p)[Q]) (P_sub i) := hP_simple i
      exact IsIsotypicOfType.of_isSimpleModule ((ZMod p)[Q]) (P_sub i)
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨⨆ l ∈ L, P_sub l, Q', K, L, P_sub, hS, hKW, hCK, fun l _ ↦ ⟨le_rfl, ?_⟩, rfl⟩
      have _ : IsSimpleModule ((ZMod p)[Q]) (P_sub l) := hP_simple l
      exact IsIsotypicOfType.of_isSimpleModule ((ZMod p)[Q]) (P_sub l)

/-- When `q ∣ p - 1`, every irreducible `((ZMod p)[Q])`-module has `(ZMod p)`-dimension `1`
and `Q` acts on each isotypic summand `U i` by `(ZMod p)`-scalar multiplications, so every
`(ZMod p)`-subspace of `U i` is automatically an `((ZMod p)[Q])`-submodule. -/
theorem exists_scalar_action_of_dvd_pred
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (hdvd : q ∣ p - 1)
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P]
    [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (θ : Representation (ZMod p) Q P)
    {V : Type*} [AddCommGroup V] [Module ((ZMod p)[Q]) V] [IsSimpleModule ((ZMod p)[Q]) V]
    {m : ℕ} {U_i : Submodule ((ZMod p)[Q]) θ.asModule}
    (hU_iso : Nonempty (U_i ≃ₗ[(ZMod p)[Q]] (Fin m → V))) (g : Q) :
    ∃ c : ZMod p, ∀ w ∈ (U_i.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap,
      θ g w = c • w := by
  let _ : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) ((ZMod p)[Q]))
  let _ : IsScalarTower (ZMod p) ((ZMod p)[Q]) V :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hdim1 : Module.finrank (ZMod p) V = 1 := by
    by_cases hntriv : ∃ (x : Q) (v : V), MonoidAlgebra.single x (1 : ZMod p) • v ≠ v
    · rw [(finrank_eq_orderOf_of_isSimpleModule hpq hq_exp hntriv).1]
      exact modOrder_eq_one_iff.mpr hdvd
    · push Not at hntriv
      have hsimple_zp : IsSimpleModule (ZMod p) V := by
        rw [isSimpleModule_iff_toSpanSingleton_surjective]
        have hnt : Nontrivial V := IsSimpleModule.nontrivial ((ZMod p)[Q]) V
        refine ⟨hnt, fun v₀ hv₀ w ↦ ?_⟩
        obtain ⟨r, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective ((ZMod p)[Q]) hv₀ w
        have hr : ∃ c : ZMod p, r • v₀ = c • v₀ := by
          refine MonoidAlgebra.induction_on (motive := fun r ↦ ∃ c : ZMod p, r • v₀ = c • v₀)
            r ?_ ?_ ?_
          · intro x; exact ⟨1, by rw [MonoidAlgebra.of_apply, hntriv x v₀, one_smul]⟩
          · rintro r₁ r₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
            exact ⟨c₁ + c₂, by rw [add_smul, add_smul, h₁, h₂]⟩
          · rintro c r₁ ⟨c₁, h₁⟩
            exact ⟨c * c₁, by rw [smul_assoc, h₁, mul_smul]⟩
        rcases hr with ⟨c, hc⟩
        exact ⟨c, hc.symm⟩
      have _ : Nontrivial V := IsSimpleModule.nontrivial (ZMod p) V
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hbij : Function.Bijective (LinearMap.toSpanSingleton (ZMod p) V v₀) :=
        ⟨LinearMap.injective_of_ne_zero (by
          intro h0
          exact hv₀ (by simpa using LinearMap.congr_fun h0 (1 : ZMod p))),
          IsSimpleModule.toSpanSingleton_surjective (ZMod p) hv₀⟩
      rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_self]
  obtain ⟨v₀, _, hv₀_span⟩ := finrank_eq_one_iff'.mp hdim1
  obtain ⟨c, hc⟩ := hv₀_span (MonoidAlgebra.single g (1 : ZMod p) • v₀)
  refine ⟨c, ?_⟩
  have hV_scalar : ∀ v : V,
      MonoidAlgebra.single g (1 : ZMod p) • v =
        algebraMap (ZMod p) ((ZMod p)[Q]) c • v := by
    intro v
    obtain ⟨d, rfl⟩ := hv₀_span v
    change MonoidAlgebra.single g (1 : ZMod p) • (d • v₀) = c • (d • v₀)
    rw [← smul_comm d (MonoidAlgebra.single g (1 : ZMod p)) v₀, ← hc, smul_comm c d v₀]
  obtain ⟨eU⟩ := hU_iso
  rintro _ ⟨u, hu, rfl⟩
  have hu_smul : MonoidAlgebra.single g (1 : ZMod p) • (⟨u, hu⟩ : U_i) =
      algebraMap (ZMod p) ((ZMod p)[Q]) c • (⟨u, hu⟩ : U_i) := by
    apply eU.injective
    rw [map_smul, map_smul]
    ext j
    exact hV_scalar (eU ⟨u, hu⟩ j)
  have hu_val := congr_arg (fun z : U_i ↦ θ.asModuleEquiv (z : θ.asModule)) hu_smul
  change θ.asModuleEquiv (MonoidAlgebra.single g (1 : ZMod p) • u) =
    θ.asModuleEquiv (algebraMap (ZMod p) ((ZMod p)[Q]) c • u) at hu_val
  rw [asModuleEquiv_single_smul, algebraMap_smul, θ.asModuleEquiv.map_smul] at hu_val
  exact hu_val

/-- Specialization of the normal-subgroup classification in `\mathfrak{A}_p\mathfrak{A}_q` when
`q ∣ p - 1`: every `(ZMod p)`-subspace of each isotypic component `U i` is automatically an
`((ZMod p)[Q])`-submodule, so the `((ZMod p)[Q])`-summands in branches (i) and (iii) range over
arbitrary `(ZMod p)`-subspaces of `U i`. -/
theorem cor_normal_subgroups_dvd_pred
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (hdvd : q ∣ p - 1)
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (θ : Representation (ZMod p) Q P)
    {r : ℕ} (P_mod : Fin r → Type*)
    [∀ i, AddCommGroup (P_mod i)] [∀ i, Module ((ZMod p)[Q]) (P_mod i)]
    [∀ i, IsSimpleModule ((ZMod p)[Q]) (P_mod i)]
    (hnoniso : ∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[(ZMod p)[Q]] P_mod j))
    (m_mult : Fin r → ℕ)
    (U : Fin r → Submodule ((ZMod p)[Q]) θ.asModule)
    (hU_sup : ⨆ i, U i = ⊤) (hU_indep : iSupIndep U)
    (hU_iso : ∀ i, Nonempty (U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i)))
    (S : Subgroup (Multiplicative P ⋊[repMulAut θ] Q)) :
    S.Normal ↔
      (∃ (I : Finset (Fin r)) (M : Fin r → Submodule (ZMod p) P),
        (∀ i ∈ I, M i ≤ ((U i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) ∧
        S = (submoduleSubgroup (⨆ i ∈ I, M i)).map inl) ∨
      S ≤ (MonoidHom.ker θ).map inr ∨
      (∃ (Q' : Subgroup Q) (K : Submodule (ZMod p) P) (L : Finset (Fin r))
        (W_sub : Fin r → Submodule (ZMod p) P),
        (∀ l ∈ L, W_sub l ≤ ((U l).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) ∧
        S = semiProdSubgroup (repMulAut θ) (submoduleSubgroup (⨆ l ∈ L, W_sub l)) Q' ∧
        K ≤ ⨆ l ∈ L, W_sub l ∧
        IsCompl (Representation.invariants (θ.comp Q'.subtype)) K) := by
  have _ : IsSemisimpleModule ((ZMod p)[Q]) θ.asModule :=
    isSemisimpleModule_monoidAlgebra_of_exp hpq hq_exp θ.asModule
  have _ : Finite θ.asModule := Finite.of_equiv P θ.asModuleEquiv.symm.toEquiv
  have hU_isotypic : ∀ i, IsIsotypicOfType ((ZMod p)[Q]) (U i) (P_mod i) := fun i ↦
    isIsotypicOfType_iff_exists_linearEquiv_pi.mpr ⟨m_mult i, hU_iso i⟩
  have liftSubspace : ∀ (i : Fin r) (M_P : Submodule (ZMod p) P),
      M_P ≤ ((U i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap →
      ∃ M_R : Submodule ((ZMod p)[Q]) θ.asModule,
        M_R ≤ U i ∧ IsIsotypicOfType ((ZMod p)[Q]) M_R (P_mod i) ∧
        ((M_R.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) = M_P := by
    intro i M_P hM_le
    let M_R : Submodule ((ZMod p)[Q]) θ.asModule :=
      { carrier := { u : θ.asModule | θ.asModuleEquiv u ∈ M_P }
        add_mem' := fun {a b} ha hb ↦ by
          change θ.asModuleEquiv (a + b) ∈ M_P; rw [map_add]; exact M_P.add_mem ha hb
        zero_mem' := by change θ.asModuleEquiv 0 ∈ M_P; rw [map_zero]; exact M_P.zero_mem
        smul_mem' := fun a u hu ↦ by
          change θ.asModuleEquiv (a • u) ∈ M_P
          refine MonoidAlgebra.induction_on (motive := fun a ↦ θ.asModuleEquiv (a • u) ∈ M_P)
            a ?_ ?_ ?_
          · intro g
            obtain ⟨c, hc⟩ := exists_scalar_action_of_dvd_pred hpq hdvd hq_exp θ (hU_iso i) g
            have hu' : θ.asModuleEquiv u ∈ M_P := hu
            rw [MonoidAlgebra.of_apply, asModuleEquiv_single_smul,
              hc (θ.asModuleEquiv u) (hM_le hu')]
            exact M_P.smul_mem c hu'
          · intro r₁ r₂ h₁ h₂
            rw [add_smul, map_add]; exact M_P.add_mem h₁ h₂
          · intro c r₁ h₁
            rw [smul_assoc, θ.asModuleEquiv.map_smul]; exact M_P.smul_mem c h₁ }
    have hMR_le : M_R ≤ U i := by
      intro u hu
      rcases hM_le hu with ⟨u', hu', hu_eq⟩
      rwa [← θ.asModuleEquiv.injective hu_eq]
    refine ⟨M_R, hMR_le,
      (hU_isotypic i).of_injective (Submodule.inclusion hMR_le)
        (Submodule.inclusion_injective hMR_le), ?_⟩
    ext v
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
      fun hv ↦ ⟨θ.asModuleEquiv.symm v, by simpa [M_R] using hv, by simp⟩⟩
  have map_biSup : ∀ (J : Finset (Fin r)) (M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule),
      (((⨆ j ∈ J, M j).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) =
        ⨆ j ∈ J, ((M j).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap := by
    intro J M
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      change u ∈ ⨆ j ∈ J, M j at hu
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hu
      rcases hu with ⟨f, hf_mem, rfl⟩
      rw [Finsupp.sum_fintype _ _ (by simp), LinearEquiv.coe_coe, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : j ∈ J
      · have hfj : f j ∈ M j := by simpa [hj] using hf_mem j
        exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨f j, hfj, rfl⟩)
      · have hfj : f j = 0 := by simpa [hj] using hf_mem j
        simp [hfj]
    · refine iSup₂_le fun j hj ↦ Submodule.map_mono ?_
      intro u hu
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hu)
  rw [thm_normal_subgroups_in_variety hpq hq_exp θ P_mod hnoniso m_mult U hU_sup hU_indep
    hU_iso S]
  constructor
  · rintro (⟨W, I, M, hS, hM, rfl⟩ | h2 | ⟨W, Q', K, L, M, hS, hKW, hCK, hM, rfl⟩)
    · left
      refine ⟨I, fun i ↦ ((M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap,
        fun i hi ↦ Submodule.map_mono (hM i hi).1, ?_⟩
      rwa [map_biSup] at hS
    · exact Or.inr (Or.inl h2)
    · right; right
      refine ⟨Q', K, L, fun l ↦ ((M l).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap,
        fun l hl ↦ Submodule.map_mono (hM l hl).1, ?_, ?_, hCK⟩
      · rwa [map_biSup] at hS
      · rwa [map_biSup] at hKW
  · rintro (⟨I, M_P, hM_le, hS⟩ | h2 | ⟨Q', K, L, W_P, hW_le, hS, hKW, hCK⟩)
    · left
      classical
      let M_R : Fin r → Submodule ((ZMod p)[Q]) θ.asModule := fun i ↦
        if hi : i ∈ I then (liftSubspace i (M_P i) (hM_le i hi)).choose else ⊥
      have hMR_eq : ∀ (i : Fin r) (hi : i ∈ I),
          M_R i = (liftSubspace i (M_P i) (hM_le i hi)).choose := fun i hi ↦ by
        simp [M_R, hi]
      have hMR_spec : ∀ (i : Fin r) (hi : i ∈ I),
          M_R i ≤ U i ∧ IsIsotypicOfType ((ZMod p)[Q]) (M_R i) (P_mod i) ∧
          (((M_R i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) = M_P i := by
        intro i hi
        have hspec := (liftSubspace i (M_P i) (hM_le i hi)).choose_spec
        rw [← hMR_eq i hi] at hspec
        exact hspec
      have hsup_eq : (⨆ i ∈ I, ((M_R i).restrictScalars (ZMod p)).map
          θ.asModuleEquiv.toLinearMap) = ⨆ i ∈ I, M_P i := by
        simp only [← Finset.sup_eq_iSup]
        exact Finset.sup_congr rfl fun i hi ↦ (hMR_spec i hi).2.2
      refine ⟨⨆ i ∈ I, M_R i, I, M_R, ?_,
        fun i hi ↦ ⟨(hMR_spec i hi).1, (hMR_spec i hi).2.1⟩, rfl⟩
      rw [map_biSup, hsup_eq]
      exact hS
    · exact Or.inr (Or.inl h2)
    · right; right
      classical
      let M_R : Fin r → Submodule ((ZMod p)[Q]) θ.asModule := fun l ↦
        if hl : l ∈ L then (liftSubspace l (W_P l) (hW_le l hl)).choose else ⊥
      have hMR_eq : ∀ (l : Fin r) (hl : l ∈ L),
          M_R l = (liftSubspace l (W_P l) (hW_le l hl)).choose := fun l hl ↦ by
        simp [M_R, hl]
      have hMR_spec : ∀ (l : Fin r) (hl : l ∈ L),
          M_R l ≤ U l ∧ IsIsotypicOfType ((ZMod p)[Q]) (M_R l) (P_mod l) ∧
          (((M_R l).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) = W_P l := by
        intro l hl
        have hspec := (liftSubspace l (W_P l) (hW_le l hl)).choose_spec
        rw [← hMR_eq l hl] at hspec
        exact hspec
      have hsup_eq : (⨆ l ∈ L, ((M_R l).restrictScalars (ZMod p)).map
          θ.asModuleEquiv.toLinearMap) = ⨆ l ∈ L, W_P l := by
        simp only [← Finset.sup_eq_iSup]
        exact Finset.sup_congr rfl fun l hl ↦ (hMR_spec l hl).2.2
      refine ⟨⨆ l ∈ L, M_R l, Q', K, L, M_R, ?_, ?_, hCK,
        fun l hl ↦ ⟨(hMR_spec l hl).1, (hMR_spec l hl).2.1⟩, rfl⟩
      · rw [map_biSup, hsup_eq]; exact hS
      · rw [map_biSup, hsup_eq]; exact hKW

end IsotypicAndVarietyTheorems

section NonVacuity

/-- Sign representation of `C_2 × C_2` over `ZMod 3` acting by `± 1` according to the first
factor, used to build the order-`36` non-vacuity witness in `\mathfrak{A}_3\mathfrak{A}_2`. -/
@[nolint defsWithUnderscore]
def signMap32 {E : Type*} [AddCommGroup E] [Module (ZMod 3) E] :
    Representation (ZMod 3) (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) E where
  toFun g :=
    if Multiplicative.toAdd g.1 = 0 then LinearMap.id else -LinearMap.id
  map_one' := by
    ext v
    simp
  map_mul' g₁ g₂ := by
    ext v
    have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hZ2 (Multiplicative.toAdd g₁.1) with ha | ha <;>
      rcases hZ2 (Multiplicative.toAdd g₂.1) with hb | hb <;>
      simp [toAdd_mul, ha, hb, (show (1 + 1 : ZMod 2) = 0 by decide)]

@[simp]
theorem signMap32_apply {E : Type*} [AddCommGroup E] [Module (ZMod 3) E]
    (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (v : E) :
    signMap32 g v = if Multiplicative.toAdd g.1 = 0 then v else -v := by
  change (if Multiplicative.toAdd g.1 = 0 then LinearMap.id else -LinearMap.id) v = _
  split_ifs <;> simp

/-- Concrete intended-domain non-vacuity witness of order `36` in `\mathfrak{A}_3\mathfrak{A}_2`
(`p = 3, q = 2`, `q ∣ p - 1`, multiplicity `m = 2`) satisfying all hypotheses of
`thm_normal_subgroups_in_variety` and `cor_normal_subgroups_dvd_pred` on a genuinely non-abelian
group `G = (ZMod 3 × ZMod 3) ⋊ (C_2 × C_2)` while exhibiting nontrivial proper normal subgroups in
all three classification branches. -/
theorem nonvacuity_variety_all_three_branches :
    let P := ZMod 3 × ZMod 3
    let Q := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    let θ : Representation (ZMod 3) Q P := signMap32
    let θ₀ : Representation (ZMod 3) Q (ZMod 3) := signMap32
    let G := Multiplicative P ⋊[repMulAut θ] Q
    let P_mod : Fin 1 → Type := fun _ ↦ θ₀.asModule
    let U : Fin 1 → Submodule ((ZMod 3)[Q]) θ.asModule := fun _ ↦ ⊤
    (3 ≠ 2 ∧ 2 ∣ 3 - 1) ∧
    (∀ x : Q, x ^ 2 = 1) ∧
    (∀ i, IsSimpleModule ((ZMod 3)[Q]) (P_mod i)) ∧
    (⨆ i, U i = ⊤ ∧ iSupIndep U ∧
      ∀ i, Nonempty (U i ≃ₗ[(ZMod 3)[Q]] (Fin 2 → P_mod i))) ∧
    ¬ IsMulCommutative G ∧
    (∃ S₁ : Subgroup G, S₁ ≠ ⊥ ∧ S₁ ≠ ⊤ ∧ S₁.Normal ∧
      ∃ M : Submodule (ZMod 3) P, S₁ = (submoduleSubgroup M).map inl) ∧
    (∃ S₂ : Subgroup G, S₂ ≠ ⊥ ∧ S₂ ≠ ⊤ ∧ S₂.Normal ∧
      S₂ ≤ (MonoidHom.ker θ).map inr) ∧
    (∃ S₃ : Subgroup G, S₃ ≠ ⊥ ∧ S₃ ≠ ⊤ ∧ S₃.Normal ∧
      ∃ Q' : Subgroup Q, Q' ≠ ⊥ ∧ S₃ = semiProdSubgroup (repMulAut θ) ⊤ Q') := by
  intro P Q θ θ₀ G P_mod U
  have hq_exp : ∀ x : Q, x ^ 2 = 1 := fun ⟨x₁, x₂⟩ ↦ by
    ext
    · apply Multiplicative.toAdd.injective
      change 2 • Multiplicative.toAdd x₁ = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
    · apply Multiplicative.toAdd.injective
      change 2 • Multiplicative.toAdd x₂ = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
  have hP_simple : ∀ i : Fin 1, IsSimpleModule ((ZMod 3)[Q]) (P_mod i) := by
    intro _
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    have _ : Nontrivial θ₀.asModule := θ₀.asModuleEquiv.symm.injective.nontrivial
    refine ⟨inferInstance, fun v hv w ↦ ?_⟩
    let v' : ZMod 3 := θ₀.asModuleEquiv v
    let w' : ZMod 3 := θ₀.asModuleEquiv w
    have hv' : v' ≠ 0 := fun h0 ↦
      hv (θ₀.asModuleEquiv.injective (h0.trans (map_zero _).symm))
    refine ⟨algebraMap (ZMod 3) ((ZMod 3)[Q]) (w' * v'⁻¹), ?_⟩
    apply θ₀.asModuleEquiv.injective
    rw [LinearMap.toSpanSingleton_apply, algebraMap_smul, θ₀.asModuleEquiv.map_smul]
    change (w' * v'⁻¹) • v' = w'
    rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv', mul_one]
  have _ : IsSimpleModule ((ZMod 3)[Q]) θ₀.asModule := hP_simple 0
  have hIndep : iSupIndep U := by
    rw [iSupIndep_def]
    intro i
    have h0 : (⨆ j ≠ i, U j) = ⊥ := by simp [Subsingleton.elim _ i]
    rw [h0]
    exact disjoint_bot_right
  have hIso : ∀ i : Fin 1, Nonempty (U i ≃ₗ[(ZMod 3)[Q]] (Fin 2 → P_mod i)) := by
    intro _
    refine ⟨{
      toFun := fun u j ↦ θ₀.asModuleEquiv.symm
        (if j = 0 then (θ.asModuleEquiv u.1).1 else (θ.asModuleEquiv u.1).2)
      invFun := fun f ↦ ⟨θ.asModuleEquiv.symm
        (θ₀.asModuleEquiv (f 0), θ₀.asModuleEquiv (f 1)), trivial⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun f ↦ by
        ext j
        fin_cases j <;> simp
      map_add' := fun u v ↦ by
        ext j
        rw [Pi.add_apply]
        split_ifs <;> · rw [Submodule.coe_add, map_add, ← map_add]; rfl
      map_smul' := fun r u ↦ by
        refine MonoidAlgebra.induction_on
          (motive := fun r ↦ (fun j : Fin 2 ↦ θ₀.asModuleEquiv.symm
            (if j = 0 then (θ.asModuleEquiv (r • u).1).1 else (θ.asModuleEquiv (r • u).1).2)) =
            r • fun j : Fin 2 ↦ θ₀.asModuleEquiv.symm
              (if j = 0 then (θ.asModuleEquiv u.1).1 else (θ.asModuleEquiv u.1).2))
          r ?_ ?_ ?_
        · intro g
          ext j
          fin_cases j
          · rw [MonoidAlgebra.of_apply]
            change θ₀.asModuleEquiv.symm (θ.asModuleEquiv (MonoidAlgebra.single g 1 • u.1)).1 =
              MonoidAlgebra.single g (1 : ZMod 3) • θ₀.asModuleEquiv.symm (θ.asModuleEquiv u.1).1
            rw [asModuleEquiv_single_smul]
            apply θ₀.asModuleEquiv.injective
            rw [asModuleEquiv_single_smul, θ₀.asModuleEquiv.apply_symm_apply,
              θ₀.asModuleEquiv.apply_symm_apply]
            change (signMap32 g (θ.asModuleEquiv u.1)).1 = signMap32 g (θ.asModuleEquiv u.1).1
            rw [signMap32_apply, signMap32_apply]
            split_ifs <;> rfl
          · rw [MonoidAlgebra.of_apply]
            change θ₀.asModuleEquiv.symm (θ.asModuleEquiv (MonoidAlgebra.single g 1 • u.1)).2 =
              MonoidAlgebra.single g (1 : ZMod 3) • θ₀.asModuleEquiv.symm (θ.asModuleEquiv u.1).2
            rw [asModuleEquiv_single_smul]
            apply θ₀.asModuleEquiv.injective
            rw [asModuleEquiv_single_smul, θ₀.asModuleEquiv.apply_symm_apply,
              θ₀.asModuleEquiv.apply_symm_apply]
            change (signMap32 g (θ.asModuleEquiv u.1)).2 = signMap32 g (θ.asModuleEquiv u.1).2
            rw [signMap32_apply, signMap32_apply]
            split_ifs <;> rfl
        · intro r₁ r₂ h₁ h₂
          ext j
          have h1 := congr_fun h₁ j
          have h2 := congr_fun h₂ j
          rw [add_smul, add_smul, Pi.add_apply, ← h1, ← h2]
          split_ifs <;> · rw [Submodule.coe_add, map_add, ← map_add]; rfl
        · intro c r₁ h₁
          ext j
          rw [Submodule.coe_smul, smul_assoc, ← Submodule.coe_smul, θ.asModuleEquiv.map_smul,
            smul_assoc, Pi.smul_apply, ← congr_fun h₁ j]
          split_ifs <;> · rw [← map_smul]; rfl }⟩
  have hNonComm : ¬ IsMulCommutative G := by
    intro hcomm
    let a : G := inl (Multiplicative.ofAdd ((1, 0) : P))
    let b : G := inr (Multiplicative.ofAdd (1 : ZMod 2), 1)
    have hab : a * b = b * a := mul_comm' a b
    have hl := congr_arg (fun z : G ↦ Multiplicative.toAdd z.left) hab
    dsimp only [G, a, b] at hl
    simp only [mul_left, left_inl, right_inl, left_inr, right_inr, mul_one, one_mul, map_one,
      toAdd_repMulAut_apply, toAdd_ofAdd] at hl
    change ((1, 0) : P) = θ (Multiplicative.ofAdd (1 : ZMod 2), 1) (1, 0) at hl
    rw [show θ = signMap32 from rfl, signMap32_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at hl
    exact absurd (congr_arg Prod.fst hl) (by decide)
  let M_diag : Submodule (ZMod 3) P := Submodule.span (ZMod 3) {((1, 1) : P)}
  let S₁ : Subgroup G := (submoduleSubgroup M_diag).map inl
  have hS₁_norm : S₁.Normal := by
    rw [cor_normal_subgroups_dvd_pred (by decide) (by decide) hq_exp θ P_mod
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ 2) U ciSup_const hIndep hIso S₁]
    left
    refine ⟨{0}, fun _ ↦ M_diag, fun _ _ ↦ ?_, by simp [S₁]⟩
    dsimp only [U]
    rw [Submodule.restrictScalars_top, Submodule.map_top, LinearEquiv.range]
    exact le_top
  have hS₁_ne_bot : S₁ ≠ ⊥ := by
    intro hbot
    have hm : (inl (Multiplicative.ofAdd ((1, 1) : P)) : G) ∈ S₁ :=
      ⟨_, ofAdd_mem_submoduleSubgroup.mpr (Submodule.subset_span rfl), rfl⟩
    rw [hbot, Subgroup.mem_bot] at hm
    have h0 : ((1, 1) : P) = 0 := Multiplicative.ofAdd.injective (inl_injective hm)
    exact absurd (congr_arg Prod.fst h0) (by decide)
  have hS₁_ne_top : S₁ ≠ ⊤ := by
    intro htop
    have hm : (inr (Multiplicative.ofAdd (1 : ZMod 2), 1) : G) ∈ S₁ := by rw [htop]; trivial
    rcases hm with ⟨n, -, heq⟩
    have hr := congr_arg SemidirectProduct.right heq
    rw [right_inl, right_inr] at hr
    exact absurd (congr_arg (fun z : Q ↦ Multiplicative.toAdd z.1) hr) (by decide)
  let Q₂ : Subgroup Q := Subgroup.zpowers (1, Multiplicative.ofAdd (1 : ZMod 2))
  let S₂ : Subgroup G := Q₂.map inr
  have hS₂_le : S₂ ≤ (MonoidHom.ker θ).map inr := by
    refine Subgroup.map_mono ?_
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    refine LinearMap.ext fun v ↦ ?_
    change signMap32 (1, Multiplicative.ofAdd (1 : ZMod 2)) v = v
    rw [signMap32_apply]
    simp
  have hS₂_norm : S₂.Normal := by
    rw [cor_normal_subgroups_dvd_pred (by decide) (by decide) hq_exp θ P_mod
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ 2) U ciSup_const hIndep hIso S₂]
    exact Or.inr (Or.inl hS₂_le)
  have hS₂_ne_bot : S₂ ≠ ⊥ := by
    intro hbot
    have hm : (inr (1, Multiplicative.ofAdd (1 : ZMod 2)) : G) ∈ S₂ :=
      ⟨_, Subgroup.mem_zpowers _, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hm
    have h0 := congr_arg (fun z : Q ↦ Multiplicative.toAdd z.2) (inr_injective hm)
    exact absurd h0 (by decide)
  have hS₂_ne_top : S₂ ≠ ⊤ := by
    intro htop
    have hm : (inl (Multiplicative.ofAdd ((1, 0) : P)) : G) ∈ S₂ := by rw [htop]; trivial
    rcases hm with ⟨q, -, heq⟩
    have hl := congr_arg SemidirectProduct.left heq
    rw [left_inr, left_inl] at hl
    exact absurd (congr_arg (fun z : Multiplicative P ↦ (Multiplicative.toAdd z).1) hl)
      (by decide)
  let Q₃ : Subgroup Q := Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2), 1)
  let S₃ : Subgroup G := semiProdSubgroup (repMulAut θ) ⊤ Q₃
  have hQ₃_ne_bot : Q₃ ≠ ⊥ := by
    intro hbot
    have hm : ((Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) : Q) ∈ Q₃ :=
      Subgroup.mem_zpowers _
    rw [hbot, Subgroup.mem_bot] at hm
    exact absurd (congr_arg (fun z : Q ↦ Multiplicative.toAdd z.1) hm) (by decide)
  have hS₃_norm : S₃.Normal := by
    rw [cor_normal_subgroups_dvd_pred (by decide) (by decide) hq_exp θ P_mod
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ 2) U ciSup_const hIndep hIso S₃]
    right; right
    obtain ⟨K, hCK⟩ := exists_isCompl (Representation.invariants (θ.comp Q₃.subtype))
    refine ⟨Q₃, K, {0}, fun _ ↦ ⊤, fun _ _ ↦ ?_, by simp [S₃], by simp, hCK⟩
    dsimp only [U]
    rw [Submodule.restrictScalars_top, Submodule.map_top, LinearEquiv.range]
  have hS₃_ne_bot : S₃ ≠ ⊥ := by
    intro hbot
    have hm : (inl (Multiplicative.ofAdd ((1, 0) : P)) : G) ∈ S₃ :=
      inl_mem_semiProdSubgroup (repMulAut θ) trivial
    rw [hbot, Subgroup.mem_bot] at hm
    have h0 := Multiplicative.ofAdd.injective (inl_injective hm)
    exact absurd (congr_arg Prod.fst h0) (by decide)
  have hS₃_ne_top : S₃ ≠ ⊤ := by
    intro htop
    have hm : (inr (1, Multiplicative.ofAdd (1 : ZMod 2)) : G) ∈ S₃ := by rw [htop]; trivial
    have hq_mem : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) ∈ Q₃ := by
      have hc := comap_inr_semiProdSubgroup (repMulAut θ) ⊤ Q₃
      rw [← hc]
      exact hm
    rcases Subgroup.mem_zpowers_iff.mp hq_mem with ⟨k, hk⟩
    have hk2 := congr_arg (fun z : Q ↦ z.2) hk
    simp only [Prod.pow_mk, one_zpow] at hk2
    exact absurd (congr_arg Multiplicative.toAdd hk2) (by decide)
  exact ⟨⟨by decide, by decide⟩, hq_exp, hP_simple, ⟨ciSup_const, hIndep, hIso⟩, hNonComm,
    ⟨S₁, hS₁_ne_bot, hS₁_ne_top, hS₁_norm, M_diag, rfl⟩,
    ⟨S₂, hS₂_ne_bot, hS₂_ne_top, hS₂_norm, hS₂_le⟩,
    ⟨S₃, hS₃_ne_bot, hS₃_ne_top, hS₃_norm, Q₃, hQ₃_ne_bot, rfl⟩⟩

end NonVacuity

end Papers.arxiv_2606_08591
