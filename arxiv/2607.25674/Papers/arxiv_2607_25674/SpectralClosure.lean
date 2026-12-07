module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_25674.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Finite
import TauCeti.Topology.Spectral.SpectralMap

/-!
# Spectral Spaces Arising from Algebraic Closure Operators

This module formalizes Section 3 (`\label{spectral_spaces_arising_from_closures}`) of
Damian Siejwa, *Closure operators on semilattice-ordered semigroups and spectrality of induced
operations* (`arXiv:2607.25674v2`):

1. Quasi-compactness of subbasic opens (`quasi_compactness_of_subbasic_opens`): when `c` is
   algebraic, every subbasic open set `D_X(F)` (`F` finite) is quasi-compact in `ClosedSpace c`,
   proved via Alexander's subbasis theorem.
2. Spectrality and retrocompactness (`construction_of_spectral_space`): `ClosedSpace c` is a
   spectral space and a retrocompact subset of `HullKernel S` if and only if `c` is algebraic.
3. Counterexample on `[0, 1]` (`UnitIntervalMin`, `unitIntervalSupClosure`,
   `not_isAlgebraicClosure_unitIntervalSupClosure`,
   `not_spectralSpace_closedSpace_unitIntervalSupClosure`): the unit interval `[0, 1]` with
   `x * y = x ⊔ y = min(x, y)` and closure `A ↦ [0, sup A]` (`∅ ↦ ∅`), demonstrating that
   non-algebraic closure operators need not yield spectral spaces.

## Main declarations

- `Papers.«arxiv-2607.25674».quasi_compactness_of_subbasic_opens`
- `Papers.«arxiv-2607.25674».construction_of_spectral_space`
- `Papers.«arxiv-2607.25674».IsAlgebraicClosure.spectralSpace`
- `Papers.«arxiv-2607.25674».IsAlgebraicClosure.isRetrocompact`
- `Papers.«arxiv-2607.25674».UnitIntervalMin`
- `Papers.«arxiv-2607.25674».unitIntervalSupClosure`
- `Papers.«arxiv-2607.25674».not_isAlgebraicClosure_unitIntervalSupClosure`
- `Papers.«arxiv-2607.25674».not_spectralSpace_closedSpace_unitIntervalSupClosure`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 3
  (`\label{spectral_spaces_arising_from_closures}`):
  - Lemma 3.1 (`main.tex:160-184`, `\label{quasi_compactness_of_subbasic_opens}`):
    `quasi_compactness_of_subbasic_opens`.
  - Theorem 3.2 (`main.tex:187-212`, `\label{construction_of_spectral_space}`):
    `construction_of_spectral_space`, `IsAlgebraicClosure.spectralSpace`,
    `IsAlgebraicClosure.isRetrocompact`.
  - Example 3.3 (`main.tex:214-246`): `UnitIntervalMin`, `unitIntervalSupClosure`,
    `not_isAlgebraicClosure_unitIntervalSupClosure`, `closedSpace_unitIntervalSupClosure_iff`,
    `unitIntervalOpenDt`, `eq_unitIntervalOpenDt_of_isOpen_nonempty_ne_univ`,
    `not_isCompact_unitIntervalOpenDt`,
    `not_spectralSpace_closedSpace_unitIntervalSupClosure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set Filter Topology TopologicalSpace

/-! ### Alexander's subbasis lemma and quasi-compactness of subbasic opens -/

private lemma ultrafilter_mem_finset_sUnion {X : Type*} (U : Ultrafilter X)
    (ℱ : Finset (Set X)) (h : (⋃₀ (ℱ : Set (Set X))) ∈ (U : Filter X)) :
    ∃ S ∈ ℱ, S ∈ (U : Filter X) := by
  classical
  induction ℱ using Finset.induction_on with
  | empty =>
    simp at h
  | insert A G _ ih =>
    have hunion : A ∪ ⋃₀ (G : Set (Set X)) ∈ (U : Filter X) := by
      simpa [Finset.coe_insert, Set.sUnion_insert] using h
    rcases Ultrafilter.union_mem_iff.1 hunion with hAU | hGU
    · exact ⟨A, Finset.mem_insert_self A G, hAU⟩
    · obtain ⟨S, hSG, hSU⟩ := ih hGU
      exact ⟨S, Finset.mem_insert_of_mem hSG, hSU⟩

private lemma isCompact_of_subbasis_sUnion {X : Type*} [t : TopologicalSpace X]
    {𝕊 : Set (Set X)} (ht : t = generateFrom 𝕊) {K : Set X}
    (hcov : ∀ 𝒞 ⊆ 𝕊, K ⊆ ⋃₀ 𝒞 → ∃ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒞 ∧
      K ⊆ ⋃₀ (ℱ : Set (Set X))) : IsCompact K := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U hUK
  by_contra hno
  push Not at hno
  let 𝒞 : Set (Set X) := {S ∈ 𝕊 | S ∉ (U : Filter X)}
  have h𝒞𝕊 : 𝒞 ⊆ 𝕊 := fun _ hS ↦ hS.1
  have hK𝒞 : K ⊆ ⋃₀ 𝒞 := by
    intro x hxK
    have hnot : ¬ ((U : Filter X) ≤ 𝓝 x) := hno x hxK
    rw [ht, nhds_generateFrom, le_iInf₂_iff] at hnot
    push Not at hnot
    obtain ⟨S, ⟨hxS, hS𝕊⟩, hnotle⟩ := hnot
    rw [Filter.le_principal_iff] at hnotle
    exact ⟨S, ⟨hS𝕊, hnotle⟩, hxS⟩
  obtain ⟨ℱ, hℱ𝒞, hKℱ⟩ := hcov 𝒞 h𝒞𝕊 hK𝒞
  have hmem : ⋃₀ (ℱ : Set (Set X)) ∈ (U : Filter X) :=
    Filter.mem_of_superset (Filter.le_principal_iff.1 hUK) hKℱ
  obtain ⟨S, hSℱ, hSU⟩ := ultrafilter_mem_finset_sUnion U ℱ hmem
  exact (hℱ𝒞 hSℱ).2 hSU

/-- If `c` is an algebraic closure operator on `S`, then for every finite subset `F ⊆ S` the
subbasic open subset `D_X(F)` is quasi-compact in `ClosedSpace c`. -/
theorem quasi_compactness_of_subbasic_opens {S : Type*} {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) (F : Finset S) :
    IsCompact (subbasicOpen c (F : Set S)) := by
  classical
  refine isCompact_of_subbasis_sUnion (eq_generateFrom_subbasicOpen c) ?_
  intro 𝒞 h𝒞 hcov
  by_contra hno
  push Not at hno
  have hchoose : ∀ U : 𝒞, ∃ G : Finset S, subbasicOpen c (G : Set S) = U.1 :=
    fun U ↦ h𝒞 U.2
  choose G hG using hchoose
  have hfin_not_sub : ∀ J : Finset 𝒞, ¬ ((F : Set S) ⊆ c (⋃ j ∈ J, (G j : Set S))) := by
    intro J hsub
    have hnot_cov : ¬ (subbasicOpen c (F : Set S) ⊆ ⋃₀ (J.image Subtype.val : Set (Set _))) :=
      hno (J.image Subtype.val) (by
        intro U hU
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hU)
        exact j.2)
    obtain ⟨C, hCF, hCnot⟩ := Set.not_subset.1 hnot_cov
    have hGJ_sub : (⋃ j ∈ J, (G j : Set S)) ⊆ C.carrier := by
      intro x hx
      obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.1 hx
      by_contra hxC
      apply hCnot
      refine Set.mem_sUnion.2 ⟨j.1, ?_, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem Subtype.val hjJ)
      · rw [← hG j, mem_subbasicOpen_iff]
        exact fun hsubG ↦ hxC (hsubG hxj)
    have hcl_sub : c (⋃ j ∈ J, (G j : Set S)) ⊆ C.carrier :=
      (c.monotone hGJ_sub).trans C.closure_carrier.le
    rw [mem_subbasicOpen_iff] at hCF
    exact hCF (hsub.trans hcl_sub)
  let A : Set S := ⋃ i : 𝒞, (G i : Set S)
  have hF_not_clA : ¬ ((F : Set S) ⊆ c A) := by
    intro hFA
    obtain ⟨B, hBA, hFB⟩ := hc.finset_subset_closure_iff.1 hFA
    have hex_i : ∀ b : B, ∃ i : 𝒞, b.1 ∈ (G i : Set S) :=
      fun b ↦ Set.mem_iUnion.1 (hBA b.2)
    choose idx hidx using hex_i
    let K : Finset 𝒞 := B.attach.image idx
    have hBK : (B : Set S) ⊆ ⋃ k ∈ K, (G k : Set S) := by
      intro b hb
      refine Set.mem_iUnion₂.2 ⟨idx ⟨b, hb⟩, ?_, hidx ⟨b, hb⟩⟩
      exact Finset.mem_image_of_mem idx (Finset.mem_attach _ ⟨b, hb⟩)
    exact hfin_not_sub K (hFB.trans (c.monotone hBK))
  let Acl : ClosedSpace c := ClosedSpace.ofClosure c A
  have hAcl_in : Acl ∈ subbasicOpen c (F : Set S) := by
    rw [mem_subbasicOpen_iff, ClosedSpace.carrier_ofClosure]
    exact hF_not_clA
  obtain ⟨U, hU𝒞, hAclU⟩ := Set.mem_sUnion.1 (hcov hAcl_in)
  have hGi_sub : (G ⟨U, hU𝒞⟩ : Set S) ⊆ Acl.carrier := by
    rw [ClosedSpace.carrier_ofClosure]
    exact (Set.subset_iUnion (fun i : 𝒞 ↦ (G i : Set S)) ⟨U, hU𝒞⟩).trans (c.le_closure A)
  have hGU : subbasicOpen c (G ⟨U, hU𝒞⟩ : Set S) = U := hG ⟨U, hU𝒞⟩
  rw [← hGU, mem_subbasicOpen_iff] at hAclU
  exact hAclU hGi_sub

/-! ### Spectrality and retrocompactness of `ClosedSpace c` -/

private lemma isRetrocompact_iff_isSpectralMap_subtypeVal {X : Type*} [TopologicalSpace X]
    {s : Set X} : IsRetrocompact s ↔ IsSpectralMap (Subtype.val : ↥s → X) := by
  constructor
  · intro hs
    refine ⟨continuous_subtype_val, fun U hUo hUc ↦ ?_⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact hs hUc hUo
  · intro hspec U hUc hUo
    rw [← Subtype.image_preimage_coe]
    exact (hUc.preimage_of_isOpen hspec hUo).image continuous_subtype_val

/-- If `c` is an algebraic closure operator, then `ClosedSpace c` is a spectral space. -/
theorem IsAlgebraicClosure.spectralSpace {S : Type*} {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) : SpectralSpace (ClosedSpace c) := by
  rw [ultrafilter_criterion]
  refine ⟨inferInstance, Set.range fun F : Finset S ↦ subbasicOpen c (F : Set S),
    eq_generateFrom_subbasicOpen c, fun U ↦ ?_⟩
  let AU : Set S := {x : S | subbasicClosed c ({x} : Set S) ∈ (U : Filter (ClosedSpace c))}
  have hAU_closed : c.IsClosed AU := by
    rw [c.isClosed_iff_closure_le]
    intro x hx
    obtain ⟨F, hFAU, hxF⟩ := hc.mem_closure_iff.1 hx
    have hFU : subbasicClosed c (F : Set S) ∈ (U : Filter (ClosedSpace c)) := by
      rw [subbasicClosed_eq_biInter]
      exact (Filter.biInter_mem F.finite_toSet).2 fun f hf ↦ hFAU hf
    have hsub : subbasicClosed c (F : Set S) ⊆ subbasicClosed c ({x} : Set S) := by
      intro B hBF
      rw [mem_subbasicClosed_iff] at hBF
      rw [mem_subbasicClosed_iff, Set.singleton_subset_iff]
      exact ((c.monotone hBF).trans B.closure_carrier.le) hxF
    exact Filter.mem_of_superset hFU hsub
  let pt : ClosedSpace c := ⟨⟨AU⟩, hAU_closed⟩
  refine ⟨pt, ?_⟩
  rw [mem_ultrafilterSubbasisLocus_iff]
  rintro _ ⟨F, rfl⟩
  dsimp only
  have heq : subbasicOpen c (F : Set S) = ⋃ f ∈ F, subbasicOpen c ({f} : Set S) := by
    rw [subbasicOpen_eq_biUnion]
    simp
  constructor
  · intro hpt
    rw [mem_subbasicOpen_iff] at hpt
    obtain ⟨f, hfF, hfnot⟩ := Set.not_subset.1 hpt
    have hfU : subbasicOpen c ({f} : Set S) ∈ (U : Filter (ClosedSpace c)) := by
      have hnotV : subbasicClosed c ({f} : Set S) ∉ (U : Filter (ClosedSpace c)) := hfnot
      rcases U.mem_or_compl_mem (subbasicClosed c ({f} : Set S)) with hmem | hcmem
      · exact absurd hmem hnotV
      · simpa using hcmem
    exact Filter.mem_of_superset hfU fun B hB ↦ by
      rw [heq]
      exact Set.mem_biUnion hfF hB
  · intro hFU
    rw [heq] at hFU
    have hsUnion : ⋃₀ ((F.image fun f ↦ subbasicOpen c ({f} : Set S)) : Set _) ∈
        (U : Filter (ClosedSpace c)) := by
      classical
      simpa [Set.sUnion_image] using hFU
    obtain ⟨W, hW, hWU⟩ := ultrafilter_mem_finset_sUnion U _ hsUnion
    classical
    obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.1 hW
    rw [mem_subbasicOpen_iff]
    intro hsub
    have hfAU : subbasicClosed c ({f} : Set S) ∈ (U : Filter (ClosedSpace c)) := hsub hfF
    exact Filter.empty_notMem (U : Filter (ClosedSpace c))
      (by simpa [← compl_subbasicClosed] using Filter.inter_mem hfAU hWU)

private lemma isCompact_sInter_subbasicOpen {S : Type*} {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) {f : Set (Set (HullKernel S))}
    (hf : f.Finite) (hfsub : f ⊆ hullKernelSubbasis S) :
    IsCompact ((Subtype.val : ClosedSpace c → HullKernel S) ⁻¹' ⋂₀ f) := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  induction f, hf using Set.Finite.induction_on with
  | empty =>
    simpa using (isCompact_univ : IsCompact (Set.univ : Set (ClosedSpace c)))
  | @insert U s _ hs ih =>
    have hUsub : U ∈ hullKernelSubbasis S := hfsub (Set.mem_insert U s)
    have hssub : s ⊆ hullKernelSubbasis S :=
      (Set.subset_insert U s).trans hfsub
    rw [mem_hullKernelSubbasis_iff] at hUsub
    obtain ⟨F, rfl⟩ := hUsub
    rw [Set.sInter_insert, Set.preimage_inter, ← subbasicOpen_eq_preimage]
    have h1_comp : IsCompact (subbasicOpen c (F : Set S)) :=
      quasi_compactness_of_subbasic_opens hc F
    have h1_open : IsOpen (subbasicOpen c (F : Set S)) :=
      isOpen_subbasicOpen c (F : Set S)
    have h2_comp : IsCompact ((Subtype.val : ClosedSpace c → HullKernel S) ⁻¹' ⋂₀ s) :=
      ih hssub
    have h2_open : IsOpen ((Subtype.val : ClosedSpace c → HullKernel S) ⁻¹' ⋂₀ s) :=
      (hs.isOpen_sInter fun V hV ↦ by
        have hVsub := hssub hV
        rw [mem_hullKernelSubbasis_iff] at hVsub
        obtain ⟨G, rfl⟩ := hVsub
        exact isOpen_hullKernelD_finset G).preimage continuous_subtype_val
    exact QuasiSeparatedSpace.inter_isCompact _ _ h1_open h1_comp h2_open h2_comp

/-- If `c` is an algebraic closure operator, then `closedSubspaceSet c` is a retrocompact subset of
`HullKernel S`. -/
theorem IsAlgebraicClosure.isRetrocompact {S : Type*} {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) : IsRetrocompact (closedSubspaceSet c) := by
  rw [isRetrocompact_iff_isSpectralMap_subtypeVal]
  have hb := isTopologicalBasis_of_subbasis (rfl :
    instTopologicalSpaceHullKernel S = generateFrom (hullKernelSubbasis S))
  refine TauCeti.isSpectralMap_of_isTopologicalBasis hb continuous_subtype_val ?_
  rintro _ ⟨f, ⟨hf, hfsub⟩, rfl⟩
  exact isCompact_sInter_subbasicOpen hc hf hfsub

/-- The subspace `ClosedSpace c` of `c`-closed subsets of `S` is a spectral space and a
retrocompact subset of `HullKernel S` if and only if `c` is algebraic. -/
theorem construction_of_spectral_space {S : Type*} (c : ClosureOperator (Set S)) :
    (SpectralSpace (ClosedSpace c) ∧ IsRetrocompact (closedSubspaceSet c)) ↔
      IsAlgebraicClosure c := by
  constructor
  · rintro ⟨_, hretro⟩
    rw [isAlgebraicClosure_def]
    intro A
    apply Set.Subset.antisymm
    · intro x hx
      have hspec : IsSpectralMap (Subtype.val : ClosedSpace c → HullKernel S) :=
        isRetrocompact_iff_isSpectralMap_subtypeVal.1 hretro
      have hDx_comp : IsCompact (subbasicOpen c ({x} : Set S)) := by
        rw [subbasicOpen_eq_preimage, ← Finset.coe_singleton]
        exact (isCompact_hullKernelD ({x} : Finset S)).preimage_of_isOpen hspec
          (isOpen_hullKernelD_finset ({x} : Finset S))
      have hcov : subbasicOpen c ({x} : Set S) ⊆ ⋃ a ∈ A, subbasicOpen c ({a} : Set S) := by
        intro B hBx
        rw [mem_subbasicOpen_iff, Set.singleton_subset_iff] at hBx
        by_contra hnot
        have hAB : A ⊆ B.carrier := by
          intro a haA
          by_contra haB
          exact hnot (Set.mem_biUnion haA (by simpa using haB))
        exact hBx (((c.monotone hAB).trans B.closure_carrier.le) hx)
      obtain ⟨F, hFA, hFfin, hsubF⟩ := hDx_comp.elim_finite_subcover_image
        (fun a _ ↦ isOpen_subbasicOpen c ({a} : Set S)) hcov
      classical
      let F' : Finset S := hFfin.toFinset
      have hF'A : (F' : Set S) ⊆ A := by simpa [F'] using hFA
      have hDF : subbasicOpen c ({x} : Set S) ⊆ subbasicOpen c (F' : Set S) := by
        intro B hBx
        obtain ⟨a, haF, hBa⟩ := Set.mem_iUnion₂.1 (hsubF hBx)
        have haF' : a ∈ (F' : Set S) := by simpa [F'] using haF
        rw [mem_subbasicOpen_iff]
        rw [mem_subbasicOpen_iff, Set.singleton_subset_iff] at hBa
        exact fun hsub' ↦ hBa (hsub' haF')
      have hVF : subbasicClosed c (F' : Set S) ⊆ subbasicClosed c ({x} : Set S) := by
        rw [← compl_subbasicOpen c (F' : Set S), ← compl_subbasicOpen c ({x} : Set S)]
        exact Set.compl_subset_compl.2 hDF
      have hmem : ClosedSpace.ofClosure c (F' : Set S) ∈ subbasicClosed c (F' : Set S) := by
        rw [mem_subbasicClosed_iff, ClosedSpace.carrier_ofClosure]
        exact c.le_closure (F' : Set S)
      have hxF' : x ∈ c (F' : Set S) := by
        have hxmem := hVF hmem
        simpa [mem_subbasicClosed_iff] using hxmem
      exact Set.mem_iUnion₂.2 ⟨F', hF'A, hxF'⟩
    · exact Set.iUnion₂_subset fun F hFA ↦ c.monotone hFA
  · exact fun hc ↦ ⟨hc.spectralSpace, hc.isRetrocompact⟩

/-! ### Non-algebraic closure on `[0, 1]` whose closed space is not spectral -/

/-- The unit interval `[0, 1]` equipped with `x * y = x ⊔ y = min(x, y)`. -/
@[ext]
structure UnitIntervalMin where
  /-- Underlying real value in `[0, 1]`. -/
  val : ℝ
  /-- Membership proof `val ∈ [0, 1]`. -/
  mem_Icc : val ∈ Set.Icc (0 : ℝ) 1

namespace UnitIntervalMin

/-- Zero element `0 ∈ [0, 1]`. -/
def zero : UnitIntervalMin := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- One element `1 ∈ [0, 1]`. -/
def one : UnitIntervalMin := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

instance instSemigroup : Semigroup UnitIntervalMin where
  mul x y := ⟨min x.val y.val, ⟨le_min x.mem_Icc.1 y.mem_Icc.1,
    (min_le_left _ _).trans x.mem_Icc.2⟩⟩
  mul_assoc x y z := UnitIntervalMin.ext (min_assoc x.val y.val z.val)

instance instSemilatticeSup : SemilatticeSup UnitIntervalMin where
  sup x y := ⟨min x.val y.val, ⟨le_min x.mem_Icc.1 y.mem_Icc.1,
    (min_le_left _ _).trans x.mem_Icc.2⟩⟩
  le x y := y.val ≤ x.val
  le_refl _ := le_rfl
  le_trans _ _ _ hxy hyz := hyz.trans hxy
  le_antisymm _ _ hxy hyx := UnitIntervalMin.ext (le_antisymm hyx hxy)
  le_sup_left x y := min_le_left x.val y.val
  le_sup_right x y := min_le_right x.val y.val
  sup_le _ _ _ hxz hyz := le_min hxz hyz

instance instIsSemilatticeOrderedSemigroup : IsSemilatticeOrderedSemigroup UnitIntervalMin where
  nonempty := ⟨zero⟩
  mul_sup _ _ _ := UnitIntervalMin.ext <| le_antisymm
    (le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
      (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))))
    (le_min (min_le_of_left_le (min_le_left _ _))
      (le_min (min_le_of_left_le (min_le_right _ _)) (min_le_of_right_le (min_le_right _ _))))
  sup_mul _ _ _ := UnitIntervalMin.ext <| le_antisymm
    (le_min (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
      (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)))
    (le_min (le_min (min_le_of_left_le (min_le_left _ _)) (min_le_of_right_le (min_le_left _ _)))
      (min_le_of_left_le (min_le_right _ _)))

end UnitIntervalMin

private lemma bddAbove_image_val (A : Set UnitIntervalMin) :
    BddAbove (UnitIntervalMin.val '' A) :=
  ⟨1, by rintro _ ⟨x, -, rfl⟩; exact x.mem_Icc.2⟩

/-- Raw closure map `A ↦ ∅` for `A = ∅` and `A ↦ [0, sup A]` for `A ≠ ∅` on `UnitIntervalMin`. -/
noncomputable def unitIntervalSupClosureFun (A : Set UnitIntervalMin) : Set UnitIntervalMin :=
  @ite _ A.Nonempty (Classical.propDecidable A.Nonempty)
    {x : UnitIntervalMin | x.val ≤ sSup (UnitIntervalMin.val '' A)} ∅

private lemma unitIntervalSupClosureFun_of_nonempty {A : Set UnitIntervalMin} (hA : A.Nonempty) :
    unitIntervalSupClosureFun A =
      {x : UnitIntervalMin | x.val ≤ sSup (UnitIntervalMin.val '' A)} := by
  classical
  unfold unitIntervalSupClosureFun
  simp [hA]

private lemma unitIntervalSupClosureFun_of_not_nonempty {A : Set UnitIntervalMin}
    (hA : ¬ A.Nonempty) : unitIntervalSupClosureFun A = ∅ := by
  classical
  unfold unitIntervalSupClosureFun
  simp [hA]

/-- Closure operator `A ↦ [0, sup A]` (`∅ ↦ ∅`) on `UnitIntervalMin`. -/
noncomputable def unitIntervalSupClosure : ClosureOperator (Set UnitIntervalMin) :=
  ClosureOperator.mk' unitIntervalSupClosureFun
    (by
      intro A B hAB x hx
      by_cases hA : A.Nonempty
      · have hB : B.Nonempty := hA.mono hAB
        rw [unitIntervalSupClosureFun_of_nonempty hA, Set.mem_ofPred] at hx
        rw [unitIntervalSupClosureFun_of_nonempty hB, Set.mem_ofPred]
        exact hx.trans (csSup_le_csSup (bddAbove_image_val B) (hA.image _)
          (Set.image_mono hAB))
      · rw [unitIntervalSupClosureFun_of_not_nonempty hA] at hx
        exact False.elim hx)
    (by
      intro A x hx
      have hA : A.Nonempty := ⟨x, hx⟩
      rw [unitIntervalSupClosureFun_of_nonempty hA, Set.mem_ofPred]
      exact le_csSup (bddAbove_image_val A) ⟨x, hx, rfl⟩)
    (by
      intro A x hx
      by_cases hA : A.Nonempty
      · rcases hA with ⟨a, ha⟩
        have hAne : A.Nonempty := ⟨a, ha⟩
        have hsa_nonneg : 0 ≤ sSup (UnitIntervalMin.val '' A) :=
          a.mem_Icc.1.trans (le_csSup (bddAbove_image_val A) ⟨a, ha, rfl⟩)
        have hcl_ne : (unitIntervalSupClosureFun A).Nonempty :=
          ⟨UnitIntervalMin.zero, by
            rw [unitIntervalSupClosureFun_of_nonempty hAne, Set.mem_ofPred]
            exact hsa_nonneg⟩
        rw [unitIntervalSupClosureFun_of_nonempty hcl_ne, Set.mem_ofPred] at hx
        rw [unitIntervalSupClosureFun_of_nonempty hAne, Set.mem_ofPred]
        refine hx.trans (csSup_le (hcl_ne.image _) ?_)
        rintro _ ⟨y, hy, rfl⟩
        rw [unitIntervalSupClosureFun_of_nonempty hAne, Set.mem_ofPred] at hy
        exact hy
      · rw [unitIntervalSupClosureFun_of_not_nonempty hA] at hx
        rw [unitIntervalSupClosureFun_of_not_nonempty (by simp)] at hx
        exact False.elim hx)

/-- The closure operator `unitIntervalSupClosure` on `[0, 1]` is not algebraic. -/
theorem not_isAlgebraicClosure_unitIntervalSupClosure :
    ¬ IsAlgebraicClosure unitIntervalSupClosure := by
  intro halg
  let seqPt : ℕ → UnitIntervalMin := fun n ↦
    ⟨1 - 1 / (n + 1 : ℝ), ⟨by
      have hdiv : 1 / (n + 1 : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
      linarith,
      by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith⟩⟩
  let A : Set UnitIntervalMin := Set.range seqPt
  have hAne : A.Nonempty := ⟨seqPt 0, 0, rfl⟩
  have hsupA : sSup (UnitIntervalMin.val '' A) = 1 := by
    apply le_antisymm
    · refine csSup_le (hAne.image _) ?_
      rintro _ ⟨x, -, rfl⟩
      exact x.mem_Icc.2
    · by_contra hlt
      push Not at hlt
      have hpos : 0 < 1 - sSup (UnitIntervalMin.val '' A) := by linarith
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      have hmem : (seqPt N).val ∈ UnitIntervalMin.val '' A := ⟨seqPt N, ⟨N, rfl⟩, rfl⟩
      have hle := le_csSup (bddAbove_image_val A) hmem
      dsimp only [seqPt] at hle
      linarith
  have hone_mem : UnitIntervalMin.one ∈ unitIntervalSupClosure A := by
    change UnitIntervalMin.one ∈ unitIntervalSupClosureFun A
    rw [unitIntervalSupClosureFun_of_nonempty hAne, Set.mem_ofPred, hsupA]
    exact le_rfl
  obtain ⟨F, hFA, honeF⟩ := halg.mem_closure_iff.1 hone_mem
  change UnitIntervalMin.one ∈ unitIntervalSupClosureFun (F : Set UnitIntervalMin) at honeF
  classical
  by_cases hFne : F.Nonempty
  · have hFset : (F : Set UnitIntervalMin).Nonempty := by exact_mod_cast hFne
    rw [unitIntervalSupClosureFun_of_nonempty hFset, Set.mem_ofPred] at honeF
    obtain ⟨x, hxF, hxm⟩ := Finset.mem_image.1
      (Finset.max'_mem (F.image UnitIntervalMin.val) (hFne.image UnitIntervalMin.val))
    have hsupF : sSup (UnitIntervalMin.val '' (F : Set UnitIntervalMin)) ≤ x.val := by
      refine csSup_le (hFset.image _) ?_
      rintro _ ⟨y, hyF, rfl⟩
      rw [hxm]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem UnitIntervalMin.val hyF)
    obtain ⟨n, rfl⟩ := hFA hxF
    have hlt1 : (seqPt n).val < 1 := by
      dsimp only [seqPt]
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    have h1le : (1 : ℝ) ≤ (seqPt n).val := honeF.trans hsupF
    linarith
  · have hFset : ¬ (F : Set UnitIntervalMin).Nonempty := by exact_mod_cast hFne
    rw [unitIntervalSupClosureFun_of_not_nonempty hFset] at honeF
    exact honeF

/-- Characterization of `unitIntervalSupClosure`-closed subsets: `A = ∅` or `A = [0, t]` for some
`t ∈ [0, 1]`. -/
theorem closedSpace_unitIntervalSupClosure_iff (A : Set UnitIntervalMin) :
    unitIntervalSupClosure.IsClosed A ↔
      A = ∅ ∨ ∃ t ∈ Set.Icc (0 : ℝ) 1, A = {x : UnitIntervalMin | x.val ≤ t} := by
  rw [ClosureOperator.isClosed_iff]
  change unitIntervalSupClosureFun A = A ↔ _
  constructor
  · intro hA
    by_cases hne : A.Nonempty
    · right
      rcases hne with ⟨a, ha⟩
      have hAne : A.Nonempty := ⟨a, ha⟩
      refine ⟨sSup (UnitIntervalMin.val '' A),
        ⟨a.mem_Icc.1.trans (le_csSup (bddAbove_image_val A) ⟨a, ha, rfl⟩),
         csSup_le (hAne.image _) (by rintro _ ⟨x, -, rfl⟩; exact x.mem_Icc.2)⟩, ?_⟩
      exact (unitIntervalSupClosureFun_of_nonempty hAne ▸ hA).symm
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact unitIntervalSupClosureFun_of_not_nonempty (by simp)
    · have hne : ({x : UnitIntervalMin | x.val ≤ t}).Nonempty :=
        ⟨UnitIntervalMin.zero, ht.1⟩
      have hsup : sSup (UnitIntervalMin.val '' {x : UnitIntervalMin | x.val ≤ t}) = t := by
        apply le_antisymm
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact hx
        · exact le_csSup (bddAbove_image_val _) ⟨⟨t, ht⟩, show t ≤ t from le_rfl, rfl⟩
      rw [unitIntervalSupClosureFun_of_nonempty hne, hsup]

private def unitIntervalPt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ClosedSpace unitIntervalSupClosure :=
  ⟨⟨{x : UnitIntervalMin | x.val ≤ t}⟩,
    (closedSpace_unitIntervalSupClosure_iff _).2 (Or.inr ⟨t, ht, rfl⟩)⟩

/-- Open subset `D_t = {∅} ∪ {[0, x] | 0 ≤ x < t}` of `ClosedSpace unitIntervalSupClosure`. -/
def unitIntervalOpenDt (t : ℝ) : Set (ClosedSpace unitIntervalSupClosure) :=
  {A : ClosedSpace unitIntervalSupClosure |
    A.carrier = ∅ ∨ ∃ x ∈ Set.Icc (0 : ℝ) 1, x < t ∧
      A.carrier = {y : UnitIntervalMin | y.val ≤ x}}

private lemma subbasicOpen_eq_unitIntervalOpenDt {F : Finset UnitIntervalMin} (hF : F.Nonempty) :
    subbasicOpen unitIntervalSupClosure (F : Set UnitIntervalMin) =
      unitIntervalOpenDt (sSup (UnitIntervalMin.val '' (F : Set UnitIntervalMin))) := by
  classical
  let s : ℝ := sSup (UnitIntervalMin.val '' (F : Set UnitIntervalMin))
  have hFset : (F : Set UnitIntervalMin).Nonempty := by exact_mod_cast hF
  obtain ⟨f₀, hf₀F, hf₀m⟩ := Finset.mem_image.1 (Finset.max'_mem (F.image UnitIntervalMin.val)
    (hF.image UnitIntervalMin.val))
  have hs_eq : s = f₀.val := by
    apply le_antisymm
    · refine csSup_le (hFset.image _) ?_
      rintro _ ⟨y, hyF, rfl⟩
      rw [hf₀m]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem UnitIntervalMin.val hyF)
    · exact le_csSup (bddAbove_image_val _) ⟨f₀, hf₀F, rfl⟩
  ext A
  rcases (closedSpace_unitIntervalSupClosure_iff A.carrier).1 A.2 with hA0 | ⟨x, hx, hAx⟩
  · constructor
    · intro _; exact Or.inl hA0
    · intro _
      rw [mem_subbasicOpen_iff, hA0]
      exact fun hsub ↦ Set.notMem_empty f₀ (hsub hf₀F)
  · constructor
    · intro hmem
      right
      refine ⟨x, hx, ?_, hAx⟩
      rw [mem_subbasicOpen_iff, hAx] at hmem
      by_contra hge
      push Not at hge
      apply hmem
      intro y hyF
      have hys : y.val ≤ s := le_csSup (bddAbove_image_val _) ⟨y, hyF, rfl⟩
      exact hys.trans hge
    · rintro (hA0 | ⟨x', hx', hx's, hAx'⟩)
      · exfalso
        have h0 : UnitIntervalMin.zero ∈ A.carrier := by rw [hAx]; exact hx.1
        rw [hA0] at h0
        exact h0
      · have hxx' : x = x' := by
          have h1 : (⟨x, hx⟩ : UnitIntervalMin) ∈ A.carrier := by
            rw [hAx]
            exact show x ≤ x from le_rfl
          rw [hAx'] at h1
          have h2 : (⟨x', hx'⟩ : UnitIntervalMin) ∈ A.carrier := by
            rw [hAx']
            exact show x' ≤ x' from le_rfl
          rw [hAx] at h2
          exact le_antisymm h1 h2
        subst hxx'
        rw [mem_subbasicOpen_iff, hAx]
        intro hsub
        have hf₀x : f₀.val ≤ x := hsub hf₀F
        linarith [hs_eq]

private lemma isOpen_unitIntervalOpenDt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsOpen (unitIntervalOpenDt t) := by
  have heq : unitIntervalOpenDt t =
      subbasicOpen unitIntervalSupClosure ({⟨t, ht⟩} : Set UnitIntervalMin) := by
    have h := subbasicOpen_eq_unitIntervalOpenDt (F := ({⟨t, ht⟩} : Finset UnitIntervalMin))
      (Finset.singleton_nonempty _)
    simpa using h.symm
  rw [heq]
  exact isOpen_subbasicOpen _ _

private lemma unitIntervalOpenDt_inter {s t : ℝ} :
    unitIntervalOpenDt s ∩ unitIntervalOpenDt t = unitIntervalOpenDt (min s t) := by
  ext A
  simp only [unitIntervalOpenDt, Set.mem_inter_iff, Set.mem_ofPred_eq, lt_min_iff]
  constructor
  · rintro ⟨h1 | ⟨x, hx, hxs, hAx⟩, h2 | ⟨x', hx', hx't, hAx'⟩⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · right
      have hxx' : x = x' := by
        have hle1 : (⟨x, hx⟩ : UnitIntervalMin) ∈ A.carrier := by
          rw [hAx]
          exact show x ≤ x from le_rfl
        rw [hAx'] at hle1
        have hle2 : (⟨x', hx'⟩ : UnitIntervalMin) ∈ A.carrier := by
          rw [hAx']
          exact show x' ≤ x' from le_rfl
        rw [hAx] at hle2
        exact le_antisymm hle1 hle2
      subst hxx'
      exact ⟨x, hx, ⟨hxs, hx't⟩, hAx⟩
  · rintro (hA0 | ⟨x, hx, ⟨hxs, hxt⟩, hAx⟩)
    · exact ⟨Or.inl hA0, Or.inl hA0⟩
    · exact ⟨Or.inr ⟨x, hx, hxs, hAx⟩, Or.inr ⟨x, hx, hxt, hAx⟩⟩

/-- Every nonempty proper open subset of `ClosedSpace unitIntervalSupClosure` is of the form
`unitIntervalOpenDt t` for some `t ∈ [0, 1]`. -/
theorem eq_unitIntervalOpenDt_of_isOpen_nonempty_ne_univ
    {U : Set (ClosedSpace unitIntervalSupClosure)}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUproper : U ≠ Set.univ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, U = unitIntervalOpenDt t := by
  classical
  have hb := isTopologicalBasis_of_subbasis (eq_generateFrom_subbasicOpen unitIntervalSupClosure)
  have hfinset_dt : ∀ (S : Finset (Set (ClosedSpace unitIntervalSupClosure))), S.Nonempty →
      (S : Set (Set (ClosedSpace unitIntervalSupClosure))) ⊆
        Set.range (fun F : Finset UnitIntervalMin ↦
          subbasicOpen unitIntervalSupClosure (F : Set UnitIntervalMin)) →
      (⋂₀ (S : Set (Set (ClosedSpace unitIntervalSupClosure)))).Nonempty →
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ⋂₀ (S : Set (Set (ClosedSpace unitIntervalSupClosure))) = unitIntervalOpenDt t := by
    intro S hSne
    induction hSne using Finset.Nonempty.cons_induction with
    | singleton W =>
      intro hfsub hBne
      have hWsub := @hfsub W (by simp)
      obtain ⟨F, rfl⟩ := hWsub
      dsimp only at hBne ⊢
      rw [Finset.coe_singleton, Set.sInter_singleton] at hBne ⊢
      have hFne : F.Nonempty := by
        by_contra hFe
        rw [Finset.not_nonempty_iff_eq_empty.1 hFe] at hBne
        obtain ⟨A, hA⟩ := hBne
        rw [Finset.coe_empty, mem_subbasicOpen_iff] at hA
        exact hA (Set.empty_subset _)
      have hFset : (F : Set UnitIntervalMin).Nonempty := by exact_mod_cast hFne
      rcases hFset with ⟨f₀, hf₀⟩
      have hFset' : (F : Set UnitIntervalMin).Nonempty := ⟨f₀, hf₀⟩
      refine ⟨sSup (UnitIntervalMin.val '' (F : Set UnitIntervalMin)),
        ⟨f₀.mem_Icc.1.trans (le_csSup (bddAbove_image_val _) ⟨f₀, hf₀, rfl⟩),
         csSup_le (hFset'.image _) (by rintro _ ⟨y, -, rfl⟩; exact y.mem_Icc.2)⟩,
        subbasicOpen_eq_unitIntervalOpenDt hFne⟩
    | cons W R hWR hRne ih =>
      intro hfsub hBne
      rw [Finset.coe_cons, Set.sInter_insert] at hBne ⊢
      have hWsub := @hfsub W (by simp)
      obtain ⟨F, rfl⟩ := hWsub
      dsimp only at hBne ⊢
      have hFne : F.Nonempty := by
        by_contra hFe
        rw [Finset.not_nonempty_iff_eq_empty.1 hFe] at hBne
        obtain ⟨A, hAW, _⟩ := hBne
        rw [Finset.coe_empty, mem_subbasicOpen_iff] at hAW
        exact hAW (Set.empty_subset _)
      have hFset : (F : Set UnitIntervalMin).Nonempty := by exact_mod_cast hFne
      rcases hFset with ⟨f₀, hf₀⟩
      have hFset' : (F : Set UnitIntervalMin).Nonempty := ⟨f₀, hf₀⟩
      have hRsub : (R : Set _) ⊆ _ := fun V hV ↦ hfsub (by simp [hV])
      obtain ⟨t₂, ht₂, hst₂⟩ := ih hRsub hBne.right
      let t₁ := sSup (UnitIntervalMin.val '' (F : Set UnitIntervalMin))
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨f₀.mem_Icc.1.trans (le_csSup (bddAbove_image_val _) ⟨f₀, hf₀, rfl⟩),
         csSup_le (hFset'.image _) (by rintro _ ⟨y, -, rfl⟩; exact y.mem_Icc.2)⟩
      refine ⟨min t₁ t₂, ⟨le_min ht₁.1 ht₂.1, (min_le_left _ _).trans ht₁.2⟩, ?_⟩
      rw [subbasicOpen_eq_unitIntervalOpenDt hFne, hst₂, unitIntervalOpenDt_inter]
  have hbasis_dt : ∀ B ∈ (fun f ↦ ⋂₀ f) ''
      {f : Set (Set (ClosedSpace unitIntervalSupClosure)) |
        f.Finite ∧ f ⊆ Set.range fun F : Finset UnitIntervalMin ↦
          subbasicOpen unitIntervalSupClosure (F : Set UnitIntervalMin)},
      B.Nonempty → B ⊆ U → ∃ t ∈ Set.Icc (0 : ℝ) 1, B = unitIntervalOpenDt t := by
    rintro _ ⟨f, ⟨hffin, hfsub⟩, rfl⟩ hBne hBU
    have hfname : f.Nonempty := by
      by_contra hfe
      have heq : f = ∅ := Set.not_nonempty_iff_eq_empty.1 hfe
      have huniv : (Set.univ : Set (ClosedSpace unitIntervalSupClosure)) ⊆ U := by
        simpa [heq] using hBU
      exact hUproper (Set.univ_subset_iff.1 huniv)
    let S := hffin.toFinset
    have hSne : S.Nonempty := hffin.toFinset_nonempty.2 hfname
    have hScoe : (S : Set _) = f := hffin.coe_toFinset
    obtain ⟨t, ht, hSt⟩ := hfinset_dt S hSne (by rwa [hScoe]) (by rwa [hScoe])
    rw [hScoe] at hSt
    exact ⟨t, ht, hSt⟩
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | unitIntervalOpenDt t ⊆ U}
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨B₀, hB₀b, hx₀B₀, hB₀U⟩ := hb.exists_subset_of_mem_open hx₀U hUo
  obtain ⟨t₀, ht₀, hB₀eq⟩ := hbasis_dt B₀ hB₀b ⟨x₀, hx₀B₀⟩ hB₀U
  have hTne : T.Nonempty := ⟨t₀, ht₀, hB₀eq ▸ hB₀U⟩
  have hTbdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  refine ⟨sSup T, ⟨ht₀.1.trans (le_csSup hTbdd ⟨ht₀, hB₀eq ▸ hB₀U⟩),
    csSup_le hTne fun _ ht ↦ ht.1.2⟩, ?_⟩
  apply Set.Subset.antisymm
  · intro A hAU
    obtain ⟨B, hBb, hAB, hBU⟩ := hb.exists_subset_of_mem_open hAU hUo
    obtain ⟨t, ht, hBeq⟩ := hbasis_dt B hBb ⟨A, hAB⟩ hBU
    have ht_le : t ≤ sSup T := le_csSup hTbdd ⟨ht, hBeq ▸ hBU⟩
    rw [hBeq] at hAB
    rcases hAB with hA0 | ⟨x, hx, hxt, hAx⟩
    · exact Or.inl hA0
    · exact Or.inr ⟨x, hx, hxt.trans_le ht_le, hAx⟩
  · rintro A (hA0 | ⟨x, hx, hxs, hAx⟩)
    · obtain ⟨t, ⟨-, htU⟩⟩ := hTne
      exact htU (Or.inl hA0)
    · obtain ⟨t, htT, hxt⟩ := exists_lt_of_lt_csSup hTne hxs
      exact htT.2 (Or.inr ⟨x, hx, hxt, hAx⟩)

/-- For every `t ∈ (0, 1]`, the open set `unitIntervalOpenDt t` is not quasi-compact. -/
theorem not_isCompact_unitIntervalOpenDt {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ¬ IsCompact (unitIntervalOpenDt t) := by
  intro hcomp
  let tn : ℕ → ℝ := fun n ↦ t * (1 - 1 / (n + 2 : ℝ))
  have htn_Icc : ∀ n, tn n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    have h1 : 1 / (n + 2 : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith)
    have hpos : 0 ≤ 1 - 1 / (n + 2 : ℝ) := by linarith
    refine ⟨mul_nonneg ht0.le hpos, ?_⟩
    have hle1 : 1 - 1 / (n + 2 : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    calc
      t * (1 - 1 / (n + 2 : ℝ)) ≤ t * 1 :=
        mul_le_mul_of_nonneg_left hle1 ht0.le
      _ = t := mul_one t
      _ ≤ 1 := ht1
  have htn_lt : ∀ n, tn n < t := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    nlinarith
  have hcov : unitIntervalOpenDt t ⊆ ⋃ n : ℕ, unitIntervalOpenDt (tn n) := by
    rintro A (hA0 | ⟨x, hx, hxt, hAx⟩)
    · exact Set.mem_iUnion.2 ⟨0, Or.inl hA0⟩
    · have hgap : 0 < (t - x) / t := div_pos (sub_pos.2 hxt) ht0
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgap
      refine Set.mem_iUnion.2 ⟨N, Or.inr ⟨x, hx, ?_, hAx⟩⟩
      have hdiv : 1 / (N + 2 : ℝ) < (t - x) / t := by
        have hle : 1 / (N + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hle.trans_lt hN
      have hmul : t * (1 / (N + 2 : ℝ)) < t - x := (lt_div_iff₀' ht0).1 hdiv
      change x < t * (1 - 1 / (N + 2 : ℝ))
      linarith
  obtain ⟨J, hJcov⟩ := hcomp.elim_finite_subcover (fun n ↦ unitIntervalOpenDt (tn n))
    (fun n ↦ isOpen_unitIntervalOpenDt (htn_Icc n)) hcov
  let M : ℕ := J.sup id
  have hmid_Icc : tn (M + 1) ∈ Set.Icc (0 : ℝ) 1 := htn_Icc (M + 1)
  let Amid : ClosedSpace unitIntervalSupClosure := unitIntervalPt (tn (M + 1)) hmid_Icc
  have hAmid_in : Amid ∈ unitIntervalOpenDt t :=
    Or.inr ⟨tn (M + 1), hmid_Icc, htn_lt (M + 1), rfl⟩
  obtain ⟨k, hkJ, hAmid_k⟩ := Set.mem_iUnion₂.1 (hJcov hAmid_in)
  rcases hAmid_k with h0 | ⟨x, hx, hxk, hAx⟩
  · have hz : UnitIntervalMin.zero ∈ Amid.carrier := hmid_Icc.1
    rw [h0] at hz
    exact hz
  · have hxx : x = tn (M + 1) := by
      have h1 : (⟨x, hx⟩ : UnitIntervalMin) ∈ Amid.carrier := by
        rw [hAx]
        exact show x ≤ x from le_rfl
      have h2 : (⟨tn (M + 1), hmid_Icc⟩ : UnitIntervalMin) ∈ Amid.carrier :=
        show tn (M + 1) ≤ tn (M + 1) from le_rfl
      rw [hAx] at h2
      exact le_antisymm h1 h2
    have hk_le : k ≤ M := Finset.le_sup (f := id) hkJ
    have hk_lt_real : (k : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_lt.2 (Nat.lt_succ_of_le hk_le)
    have hk_lt : (k : ℝ) + 2 < ((M + 1 : ℕ) : ℝ) + 2 := by linarith
    have hdiv : 1 / (((M + 1 : ℕ) : ℝ) + 2) < 1 / ((k : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) hk_lt
    have htn_mono : tn k < tn (M + 1) := by
      dsimp only [tn]
      nlinarith
    linarith

/-- `ClosedSpace unitIntervalSupClosure` is not a spectral space. -/
theorem not_spectralSpace_closedSpace_unitIntervalSupClosure :
    ¬ SpectralSpace (ClosedSpace unitIntervalSupClosure) := by
  intro hspec
  have hD1_open : IsOpen (unitIntervalOpenDt 1) :=
    isOpen_unitIntervalOpenDt ⟨zero_le_one, le_rfl⟩
  let pt0 : ClosedSpace unitIntervalSupClosure := unitIntervalPt 0 ⟨le_rfl, zero_le_one⟩
  have hpt0_mem : pt0 ∈ unitIntervalOpenDt 1 :=
    Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, zero_lt_one, rfl⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hpt0U, hUD1⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := ClosedSpace unitIntervalSupClosure))
      |>.exists_subset_of_mem_open hpt0_mem hD1_open
  have hUproper : U ≠ Set.univ := by
    intro hUuniv
    have hone_in : unitIntervalPt 1 ⟨zero_le_one, le_rfl⟩ ∈ unitIntervalOpenDt 1 :=
      hUD1 (hUuniv ▸ Set.mem_univ _)
    rcases hone_in with h0 | ⟨x, hx, hx1, hAx⟩
    · have hz : UnitIntervalMin.zero ∈ (unitIntervalPt 1 ⟨zero_le_one, le_rfl⟩).carrier :=
        zero_le_one
      rw [h0] at hz
      exact False.elim hz
    · have h1 : UnitIntervalMin.one ∈ (unitIntervalPt 1 ⟨zero_le_one, le_rfl⟩).carrier :=
        show (1 : ℝ) ≤ 1 from le_rfl
      rw [hAx] at h1
      change (1 : ℝ) ≤ x at h1
      linarith
  obtain ⟨t, ht, rfl⟩ := eq_unitIntervalOpenDt_of_isOpen_nonempty_ne_univ hUo ⟨pt0, hpt0U⟩ hUproper
  have ht0 : 0 < t := by
    rcases hpt0U with h0 | ⟨x, hx, hxt, _⟩
    · have hz : UnitIntervalMin.zero ∈ pt0.carrier := show (0 : ℝ) ≤ 0 from le_rfl
      rw [h0] at hz
      exact False.elim hz
    · exact hx.1.trans_lt hxt
  exact not_isCompact_unitIntervalOpenDt ht0 ht.2 hUc

end Papers.arxiv_2607_25674
