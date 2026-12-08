/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.Finite
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import PaperLib.Dynamics.Ergodic.ErdosProgression
import PaperLib.Dynamics.Ergodic.FurstenbergCorrespondence

/-!
# Translates of Infinite Restricted Sumsets in Countable Abelian Groups

This module develops the doubling subgroup `2G = {g + g : g ∈ G}` of an abelian group,
elementary pigeonhole and shift-localization properties for infinite restricted sumsets `B ⊕ B`,
Ackelsberg's dense restricted-sumset-avoiding construction when `[G : 2G] = ∞`, and the
Charamaras–Mountakis restricted sumset translate theorem when `[G : 2G] < ∞`, culminating in the
complete group-theoretic characterization of countable infinite abelian groups in which every set
of positive upper Banach density contains a translate of an infinite restricted sumset.

## Main definitions

* `AddCommGroup.twoSubgroup`: the doubling subgroup `2G ≤ G` defined as the range of
  multiplication by `2`.

## Main results

* `AddCommGroup.twoSubgroup_def`, `AddCommGroup.mem_twoSubgroup_iff`,
  `AddCommGroup.add_self_mem_twoSubgroup`: unfolding and elementwise characterization of
  `AddCommGroup.twoSubgroup`.
* `AddCommGroup.exists_mem_restrictedAdd_inter_twoSubgroup`,
  `AddCommGroup.mem_add_twoSubgroup_of_restrictedAdd_translate_subset`,
  `AddCommGroup.exists_subset_infinite_restrictedAdd_translate_iff`: pigeonhole intersection
  `(B ⊕ B) ∩ 2G ≠ ∅` under `[G : 2G] < ∞`, shift localization `t ∈ A + 2G` whenever
  `(B ⊕ B) + t ⊆ A` with `B` infinite, and equivalence between `B ⊆ G` and `B ⊆ A` formulations.
* `AddCommGroup.exists_infinite_restrictedAdd_translate_subset_coset`,
  `AddCommGroup.exists_subset_coset_infinite_restrictedAdd_translate`,
  `AddCommGroup.not_exists_infinite_restrictedAdd_translate_of_finite`: finite-index coset base
  cases and necessity of infiniteness of `G`.
* `AddCommGroup.ackelsberg_exists_avoiding_restrictedAdd`: Ackelsberg's counterexample theorem
  producing `A ⊆ Γ` with `d*(A) > 1 - ε` avoiding all infinite `(B ⊕ B) + t` whenever
  `[Γ : 2Γ] = ∞`.
* `AddCommGroup.charamaras_mountakis_restricted_sumset_translate`,
  `AddCommGroup.exists_infinite_restrictedAdd_translate_subset`,
  `AddCommGroup.finiteIndex_twoSubgroup_iff_forall_pos_upperBanachDensity`: the
  Charamaras–Mountakis restricted sumset translate theorem and the complete doubling-index
  characterization `[G : 2G] < ∞ ↔ ∀ A ⊆ G, 0 < d*(A) → ∃ B infinite, ∃ t, (B ⊕ B) + t ⊆ A`.

## References

* E. Ackelsberg, *Counterexamples to generalizations of the Erdős `B + B + t` problem*,
  Electron. J. Combin. **33** (2026), no. 3, Paper No. P3.89, Theorem 1.2.
* D. Charamaras and A. Mountakis, *Finding product sets in some classes of amenable groups*,
  Forum Math. Sigma **13** (2025), Paper No. e10, Corollary 1.13, doi:10.1017/fms.2024.155.
* B. Kra, J. Moreira, F. K. Richter, and D. Robertson, *Infinite sumsets in sets with positive
  density*, J. Amer. Math. Soc. **37** (2024), no. 3, 637–682, Conjecture 5.15,
  doi:10.1090/jams/1030.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.

## Tags

additive combinatorics, restricted sumset, doubling subgroup, upper Banach density, Folner sequence
-/

public section

open Filter
open scoped Pointwise Topology

namespace AddCommGroup

/-! ### Doubling subgroup and elementary pigeonhole localization -/

section DoublingSubgroup

/-- The doubling subgroup $2G = \{g + g : g \in G\}$ of an additive commutative group $G$,
defined as the range of multiplication by $2$. -/
@[expose] def twoSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  AddMonoidHom.range (nsmulAddMonoidHom 2)

/-- Definitional unfolding of `AddCommGroup.twoSubgroup`. -/
theorem twoSubgroup_def (G : Type*) [AddCommGroup G] :
    twoSubgroup G = AddMonoidHom.range (nsmulAddMonoidHom 2) := rfl

section Elementwise

variable {G : Type*} [AddCommGroup G]

/-- Membership in `AddCommGroup.twoSubgroup` holds if and only if the element is a double $g + g$.
-/
theorem mem_twoSubgroup_iff {x : G} : x ∈ twoSubgroup G ↔ ∃ g : G, g + g = x := by
  simp only [twoSubgroup, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, two_nsmul]

/-- Every sum $g + g$ of an element with itself belongs to `AddCommGroup.twoSubgroup`. -/
theorem add_self_mem_twoSubgroup (g : G) : g + g ∈ twoSubgroup G :=
  mem_twoSubgroup_iff.mpr ⟨g, rfl⟩

/-- If $[G : 2G] < \infty$, the restricted sumset $B \oplus B$ of any infinite subset
$B \subseteq G$ meets the doubling subgroup $2G$. -/
theorem exists_mem_restrictedAdd_inter_twoSubgroup [(twoSubgroup G).FiniteIndex] {B : Set G}
    (hB : B.Infinite) : (Set.restrictedAdd B B ∩ (twoSubgroup G : Set G)).Nonempty := by
  have _ : Finite (G ⧸ twoSubgroup G) := AddSubgroup.finite_quotient_of_finiteIndex
  have _ : Infinite B := hB.to_subtype
  obtain ⟨b₁, b₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun b : B ↦ (b.1 : G ⧸ twoSubgroup G))
  have hdiff : -b₁.1 + b₂.1 ∈ twoSubgroup G := QuotientAddGroup.eq.mp heq
  obtain ⟨g, hg⟩ := mem_twoSubgroup_iff.mp hdiff
  refine ⟨b₁.1 + b₂.1, ⟨b₁.1, b₁.2, b₂.1, b₂.2, Subtype.val_injective.ne hne, rfl⟩, ?_⟩
  refine mem_twoSubgroup_iff.mpr ⟨b₁.1 + g, ?_⟩
  calc
    (b₁.1 + g) + (b₁.1 + g) = (b₁.1 + b₁.1) + (g + g) := by abel
    _ = (b₁.1 + b₁.1) + (-b₁.1 + b₂.1) := by rw [hg]
    _ = b₁.1 + b₂.1 := by abel

/-- Moving-the-translate localization: if $[G : 2G] < \infty$, $B \subseteq G$ is infinite, and
$(B \oplus B) + t \subseteq A$, then the shift $t$ belongs to $A + 2G$. -/
theorem mem_add_twoSubgroup_of_restrictedAdd_translate_subset [(twoSubgroup G).FiniteIndex]
    {B A : Set G} {t : G} (hB : B.Infinite) (hsub : (· + t) '' Set.restrictedAdd B B ⊆ A) :
    t ∈ A + (twoSubgroup G : Set G) := by
  obtain ⟨x, hxB, hx2⟩ := exists_mem_restrictedAdd_inter_twoSubgroup hB
  have hxt : x + t ∈ A := hsub ⟨x, hxB, rfl⟩
  exact ⟨x + t, hxt, -x, (twoSubgroup G).neg_mem hx2, add_neg_cancel_comm x t⟩

/-- In any abelian group $G$, the existence of an infinite subset $B \subseteq A$ and shift
$t \in G$ with $(B \oplus B) + t \subseteq A$ is equivalent to the existence of an arbitrary
infinite subset $B \subseteq G$ and shift $t \in G$ with $(B \oplus B) + t \subseteq A$. -/
theorem exists_subset_infinite_restrictedAdd_translate_iff (A : Set G) :
    (∃ B : Set G, B ⊆ A ∧ B.Infinite ∧ ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ A) ↔
      ∃ B : Set G, B.Infinite ∧ ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ A := by
  constructor
  · rintro ⟨B, -, hB, t, ht⟩
    exact ⟨B, hB, t, ht⟩
  · rintro ⟨B', hB', t', ht'⟩
    obtain ⟨b₀, hb₀⟩ := hB'.nonempty
    let f : G → G := fun b ↦ b₀ + b + t'
    have hf_inj : Function.Injective f := fun x y h ↦
      add_left_cancel (add_right_cancel h)
    refine ⟨f '' (B' \ {b₀}), ?_, (hB'.sdiff (Set.finite_singleton b₀)).image hf_inj.injOn,
      -(b₀ + b₀ + t'), ?_⟩
    · rintro _ ⟨b, ⟨hb, hne⟩, rfl⟩
      exact ht' ⟨b₀ + b, ⟨b₀, hb₀, b, hb, Ne.symm hne, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨_, ⟨b₁, ⟨hb₁, -⟩, rfl⟩, _, ⟨b₂, ⟨hb₂, -⟩, rfl⟩, hne, rfl⟩, rfl⟩
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg f h)
      have hmem : (b₁ + b₂) + t' ∈ A := ht' ⟨b₁ + b₂, ⟨b₁, hb₁, b₂, hb₂, hb_ne, rfl⟩, rfl⟩
      have hshift : (fun x ↦ x + -(b₀ + b₀ + t')) (f b₁ + f b₂) = (b₁ + b₂) + t' := by
        dsimp only [f]
        abel
      exact hshift ▸ hmem

end Elementwise

end DoublingSubgroup

/-! ### Coset base cases and necessity of infiniteness -/

section BaseAndFiniteSharpness

private lemma infinite_coe_of_finiteIndex {G : Type*} [AddCommGroup G] [Infinite G]
    (H : AddSubgroup G) [H.FiniteIndex] : (H : Set G).Infinite := by
  intro hfin
  have _ : Finite (G ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
  choose s hs using (QuotientAddGroup.mk_surjective (s := H))
  have huniv_fin : (⋃ q ∈ (Set.univ : Set (G ⧸ H)), (s q + ·) '' (H : Set G)).Finite :=
    Set.finite_univ.biUnion fun q _ ↦ hfin.image _
  have huniv_eq : (⋃ q ∈ (Set.univ : Set (G ⧸ H)), (s q + ·) '' (H : Set G)) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_image, SetLike.mem_coe, exists_true_left,
      iff_true]
    exact ⟨(g : G ⧸ H), -(s (g : G ⧸ H)) + g, QuotientAddGroup.eq.mp (hs (g : G ⧸ H)), by simp⟩
  rw [huniv_eq] at huniv_fin
  exact Set.infinite_univ huniv_fin

/-- Coset base case: in any infinite abelian group $G$, for every finite-index subgroup $H \le G$
and coset representative $r \in G$, there exists an infinite subset $B \subseteq G$ such that
$x + r \in r + H$ for all $x \in B \oplus B$. -/
theorem exists_infinite_restrictedAdd_translate_subset_coset {G : Type*} [AddCommGroup G]
    [Infinite G] (H : AddSubgroup G) [H.FiniteIndex] (r : G) :
    ∃ B : Set G, B.Infinite ∧ ∀ x ∈ Set.restrictedAdd B B, x + r ∈ (r + ·) '' (H : Set G) := by
  refine ⟨(H : Set G), infinite_coe_of_finiteIndex H, ?_⟩
  rintro _ ⟨b, hb, c, hc, -, rfl⟩
  exact ⟨b + c, H.add_mem hb hc, add_comm r (b + c)⟩

/-- Subsetted coset base case: for every coset $r + H$ of a finite-index subgroup $H$ in an
infinite abelian group $G$, there exist an infinite subset $B \subseteq r + H$ and a shift
$t \in G$ such that $(B \oplus B) + t \subseteq r + H$. -/
theorem exists_subset_coset_infinite_restrictedAdd_translate {G : Type*} [AddCommGroup G]
    [Infinite G] (H : AddSubgroup G) [H.FiniteIndex] (r : G) :
    ∃ B : Set G, B ⊆ (r + ·) '' (H : Set G) ∧ B.Infinite ∧
      ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ (r + ·) '' (H : Set G) := by
  refine ⟨(r + ·) '' (H : Set G), Set.Subset.rfl,
    (infinite_coe_of_finiteIndex H).image (add_right_injective r).injOn, -r, ?_⟩
  rintro _ ⟨_, ⟨_, ⟨h₁, hh₁, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, -, rfl⟩, rfl⟩
  refine ⟨h₁ + h₂, H.add_mem hh₁ hh₂, ?_⟩
  calc
    r + (h₁ + h₂) = ((r + h₁) + (h₂ + r)) + -r := by simp [add_assoc]
    _ = ((r + h₁) + (r + h₂)) + -r := by rw [add_comm h₂ r]

/-- Necessity of `[Infinite G]`: in a finite abelian group $G$, no subset $A \subseteq G$ contains
a translate of $B \oplus B$ for an infinite subset $B \subseteq G$. -/
theorem not_exists_infinite_restrictedAdd_translate_of_finite {G : Type*} [AddCommGroup G]
    [Finite G] (A : Set G) :
    ¬ ∃ B : Set G, B.Infinite ∧ ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ A := by
  rintro ⟨B, hB, -⟩
  exact hB (Set.toFinite B)

end BaseAndFiniteSharpness

/-! ### Ackelsberg's counterexample when $[Γ : 2Γ] = \infty$ -/

section AckelsbergSharpness

@[instance_reducible]
private def instModuleZModTwoTwoSubgroupQuot {Γ : Type*} [AddCommGroup Γ] :
    Module (ZMod 2) (Γ ⧸ twoSubgroup Γ) :=
  QuotientAddGroup.zmodModule (n := 2) fun g ↦
    mem_twoSubgroup_iff.mpr ⟨g, (two_nsmul g).symm⟩

attribute [local instance] instModuleZModTwoTwoSubgroupQuot

private lemma finsupp_zmod_two_add_self (v : ℕ →₀ ZMod 2) : v + v = 0 := by
  ext n
  exact CharTwo.add_self_eq_zero (v n)

private lemma exists_surjective_hom_finsupp_zmod_two {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (hinf : ¬ (twoSubgroup Γ).FiniteIndex) :
    ∃ π : Γ →+ (ℕ →₀ ZMod 2),
      Function.Surjective π ∧ ∀ g : Γ, π g = 0 ↔ g ∈ twoSubgroup Γ := by
  let Q := Γ ⧸ twoSubgroup Γ
  let q : Γ →+ Q := QuotientAddGroup.mk' (twoSubgroup Γ)
  have hq_surj : Function.Surjective q := QuotientAddGroup.mk'_surjective (twoSubgroup Γ)
  have _ : Infinite Q :=
    not_finite_iff_infinite.mp fun hfin ↦
      hinf (@AddSubgroup.finiteIndex_of_finite_quotient Γ _ (twoSubgroup Γ) hfin)
  have _ : Countable Q := hq_surj.countable
  let b := Module.Basis.ofVectorSpace (ZMod 2) Q
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod 2) Q
  have _ : Infinite ι := by
    refine not_finite_iff_infinite.mp fun _ ↦ ?_
    have hinj : Function.Injective (fun z : Q ↦ (b.repr z : ι → ZMod 2)) :=
      DFunLike.coe_injective.comp b.repr.injective
    exact @not_finite Q _ (Finite.of_injective _ hinj)
  obtain ⟨f_to, hf_to⟩ := exists_injective_nat ι
  obtain ⟨e⟩ := Function.Embedding.antisymm ⟨f_to, hf_to⟩ (Infinite.natEmbedding ι)
  let φ : Q ≃+ (ℕ →₀ ZMod 2) := b.repr.toAddEquiv.trans (Finsupp.domCongr e)
  refine ⟨φ.toAddMonoidHom.comp q, φ.surjective.comp hq_surj, fun g ↦ ?_⟩
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff φ φ.injective]
  exact QuotientAddGroup.eq_zero_iff g

private noncomputable def windowHom (M L : ℕ) : (ℕ →₀ ZMod 2) →+ (Fin L → ZMod 2) where
  toFun v i := v (M + 1 + i.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma windowHom_surjective (M L : ℕ) : Function.Surjective (windowHom M L) := by
  intro w
  refine ⟨∑ i : Fin L, Finsupp.single (M + 1 + i.1) (w i), ?_⟩
  funext j
  change (∑ i : Fin L, Finsupp.single (M + 1 + i.1) (w i)) (M + 1 + j.1) = w j
  rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single j]
  · exact Finsupp.single_eq_same
  · intro i _ hij
    exact Finsupp.single_eq_of_ne fun heq ↦ hij (Fin.ext (by omega))
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private noncomputable def windowKer {Γ : Type*} [AddCommGroup Γ] (π : Γ →+ (ℕ →₀ ZMod 2))
    (M L : ℕ) : AddSubgroup Γ :=
  ((windowHom M L).comp π).ker

private lemma windowKer_finiteIndex_and_index {Γ : Type*} [AddCommGroup Γ]
    {π : Γ →+ (ℕ →₀ ZMod 2)} (hπ : Function.Surjective π) (M L : ℕ) :
    (windowKer π M L).FiniteIndex ∧ (windowKer π M L).index = 2 ^ L := by
  have hsurj : Function.Surjective ((windowHom M L).comp π) :=
    (windowHom_surjective M L).comp hπ
  let e := QuotientAddGroup.quotientKerEquivOfSurjective ((windowHom M L).comp π) hsurj
  have hfin : Finite (Γ ⧸ windowKer π M L) := Finite.of_equiv _ e.symm.toEquiv
  have hfi : (windowKer π M L).FiniteIndex :=
    @AddSubgroup.finiteIndex_of_finite_quotient Γ _ (windowKer π M L) hfin
  refine ⟨hfi, ?_⟩
  rw [AddSubgroup.index_eq_card]
  dsimp only [windowKer]
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2,
    Fintype.card_fin]

private def maxCoord (v : ℕ →₀ ZMod 2) : ℕ :=
  v.support.sup id

private lemma le_maxCoord_of_ne_zero {v : ℕ →₀ ZMod 2} {c : ℕ} (hc : v c ≠ 0) :
    c ≤ maxCoord v :=
  Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hc)

private lemma apply_eq_zero_of_maxCoord_lt {v : ℕ →₀ ZMod 2} {c : ℕ} (hc : maxCoord v < c) :
    v c = 0 := by
  by_contra hne
  exact (le_maxCoord_of_ne_zero hne).not_gt hc

private lemma maxCoord_single_add_eq {B : ℕ} {w : ℕ →₀ ZMod 2} (hw : maxCoord w < B) :
    maxCoord (Finsupp.single B (1 : ZMod 2) + w) = B := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc ↦ ?_
    dsimp only [id]
    have hne : (Finsupp.single B (1 : ZMod 2) + w) c ≠ 0 := Finsupp.mem_support_iff.mp hc
    by_cases hcB : c = B
    · omega
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hcB, zero_add] at hne
      exact (le_maxCoord_of_ne_zero hne).trans hw.le
  · refine le_maxCoord_of_ne_zero ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_same, apply_eq_zero_of_maxCoord_lt hw, add_zero]
    decide

private lemma eventually_all_cosets_windowKer {Γ : Type*} [AddCommGroup Γ]
    {π : Γ →+ (ℕ →₀ ZMod 2)} (hπ : Function.Surjective π) {Θ : ℕ → Finset Γ}
    (hΘ : IsFolnerSeq Θ) (M L : ℕ) :
    ∀ᶠ N in atTop, ∀ g : Γ,
      folnerRelDensity (Θ N) ((g + ·) '' (windowKer π M L : Set Γ)) ≤ 2 * (1 / 2 : ℝ) ^ L := by
  obtain ⟨hfi, hidx⟩ := windowKer_finiteIndex_and_index hπ M L
  let H := windowKer π M L
  have _ : Finite (Γ ⧸ H) := @AddSubgroup.finite_quotient_of_finiteIndex Γ _ H hfi
  choose s hs using (QuotientAddGroup.mk_surjective (s := H))
  have hq : ∀ q : Γ ⧸ H, ∀ᶠ N in atTop,
      folnerRelDensity (Θ N) ((s q + ·) '' (H : Set Γ)) ≤ 2 * (1 / 2 : ℝ) ^ L := fun q ↦ by
    have htend := @IsFolnerSeq.tendsto_folnerRelDensity_coset Γ _ H hfi Θ hΘ (s q)
    have hlim : (1 : ℝ) / (H.index : ℝ) = (1 / 2 : ℝ) ^ L := by
      rw [hidx, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
    rw [hlim] at htend
    have hlt : (1 / 2 : ℝ) ^ L < 2 * (1 / 2 : ℝ) ^ L := lt_two_mul_self (by positivity)
    exact (htend.eventually (gt_mem_nhds hlt)).mono fun _ hN ↦ hN.le
  refine (Filter.eventually_all.mpr hq).mono fun N hN g ↦ ?_
  have hcoset : ((g + ·) '' (H : Set Γ)) = ((s (g : Γ ⧸ H) + ·) '' (H : Set Γ)) := by
    have hdiff : -(s (g : Γ ⧸ H)) + g ∈ H := QuotientAddGroup.eq.mp (hs (g : Γ ⧸ H))
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(-(s (g : Γ ⧸ H)) + g) + h, H.add_mem hdiff hh, by abel⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨-(-s (g : Γ ⧸ H) + g) + h, H.add_mem (H.neg_mem hdiff) hh, by abel⟩
  rw [hcoset]
  exact hN (g : Γ ⧸ H)

private lemma exists_ackelsberg_next_N {Γ : Type*} [AddCommGroup Γ] {π : Γ →+ (ℕ →₀ ZMod 2)}
    (hπ : Function.Surjective π) {Θ : ℕ → Finset Γ} (hΘ : IsFolnerSeq Θ) (L : ℕ → ℕ)
    (prevN k : ℕ) (Mj : Fin k → ℕ) :
    ∃ N : ℕ, prevN < N ∧ ∀ (j : Fin k) (g : Γ),
      folnerRelDensity (Θ N) ((g + ·) '' (windowKer π (Mj j) (L j.1) : Set Γ)) ≤
        2 * (1 / 2 : ℝ) ^ (L j.1) := by
  have hall : ∀ᶠ N in atTop, ∀ (j : Fin k) (g : Γ),
      folnerRelDensity (Θ N) ((g + ·) '' (windowKer π (Mj j) (L j.1) : Set Γ)) ≤
        2 * (1 / 2 : ℝ) ^ (L j.1) :=
    Filter.eventually_all.mpr fun j ↦ eventually_all_cosets_windowKer hπ hΘ (Mj j) (L j.1)
  exact ((eventually_gt_atTop prevN).and hall).exists

private noncomputable def ackelsbergStep {Γ : Type*} [AddCommGroup Γ] {π : Γ →+ (ℕ →₀ ZMod 2)}
    (hπ : Function.Surjective π) {Θ : ℕ → Finset Γ} (hΘ : IsFolnerSeq Θ) (L : ℕ → ℕ)
    (k : ℕ) (prev : ∀ j, j < k → ℕ × ℕ × ℕ × Γ) : ℕ × ℕ × ℕ × Γ :=
  let prevN : ℕ :=
    if hk : 0 < k then (prev (k - 1) (Nat.sub_lt hk zero_lt_one)).1 else 0
  let prevBound : ℕ :=
    if hk : 0 < k then
      let p := prev (k - 1) (Nat.sub_lt hk zero_lt_one)
      p.2.1 + p.2.2.1 + L (k - 1)
    else 0
  let Mj : Fin k → ℕ := fun j ↦ (prev j.1 j.2).2.2.1
  let hexN := exists_ackelsberg_next_N hπ hΘ L prevN k Mj
  let Nk : ℕ := Classical.choose hexN
  let Bk : ℕ := max prevBound ((Θ Nk).sup fun x ↦ maxCoord (π x)) + 1
  let Mk : ℕ := Bk + 1
  let rk : Γ := Classical.choose (hπ (Finsupp.single Bk 1))
  (Nk, Bk, Mk, rk)

private lemma folnerRelDensity_biUnion_range_le {α : Type*} (F : Finset α) (A : Set α)
    (E : ℕ → Set α) (k : ℕ) :
    folnerRelDensity F (A ∪ ⋃ j ∈ Finset.range k, E j) ≤
      folnerRelDensity F A + ∑ j ∈ Finset.range k, folnerRelDensity F (E j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hunion : (A ∪ ⋃ j ∈ Finset.range (k + 1), E j) =
        (A ∪ ⋃ j ∈ Finset.range k, E j) ∪ E k := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, le_iff_lt_or_eq]
      constructor
      · rintro (hxA | ⟨j, hjk | rfl, hxj⟩)
        · exact Or.inl (Or.inl hxA)
        · exact Or.inl (Or.inr ⟨j, hjk, hxj⟩)
        · exact Or.inr hxj
      · rintro ((hxA | ⟨j, hjk, hxj⟩) | hxk)
        · exact Or.inl hxA
        · exact Or.inr ⟨j, Or.inl hjk, hxj⟩
        · exact Or.inr ⟨k, Or.inr rfl, hxk⟩
    rw [hunion, Finset.sum_range_succ]
    exact (folnerRelDensity_union_le F _ (E k)).trans (by linarith)

private lemma sum_two_mul_half_pow_le (r k : ℕ) :
    ∑ j ∈ Finset.range k, 2 * (1 / 2 : ℝ) ^ (j + r + 3) ≤ (1 / 2 : ℝ) ^ (r + 1) := by
  have htel : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 * (1 / 2 : ℝ) ^ (j + r + 3) =
      (1 / 2 : ℝ) ^ (r + 1) - (1 / 2 : ℝ) ^ (m + r + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (1 / 2 : ℝ) ^ (m + r + 3) = (1 / 2 : ℝ) ^ (m + r + 1) * (1 / 4 : ℝ) := by
        rw [show m + r + 3 = (m + r + 1) + 2 by omega, pow_add]
        norm_num
      have hnext : (1 / 2 : ℝ) ^ (m + 1 + r + 1) = (1 / 2 : ℝ) ^ (m + r + 1) * (1 / 2 : ℝ) := by
        rw [show m + 1 + r + 1 = (m + r + 1) + 1 by omega, pow_succ]
      rw [hpow, hnext]
      ring
  rw [htel k]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + r + 1) by positivity]

private lemma finite_fiber_iUnion_of_maxCoord {Γ : Type*} [AddCommGroup Γ]
    (π : Γ →+ (ℕ →₀ ZMod 2)) {Bseq : ℕ → ℕ} (hB_strictMono : StrictMono Bseq)
    {Φ : ℕ → Finset Γ}
    (hΦ_maxCoord : ∀ (k : ℕ) {x : Γ}, x ∈ (Φ k : Set Γ) → maxCoord (π x) = Bseq k)
    (z : ℕ →₀ ZMod 2) :
    ({x ∈ ⋃ k : ℕ, (Φ k : Set Γ) | π x = z}).Finite := by
  by_cases hex : ∃ k₀ : ℕ, Bseq k₀ = maxCoord z
  · obtain ⟨k₀, hk₀⟩ := hex
    refine (Φ k₀).finite_toSet.subset ?_
    rintro x ⟨hxU, hxz⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    have hBk : Bseq k = Bseq k₀ := by rw [← hΦ_maxCoord k hxk, hxz, hk₀]
    rwa [hB_strictMono.injective hBk] at hxk
  · have hemp : {x ∈ ⋃ k : ℕ, (Φ k : Set Γ) | π x = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hxU, hxz⟩ ↦ by
        obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
        exact hex ⟨k, (hΦ_maxCoord k hxk).symm.trans (congrArg maxCoord hxz)⟩
    rw [hemp]
    exact Set.finite_empty

private lemma ackelsberg_avoid_infinite {Γ : Type*} [AddCommGroup Γ]
    (π : Γ →+ (ℕ →₀ ZMod 2)) {Bseq Mseq L : ℕ → ℕ} (hB_strictMono : StrictMono Bseq)
    (hM_strictMono : StrictMono Mseq) {Φ : ℕ → Finset Γ}
    (hΦ_maxCoord : ∀ (k : ℕ) {x : Γ}, x ∈ (Φ k : Set Γ) → maxCoord (π x) = Bseq k)
    {B : Set Γ} (t : Γ)
    (hsub : (· + t) '' Set.restrictedAdd B B ⊆
      π ⁻¹' {v | ∀ j : ℕ, Mseq j + L j < maxCoord v → ∃ i : Fin (L j), v (Mseq j + 1 + i.1) ≠ 0} ∩
        ⋃ k : ℕ, (Φ k : Set Γ)) :
    B.Finite := by
  let U : Set (ℕ →₀ ZMod 2) :=
    {v | ∀ j : ℕ, Mseq j + L j < maxCoord v → ∃ i : Fin (L j), v (Mseq j + 1 + i.1) ≠ 0}
  let A : Set Γ := π ⁻¹' U ∩ ⋃ k : ℕ, (Φ k : Set Γ)
  change (· + t) '' Set.restrictedAdd B B ⊆ A at hsub
  by_contra hB_inf
  change B.Infinite at hB_inf
  -- Step 1: show the image `π '' B` is infinite, since each `π`-fiber in `A` is finite.
  have hX_inf : (π '' B).Infinite := by
    intro hX_fin
    have hB_not_fin : ¬ (⋃ z ∈ π '' B, B ∩ π ⁻¹' {z}).Finite := by
      have hB_eq : (⋃ z ∈ π '' B, B ∩ π ⁻¹' {z}) = B := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, ⟨hxB, -⟩⟩; exact hxB, fun hxB ↦ ⟨π x, ⟨x, hxB, rfl⟩, hxB, rfl⟩⟩
      rwa [hB_eq]
    have hex_z : ∃ z ∈ π '' B, (B ∩ π ⁻¹' {z}).Infinite := by
      by_contra! hall_fin
      exact hB_not_fin (hX_fin.biUnion hall_fin)
    obtain ⟨z, -, hBz_inf⟩ := hex_z
    obtain ⟨b₀, hb₀B, hb₀z⟩ := hBz_inf.nonempty
    have hdiff_inf : ((B ∩ π ⁻¹' {z}) \ {b₀}).Infinite :=
      hBz_inf.sdiff (Set.finite_singleton b₀)
    let g : Γ → Γ := fun b ↦ b₀ + b + t
    have hg_inj : Function.Injective g := fun x y h ↦
      add_left_cancel (add_right_cancel h)
    have himg_inf : (g '' ((B ∩ π ⁻¹' {z}) \ {b₀})).Infinite := hdiff_inf.image hg_inj.injOn
    refine himg_inf ((finite_fiber_iUnion_of_maxCoord π hB_strictMono hΦ_maxCoord (π t)).subset ?_)
    rintro _ ⟨b, ⟨⟨hbB, hbz⟩, hne⟩, rfl⟩
    have hgA : b₀ + b + t ∈ A :=
      hsub ⟨b₀ + b, ⟨b₀, hb₀B, b, hbB, Ne.symm hne, rfl⟩, rfl⟩
    refine ⟨hgA.2, ?_⟩
    change π (b₀ + b + t) = π t
    have hzb₀ : π b₀ = z := hb₀z
    have hzb : π b = z := hbz
    rw [π.map_add, π.map_add, hzb₀, hzb, finsupp_zmod_two_add_self z, zero_add]
  -- Step 2: pigeonhole on the window `[0, M_j + L_j]` for `j = maxCoord (π t) + 1` contradicts
  -- `π (b₁ + b₂ + t) ∈ U`.
  let j : ℕ := maxCoord (π t) + 1
  have hj_lt_M : maxCoord (π t) < Mseq j :=
    (Nat.lt_succ_self _).trans_le (hM_strictMono.id_le j)
  have _ : Infinite (π '' B) := hX_inf.to_subtype
  obtain ⟨u₁, u₂, hu_ne, hres⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun u : π '' B ↦ (fun i : Fin (Mseq j + L j + 1) ↦ u.1 i.1))
  obtain ⟨b₁, hb₁B, hv₁_eq⟩ := u₁.2
  obtain ⟨b₂, hb₂B, hv₂_eq⟩ := u₂.2
  have hv_ne : u₁.1 ≠ u₂.1 := Subtype.val_injective.ne hu_ne
  have hb_ne : b₁ ≠ b₂ := fun h ↦ hv_ne (by rw [← hv₁_eq, ← hv₂_eq, h])
  have hvU : π (b₁ + b₂ + t) ∈ U :=
    (hsub ⟨b₁ + b₂, ⟨b₁, hb₁B, b₂, hb₂B, hb_ne, rfl⟩, rfl⟩).1
  obtain ⟨c, hc_ne⟩ := DFunLike.ne_iff.mp hv_ne
  have hc_gt : Mseq j + L j < c := by
    by_contra hle
    exact hc_ne (congrFun hres ⟨c, by omega⟩)
  have hvc_ne : (π (b₁ + b₂ + t)) c ≠ 0 := by
    rw [π.map_add, π.map_add, hv₁_eq, hv₂_eq, Finsupp.add_apply, Finsupp.add_apply,
      apply_eq_zero_of_maxCoord_lt
        (hj_lt_M.trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc_gt)),
      add_zero]
    exact mt CharTwo.add_eq_zero.mp hc_ne
  have hmax_gt : Mseq j + L j < maxCoord (π (b₁ + b₂ + t)) :=
    hc_gt.trans_le (le_maxCoord_of_ne_zero hvc_ne)
  obtain ⟨i, hi_ne⟩ := hvU j hmax_gt
  refine hi_ne ?_
  have hi_eq : u₁.1 (Mseq j + 1 + i.1) = u₂.1 (Mseq j + 1 + i.1) :=
    congrFun hres ⟨Mseq j + 1 + i.1, by omega⟩
  rw [π.map_add, π.map_add, hv₁_eq, hv₂_eq, Finsupp.add_apply, Finsupp.add_apply, hi_eq,
    CharTwo.add_self_eq_zero, zero_add]
  exact apply_eq_zero_of_maxCoord_lt (hj_lt_M.trans (by omega))

/-- **Ackelsberg's Restricted Sumset Counterexample Theorem** (Ethan Ackelsberg, *Electronic
Journal of Combinatorics* 33 (2026), no. 3, Paper No. P3.89, Theorem 1.2): in every countable
abelian group $\Gamma$ whose doubling subgroup $2\Gamma$ has infinite index, for every
$\varepsilon > 0$ there exists a subset $A \subseteq \Gamma$ with $d^*(A) > 1 - \varepsilon$
containing no translate $(B \oplus B) + t$ of the restricted sumset of an infinite set
$B \subseteq \Gamma$. -/
theorem ackelsberg_exists_avoiding_restrictedAdd {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    (hinf : ¬ (twoSubgroup Γ).FiniteIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Γ, 1 - ε < upperBanachDensity A ∧
      ∀ (B : Set Γ) (t : Γ), (· + t) '' Set.restrictedAdd B B ⊆ A → B.Finite := by
  -- Step 1: obtain `π : Γ →+ (ℕ →₀ ZMod 2)` with kernel `2Γ`, a Følner sequence `Θ`, and an
  -- initial window offset `r` with `(1/2)^(r + 1) < min ε 1`.
  obtain ⟨π, hπ, -⟩ := exists_surjective_hom_finsupp_zmod_two hinf
  obtain ⟨Θ, hΘ⟩ := exists_isFolnerSeq Γ
  obtain ⟨r, hr0⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).eventually
    (gt_mem_nhds (lt_min hε zero_lt_one))).exists
  have hr : (1 / 2 : ℝ) ^ (r + 1) < min ε 1 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r)).trans_lt hr0
  let L : ℕ → ℕ := fun j ↦ j + r + 3
  -- Step 2: recursively construct `(N_k, B_k, M_k, r_k)` with separated support blocks and small
  -- window-kernel coset densities.
  let st : ℕ → ℕ × ℕ × ℕ × Γ := Nat.lt_wfRel.wf.fix (ackelsbergStep hπ hΘ L)
  have hst_eq : ∀ k : ℕ, st k = ackelsbergStep hπ hΘ L k (fun j _ ↦ st j) :=
    fun k ↦ Nat.lt_wfRel.wf.fix_eq (ackelsbergStep hπ hΘ L) k
  let Nseq : ℕ → ℕ := fun k ↦ (st k).1
  let Bseq : ℕ → ℕ := fun k ↦ (st k).2.1
  let Mseq : ℕ → ℕ := fun k ↦ (st k).2.2.1
  let rseq : ℕ → Γ := fun k ↦ (st k).2.2.2
  have hN_step : ∀ k : ℕ, Nseq k < Nseq (k + 1) := fun k ↦ by
    have heq := congrArg Prod.fst (hst_eq (k + 1))
    dsimp only [Nseq]
    dsimp [ackelsbergStep] at heq
    rw [heq]
    have hspec := Classical.choose_spec (exists_ackelsberg_next_N hπ hΘ L
      (if _ : 0 < k + 1 then (st (k + 1 - 1)).1 else 0) (k + 1) (fun j ↦ (st j.1).2.2.1))
    simpa using hspec.1
  have hN_strictMono : StrictMono Nseq := strictMono_nat_of_lt_succ hN_step
  have hN_coset : ∀ {j k : ℕ}, j < k → ∀ g : Γ,
      folnerRelDensity (Θ (Nseq k)) ((g + ·) '' (windowKer π (Mseq j) (L j) : Set Γ)) ≤
        2 * (1 / 2 : ℝ) ^ (L j) := fun {j k} hjk g ↦ by
    have heq := congrArg Prod.fst (hst_eq k)
    dsimp only [Nseq, Mseq]
    dsimp [ackelsbergStep] at heq
    rw [heq]
    have hspec := Classical.choose_spec (exists_ackelsberg_next_N hπ hΘ L
      (if _ : 0 < k then (st (k - 1)).1 else 0) k (fun i ↦ (st i.1).2.2.1))
    exact hspec.2 ⟨j, hjk⟩ g
  have hB_def : ∀ k : ℕ, Bseq k =
      max (if _ : 0 < k then Bseq (k - 1) + Mseq (k - 1) + L (k - 1) else 0)
        ((Θ (Nseq k)).sup fun x ↦ maxCoord (π x)) + 1 := fun k ↦ by
    have heq1 := congrArg Prod.fst (hst_eq k)
    have heq2 := congrArg (fun p ↦ p.2.1) (hst_eq k)
    dsimp [Nseq, Bseq, Mseq, ackelsbergStep] at heq1 heq2 ⊢
    rw [heq2, ← heq1]
  have hM_def : ∀ k : ℕ, Mseq k = Bseq k + 1 := fun k ↦ by
    have heq2 := congrArg (fun p ↦ p.2.1) (hst_eq k)
    have heq3 := congrArg (fun p ↦ p.2.2.1) (hst_eq k)
    dsimp [Bseq, Mseq, ackelsbergStep] at heq2 heq3 ⊢
    rw [heq3, ← heq2]
  have hr_spec : ∀ k : ℕ, π (rseq k) = Finsupp.single (Bseq k) 1 := fun k ↦ by
    have heq2 := congrArg (fun p ↦ p.2.1) (hst_eq k)
    have heq4 := congrArg (fun p ↦ p.2.2.2) (hst_eq k)
    dsimp [Bseq, rseq, ackelsbergStep] at heq2 heq4 ⊢
    rw [heq4, Classical.choose_spec (hπ _), ← heq2]
  have hθ_lt_B : ∀ (k : ℕ) {θ : Γ}, θ ∈ Θ (Nseq k) → maxCoord (π θ) < Bseq k :=
    fun k {θ} hθ ↦ by
      have hsup : maxCoord (π θ) ≤ (Θ (Nseq k)).sup fun x ↦ maxCoord (π x) :=
        Finset.le_sup (f := fun x ↦ maxCoord (π x)) hθ
      have hmax : ((Θ (Nseq k)).sup fun x ↦ maxCoord (π x)) ≤
          max (if _ : 0 < k then Bseq (k - 1) + Mseq (k - 1) + L (k - 1) else 0)
            ((Θ (Nseq k)).sup fun x ↦ maxCoord (π x)) := le_max_right _ _
      rw [hB_def k]
      omega
  have hB_step : ∀ k : ℕ, Mseq k + L k < Bseq (k + 1) := fun k ↦ by
    have hb := hB_def (k + 1)
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hb
    have hle : Bseq k + Mseq k + L k ≤
        max (Bseq k + Mseq k + L k) ((Θ (Nseq (k + 1))).sup fun x ↦ maxCoord (π x)) :=
      le_max_left _ _
    omega
  have hB_strictMono : StrictMono Bseq :=
    strictMono_nat_of_lt_succ fun k ↦ by have := hB_step k; have := hM_def k; omega
  have hM_strictMono : StrictMono Mseq :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [hM_def k, hM_def (k + 1)]
      exact Nat.add_lt_add_right (hB_strictMono (Nat.lt_succ_self k)) 1
  -- Step 3: shift Følner blocks to `Φ_k = r_k + Θ_{N_k}` and filter out window zeroes for `A`.
  let Φ : ℕ → Finset Γ := fun k ↦ (Θ (Nseq k)).map (Equiv.addLeft (rseq k)).toEmbedding
  have hΦ_folner : IsFolnerSeq Φ := (hΘ.comp hN_strictMono).map_addLeft rseq
  have hΦ_maxCoord : ∀ (k : ℕ) {x : Γ}, x ∈ (Φ k : Set Γ) → maxCoord (π x) = Bseq k := by
    intro k x hx
    simp only [Φ, Finset.coe_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    rw [π.map_add, hr_spec k]
    exact maxCoord_single_add_eq (hθ_lt_B k hθ)
  let U : Set (ℕ →₀ ZMod 2) :=
    {v | ∀ j : ℕ, Mseq j + L j < maxCoord v → ∃ i : Fin (L j), v (Mseq j + 1 + i.1) ≠ 0}
  let A : Set Γ := π ⁻¹' U ∩ ⋃ k : ℕ, (Φ k : Set Γ)
  refine ⟨A, ?_, fun B t hsub ↦
    ackelsberg_avoid_infinite π hB_strictMono hM_strictMono hΦ_maxCoord t hsub⟩
  -- Step 4: lower-bound `d^*(A)` along `Φ` by covering `Φ_k \ A` with `⋃ j < k, K_{M_j, L_j}`.
  have hcov : ∀ k : ℕ,
      (Φ k : Set Γ) ⊆ A ∪ ⋃ j ∈ Finset.range k, (windowKer π (Mseq j) (L j) : Set Γ) := by
    intro k x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      have hxU : π x ∉ U := fun hU ↦ hxA ⟨hU, Set.mem_iUnion.mpr ⟨k, hx⟩⟩
      simp only [U, Set.mem_ofPred_eq, not_forall, not_exists, Classical.not_not] at hxU
      obtain ⟨j, hj_lt, hj_zero⟩ := hxU
      rw [hΦ_maxCoord k hx] at hj_lt
      have hjk : j < k := by
        by_contra hge
        have hMj : Mseq k ≤ Mseq j := hM_strictMono.monotone (Nat.le_of_not_lt hge)
        have hBM : Mseq k = Bseq k + 1 := hM_def k
        omega
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjk, ?_⟩
      rw [windowKer, SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      funext i
      exact hj_zero i
  have hrel : ∀ k : ℕ, 1 - (1 / 2 : ℝ) ^ (r + 1) ≤ folnerRelDensity (Φ k) A := fun k ↦ by
    have hself : folnerRelDensity (Φ k) (Φ k : Set Γ) = 1 := by
      have hpos : (0 : ℝ) < (Φ k).card := by exact_mod_cast (hΦ_folner.nonempty k).card_pos
      rw [folnerRelDensity_def, Set.inter_self, Set.ncard_coe_finset, div_self hpos.ne']
    have h1 : (1 : ℝ) ≤ folnerRelDensity (Φ k) A +
        ∑ j ∈ Finset.range k, folnerRelDensity (Φ k) (windowKer π (Mseq j) (L j) : Set Γ) := by
      rw [← hself]
      exact (folnerRelDensity_mono (Φ k) (hcov k)).trans
        (folnerRelDensity_biUnion_range_le (Φ k) A
          (fun j ↦ (windowKer π (Mseq j) (L j) : Set Γ)) k)
    have hsum_le : ∑ j ∈ Finset.range k,
        folnerRelDensity (Φ k) (windowKer π (Mseq j) (L j) : Set Γ) ≤
          ∑ j ∈ Finset.range k, 2 * (1 / 2 : ℝ) ^ (L j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [folnerRelDensity_map_addLeft]
      exact hN_coset (Finset.mem_range.mp hj) (-rseq k)
    have hgeom : ∑ j ∈ Finset.range k, 2 * (1 / 2 : ℝ) ^ (L j) ≤ (1 / 2 : ℝ) ^ (r + 1) :=
      sum_two_mul_half_pow_le r k
    linarith
  have hupper : 1 - (1 / 2 : ℝ) ^ (r + 1) ≤ folnerUpperDensity Φ A :=
    le_limsup_of_frequently_le (Frequently.of_forall hrel)
      (isBoundedUnder_of_eventually_le (a := 1)
        (Eventually.of_forall fun k ↦ folnerRelDensity_le_one (Φ k) A))
  have hbanach := hupper.trans (folnerUpperDensity_le_upperBanachDensity hΦ_folner A)
  have hr_eps : (1 / 2 : ℝ) ^ (r + 1) < ε := hr.trans_le (min_le_left ε 1)
  linarith

end AckelsbergSharpness

/-! ### Charamaras–Mountakis theorem and group characterization -/

section CharamarasMountakis

/-- **Charamaras–Mountakis Restricted Sumset Translate Theorem** (Charamaras and Mountakis 2025,
*Forum Math. Sigma* 13, Paper No. e10, Corollary 1.13): in every countably infinite abelian
group `G` whose doubling subgroup `2G` has finite index, every subset `A ⊆ G` of positive upper
Banach density contains an infinite subset `B ⊆ A` and a shift `t ∈ G` such that
`B ⊕ B + t ⊆ A`. -/
theorem charamaras_mountakis_restricted_sumset_translate {G : Type*} [AddCommGroup G]
    [Countable G] [Infinite G] [(twoSubgroup G).FiniteIndex] {A : Set G}
    (hA : 0 < upperBanachDensity A) :
    ∃ B : Set G, B ⊆ A ∧ B.Infinite ∧ ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ A := by
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμE, hΨ, hgen, hA_eq⟩ :=
    MeasureTheory.exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos G hA
  have _ : (AddMonoidHom.range (nsmulAddMonoidHom (α := G) 2)).FiniteIndex :=
    ‹(twoSubgroup G).FiniteIndex›
  obtain ⟨x₁, x₂, t, htE, hprog⟩ :=
    MeasureTheory.exists_isErdosProgression_vadd_mem_of_finiteIndex μ hE hμE hΨ hgen
  obtain ⟨B₀, hB₀_inf, hB₀_sub⟩ :=
    hprog.exists_infinite_restrictedAdd_subset (hE.isOpen.preimage (continuous_const_vadd t)) htE
  refine (exists_subset_infinite_restrictedAdd_translate_iff A).mpr ⟨B₀, hB₀_inf, t, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hsU : t +ᵥ (s +ᵥ a) ∈ E := hB₀_sub hs
  rw [← add_vadd, add_comm t s] at hsU
  rw [hA_eq]
  exact hsU

/-- Un-subsetted form of the Charamaras–Mountakis theorem: in any countably infinite abelian group
$G$ with $[G : 2G] < \infty$, every subset $A \subseteq G$ of positive upper Banach density
contains a translate $(B \oplus B) + t \subseteq A$ for some infinite subset $B \subseteq G$. -/
theorem exists_infinite_restrictedAdd_translate_subset {G : Type*} [AddCommGroup G]
    [Countable G] [Infinite G] [(twoSubgroup G).FiniteIndex] {A : Set G}
    (hA : 0 < upperBanachDensity A) :
    ∃ B : Set G, B.Infinite ∧ ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ A := by
  obtain ⟨B, -, hB, t, ht⟩ := charamaras_mountakis_restricted_sumset_translate hA
  exact ⟨B, hB, t, ht⟩

/-- Complete characterization of restricted sumset translates in countably infinite abelian groups
(resolving Conjecture 5.15 of Kra, Moreira, Richter, and Robertson via Charamaras–Mountakis and
Ackelsberg): the doubling subgroup $2G$ has finite index in $G$ if and only if every subset
$A \subseteq G$ with $d^*(A) > 0$ contains $(B \oplus B) + t$ for some infinite $B \subseteq G$
and shift $t \in G$. -/
theorem finiteIndex_twoSubgroup_iff_forall_pos_upperBanachDensity {G : Type*} [AddCommGroup G]
    [Countable G] [Infinite G] :
    (twoSubgroup G).FiniteIndex ↔
      ∀ A : Set G, 0 < upperBanachDensity A →
        ∃ B : Set G, B.Infinite ∧ ∃ t : G, (· + t) '' Set.restrictedAdd B B ⊆ A := by
  constructor
  · intro hfi A hA
    exact @exists_infinite_restrictedAdd_translate_subset G _ _ _ hfi A hA
  · intro hall
    by_contra hinf
    obtain ⟨A, hAdens, havoid⟩ :=
      ackelsberg_exists_avoiding_restrictedAdd hinf (by norm_num : (0 : ℝ) < 1 / 2)
    have hApos : 0 < upperBanachDensity A := by linarith
    obtain ⟨B, hBinf, t, hsub⟩ := hall A hApos
    exact hBinf (havoid B t hsub)

end CharamarasMountakis

end AddCommGroup
