module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15498.Defs
public import TauCeti.Algebra.Module.Submodule.Essential
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Coincidence of $\Gamma'(R)$ and $\overline{AG(R)}$

Section 3 of `arXiv:2606.15498v1` (*Inclusion graph of annihilators in a commutative ring*,
Hana Safari, Farzad Shaveisi, Reza Nikandish) under standard Lean axioms, characterizing when
$\Gamma'(R)$ coincides with $\overline{AG(R)}$.

## Main declarations

* `annihilatorGraph_adj_iff_span_inf_ne_bot`,
  `elemAnn_le_or_le_of_compl_annihilatorGraph_adj`,
  `compl_annihilatorGraph_le_inclusionAnnGraph`,
  `annihilatorGraph_induce_nilradical_eq_top`: Lemma 3.1.
* `inclusionAnnGraph_eq_compl_annihilatorGraph_of_isReduced`: Theorem 3.1.
* `complAnnihilatorGraphZMod2ProdZMod4Iso`, `inclusionAnnGraph_zmod2_prod_zmod4_ne_compl`,
  `inclusionAnnGraph_zmod2_cube_eq_compl`, `complAnnihilatorGraphZMod2CubeCycleIso`:
  Example 3.1.
* `exists_unique_nilpotent_of_eq_compl`,
  `inclusionAnnGraph_eq_compl_annihilatorGraph_iff_of_not_isReduced`:
  Theorem 3.2.
* `isIndecomposableRing_of_eq_compl`, `equiv_zmod4_or_quotientSpanXSq_of_isLocalRing`,
  `equiv_zmod4_or_quotientSpanXSq_of_isArtinianRing`, `elemAnn_sq_eq_elemAnn_cube_of_eq_compl`,
  `encard_maximalIdeals_inter_pointAssociatedPrimes_eq_one`,
  `nilradical_eq_pair_of_isEssential_elemAnn`: Corollary 3.1.

## Source correspondence

* `InclusionGraph-Annihilators.tex:256-391` (`arXiv:2606.15498v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15498

open Polynomial

/-! ### 1. Basic Comparison Lemmas and the Reduced Case -/

section ComparisonAndReduced

private lemma ne_union_elemAnn_iff {R : Type*} [CommSemiring R] (x y : R) :
    (elemAnn R (x * y) : Set R) ≠ (elemAnn R x : Set R) ∪ (elemAnn R y : Set R) ↔
      ∃ r : R, r * (x * y) = 0 ∧ r * x ≠ 0 ∧ r * y ≠ 0 := by
  refine ⟨fun hne ↦ by_contra fun h ↦ hne (Set.Subset.antisymm (fun r hr ↦ ?_)
    (union_elemAnn_subset_elemAnn_mul x y)), fun ⟨r, hrxy, hrx, hry⟩ heq ↦ ?_⟩
  · push Not at h; exact (eq_or_ne (r * x) 0).imp mem_elemAnn_iff.mpr fun hrx ↦
      mem_elemAnn_iff.mpr (h r (mem_elemAnn_iff.mp hr) hrx)
  · exact (heq ▸ mem_elemAnn_iff.mpr hrxy :
      r ∈ (elemAnn R x : Set R) ∪ (elemAnn R y : Set R)).elim
      (fun hx ↦ hrx (mem_elemAnn_iff.mp hx)) (fun hy ↦ hry (mem_elemAnn_iff.mp hy))

/-- Adjacency in $AG(R)$ holds iff $Rx \cap \mathrm{ann}_R(y) \neq (0)$ and
$Ry \cap \mathrm{ann}_R(x) \neq (0)$ for distinct $x, y \in Z(R)^*$.
Source correspondence: `InclusionGraph-Annihilators.tex:314-334` (Lemma 3.1,
part (1), `arXiv:2606.15498v1`). -/
theorem annihilatorGraph_adj_iff_span_inf_ne_bot {R : Type*} [CommSemiring R]
    {x y : Ring.nonZeroZeroDivisors R} :
    (annihilatorGraph R).Adj x y ↔
      x ≠ y ∧ Ideal.span {x.1} ⊓ elemAnn R y.1 ≠ ⊥ ∧ Ideal.span {y.1} ⊓ elemAnn R x.1 ≠ ⊥ := by
  rw [annihilatorGraph_adj, ne_union_elemAnn_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨r, hrxy, hrx, hry⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · exact ⟨(Submodule.ne_bot_iff _).mpr ⟨r * x.1, ⟨Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩,
        mem_elemAnn_iff.mpr (by rwa [mul_assoc])⟩, hrx⟩,
      (Submodule.ne_bot_iff _).mpr ⟨r * y.1, ⟨Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩,
        mem_elemAnn_iff.mpr (by rwa [mul_assoc, mul_comm y.1 x.1])⟩, hry⟩⟩
  · obtain ⟨_, ⟨huS, huA⟩, hu0⟩ := (Submodule.ne_bot_iff _).mp hx
    obtain ⟨_, ⟨hvS, hvA⟩, hv0⟩ := (Submodule.ne_bot_iff _).mp hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp huS
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hvS
    have haxy : a * (x.1 * y.1) = 0 := by rw [← mul_assoc]; exact mem_elemAnn_iff.mp huA
    have hbyx : b * (x.1 * y.1) = 0 := by
      rw [mul_comm x.1 y.1, ← mul_assoc]; exact mem_elemAnn_iff.mp hvA
    exact (eq_or_ne (a * y.1) 0).elim (fun hay ↦ (eq_or_ne (b * x.1) 0).elim
      (fun hbx ↦ ⟨a + b, by rw [add_mul, haxy, hbyx, zero_add],
        by rw [add_mul, hbx, add_zero]; exact hu0, by rw [add_mul, hay, zero_add]; exact hv0⟩)
      fun hbx ↦ ⟨b, hbyx, hbx, hv0⟩) fun hay ↦ ⟨a, haxy, hu0, hay⟩

/-- Every edge $x - y$ in $\overline{AG(R)}$ satisfies $\mathrm{ann}_R(x) \subseteq
\mathrm{ann}_R(y)$ or $\mathrm{ann}_R(y) \subseteq \mathrm{ann}_R(x)$.
Source correspondence: `InclusionGraph-Annihilators.tex:314-334` (Lemma 3.1,
part (2), `arXiv:2606.15498v1`). -/
theorem elemAnn_le_or_le_of_compl_annihilatorGraph_adj {R : Type*} [CommRing R]
    {x y : Ring.nonZeroZeroDivisors R} (h : (annihilatorGraph R)ᶜ.Adj x y) :
    elemAnn R x.1 ≤ elemAnn R y.1 ∨ elemAnn R y.1 ≤ elemAnn R x.1 :=
  (ideal_le_or_le_of_subset_union (compl_annihilatorGraph_adj.mp h).2.subset).symm.imp
    (elemAnn_le_elemAnn_mul_right x.1 y.1).trans (elemAnn_le_elemAnn_mul_left x.1 y.1).trans

/-- Every edge of $\overline{AG(R)}$ is an edge of $\Gamma'(R)$.
Source correspondence: `InclusionGraph-Annihilators.tex:314-334` (Lemma 3.1,
part (3), `arXiv:2606.15498v1`). -/
theorem inclusionAnnGraph_adj_of_compl_annihilatorGraph_adj {R : Type*} [CommRing R]
    {x y : Ring.nonZeroZeroDivisors R} (h : (annihilatorGraph R)ᶜ.Adj x y) :
    (inclusionAnnGraph R).Adj x y :=
  inclusionAnnGraph_adj.mpr
    ⟨(compl_annihilatorGraph_adj.mp h).1, elemAnn_le_or_le_of_compl_annihilatorGraph_adj h⟩

/-- $\overline{AG(R)}$ is a spanning subgraph of $\Gamma'(R)$.
Source correspondence: `InclusionGraph-Annihilators.tex:314-334` (Lemma 3.1,
part (3), `arXiv:2606.15498v1`). -/
theorem compl_annihilatorGraph_le_inclusionAnnGraph (R : Type*) [CommRing R] :
    (annihilatorGraph R)ᶜ ≤ inclusionAnnGraph R :=
  fun _ _ ↦ inclusionAnnGraph_adj_of_compl_annihilatorGraph_adj

private lemma span_inf_elemAnn_ne_bot_of_isNilpotent {R : Type*} [CommSemiring R]
    {x : Ring.nonZeroZeroDivisors R} {y : R} (hy : IsNilpotent y) :
    Ideal.span {x.1} ⊓ elemAnn R y ≠ ⊥ := by
  classical
  obtain ⟨k, hk⟩ := hy
  have hex : ∃ m : ℕ, x.1 * y ^ (m + 1) = 0 :=
    ⟨k, by rw [pow_succ, ← mul_assoc, hk, mul_zero, zero_mul]⟩
  have hm_spec : x.1 * y ^ (Nat.find hex + 1) = 0 := Nat.find_spec hex
  refine (Submodule.ne_bot_iff _).mpr ?_
  cases hm : Nat.find hex with
  | zero => rw [hm] at hm_spec; exact ⟨x.1, ⟨Ideal.mem_span_singleton_self x.1,
      mem_elemAnn_iff.mpr (by simpa only [zero_add, pow_one] using hm_spec)⟩, x.2.1⟩
  | succ n => rw [hm] at hm_spec; exact ⟨x.1 * y ^ (n + 1),
      ⟨Ideal.mem_span_singleton.mpr ⟨_, rfl⟩,
        mem_elemAnn_iff.mpr (by rwa [mul_assoc, ← pow_succ])⟩,
      Nat.find_min hex (hm ▸ Nat.lt_succ_self n)⟩

/-- Distinct nonzero nilpotent elements of a commutative semiring $R$ are adjacent in $AG(R)$.
Source correspondence: `InclusionGraph-Annihilators.tex:314-334` (Lemma 3.1,
part (4), `arXiv:2606.15498v1`). -/
theorem annihilatorGraph_adj_of_isNilpotent {R : Type*} [CommSemiring R]
    {x y : Ring.nonZeroZeroDivisors R} (hne : x ≠ y)
    (hx : IsNilpotent x.1) (hy : IsNilpotent y.1) : (annihilatorGraph R).Adj x y :=
  annihilatorGraph_adj_iff_span_inf_ne_bot.mpr
    ⟨hne, span_inf_elemAnn_ne_bot_of_isNilpotent hy, span_inf_elemAnn_ne_bot_of_isNilpotent hx⟩

/-- $AG(R)[\mathrm{Nil}(R)^*]$ is a complete subgraph of $AG(R)$.
Source correspondence: `InclusionGraph-Annihilators.tex:314-334` (Lemma 3.1,
part (4), `arXiv:2606.15498v1`). -/
theorem annihilatorGraph_induce_nilradical_eq_top (R : Type*) [CommSemiring R] :
    (annihilatorGraph R).induce {x : Ring.nonZeroZeroDivisors R | x.1 ∈ nilradical R} = ⊤ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
  exact ⟨fun h ↦ h.ne, fun hne ↦
    annihilatorGraph_adj_of_isNilpotent hne (mem_nilradical.mp hx) (mem_nilradical.mp hy)⟩

private lemma span_inf_elemAnn_self_eq_bot_of_isReduced {R : Type*} [CommRing R] [IsReduced R]
    (x : R) : Ideal.span {x} ⊓ elemAnn R x = ⊥ := by
  rw [eq_bot_iff]; rintro a ⟨haS, haA⟩; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp haS
  exact (Submodule.mem_bot (R := R)).mpr <| IsNilpotent.eq_zero
    ⟨2, by rw [show (x * r) ^ 2 = r * (x * r * x) by ring, mem_elemAnn_iff.mp haA, mul_zero]⟩

/-- If $R$ is a reduced commutative ring, then $\Gamma'(R) = \overline{AG(R)}$.
Source correspondence: `InclusionGraph-Annihilators.tex:336-342` (Theorem 3.1,
`arXiv:2606.15498v1`). -/
theorem inclusionAnnGraph_eq_compl_annihilatorGraph_of_isReduced (R : Type*) [CommRing R]
    [IsReduced R] : inclusionAnnGraph R = (annihilatorGraph R)ᶜ := by
  refine le_antisymm (fun x y hxy ↦ ?_) (compl_annihilatorGraph_le_inclusionAnnGraph R)
  rcases inclusionAnnGraph_adj.mp hxy with ⟨hne, hle | hle⟩
  · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hne, fun hAG ↦
      (annihilatorGraph_adj_iff_span_inf_ne_bot.mp hAG).2.2 <| le_bot_iff.mp
        (span_inf_elemAnn_self_eq_bot_of_isReduced y.1 ▸ inf_le_inf_left _ hle)⟩
  · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hne, fun hAG ↦
      (annihilatorGraph_adj_iff_span_inf_ne_bot.mp hAG).2.1 <| le_bot_iff.mp
        (span_inf_elemAnn_self_eq_bot_of_isReduced x.1 ▸ inf_le_inf_left _ hle)⟩

end ComparisonAndReduced

/-! ### 2. Concrete Examples and Diagram Isomorphisms -/

section ConcreteExamples

private lemma zmod2_prod_zmod4_nzzd_cases (x : Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 4)) :
    x.1 = (1, 0) ∨ x.1 = (1, 2) ∨ x.1 = (0, 1) ∨ x.1 = (0, 2) ∨ x.1 = (0, 3) :=
  (by decide : ∀ p : ZMod 2 × ZMod 4, (p ≠ 0 ∧ ∃ s ≠ 0, p * s = 0) →
    p = (1, 0) ∨ p = (1, 2) ∨ p = (0, 1) ∨ p = (0, 2) ∨ p = (0, 3)) x.1
    (Ring.mem_nonZeroZeroDivisors_iff.mp x.2)

private lemma compl_annihilatorGraph_fin_adj_iff {S : Type*} [CommSemiring S]
    (x y : Ring.nonZeroZeroDivisors S) :
    (annihilatorGraph S)ᶜ.Adj x y ↔
      x.1 ≠ y.1 ∧ ∀ r : S, r * (x.1 * y.1) = 0 ↔ r * x.1 = 0 ∨ r * y.1 = 0 := by
  rw [compl_annihilatorGraph_adj, ne_eq, Subtype.ext_iff, Set.ext_iff]
  simp only [Set.mem_union, SetLike.mem_coe, mem_elemAnn_iff]

private lemma inclusionAnnGraph_fin_adj_iff {S : Type*} [CommSemiring S]
    (x y : Ring.nonZeroZeroDivisors S) :
    (inclusionAnnGraph S).Adj x y ↔ x.1 ≠ y.1 ∧
      ((∀ r : S, r * x.1 = 0 → r * y.1 = 0) ∨ ∀ r : S, r * y.1 = 0 → r * x.1 = 0) := by
  rw [inclusionAnnGraph_adj_iff_val_ne]; simp only [IsConcreteLE.le_iff, mem_elemAnn_iff]

private def zmod2ProdZMod4VertEquiv :
    Fin 2 ⊕ Fin 3 ≃ Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 4) where
  toFun v := ⟨Sum.elim ![(1, 0), (1, 2)] ![(0, 1), (0, 2), (0, 3)] v, by
    rcases v with i | j <;> (first | fin_cases i | fin_cases j) <;>
      rw [Ring.mem_nonZeroZeroDivisors_iff] <;> decide⟩
  invFun x := if x.1 = (1, 0) then .inl 0 else if x.1 = (1, 2) then .inl 1
    else if x.1 = (0, 1) then .inr 0 else if x.1 = (0, 2) then .inr 1 else .inr 2
  left_inv := by
    rintro (i | j)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv x := by rcases zmod2_prod_zmod4_nzzd_cases x with h | h | h | h | h <;>
    exact Subtype.ext (by dsimp; rw [h]; decide)

/-- For $R = \mathbb{Z}_2 \times \mathbb{Z}_4$, $\overline{AG(R)} \simeq_g K_2 \sqcup K_3$
on components $\{(1,0), (1,2)\}$ and $\{(0,1), (0,2), (0,3)\}$.
Source correspondence: `InclusionGraph-Annihilators.tex:262-292` (`arXiv:2606.15498v1`). -/
def complAnnihilatorGraphZMod2ProdZMod4Iso :
    (annihilatorGraph (ZMod 2 × ZMod 4))ᶜ ≃g
      (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := zmod2ProdZMod4VertEquiv.symm
  map_rel_iff' {x y} := by
    change ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj
      (zmod2ProdZMod4VertEquiv.symm x) (zmod2ProdZMod4VertEquiv.symm y) ↔ _
    obtain ⟨u, rfl⟩ := zmod2ProdZMod4VertEquiv.surjective x
    obtain ⟨v, rfl⟩ := zmod2ProdZMod4VertEquiv.surjective y
    simp only [Equiv.symm_apply_apply, compl_annihilatorGraph_fin_adj_iff]
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [SimpleGraph.sum_adj, SimpleGraph.top_adj, zmod2ProdZMod4VertEquiv,
        Equiv.coe_fn_mk] <;> decide

/-- For $R = \mathbb{Z}_2 \times \mathbb{Z}_4$, $\Gamma'(R)$ equals $\overline{AG(R)}$ plus the
bridge edge between $(1, 2)$ and $(0, 2)$.
Source correspondence: `InclusionGraph-Annihilators.tex:262-292` (`arXiv:2606.15498v1`). -/
theorem inclusionAnnGraph_zmod2_prod_zmod4_eq_sup_edge :
    inclusionAnnGraph (ZMod 2 × ZMod 4) = (annihilatorGraph (ZMod 2 × ZMod 4))ᶜ ⊔
      SimpleGraph.edge ⟨(1, 2), by rw [Ring.mem_nonZeroZeroDivisors_iff]; decide⟩
        ⟨(0, 2), by rw [Ring.mem_nonZeroZeroDivisors_iff]; decide⟩ := by
  ext x y; simp only [SimpleGraph.sup_adj, inclusionAnnGraph_fin_adj_iff,
    compl_annihilatorGraph_fin_adj_iff, SimpleGraph.edge_adj, ne_eq, Subtype.ext_iff]
  rcases zmod2_prod_zmod4_nzzd_cases x with hx | hx | hx | hx | hx <;>
    rcases zmod2_prod_zmod4_nzzd_cases y with hy | hy | hy | hy | hy <;>
    simp only [hx, hy] <;> decide

/-- The edge set of $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_4)$ equals
$E(\overline{AG(\mathbb{Z}_2 \times \mathbb{Z}_4)}) \cup \{s((1, 2), (0, 2))\}$.
Source correspondence: `InclusionGraph-Annihilators.tex:262-292` (`arXiv:2606.15498v1`). -/
theorem edgeSet_inclusionAnnGraph_zmod2_prod_zmod4 :
    (inclusionAnnGraph (ZMod 2 × ZMod 4)).edgeSet =
      insert s(⟨(1, 2), by rw [Ring.mem_nonZeroZeroDivisors_iff]; decide⟩,
          ⟨(0, 2), by rw [Ring.mem_nonZeroZeroDivisors_iff]; decide⟩)
        (annihilatorGraph (ZMod 2 × ZMod 4))ᶜ.edgeSet := by
  rw [inclusionAnnGraph_zmod2_prod_zmod4_eq_sup_edge, SimpleGraph.edgeSet_sup,
    SimpleGraph.edgeSet_edge_of_ne (by simp [Subtype.ext_iff]), Set.union_singleton]

/-- For $R = \mathbb{Z}_2 \times \mathbb{Z}_4$, $\Gamma'(R) \neq \overline{AG(R)}$.
Source correspondence: `InclusionGraph-Annihilators.tex:262-264` (`arXiv:2606.15498v1`). -/
theorem inclusionAnnGraph_zmod2_prod_zmod4_ne_compl :
    inclusionAnnGraph (ZMod 2 × ZMod 4) ≠ (annihilatorGraph (ZMod 2 × ZMod 4))ᶜ := fun heq ↦ by
  have hadj : (inclusionAnnGraph (ZMod 2 × ZMod 4)).Adj
      ⟨(1, 2), by rw [Ring.mem_nonZeroZeroDivisors_iff]; decide⟩
      ⟨(0, 2), by rw [Ring.mem_nonZeroZeroDivisors_iff]; decide⟩ := by
    rw [inclusionAnnGraph_fin_adj_iff]; decide
  rw [heq, compl_annihilatorGraph_fin_adj_iff] at hadj; exact absurd hadj (by decide)

private def zmod2CubeVertEquiv :
    Fin 6 ≃ Ring.nonZeroZeroDivisors (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun i := ⟨![(1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 0, 1), (1, 0, 1)] i,
    by fin_cases i <;> rw [Ring.mem_nonZeroZeroDivisors_iff] <;> decide⟩
  invFun x := if x.1 = (1, 0, 0) then 0 else if x.1 = (1, 1, 0) then 1
    else if x.1 = (0, 1, 0) then 2 else if x.1 = (0, 1, 1) then 3
    else if x.1 = (0, 0, 1) then 4 else 5
  left_inv i := by fin_cases i <;> rfl
  right_inv x := Subtype.ext <| (by decide : ∀ p : ZMod 2 × ZMod 2 × ZMod 2,
    (p ≠ 0 ∧ ∃ s ≠ 0, p * s = 0) → ![(1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1),
      (0, 0, 1), (1, 0, 1)] (if p = (1, 0, 0) then 0 else if p = (1, 1, 0) then 1
      else if p = (0, 1, 0) then 2 else if p = (0, 1, 1) then 3
      else if p = (0, 0, 1) then 4 else 5) = p) x.1 (Ring.mem_nonZeroZeroDivisors_iff.mp x.2)

/-- On $R = \mathbb{Z}_2^3$, $\Gamma'(R) = \overline{AG(R)}$.
Source correspondence: `InclusionGraph-Annihilators.tex:295` (`arXiv:2606.15498v1`). -/
theorem inclusionAnnGraph_zmod2_cube_eq_compl :
    inclusionAnnGraph (ZMod 2 × ZMod 2 × ZMod 2) =
      (annihilatorGraph (ZMod 2 × ZMod 2 × ZMod 2))ᶜ := by
  have : IsReduced (ZMod 2) := ⟨fun x ⟨n, hn⟩ ↦ by
    fin_cases x; exacts [rfl, absurd ((one_pow n).symm.trans hn) one_ne_zero]⟩
  exact inclusionAnnGraph_eq_compl_annihilatorGraph_of_isReduced (ZMod 2 × ZMod 2 × ZMod 2)

/-- On $R = \mathbb{Z}_2^3$, $\overline{AG(R)} \simeq_g C_6$.
Source correspondence: `InclusionGraph-Annihilators.tex:295-311` (`arXiv:2606.15498v1`). -/
def complAnnihilatorGraphZMod2CubeCycleIso :
    (annihilatorGraph (ZMod 2 × ZMod 2 × ZMod 2))ᶜ ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := zmod2CubeVertEquiv.symm
  map_rel_iff' {x y} := by
    change (SimpleGraph.cycleGraph 6).Adj (zmod2CubeVertEquiv.symm x)
      (zmod2CubeVertEquiv.symm y) ↔ _
    obtain ⟨i, rfl⟩ := zmod2CubeVertEquiv.surjective x
    obtain ⟨j, rfl⟩ := zmod2CubeVertEquiv.surjective y
    simp only [Equiv.symm_apply_apply, compl_annihilatorGraph_fin_adj_iff]
    fin_cases i <;> fin_cases j <;>
      simp only [SimpleGraph.cycleGraph_adj, zmod2CubeVertEquiv, Equiv.coe_fn_mk] <;> decide

/-- On $R = \mathbb{Z}_2^3$, $\Gamma'(R) \simeq_g C_6$.
Source correspondence: `InclusionGraph-Annihilators.tex:295-311` (`arXiv:2606.15498v1`). -/
def inclusionAnnGraphZMod2CubeCycleIso :
    inclusionAnnGraph (ZMod 2 × ZMod 2 × ZMod 2) ≃g SimpleGraph.cycleGraph 6 where
  toEquiv := complAnnihilatorGraphZMod2CubeCycleIso.toEquiv
  map_rel_iff' {x y} := by
    change (SimpleGraph.cycleGraph 6).Adj (complAnnihilatorGraphZMod2CubeCycleIso x)
      (complAnnihilatorGraphZMod2CubeCycleIso y) ↔ _
    rw [complAnnihilatorGraphZMod2CubeCycleIso.map_rel_iff]
    rw [inclusionAnnGraph_zmod2_cube_eq_compl]

end ConcreteExamples

/-! ### 3. Characterization for Non-Reduced Commutative Rings -/

section NonReducedCharacterization

private lemma exists_sq_zero_and_mem_nzzd_of_isNilpotent {R : Type*} [CommRing R] {a : R}
    (ha0 : a ≠ 0) (hanil : IsNilpotent a) :
    a ∈ Ring.nonZeroZeroDivisors R ∧ ∃ b : R, b ≠ 0 ∧ b * b = 0 := by
  classical
  obtain ⟨k, hk⟩ := hanil
  have hex : ∃ n : ℕ, a ^ (n + 1) = 0 := ⟨k, by rw [pow_succ, hk, zero_mul]⟩
  have hn_spec : a ^ (Nat.find hex + 1) = 0 := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero => rw [hn] at hn_spec; exact absurd (by simpa using hn_spec) ha0
  | succ m =>
    rw [hn] at hn_spec; have hm_ne : a ^ (m + 1) ≠ 0 := Nat.find_min hex (hn ▸ Nat.lt_succ_self m)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + 2 ≤ m + 1 + (m + 1) by omega)
    exact ⟨⟨ha0, a ^ (m + 1), hm_ne, by rwa [← pow_succ']⟩, a ^ (m + 1), hm_ne,
      by rw [← pow_add, hd, pow_add, hn_spec, zero_mul]⟩

private lemma span_nilpotent_eq_pair_of_eq_compl {R : Type*} [CommRing R]
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) {a : R}
    (ha0 : a ≠ 0) (haNil : a ∈ nilradical R) : (Ideal.span {a} : Set R) = {0, a} := by
  have ha_nzzd := (exists_sq_zero_and_mem_nzzd_of_isNilpotent ha0 (mem_nilradical.mp haNil)).1
  refine Set.Subset.antisymm (fun b hb ↦ by_contra fun hb_not ↦ ?_) fun x hx ↦ ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb_not
    have hbNil := mem_nilradical.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haNil) hb)
    have hne : (⟨a, ha_nzzd⟩ : Ring.nonZeroZeroDivisors R) ≠
        ⟨b, (exists_sq_zero_and_mem_nzzd_of_isNilpotent hb_not.1 hbNil).1⟩ :=
      fun h ↦ hb_not.2 (congrArg Subtype.val h).symm
    have hle : elemAnn R a ≤ elemAnn R b := fun s hs ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [mem_elemAnn_iff] at hs ⊢; rw [mul_comm r a, ← mul_assoc, hs, zero_mul]
    have hadj := inclusionAnnGraph_adj.mpr ⟨hne, Or.inl hle⟩
    rw [heq, SimpleGraph.compl_adj] at hadj
    exact hadj.2 (annihilatorGraph_adj_of_isNilpotent hne (mem_nilradical.mp haNil) hbNil)
  · rcases hx with rfl | rfl; exacts [Submodule.zero_mem _, Ideal.mem_span_singleton_self _]

private lemma sq_eq_zero_and_isMaximal_elemAnn_of_span_eq_pair {R : Type*} [CommRing R] {a : R}
    (ha0 : a ≠ 0) (haNil : IsNilpotent a) (hspan : (Ideal.span {a} : Set R) = {0, a}) :
    a ^ 2 = 0 ∧ (elemAnn R a).IsMaximal := by
  have ha2 : a ^ 2 = 0 := (Set.mem_insert_iff.mp (hspan ▸ (sq a ▸ Ideal.mul_mem_left _ a
      (Ideal.mem_span_singleton_self a)) : a ^ 2 ∈ ({0, a} : Set R))).resolve_right fun haa ↦ by
    have hpow : ∀ n : ℕ, a ^ (n + 1) = a := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ, ih, ← sq, Set.mem_singleton_iff.mp haa]
    obtain ⟨k, hk⟩ := haNil; rcases k with _ | k
    · exact ha0 (by rw [← mul_one a, (by simpa using hk : (1 : R) = 0), mul_zero])
    · exact ha0 ((hpow k).symm.trans hk)
  refine ⟨ha2, Ideal.isMaximal_iff.mpr ⟨by rw [mem_elemAnn_iff, one_mul]; exact ha0,
    fun J r hle hr_not hrJ ↦ ?_⟩⟩
  exact (Set.mem_insert_iff.mp (hspan ▸ Ideal.mul_mem_left _ r
    (Ideal.mem_span_singleton_self a) : r * a ∈ ({0, a} : Set R))).elim
    (fun h0 ↦ absurd (mem_elemAnn_iff.mpr h0) hr_not) fun hra ↦ by
      have h1r : 1 - r ∈ elemAnn R a :=
        mem_elemAnn_iff.mpr (by rw [sub_mul, one_mul, Set.mem_singleton_iff.mp hra, sub_self])
      simpa only [add_sub_cancel] using J.add_mem hrJ (hle h1r)

private lemma elemAnn_ne_of_isNilpotent_of_eq_compl {R : Type*} [CommRing R]
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) {u v : R}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huNil : IsNilpotent u) (hvNil : IsNilpotent v) :
    elemAnn R u ≠ elemAnn R v := fun heq_ann ↦ by
  have hne_v : (⟨u, (exists_sq_zero_and_mem_nzzd_of_isNilpotent hu0 huNil).1⟩ :
      Ring.nonZeroZeroDivisors R) ≠
      ⟨v, (exists_sq_zero_and_mem_nzzd_of_isNilpotent hv0 hvNil).1⟩ :=
    fun h ↦ huv (congrArg Subtype.val h)
  have hadj := inclusionAnnGraph_adj.mpr ⟨hne_v, Or.inl (le_of_eq heq_ann)⟩
  rw [heq, SimpleGraph.compl_adj] at hadj
  exact hadj.2 (annihilatorGraph_adj_of_isNilpotent hne_v huNil hvNil)

/-- If $R$ is a non-reduced commutative ring with $\Gamma'(R) = \overline{AG(R)}$, then $R$ has
a unique nonzero nilpotent $a \in Z(R)^*$, with $\mathrm{Nil}(R) = \{0, a\}$, $a^2 = 0$,
$Ra = \{0, a\}$, and $\mathrm{ann}_R(a) \in \mathrm{Max}(R)$.
Source correspondence: `InclusionGraph-Annihilators.tex:344-356`
(Theorem 3.2, `arXiv:2606.15498v1`). -/
theorem exists_unique_nilpotent_of_eq_compl {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) :
    ∃ a ∈ Ring.nonZeroZeroDivisors R, (nilradical R : Set R) = {0, a} ∧ a ^ 2 = 0 ∧
      (Ideal.span {a} : Set R) = {0, a} ∧ (elemAnn R a).IsMaximal := by
  obtain ⟨a, haNil, ha0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnr)
  have ha_nzzd := (exists_sq_zero_and_mem_nzzd_of_isNilpotent ha0 (mem_nilradical.mp haNil)).1
  have hspan_a := span_nilpotent_eq_pair_of_eq_compl heq ha0 haNil
  obtain ⟨ha2, hmax_a⟩ :=
    sq_eq_zero_and_isMaximal_elemAnn_of_span_eq_pair ha0 (mem_nilradical.mp haNil) hspan_a
  have hmax_of : ∀ u ∈ nilradical R, u ≠ 0 → (elemAnn R u).IsMaximal := fun u hu hu0 ↦
    (sq_eq_zero_and_isMaximal_elemAnn_of_span_eq_pair hu0 (mem_nilradical.mp hu)
      (span_nilpotent_eq_pair_of_eq_compl heq hu0 hu)).2
  have huniq : ∀ b ∈ nilradical R, b ≠ 0 → b = a := fun b hbNil hb0 ↦ by_contra fun hba ↦ by
    have hab0 : a + b ≠ 0 := fun hab ↦ elemAnn_ne_of_isNilpotent_of_eq_compl heq ha0 hb0
      (Ne.symm hba) (mem_nilradical.mp haNil) (mem_nilradical.mp hbNil)
      (by rw [eq_neg_of_add_eq_zero_right hab, elemAnn_neg])
    have habNil : a + b ∈ nilradical R := (nilradical R).add_mem haNil hbNil
    have hmax_ab := hmax_of (a + b) habNil hab0
    have hinf_le : elemAnn R a ⊓ elemAnn R b ≤ elemAnn R (a + b) := fun r ⟨hra, hrb⟩ ↦ by
      rw [mem_elemAnn_iff, mul_add, mem_elemAnn_iff.mp hra, mem_elemAnn_iff.mp hrb, add_zero]
    rcases (Ideal.IsPrime.inf_le hmax_ab.isPrime).mp hinf_le with ha_le | hb_le
    · exact elemAnn_ne_of_isNilpotent_of_eq_compl heq ha0 hab0 (fun h ↦ hb0 (left_eq_add.mp h))
        (mem_nilradical.mp haNil) (mem_nilradical.mp habNil)
        (hmax_a.eq_of_le hmax_ab.ne_top ha_le)
    · exact elemAnn_ne_of_isNilpotent_of_eq_compl heq hb0 hab0 (fun h ↦ ha0 (right_eq_add.mp h))
        (mem_nilradical.mp hbNil) (mem_nilradical.mp habNil)
        ((hmax_of b hbNil hb0).eq_of_le hmax_ab.ne_top hb_le)
  refine ⟨a, ha_nzzd, Set.Subset.antisymm (fun x hx ↦ (eq_or_ne x 0).imp id fun hx0 ↦
    Set.mem_singleton_iff.mpr (huniq x hx hx0)) ?_, ha2, hspan_a, hmax_a⟩
  rintro x (rfl | rfl); exacts [Submodule.zero_mem _, haNil]

private lemma not_annihilatorGraph_adj_of_elemAnn_le {R : Type*} [CommRing R] {a : R}
    (ha0 : a ≠ 0) (hanil : (nilradical R : Set R) = {0, a})
    (hcond : ∀ z ∈ Ring.zeroDivisors R, z ≠ 0 → z ≠ a →
      ¬ (Ideal.span {z} ⊔ elemAnn R z ≤ elemAnn R a))
    {x y : Ring.nonZeroZeroDivisors R} (hne : x ≠ y) (hle : elemAnn R x.1 ≤ elemAnn R y.1) :
    ¬ (annihilatorGraph R).Adj x y := fun hAG ↦ by
  obtain ⟨_, ⟨hwSpan, hwAnn⟩, hw0⟩ :=
    (Submodule.ne_bot_iff _).mp (annihilatorGraph_adj_iff_span_inf_ne_bot.mp hAG).2.2
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hwSpan
  have hry_a : r * y.1 = a := (Set.mem_insert_iff.mp (hanil ▸ mem_nilradical.mpr ⟨2, by
    rw [show (r * y.1) ^ 2 = r * ((r * y.1) * y.1) by ring,
      mem_elemAnn_iff.mp (hle hwAnn), mul_zero]⟩ : r * y.1 ∈ ({0, a} : Set R))).resolve_left hw0
  have hy_le_a : elemAnn R y.1 ≤ elemAnn R a := fun s hs ↦ by
    rw [mem_elemAnn_iff] at hs ⊢; rw [← hry_a, ← mul_assoc, mul_comm s r, mul_assoc, hs, mul_zero]
  have hax_zero : x.1 * a = 0 := mul_comm a x.1 ▸ (hry_a ▸ mem_elemAnn_iff.mp hwAnn)
  have hsup : Ideal.span {x.1} ⊔ elemAnn R x.1 ≤ elemAnn R a :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_elemAnn_iff.mpr hax_zero)))
      (hle.trans hy_le_a)
  by_cases hxa : x.1 = a
  · have hya : y.1 ≠ a := fun hy_eq ↦ hne (Subtype.ext (hxa.trans hy_eq.symm))
    have hay_eq : elemAnn R y.1 = elemAnn R a := le_antisymm hy_le_a (hxa ▸ hle)
    have hya_ne0 : y.1 * a ≠ 0 := fun h0 ↦ hcond y.1 y.2.2 y.2.1 hya (sup_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_elemAnn_iff.mpr h0)))
      (le_of_eq hay_eq))
    have ha_nil : a ∈ nilradical R := SetLike.mem_coe.mp (hanil ▸ Set.mem_insert_of_mem 0 rfl)
    have hya_eq : y.1 * a = a := Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp
      (hanil ▸ (nilradical R).mul_mem_left y.1 ha_nil : y.1 * a ∈ ({0, a} : Set R))).resolve_left
      hya_ne0)
    have hy_idem : (1 - y.1) * y.1 = 0 := by
      have hy1 : y.1 - 1 ∈ elemAnn R y.1 := by
        rw [hay_eq, mem_elemAnn_iff, sub_mul, one_mul, hya_eq, sub_self]
      rw [show (1 - y.1) * y.1 = -((y.1 - 1) * y.1) by ring, mem_elemAnn_iff.mp hy1, neg_zero]
    let z : R := a + (1 - y.1)
    have hza : z * a = 0 := by
      rw [show z * a = a * a + (a - y.1 * a) by dsimp [z]; ring,
        (by rwa [hxa] at hax_zero : a * a = 0), hya_eq, sub_self, add_zero]
    have hz0 : z ≠ 0 := fun hz_eq ↦ ha0 <| neg_eq_zero.mp <| by
      rw [← hya_eq, show -(y.1 * a) = (-a) * y.1 by ring,
        ← eq_neg_of_add_eq_zero_right hz_eq, hy_idem]
    have hza_ne : z ≠ a := fun hz_eq ↦ Ring.not_isUnit_of_mem_zeroDivisors y.2.2
      ((sub_eq_zero.mp (by simpa [z] using hz_eq)).symm ▸ isUnit_one)
    have hz_ann : elemAnn R z ≤ elemAnn R a := fun t ht ↦ by
      rw [mem_elemAnn_iff] at ht ⊢; have hty := congrArg (· * y.1) ht
      simp only [z, zero_mul] at hty
      calc t * a = t * (a * y.1) + t * ((1 - y.1) * y.1) := by
            rw [mul_comm a y.1, hya_eq, hy_idem, mul_zero, add_zero]
        _ = t * (a + (1 - y.1)) * y.1 := by ring
        _ = 0 := hty
    exact hcond z ⟨a, ha0, hza⟩ hz0 hza_ne
      (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (mem_elemAnn_iff.mpr hza))) hz_ann)
  · exact hcond x.1 x.2.2 x.2.1 hxa hsup

/-- For a non-reduced commutative ring $R$, $\Gamma'(R) = \overline{AG(R)}$ iff
(1) $\mathrm{Nil}(R) = \{0, a\}$ for some $a \in Z(R)$, and
(2) $Rx + \mathrm{ann}_R(x) \nsubseteq \mathrm{ann}_R(a)$ for all $x \in Z(R) \setminus \{0, a\}$.
Source correspondence: `InclusionGraph-Annihilators.tex:344-363`
(Theorem 3.2, `arXiv:2606.15498v1`). -/
theorem inclusionAnnGraph_eq_compl_annihilatorGraph_iff_of_not_isReduced {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) :
    inclusionAnnGraph R = (annihilatorGraph R)ᶜ ↔
      ∃ a ∈ Ring.zeroDivisors R, (nilradical R : Set R) = {0, a} ∧
        ∀ x ∈ Ring.zeroDivisors R, x ≠ 0 → x ≠ a →
          ¬ (Ideal.span {x} ⊔ elemAnn R x ≤ elemAnn R a) := by
  refine ⟨fun heq ↦ ?_, fun ⟨a, _, hanil, hcond⟩ ↦ ?_⟩
  · obtain ⟨a, ha_nzzd, hanil, _, _, _⟩ := exists_unique_nilpotent_of_eq_compl hnr heq
    refine ⟨a, ha_nzzd.2, hanil, fun x hxZ hx0 hxa hle ↦ ?_⟩
    have hax_zero : a * x = 0 := mul_comm x a ▸
      mem_elemAnn_iff.mp (Ideal.span_le.mp (le_sup_left.trans hle) (Set.mem_singleton x))
    have hadj_G' : (inclusionAnnGraph R).Adj ⟨a, ha_nzzd⟩ ⟨x, hx0, hxZ⟩ :=
      inclusionAnnGraph_adj.mpr
        ⟨fun h ↦ hxa (congrArg Subtype.val h).symm, Or.inr (le_sup_right.trans hle)⟩
    rw [heq, SimpleGraph.compl_adj] at hadj_G'
    exact hadj_G'.2 <| annihilatorGraph_adj_iff_span_inf_ne_bot.mpr
      ⟨fun h ↦ hxa (congrArg Subtype.val h).symm,
        (Submodule.ne_bot_iff _).mpr ⟨a, ⟨Ideal.mem_span_singleton_self a,
          mem_elemAnn_iff.mpr hax_zero⟩, ha_nzzd.1⟩,
        (Submodule.ne_bot_iff _).mpr ⟨x, ⟨Ideal.mem_span_singleton_self x,
          mem_elemAnn_iff.mpr (mul_comm x a ▸ hax_zero)⟩, hx0⟩⟩
  · have ha0 : a ≠ 0 := fun h0 ↦ hnr <| nilradical_eq_bot_iff.mp <| eq_bot_iff.mpr fun z hz ↦ by
      have hz_mem : z ∈ ({0, a} : Set R) := hanil ▸ hz
      rwa [h0, Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hz_mem
    refine le_antisymm (fun x y hxy ↦ ?_) (compl_annihilatorGraph_le_inclusionAnnGraph R)
    rcases inclusionAnnGraph_adj.mp hxy with ⟨hne, hle | hle⟩
    · exact (SimpleGraph.compl_adj _ _ _).mpr
        ⟨hne, not_annihilatorGraph_adj_of_elemAnn_le ha0 hanil hcond hne hle⟩
    · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hne, fun hAG ↦
        not_annihilatorGraph_adj_of_elemAnn_le ha0 hanil hcond hne.symm hle hAG.symm⟩

end NonReducedCharacterization

/-! ### 4. Structural Corollaries for Non-Reduced Rings -/

section Corollary35

private lemma prod_nonreduced_edge_contradiction {A B : Type*} [CommRing A] [CommRing B]
    [Nontrivial B] (heq : inclusionAnnGraph (A × B) = (annihilatorGraph (A × B))ᶜ)
    {a : A} (ha0 : a ≠ 0) (hanil : IsNilpotent a) : False := by
  obtain ⟨b, hb0, hb2⟩ := (exists_sq_zero_and_mem_nzzd_of_isNilpotent ha0 hanil).2
  have hb0_ne : ((b, (0 : B)) : A × B) ≠ 0 := fun h ↦ hb0 (Prod.ext_iff.mp h).1
  have hne : (⟨(b, (0 : B)), hb0_ne, ((0 : A), (1 : B)), fun h ↦
        one_ne_zero (Prod.ext_iff.mp h).2, by simp⟩ : Ring.nonZeroZeroDivisors (A × B)) ≠
      ⟨(b, (1 : B)), fun h ↦ hb0 (Prod.ext_iff.mp h).1, (b, (0 : B)), hb0_ne,
        by ext <;> simp [hb2]⟩ := fun h ↦ zero_ne_one (Prod.ext_iff.mp (congrArg Subtype.val h)).2
  have hadj := inclusionAnnGraph_adj.mpr ⟨hne, Or.inr fun ⟨r, s⟩ hrs ↦ by
    rw [mem_elemAnn_iff] at hrs ⊢; ext; exacts [(Prod.ext_iff.mp hrs).1, mul_zero s]⟩
  rw [heq, SimpleGraph.compl_adj] at hadj
  exact hadj.2 <| annihilatorGraph_adj_iff_span_inf_ne_bot.mpr ⟨hne,
    (Submodule.ne_bot_iff _).mpr ⟨(b, (0 : B)), ⟨Ideal.mem_span_singleton_self _,
      mem_elemAnn_iff.mpr (by ext <;> simp [hb2])⟩, hb0_ne⟩,
    (Submodule.ne_bot_iff _).mpr ⟨(b, (0 : B)),
      ⟨Ideal.mem_span_singleton.mpr ⟨((1 : A), (0 : B)), by ext <;> simp⟩,
        mem_elemAnn_iff.mpr (by ext <;> simp [hb2])⟩, hb0_ne⟩⟩

private lemma eq_compl_transport {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (heq : inclusionAnnGraph A = (annihilatorGraph A)ᶜ) :
    inclusionAnnGraph B = (annihilatorGraph B)ᶜ := by
  ext x y; let u := (inclusionAnnGraphIso e).symm x; let v := (inclusionAnnGraphIso e).symm y
  have huv : ∀ w : Ring.nonZeroZeroDivisors B,
      annihilatorGraphIso e ((inclusionAnnGraphIso e).symm w) = w := fun w ↦ Subtype.ext
    (by rw [annihilatorGraphIso_apply, inclusionAnnGraphIso_symm_apply, e.apply_symm_apply])
  have h2 : (annihilatorGraph B).Adj x y ↔ (annihilatorGraph A).Adj u v := by
    rw [← huv x, ← huv y]; exact (annihilatorGraphIso e).map_rel_iff
  have heq' : (inclusionAnnGraph A).Adj u v ↔ (annihilatorGraph A)ᶜ.Adj u v := by rw [heq]
  rw [SimpleGraph.compl_adj, (inclusionAnnGraphIso e).symm.injective.ne_iff] at heq'
  rw [SimpleGraph.compl_adj]; exact (inclusionAnnGraphIso e).symm.map_rel_iff.symm.trans
    (heq'.trans (and_congr_right fun _ ↦ not_congr h2.symm))

/-- If $R$ is a non-reduced commutative ring with $\Gamma'(R) = \overline{AG(R)}$, then $R$ is
indecomposable.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (1), `arXiv:2606.15498v1`). -/
theorem isIndecomposableRing_of_eq_compl {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) : IsIndecomposableRing R := by
  obtain ⟨a, ha_nzzd, _, _, _, _⟩ := exists_unique_nilpotent_of_eq_compl hnr heq
  have : Nontrivial R := ⟨⟨a, 0, ha_nzzd.1⟩⟩; by_contra hnot
  obtain ⟨R₁, R₂, hR₁, hR₂, hnt₁, hnt₂, ⟨e⟩⟩ := exists_prod_of_not_isIndecomposableRing hnot
  let : CommRing R₁ := hR₁; let : CommRing R₂ := hR₂
  have : Nontrivial R₁ := hnt₁; have : Nontrivial R₂ := hnt₂
  have heq_prod := eq_compl_transport e heq
  have hnr_prod : ¬ IsReduced (R₁ × R₂) := fun _ ↦ hnr ⟨fun r ⟨k, hk⟩ ↦ e.injective <| by
    have hr0 : e r = 0 := IsNilpotent.eq_zero ⟨k, by rw [← map_pow, hk, map_zero]⟩
    rw [hr0, map_zero]⟩
  by_cases hred₁ : IsReduced R₁
  · obtain ⟨b, hbNil, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt nilradical_eq_bot_iff.mp (fun _ ↦ hnr_prod inferInstance : ¬ IsReduced R₂))
    exact prod_nonreduced_edge_contradiction
      (eq_compl_transport (RingEquiv.prodComm (R := R₁) (S := R₂)) heq_prod)
      hb0 (mem_nilradical.mp hbNil)
  · obtain ⟨b, hbNil, hb0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hred₁)
    exact prod_nonreduced_edge_contradiction heq_prod hb0 (mem_nilradical.mp hbNil)

private lemma not_adj_self_sq_of_eq_compl {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) {x : R} (hx0 : x ≠ 0)
    (hxZ : x ∈ Ring.zeroDivisors R) (hx2_0 : x ^ 2 ≠ 0)
    (h1 : Ideal.span {x} ⊓ elemAnn R (x ^ 2) ≠ ⊥) (h2 : Ideal.span {x ^ 2} ⊓ elemAnn R x ≠ ⊥) :
    False := by
  have hsq_ne : x ≠ x ^ 2 := fun hsq ↦ by
    have hidem : IsIdempotentElem x := by rw [IsIdempotentElem, ← sq, ← hsq]
    rcases ((CommSemiring.isIndecomposableRing_iff R).mp
      (isIndecomposableRing_of_eq_compl hnr heq)).2 x hidem with rfl | rfl
    · exact hx0 rfl
    · exact Ring.not_isUnit_of_mem_zeroDivisors hxZ isUnit_one
  have hne_v : (⟨x, hx0, hxZ⟩ : Ring.nonZeroZeroDivisors R) ≠
      ⟨x ^ 2, hx2_0, sq x ▸ Ring.mul_mem_zeroDivisors_left x hxZ⟩ :=
    fun h ↦ hsq_ne (congrArg Subtype.val h)
  have hle : elemAnn R x ≤ elemAnn R (x ^ 2) := by
    rw [sq]; exact elemAnn_le_elemAnn_mul_right x x
  have hadj := inclusionAnnGraph_adj.mpr ⟨hne_v, Or.inl hle⟩
  rw [heq, SimpleGraph.compl_adj] at hadj
  exact hadj.2 (annihilatorGraph_adj_iff_span_inf_ne_bot.mpr ⟨hne_v, h1, h2⟩)

/-- If $R$ is a non-reduced local commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$,
then $R$ is isomorphic either to $\mathbb{Z}_4$ or to $\mathbb{Z}_2[X] / (X^2)$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (5), `arXiv:2606.15498v1`). -/
theorem equiv_zmod4_or_quotientSpanXSq_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    (hnr : ¬ IsReduced R) (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) :
    Nonempty (R ≃+* ZMod 4) ∨
      Nonempty (R ≃+* (ZMod 2)[X] ⧸ Ideal.span ({X ^ 2} : Set (ZMod 2)[X])) := by
  obtain ⟨a, ha_nzzd, _, ha2, _, hamax⟩ := exists_unique_nilpotent_of_eq_compl hnr heq
  obtain ⟨b, _, hanil_b, hcond⟩ :=
    (inclusionAnnGraph_eq_compl_annihilatorGraph_iff_of_not_isReduced hnr).mp heq
  have hab : a = b := (Set.mem_insert_iff.mp
    (hanil_b ▸ mem_nilradical.mpr ⟨2, ha2⟩ : a ∈ ({0, b} : Set R))).resolve_left ha_nzzd.1
  subst hab
  have hZ_sub : Ring.zeroDivisors R ⊆ (elemAnn R a : Set R) :=
    (IsLocalRing.eq_maximalIdeal hamax).symm ▸ Ring.zeroDivisors_subset_maximalIdeal
  refine equiv_zmod4_or_quotientSpanXSq_of_nonZeroZeroDivisors_eq_singleton
    (Set.Subset.antisymm (fun x hx ↦ by_contra fun hxa ↦ hcond x hx.2 hx.1 hxa ?_)
      (Set.singleton_subset_iff.mpr ha_nzzd)) ha2
  exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hZ_sub hx.2)))
    ((coe_elemAnn_subset_zeroDivisors hx.1).trans hZ_sub)

/-- If $R$ is a non-reduced Artinian commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$,
then $R$ is isomorphic either to $\mathbb{Z}_4$ or to $\mathbb{Z}_2[X] / (X^2)$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (2), `arXiv:2606.15498v1`). -/
theorem equiv_zmod4_or_quotientSpanXSq_of_isArtinianRing {R : Type*} [CommRing R]
    [IsArtinianRing R] (hnr : ¬ IsReduced R)
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) :
    Nonempty (R ≃+* ZMod 4) ∨
      Nonempty (R ≃+* (ZMod 2)[X] ⧸ Ideal.span ({X ^ 2} : Set (ZMod 2)[X])) := by
  obtain ⟨hnt, hidem⟩ := (CommSemiring.isIndecomposableRing_iff R).mp
    (isIndecomposableRing_of_eq_compl hnr heq)
  have : Nontrivial R := hnt
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    obtain ⟨n, y, hny⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : R)
    simp only [smul_eq_mul, mul_one] at hny
    rcases n with _ | m
    · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨y, by simpa using hny⟩)
    · have hpow : ∀ k : ℕ, x ^ (m + 1) * (x * y) ^ k = x ^ (m + 1) := fun k ↦ by
        induction k with | zero => simp | succ k ih =>
          calc x ^ (m + 1) * (x * y) ^ (k + 1)
              = (x ^ (m + 1) * (x * y) ^ k) * (x * y) := by rw [pow_succ]; ring
            _ = x ^ (m + 2) * y := by rw [ih]; ring
            _ = x ^ (m + 1) := hny
      let e : R := x ^ (m + 1) * y ^ (m + 1)
      have hxe : x ^ (m + 1) * e = x ^ (m + 1) := by dsimp [e]; rw [← mul_pow]; exact hpow (m + 1)
      have he_idem : IsIdempotentElem e := by
        change e * e = e
        rw [show e * e = (x ^ (m + 1) * e) * y ^ (m + 1) by dsimp [e]; ring, hxe]
      exact (hidem e he_idem).symm.imp
        (fun he1 ↦ isUnit_iff_exists_inv.mpr ⟨x ^ m * y ^ (m + 1),
          (by ring : x * (x ^ m * y ^ (m + 1)) = e).trans he1⟩)
        fun he0 ↦ IsNilpotent.isUnit_one_sub ⟨m + 1, by simpa [he0] using hxe.symm⟩
  exact equiv_zmod4_or_quotientSpanXSq_of_isLocalRing hnr heq

/-- If $R$ is a non-reduced commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$, then
$\mathrm{ann}_R(x^2) = \mathrm{ann}_R(x^3)$ for every $x \in Z(R)$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (3), `arXiv:2606.15498v1`). -/
theorem elemAnn_sq_eq_elemAnn_cube_of_eq_compl {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) {x : R}
    (hx : x ∈ Ring.zeroDivisors R) : elemAnn R (x ^ 2) = elemAnn R (x ^ 3) := by
  refine le_antisymm
    (by rw [show x ^ 3 = x ^ 2 * x by ring]; exact elemAnn_le_elemAnn_mul_right (x ^ 2) x) ?_
  by_contra hne_le; obtain ⟨r, hr3, hr2⟩ := IsConcreteLE.not_le_iff_exists.mp hne_le
  rw [mem_elemAnn_iff] at hr3 hr2
  exact not_adj_self_sq_of_eq_compl hnr heq (by rintro rfl; exact hr2 (by simp)) hx
    (fun h0 ↦ hr2 (by rw [h0, mul_zero]))
    ((Submodule.ne_bot_iff _).mpr ⟨r * x, ⟨Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩,
      mem_elemAnn_iff.mpr (by rwa [mul_assoc, ← pow_succ'])⟩,
      fun h ↦ hr2 (by rw [sq, ← mul_assoc, h, zero_mul])⟩)
    ((Submodule.ne_bot_iff _).mpr ⟨r * x ^ 2, ⟨Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩,
      mem_elemAnn_iff.mpr (by rwa [mul_assoc, ← pow_succ])⟩, hr2⟩)

/-- If $R$ is a non-reduced commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$, then
$\mathrm{Max}(R) \cap \mathrm{Ass}(R) = \{\mathrm{ann}_R(a)\}$ for the unique nonzero nilpotent
$a \in Z(R)^*$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (4), `arXiv:2606.15498v1`). -/
theorem exists_maximalIdeals_inter_pointAssociatedPrimes_eq_singleton {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) :
    ∃ a ∈ Ring.nonZeroZeroDivisors R,
      maximalIdeals R ∩ pointAssociatedPrimes R = {elemAnn R a} := by
  obtain ⟨a, ha_nzzd, hanil, ha2, _, hamax⟩ := exists_unique_nilpotent_of_eq_compl hnr heq
  have hind := isIndecomposableRing_of_eq_compl hnr heq
  refine ⟨a, ha_nzzd, Set.Subset.antisymm (fun M hM ↦ ?_) fun M hM ↦ ?_⟩
  · rw [Set.mem_inter_iff, mem_maximalIdeals_iff, mem_pointAssociatedPrimes_iff] at hM
    rcases hM with ⟨hMmax, hMprime, x, rfl⟩
    have ha_mem : a ∈ elemAnn R x :=
      (hMprime.mem_or_mem (by rw [← sq, ha2]; exact Submodule.zero_mem _)).elim id id
    have hxZ : x ∈ Ring.zeroDivisors R := ⟨a, ha_nzzd.1, mul_comm a x ▸ mem_elemAnn_iff.mp ha_mem⟩
    rcases Classical.em (x ∈ elemAnn R x) with hx_self | hx_not
    · have hx_nil : x ∈ ({0, a} : Set R) :=
        hanil ▸ mem_nilradical.mpr ⟨2, sq x ▸ mem_elemAnn_iff.mp hx_self⟩
      rw [(Set.mem_insert_iff.mp hx_nil).resolve_left (fun h0 ↦ hMmax.ne_top (h0 ▸ elemAnn_zero)),
        Set.mem_singleton_iff]
    · obtain ⟨r, b, hb, hrb⟩ := hMmax.exists_inv hx_not
      have hrx : r * x ^ 2 = x := by
        rw [show r * x ^ 2 = (r * x + b) * x - b * x by ring, hrb, one_mul,
          mem_elemAnn_iff.mp hb, sub_zero]
      have hidem : IsIdempotentElem (r * x) := by
        change (r * x) * (r * x) = r * x
        rw [show (r * x) * (r * x) = r * (r * x ^ 2) by ring, hrx]
      rcases ((CommSemiring.isIndecomposableRing_iff R).mp hind).2 (r * x) hidem with he0 | he1
      · exact absurd ((Ideal.eq_top_iff_one _).mpr (by rwa [← hrb, he0, zero_add])) hMmax.ne_top
      · exact absurd (isUnit_iff_exists_inv.mpr ⟨r, mul_comm r x ▸ he1⟩)
          (Ring.not_isUnit_of_mem_zeroDivisors hxZ)
  · rw [Set.mem_singleton_iff.mp hM, Set.mem_inter_iff, mem_maximalIdeals_iff,
      mem_pointAssociatedPrimes_iff]
    exact ⟨hamax, hamax.isPrime, a, rfl⟩

/-- If $R$ is a non-reduced commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$, then
$|\mathrm{Max}(R) \cap \mathrm{Ass}(R)| = 1$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (4), `arXiv:2606.15498v1`). -/
theorem encard_maximalIdeals_inter_pointAssociatedPrimes_eq_one {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) :
    ENat.card ↑(maximalIdeals R ∩ pointAssociatedPrimes R) = 1 := by
  obtain ⟨_, _, hs⟩ := exists_maximalIdeals_inter_pointAssociatedPrimes_eq_singleton hnr heq
  rw [ENat.card_coe_set_eq, hs, Set.encard_singleton]

/-- If $R$ is a non-reduced commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$ and
$x \in Z(R)^*$ has an essential annihilator, then $\mathrm{Nil}(R) = \{0, x\}$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (6), `arXiv:2606.15498v1`). -/
theorem nilradical_eq_pair_of_isEssential_elemAnn {R : Type*} [CommRing R] (hnr : ¬ IsReduced R)
    (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) {x : R}
    (hx : x ∈ Ring.nonZeroZeroDivisors R) (hess : TauCeti.IsEssential (elemAnn R x)) :
    (nilradical R : Set R) = {0, x} := by
  have hx2 : x ^ 2 = 0 := by_contra fun hx2_0 ↦
    not_adj_self_sq_of_eq_compl hnr heq hx.1 hx.2 hx2_0
      (fun hbot ↦ hx.1 (Ideal.span_singleton_eq_bot.mp
        (TauCeti.isEssential_iff.mp (hess.mono (sq x ▸ elemAnn_le_elemAnn_mul_right x x)) _
          (by rwa [inf_comm]))))
      (fun hbot ↦ hx2_0 (Ideal.span_singleton_eq_bot.mp
        (TauCeti.isEssential_iff.mp hess _ (by rwa [inf_comm]))))
  obtain ⟨a, _, hanil, _, _, _⟩ := exists_unique_nilpotent_of_eq_compl hnr heq
  rwa [← (Set.mem_insert_iff.mp (hanil ▸ mem_nilradical.mpr ⟨2, hx2⟩ :
    x ∈ ({0, a} : Set R))).resolve_left hx.1] at hanil

/-- If $R$ is a non-reduced commutative ring satisfying $\Gamma'(R) = \overline{AG(R)}$ and
$x \in Z(R)^*$ has an essential annihilator, then $x$ is the unique nonzero nilpotent of $R$.
Source correspondence: `InclusionGraph-Annihilators.tex:364-391` (Corollary 3.1,
part (6), `arXiv:2606.15498v1`). -/
theorem isNilpotent_and_unique_of_isEssential_elemAnn {R : Type*} [CommRing R]
    (hnr : ¬ IsReduced R) (heq : inclusionAnnGraph R = (annihilatorGraph R)ᶜ) {x : R}
    (hx : x ∈ Ring.nonZeroZeroDivisors R) (hess : TauCeti.IsEssential (elemAnn R x)) :
    IsNilpotent x ∧ ∀ y : R, IsNilpotent y → y ≠ 0 → y = x := by
  have hanil := nilradical_eq_pair_of_isEssential_elemAnn hnr heq hx hess
  exact ⟨mem_nilradical.mp (SetLike.mem_coe.mp (hanil ▸ Set.mem_insert_of_mem 0 rfl)),
    fun y hy hy0 ↦ (Set.mem_insert_iff.mp (hanil ▸ mem_nilradical.mpr hy :
      y ∈ ({0, x} : Set R))).resolve_left hy0⟩

end Corollary35

end Papers.arxiv_2606_15498
