module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Partition.MultiPartition
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Combinatorial Multipartitions, Generating Functions, and Cauchy Contour Representation

This module formalizes the combinatorial carriers, enumerative identities, Dedekind-eta generating
series, and Cauchy horizontal contour integral representations for $t$-multipartitions $p_t(N)$ in
Lean with standard axioms.

## Main declarations

- Carrier and basic API:
  - `Papers.arxiv_2607_09159.Multipartition`: canonical carrier of $t$-multipartitions
    $(\mu^{(1)}, \dots, \mu^{(t)})$ of $N$ with $\sum_{j=1}^t \lvert \mu^{(j)} \rvert = N$.
  - `Papers.arxiv_2607_09159.Multipartition.partSum`,
    `Papers.arxiv_2607_09159.Multipartition.partition`,
    `Papers.arxiv_2607_09159.Multipartition.empty`: projections and unique empty
    $t$-multipartition of $0$.
  - `Papers.arxiv_2607_09159.multipartitionCount`: the $t$-multipartition number $p_t(N)$.
- Combinatorial bridges, convolution, and benchmarks:
  - `Papers.arxiv_2607_09159.multipartitionEquivSigma`,
    `Papers.arxiv_2607_09159.multipartitionCount_eq_sum_prod_partition`: equivalence with tuples
    over weak compositions of $N$ and the James–Kerber partition-product convolution formula.
  - `Papers.arxiv_2607_09159.multipartitionEquivColoredPartition`,
    `Papers.arxiv_2607_09159.multipartitionCount_eq_card_coloredPartition`,
    `Papers.arxiv_2607_09159.multipartitionCount_eq_weightedPartitionCount`: canonical color-tag
    bijection between $t$-multipartitions of $N$ and $t$-colored partitions of $N$.
  - `Papers.arxiv_2607_09159.multipartitionEquivMultiPartition`,
    `Papers.arxiv_2607_09159.multipartitionCount_eq_card_multiPartition`: canonical bijection
    with $t$-tuples of Young diagrams of total size $N$.
  - `Papers.arxiv_2607_09159.multipartitionCount_zero_right`,
    `Papers.arxiv_2607_09159.multipartitionCount_zero_left`,
    `Papers.arxiv_2607_09159.multipartitionCount_one_left`,
    `Papers.arxiv_2607_09159.multipartitionCount_two_three`,
    `Papers.arxiv_2607_09159.card_coloredPartition_two_three`: base cases and concrete
    evaluation $p_2(3) = 10$.
- Analytic generating function and contour integrals:
  - `Papers.arxiv_2607_09159.aCoeff`, `Papers.arxiv_2607_09159.shiftedWeight`: reciprocal
    Dedekind-eta power $a_t(z) = \eta(z)^{-t}$ and shifted weight $M = N - t / 24$.
  - `Papers.arxiv_2607_09159.hasSum_multipartitionCount_mul_pow`,
    `Papers.arxiv_2607_09159.tsum_multipartitionCount_mul_pow`,
    `Papers.arxiv_2607_09159.hasSum_multipartitionCount_cexp`,
    `Papers.arxiv_2607_09159.tsum_multipartitionCount_cexp`: unit-disc Euler product and
    upper-half-plane Dedekind-eta generating series identities.
  - `Papers.arxiv_2607_09159.multipartitionCount_eq_integral`: horizontal contour integral
    representation $p_t(N) = \int_{-1/2}^{1/2} \exp(-2\pi i z M) a_t(z)\, dx$ for $z = x + i y$,
    $y > 0$.
  - `Papers.arxiv_2607_09159.multipartitionCount_eq_central_add_minorArc`,
    `Papers.arxiv_2607_09159.setIntegral_minorArc_eq_add_intervalIntegral`: saddle-point split
    into the central region $\lvert x \rvert < y / 3$ and minor-arc region
    $y / 3 \le \lvert x \rvert \le 1 / 2$ for $0 < y \le 3 / 2$.

## Source correspondence

Source file: `VERSION-4.tex`:
- Section 1 (`\label{section1}`, lines 85–91): $t$-multipartition definition, equivalence with
  $t$-colored partitions, explicit example $p_2(3) = 10$, and James–Kerber convolution identity
  (`Multipartition`, `multipartitionCount`, `multipartitionEquivColoredPartition`,
  `multipartitionEquivMultiPartition`, `multipartitionCount_two_three`,
  `multipartitionCount_eq_sum_prod_partition`).
- Section 1 (`\label{section1}`, lines 117–139): generating series
  $G(q) = \prod_{n=1}^\infty (1 - q^n)^{-t} = q^{t/24} / \eta(z)^t$, unit-disc characterization
  $\lvert q \rvert < 1 \iff y > 0$, auxiliary quantities $a_t(z)$ and $M = N - t / 24$, and
  horizontal contour integral (`aCoeff`, `shiftedWeight`, `norm_cexp_two_pi_I_lt_one_iff`,
  `hasSum_multipartitionCount_mul_pow`, `hasSum_multipartitionCount_cexp`,
  `multipartitionCount_eq_integral`).
- Section 1.1 (lines 209–220): decomposition of the horizontal contour integral
  into $\lvert x \rvert < y / 3$ and $y / 3 \le \lvert x \rvert \le 1 / 2$
  (`multipartitionCount_eq_central_add_minorArc`, `setIntegral_minorArc_eq_add_intervalIntegral`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Papers.arxiv_2607_09159

/-! ### Canonical $t$-multipartition carrier and finite-type structure -/

/-- A $t$-multipartition of a natural number $N$ is a $t$-tuple of integer partitions
$(\mu^{(1)}, \dots, \mu^{(t)})$ paired with their part sums $\lvert \mu^{(j)} \rvert$ such that
$\sum_{j=0}^{t-1} \lvert \mu^{(j)} \rvert = N$. -/
@[ext]
structure Multipartition (t N : ℕ) where
  /-- Sequence of `t` component part-sums and integer partitions `(|\mu^{(j)}|, \mu^{(j)})`. -/
  components : Fin t → Σ n : ℕ, n.Partition
  /-- The component part-sums add up to `N`. -/
  sum_eq : (∑ j : Fin t, (components j).1) = N

/-- Decidable equality on `Multipartition t N` induced by its component tuple. -/
instance instDecidableEqMultipartition (t N : ℕ) : DecidableEq (Multipartition t N) :=
  fun μ₁ μ₂ ↦ decidable_of_iff (μ₁.components = μ₂.components)
    ⟨Multipartition.ext, congrArg Multipartition.components⟩

namespace Multipartition

/-- The part sum $\lvert \mu^{(j)} \rvert$ of the $j$-th component of a $t$-multipartition $\mu$. -/
def partSum {t N : ℕ} (μ : Multipartition t N) (j : Fin t) : ℕ :=
  (μ.components j).1

/-- Definitional unfolding of `Multipartition.partSum`. -/
theorem partSum_def {t N : ℕ} (μ : Multipartition t N) (j : Fin t) :
    μ.partSum j = (μ.components j).1 :=
  rfl

/-- Simp projection identifying `(μ.components j).1` as `μ.partSum j` when unfolded. -/
@[simp, grind =]
theorem sum_partSum {t N : ℕ} (μ : Multipartition t N) :
    (∑ j : Fin t, μ.partSum j) = N :=
  μ.sum_eq

/-- Every component part-sum of a $t$-multipartition of $N$ is at most $N$. -/
theorem partSum_le {t N : ℕ} (μ : Multipartition t N) (j : Fin t) :
    μ.partSum j ≤ N :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq μ.sum_partSum

/-- The integer partition $\mu^{(j)}$ in the $j$-th component of a $t$-multipartition $\mu$. -/
def partition {t N : ℕ} (μ : Multipartition t N) (j : Fin t) : (μ.partSum j).Partition :=
  (μ.components j).2

/-- Definitional unfolding of `Multipartition.partition`. -/
theorem partition_def {t N : ℕ} (μ : Multipartition t N) (j : Fin t) :
    μ.partition j = (μ.components j).2 :=
  rfl

/-- Sum of the parts of the $j$-th component partition equals `μ.partSum j`. -/
@[simp, grind =]
theorem sum_partition_parts {t N : ℕ} (μ : Multipartition t N) (j : Fin t) :
    (μ.partition j).parts.sum = μ.partSum j :=
  (μ.partition j).parts_sum

/-- Reconstructing `(μ.components j)` from `μ.partSum j` and `μ.partition j`. -/
@[simp]
theorem sigma_partSum_partition {t N : ℕ} (μ : Multipartition t N) (j : Fin t) :
    (⟨μ.partSum j, μ.partition j⟩ : Σ n : ℕ, n.Partition) = μ.components j :=
  rfl

/-- The empty $t$-multipartition of $0$, with every component equal to the empty partition of
$0$. -/
def empty (t : ℕ) : Multipartition t 0 where
  components := fun _ ↦ ⟨0, default⟩
  sum_eq := by simp

/-- Component evaluation of `Multipartition.empty`. -/
@[simp, grind =]
theorem empty_components (t : ℕ) (j : Fin t) :
    (empty t).components j = ⟨0, default⟩ :=
  rfl

/-- Part-sum evaluation of `Multipartition.empty`. -/
@[simp, grind =]
theorem empty_partSum (t : ℕ) (j : Fin t) :
    (empty t).partSum j = 0 :=
  rfl

/-- Every $t$-multipartition of $0$ equals `Multipartition.empty t`. -/
theorem eq_empty {t : ℕ} (μ : Multipartition t 0) : μ = empty t := by
  ext j : 2
  have hj : (μ.components j).1 = 0 :=
    Finset.sum_eq_zero_iff.mp μ.sum_eq j (Finset.mem_univ j)
  rcases hcomp : μ.components j with ⟨n, p⟩
  rw [hcomp] at hj
  subst hj
  simp [Subsingleton.elim p default]

/-- Unique inhabitant instance for $t$-multipartitions of $0$. -/
instance instUniqueZero (t : ℕ) : Unique (Multipartition t 0) where
  default := empty t
  uniq := eq_empty

end Multipartition

/-- Computable `Fintype` instance on weak compositions `{f : Fin t → ℕ // (∑ j : Fin t, f j) = N}`
via `Finset.Nat.antidiagonalTuple`. -/
scoped instance instFintypeFinSumEq (t N : ℕ) :
    Fintype {f : Fin t → ℕ // (∑ j : Fin t, f j) = N} :=
  Fintype.ofEquiv (Finset.Nat.antidiagonalTuple t N)
    { toFun := fun x ↦ ⟨x.1, by exact Finset.Nat.mem_antidiagonalTuple.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, by exact Finset.Nat.mem_antidiagonalTuple.mpr x.2⟩
      left_inv := fun _ ↦ by rfl
      right_inv := fun _ ↦ by rfl }

/-- Canonical equivalence between `Multipartition t N` and dependent pairs consisting of a weak
composition $n : \mathrm{Fin}\, t \to \mathbb{N}$ of $N$ together with a component partition of
$n_j$ for each $j$. -/
def multipartitionEquivSigma (t N : ℕ) :
    Multipartition t N ≃
      Σ n : {f : Fin t → ℕ // (∑ j : Fin t, f j) = N}, ∀ j : Fin t, (n.1 j).Partition where
  toFun μ := ⟨⟨fun j ↦ (μ.components j).1, μ.sum_eq⟩, fun j ↦ (μ.components j).2⟩
  invFun s := ⟨fun j ↦ ⟨s.1.1 j, s.2 j⟩, by exact s.1.2⟩
  left_inv μ := by ext1; rfl
  right_inv _ := by rfl

/-- Computable `Fintype` instance on `Multipartition t N` transported along
`multipartitionEquivSigma`. -/
instance instFintypeMultipartition (t N : ℕ) : Fintype (Multipartition t N) :=
  Fintype.ofEquiv _ (multipartitionEquivSigma t N).symm

/-- The $t$-multipartition counting function $p_t(N)$, defined as the cardinality of
`Multipartition t N`. -/
noncomputable def multipartitionCount (t N : ℕ) : ℕ :=
  Fintype.card (Multipartition t N)

/-- Definitional unfolding of `multipartitionCount`. -/
theorem multipartitionCount_def (t N : ℕ) :
    multipartitionCount t N = Fintype.card (Multipartition t N) :=
  rfl

/-! ### Combinatorial bridges: colored partitions, Young-diagram tuples, and convolution -/

private lemma sigma_partition_ext {a b : Σ n : ℕ, n.Partition} (h : a.2.parts = b.2.parts) :
    a = b := by
  rcases a with ⟨n₁, p₁⟩
  rcases b with ⟨n₂, p₂⟩
  have hn : n₁ = n₂ := by
    dsimp only at h
    rw [← p₁.parts_sum, ← p₂.parts_sum, h]
  subst hn
  exact congrArg (Sigma.mk _) (Nat.Partition.ext h)

private lemma sum_map_fst_finset {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma filter_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma sum_filter_color_eq_parts {t N : ℕ}
    (Λ : Combinatorics.ColoredPartition (fun _ ↦ t) N) :
    (∑ j : Fin t, Λ.parts.filter fun p ↦ p.2 = j.val) = Λ.parts := by
  rw [Multiset.ext]
  intro q
  rw [Multiset.count_sum']
  by_cases hq : q ∈ Λ.parts
  · let j₀ : Fin t := ⟨q.2, Λ.parts_color hq⟩
    rw [Finset.sum_eq_single j₀]
    · rw [Multiset.count_filter, ite_eq_left rfl]
    · intro j _ hj
      rw [Multiset.count_filter, ite_eq_right]
      intro heq
      exact hj (Fin.ext heq.symm)
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  · have h0 : Λ.parts.count q = 0 := Multiset.count_eq_zero.mpr hq
    rw [h0]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Multiset.count_filter]
    split_ifs <;> simp [h0]

/-- Canonical bijection between $t$-multipartitions of $N$ and $t$-colored partitions of $N$:
the forward map tags each part of $\mu^{(j)}$ with color $j \in \{0, \dots, t - 1\}$, and the
inverse map collects parts of color $j$ to form $\mu^{(j)}$. -/
def multipartitionEquivColoredPartition (t N : ℕ) :
    Multipartition t N ≃ Combinatorics.ColoredPartition (fun _ ↦ t) N where
  toFun μ :=
    { parts := ∑ j : Fin t, ((μ.components j).2.parts).map (·, j.val)
      parts_pos := by
        intro p hp
        rw [Multiset.mem_sum] at hp
        obtain ⟨j, _, hp⟩ := hp
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
        exact (μ.components j).2.parts_pos hm
      parts_color := by
        intro p hp
        rw [Multiset.mem_sum] at hp
        obtain ⟨j, _, hp⟩ := hp
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp
        exact j.isLt
      parts_sum := by
        rw [sum_map_fst_finset]
        have hcongr : ∀ j : Fin t,
            ((((μ.components j).2.parts).map (·, j.val)).map Prod.fst).sum =
              (μ.components j).1 := fun j ↦ by
          rw [Multiset.map_map]
          change (((μ.components j).2.parts).map id).sum = (μ.components j).1
          rw [Multiset.map_id, (μ.components j).2.parts_sum]
        simp_rw [hcongr]
        exact μ.sum_eq }
  invFun Λ :=
    { components := fun j ↦
        ⟨((Λ.parts.filter fun p ↦ p.2 = j.val).map Prod.fst).sum,
          { parts := (Λ.parts.filter fun p ↦ p.2 = j.val).map Prod.fst
            parts_pos := by
              intro m hm
              obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
              exact Λ.parts_pos (Multiset.mem_of_mem_filter hp)
            parts_sum := by rfl }⟩
      sum_eq := by
        rw [← sum_map_fst_finset, sum_filter_color_eq_parts Λ, Λ.parts_sum] }
  left_inv μ := by
    ext1
    funext j₀
    refine sigma_partition_ext ?_
    change ((∑ j : Fin t, ((μ.components j).2.parts).map (·, j.val)).filter
      fun p ↦ p.2 = j₀.val).map Prod.fst = (μ.components j₀).2.parts
    rw [filter_finset_sum, Finset.sum_eq_single j₀]
    · have hfilt :
          (((μ.components j₀).2.parts).map (·, j₀.val)).filter (fun p ↦ p.2 = j₀.val) =
            ((μ.components j₀).2.parts).map (·, j₀.val) := by
        rw [Multiset.filter_eq_self]
        intro p hp
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp
        rfl
      rw [hfilt, Multiset.map_map]
      exact Multiset.map_id' _
    · intro j _ hj
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro p hp
      obtain ⟨hp_mem, hp_eq⟩ := Multiset.mem_filter.mp hp
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp_mem
      exact hj (Fin.ext hp_eq)
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  right_inv Λ := by
    ext1
    change (∑ j : Fin t,
      (((Λ.parts.filter fun p ↦ p.2 = j.val).map Prod.fst).map (·, j.val))) = Λ.parts
    have hterm : ∀ j : Fin t,
        (((Λ.parts.filter fun p ↦ p.2 = j.val).map Prod.fst).map (·, j.val)) =
          Λ.parts.filter fun p ↦ p.2 = j.val := fun j ↦ by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' (Λ.parts.filter fun p ↦ p.2 = j.val)]
      refine Multiset.map_congr rfl fun p hp ↦ ?_
      exact Prod.ext rfl ((Multiset.mem_filter.mp hp).2).symm
    simp_rw [hterm]
    exact sum_filter_color_eq_parts Λ

/-- Simp projection for the colored-part multiset produced by
`multipartitionEquivColoredPartition`. -/
@[simp]
theorem multipartitionEquivColoredPartition_apply_parts (t N : ℕ) (μ : Multipartition t N) :
    (multipartitionEquivColoredPartition t N μ).parts =
      ∑ j : Fin t, ((μ.components j).2.parts).map (·, j.val) :=
  rfl

/-- Simp projection for the $j$-th component partition parts recovered by
`(multipartitionEquivColoredPartition t N).symm`. -/
@[simp]
theorem multipartitionEquivColoredPartition_symm_apply_parts (t N : ℕ)
    (Λ : Combinatorics.ColoredPartition (fun _ ↦ t) N) (j : Fin t) :
    (((multipartitionEquivColoredPartition t N).symm Λ).components j).2.parts =
      (Λ.parts.filter fun p ↦ p.2 = j.val).map Prod.fst :=
  rfl

/-- The number of $t$-multipartitions of $N$ equals the number of $t$-colored partitions of $N$. -/
theorem multipartitionCount_eq_card_coloredPartition (t N : ℕ) :
    multipartitionCount t N =
      Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ t) N) := by
  rw [multipartitionCount_def]
  exact Fintype.card_congr (multipartitionEquivColoredPartition t N)

/-- The number of $t$-multipartitions of $N$ equals `Combinatorics.weightedPartitionCount` for the
constant weight sequence `fun _ ↦ t`. -/
theorem multipartitionCount_eq_weightedPartitionCount (t N : ℕ) :
    multipartitionCount t N = Combinatorics.weightedPartitionCount (fun _ ↦ t) N := by
  rw [multipartitionCount_eq_card_coloredPartition, Combinatorics.card_coloredPartition]

/-- Canonical bijection between `Multipartition t N` and $t$-tuples of Young diagrams
`lam : MultiPartition t` of total size `MultiPartition.size lam = N`. -/
def multipartitionEquivMultiPartition (t N : ℕ) :
    Multipartition t N ≃ {lam : MultiPartition t // MultiPartition.size lam = N} where
  toFun μ :=
    ⟨fun j ↦ YoungDiagram.ofPartition (μ.components j).2, by
      rw [MultiPartition.size_def]
      simp_rw [YoungDiagram.card_ofPartition]
      exact μ.sum_eq⟩
  invFun lam :=
    { components := fun j ↦ ⟨(lam.1 j).card, (lam.1 j).toPartition rfl⟩
      sum_eq := by rw [← MultiPartition.size_def, lam.2] }
  left_inv μ := by
    ext1
    funext j
    refine sigma_partition_ext ?_
    change ((YoungDiagram.ofPartition (μ.components j).2).toPartition rfl).parts =
      (μ.components j).2.parts
    exact congrArg Nat.Partition.parts
      (YoungDiagram.toPartition_ofPartition (p := (μ.components j).2))
  right_inv _ := by
    exact Subtype.ext (funext fun _ ↦ YoungDiagram.ofPartition_toPartition rfl)

/-- Simp projection for `multipartitionEquivMultiPartition` evaluated at component $j$. -/
@[simp]
theorem multipartitionEquivMultiPartition_apply (t N : ℕ) (μ : Multipartition t N) (j : Fin t) :
    (multipartitionEquivMultiPartition t N μ).1 j =
      YoungDiagram.ofPartition (μ.components j).2 :=
  rfl

/-- Cardinality bridge equating `multipartitionCount t N` to `Nat.card` of size-$N$ Young-diagram
tuples. -/
theorem multipartitionCount_eq_card_multiPartition (t N : ℕ) :
    multipartitionCount t N =
      Nat.card {lam : MultiPartition t // MultiPartition.size lam = N} := by
  rw [multipartitionCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (multipartitionEquivMultiPartition t N)

/-- Equivalence between $1$-multipartitions of $N$ and ordinary integer partitions
`Nat.Partition N`. -/
def multipartitionOneEquivPartition (N : ℕ) :
    Multipartition 1 N ≃ Nat.Partition N :=
  (multipartitionEquivColoredPartition 1 N).trans (Combinatorics.coloredPartitionConstOneEquiv N)

/-- Convolution identity expressing $p_t(N)$ as the sum over weak compositions
$n_1 + \dots + n_t = N$ of the products $\prod_{j=1}^t p(n_j)$. -/
theorem multipartitionCount_eq_sum_prod_partition (t N : ℕ) :
    multipartitionCount t N =
      ∑ n : {f : Fin t → ℕ // (∑ j : Fin t, f j) = N},
        ∏ j : Fin t, Fintype.card ((n.1 j).Partition) := by
  rw [multipartitionCount_def, Fintype.card_congr (multipartitionEquivSigma t N),
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_pi

/-- Additive convolution law in the component count:
$p_{t_1 + t_2}(N) = \sum_{i + j = N} p_{t_1}(i)\, p_{t_2}(j)$. -/
theorem multipartitionCount_add_left (t₁ t₂ N : ℕ) :
    multipartitionCount (t₁ + t₂) N =
      ∑ ij ∈ Finset.antidiagonal N,
        multipartitionCount t₁ ij.1 * multipartitionCount t₂ ij.2 := by
  simp only [multipartitionCount_eq_weightedPartitionCount]
  exact Combinatorics.weightedPartitionCount_add (fun _ ↦ t₁) (fun _ ↦ t₂) N

/-! ### Base cases, monotonicity, and concrete benchmarks -/

/-- At $N = 0$, there is a unique $t$-multipartition for every $t \in \mathbb{N}$. -/
@[simp]
theorem multipartitionCount_zero_right (t : ℕ) : multipartitionCount t 0 = 1 := by
  rw [multipartitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]

/-- For $t = 0$ components, $p_0(N)$ equals $1$ at $N = 0$ and $0$ for $N \ge 1$. -/
@[simp]
theorem multipartitionCount_zero_left (N : ℕ) :
    multipartitionCount 0 N = if N = 0 then 1 else 0 := by
  rw [multipartitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero_fun]

/-- For $t = 1$ component, $p_1(N)$ coincides with the ordinary partition function $p(N)$. -/
@[simp]
theorem multipartitionCount_one_left (N : ℕ) :
    multipartitionCount 1 N = Fintype.card (Nat.Partition N) := by
  rw [multipartitionCount_def]
  exact Fintype.card_congr (multipartitionOneEquivPartition N)

/-- At $N = 1$, $p_t(1) = t$ for every $t \in \mathbb{N}$. -/
@[simp]
theorem multipartitionCount_one_right (t : ℕ) : multipartitionCount t 1 = t := by
  rw [multipartitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_one]

/-- Monotonicity of $p_t(N)$ in the number of components $t$. -/
theorem multipartitionCount_mono_left {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (N : ℕ) :
    multipartitionCount t₁ N ≤ multipartitionCount t₂ N := by
  rw [multipartitionCount_eq_weightedPartitionCount, multipartitionCount_eq_weightedPartitionCount]
  exact Combinatorics.weightedPartitionCount_mono fun _ _ _ ↦ ht

/-- Monotonicity of $p_t(N)$ in $N$ whenever $1 \le t$. -/
theorem multipartitionCount_mono_right {t : ℕ} (ht : 1 ≤ t) :
    Monotone (multipartitionCount t) := by
  intro N₁ N₂ hN
  rw [multipartitionCount_eq_weightedPartitionCount, multipartitionCount_eq_weightedPartitionCount]
  exact Combinatorics.monotone_weightedPartitionCount_of_one_le ht hN

/-- Strict positivity $0 < p_t(N)$ whenever $1 \le t$. -/
theorem multipartitionCount_pos {t : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    0 < multipartitionCount t N := by
  have h1 : 1 ≤ multipartitionCount t N := by
    simpa only [multipartitionCount_zero_right] using
      multipartitionCount_mono_right ht (Nat.zero_le N)
  omega

/-- Concrete evaluation: there are exactly $10$ $2$-colored partitions of $3$. -/
theorem card_coloredPartition_two_three :
    Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 3) = 10 := by
  rw [Combinatorics.card_coloredPartition]
  exact Combinatorics.weightedPartitionCount_const_two_three

/-- Concrete evaluation: $p_2(3) = 10$. -/
theorem multipartitionCount_two_three : multipartitionCount 2 3 = 10 := by
  rw [multipartitionCount_eq_card_coloredPartition]
  exact card_coloredPartition_two_three

/-! ### Auxiliary Dedekind-eta power `aCoeff`, `shiftedWeight`, and generating series -/

/-- Reciprocal $t$-th power $a_t(z) = \eta(z)^{-t}$ of the Dedekind eta function. -/
noncomputable def aCoeff (t : ℕ) (z : ℂ) : ℂ :=
  (ModularForm.eta z ^ t)⁻¹

/-- Definitional unfolding of `aCoeff`. -/
theorem aCoeff_def (t : ℕ) (z : ℂ) : aCoeff t z = (ModularForm.eta z ^ t)⁻¹ :=
  rfl

/-- At $t = 0$, `aCoeff 0 z = 1` for every $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem aCoeff_zero (z : ℂ) : aCoeff 0 z = 1 := by
  simp [aCoeff_def]

/-- At $t = 1$, `aCoeff 1 z = (ModularForm.eta z)⁻¹`. -/
@[simp, grind =]
theorem aCoeff_one (z : ℂ) : aCoeff 1 z = (ModularForm.eta z)⁻¹ := by
  simp [aCoeff_def]

/-- Multiplicativity of `aCoeff` in the exponent $t$. -/
theorem aCoeff_add (t₁ t₂ : ℕ) (z : ℂ) :
    aCoeff (t₁ + t₂) z = aCoeff t₁ z * aCoeff t₂ z := by
  rw [aCoeff_def, aCoeff_def, aCoeff_def, pow_add, mul_inv]

/-- Non-vanishing of `aCoeff t z` on the open upper half-plane $\mathrm{Im}(z) > 0$. -/
theorem aCoeff_ne_zero (t : ℕ) {z : ℂ} (hz : 0 < z.im) : aCoeff t z ≠ 0 := by
  rw [aCoeff_def]
  exact inv_ne_zero (pow_ne_zero t (ModularForm.eta_ne_zero hz))

/-- Complex differentiability of `aCoeff t` at every point $z$ with $\mathrm{Im}(z) > 0$. -/
theorem differentiableAt_aCoeff (t : ℕ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (aCoeff t) z :=
  ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow t).inv
    (pow_ne_zero t (ModularForm.eta_ne_zero hz))

/-- Complex differentiability of `aCoeff t` on the open upper half-plane
$\{z \in \mathbb{C} \mid 0 < \mathrm{Im}(z)\}$. -/
theorem differentiableOn_aCoeff (t : ℕ) :
    DifferentiableOn ℂ (aCoeff t) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_aCoeff t hz).differentiableWithinAt

/-- Continuity of `aCoeff t` at every point $z$ with $\mathrm{Im}(z) > 0$. -/
theorem continuousAt_aCoeff (t : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (aCoeff t) z :=
  (differentiableAt_aCoeff t hz).continuousAt

/-- Continuity of `aCoeff t` on the open upper half-plane
$\{z \in \mathbb{C} \mid 0 < \mathrm{Im}(z)\}$. -/
theorem continuousOn_aCoeff (t : ℕ) :
    ContinuousOn (aCoeff t) {z : ℂ | 0 < z.im} :=
  (differentiableOn_aCoeff t).continuousOn

/-- Continuity of $x \mapsto a_t(x + i y)$ along any horizontal line at height $y > 0$. -/
theorem continuous_aCoeff_horizontal (t : ℕ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ aCoeff t ((x : ℂ) + Complex.I * y)) :=
  (continuousOn_aCoeff t).comp_continuous (by fun_prop) fun x ↦ by simp [hy]

/-- The shifted weight parameter $M = N - t / 24$ appearing in the Dedekind-eta contour integral
for $p_t(N)$. -/
noncomputable def shiftedWeight (t N : ℕ) : ℝ :=
  (N : ℝ) - (t : ℝ) / 24

/-- Definitional unfolding of `shiftedWeight`. -/
theorem shiftedWeight_def (t N : ℕ) :
    shiftedWeight t N = (N : ℝ) - (t : ℝ) / 24 :=
  rfl

/-- At $t = 0$, `shiftedWeight 0 N = N`. -/
@[simp, grind =]
theorem shiftedWeight_zero_left (N : ℕ) : shiftedWeight 0 N = (N : ℝ) := by
  simp [shiftedWeight_def]

/-- Norm of $q = \exp(2\pi i z)$ in terms of $\mathrm{Im}(z)$:
$\lVert \exp(2\pi i z) \rVert = \exp(-2\pi\,\mathrm{Im}(z))$. -/
theorem norm_cexp_two_pi_I_mul (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-2 * Real.pi * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -2 * Real.pi * z.im := by
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  exact hre

/-- The exponential parameter $q = \exp(2\pi i z)$ lies in the open unit disc if and only if
$\mathrm{Im}(z) > 0$. -/
theorem norm_cexp_two_pi_I_lt_one_iff (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < 1 ↔ 0 < z.im := by
  rw [norm_cexp_two_pi_I_mul, Real.exp_lt_one_iff]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- Absolute summability of $\sum_{N=0}^\infty p_t(N) q^N$ on the open unit disc
$\lVert q \rVert < 1$. -/
theorem summable_norm_multipartitionCount_mul_pow (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ ↦ ‖(multipartitionCount t N : ℂ) * q ^ N‖) := by
  simp_rw [multipartitionCount_eq_weightedPartitionCount]
  exact Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_const t) hq

/-- Summability of $\sum_{N=0}^\infty p_t(N) q^N$ on the open unit disc $\lVert q \rVert < 1$. -/
theorem summable_multipartitionCount_mul_pow (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ ↦ (multipartitionCount t N : ℂ) * q ^ N) :=
  (summable_norm_multipartitionCount_mul_pow t hq).of_norm

/-- Analytic Euler generating function identity for $p_t(N)$ on the open unit disc
$\lVert q \rVert < 1$. -/
theorem hasSum_multipartitionCount_mul_pow (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ (multipartitionCount t N : ℂ) * q ^ N)
      (∏' n : ℕ, ((1 - q ^ (n + 1)) ^ t)⁻¹) := by
  simp_rw [multipartitionCount_eq_weightedPartitionCount]
  exact Combinatorics.hasSum_complex_weightedPartitionCount_mul_pow_tprod
    (Combinatorics.hasPolyWeightGrowth_const t) hq

/-- Infinite-sum (`tsum`) form of the Euler generating function identity for $p_t(N)$ on
$\lVert q \rVert < 1$. -/
theorem tsum_multipartitionCount_mul_pow (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : ℕ, (multipartitionCount t N : ℂ) * q ^ N) =
      ∏' n : ℕ, ((1 - q ^ (n + 1)) ^ t)⁻¹ :=
  (hasSum_multipartitionCount_mul_pow t hq).tsum_eq

private lemma tprod_inv_one_sub_pow_eq_inv_pow {q : ℂ} (hq : ‖q‖ < 1) (t : ℕ) :
    (∏' n : ℕ, ((1 - q ^ (n + 1)) ^ t)⁻¹) = ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ t)⁻¹ := by
  have h1 : HasProd (fun n : ℕ ↦ ((1 - q ^ (n + 1)) ^ t)⁻¹)
      (∏' n : ℕ, ((1 - q ^ (n + 1)) ^ t)⁻¹) :=
    (Combinatorics.multipliable_complex_inv_one_sub_pow
      (Combinatorics.hasPolyWeightGrowth_const t) hq).hasProd
  have h2 : HasProd (fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ t)
      ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ t) :=
    (ModularForm.multipliable_one_sub_pow hq).hasProd.pow t
  have hmul := h1.mul h2
  have hterm : ∀ n : ℕ, ((1 - q ^ (n + 1)) ^ t)⁻¹ * (1 - q ^ (n + 1)) ^ t = 1 := fun n ↦ by
    refine inv_mul_cancel₀ (pow_ne_zero t ?_)
    intro hsub
    have hqn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    have hq1 : q ^ (n + 1) = 1 := (sub_eq_zero.mp hsub).symm
    rw [hq1, norm_one] at hqn
    exact lt_irrefl 1 hqn
  have hfn : (fun n : ℕ ↦ ((1 - q ^ (n + 1)) ^ t)⁻¹ * (1 - q ^ (n + 1)) ^ t) = fun _ ↦ (1 : ℂ) :=
    funext hterm
  rw [hfn] at hmul
  have hprod_eq :
      (∏' n : ℕ, ((1 - q ^ (n + 1)) ^ t)⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t = 1 :=
    hmul.unique hasProd_one
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hprod_eq; exact zero_ne_one hprod_eq
  exact mul_right_cancel₀ hne (hprod_eq.trans (inv_mul_cancel₀ hne).symm)

/-- Upper-half-plane generating function identity relating $\sum_{N=0}^\infty p_t(N) q^N$ for
$q = \exp(2\pi i z)$ ($\mathrm{Im}(z) > 0$) to $\exp(2\pi i z t / 24)\, a_t(z)$. -/
theorem hasSum_multipartitionCount_cexp (t : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun N : ℕ ↦
      (multipartitionCount t N : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ N)
      (Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) * aCoeff t z) := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  have hq : ‖q‖ < 1 := (norm_cexp_two_pi_I_lt_one_iff z).mpr hz
  have hsum := hasSum_multipartitionCount_mul_pow t hq
  rw [tprod_inv_one_sub_pow_eq_inv_pow hq t] at hsum
  have heta := congrArg (· ^ t) (TauCeti.ModularForm.eta_eq_exp_mul_tprod z)
  rw [mul_pow, ← Complex.exp_nat_mul] at heta
  have hexp_eq :
      (t : ℂ) * (2 * Real.pi * Complex.I * z / 24) =
        2 * Real.pi * Complex.I * z * ((t : ℂ) / 24) := by
    ring
  rw [hexp_eq] at heta
  have heta_ne : ModularForm.eta z ^ t ≠ 0 := pow_ne_zero t (ModularForm.eta_ne_zero hz)
  have hprod_ne : (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t ≠ 0 :=
    fun h0 ↦ heta_ne (by dsimp only [q] at h0; rw [heta, h0, mul_zero])
  have hval :
      ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ t)⁻¹ =
        Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) * aCoeff t z := by
    rw [aCoeff_def]
    apply mul_left_cancel₀ heta_ne
    apply mul_left_cancel₀ (show (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t ≠ 0 from hprod_ne)
    calc (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t *
          (ModularForm.eta z ^ t * ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ t)⁻¹)
        = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t *
            ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ t)⁻¹ * ModularForm.eta z ^ t := by ring
      _ = ModularForm.eta z ^ t := by rw [mul_inv_cancel₀ hprod_ne, one_mul]
      _ = Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) *
            (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t := heta
      _ = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t *
            (Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) *
              (ModularForm.eta z ^ t * (ModularForm.eta z ^ t)⁻¹)) := by
          rw [mul_inv_cancel₀ heta_ne, mul_one, mul_comm]
      _ = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ t *
            (ModularForm.eta z ^ t *
              (Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) *
                (ModularForm.eta z ^ t)⁻¹)) := by ring
  rwa [hval] at hsum

/-- Infinite-sum (`tsum`) form of the upper-half-plane Dedekind-eta generating function identity
for $p_t(N)$. -/
theorem tsum_multipartitionCount_cexp (t : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (∑' N : ℕ,
      (multipartitionCount t N : ℂ) * Complex.exp (2 * Real.pi * Complex.I * z) ^ N) =
      Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) * aCoeff t z :=
  (hasSum_multipartitionCount_cexp t hz).tsum_eq

/-! ### Cauchy / Fourier horizontal contour integral and central / minor-arc split -/

private lemma intervalIntegral_cexp_two_pi_I_int_mul (m : ℤ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
    norm_num
  · rw [ite_eq_right hm]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    change (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (c * (x : ℂ))) = 0
    rw [integral_exp_mul_complex hc]
    have hshift :
        c * ((1 / 2 : ℝ) : ℂ) =
          c * ((-1 / 2 : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]
      push_cast
      ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- Horizontal Cauchy / Fourier contour integral representation of $p_t(N)$ along any horizontal
segment $z = x + i y$ ($x \in [-1/2, 1/2]$) at height $y > 0$:
$$p_t(N) = \int_{-1/2}^{1/2} \exp(-2\pi i (x + i y) M)\, a_t(x + i y)\, dx,$$
where $M = N - t / 24$ and $a_t(z) = \eta(z)^{-t}$. -/
theorem multipartitionCount_eq_integral (t N : ℕ) {y : ℝ} (hy : 0 < y) :
    (multipartitionCount t N : ℂ) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * y) *
          (shiftedWeight t N : ℂ)) * aCoeff t ((x : ℂ) + Complex.I * y) := by
  let amp : ℕ → ℂ := fun k ↦
    (multipartitionCount t k : ℂ) *
      Complex.exp (-2 * Real.pi * ((k : ℂ) - (N : ℂ)) * (y : ℂ))
  let F : ℕ → ℝ → ℂ := fun k x ↦
    amp k * Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) * (x : ℂ))
  let B : ℕ → ℝ := fun k ↦
    ((multipartitionCount t k : ℝ) * Real.exp (-2 * Real.pi * y) ^ k) *
      Real.exp (2 * Real.pi * (N : ℝ) * y)
  have hpointwise : ∀ x : ℝ,
      HasSum (fun k ↦ F k x)
        (Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * y) *
          (shiftedWeight t N : ℂ)) * aCoeff t ((x : ℂ) + Complex.I * y)) := by
    intro x
    let z : ℂ := (x : ℂ) + Complex.I * y
    have hz : 0 < z.im := by simp [z, hy]
    have hbase := (hasSum_multipartitionCount_cexp t hz).mul_left
      (Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * z))
    have hrhs :
        Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * z) *
          (Complex.exp (2 * Real.pi * Complex.I * z * ((t : ℂ) / 24)) * aCoeff t z) =
        Complex.exp (-2 * Real.pi * Complex.I * z * (shiftedWeight t N : ℂ)) * aCoeff t z := by
      rw [← mul_assoc, ← Complex.exp_add, shiftedWeight_def]
      congr 2
      push_cast
      ring
    rw [hrhs] at hbase
    refine hbase.congr_fun fun k ↦ ?_
    dsimp only [F, amp, z]
    have hexp_split :
        (-2 * (Real.pi : ℂ) * ((k : ℂ) - (N : ℂ)) * (y : ℂ)) +
          (2 * (Real.pi : ℂ) * Complex.I * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) * (x : ℂ)) =
        (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ))) := by
      push_cast
      calc -2 * ↑Real.pi * ((k : ℂ) - ↑N) * ↑y + 2 * ↑Real.pi * Complex.I * ((k : ℂ) - ↑N) * ↑x
          = 2 * ↑Real.pi * ((k : ℂ) - ↑N) * ↑y * (Complex.I ^ 2) +
              2 * ↑Real.pi * Complex.I * ((k : ℂ) - ↑N) * ↑x := by
            rw [Complex.I_sq]; ring
        _ = -2 * ↑Real.pi * Complex.I * ↑N * (↑x + Complex.I * ↑y) +
              (k : ℂ) * (2 * ↑Real.pi * Complex.I * (↑x + Complex.I * ↑y)) := by ring
    calc (multipartitionCount t k : ℂ) *
            Complex.exp (-2 * Real.pi * ((k : ℂ) - (N : ℂ)) * (y : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) * (x : ℂ))
        = (multipartitionCount t k : ℂ) *
            Complex.exp ((-2 * Real.pi * ((k : ℂ) - (N : ℂ)) * (y : ℂ)) +
              (2 * Real.pi * Complex.I * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) * (x : ℂ))) := by
          rw [mul_assoc, ← Complex.exp_add]
      _ = (multipartitionCount t k : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) *
              Complex.exp ((k : ℂ) *
                (2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ))))) := by
          rw [hexp_split, Complex.exp_add]
      _ = Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))) *
            ((multipartitionCount t k : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ))) ^ k) := by
          rw [Complex.exp_nat_mul]; ring
  have hnorm_F : ∀ (k : ℕ) (x : ℝ), ‖F k x‖ = B k := by
    intro k x
    dsimp only [F, amp, B]
    have hexp_real :
        Complex.exp (-2 * Real.pi * ((k : ℂ) - (N : ℂ)) * (y : ℂ)) =
          ((Real.exp (-2 * Real.pi * ((k : ℝ) - (N : ℝ)) * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hexp_osc :
        2 * (Real.pi : ℂ) * Complex.I * (((k : ℤ) - (N : ℤ) : ℤ) : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hexp_combine :
        Real.exp (-2 * Real.pi * ((k : ℝ) - (N : ℝ)) * y) =
          Real.exp (-2 * Real.pi * y) ^ k * Real.exp (2 * Real.pi * (N : ℝ) * y) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [norm_mul, norm_mul, Complex.norm_natCast, hexp_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hexp_osc, Complex.norm_exp_ofReal_mul_I, mul_one,
      hexp_combine]
    ring
  have hB_sum : Summable B := by
    have hr : |Real.exp (-2 * Real.pi * y)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have h1 : Summable (fun k : ℕ ↦
        (multipartitionCount t k : ℝ) * Real.exp (-2 * Real.pi * y) ^ k) := by
      simp_rw [multipartitionCount_eq_weightedPartitionCount]
      exact Combinatorics.summable_real_weightedPartitionCount_mul_pow
        (Combinatorics.hasPolyWeightGrowth_const t) hr
    exact h1.mul_right (Real.exp (2 * Real.pi * (N : ℝ) * y))
  let s : Set ℝ := Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict s
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦ by dsimp only [F, amp]; fun_prop
  have hF_int : ∀ k : ℕ, MeasureTheory.Integrable (F k) μ := fun k ↦
    ((hF_cont k).intervalIntegrable (-1 / 2 : ℝ) (1 / 2 : ℝ)).1
  have hnorm_int_eq : ∀ k : ℕ, (∫ x, ‖F k x‖ ∂μ) = B k := fun k ↦ by
    simp_rw [hnorm_F k]
    change (∫ _ in s, B k) = B k
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ)),
      intervalIntegral.integral_const]
    norm_num
  have hhasSum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int
    (by simpa only [hnorm_int_eq] using hB_sum)
  have hterm_int : ∀ k : ℕ,
      (∫ x, F k x ∂μ) = if k = N then (multipartitionCount t N : ℂ) else 0 := by
    intro k
    have hle : (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    change (∫ x in s, F k x) = _
    rw [← intervalIntegral.integral_of_le hle]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_two_pi_I_int_mul]
    by_cases hk : k = N
    · subst hk
      simp [amp]
    · have hm : ((k : ℤ) - (N : ℤ)) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hk)
      rw [ite_eq_right hm, ite_eq_right hk, mul_zero]
  have hhasSum_lhs : HasSum (fun k ↦ ∫ x, F k x ∂μ) (multipartitionCount t N : ℂ) :=
    (hasSum_ite_eq N (multipartitionCount t N : ℂ)).congr_fun hterm_int
  have heq := hhasSum_lhs.unique hhasSum_int
  rw [heq, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ))]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  exact (hpointwise x).tsum_eq

/-- Decomposition of the minor-arc set integral over
$\{x \in \mathbb{R} \mid y / 3 \le \lvert x \rvert \le 1 / 2\}$ into the sum of the two symmetric
interval integrals over $[-1/2, -y/3]$ and $[y/3, 1/2]$ when $0 < y \le 3 / 2$. -/
theorem setIntegral_minorArc_eq_add_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 3 / 2)
    (hf : ContinuousOn f (Set.Icc (-1 / 2) (1 / 2))) :
    (∫ x in {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2}, f x) =
      (∫ x in (-1 / 2 : ℝ)..(-y / 3 : ℝ), f x) + ∫ x in (y / 3 : ℝ)..(1 / 2 : ℝ), f x := by
  let L : Set ℝ := Set.Icc (-1 / 2) (-y / 3)
  let R : Set ℝ := Set.Icc (y / 3) (1 / 2)
  have hset : {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2} = L ∪ R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, L, R, Set.mem_Icc, le_abs, abs_le]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · right; exact ⟨by linarith, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
      · exact ⟨Or.inl (by linarith), by linarith, by linarith⟩
  have hdisj : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    simp only [L, R, Set.mem_Icc] at hxL hxR
    linarith
  have hf_Icc : MeasureTheory.IntegrableOn f (Set.Icc (-1 / 2) (1 / 2)) :=
    hf.integrableOn_Icc
  have hfL : MeasureTheory.IntegrableOn f L :=
    hf_Icc.mono_set fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hfR : MeasureTheory.IntegrableOn f R :=
    hf_Icc.mono_set fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Icc hfL hfR,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -y / 3),
    ← intervalIntegral.integral_of_le (by linarith : (y / 3 : ℝ) ≤ 1 / 2)]

/-- Saddle-point contour decomposition of $p_t(N)$ into the central integral over $[-y/3, y/3]$ and
the minor-arc integral over $\{x \in \mathbb{R} \mid y / 3 \le \lvert x \rvert \le 1 / 2\}$ when
$0 < y \le 3 / 2$. -/
theorem multipartitionCount_eq_central_add_minorArc (t N : ℕ) {y : ℝ}
    (hy0 : 0 < y) (hy : y ≤ 3 / 2) :
    (multipartitionCount t N : ℂ) =
      Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) *
        aCoeff t (Complex.I * y) *
        (∫ x in (-y / 3 : ℝ)..(y / 3 : ℝ),
          Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * x) *
            (aCoeff t ((x : ℂ) + Complex.I * y) / aCoeff t (Complex.I * y))) +
      Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) *
        aCoeff t (Complex.I * y) *
        (∫ x in {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2},
          Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * x) *
            (aCoeff t ((x : ℂ) + Complex.I * y) / aCoeff t (Complex.I * y))) := by
  let C : ℂ := Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) * aCoeff t (Complex.I * y)
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * x) *
      (aCoeff t ((x : ℂ) + Complex.I * y) / aCoeff t (Complex.I * y))
  have ha0 : aCoeff t (Complex.I * y) ≠ 0 :=
    aCoeff_ne_zero t (by simp [hy0])
  have hCg : ∀ x : ℝ,
      C * g x =
        Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * y) *
          (shiftedWeight t N : ℂ)) * aCoeff t ((x : ℂ) + Complex.I * y) := by
    intro x
    dsimp only [C, g]
    have hexp :
        Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) *
          Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * x) =
        Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * y) *
          (shiftedWeight t N : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      calc 2 * ↑Real.pi * (shiftedWeight t N : ℂ) * ↑y +
            -2 * ↑Real.pi * Complex.I * (shiftedWeight t N : ℂ) * ↑x
          = -2 * ↑Real.pi * Complex.I * ↑x * (shiftedWeight t N : ℂ) -
              2 * ↑Real.pi * (Complex.I ^ 2) * ↑y * (shiftedWeight t N : ℂ) := by
            rw [Complex.I_sq]; ring
        _ = -2 * ↑Real.pi * Complex.I * (↑x + Complex.I * ↑y) * (shiftedWeight t N : ℂ) := by
            ring
    calc Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) * aCoeff t (Complex.I * y) *
          (Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * x) *
            (aCoeff t ((x : ℂ) + Complex.I * y) / aCoeff t (Complex.I * y)))
        = (Complex.exp (2 * Real.pi * (shiftedWeight t N : ℂ) * y) *
            Complex.exp (-2 * Real.pi * Complex.I * (shiftedWeight t N : ℂ) * x)) *
          (aCoeff t (Complex.I * y) *
            (aCoeff t ((x : ℂ) + Complex.I * y) / aCoeff t (Complex.I * y))) := by ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * ((x : ℂ) + Complex.I * y) *
            (shiftedWeight t N : ℂ)) * aCoeff t ((x : ℂ) + Complex.I * y) := by
          rw [hexp, mul_div_cancel₀ _ ha0]
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact Continuous.mul (by fun_prop) ((continuous_aCoeff_horizontal t hy0).div_const _)
  let A : Set ℝ := Set.Ioo (-y / 3) (y / 3)
  let B : Set ℝ := {x : ℝ | y / 3 ≤ |x| ∧ |x| ≤ 1 / 2}
  have hAB_union : Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) = A ∪ B := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, A, B, Set.mem_Ioo, Set.mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_cases hlt : |x| < y / 3
      · have hlt' := abs_lt.mp hlt
        left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨not_lt.mp hlt, by linarith, by linarith⟩
    · rintro (⟨hx1, hx2⟩ | ⟨_, hx1, hx2⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Set.mem_Ioo, Set.mem_ofPred_eq] at hxA hxB
    have hlt : |x| < y / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [hxB.1]
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  have hg_Icc : MeasureTheory.IntegrableOn g (Set.Icc (-1 / 2) (1 / 2)) :=
    hg_cont.continuousOn.integrableOn_Icc
  have hgA : MeasureTheory.IntegrableOn g A :=
    hg_Icc.mono_set (hAB_union ▸ Set.subset_union_left)
  have hgB : MeasureTheory.IntegrableOn g B :=
    hg_Icc.mono_set (hAB_union ▸ Set.subset_union_right)
  have hsplit :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x) =
        (∫ x in (-y / 3 : ℝ)..(y / 3 : ℝ), g x) + ∫ x in B, g x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, hAB_union,
      MeasureTheory.setIntegral_union hAB_disj hB_meas hgA hgB,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (-y / 3 : ℝ) ≤ y / 3)]
  rw [multipartitionCount_eq_integral t N hy0]
  simp_rw [← hCg]
  rw [intervalIntegral.integral_const_mul, hsplit, mul_add]

end Papers.arxiv_2607_09159
